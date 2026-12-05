module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Tephnadze, "Strong convergence of
   two-dimensional Walsh-Fourier series", arXiv:1410.7205v1, https://arxiv.org/abs/1410.7205.
   Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1410_7205.Defs

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Uniform Strong Convergence Bound on Two-Dimensional Dyadic Atoms

This module formalizes the uniform strong convergence bound on two-dimensional dyadic `p`-atoms
(`0 < p < 1`) from Section 5 (Proof of Theorem 1) of George Tephnadze, *Strong convergence of
two-dimensional Walsh-Fourier series* (`arXiv:1410.7205v1`), under standard Lean axioms on
`CantorDyadicGroup × CantorDyadicGroup`.

## Main declarations

* `Papers.«arxiv-1410.7205».eLpNorm_partialSum2D_rpow_eq_ofReal_integral` and
  `Papers.«arxiv-1410.7205».eLpNorm_partialSum2D_toReal_rpow`: exact identification of the `L_p`
  quasinorm power `‖S_{M,N} f‖_p ^ p` with `∫ z, |partialSum2D M N f z| ^ p ∂haarProd`.
* `Papers.«arxiv-1410.7205».partialSum2D_const_one` and
  `Papers.«arxiv-1410.7205».partialSum2D_comp_swap`: evaluation of rectangular partial sums on the
  constant-`1` atom and coordinate-swap equivariance of diagonal partial sums `partialSum2D m m`.
* `Papers.«arxiv-1410.7205».exists_uniform_bound_meanZeroAtom_quadratical_partialSum`: uniform
  bound `∑' n, (∫ z, |S_{n+1,n+1} a z| ^ p ∂haarProd) / (n + 1) ^ (3 - 2 * p) ≤ C` over all
  mean-zero dyadic `p`-atoms `a` for `0 < p < 1`.
* `Papers.«arxiv-1410.7205».exists_uniform_bound_atom_quadratical_partialSum`,
  `Papers.«arxiv-1410.7205».exists_uniform_bound_atom_quadratical_partialSum_eLpNorm`, and
  `Papers.«arxiv-1410.7205».exists_uniform_bound_atom_quadratical_partialSum_ennreal`: uniform
  strong convergence bounds over all two-dimensional dyadic `p`-atoms `IsAtom p a` (`0 < p < 1`) in
  Bochner-integral, real `eLpNorm`, and extended-nonnegative `ℝ≥0∞` forms.

## Source correspondence

* Section 5 (*Proof of Theorem 1*, lines 378–635) of `main.tex`:
  uniform atomic estimate (6) (lines 380–383), off-support shell estimate (8) on `I_Nᶜ × I_Nᶜ`
  (lines 390–502), mixed-region estimates (9) and (10) on `I_Nᶜ × I_N` and `I_N × I_Nᶜ`
  (lines 504–608), and on-support `L_2` Bessel estimate (11) on `I_N × I_N` (lines 610–635).
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_1410_7205

open CantorDyadicGroup

local notation "G²" => CantorDyadicGroup × CantorDyadicGroup

/-! ### 1. Elementary Analytical and Dyadic Tail Inequalities -/

private theorem setIntegral_rpow_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {S : Set α} (hS : MeasurableSet S) {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    {v : α → ℝ} (hv_meas : Measurable v) (hv_nonneg : ∀ x ∈ S, 0 ≤ v x)
    (hv_int : IntegrableOn v S μ) :
    ∫ x in S, (v x) ^ w ∂μ ≤ (μ.real S) ^ (1 - w) * (∫ x in S, v x ∂μ) ^ w := by
  have hw1_pos : 0 < 1 - w := sub_pos.mpr hw1
  let A : ℝ := μ.real S
  let V : ℝ := ∫ x in S, v x ∂μ
  have hA_nonneg : 0 ≤ A := measureReal_nonneg
  have hV_nonneg : 0 ≤ V := setIntegral_nonneg hS hv_nonneg
  rcases eq_or_lt_of_le hA_nonneg with hA0 | hA_pos
  · have hμS : μ S = 0 := (measureReal_eq_zero_iff (h := measure_ne_top μ S)).mp hA0.symm
    simp [A, ← hA0, Measure.restrict_eq_zero.mpr hμS, Real.zero_rpow hw1_pos.ne']
  · rcases eq_or_lt_of_le hV_nonneg with hV0 | hV_pos
    · have hae0 : v =ᵐ[μ.restrict S] fun _ ↦ (0 : ℝ) :=
        (integral_eq_zero_iff_of_nonneg_ae
          ((ae_restrict_mem hS).mono hv_nonneg) hv_int).mp hV0.symm
      have hae_rpow : (fun x ↦ (v x) ^ w) =ᵐ[μ.restrict S] fun _ ↦ (0 : ℝ) :=
        hae0.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx, Real.zero_rpow hw0.ne']
      rw [integral_congr_ae hae_rpow, integral_zero]
      exact mul_nonneg (Real.rpow_nonneg hA_nonneg _) (Real.rpow_nonneg hV_nonneg _)
    · have hMaj_int : IntegrableOn (fun x ↦ (1 - w) * (1 / A) + w * (v x / V)) S μ :=
        Integrable.add integrableOn_const ((hv_int.div_const V).const_mul w)
      have hpt : ∀ x ∈ S,
          (1 / A) ^ (1 - w) * (v x / V) ^ w ≤ (1 - w) * (1 / A) + w * (v x / V) := fun x hx ↦
        Real.geom_mean_le_arith_mean2_weighted hw1_pos.le hw0.le (by positivity)
          (div_nonneg (hv_nonneg x hx) hV_pos.le) (sub_add_cancel 1 w)
      have hfactor : ∀ x ∈ S,
          (v x) ^ w / (A ^ (1 - w) * V ^ w) = (1 / A) ^ (1 - w) * (v x / V) ^ w := fun x hx ↦ by
        rw [one_div, Real.inv_rpow hA_pos.le, Real.div_rpow (hv_nonneg x hx) hV_pos.le]
        ring
      have hpt' : ∀ x ∈ S, (v x) ^ w ≤
          ((1 - w) * (1 / A) + w * (v x / V)) * (A ^ (1 - w) * V ^ w) := fun x hx ↦ by
        have hpos_AV : 0 < A ^ (1 - w) * V ^ w := by positivity
        exact (div_le_iff₀ hpos_AV).mp ((hfactor x hx) ▸ hpt x hx)
      have hrpow_int : IntegrableOn (fun x ↦ (v x) ^ w) S μ := by
        refine (hMaj_int.mul_const (A ^ (1 - w) * V ^ w)).mono'
          (hv_meas.pow_const w).aestronglyMeasurable ?_
        refine (ae_restrict_mem hS).mono fun x hx ↦ ?_
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hv_nonneg x hx) w)]
        exact hpt' x hx
      calc
        ∫ x in S, (v x) ^ w ∂μ ≤
            ∫ x in S, ((1 - w) * (1 / A) + w * (v x / V)) * (A ^ (1 - w) * V ^ w) ∂μ :=
          setIntegral_mono_on hrpow_int (hMaj_int.mul_const _) hS hpt'
        _ = ((∫ _x in S, (1 - w) * (1 / A) ∂μ) + ∫ x in S, w * (v x / V) ∂μ) *
              (A ^ (1 - w) * V ^ w) := by
          rw [integral_mul_const,
            integral_add integrableOn_const ((hv_int.div_const V).const_mul w)]
        _ = (A * ((1 - w) * (1 / A)) + w * (V / V)) * (A ^ (1 - w) * V ^ w) := by
          rw [setIntegral_const, smul_eq_mul, integral_const_mul, integral_div]
        _ = A ^ (1 - w) * V ^ w := by
          have h1 : A * ((1 - w) * (1 / A)) + w * (V / V) = 1 := by
            field_simp [hA_pos.ne', hV_pos.ne']
            ring
          rw [h1, one_mul]

private theorem summable_and_tsum_rpow_mul_le {u v : ℕ → ℝ} (hu0 : ∀ k, 0 ≤ u k)
    (hv0 : ∀ k, 0 ≤ v k) (hu : Summable u) (hv : Summable v) {w₁ w₂ : ℝ} (hw₁ : 0 < w₁)
    (hw₂ : 0 < w₂) (hw : w₁ + w₂ = 1) :
    Summable (fun k ↦ (u k) ^ w₁ * (v k) ^ w₂) ∧
      (∑' k, (u k) ^ w₁ * (v k) ^ w₂) ≤ (∑' k, u k) ^ w₁ * (∑' k, v k) ^ w₂ := by
  let U : ℝ := ∑' k, u k
  let V : ℝ := ∑' k, v k
  have hU_nonneg : 0 ≤ U := tsum_nonneg hu0
  have hV_nonneg : 0 ≤ V := tsum_nonneg hv0
  rcases eq_or_lt_of_le hU_nonneg with hU0 | hU_pos
  · have huk0 : ∀ k, u k = 0 := fun k ↦
      le_antisymm ((hu.le_tsum k fun j _ ↦ hu0 j).trans hU0.symm.le) (hu0 k)
    have hzero : (fun k ↦ (u k) ^ w₁ * (v k) ^ w₂) = 0 := funext fun k ↦ by
      change (u k) ^ w₁ * (v k) ^ w₂ = 0
      rw [huk0 k, Real.zero_rpow hw₁.ne', zero_mul]
    rw [hzero]
    refine ⟨summable_zero, ?_⟩
    change ∑' (_ : ℕ), (0 : ℝ) ≤ U ^ w₁ * V ^ w₂
    rw [tsum_zero, ← hU0, Real.zero_rpow hw₁.ne', zero_mul]
  · rcases eq_or_lt_of_le hV_nonneg with hV0 | hV_pos
    · have hvk0 : ∀ k, v k = 0 := fun k ↦
        le_antisymm ((hv.le_tsum k fun j _ ↦ hv0 j).trans hV0.symm.le) (hv0 k)
      have hzero : (fun k ↦ (u k) ^ w₁ * (v k) ^ w₂) = 0 := funext fun k ↦ by
        change (u k) ^ w₁ * (v k) ^ w₂ = 0
        rw [hvk0 k, Real.zero_rpow hw₂.ne', mul_zero]
      rw [hzero]
      refine ⟨summable_zero, ?_⟩
      change ∑' (_ : ℕ), (0 : ℝ) ≤ U ^ w₁ * V ^ w₂
      rw [tsum_zero, ← hV0, Real.zero_rpow hw₂.ne', mul_zero]
    · have hpt : ∀ k, (u k) ^ w₁ * (v k) ^ w₂ ≤
          (w₁ * (u k / U) + w₂ * (v k / V)) * (U ^ w₁ * V ^ w₂) := fun k ↦ by
        have hpos_UV : 0 < U ^ w₁ * V ^ w₂ := by positivity
        have hamgm := Real.geom_mean_le_arith_mean2_weighted hw₁.le hw₂.le
          (div_nonneg (hu0 k) hU_pos.le) (div_nonneg (hv0 k) hV_pos.le) hw
        have hdiv : ((u k) ^ w₁ * (v k) ^ w₂) / (U ^ w₁ * V ^ w₂) =
            (u k / U) ^ w₁ * (v k / V) ^ w₂ := by
          rw [Real.div_rpow (hu0 k) hU_pos.le, Real.div_rpow (hv0 k) hV_pos.le]
          ring
        exact (div_le_iff₀ hpos_UV).mp (hdiv ▸ hamgm)
      have hMaj_sum : Summable (fun k ↦
          (w₁ * (u k / U) + w₂ * (v k / V)) * (U ^ w₁ * V ^ w₂)) :=
        (((hu.div_const U).mul_left w₁).add ((hv.div_const V).mul_left w₂)).mul_right _
      have hsum : Summable (fun k ↦ (u k) ^ w₁ * (v k) ^ w₂) :=
        Summable.of_nonneg_of_le
          (fun k ↦ mul_nonneg (Real.rpow_nonneg (hu0 k) _) (Real.rpow_nonneg (hv0 k) _))
          hpt hMaj_sum
      refine ⟨hsum, (hsum.tsum_le_tsum hpt hMaj_sum).trans_eq ?_⟩
      have h1 := ((hu.div_const U).mul_left w₁).tsum_add ((hv.div_const V).mul_left w₂)
      rw [tsum_mul_right, h1, tsum_mul_left, tsum_mul_left, tsum_div_const, tsum_div_const]
      change (w₁ * (U / U) + w₂ * (V / V)) * (U ^ w₁ * V ^ w₂) = U ^ w₁ * V ^ w₂
      rw [div_self hU_pos.ne', div_self hV_pos.ne', mul_one, mul_one, hw, one_mul]

private theorem two_pow_add_le_two_pow_add (N M : ℕ) : 2 ^ N + M ≤ 2 ^ (N + M) := by
  induction M with
  | zero => simp
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ (N + k) := Nat.one_le_two_pow
    have h2 : 2 ^ (N + (k + 1)) = 2 ^ (N + k) + 2 ^ (N + k) := by rw [← add_assoc, pow_succ]; ring
    omega

private theorem summable_and_tsum_two_pow_add_rpow_inv {q : ℝ} (hq : 1 < q) (N : ℕ) :
    Summable (fun k : ℕ ↦ (((2 ^ N + k : ℕ) : ℝ) ^ q)⁻¹) ∧
      (∑' k : ℕ, (((2 ^ N + k : ℕ) : ℝ) ^ q)⁻¹) ≤
        (1 - (2 : ℝ) ^ (1 - q))⁻¹ * (2 : ℝ) ^ (-(N : ℝ) * (q - 1)) := by
  let rq : ℝ := (2 : ℝ) ^ (1 - q)
  have hrq_pos : 0 < rq := Real.rpow_pos_of_pos two_pos _
  have hrq_lt : rq < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let f : ℕ → ℝ := fun m ↦ ((m : ℝ) ^ q)⁻¹
  let u : ℕ → ℕ := fun r ↦ 2 ^ (N + r)
  have hf_anti : ∀ ⦃m₁ m₂ : ℕ⦄, 0 < m₁ → m₁ ≤ m₂ → f m₂ ≤ f m₁ := fun m₁ m₂ hm₁ hm₁₂ ↦ by
    dsimp [f]
    have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := Nat.cast_pos.mpr hm₁
    exact inv_anti₀ (Real.rpow_pos_of_pos hm₁_pos q)
      (Real.rpow_le_rpow hm₁_pos.le (Nat.cast_le.mpr hm₁₂) (by linarith))
  have hu_pos : ∀ r, 0 < u r := fun r ↦ pow_pos zero_lt_two (N + r)
  have hu_mono : Monotone u := fun r₁ r₂ hr ↦
    Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left hr N)
  have hbound : ∀ M : ℕ, ∑ k ∈ Finset.range M, f (2 ^ N + k) ≤
      (1 - rq)⁻¹ * (2 : ℝ) ^ (-(N : ℝ) * (q - 1)) := by
    intro M
    have hIco_eq : ∑ k ∈ Finset.range M, f (2 ^ N + k) =
        ∑ m ∈ Finset.Ico (2 ^ N) (2 ^ N + M), f m := by
      have := (Finset.sum_Ico_eq_sum_range f (2 ^ N) (2 ^ N + M)).symm
      simpa using this
    have hsub : Finset.Ico (2 ^ N) (2 ^ N + M) ⊆ Finset.Ico (u 0) (u M) := by
      intro m hm
      simp only [Finset.mem_Ico, u, add_zero] at hm ⊢
      exact ⟨hm.1, hm.2.trans_le (two_pow_add_le_two_pow_add N M)⟩
    have hsch := Finset.le_sum_schlomilch' hf_anti hu_pos hu_mono M
    have hterm : ∀ r : ℕ, (u (r + 1) - u r) • f (u r) =
        (2 : ℝ) ^ (-(N : ℝ) * (q - 1)) * rq ^ r := fun r ↦ by
      have hdiff : u (r + 1) - u r = 2 ^ (N + r) := by
        dsimp [u]
        rw [← add_assoc, pow_succ]
        omega
      rw [hdiff, nsmul_eq_mul]
      dsimp [f, u, rq]
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) (N + r),
        ← Real.rpow_mul two_pos.le, ← Real.rpow_neg two_pos.le, ← Real.rpow_add two_pos,
        ← Real.rpow_natCast rq r, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
      congr 1
      push_cast
      ring
    calc
      ∑ k ∈ Finset.range M, f (2 ^ N + k) = ∑ m ∈ Finset.Ico (2 ^ N) (2 ^ N + M), f m := hIco_eq
      _ ≤ ∑ m ∈ Finset.Ico (u 0) (u M), f m :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦ by dsimp [f]; positivity
      _ ≤ ∑ r ∈ Finset.range M, (u (r + 1) - u r) • f (u r) := hsch
      _ = (2 : ℝ) ^ (-(N : ℝ) * (q - 1)) * ∑ r ∈ Finset.range M, rq ^ r := by
        simp_rw [hterm, ← Finset.mul_sum]
      _ ≤ (2 : ℝ) ^ (-(N : ℝ) * (q - 1)) * (1 - rq)⁻¹ := by
        gcongr
        exact ((summable_geometric_of_lt_one hrq_pos.le hrq_lt).sum_le_tsum (Finset.range M)
          fun _ _ ↦ by positivity).trans_eq (tsum_geometric_of_lt_one hrq_pos.le hrq_lt)
      _ = (1 - rq)⁻¹ * (2 : ℝ) ^ (-(N : ℝ) * (q - 1)) := mul_comm _ _
  have hsum : Summable (fun k : ℕ ↦ f (2 ^ N + k)) :=
    summable_of_sum_range_le (fun k ↦ by dsimp [f]; positivity) hbound
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hbound⟩

private theorem summable_and_tsum_succ_of_eq_zero_of_lt_two_pow {term : ℕ → ℝ} {N : ℕ}
    (hzero : ∀ m < 2 ^ N, term m = 0) (htail : Summable (fun k : ℕ ↦ term (2 ^ N + k))) :
    Summable (fun n : ℕ ↦ term (n + 1)) ∧
      (∑' n : ℕ, term (n + 1)) = ∑' k : ℕ, term (2 ^ N + k) := by
  let d : ℕ := 2 ^ N - 1
  have hd_eq : d + 1 = 2 ^ N := Nat.sub_add_cancel Nat.one_le_two_pow
  have hshift_eq : (fun k : ℕ ↦ term ((k + d) + 1)) = fun k : ℕ ↦ term (2 ^ N + k) :=
    funext fun k ↦ by rw [add_assoc, hd_eq, add_comm]
  have hsum_full : Summable (fun n : ℕ ↦ term (n + 1)) :=
    (summable_nat_add_iff d).mp (hshift_eq.symm ▸ htail)
  refine ⟨hsum_full, ?_⟩
  rw [← hsum_full.sum_add_tsum_nat_add d, hshift_eq]
  have hfin : ∑ n ∈ Finset.range d, term (n + 1) = 0 :=
    Finset.sum_eq_zero fun n hn ↦ hzero (n + 1) (by have := Finset.mem_range.mp hn; omega)
  rw [hfin, zero_add]

/-! ### 2. `L_p` Norm Bridges, Constant Atom, Coordinate Swap, and Centered Representative -/

/-- Exact identification of `eLpNorm (partialSum2D M N f) (ENNReal.ofReal p) haarProd ^ p` with
the Bochner integral `ENNReal.ofReal (∫ z, |partialSum2D M N f z| ^ p ∂haarProd)` for `0 < p`. -/
theorem eLpNorm_partialSum2D_rpow_eq_ofReal_integral {p : ℝ} (hp : 0 < p) (M N : ℕ)
    (f : G² → ℝ) :
    eLpNorm (partialSum2D M N f) (ENNReal.ofReal p) haarProd ^ p =
      ENNReal.ofReal (∫ z, |partialSum2D M N f z| ^ p ∂haarProd) := by
  let g : G² → ℝ := fun z ↦ |partialSum2D M N f z| ^ p
  have hg_cont : Continuous g :=
    (continuous_partialSum2D M N f).abs.rpow_const fun _ ↦ .inr hp.le
  have hg_int : Integrable g haarProd :=
    hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
      (measurable_partialSum2D M N f).aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one,
    ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall fun z ↦ by positivity)]
  refine lintegral_congr fun z ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]

/-- Real-valued identification `(eLpNorm (partialSum2D M N f) (ENNReal.ofReal p) haarProd).toReal
^ p = ∫ z, |partialSum2D M N f z| ^ p ∂haarProd` for `0 < p`. -/
theorem eLpNorm_partialSum2D_toReal_rpow {p : ℝ} (hp : 0 < p) (M N : ℕ) (f : G² → ℝ) :
    (eLpNorm (partialSum2D M N f) (ENNReal.ofReal p) haarProd).toReal ^ p =
      ∫ z, |partialSum2D M N f z| ^ p ∂haarProd := by
  rw [ENNReal.toReal_rpow, eLpNorm_partialSum2D_rpow_eq_ofReal_integral hp M N f,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity)]

/-- For `0 < M` and `0 < N`, any function `a` equal to `1` everywhere has rectangular partial sum
`partialSum2D M N a z = 1`. -/
theorem partialSum2D_const_one {M N : ℕ} (hM : 0 < M) (hN : 0 < N) {a : G² → ℝ}
    (ha : ∀ z, a z = 1) (z : G²) : partialSum2D M N a z = 1 := by
  have ha_eq : a = walsh2D 0 0 := funext fun w ↦ (ha w).trans (walsh2D_zero_zero w).symm
  rw [ha_eq, partialSum2D_def, Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj0
      simp [Ne.symm hj0]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hN) hnot
  · intro i _ hi0
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [Ne.symm hi0]
  · intro hnot
    exact absurd (Finset.mem_range.mpr hM) hnot

/-- Coordinate-swap equivariance of diagonal Walsh–Fourier partial sums `partialSum2D m m`. -/
theorem partialSum2D_comp_swap (m : ℕ) (f : G² → ℝ) (z : G²) :
    partialSum2D m m (f ∘ Prod.swap) (Prod.swap z) = partialSum2D m m f z := by
  have hcoeff : ∀ i j : ℕ, walshCoeff2D (f ∘ Prod.swap) i j = walshCoeff2D f j i := by
    intro i j
    rw [walshCoeff2D_def, walshCoeff2D_def, haarProd_def]
    let G : G² → ℝ := fun w ↦ f w * walsh2D j i w
    have hcomp : (fun w : G² ↦ (f ∘ Prod.swap) w * walsh2D i j w) = fun w ↦ G w.swap :=
      funext fun w ↦ by
        simp only [Function.comp_apply, G, walsh2D_def, Prod.fst_swap, Prod.snd_swap, mul_comm]
    rw [hcomp, integral_prod_swap G]
  rw [partialSum2D_def, partialSum2D_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hcoeff i j, walsh2D_def, walsh2D_def, Prod.fst_swap, Prod.snd_swap, mul_comm (walsh i _)]

private theorem partialSum2D_congr_ae {f₁ f₂ : G² → ℝ} (h : f₁ =ᵐ[haarProd] f₂) (M N : ℕ)
    (z : G²) : partialSum2D M N f₁ z = partialSum2D M N f₂ z := by
  rw [partialSum2D_def, partialSum2D_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hc : walshCoeff2D f₁ i j = walshCoeff2D f₂ i j := by
    rw [walshCoeff2D_def, walshCoeff2D_def]
    exact integral_congr_ae (h.mono fun w hw ↦ by dsimp only; rw [hw])
  rw [hc]

private theorem exists_centered_pointwise_rep {p : ℝ} {a : G² → ℝ} (ha : IsMeanZeroAtom p a) :
    ∃ (N : ℕ) (a₁ : G² → ℝ),
      Measurable a₁ ∧
      (∀ w ∉ dyadicSquare N 0, a₁ w = 0) ∧
      (∫ w, a₁ w ∂haarProd = 0) ∧
      (∀ w, |a₁ w| ≤ (4 : ℝ) ^ ((N : ℝ) / p)) ∧
      (∀ m : ℕ, ∫ z, |partialSum2D m m a z| ^ p ∂haarProd =
        ∫ z, |partialSum2D m m a₁ z| ^ p ∂haarProd) := by
  have ha_meas : Measurable a := (isMeanZeroAtom_iff.mp ha).1
  obtain ⟨N, z₀, hsupp, _, hae⟩ := ha.exists_ae_abs_le
  let B : ℝ := (4 : ℝ) ^ ((N : ℝ) / p)
  have hB_nonneg : 0 ≤ B := by positivity
  let a₀ : G² → ℝ := fun w ↦ a (w + z₀)
  have ha₀_meas : Measurable a₀ := ha_meas.comp (continuous_id.add continuous_const).measurable
  have ha₀_supp : ∀ w ∉ dyadicSquare N 0, a₀ w = 0 := fun w hw ↦
    hsupp (w + z₀) (mt (add_mem_dyadicSquare_iff w z₀).mp hw)
  have ha₀_mean : ∫ w, a₀ w ∂haarProd = 0 :=
    (integral_haarProd_add_right a z₀).trans ha.integral_eq_zero
  have ha₀_ae : ∀ᵐ w ∂haarProd, |a₀ w| ≤ B := by
    rw [ae_iff] at hae ⊢
    have hpre : {w : G² | ¬|a₀ w| ≤ B} = (fun w ↦ w + z₀) ⁻¹' {z : G² | ¬|a z| ≤ B} := rfl
    rw [hpre, measure_preimage_add_right]
    exact hae
  let S : Set G² := {w | |a₀ w| ≤ B}
  have hS_meas : MeasurableSet S :=
    measurableSet_le (continuous_abs.measurable.comp ha₀_meas) measurable_const
  let a₁ : G² → ℝ := S.indicator a₀
  have ha₁_ae : a₁ =ᵐ[haarProd] a₀ := ha₀_ae.mono fun w hw ↦ indicator_of_mem hw a₀
  refine ⟨N, a₁, ha₀_meas.indicator hS_meas, ?_, ?_, ?_, ?_⟩
  · intro w hw
    dsimp only [a₁]
    by_cases hwS : w ∈ S
    · rw [indicator_of_mem hwS, ha₀_supp w hw]
    · exact indicator_of_notMem hwS a₀
  · exact (integral_congr_ae ha₁_ae).trans ha₀_mean
  · intro w
    dsimp only [a₁]
    by_cases hwS : w ∈ S
    · rw [indicator_of_mem hwS]
      exact hwS
    · rw [indicator_of_notMem hwS, abs_zero]
      exact hB_nonneg
  · intro m
    have hpt : ∀ z, partialSum2D m m a₁ z = partialSum2D m m a (z + z₀) := fun z ↦
      (partialSum2D_congr_ae ha₁_ae m m z).trans
        (partialSum2D_comp_add_right ha.integrable m m z z₀)
    simp_rw [hpt]
    exact (integral_haarProd_add_right (fun z ↦ |partialSum2D m m a z| ^ p) z₀).symm

/-! ### 3. Four-Region Estimates for Centered Pointwise-Bounded Mean-Zero Atoms -/

private theorem haarReal_dyadicSubgroup (N : ℕ) :
    haar.real (dyadicSubgroup N : Set CantorDyadicGroup) = (2 : ℝ) ^ (-(N : ℝ)) := by
  rw [← dyadicFirstCoset_def, haarReal_dyadicFirstCoset, inv_pow,
    ← Real.rpow_natCast (2 : ℝ) N, Real.rpow_neg two_pos.le]

private theorem haarProdReal_dyadicSquare_zero (N : ℕ) :
    haarProd.real (dyadicSquare N 0) = (4 : ℝ) ^ (-(N : ℝ)) := by
  rw [haarProdReal_dyadicSquare, inv_pow, ← Real.rpow_natCast (4 : ℝ) N,
    Real.rpow_neg (by positivity)]

private theorem four_rpow_eq_two_rpow (x : ℝ) : (4 : ℝ) ^ x = (2 : ℝ) ^ (2 * x) := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le]

private theorem dirichletKernel_two_pow_nonneg (j : ℕ) (x : CantorDyadicGroup) :
    0 ≤ dirichletKernel (2 ^ j) x := by
  rw [dirichletKernel_two_pow]
  split_ifs <;> positivity

private theorem abs_paley_prefix_le (m N : ℕ) (x : CantorDyadicGroup) :
    |∑ j ∈ Finset.range N,
        (binaryDigit m j : ℝ) * walsh (2 ^ j) x * dirichletKernel (2 ^ j) x| ≤
      ∑ j ∈ Finset.range N, dirichletKernel (2 ^ j) x := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul, abs_mul, abs_walsh, mul_one, abs_of_nonneg (dirichletKernel_two_pow_nonneg j x)]
  rcases binaryDigit_eq_zero_or_one m j with h0 | h1
  · rw [h0]
    simp [dirichletKernel_two_pow_nonneg j x]
  · rw [h1]
    simp

section CenteredAtomEstimates

variable {p : ℝ} {N : ℕ} {a₁ : G² → ℝ}

private theorem memLp_of_meas_bdd (hm : Measurable a₁)
    (hbdd : ∀ w, |a₁ w| ≤ (4 : ℝ) ^ ((N : ℝ) / p)) (q : ℝ≥0∞) : MemLp a₁ q haarProd :=
  MemLp.of_bound hm.aestronglyMeasurable ((4 : ℝ) ^ ((N : ℝ) / p))
    (Eventually.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using hbdd z)

private theorem integrable_of_meas_bdd (hm : Measurable a₁)
    (hbdd : ∀ w, |a₁ w| ≤ (4 : ℝ) ^ ((N : ℝ) / p)) : Integrable a₁ haarProd :=
  (memLp_of_meas_bdd hm hbdd 2).integrable one_le_two

private theorem apply_eq_zero_of_fst_notMem
    (hsupp : ∀ w ∉ dyadicSquare N 0, a₁ w = 0) {s t : CantorDyadicGroup}
    (hs : s ∉ dyadicSubgroup N) : a₁ (s, t) = 0 := by
  refine hsupp (s, t) fun hmem ↦ hs ?_
  rw [dyadicSquare_zero_right] at hmem
  exact hmem.1

private theorem apply_eq_zero_of_snd_notMem
    (hsupp : ∀ w ∉ dyadicSquare N 0, a₁ w = 0) {s t : CantorDyadicGroup}
    (ht : t ∉ dyadicSubgroup N) : a₁ (s, t) = 0 := by
  refine hsupp (s, t) fun hmem ↦ ht ?_
  rw [dyadicSquare_zero_right] at hmem
  exact hmem.2

/-! #### Region 4: On-support square `I_N × I_N` (equation (11)) -/

private theorem setIntegral_region4_rpow_le_one (hp0 : 0 < p) (hp1 : p < 1) (hm : Measurable a₁)
    (hsupp : ∀ w ∉ dyadicSquare N 0, a₁ w = 0)
    (hbdd : ∀ w, |a₁ w| ≤ (4 : ℝ) ^ ((N : ℝ) / p)) (m : ℕ) :
    ∫ z in (dyadicSubgroup N : Set CantorDyadicGroup) ×ˢ
        (dyadicSubgroup N : Set CantorDyadicGroup),
      |partialSum2D m m a₁ z| ^ p ∂haarProd ≤ 1 := by
  rw [← dyadicSquare_zero_right]
  let v : G² → ℝ := fun z ↦ (partialSum2D m m a₁ z) ^ 2
  have hv_cont : Continuous v := (continuous_partialSum2D m m a₁).pow 2
  have hv_int : Integrable v haarProd :=
    hv_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hrpow_eq : (fun z ↦ |partialSum2D m m a₁ z| ^ p) = fun z ↦ (v z) ^ (p / 2) :=
    funext fun z ↦ by
      dsimp [v]
      rw [← sq_abs, ← Real.rpow_natCast |partialSum2D m m a₁ z| 2,
        ← Real.rpow_mul (abs_nonneg _)]
      congr 1
      ring
  have hmem2 : MemLp a₁ 2 haarProd := memLp_of_meas_bdd hm hbdd 2
  have ha₁_sq_int : Integrable (fun z ↦ (a₁ z) ^ 2) haarProd := hmem2.integrable_sq
  have hind : (fun z ↦ (a₁ z) ^ 2) = (dyadicSquare N 0).indicator (fun z ↦ (a₁ z) ^ 2) :=
    funext fun z ↦ by
      by_cases hz : z ∈ dyadicSquare N 0
      · exact (indicator_of_mem hz (fun z ↦ (a₁ z) ^ 2)).symm
      · rw [indicator_of_notMem hz, hsupp z hz, sq, mul_zero]
  have hsq_le : ∫ z in dyadicSquare N 0, v z ∂haarProd ≤
      (4 : ℝ) ^ (-(N : ℝ) + 2 * (N : ℝ) / p) := by
    calc
      ∫ z in dyadicSquare N 0, v z ∂haarProd ≤ ∫ z, v z ∂haarProd :=
        setIntegral_le_integral hv_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
      _ ≤ ∫ z, (a₁ z) ^ 2 ∂haarProd := integral_sq_partialSum2D_le hmem2 m m
      _ = ∫ z in dyadicSquare N 0, (a₁ z) ^ 2 ∂haarProd := by
        conv_lhs => rw [hind]
        exact integral_indicator (measurableSet_dyadicSquare N 0)
      _ ≤ ∫ _z in dyadicSquare N 0, ((4 : ℝ) ^ ((N : ℝ) / p)) ^ 2 ∂haarProd :=
        setIntegral_mono_on ha₁_sq_int.integrableOn integrableOn_const
          (measurableSet_dyadicSquare N 0) fun z _ ↦ by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hbdd z) 2
      _ = haarProd.real (dyadicSquare N 0) * ((4 : ℝ) ^ ((N : ℝ) / p)) ^ 2 := by simp
      _ = (4 : ℝ) ^ (-(N : ℝ) + 2 * (N : ℝ) / p) := by
        rw [haarProdReal_dyadicSquare_zero, ← Real.rpow_natCast ((4 : ℝ) ^ ((N : ℝ) / p)) 2,
          ← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity)]
        congr 1; ring
  rw [hrpow_eq]
  calc
    ∫ z in dyadicSquare N 0, (v z) ^ (p / 2) ∂haarProd ≤
        (haarProd.real (dyadicSquare N 0)) ^ (1 - p / 2) *
          (∫ z in dyadicSquare N 0, v z ∂haarProd) ^ (p / 2) :=
      setIntegral_rpow_le (measurableSet_dyadicSquare N 0) (by linarith) (by linarith)
        hv_cont.measurable (fun _ _ ↦ sq_nonneg _) hv_int.integrableOn
    _ ≤ ((4 : ℝ) ^ (-(N : ℝ))) ^ (1 - p / 2) *
          ((4 : ℝ) ^ (-(N : ℝ) + 2 * (N : ℝ) / p)) ^ (p / 2) := by
      rw [haarProdReal_dyadicSquare_zero]; gcongr
    _ = 1 := by
      rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
        ← Real.rpow_add (by positivity)]
      have hexp : -(N : ℝ) * (1 - p / 2) + (-(N : ℝ) + 2 * (N : ℝ) / p) * (p / 2) = 0 := by
        field_simp [hp0.ne']; ring
      rw [hexp, Real.rpow_zero]

private theorem summable_and_tsum_region4 (hp0 : 0 < p) (hp1 : p < 1) (hm : Measurable a₁)
    (hsupp : ∀ w ∉ dyadicSquare N 0, a₁ w = 0)
    (hbdd : ∀ w, |a₁ w| ≤ (4 : ℝ) ^ ((N : ℝ) / p)) :
    let I_N : Set CantorDyadicGroup := (dyadicSubgroup N : Set CantorDyadicGroup)
    let C₄ : ℝ := (1 - (2 : ℝ) ^ (1 - (3 - 2 * p)))⁻¹
    Summable (fun n : ℕ ↦
      (∫ z in I_N ×ˢ I_N, |partialSum2D (n + 1) (n + 1) a₁ z| ^ p ∂haarProd) /
        ((n + 1 : ℝ) ^ (3 - 2 * p))) ∧
      (∑' n : ℕ,
        (∫ z in I_N ×ˢ I_N, |partialSum2D (n + 1) (n + 1) a₁ z| ^ p ∂haarProd) /
          ((n + 1 : ℝ) ^ (3 - 2 * p))) ≤ C₄ := by
  intro I_N C₄
  obtain ⟨hsum_base, htsum_base⟩ :=
    summable_and_tsum_two_pow_add_rpow_inv (q := 3 - 2 * p) (by linarith) 0
  have hbase_eq : (fun k : ℕ ↦ (((2 ^ 0 + k : ℕ) : ℝ) ^ (3 - 2 * p))⁻¹) =
      fun n : ℕ ↦ (((n + 1 : ℝ) ^ (3 - 2 * p)))⁻¹ := funext fun n ↦ by congr 2; norm_num; ring
  rw [hbase_eq] at hsum_base htsum_base
  simp only [Nat.cast_zero, neg_zero, zero_mul, Real.rpow_zero, mul_one] at htsum_base
  have hnonneg : ∀ n : ℕ, 0 ≤
      (∫ z in I_N ×ˢ I_N, |partialSum2D (n + 1) (n + 1) a₁ z| ^ p ∂haarProd) /
        ((n + 1 : ℝ) ^ (3 - 2 * p)) := fun n ↦
    div_nonneg (integral_nonneg fun _ ↦ by positivity) (by positivity)
  have hle : ∀ n : ℕ,
      (∫ z in I_N ×ˢ I_N, |partialSum2D (n + 1) (n + 1) a₁ z| ^ p ∂haarProd) /
        ((n + 1 : ℝ) ^ (3 - 2 * p)) ≤ (((n + 1 : ℝ) ^ (3 - 2 * p)))⁻¹ := fun n ↦ by
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity)
      (setIntegral_region4_rpow_le_one hp0 hp1 hm hsupp hbdd (n + 1))
  have hsum := Summable.of_nonneg_of_le hnonneg hle hsum_base
  exact ⟨hsum, (hsum.tsum_le_tsum hle hsum_base).trans htsum_base⟩

/-! #### Region 2 (`I_Nᶜ × I_N`, equation (9)) and Region 3 (`I_N × I_Nᶜ`, equation (10)) -/

private theorem measurable_and_bdd_partialSumSecond (hm : Measurable a₁)
    (hbdd : ∀ w, |a₁ w| ≤ (4 : ℝ) ^ ((N : ℝ) / p)) (m : ℕ) :
    Measurable (partialSumSecond m a₁) ∧
      ∀ z, |partialSumSecond m a₁ z| ≤ (4 : ℝ) ^ ((N : ℝ) / p) * (m : ℝ) := by
  let F : G² × CantorDyadicGroup → ℝ :=
    fun zt ↦ a₁ (zt.1.1, zt.2) * dirichletKernel m (zt.1.2 + zt.2)
  have hF_meas : Measurable F :=
    (hm.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      ((measurable_dirichletKernel m).comp
        (continuous_fst.snd.add continuous_snd).measurable)
  have heq : partialSumSecond m a₁ = fun z ↦ ∫ t, F (z, t) ∂haar :=
    funext fun z ↦ partialSumSecond_def m a₁ z
  refine ⟨heq ▸ hF_meas.stronglyMeasurable.integral_prod_right'.measurable, fun z ↦ ?_⟩
  rw [partialSumSecond_def, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := (4 : ℝ) ^ ((N : ℝ) / p) * (m : ℝ))
    (Eventually.of_forall fun t ↦ ?_)).trans_eq (by simp)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hbdd (z.1, t)) (abs_dirichletKernel_le m (z.2 + t)) (abs_nonneg _)
    (by positivity)

private theorem partialSum2D_region2_eq (hm : Measurable a₁)
    (hsupp : ∀ w ∉ dyadicSquare N 0, a₁ w = 0)
    (hbdd : ∀ w, |a₁ w| ≤ (4 : ℝ) ^ ((N : ℝ) / p)) (m : ℕ) {x y : CantorDyadicGroup}
    (hx : x ∉ dyadicSubgroup N) :
    partialSum2D m m a₁ (x, y) =
      (walsh m x * ∑ j ∈ Finset.range N,
        (binaryDigit m j : ℝ) * walsh (2 ^ j) x * dirichletKernel (2 ^ j) x) *
        ∫ s, partialSumSecond m a₁ (s, y) * walsh m s ∂haar := by
  have ha₁_int : Integrable a₁ haarProd := integrable_of_meas_bdd hm hbdd
  let K : G² → ℝ := fun w ↦ a₁ w * (dirichletKernel m (x + w.1) * dirichletKernel m (y + w.2))
  have hK_int : Integrable K (haar.prod haar) := by
    rw [← haarProd_def]
    refine MemLp.integrable one_le_two
      (MemLp.of_bound
        (hm.mul (((measurable_dirichletKernel m).comp
            (continuous_const.add continuous_fst).measurable).mul
          ((measurable_dirichletKernel m).comp
            (continuous_const.add continuous_snd).measurable))).aestronglyMeasurable
        ((4 : ℝ) ^ ((N : ℝ) / p) * ((m : ℝ) * (m : ℝ)))
        (Eventually.of_forall fun w ↦ ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul (hbdd w)
      (mul_le_mul (abs_dirichletKernel_le m _) (abs_dirichletKernel_le m _)
        (abs_nonneg _) (Nat.cast_nonneg m))
      (by positivity) (by positivity)
  rw [partialSum2D_eq_integral_dirichletKernel ha₁_int m m (x, y), haarProd_def,
    integral_prod K hK_int]
  have hslice : ∀ s : CantorDyadicGroup, ∫ t, K (s, t) ∂haar =
      (walsh m x * ∑ j ∈ Finset.range N,
          (binaryDigit m j : ℝ) * walsh (2 ^ j) x * dirichletKernel (2 ^ j) x) *
        (partialSumSecond m a₁ (s, y) * walsh m s) := by
    intro s
    have hpull : ∫ t, K (s, t) ∂haar =
        dirichletKernel m (x + s) * partialSumSecond m a₁ (s, y) := by
      rw [partialSumSecond_def, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_); dsimp only [K]; ring
    rw [hpull]
    by_cases hs : s ∈ dyadicSubgroup N
    · rw [dirichletKernel_add_of_notMem_of_mem m hx hs]; ring
    · have hzero : partialSumSecond m a₁ (s, y) = 0 := by
        rw [partialSumSecond_def]; simp [apply_eq_zero_of_fst_notMem hsupp hs]
      rw [hzero]; ring
  simp_rw [hslice, integral_const_mul]

private theorem region2_slice_eq_zero_of_lt_two_pow (hm : Measurable a₁)
    (hsupp : ∀ w ∉ dyadicSquare N 0, a₁ w = 0) (hmean : ∫ w, a₁ w ∂haarProd = 0)
    (hbdd : ∀ w, |a₁ w| ≤ (4 : ℝ) ^ ((N : ℝ) / p)) {m : ℕ} (hm_lt : m < 2 ^ N)
    {y : CantorDyadicGroup} (hy : y ∈ dyadicSubgroup N) :
    ∫ s, partialSumSecond m a₁ (s, y) * walsh m s ∂haar = 0 := by
  have ha₁_int : Integrable a₁ (haar.prod haar) := haarProd_def ▸ integrable_of_meas_bdd hm hbdd
  have hinner : ∀ s : CantorDyadicGroup,
      partialSumSecond m a₁ (s, y) * walsh m s = ∫ t, (m : ℝ) * a₁ (s, t) ∂haar := by
    intro s
    rw [partialSumSecond_def, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    by_cases hst : (s, t) ∈ dyadicSquare N 0
    · rw [dyadicSquare_zero_right] at hst; obtain ⟨hs, ht⟩ := hst
      have hyt : y + t ∈ dyadicSubgroup N := (dyadicSubgroup N).add_mem hy ht
      have hs' : s ∈ dyadicFirstCoset N := by rwa [dyadicFirstCoset_def]
      rw [dirichletKernel_of_mem_dyadicSubgroup hm_lt.le hyt,
        walsh_eq_one_of_mem_dyadicFirstCoset hm_lt hs']; ring
    · rw [hsupp (s, t) hst]; ring
  simp_rw [hinner]
  rw [← integral_prod _ (ha₁_int.const_mul (m : ℝ)), ← haarProd_def, integral_const_mul,
    hmean, mul_zero]

private theorem setIntegral_region2_slice_rpow_le (hp0 : 0 < p) (hp1 : p < 1) (hm : Measurable a₁)
    (hsupp : ∀ w ∉ dyadicSquare N 0, a₁ w = 0)
    (hbdd : ∀ w, |a₁ w| ≤ (4 : ℝ) ^ ((N : ℝ) / p)) (m : ℕ) :
    ∫ y in (dyadicSubgroup N : Set CantorDyadicGroup),
      |∫ s, partialSumSecond m a₁ (s, y) * walsh m s ∂haar| ^ p ∂haar ≤
      (2 : ℝ) ^ ((N : ℝ) * (1 - p)) := by
  let I_N : Set CantorDyadicGroup := (dyadicSubgroup N : Set CantorDyadicGroup)
  have hI_meas : MeasurableSet I_N := measurableSet_dyadicSubgroup N
  obtain ⟨hS2_meas, hS2_bdd⟩ := measurable_and_bdd_partialSumSecond hm hbdd m
  let B₂ : ℝ := (4 : ℝ) ^ ((N : ℝ) / p) * (m : ℝ)
  let gm : CantorDyadicGroup → ℝ := fun y ↦ ∫ s, partialSumSecond m a₁ (s, y) * walsh m s ∂haar
  have hgm_meas : Measurable gm := by
    have hprod : Measurable (fun ys : G² ↦ partialSumSecond m a₁ (ys.2, ys.1) * walsh m ys.2) :=
      (hS2_meas.comp measurable_swap).mul ((measurable_walsh m).comp measurable_snd)
    exact hprod.stronglyMeasurable.integral_prod_right'.measurable
  have hgm_bdd : ∀ y, |gm y| ≤ B₂ := fun y ↦ by
    dsimp [gm]; rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := B₂) (Eventually.of_forall fun s ↦ ?_)).trans_eq
      (by simp)
    rw [Real.norm_eq_abs, abs_mul, abs_walsh, mul_one]; exact hS2_bdd (s, y)
  have hgm_abs_int : Integrable (fun y ↦ |gm y|) haar :=
    (MemLp.of_bound (continuous_abs.measurable.comp hgm_meas).aestronglyMeasurable B₂
      (Eventually.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hgm_bdd y)).integrable
        one_le_two
  have hgm_le_slice : ∀ y, |gm y| ≤ ∫ s in I_N, |partialSumSecond m a₁ (s, y)| ∂haar := by
    intro y
    have hind : (fun s ↦ partialSumSecond m a₁ (s, y) * walsh m s) =
        I_N.indicator (fun s ↦ partialSumSecond m a₁ (s, y) * walsh m s) := funext fun s ↦ by
      by_cases hs : s ∈ I_N
      · exact (indicator_of_mem hs
          (fun s ↦ partialSumSecond m a₁ (s, y) * walsh m s)).symm
      · rw [indicator_of_notMem hs, partialSumSecond_def]
        simp [apply_eq_zero_of_fst_notMem hsupp hs]
    dsimp [gm]; rw [hind, integral_indicator hI_meas, ← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans_eq
      (setIntegral_congr_fun hI_meas fun s _ ↦ by simp [Real.norm_eq_abs])
  have hH_int : Integrable (fun ys : G² ↦ |partialSumSecond m a₁ (ys.2, ys.1)|)
      (haar.prod haar) :=
    (MemLp.of_bound
      (continuous_abs.measurable.comp (hS2_meas.comp measurable_swap)).aestronglyMeasurable B₂
      (Eventually.of_forall fun ys ↦ by simpa [Real.norm_eq_abs] using hS2_bdd _)).integrable
        one_le_two
  have hcs_slice : ∀ s ∈ I_N, ∫ y in I_N, |partialSumSecond m a₁ (s, y)| ∂haar ≤
      (2 : ℝ) ^ (-(N : ℝ) + 2 * (N : ℝ) / p) := by
    intro s _
    let vs : CantorDyadicGroup → ℝ := fun y ↦ (partialSumSecond m a₁ (s, y)) ^ 2
    have hvs_meas : Measurable vs :=
      ((hS2_meas.comp (measurable_const.prodMk measurable_id)).pow_const 2)
    have hvs_int : Integrable vs haar :=
      (MemLp.of_bound (hS2_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        B₂ (Eventually.of_forall fun y ↦ by
          simpa [Real.norm_eq_abs] using hS2_bdd (s, y))).integrable_sq
    have hrpow_half : (fun y ↦ |partialSumSecond m a₁ (s, y)|) = fun y ↦ (vs y) ^ ((1 : ℝ) / 2) :=
      funext fun y ↦ by dsimp [vs]; rw [← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]
    have hslice_a1 : MemLp (fun t ↦ a₁ (s, t)) 2 haar :=
      MemLp.of_bound (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        ((4 : ℝ) ^ ((N : ℝ) / p))
        (Eventually.of_forall fun t ↦ by simpa [Real.norm_eq_abs] using hbdd (s, t))
    have hind_t : (fun t ↦ (a₁ (s, t)) ^ 2) = I_N.indicator (fun t ↦ (a₁ (s, t)) ^ 2) :=
      funext fun t ↦ by
        by_cases ht : t ∈ I_N
        · exact (indicator_of_mem ht (fun t ↦ (a₁ (s, t)) ^ 2)).symm
        · rw [indicator_of_notMem ht, apply_eq_zero_of_snd_notMem hsupp ht, sq, mul_zero]
    have hsq_s : ∫ y in I_N, vs y ∂haar ≤ (2 : ℝ) ^ (-(N : ℝ) + 4 * (N : ℝ) / p) := by
      calc
        ∫ y in I_N, vs y ∂haar ≤ ∫ y, vs y ∂haar :=
          setIntegral_le_integral hvs_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
        _ ≤ ∫ t, (a₁ (s, t)) ^ 2 ∂haar := integral_sq_partialSumSecond_slice_le hslice_a1 m
        _ = ∫ t in I_N, (a₁ (s, t)) ^ 2 ∂haar := by
          conv_lhs => rw [hind_t]; exact integral_indicator hI_meas
        _ ≤ ∫ _t in I_N, ((4 : ℝ) ^ ((N : ℝ) / p)) ^ 2 ∂haar :=
          setIntegral_mono_on hslice_a1.integrable_sq.integrableOn integrableOn_const hI_meas
            fun t _ ↦ by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbdd (s, t)) 2
        _ = haar.real I_N * ((4 : ℝ) ^ ((N : ℝ) / p)) ^ 2 := by simp
        _ = (2 : ℝ) ^ (-(N : ℝ) + 4 * (N : ℝ) / p) := by
          rw [haarReal_dyadicSubgroup, four_rpow_eq_two_rpow,
            ← Real.rpow_natCast ((2 : ℝ) ^ _) 2, ← Real.rpow_mul two_pos.le,
            ← Real.rpow_add two_pos]
          congr 1; ring
    rw [hrpow_half]
    calc
      ∫ y in I_N, (vs y) ^ ((1 : ℝ) / 2) ∂haar ≤
          (haar.real I_N) ^ (1 - (1 : ℝ) / 2) * (∫ y in I_N, vs y ∂haar) ^ ((1 : ℝ) / 2) :=
        setIntegral_rpow_le hI_meas (by norm_num) (by norm_num) hvs_meas
          (fun _ _ ↦ sq_nonneg _) hvs_int.integrableOn
      _ ≤ ((2 : ℝ) ^ (-(N : ℝ))) ^ (1 - (1 : ℝ) / 2) *
            ((2 : ℝ) ^ (-(N : ℝ) + 4 * (N : ℝ) / p)) ^ ((1 : ℝ) / 2) := by
        rw [haarReal_dyadicSubgroup]; gcongr
      _ = (2 : ℝ) ^ (-(N : ℝ) + 2 * (N : ℝ) / p) := by
        rw [← Real.rpow_mul two_pos.le, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
        congr 1; ring
  have hL1_le : ∫ y in I_N, |gm y| ∂haar ≤ (2 : ℝ) ^ (-2 * (N : ℝ) + 2 * (N : ℝ) / p) := by
    have hinner_int : IntegrableOn
        (fun y ↦ ∫ s in I_N, |partialSumSecond m a₁ (s, y)| ∂haar) I_N haar := by
      have h1 := (hH_int.restrict (s := I_N ×ˢ I_N))
      rw [← Measure.prod_restrict] at h1; exact h1.integral_prod_left
    calc
      ∫ y in I_N, |gm y| ∂haar ≤
          ∫ y in I_N, (∫ s in I_N, |partialSumSecond m a₁ (s, y)| ∂haar) ∂haar :=
        setIntegral_mono_on hgm_abs_int.integrableOn hinner_int hI_meas fun y _ ↦ hgm_le_slice y
      _ = ∫ z in I_N ×ˢ I_N, |partialSumSecond m a₁ (z.2, z.1)| ∂(haar.prod haar) :=
        (setIntegral_prod _ hH_int.integrableOn).symm
      _ = ∫ z in I_N ×ˢ I_N, |partialSumSecond m a₁ z| ∂(haar.prod haar) :=
        setIntegral_prod_swap I_N I_N (fun z ↦ |partialSumSecond m a₁ z|)
      _ = ∫ s in I_N, (∫ y in I_N, |partialSumSecond m a₁ (s, y)| ∂haar) ∂haar :=
        setIntegral_prod _ hH_int.swap.integrableOn
      _ ≤ ∫ _s in I_N, (2 : ℝ) ^ (-(N : ℝ) + 2 * (N : ℝ) / p) ∂haar := by
        have hswap_int : IntegrableOn
            (fun s ↦ ∫ y in I_N, |partialSumSecond m a₁ (s, y)| ∂haar) I_N haar := by
          have h1 := (hH_int.swap.restrict (s := I_N ×ˢ I_N))
          rw [← Measure.prod_restrict] at h1; exact h1.integral_prod_left
        exact setIntegral_mono_on hswap_int integrableOn_const hI_meas hcs_slice
      _ = haar.real I_N * (2 : ℝ) ^ (-(N : ℝ) + 2 * (N : ℝ) / p) := by simp
      _ = (2 : ℝ) ^ (-2 * (N : ℝ) + 2 * (N : ℝ) / p) := by
        rw [haarReal_dyadicSubgroup, ← Real.rpow_add two_pos]; congr 1; ring
  calc
    ∫ y in I_N, |gm y| ^ p ∂haar ≤
        (haar.real I_N) ^ (1 - p) * (∫ y in I_N, |gm y| ∂haar) ^ p :=
      setIntegral_rpow_le hI_meas hp0 hp1 (continuous_abs.measurable.comp hgm_meas)
        (fun _ _ ↦ abs_nonneg _) hgm_abs_int.integrableOn
    _ ≤ ((2 : ℝ) ^ (-(N : ℝ))) ^ (1 - p) *
          ((2 : ℝ) ^ (-2 * (N : ℝ) + 2 * (N : ℝ) / p)) ^ p := by
      rw [haarReal_dyadicSubgroup]; gcongr
    _ = (2 : ℝ) ^ ((N : ℝ) * (1 - p)) := by
      rw [← Real.rpow_mul two_pos.le, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
      congr 1; field_simp [hp0.ne']; ring

private theorem summable_and_tsum_region2 (hp0 : 0 < p) (hp1 : p < 1) {c_shell : ℝ}
    (hc_pos : 0 < c_shell)
    (hc_shell : ∀ K : ℕ, ∫ x in (dyadicSubgroup K : Set CantorDyadicGroup)ᶜ,
      (∑ i ∈ Finset.range K, dirichletKernel (2 ^ i) x) ^ p ∂haar ≤ c_shell)
    (hm : Measurable a₁) (hsupp : ∀ w ∉ dyadicSquare N 0, a₁ w = 0)
    (hmean : ∫ w, a₁ w ∂haarProd = 0)
    (hbdd : ∀ w, |a₁ w| ≤ (4 : ℝ) ^ ((N : ℝ) / p)) :
    let I_N : Set CantorDyadicGroup := (dyadicSubgroup N : Set CantorDyadicGroup)
    let C₂ : ℝ := c_shell * (1 - (2 : ℝ) ^ (1 - (3 - 2 * p)))⁻¹
    Summable (fun n : ℕ ↦
      (∫ z in I_Nᶜ ×ˢ I_N, |partialSum2D (n + 1) (n + 1) a₁ z| ^ p ∂haarProd) /
        ((n + 1 : ℝ) ^ (3 - 2 * p))) ∧
      (∑' n : ℕ,
        (∫ z in I_Nᶜ ×ˢ I_N, |partialSum2D (n + 1) (n + 1) a₁ z| ^ p ∂haarProd) /
          ((n + 1 : ℝ) ^ (3 - 2 * p))) ≤ C₂ := by
  intro I_N C₂
  have hI_meas : MeasurableSet I_N := measurableSet_dyadicSubgroup N
  have hR₂_meas : MeasurableSet (I_Nᶜ ×ˢ I_N) := hI_meas.compl.prod hI_meas
  let term : ℕ → ℝ := fun m ↦
    (∫ z in I_Nᶜ ×ˢ I_N, |partialSum2D m m a₁ z| ^ p ∂haarProd) / ((m : ℝ) ^ (3 - 2 * p))
  have hzero_lt : ∀ m < 2 ^ N, term m = 0 := by
    intro m hm_lt
    have hInt0 : ∫ z in I_Nᶜ ×ˢ I_N, |partialSum2D m m a₁ z| ^ p ∂haarProd = 0 := by
      have hcongr : ∫ z in I_Nᶜ ×ˢ I_N, |partialSum2D m m a₁ z| ^ p ∂haarProd =
          ∫ _z in I_Nᶜ ×ˢ I_N, (0 : ℝ) ∂haarProd :=
        setIntegral_congr_fun hR₂_meas fun z hz ↦ by
          rw [show z = (z.1, z.2) from rfl, partialSum2D_region2_eq hm hsupp hbdd m hz.1,
            region2_slice_eq_zero_of_lt_two_pow hm hsupp hmean hbdd hm_lt hz.2, mul_zero,
            abs_zero, Real.zero_rpow hp0.ne']
      rw [hcongr, integral_zero]
    dsimp [term]
    rw [hInt0, zero_div]
  have hInt_le : ∀ m : ℕ, ∫ z in I_Nᶜ ×ˢ I_N, |partialSum2D m m a₁ z| ^ p ∂haarProd ≤
      c_shell * (2 : ℝ) ^ ((N : ℝ) * (1 - p)) := by
    intro m
    let K_N : CantorDyadicGroup → ℝ := fun x ↦ ∑ j ∈ Finset.range N, dirichletKernel (2 ^ j) x
    let gm : CantorDyadicGroup → ℝ := fun y ↦ ∫ s, partialSumSecond m a₁ (s, y) * walsh m s ∂haar
    have hK_nonneg : ∀ x, 0 ≤ K_N x := fun x ↦
      Finset.sum_nonneg fun j _ ↦ dirichletKernel_two_pow_nonneg j x
    have hK_int : Integrable (fun x ↦ (K_N x) ^ p) haar :=
      ((continuous_finsetSum _ fun j _ ↦ continuous_dirichletKernel (2 ^ j)).rpow_const
        fun _ ↦ .inr hp0.le).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    obtain ⟨hS2_meas, hS2_bdd⟩ := measurable_and_bdd_partialSumSecond hm hbdd m
    have hgm_meas : Measurable gm := by
      have hprod : Measurable (fun ys : G² ↦ partialSumSecond m a₁ (ys.2, ys.1) * walsh m ys.2) :=
        (hS2_meas.comp measurable_swap).mul ((measurable_walsh m).comp measurable_snd)
      exact hprod.stronglyMeasurable.integral_prod_right'.measurable
    have hgm_rpow_int : Integrable (fun y ↦ |gm y| ^ p) haar := by
      let B_p : ℝ := ((4 : ℝ) ^ ((N : ℝ) / p) * (m : ℝ)) ^ p
      refine (MemLp.of_bound
        ((continuous_abs.measurable.comp hgm_meas).pow_const p).aestronglyMeasurable B_p
        (Eventually.of_forall fun y ↦ ?_)).integrable one_le_two
      dsimp only [Function.comp_apply]
      rw [Real.norm_of_nonneg (by positivity)]
      refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp0.le
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (C := (4 : ℝ) ^ ((N : ℝ) / p) * (m : ℝ))
        (Eventually.of_forall fun s ↦ ?_)).trans_eq (by simp)
      rw [Real.norm_eq_abs, abs_mul, abs_walsh, mul_one]
      exact hS2_bdd (s, y)
    have hS_int : Integrable (fun z ↦ |partialSum2D m m a₁ z| ^ p) haarProd :=
      ((continuous_partialSum2D m m a₁).abs.rpow_const
        fun _ ↦ .inr hp0.le).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hmaj_int : Integrable (fun z : G² ↦ (K_N z.1) ^ p * |gm z.2| ^ p) haarProd := by
      rw [haarProd_def]
      exact hK_int.mul_prod hgm_rpow_int
    have hpt : ∀ z ∈ I_Nᶜ ×ˢ I_N,
        |partialSum2D m m a₁ z| ^ p ≤ (K_N z.1) ^ p * |gm z.2| ^ p := by
      intro z hz
      rw [← Real.mul_rpow (hK_nonneg z.1) (abs_nonneg _)]
      refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp0.le
      rw [show z = (z.1, z.2) from rfl, partialSum2D_region2_eq hm hsupp hbdd m hz.1,
        abs_mul, abs_mul, abs_walsh, one_mul]
      exact mul_le_mul_of_nonneg_right (abs_paley_prefix_le m N z.1) (abs_nonneg _)
    calc
      ∫ z in I_Nᶜ ×ˢ I_N, |partialSum2D m m a₁ z| ^ p ∂haarProd ≤
          ∫ z in I_Nᶜ ×ˢ I_N, (K_N z.1) ^ p * |gm z.2| ^ p ∂haarProd :=
        setIntegral_mono_on hS_int.integrableOn hmaj_int.integrableOn hR₂_meas hpt
      _ = (∫ x in I_Nᶜ, (K_N x) ^ p ∂haar) * ∫ y in I_N, |gm y| ^ p ∂haar := by
        rw [haarProd_def]
        exact setIntegral_prod_mul (fun x ↦ (K_N x) ^ p) (fun y ↦ |gm y| ^ p) I_Nᶜ I_N
      _ ≤ c_shell * (2 : ℝ) ^ ((N : ℝ) * (1 - p)) :=
        mul_le_mul (hc_shell N) (setIntegral_region2_slice_rpow_le hp0 hp1 hm hsupp hbdd m)
          (setIntegral_nonneg hI_meas fun _ _ ↦ by positivity) hc_pos.le
  obtain ⟨hsum_tail_inv, htsum_tail_inv⟩ :=
    summable_and_tsum_two_pow_add_rpow_inv (q := 3 - 2 * p) (by linarith) N
  have htail_nonneg : ∀ k : ℕ, 0 ≤ term (2 ^ N + k) := fun k ↦
    div_nonneg (integral_nonneg fun _ ↦ by positivity) (by positivity)
  have htail_le : ∀ k : ℕ, term (2 ^ N + k) ≤
      (c_shell * (2 : ℝ) ^ ((N : ℝ) * (1 - p))) *
        (((2 ^ N + k : ℕ) : ℝ) ^ (3 - 2 * p))⁻¹ := fun k ↦ by
    dsimp [term]
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hInt_le (2 ^ N + k)) (by positivity)
  have htail_sum : Summable (fun k : ℕ ↦ term (2 ^ N + k)) :=
    Summable.of_nonneg_of_le htail_nonneg htail_le (hsum_tail_inv.mul_left _)
  obtain ⟨hsum_full, htsum_eq⟩ :=
    summable_and_tsum_succ_of_eq_zero_of_lt_two_pow hzero_lt htail_sum
  have hcast_eq : (fun n : ℕ ↦
      (∫ z in I_Nᶜ ×ˢ I_N, |partialSum2D (n + 1) (n + 1) a₁ z| ^ p ∂haarProd) /
        ((n + 1 : ℝ) ^ (3 - 2 * p))) = fun n : ℕ ↦ term (n + 1) :=
    funext fun n ↦ by dsimp [term]; push_cast; rfl
  rw [hcast_eq]
  refine ⟨hsum_full, ?_⟩
  rw [htsum_eq]
  calc
    (∑' k : ℕ, term (2 ^ N + k)) ≤
        (c_shell * (2 : ℝ) ^ ((N : ℝ) * (1 - p))) *
          ∑' k : ℕ, (((2 ^ N + k : ℕ) : ℝ) ^ (3 - 2 * p))⁻¹ := by
      rw [← tsum_mul_left]
      exact htail_sum.tsum_le_tsum htail_le (hsum_tail_inv.mul_left _)
    _ ≤ (c_shell * (2 : ℝ) ^ ((N : ℝ) * (1 - p))) *
          ((1 - (2 : ℝ) ^ (1 - (3 - 2 * p)))⁻¹ * (2 : ℝ) ^ (-(N : ℝ) * (3 - 2 * p - 1))) := by
      gcongr
    _ = C₂ * (2 : ℝ) ^ (-(N : ℝ) * (1 - p)) := by
      dsimp [C₂]
      have hmul : (c_shell * (2 : ℝ) ^ ((N : ℝ) * (1 - p))) *
          ((1 - (2 : ℝ) ^ (1 - (3 - 2 * p)))⁻¹ * (2 : ℝ) ^ (-(N : ℝ) * (3 - 2 * p - 1))) =
          (c_shell * (1 - (2 : ℝ) ^ (1 - (3 - 2 * p)))⁻¹) *
            ((2 : ℝ) ^ ((N : ℝ) * (1 - p)) * (2 : ℝ) ^ (-(N : ℝ) * (3 - 2 * p - 1))) := by ring
      rw [hmul, ← Real.rpow_add two_pos]
      congr 2
      ring
    _ ≤ C₂ * 1 := by
      have hC₂_pos : 0 < C₂ := by
        dsimp [C₂]
        have hr_lt : (2 : ℝ) ^ (1 - (3 - 2 * p)) < 1 :=
          Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
        exact mul_pos hc_pos (inv_pos.mpr (sub_pos.mpr hr_lt))
      refine mul_le_mul_of_nonneg_left ?_ hC₂_pos.le
      rw [← Real.rpow_zero (2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg N)) (by linarith))
    _ = C₂ := mul_one C₂

private theorem summable_and_tsum_region3 (hp0 : 0 < p) (hp1 : p < 1) {c_shell : ℝ}
    (hc_pos : 0 < c_shell)
    (hc_shell : ∀ K : ℕ, ∫ x in (dyadicSubgroup K : Set CantorDyadicGroup)ᶜ,
      (∑ i ∈ Finset.range K, dirichletKernel (2 ^ i) x) ^ p ∂haar ≤ c_shell)
    (hm : Measurable a₁) (hsupp : ∀ w ∉ dyadicSquare N 0, a₁ w = 0)
    (hmean : ∫ w, a₁ w ∂haarProd = 0)
    (hbdd : ∀ w, |a₁ w| ≤ (4 : ℝ) ^ ((N : ℝ) / p)) :
    let I_N : Set CantorDyadicGroup := (dyadicSubgroup N : Set CantorDyadicGroup)
    let C₂ : ℝ := c_shell * (1 - (2 : ℝ) ^ (1 - (3 - 2 * p)))⁻¹
    Summable (fun n : ℕ ↦
      (∫ z in I_N ×ˢ I_Nᶜ, |partialSum2D (n + 1) (n + 1) a₁ z| ^ p ∂haarProd) /
        ((n + 1 : ℝ) ^ (3 - 2 * p))) ∧
      (∑' n : ℕ,
        (∫ z in I_N ×ˢ I_Nᶜ, |partialSum2D (n + 1) (n + 1) a₁ z| ^ p ∂haarProd) /
          ((n + 1 : ℝ) ^ (3 - 2 * p))) ≤ C₂ := by
  intro I_N C₂
  let b₁ : G² → ℝ := a₁ ∘ Prod.swap
  have hb₁_meas : Measurable b₁ := hm.comp measurable_swap
  have hb₁_supp : ∀ w ∉ dyadicSquare N 0, b₁ w = 0 := fun w hw ↦
    hsupp w.swap fun hsw ↦ hw (by rw [dyadicSquare_zero_right] at hsw ⊢; exact ⟨hsw.2, hsw.1⟩)
  have hb₁_mean : ∫ w, b₁ w ∂haarProd = 0 := by
    rw [haarProd_def, show b₁ = fun w ↦ a₁ w.swap from rfl, integral_prod_swap, ← haarProd_def,
      hmean]
  have hb₁_bdd : ∀ w, |b₁ w| ≤ (4 : ℝ) ^ ((N : ℝ) / p) := fun w ↦ hbdd w.swap
  have hswap_eq : ∀ m : ℕ, ∫ z in I_N ×ˢ I_Nᶜ, |partialSum2D m m a₁ z| ^ p ∂haarProd =
      ∫ z in I_Nᶜ ×ˢ I_N, |partialSum2D m m b₁ z| ^ p ∂haarProd := fun m ↦ by
    rw [haarProd_def, ← setIntegral_prod_swap I_N I_Nᶜ (fun z ↦ |partialSum2D m m a₁ z| ^ p),
      ← haarProd_def]
    refine setIntegral_congr_fun
      ((measurableSet_dyadicSubgroup N).compl.prod (measurableSet_dyadicSubgroup N)) fun z _ ↦ ?_
    rw [← partialSum2D_comp_swap m b₁ z]
    have hb₁_invol : b₁ ∘ Prod.swap = a₁ := funext fun w ↦ rfl
    rw [hb₁_invol]
  simp_rw [hswap_eq]
  exact summable_and_tsum_region2 hp0 hp1 hc_pos hc_shell hb₁_meas hb₁_supp hb₁_mean hb₁_bdd

/-! #### Region 1: Off-support rectangle `I_Nᶜ × I_Nᶜ` (equation (8)) -/

private noncomputable def diagCorr (a₁ : G² → ℝ) (τ : CantorDyadicGroup) : ℝ :=
  ∫ t, a₁ (t + τ, t) ∂haar

private theorem measurable_and_bdd_diagCorr (hm : Measurable a₁)
    (hsupp : ∀ w ∉ dyadicSquare N 0, a₁ w = 0)
    (hbdd : ∀ w, |a₁ w| ≤ (4 : ℝ) ^ ((N : ℝ) / p)) :
    Measurable (diagCorr a₁) ∧
      (∀ τ ∉ dyadicSubgroup N, diagCorr a₁ τ = 0) ∧
      (∀ τ, |diagCorr a₁ τ| ≤ (2 : ℝ) ^ (-(N : ℝ) + 2 * (N : ℝ) / p)) := by
  have hjoint : Measurable (fun τt : G² ↦ a₁ (τt.2 + τt.1, τt.2)) :=
    hm.comp ((continuous_snd.add continuous_fst).measurable.prodMk measurable_snd)
  have hmeas : Measurable (diagCorr a₁) :=
    hjoint.stronglyMeasurable.integral_prod_right'.measurable
  have hzero_out : ∀ τ ∉ dyadicSubgroup N, diagCorr a₁ τ = 0 := by
    intro τ hτ
    have hpt0 : ∀ t, a₁ (t + τ, t) = 0 := fun t ↦
      hsupp (t + τ, t) fun hmem ↦ by
        rw [dyadicSquare_zero_right] at hmem
        have hτ_mem : τ ∈ dyadicSubgroup N := by
          have hsum := (dyadicSubgroup N).add_mem hmem.2 hmem.1
          rw [← add_assoc, CantorDyadicGroup.add_self, zero_add] at hsum
          exact hsum
        exact hτ hτ_mem
    change ∫ t, a₁ (t + τ, t) ∂haar = 0
    simp [hpt0]
  refine ⟨hmeas, hzero_out, fun τ ↦ ?_⟩
  let I_N : Set CantorDyadicGroup := (dyadicSubgroup N : Set CantorDyadicGroup)
  have hI_meas : MeasurableSet I_N := measurableSet_dyadicSubgroup N
  have hind : (fun t ↦ a₁ (t + τ, t)) = I_N.indicator (fun t ↦ a₁ (t + τ, t)) :=
    funext fun t ↦ by
      by_cases ht : t ∈ I_N
      · exact (indicator_of_mem ht (fun t ↦ a₁ (t + τ, t))).symm
      · rw [indicator_of_notMem ht, apply_eq_zero_of_snd_notMem hsupp ht]
  have hslice_int : Integrable (fun t ↦ a₁ (t + τ, t)) haar :=
    (MemLp.of_bound
      (hm.comp ((continuous_id.add continuous_const).measurable.prodMk
        measurable_id)).aestronglyMeasurable ((4 : ℝ) ^ ((N : ℝ) / p))
      (Eventually.of_forall fun t ↦ by simpa [Real.norm_eq_abs] using hbdd _)).integrable
        one_le_two
  change |∫ t, a₁ (t + τ, t) ∂haar| ≤ (2 : ℝ) ^ (-(N : ℝ) + 2 * (N : ℝ) / p)
  rw [hind, integral_indicator hI_meas, ← Real.norm_eq_abs]
  calc
    ‖∫ t in I_N, a₁ (t + τ, t) ∂haar‖ ≤ ∫ t in I_N, ‖a₁ (t + τ, t)‖ ∂haar :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ _t in I_N, (4 : ℝ) ^ ((N : ℝ) / p) ∂haar :=
      setIntegral_mono_on hslice_int.norm.integrableOn integrableOn_const hI_meas fun t _ ↦ by
        rw [Real.norm_eq_abs]
        exact hbdd (t + τ, t)
    _ = haar.real I_N * (4 : ℝ) ^ ((N : ℝ) / p) := by simp
    _ = (2 : ℝ) ^ (-(N : ℝ) + 2 * (N : ℝ) / p) := by
      rw [haarReal_dyadicSubgroup, four_rpow_eq_two_rpow, ← Real.rpow_add two_pos]
      congr 1
      ring

private theorem walshCoeff_diagCorr_eq (hm : Measurable a₁)
    (hbdd : ∀ w, |a₁ w| ≤ (4 : ℝ) ^ ((N : ℝ) / p)) (m : ℕ) :
    walshCoeff (diagCorr a₁) m = ∫ w, a₁ w * walsh m (w.1 + w.2) ∂haarProd := by
  let F : CantorDyadicGroup → CantorDyadicGroup → ℝ := fun τ t ↦ a₁ (t + τ, t) * walsh m τ
  have hF_int : Integrable (uncurry F) (haar.prod haar) :=
    (MemLp.of_bound
      ((hm.comp ((continuous_snd.add continuous_fst).measurable.prodMk measurable_snd)).mul
        ((measurable_walsh m).comp measurable_fst)).aestronglyMeasurable
      ((4 : ℝ) ^ ((N : ℝ) / p))
      (Eventually.of_forall fun z ↦ by
        change |a₁ (z.2 + z.1, z.2) * walsh m z.1| ≤ (4 : ℝ) ^ ((N : ℝ) / p)
        rw [abs_mul, abs_walsh, mul_one]
        exact hbdd _)).integrable one_le_two
  have ha₁w_int : Integrable (fun w : G² ↦ a₁ w * walsh m (w.1 + w.2)) (haar.prod haar) :=
    (MemLp.of_bound
      (hm.mul ((measurable_walsh m).comp
        (continuous_fst.add continuous_snd).measurable)).aestronglyMeasurable
      ((4 : ℝ) ^ ((N : ℝ) / p))
      (Eventually.of_forall fun w ↦ by
        change |a₁ w * walsh m (w.1 + w.2)| ≤ (4 : ℝ) ^ ((N : ℝ) / p)
        rw [abs_mul, abs_walsh, mul_one]
        exact hbdd w)).integrable one_le_two
  rw [walshCoeff_def]
  have hpull : (fun τ ↦ diagCorr a₁ τ * walsh m τ) = fun τ ↦ ∫ t, F τ t ∂haar :=
    funext fun τ ↦ (integral_mul_const (walsh m τ) (fun t ↦ a₁ (t + τ, t))).symm
  rw [hpull, integral_integral_swap hF_int]
  have hshift : ∀ t, ∫ τ, F τ t ∂haar = ∫ s, a₁ (s, t) * walsh m (s + t) ∂haar := by
    intro t
    let gt : CantorDyadicGroup → ℝ := fun s ↦ a₁ (s, t) * walsh m (s + t)
    have hgt : (fun τ ↦ F τ t) = fun τ ↦ gt (t + τ) := funext fun τ ↦ by
      dsimp only [F, gt]
      have hcancel : (t + τ) + t = τ := by
        rw [add_right_comm, CantorDyadicGroup.add_self, zero_add]
      rw [hcancel]
    rw [hgt, integral_add_left_eq_self gt t]
  simp_rw [hshift]
  rw [← integral_prod_symm _ ha₁w_int, ← haarProd_def]

private theorem walshCoeff_diagCorr_eq_zero_of_lt_two_pow (hm : Measurable a₁)
    (hsupp : ∀ w ∉ dyadicSquare N 0, a₁ w = 0) (hmean : ∫ w, a₁ w ∂haarProd = 0)
    (hbdd : ∀ w, |a₁ w| ≤ (4 : ℝ) ^ ((N : ℝ) / p)) {m : ℕ} (hm_lt : m < 2 ^ N) :
    walshCoeff (diagCorr a₁) m = 0 := by
  rw [walshCoeff_diagCorr_eq hm hbdd m]
  have hcongr : (fun w : G² ↦ a₁ w * walsh m (w.1 + w.2)) = a₁ := funext fun w ↦ by
    by_cases hw : w ∈ dyadicSquare N 0
    · rw [dyadicSquare_zero_right] at hw
      obtain ⟨hw1, hw2⟩ := hw
      have hsum : w.1 + w.2 ∈ dyadicFirstCoset N := by
        rw [dyadicFirstCoset_def]
        exact (dyadicSubgroup N).add_mem hw1 hw2
      rw [walsh_eq_one_of_mem_dyadicFirstCoset hm_lt hsum, mul_one]
    · rw [hsupp w hw, zero_mul]
  rw [hcongr, hmean]

private theorem partialSum2D_region1_eq (hm : Measurable a₁)
    (hsupp : ∀ w ∉ dyadicSquare N 0, a₁ w = 0)
    (hbdd : ∀ w, |a₁ w| ≤ (4 : ℝ) ^ ((N : ℝ) / p)) (m : ℕ) {x y : CantorDyadicGroup}
    (hx : x ∉ dyadicSubgroup N) (hy : y ∉ dyadicSubgroup N) :
    partialSum2D m m a₁ (x, y) =
      (walsh m (x + y) *
        (∑ i ∈ Finset.range N,
          (binaryDigit m i : ℝ) * walsh (2 ^ i) x * dirichletKernel (2 ^ i) x) *
        (∑ j ∈ Finset.range N,
          (binaryDigit m j : ℝ) * walsh (2 ^ j) y * dirichletKernel (2 ^ j) y)) *
        walshCoeff (diagCorr a₁) m := by
  rw [partialSum2D_eq_integral_dirichletKernel (integrable_of_meas_bdd hm hbdd) m m (x, y),
    walshCoeff_diagCorr_eq hm hbdd m, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  dsimp only
  by_cases hw : w ∈ dyadicSquare N 0
  · rw [dyadicSquare_zero_right] at hw
    obtain ⟨hw1, hw2⟩ := hw
    rw [dirichletKernel_add_of_notMem_of_mem m hx hw1,
      dirichletKernel_add_of_notMem_of_mem m hy hw2, walsh_add, walsh_add]
    ring
  · rw [hsupp w hw]
    ring

private theorem summable_and_tsum_region1 (hp0 : 0 < p) (hp1 : p < 1) {c_shell : ℝ}
    (hc_pos : 0 < c_shell)
    (hc_shell : ∀ K : ℕ, ∫ x in (dyadicSubgroup K : Set CantorDyadicGroup)ᶜ,
      (∑ i ∈ Finset.range K, dirichletKernel (2 ^ i) x) ^ p ∂haar ≤ c_shell)
    (hm : Measurable a₁) (hsupp : ∀ w ∉ dyadicSquare N 0, a₁ w = 0)
    (hmean : ∫ w, a₁ w ∂haarProd = 0)
    (hbdd : ∀ w, |a₁ w| ≤ (4 : ℝ) ^ ((N : ℝ) / p)) :
    let I_N : Set CantorDyadicGroup := (dyadicSubgroup N : Set CantorDyadicGroup)
    let q' : ℝ := (3 - 2 * p) * 2 / (2 - p)
    let C₁ : ℝ := c_shell ^ 2 * ((1 - (2 : ℝ) ^ (1 - q'))⁻¹) ^ ((2 - p) / 2)
    Summable (fun n : ℕ ↦
      (∫ z in I_Nᶜ ×ˢ I_Nᶜ, |partialSum2D (n + 1) (n + 1) a₁ z| ^ p ∂haarProd) /
        ((n + 1 : ℝ) ^ (3 - 2 * p))) ∧
      (∑' n : ℕ,
        (∫ z in I_Nᶜ ×ˢ I_Nᶜ, |partialSum2D (n + 1) (n + 1) a₁ z| ^ p ∂haarProd) /
          ((n + 1 : ℝ) ^ (3 - 2 * p))) ≤ C₁ := by
  intro I_N q' C₁
  have hI_meas : MeasurableSet I_N := measurableSet_dyadicSubgroup N
  have hR₁_meas : MeasurableSet (I_Nᶜ ×ˢ I_Nᶜ) := hI_meas.compl.prod hI_meas.compl
  obtain ⟨hΨ_meas, hΨ_supp, hΨ_bdd⟩ := measurable_and_bdd_diagCorr hm hsupp hbdd
  have hΨ_mem2 : MemLp (diagCorr a₁) 2 haar :=
    MemLp.of_bound hΨ_meas.aestronglyMeasurable ((2 : ℝ) ^ (-(N : ℝ) + 2 * (N : ℝ) / p))
      (Eventually.of_forall fun τ ↦ by simpa [Real.norm_eq_abs] using hΨ_bdd τ)
  let term : ℕ → ℝ := fun m ↦
    (∫ z in I_Nᶜ ×ˢ I_Nᶜ, |partialSum2D m m a₁ z| ^ p ∂haarProd) / ((m : ℝ) ^ (3 - 2 * p))
  have hzero_lt : ∀ m < 2 ^ N, term m = 0 := by
    intro m hm_lt
    have hInt0 : ∫ z in I_Nᶜ ×ˢ I_Nᶜ, |partialSum2D m m a₁ z| ^ p ∂haarProd = 0 := by
      have hcongr : ∫ z in I_Nᶜ ×ˢ I_Nᶜ, |partialSum2D m m a₁ z| ^ p ∂haarProd =
          ∫ _z in I_Nᶜ ×ˢ I_Nᶜ, (0 : ℝ) ∂haarProd :=
        setIntegral_congr_fun hR₁_meas fun z hz ↦ by
          rw [show z = (z.1, z.2) from rfl, partialSum2D_region1_eq hm hsupp hbdd m hz.1 hz.2,
            walshCoeff_diagCorr_eq_zero_of_lt_two_pow hm hsupp hmean hbdd hm_lt, mul_zero,
            abs_zero, Real.zero_rpow hp0.ne']
      rw [hcongr, integral_zero]
    dsimp [term]
    rw [hInt0, zero_div]
  have hInt_le : ∀ m : ℕ, ∫ z in I_Nᶜ ×ˢ I_Nᶜ, |partialSum2D m m a₁ z| ^ p ∂haarProd ≤
      c_shell ^ 2 * |walshCoeff (diagCorr a₁) m| ^ p := by
    intro m
    let K_N : CantorDyadicGroup → ℝ := fun x ↦ ∑ j ∈ Finset.range N, dirichletKernel (2 ^ j) x
    have hK_nonneg : ∀ x, 0 ≤ K_N x := fun x ↦
      Finset.sum_nonneg fun j _ ↦ dirichletKernel_two_pow_nonneg j x
    have hK_int : Integrable (fun x ↦ (K_N x) ^ p) haar :=
      ((continuous_finsetSum _ fun j _ ↦ continuous_dirichletKernel (2 ^ j)).rpow_const
        fun _ ↦ .inr hp0.le).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hS_int : Integrable (fun z ↦ |partialSum2D m m a₁ z| ^ p) haarProd :=
      ((continuous_partialSum2D m m a₁).abs.rpow_const
        fun _ ↦ .inr hp0.le).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hmaj_int : Integrable
        (fun z : G² ↦ (K_N z.1) ^ p * ((K_N z.2) ^ p * |walshCoeff (diagCorr a₁) m| ^ p))
        haarProd := by
      rw [haarProd_def]
      exact hK_int.mul_prod (hK_int.mul_const _)
    have hpt : ∀ z ∈ I_Nᶜ ×ˢ I_Nᶜ, |partialSum2D m m a₁ z| ^ p ≤
        (K_N z.1) ^ p * ((K_N z.2) ^ p * |walshCoeff (diagCorr a₁) m| ^ p) := by
      intro z hz
      rw [← Real.mul_rpow (hK_nonneg z.2) (abs_nonneg _),
        ← Real.mul_rpow (hK_nonneg z.1) (mul_nonneg (hK_nonneg z.2) (abs_nonneg _)), ← mul_assoc]
      refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp0.le
      rw [show z = (z.1, z.2) from rfl, partialSum2D_region1_eq hm hsupp hbdd m hz.1 hz.2,
        abs_mul, abs_mul, abs_mul, abs_walsh, one_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (abs_paley_prefix_le m N z.1) (abs_paley_prefix_le m N z.2)
          (abs_nonneg _) (hK_nonneg z.1))
        (abs_nonneg _)
    calc
      ∫ z in I_Nᶜ ×ˢ I_Nᶜ, |partialSum2D m m a₁ z| ^ p ∂haarProd ≤
          ∫ z in I_Nᶜ ×ˢ I_Nᶜ,
            (K_N z.1) ^ p * ((K_N z.2) ^ p * |walshCoeff (diagCorr a₁) m| ^ p) ∂haarProd :=
        setIntegral_mono_on hS_int.integrableOn hmaj_int.integrableOn hR₁_meas hpt
      _ = (∫ x in I_Nᶜ, (K_N x) ^ p ∂haar) *
            ((∫ y in I_Nᶜ, (K_N y) ^ p ∂haar) * |walshCoeff (diagCorr a₁) m| ^ p) := by
        rw [haarProd_def]
        exact (setIntegral_prod_mul (fun x ↦ (K_N x) ^ p)
          (fun y ↦ (K_N y) ^ p * |walshCoeff (diagCorr a₁) m| ^ p) I_Nᶜ I_Nᶜ).trans
          (congrArg _ (integral_mul_const _ _))
      _ ≤ c_shell * (c_shell * |walshCoeff (diagCorr a₁) m| ^ p) := by
        have hKp_nonneg : 0 ≤ ∫ y in I_Nᶜ, (K_N y) ^ p ∂haar :=
          setIntegral_nonneg hI_meas.compl fun y _ ↦ Real.rpow_nonneg (hK_nonneg y) p
        exact mul_le_mul (hc_shell N)
          (mul_le_mul_of_nonneg_right (hc_shell N) (by positivity))
          (mul_nonneg hKp_nonneg (by positivity)) hc_pos.le
      _ = c_shell ^ 2 * |walshCoeff (diagCorr a₁) m| ^ p := by ring
  have h2mp_pos : 0 < 2 - p := by linarith
  have hq'_sub : q' - 1 = (4 - 3 * p) / (2 - p) := by
    dsimp [q']
    field_simp [h2mp_pos.ne']
    ring
  have hq'_gt : 1 < q' := by
    have hpos : 0 < q' - 1 := by rw [hq'_sub]; exact div_pos (by linarith) h2mp_pos
    linarith
  let u : ℕ → ℝ := fun k ↦ (walshCoeff (diagCorr a₁) (2 ^ N + k)) ^ 2
  let v : ℕ → ℝ := fun k ↦ (((2 ^ N + k : ℕ) : ℝ) ^ q')⁻¹
  have hu_sum : Summable u :=
    (summable_sq_walshCoeff hΨ_mem2).comp_injective (add_right_injective (2 ^ N))
  obtain ⟨hv_sum, hv_tsum⟩ := summable_and_tsum_two_pow_add_rpow_inv hq'_gt N
  obtain ⟨huv_sum, huv_tsum⟩ := summable_and_tsum_rpow_mul_le (fun _ ↦ sq_nonneg _)
    (fun k ↦ inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg (2 ^ N + k)) q')) hu_sum hv_sum
    (w₁ := p / 2) (w₂ := (2 - p) / 2) (by linarith) (by linarith) (by ring)
  have huv_eq : (fun k : ℕ ↦ (u k) ^ (p / 2) * (v k) ^ ((2 - p) / 2)) =
      fun k : ℕ ↦ |walshCoeff (diagCorr a₁) (2 ^ N + k)| ^ p *
        (((2 ^ N + k : ℕ) : ℝ) ^ (3 - 2 * p))⁻¹ := funext fun k ↦ by
    dsimp [u, v]
    have h1 : ((walshCoeff (diagCorr a₁) (2 ^ N + k)) ^ 2) ^ (p / 2) =
        |walshCoeff (diagCorr a₁) (2 ^ N + k)| ^ p := by
      rw [← sq_abs, ← Real.rpow_natCast |walshCoeff (diagCorr a₁) (2 ^ N + k)| 2,
        ← Real.rpow_mul (abs_nonneg _)]
      congr 1
      ring
    have h2 : ((((2 ^ N + k : ℕ) : ℝ) ^ q')⁻¹) ^ ((2 - p) / 2) =
        (((2 ^ N + k : ℕ) : ℝ) ^ (3 - 2 * p))⁻¹ := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_mul (by positivity)]
      congr 2
      dsimp [q']
      field_simp [h2mp_pos.ne']
    rw [h1, h2]
  rw [huv_eq] at huv_sum huv_tsum
  have hu_tsum_le : (∑' k, u k) ≤ (2 : ℝ) ^ (-3 * (N : ℝ) + 4 * (N : ℝ) / p) := by
    have hind_Ψ : (fun τ ↦ (diagCorr a₁ τ) ^ 2) = I_N.indicator (fun τ ↦ (diagCorr a₁ τ) ^ 2) :=
      funext fun τ ↦ by
        by_cases hτ : τ ∈ I_N
        · exact (indicator_of_mem hτ (fun τ ↦ (diagCorr a₁ τ) ^ 2)).symm
        · rw [indicator_of_notMem hτ, hΨ_supp τ hτ, sq, mul_zero]
    calc
      (∑' k, u k) ≤ ∑' m, (walshCoeff (diagCorr a₁) m) ^ 2 := by
        refine hu_sum.tsum_le_of_sum_range_le fun M ↦ ?_
        have himg : ∑ k ∈ Finset.range M, u k =
            ∑ m ∈ (Finset.range M).image (2 ^ N + ·), (walshCoeff (diagCorr a₁) m) ^ 2 := by
          rw [Finset.sum_image fun _ _ _ _ h ↦ add_left_cancel h]
        rw [himg]
        exact (summable_sq_walshCoeff hΨ_mem2).sum_le_tsum _ fun _ _ ↦ sq_nonneg _
      _ ≤ ∫ τ, (diagCorr a₁ τ) ^ 2 ∂haar := tsum_sq_walshCoeff_le_integral_sq hΨ_mem2
      _ = ∫ τ in I_N, (diagCorr a₁ τ) ^ 2 ∂haar := by
        conv_lhs => rw [hind_Ψ]
        exact integral_indicator hI_meas
      _ ≤ ∫ _τ in I_N, ((2 : ℝ) ^ (-(N : ℝ) + 2 * (N : ℝ) / p)) ^ 2 ∂haar :=
        setIntegral_mono_on hΨ_mem2.integrable_sq.integrableOn integrableOn_const hI_meas
          fun τ _ ↦ by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hΨ_bdd τ) 2
      _ = haar.real I_N * ((2 : ℝ) ^ (-(N : ℝ) + 2 * (N : ℝ) / p)) ^ 2 := by simp
      _ = (2 : ℝ) ^ (-3 * (N : ℝ) + 4 * (N : ℝ) / p) := by
        rw [haarReal_dyadicSubgroup, ← Real.rpow_natCast ((2 : ℝ) ^ _) 2,
          ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
        congr 1
        ring
  have htail_nonneg : ∀ k : ℕ, 0 ≤ term (2 ^ N + k) := fun k ↦
    div_nonneg (integral_nonneg fun _ ↦ by positivity) (by positivity)
  have htail_le : ∀ k : ℕ, term (2 ^ N + k) ≤
      c_shell ^ 2 * (|walshCoeff (diagCorr a₁) (2 ^ N + k)| ^ p *
        (((2 ^ N + k : ℕ) : ℝ) ^ (3 - 2 * p))⁻¹) := fun k ↦ by
    dsimp [term]
    rw [div_eq_mul_inv, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hInt_le (2 ^ N + k)) (by positivity)
  have htail_sum : Summable (fun k : ℕ ↦ term (2 ^ N + k)) :=
    Summable.of_nonneg_of_le htail_nonneg htail_le (huv_sum.mul_left _)
  obtain ⟨hsum_full, htsum_eq⟩ :=
    summable_and_tsum_succ_of_eq_zero_of_lt_two_pow hzero_lt htail_sum
  have hcast_eq : (fun n : ℕ ↦
      (∫ z in I_Nᶜ ×ˢ I_Nᶜ, |partialSum2D (n + 1) (n + 1) a₁ z| ^ p ∂haarProd) /
        ((n + 1 : ℝ) ^ (3 - 2 * p))) = fun n : ℕ ↦ term (n + 1) :=
    funext fun n ↦ by dsimp [term]; push_cast; rfl
  rw [hcast_eq]
  refine ⟨hsum_full, ?_⟩
  rw [htsum_eq]
  calc
    (∑' k : ℕ, term (2 ^ N + k)) ≤
        c_shell ^ 2 * ∑' k : ℕ, |walshCoeff (diagCorr a₁) (2 ^ N + k)| ^ p *
          (((2 ^ N + k : ℕ) : ℝ) ^ (3 - 2 * p))⁻¹ := by
      rw [← tsum_mul_left]
      exact htail_sum.tsum_le_tsum htail_le (huv_sum.mul_left _)
    _ ≤ c_shell ^ 2 * ((∑' k, u k) ^ (p / 2) * (∑' k, v k) ^ ((2 - p) / 2)) := by
      gcongr
    _ ≤ c_shell ^ 2 *
          (((2 : ℝ) ^ (-3 * (N : ℝ) + 4 * (N : ℝ) / p)) ^ (p / 2) *
            ((1 - (2 : ℝ) ^ (1 - q'))⁻¹ * (2 : ℝ) ^ (-(N : ℝ) * (q' - 1))) ^ ((2 - p) / 2)) := by
      have hu_nonneg : 0 ≤ ∑' k, u k := tsum_nonneg fun _ ↦ sq_nonneg _
      have hv_nonneg : 0 ≤ ∑' k, v k :=
        tsum_nonneg fun k ↦ inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg (2 ^ N + k)) q')
      gcongr
    _ = C₁ := by
      have hcq_pos : 0 ≤ (1 - (2 : ℝ) ^ (1 - q'))⁻¹ := by
        have hr_lt : (2 : ℝ) ^ (1 - q') < 1 :=
          Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
        exact (inv_pos.mpr (sub_pos.mpr hr_lt)).le
      dsimp [C₁]
      rw [Real.mul_rpow hcq_pos (by positivity), ← Real.rpow_mul two_pos.le,
        ← Real.rpow_mul two_pos.le]
      have hmul : c_shell ^ 2 *
          ((2 : ℝ) ^ ((-3 * (N : ℝ) + 4 * (N : ℝ) / p) * (p / 2)) *
            (((1 - (2 : ℝ) ^ (1 - q'))⁻¹) ^ ((2 - p) / 2) *
              (2 : ℝ) ^ (-(N : ℝ) * (q' - 1) * ((2 - p) / 2)))) =
          c_shell ^ 2 * ((1 - (2 : ℝ) ^ (1 - q'))⁻¹) ^ ((2 - p) / 2) *
            ((2 : ℝ) ^ ((-3 * (N : ℝ) + 4 * (N : ℝ) / p) * (p / 2)) *
              (2 : ℝ) ^ (-(N : ℝ) * (q' - 1) * ((2 - p) / 2))) := by ring
      rw [hmul, ← Real.rpow_add two_pos]
      have hexp : (-3 * (N : ℝ) + 4 * (N : ℝ) / p) * (p / 2) +
          -(N : ℝ) * (q' - 1) * ((2 - p) / 2) = 0 := by
        rw [hq'_sub]
        field_simp [hp0.ne', h2mp_pos.ne']
        ring
      rw [hexp, Real.rpow_zero, mul_one]

end CenteredAtomEstimates

/-! ### 4. Uniform Strong Convergence Bounds on Two-Dimensional Dyadic `p`-Atoms -/

private theorem integral_haarProd_eq_sum_four_regions {A : Set CantorDyadicGroup}
    (hA : MeasurableSet A) {F : G² → ℝ} (hF : Integrable F haarProd) :
    ∫ z, F z ∂haarProd =
      ((∫ z in Aᶜ ×ˢ Aᶜ, F z ∂haarProd) + ∫ z in Aᶜ ×ˢ A, F z ∂haarProd) +
        ((∫ z in A ×ˢ Aᶜ, F z ∂haarProd) + ∫ z in A ×ˢ A, F z ∂haarProd) := by
  have h1 : (Set.univ : Set G²) = (Aᶜ ×ˢ Set.univ) ∪ (A ×ˢ Set.univ) := by
    ext z
    by_cases hz : z.1 ∈ A <;> simp [hz]
  have hd1 : Disjoint (Aᶜ ×ˢ (Set.univ : Set CantorDyadicGroup)) (A ×ˢ Set.univ) :=
    disjoint_left.mpr fun _ hz1 hz2 ↦ hz1.1 hz2.1
  have h2 : Aᶜ ×ˢ (Set.univ : Set CantorDyadicGroup) = (Aᶜ ×ˢ Aᶜ) ∪ (Aᶜ ×ˢ A) := by
    ext z
    simp only [mem_prod, mem_univ, and_true, mem_union, mem_compl_iff]
    tauto
  have hd2 : Disjoint (Aᶜ ×ˢ Aᶜ) (Aᶜ ×ˢ A) :=
    disjoint_left.mpr fun _ hz1 hz2 ↦ hz1.2 hz2.2
  have h3 : A ×ˢ (Set.univ : Set CantorDyadicGroup) = (A ×ˢ Aᶜ) ∪ (A ×ˢ A) := by
    ext z
    simp only [mem_prod, mem_univ, and_true, mem_union, mem_compl_iff]
    tauto
  have hd3 : Disjoint (A ×ˢ Aᶜ) (A ×ˢ A) :=
    disjoint_left.mpr fun _ hz1 hz2 ↦ hz1.2 hz2.2
  rw [← setIntegral_univ, h1,
    setIntegral_union hd1 (hA.prod MeasurableSet.univ) hF.integrableOn hF.integrableOn,
    h2, setIntegral_union hd2 (hA.compl.prod hA) hF.integrableOn hF.integrableOn,
    h3, setIntegral_union hd3 (hA.prod hA) hF.integrableOn hF.integrableOn]

/-- Uniform strong convergence bound over all mean-zero two-dimensional dyadic `p`-atoms for
`0 < p < 1`: there exists `C > 0` depending only on `p` bounding
`∑' n, (∫ z, |partialSum2D (n + 1) (n + 1) a z| ^ p ∂haarProd) / (n + 1) ^ (3 - 2 * p)`. -/
theorem exists_uniform_bound_meanZeroAtom_quadratical_partialSum {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) :
    ∃ C > 0, ∀ a : G² → ℝ, IsMeanZeroAtom p a →
      Summable (fun n : ℕ ↦
        (∫ z, |partialSum2D (n + 1) (n + 1) a z| ^ p ∂haarProd) /
          ((n + 1 : ℝ) ^ (3 - 2 * p))) ∧
      (∑' n : ℕ, (∫ z, |partialSum2D (n + 1) (n + 1) a z| ^ p ∂haarProd) /
        ((n + 1 : ℝ) ^ (3 - 2 * p))) ≤ C := by
  obtain ⟨c_shell, hc_pos, hc_shell⟩ :=
    exists_bound_setIntegral_compl_sum_dirichletKernel_rpow hp0 hp1
  let q' : ℝ := (3 - 2 * p) * 2 / (2 - p)
  have h2mp_pos : 0 < 2 - p := by linarith
  have hq'_gt : 1 < q' := by
    have hsub : q' - 1 = (4 - 3 * p) / (2 - p) := by
      dsimp [q']
      field_simp [h2mp_pos.ne']
      ring
    have hpos : 0 < q' - 1 := hsub ▸ div_pos (by linarith) h2mp_pos
    linarith
  let C₁ : ℝ := c_shell ^ 2 * ((1 - (2 : ℝ) ^ (1 - q'))⁻¹) ^ ((2 - p) / 2)
  let C₂ : ℝ := c_shell * (1 - (2 : ℝ) ^ (1 - (3 - 2 * p)))⁻¹
  let C₄ : ℝ := (1 - (2 : ℝ) ^ (1 - (3 - 2 * p)))⁻¹
  have hC₄_pos : 0 < C₄ :=
    inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)))
  have hC₂_pos : 0 < C₂ := mul_pos hc_pos hC₄_pos
  have hC₁_pos : 0 < C₁ := by
    have hinv_pos : 0 < (1 - (2 : ℝ) ^ (1 - q'))⁻¹ :=
      inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)))
    exact mul_pos (pow_pos hc_pos 2) (Real.rpow_pos_of_pos hinv_pos _)
  refine ⟨(C₁ + C₂) + (C₂ + C₄), by positivity, fun a ha ↦ ?_⟩
  obtain ⟨N, a₁, hm, hsupp, hmean, hbdd, hrep⟩ := exists_centered_pointwise_rep ha
  simp_rw [hrep]
  obtain ⟨hsum1, hle1⟩ :=
    summable_and_tsum_region1 hp0 hp1 hc_pos hc_shell hm hsupp hmean hbdd
  obtain ⟨hsum2, hle2⟩ :=
    summable_and_tsum_region2 hp0 hp1 hc_pos hc_shell hm hsupp hmean hbdd
  obtain ⟨hsum3, hle3⟩ :=
    summable_and_tsum_region3 hp0 hp1 hc_pos hc_shell hm hsupp hmean hbdd
  obtain ⟨hsum4, hle4⟩ :=
    summable_and_tsum_region4 hp0 hp1 hm hsupp hbdd
  let I_N : Set CantorDyadicGroup := (dyadicSubgroup N : Set CantorDyadicGroup)
  have hpart : (fun n : ℕ ↦
      (∫ z, |partialSum2D (n + 1) (n + 1) a₁ z| ^ p ∂haarProd) /
        ((n + 1 : ℝ) ^ (3 - 2 * p))) =
      fun n : ℕ ↦
        (((∫ z in I_Nᶜ ×ˢ I_Nᶜ, |partialSum2D (n + 1) (n + 1) a₁ z| ^ p ∂haarProd) /
            ((n + 1 : ℝ) ^ (3 - 2 * p))) +
          ((∫ z in I_Nᶜ ×ˢ I_N, |partialSum2D (n + 1) (n + 1) a₁ z| ^ p ∂haarProd) /
            ((n + 1 : ℝ) ^ (3 - 2 * p)))) +
        (((∫ z in I_N ×ˢ I_Nᶜ, |partialSum2D (n + 1) (n + 1) a₁ z| ^ p ∂haarProd) /
            ((n + 1 : ℝ) ^ (3 - 2 * p))) +
          ((∫ z in I_N ×ˢ I_N, |partialSum2D (n + 1) (n + 1) a₁ z| ^ p ∂haarProd) /
            ((n + 1 : ℝ) ^ (3 - 2 * p)))) := funext fun n ↦ by
    have hF_int : Integrable (fun z ↦ |partialSum2D (n + 1) (n + 1) a₁ z| ^ p) haarProd :=
      ((continuous_partialSum2D (n + 1) (n + 1) a₁).abs.rpow_const
        fun _ ↦ .inr hp0.le).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_haarProd_eq_sum_four_regions (measurableSet_dyadicSubgroup N) hF_int]
    ring
  rw [hpart]
  refine ⟨(hsum1.add hsum2).add (hsum3.add hsum4), ?_⟩
  rw [(hsum1.add hsum2).tsum_add (hsum3.add hsum4), hsum1.tsum_add hsum2, hsum3.tsum_add hsum4]
  exact add_le_add (add_le_add hle1 hle2) (add_le_add hle3 hle4)

/-- Uniform strong convergence bound over all two-dimensional dyadic `p`-atoms `IsAtom p a`
for `0 < p < 1`: there exists `C > 0` depending only on `p` such that
`∑' n, (∫ z, |partialSum2D (n + 1) (n + 1) a z| ^ p ∂haarProd) / (n + 1) ^ (3 - 2 * p) ≤ C`. -/
theorem exists_uniform_bound_atom_quadratical_partialSum {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ C > 0, ∀ a : G² → ℝ, IsAtom p a →
      Summable (fun n : ℕ ↦
        (∫ z, |partialSum2D (n + 1) (n + 1) a z| ^ p ∂haarProd) /
          ((n + 1 : ℝ) ^ (3 - 2 * p))) ∧
      (∑' n : ℕ, (∫ z, |partialSum2D (n + 1) (n + 1) a z| ^ p ∂haarProd) /
        ((n + 1 : ℝ) ^ (3 - 2 * p))) ≤ C := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_uniform_bound_meanZeroAtom_quadratical_partialSum hp0 hp1
  obtain ⟨hsum_const, htsum_const⟩ :=
    summable_and_tsum_two_pow_add_rpow_inv (q := 3 - 2 * p) (by linarith) 0
  have hconst_eq : (fun k : ℕ ↦ (((2 ^ 0 + k : ℕ) : ℝ) ^ (3 - 2 * p))⁻¹) =
      fun n : ℕ ↦ ((n + 1 : ℝ) ^ (3 - 2 * p))⁻¹ := funext fun n ↦ by
    congr 2
    norm_num
    ring
  rw [hconst_eq] at hsum_const htsum_const
  simp only [Nat.cast_zero, neg_zero, zero_mul, Real.rpow_zero, mul_one] at htsum_const
  let C_const : ℝ := (1 - (2 : ℝ) ^ (1 - (3 - 2 * p)))⁻¹
  refine ⟨max C_const C₀, lt_of_lt_of_le hC₀_pos (le_max_right _ _), fun a ha ↦ ?_⟩
  rcases isAtom_iff.mp ha with h1 | hmean0
  · have hterm_eq : (fun n : ℕ ↦
        (∫ z, |partialSum2D (n + 1) (n + 1) a z| ^ p ∂haarProd) /
          ((n + 1 : ℝ) ^ (3 - 2 * p))) =
        fun n : ℕ ↦ ((n + 1 : ℝ) ^ (3 - 2 * p))⁻¹ := funext fun n ↦ by
      have hp1_eval : ∀ z, |partialSum2D (n + 1) (n + 1) a z| ^ p = 1 := fun z ↦ by
        rw [partialSum2D_const_one (Nat.succ_pos n) (Nat.succ_pos n) h1 z, abs_one, Real.one_rpow]
      simp_rw [hp1_eval]
      simp [one_div]
    rw [hterm_eq]
    exact ⟨hsum_const, htsum_const.trans (le_max_left _ _)⟩
  · obtain ⟨hsum, hle⟩ := hC₀ a hmean0
    exact ⟨hsum, hle.trans (le_max_right _ _)⟩

/-- Real `eLpNorm` form of the uniform strong convergence bound on two-dimensional dyadic
`p`-atoms (`0 < p < 1`). -/
theorem exists_uniform_bound_atom_quadratical_partialSum_eLpNorm {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) :
    ∃ C > 0, ∀ a : G² → ℝ, IsAtom p a →
      Summable (fun n : ℕ ↦
        (eLpNorm (partialSum2D (n + 1) (n + 1) a) (ENNReal.ofReal p) haarProd).toReal ^ p /
          ((n + 1 : ℝ) ^ (3 - 2 * p))) ∧
      (∑' n : ℕ,
        (eLpNorm (partialSum2D (n + 1) (n + 1) a) (ENNReal.ofReal p) haarProd).toReal ^ p /
          ((n + 1 : ℝ) ^ (3 - 2 * p))) ≤ C := by
  obtain ⟨C, hC_pos, hC⟩ := exists_uniform_bound_atom_quadratical_partialSum hp0 hp1
  refine ⟨C, hC_pos, fun a ha ↦ ?_⟩
  simp_rw [eLpNorm_partialSum2D_toReal_rpow hp0]
  exact hC a ha

/-- Extended-nonnegative `ℝ≥0∞` form of the uniform strong convergence bound on two-dimensional
dyadic `p`-atoms (`0 < p < 1`). -/
theorem exists_uniform_bound_atom_quadratical_partialSum_ennreal {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : G² → ℝ, IsAtom p a →
      (∑' n : ℕ,
        eLpNorm (partialSum2D (n + 1) (n + 1) a) (ENNReal.ofReal p) haarProd ^ p /
          ENNReal.ofReal ((n + 1 : ℝ) ^ (3 - 2 * p))) ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC_pos, hC⟩ := exists_uniform_bound_atom_quadratical_partialSum hp0 hp1
  refine ⟨C, hC_pos, fun a ha ↦ ?_⟩
  obtain ⟨hsum, hle⟩ := hC a ha
  have hterm : ∀ n : ℕ,
      eLpNorm (partialSum2D (n + 1) (n + 1) a) (ENNReal.ofReal p) haarProd ^ p /
        ENNReal.ofReal ((n + 1 : ℝ) ^ (3 - 2 * p)) =
      ENNReal.ofReal ((∫ z, |partialSum2D (n + 1) (n + 1) a z| ^ p ∂haarProd) /
        ((n + 1 : ℝ) ^ (3 - 2 * p))) := fun n ↦ by
    rw [eLpNorm_partialSum2D_rpow_eq_ofReal_integral hp0,
      ENNReal.ofReal_div_of_pos (by positivity)]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun n ↦ div_nonneg (integral_nonneg fun _ ↦ by positivity) (by positivity)) hsum]
  exact ENNReal.ofReal_le_ofReal hle

end Papers.arxiv_1410_7205
