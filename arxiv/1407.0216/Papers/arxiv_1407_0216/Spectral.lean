module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alp Arslan Kirac, "On the Riesz Basisness
   of Systems Composed of Root Functions of Periodic Boundary Value Problems", arXiv:1407.0216,
   https://arxiv.org/abs/1407.0216. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_1407_0216.SpectralProjections

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Papers.arxiv_1407_0216.Oscillatory

/-!
# Nonself-Adjoint Periodic and Antiperiodic Sturm–Liouville Operators: Spectral Completeness

Two-dimensionality of every perturbed pair spectral subspace (`finrank = 2` via potential homotopy),
big-circle $O(\log M / M)$ convergence and strong completeness of cumulative Riesz projections in
$L^2([0, 1]; \mathbb{C})$, cumulative subspace dimensions (`2M + 1 + ν`), and the bounded
two-dimensional spectral part `pairOperator` for Alp Arslan Kıraç, *On the Riesz Basisness of
Systems Composed of Root Functions of Periodic Boundary Value Problems* (`arXiv:1407.0216v1`,
https://arxiv.org/abs/1407.0216).

## Main declarations

* `SturmLiouville.moduleFinite_range_pairProjection`,
  `SturmLiouville.finrank_range_pairProjection`: every perturbed pair Riesz subspace $V_m$ for
  `m ≥ spectralThreshold ν q` has complex dimension `2`.
* `SturmLiouville.exists_norm_cumulativeProjection_sub_zero_le`,
  `SturmLiouville.tendsto_norm_cumulativeProjection_sub_zero`,
  `SturmLiouville.moduleFinite_range_cumulativeProjection`,
  `SturmLiouville.finrank_range_cumulativeProjection`,
  `SturmLiouville.tendsto_cumulativeProjection_apply`: big-circle $O(\log M / M)$ operator-norm
  convergence, dimension `2M + 1 + ν`, and strong completeness in `HillSpace`.
* `SturmLiouville.pairOperator`, `SturmLiouville.spectrum_pairOperator`,
  `SturmLiouville.norm_sub_unperturbedEigenvalue_lt_of_hasEigenvalue_pairOperator`,
  `SturmLiouville.pairOperator_apply_eq_smul_iff`,
  `SturmLiouville.pairOperator_sub_smul_apply_eq_iff`: bounded restriction of `hillOperator` to the
  two-dimensional spectral subspace $V_m$ and eigenvalue / Jordan-chain bridge.

## Source correspondence

* Two-dimensionality of high-frequency spectral subspaces, completeness of root functions in
  $L^2([0, 1])$, and eigenvalue / Jordan-chain structure on $V_m$ (lines 159–220, 527–544):
  `SturmLiouville.finrank_range_pairProjection`,
  `SturmLiouville.tendsto_norm_cumulativeProjection_sub_zero`,
  `SturmLiouville.tendsto_cumulativeProjection_apply`, `SturmLiouville.pairOperator`.
-/

public section

noncomputable section

namespace Papers.arxiv_1407_0216.SturmLiouville

open Complex Filter MeasureTheory Metric Set TauCeti.Contour
open scoped ENNReal InnerProductSpace Real Topology

/-! ### Homotopy dimension invariance, big-circle completeness, and `pairOperator` -/

private lemma birmanSchwingerOp_smul_potential {ν : ℕ} {q : ℝ → ℂ} {z : ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume)
    (hz : ∀ k : ℤ, z ≠ unperturbedEigenvalue ν k) (t : ℂ) :
    birmanSchwingerOp ν (fun x ↦ t * q x) z = t • birmanSchwingerOp ν q z := by
  have hqt : IntegrableOn (fun x ↦ t * q x) (Set.Icc (0 : ℝ) 1) volume := hq.const_mul t
  ext u x
  rw [birmanSchwingerOp_apply_apply hqt hz u x, smul_apply,
    ContinuousMap.smul_apply, smul_eq_mul, birmanSchwingerOp_apply_apply hq hz u x]
  have heq : (fun k : ℤ ↦
      ((∫ s in Set.Icc (0 : ℝ) 1,
        (t * q s) * u (Set.projIcc 0 1 zero_le_one s) * star (hillModeFun ν k s)) /
          (z - unperturbedEigenvalue ν k)) * hillModeFun ν k x) =
      fun k : ℤ ↦ t * (((∫ s in Set.Icc (0 : ℝ) 1,
        q s * u (Set.projIcc 0 1 zero_le_one s) * star (hillModeFun ν k s)) /
          (z - unperturbedEigenvalue ν k)) * hillModeFun ν k x) := by
    ext k
    have hmul : ∫ s in Set.Icc (0 : ℝ) 1,
        (t * q s) * u (Set.projIcc 0 1 zero_le_one s) * star (hillModeFun ν k s) =
        t * ∫ s in Set.Icc (0 : ℝ) 1,
          q s * u (Set.projIcc 0 1 zero_le_one s) * star (hillModeFun ν k s) := by
      have hint : IntegrableOn (fun s ↦ q s * u (Set.projIcc 0 1 zero_le_one s) *
          star (hillModeFun ν k s)) (Set.Icc (0 : ℝ) 1) volume := by
        refine (hq.mul_continuousOn ?_ isCompact_Icc).mul_continuousOn ?_ isCompact_Icc
        · exact (u.continuous.comp continuous_projIcc).continuousOn
        · exact ((continuous_star.comp (continuous_hillModeFun ν k)).continuousOn)
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Icc fun s _ ↦ by ring
    rw [hmul]; ring
  rw [heq]
  have hsum : Summable (fun k : ℤ ↦
      ((∫ s in Set.Icc (0 : ℝ) 1,
        q s * u (Set.projIcc 0 1 zero_le_one s) * star (hillModeFun ν k s)) /
          (z - unperturbedEigenvalue ν k)) * hillModeFun ν k x) := by
    have hev := ((summable_birmanSchwingerOp_term hq hz u).hasSum.mapL
      (ContinuousMap.evalCLM ℂ x)).summable
    simpa only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, hillModeContinuous_apply,
      smul_eq_mul] using hev
  have hsum_smul : (t • ∑' k : ℤ,
      ((∫ s in Set.Icc (0 : ℝ) 1,
        q s * u (Set.projIcc 0 1 zero_le_one s) * star (hillModeFun ν k s)) /
          (z - unperturbedEigenvalue ν k)) * hillModeFun ν k x) =
      ∑' k : ℤ, t • (((∫ s in Set.Icc (0 : ℝ) 1,
        q s * u (Set.projIcc 0 1 zero_le_one s) * star (hillModeFun ν k s)) /
          (z - unperturbedEigenvalue ν k)) * hillModeFun ν k x) :=
    (hsum.tsum_const_smul t).symm
  rw [smul_eq_mul] at hsum_smul
  rw [hsum_smul]
  refine tsum_congr fun k ↦ ?_
  simp only [smul_eq_mul, mul_assoc]



private lemma rieszProjection_pairCycle_zero_eq {ν : ℕ} (hν : ν = 0 ∨ ν = 1) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) {m : ℕ} (hm : spectralThreshold ν q ≤ m) :
    rieszProjection (hillOperator 0 ((-1 : ℂ) ^ ν)) (pairCycle ν q m) = pairProjection ν 0 m := by
  have hsph_q : Metric.sphere (unperturbedEigenvalue ν (m : ℤ)) (localizationRadius q) ⊆
      (hillOperator 0 ((-1 : ℂ) ^ ν)).resolventSet := fun z hz ↦
    mem_resolventSet_hillOperator_zero hν (exterior_bound_of_sphere_pair hν hq hm hz).1
  have h0_q := isSpectralCycle_inter_ball_circleCycle (localizationRadius_pos q) hsph_q
  have h0_0 := isSpectralCycle_pairCycle_zero hν m
  have heq : (hillOperator 0 ((-1 : ℂ) ^ ν)).spectrum ∩
        Metric.ball (unperturbedEigenvalue ν (m : ℤ)) (localizationRadius q) =
      (hillOperator 0 ((-1 : ℂ) ^ ν)).spectrum ∩
        Metric.ball (unperturbedEigenvalue ν (m : ℤ)) (localizationRadius 0) := by
    ext z
    simp only [mem_inter_iff]
    refine ⟨fun ⟨hz_spec, hz_r⟩ ↦ ⟨hz_spec, ?_⟩,
      fun ⟨hz_spec, hz_0⟩ ↦ ⟨hz_spec, mem_ball.mpr ((mem_ball.mp hz_0).trans_le
        (by rw [localizationRadius_zero]; exact one_le_localizationRadius q))⟩⟩
    rw [mem_ball] at hz_r
    by_contra hnot
    rw [mem_ball, not_lt, localizationRadius_zero] at hnot
    apply (LinearPMap.mem_spectrum_iff _ z).mp hz_spec
    refine mem_resolventSet_hillOperator_zero hν fun k hzk ↦ ?_
    subst hzk
    by_cases hkm : k = (m : ℤ) ∨ k = -(m : ℤ) - (ν : ℤ)
    · rw [unperturbedEigenvalue_eq_iff.mpr hkm, dist_self] at hnot; linarith
    · -- Need `localizationRadius q < dist μ_{m,ν} μ_{k,ν}` for `k ≠ ±m` and `m ≥ M₀`.
      obtain ⟨n, hn_disj, hn_freq⟩ := nat_pair_index_of_int hν k
      have hn_ne : n ≠ m := by rintro rfl; exact hkm hn_disj
      have hdist_eq : dist (unperturbedEigenvalue ν k) (unperturbedEigenvalue ν (m : ℤ)) =
          Real.pi ^ 2 * |(2 * (n : ℝ) + (ν : ℝ)) ^ 2 - (2 * (m : ℝ) + (ν : ℝ)) ^ 2| := by
        rw [dist_eq_norm, norm_unperturbedEigenvalue_sub_eq, mul_comm]
        have hsq_int : (2 * k + (ν : ℤ)) ^ 2 = (2 * (n : ℤ) + (ν : ℤ)) ^ 2 := by
          rw [← sq_abs (2 * k + (ν : ℤ)), ← hn_freq]
        have hsq_real : (2 * (k : ℝ) + (ν : ℝ)) ^ 2 = (2 * (n : ℝ) + (ν : ℝ)) ^ 2 := by
          exact_mod_cast hsq_int
        rw [hsq_real]; push_cast; rfl
      rcases lt_or_gt_of_ne hn_ne with hn_lt | hn_gt
      · have hn_le_nat : n ≤ m - 1 := Nat.le_sub_one_of_lt hn_lt
        have hm1_nat : 1 ≤ m := (one_le_spectralThreshold ν q).trans hm
        have hn_le : (n : ℝ) ≤ (m : ℝ) - 1 := by
          have h1 : (n : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hn_le_nat
          rwa [Nat.cast_sub hm1_nat, Nat.cast_one] at h1
        have h1 : (2 * (m : ℝ) + (ν : ℝ)) ^ 2 - (2 * (n : ℝ) + (ν : ℝ)) ^ 2 ≥
            (2 * (m : ℝ) + (ν : ℝ)) ^ 2 - (2 * ((m : ℝ) - 1) + (ν : ℝ)) ^ 2 := by
          have : 0 ≤ 2 * (n : ℝ) + (ν : ℝ) := by positivity
          have : 2 * (n : ℝ) + (ν : ℝ) ≤ 2 * ((m : ℝ) - 1) + (ν : ℝ) := by linarith
          nlinarith
        have h2 : (2 * (m : ℝ) + (ν : ℝ)) ^ 2 - (2 * ((m : ℝ) - 1) + (ν : ℝ)) ^ 2 =
            8 * (m : ℝ) + 4 * (ν : ℝ) - 4 := by ring
        have h3 : (8 * (m : ℝ) + 4 * (ν : ℝ) - 4) ≥ 2 * (2 * (m : ℝ) + (ν : ℝ)) := by
          have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1_nat
          have hν0 : (0 : ℝ) ≤ (ν : ℝ) := Nat.cast_nonneg ν
          linarith
        have hrad := (spectralThreshold_spec hν hq).2.1
        have hm' : (spectralThreshold ν q : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
        have hpos : 0 < localizationRadius q := localizationRadius_pos q
        have hdiff_nn : 0 ≤ (2 * (m : ℝ) + (ν : ℝ)) ^ 2 - (2 * (n : ℝ) + (ν : ℝ)) ^ 2 := by
          have h0m : (0 : ℝ) ≤ (m : ℝ) - 1 := by
            linarith [show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm1_nat]
          nlinarith
        have hmul_le : 2 * localizationRadius q <
            Real.pi ^ 2 * ((2 * (m : ℝ) + (ν : ℝ)) ^ 2 - (2 * (n : ℝ) + (ν : ℝ)) ^ 2) := by
          nlinarith [sq_nonneg Real.pi]
        have hsub : |(2 * (n : ℝ) + (ν : ℝ)) ^ 2 - (2 * (m : ℝ) + (ν : ℝ)) ^ 2| =
            (2 * (m : ℝ) + (ν : ℝ)) ^ 2 - (2 * (n : ℝ) + (ν : ℝ)) ^ 2 := by
          rw [abs_sub_comm, abs_of_nonneg hdiff_nn]
        rw [hsub] at hdist_eq
        linarith
      · have hm_lt : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn_gt
        have hgap := (spectralThreshold_spec hν hq).2.2.1 m hm
        have h1 : (2 * (m : ℝ) + (ν : ℝ) + 2) ^ 2 - (2 * (m : ℝ) + (ν : ℝ)) ^ 2 ≤
            (2 * (n : ℝ) + (ν : ℝ)) ^ 2 - (2 * (m : ℝ) + (ν : ℝ)) ^ 2 := by
          have : 0 ≤ 2 * (m : ℝ) + (ν : ℝ) := by positivity
          nlinarith
        have hpos_diff : 0 ≤ (2 * (n : ℝ) + (ν : ℝ)) ^ 2 - (2 * (m : ℝ) + (ν : ℝ)) ^ 2 := by
          have : 0 ≤ 2 * (m : ℝ) + (ν : ℝ) := by positivity
          nlinarith
        rw [abs_of_nonneg hpos_diff] at hdist_eq
        have hpos : 0 < localizationRadius q := localizationRadius_pos q
        nlinarith [sq_nonneg Real.pi]
  rw [heq] at h0_q
  rw [pairProjection_def, pairCycle_def]
  exact rieszProjection_eq_of_isSpectralCycle h0_q h0_0

private lemma norm_inverse_one_sub_smul_sub_le
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {K : F →L[ℂ] F} (hK : ‖K‖ ≤ 1 / 2) {t s : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ‖Ring.inverse (1 - (t : ℂ) • K) - Ring.inverse (1 - (s : ℂ) • K)‖ ≤ 2 * |t - s| := by
  have hsmul_bd : ∀ u : ℝ, u ∈ Set.Icc (0 : ℝ) 1 → ‖(u : ℂ) • K‖ ≤ 1 / 2 := fun u hu ↦ by
    have hnorm : ‖(u : ℂ) • K‖ ≤ u * ‖K‖ := by
      have hnn : 0 ≤ u * ‖K‖ := mul_nonneg hu.1 (norm_nonneg K)
      refine ContinuousLinearMap.opNorm_le_bound _ hnn fun v ↦ ?_
      rw [smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu.1,
        mul_assoc]
      exact mul_le_mul_of_nonneg_left (K.le_opNorm v) hu.1
    have h1 : u * ‖K‖ ≤ 1 * (1 / 2) := mul_le_mul hu.2 hK (norm_nonneg K) (by norm_num)
    linarith
  have hKt_le : ‖(t : ℂ) • K‖ ≤ 1 / 2 := hsmul_bd t ht
  have hKs_le : ‖(s : ℂ) • K‖ ≤ 1 / 2 := hsmul_bd s hs
  let Tt := Ring.inverse (1 - (t : ℂ) • K)
  let Ts := Ring.inverse (1 - (s : ℂ) • K)
  have hut : IsUnit (1 - (t : ℂ) • K) :=
    isUnit_one_sub_of_norm_lt_one (x := (t : ℂ) • K) (hKt_le.trans_lt (by norm_num))
  have hus : IsUnit (1 - (s : ℂ) • K) :=
    isUnit_one_sub_of_norm_lt_one (x := (s : ℂ) • K) (hKs_le.trans_lt (by norm_num))
  have hinv_bd : ∀ {A : F →L[ℂ] F}, ‖A‖ ≤ 1 / 2 → ‖Ring.inverse (1 - A)‖ ≤ 2 := fun {A} hA ↦ by
    have hAu : IsUnit (1 - A) :=
      isUnit_one_sub_of_norm_lt_one (x := A) (hA.trans_lt (by norm_num))
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun v ↦ ?_
    set w := Ring.inverse (1 - A) v
    have hw1 : (1 - A) w = v := by
      have h1 := congrArg (fun S ↦ S v) (Ring.mul_inverse_cancel (1 - A) hAu)
      simpa only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, one_apply_eq_self] using h1
    have hw : w = v + A w := by
      have hw' : w - A w = v := by simpa only [sub_apply, one_apply_eq_self] using hw1
      exact eq_add_of_sub_eq hw'
    have hnw : ‖w‖ ≤ ‖v‖ + ‖A‖ * ‖w‖ := by
      calc
        ‖w‖ = ‖v + A w‖ := by rw [← hw]
        _ ≤ ‖v‖ + ‖A w‖ := norm_add_le _ _
        _ ≤ ‖v‖ + ‖A‖ * ‖w‖ := by gcongr; exact A.le_opNorm w
    have hhalf : (1 / 2 : ℝ) * ‖w‖ ≤ ‖v‖ := by
      have hAw : ‖A‖ * ‖w‖ ≤ (1 / 2) * ‖w‖ := mul_le_mul_of_nonneg_right hA (norm_nonneg w)
      linarith
    linarith
  have hTt_norm : ‖Tt‖ ≤ 2 := hinv_bd hKt_le
  have hTs_norm : ‖Ts‖ ≤ 2 := hinv_bd hKs_le
  have hdiff_inv : Tt - Ts = ((t - s : ℝ) : ℂ) • (Tt.comp (K.comp Ts)) := by
    ext v
    have hR : (1 - (s : ℂ) • K) (Ts v) = v := by
      have h1 := congrArg (fun S ↦ S v) (Ring.mul_inverse_cancel _ hus)
      simpa only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, one_apply_eq_self] using h1
    have hL : ∀ w : F, Tt ((1 - (t : ℂ) • K) w) = w := fun w ↦ by
      have h1 := congrArg (fun S ↦ S w) (Ring.inverse_mul_cancel _ hut)
      simpa only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, one_apply_eq_self] using h1
    have h1 : Tt ((1 - (s : ℂ) • K) (Ts v)) = Tt v := congrArg Tt hR
    have h2 : Tt ((1 - (t : ℂ) • K) (Ts v)) = Ts v := hL (Ts v)
    have h3 : (1 - (s : ℂ) • K) (Ts v) - (1 - (t : ℂ) • K) (Ts v) =
        ((t - s : ℝ) : ℂ) • K (Ts v) := by
      simp only [sub_apply, one_apply_eq_self, smul_apply, Complex.ofReal_sub, sub_smul]
      abel
    calc
      (Tt - Ts) v = Tt v - Ts v := rfl
      _ = Tt ((1 - (s : ℂ) • K) (Ts v)) - Tt ((1 - (t : ℂ) • K) (Ts v)) := by rw [h1, h2]
      _ = Tt ((1 - (s : ℂ) • K) (Ts v) - (1 - (t : ℂ) • K) (Ts v)) := (Tt.map_sub _ _).symm
      _ = Tt (((t - s : ℝ) : ℂ) • K (Ts v)) := by rw [h3]
      _ = ((t - s : ℝ) : ℂ) • Tt (K (Ts v)) := Tt.map_smul _ _
  rw [hdiff_inv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  have hcomp_bd : ‖(Tt.comp (K.comp Ts)) v‖ ≤ 2 * ‖v‖ := by
    change ‖Tt (K (Ts v))‖ ≤ 2 * ‖v‖
    have h1 : ‖Tt (K (Ts v))‖ ≤ ‖Tt‖ * ‖K (Ts v)‖ := Tt.le_opNorm _
    have h2 : ‖K (Ts v)‖ ≤ ‖K‖ * ‖Ts v‖ := K.le_opNorm _
    have h3 : ‖Ts v‖ ≤ ‖Ts‖ * ‖v‖ := Ts.le_opNorm _
    calc
      ‖Tt (K (Ts v))‖ ≤ ‖Tt‖ * ‖K (Ts v)‖ := h1
      _ ≤ ‖Tt‖ * (‖K‖ * ‖Ts v‖) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ ≤ ‖Tt‖ * (‖K‖ * (‖Ts‖ * ‖v‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (norm_nonneg _)) (norm_nonneg _)
      _ ≤ 2 * ((1 / 2) * (2 * ‖v‖)) := by gcongr
      _ = 2 * ‖v‖ := by ring
  calc
    |t - s| * ‖(Tt.comp (K.comp Ts)) v‖ ≤ |t - s| * (2 * ‖v‖) :=
      mul_le_mul_of_nonneg_left hcomp_bd (abs_nonneg (t - s))
    _ = 2 * (|t - s| * ‖v‖) := by ring

private lemma exists_norm_unperturbedResolventToContinuous_le_on_sphere {ν : ℕ} {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hze : ∀ z ∈ Metric.sphere c r, ∀ k : ℤ, z ≠ unperturbedEigenvalue ν k) :
    ∃ M_R : ℝ, 0 ≤ M_R ∧
      ∀ z ∈ Metric.sphere c r, ‖unperturbedResolventToContinuous ν z‖ ≤ M_R := by
  have hcomp : IsCompact (Metric.sphere c r) := isCompact_sphere c r
  have hne_sph : (Metric.sphere c r).Nonempty := ⟨c + r, by simp [abs_of_pos hr]⟩
  let B : ℝ := ‖c‖ + r
  have hB_ge : ∀ z ∈ Metric.sphere c r, ‖z‖ ≤ B := fun z hz ↦ by
    rw [mem_sphere, dist_eq_norm] at hz
    have h1 : ‖z‖ ≤ ‖c‖ + ‖z - c‖ := norm_le_norm_add_norm_sub' z c
    linarith
  let N : ℕ := max (ν + 1) (Nat.ceil B + 1)
  let S : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hmin_k : ∀ k : ℤ, ∃ δ_k > (0 : ℝ), ∀ z ∈ Metric.sphere c r,
      δ_k ≤ ‖z - unperturbedEigenvalue ν k‖ := fun k ↦ by
    have hcont : ContinuousOn (fun z : ℂ ↦ ‖z - unperturbedEigenvalue ν k‖) (Metric.sphere c r) :=
      (continuous_id.sub continuous_const).norm.continuousOn
    obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := hcomp.exists_isMinOn hne_sph hcont
    refine ⟨‖z₀ - unperturbedEigenvalue ν k‖, ?_, fun z hz ↦ hz₀_min hz⟩
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (hze z₀ hz₀_mem k))
  choose δ_fn hδ_pos hδ_le using hmin_k
  let δ₀ : ℝ := S.inf' hS_ne δ_fn
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff hS_ne).mpr fun k _ ↦ hδ_pos k
  let δ : ℝ := min 1 δ₀
  have hδ_pos' : 0 < δ := lt_min zero_lt_one hδ₀_pos
  have hlow_tail : ∀ z ∈ Metric.sphere c r, ∀ k : ℤ, k ∉ S →
      (k : ℝ) ^ 2 + 1 ≤ ‖z - unperturbedEigenvalue ν k‖ := fun z hz k hkS ↦ by
    have hgt : (N : ℤ) < |k| := by
      rw [Finset.mem_Icc, not_and_or] at hkS
      rcases le_or_gt 0 k with hk0 | hk0 <;> [rw [abs_of_nonneg hk0]; rw [abs_of_neg hk0]] <;> omega
    have hN_ν : (ν : ℤ) < |k| := by
      have : ((ν + 1 : ℕ) : ℤ) ≤ (N : ℤ) := by exact_mod_cast le_max_left (ν + 1) (Nat.ceil B + 1)
      omega
    have hN_B : (Nat.ceil B : ℤ) < |k| := by
      have : ((Nat.ceil B + 1 : ℕ) : ℤ) ≤ (N : ℤ) := by
        exact_mod_cast le_max_right (ν + 1) (Nat.ceil B + 1)
      omega
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast (by omega : (1 : ℤ) ≤ |k|)
    have hk_sq1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith [sq_abs (k : ℝ)]
    have hz_le : ‖z‖ ≤ (k : ℝ) ^ 2 := by
      have hceil : (Nat.ceil B : ℝ) < |(k : ℝ)| := by exact_mod_cast hN_B
      have hBz : ‖z‖ ≤ B := hB_ge z hz
      have hBc : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
      nlinarith [sq_abs (k : ℝ)]
    have hfreq_int : |k| ≤ |2 * k + (ν : ℤ)| := by
      rcases le_or_gt 0 k with hk0 | hk0
      · rw [abs_of_nonneg hk0, abs_of_nonneg (by omega)]; omega
      · rw [abs_of_neg hk0] at hN_ν; rw [abs_of_neg hk0, abs_of_neg (by omega)]; omega
    have hfreq_ge : |(k : ℝ)| ≤ |2 * (k : ℝ) + (ν : ℝ)| := by
      have hcast : ((|2 * k + (ν : ℤ)| : ℤ) : ℝ) = |2 * (k : ℝ) + (ν : ℝ)| := by
        rw [Int.cast_abs]; push_cast; rfl
      rw [← Int.cast_abs, ← hcast]; exact_mod_cast hfreq_int
    have hfreq_sq : (k : ℝ) ^ 2 ≤ (2 * k + (ν : ℤ) : ℝ) ^ 2 := by
      rw [← sq_abs (k : ℝ), ← sq_abs (2 * k + (ν : ℤ) : ℝ)]
      exact pow_le_pow_left₀ (abs_nonneg _) hfreq_ge 2
    have hmu_ge : 4 * (k : ℝ) ^ 2 ≤ ‖unperturbedEigenvalue ν k‖ := by
      rw [norm_unperturbedEigenvalue, mul_pow]
      have hpi_sq : (4 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
      nlinarith [sq_nonneg (k : ℝ)]
    have htri : ‖unperturbedEigenvalue ν k‖ - ‖z‖ ≤ ‖z - unperturbedEigenvalue ν k‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le _ _
    linarith
  have hδ_le_all : ∀ z ∈ Metric.sphere c r, ∀ k : ℤ,
      δ ≤ ‖z - unperturbedEigenvalue ν k‖ := fun z hz k ↦ by
    by_cases hkS : k ∈ S
    · exact (min_le_right 1 δ₀).trans ((Finset.inf'_le _ hkS).trans (hδ_le k z hz))
    · have h1 := hlow_tail z hz k hkS
      have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 + 1 := by linarith [sq_nonneg (k : ℝ)]
      exact (min_le_left 1 δ₀).trans (h2.trans h1)
  let C₀ : ℝ := max 1 (((N : ℝ) ^ 2 + 1) / δ)
  have hmaj : ∀ z ∈ Metric.sphere c r, ∀ k : ℤ,
      1 / ‖z - unperturbedEigenvalue ν k‖ ^ 2 ≤ (C₀ / δ) * (1 / ((k : ℝ) ^ 2 + 1)) := by
    intro z hz k
    have h1 : 1 / ‖z - unperturbedEigenvalue ν k‖ ≤ C₀ * (1 / ((k : ℝ) ^ 2 + 1)) := by
      have hk_pos : 0 < (k : ℝ) ^ 2 + 1 := by positivity
      by_cases hkS : k ∈ S
      · have habs : |(k : ℝ)| ≤ (N : ℝ) := by
          rw [Finset.mem_Icc] at hkS
          exact abs_le.mpr ⟨by exact_mod_cast hkS.1, by exact_mod_cast hkS.2⟩
        have hk_sq : (k : ℝ) ^ 2 + 1 ≤ (N : ℝ) ^ 2 + 1 := by
          have : (k : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
            rw [← sq_abs (k : ℝ), ← sq_abs (N : ℝ)]
            exact pow_le_pow_left₀ (abs_nonneg _) (habs.trans (le_abs_self _)) 2
          linarith
        calc
          1 / ‖z - unperturbedEigenvalue ν k‖ ≤ 1 / δ :=
            one_div_le_one_div_of_le hδ_pos' (hδ_le_all z hz k)
          _ = ((k : ℝ) ^ 2 + 1) / δ * (1 / ((k : ℝ) ^ 2 + 1)) := by
              field_simp [hk_pos.ne', hδ_pos'.ne']
          _ ≤ (((N : ℝ) ^ 2 + 1) / δ) * (1 / ((k : ℝ) ^ 2 + 1)) := by gcongr
          _ ≤ C₀ * (1 / ((k : ℝ) ^ 2 + 1)) := by gcongr; exact le_max_right _ _
      · calc
          1 / ‖z - unperturbedEigenvalue ν k‖ ≤ 1 * (1 / ((k : ℝ) ^ 2 + 1)) := by
            rw [one_mul]; exact one_div_le_one_div_of_le hk_pos (hlow_tail z hz k hkS)
          _ ≤ C₀ * (1 / ((k : ℝ) ^ 2 + 1)) := by gcongr; exact le_max_left _ _
    have h2 : 1 / ‖z - unperturbedEigenvalue ν k‖ ≤ 1 / δ :=
      one_div_le_one_div_of_le hδ_pos' (hδ_le_all z hz k)
    calc
      1 / ‖z - unperturbedEigenvalue ν k‖ ^ 2
          = (1 / ‖z - unperturbedEigenvalue ν k‖) * (1 / ‖z - unperturbedEigenvalue ν k‖) := by ring
      _ ≤ (1 / δ) * (C₀ * (1 / ((k : ℝ) ^ 2 + 1))) :=
          mul_le_mul h2 h1 (by positivity) (by positivity)
      _ = (C₀ / δ) * (1 / ((k : ℝ) ^ 2 + 1)) := by ring
  have hsum_maj : Summable (fun k : ℤ ↦ (C₀ / δ) * (1 / ((k : ℝ) ^ 2 + 1))) := by
    have h0 : Summable (fun k : ℤ ↦ if k = 0 then (1 : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by simp [Finset.notMem_singleton.mp hk]
    have hsq : Summable (fun k : ℤ ↦ 1 / (k : ℝ) ^ 2) :=
      Real.summable_one_div_int_pow.mpr one_lt_two
    have h1 : Summable (fun k : ℤ ↦ 1 / ((k : ℝ) ^ 2 + 1)) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) (h0.add hsq)
      by_cases hk : k = 0
      · subst hk; norm_num
      · simp only [hk, ↓reduceIte, zero_add]
        exact one_div_le_one_div_of_le (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hk)) (by linarith)
    exact h1.mul_left (C₀ / δ)
  refine ⟨Real.sqrt (∑' k : ℤ, (C₀ / δ) * (1 / ((k : ℝ) ^ 2 + 1))), Real.sqrt_nonneg _,
    fun z hz ↦ ?_⟩
  refine (norm_unperturbedResolventToContinuous_le (hze z hz)).trans (Real.sqrt_le_sqrt ?_)
  exact (summable_inv_norm_sub_unperturbedEigenvalue_sq (hze z hz)).tsum_le_tsum
    (hmaj z hz) hsum_maj

private lemma finrank_step_induction {N : ℕ} (hN_pos : 0 < N) {L_lip : ℝ}
    {P : ℝ → HillSpace →L[ℂ] HillSpace}
    (hP_idem : ∀ t ∈ Set.Icc (0 : ℝ) 1, P t * P t = P t)
    (hP_lip : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖P t - P s‖ ≤ L_lip * |t - s|)
    (hN : L_lip < (N : ℝ)) [Module.Finite ℂ (LinearMap.range (P 0).toLinearMap)]
    (k : ℕ) (hk : k ≤ N) :
    Module.Finite ℂ (LinearMap.range (P ((k : ℝ) / (N : ℝ))).toLinearMap) ∧
      Module.finrank ℂ (LinearMap.range (P ((k : ℝ) / (N : ℝ))).toLinearMap) =
        Module.finrank ℂ (LinearMap.range (P 0).toLinearMap) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, zero_div]
    exact ⟨inferInstance, rfl⟩
  | succ k ih =>
    obtain ⟨hk_fin, hk_rank⟩ := ih (Nat.le_of_succ_le hk)
    have hk_mem : (k : ℝ) / (N : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_one (Nat.cast_pos.mpr hN_pos)]
      exact_mod_cast Nat.le_of_succ_le hk
    have hk1_mem : ((k + 1 : ℕ) : ℝ) / (N : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_one (Nat.cast_pos.mpr hN_pos)]
      exact_mod_cast hk
    have hdist_lt : ‖P (((k + 1 : ℕ) : ℝ) / (N : ℝ)) - P ((k : ℝ) / (N : ℝ))‖ < 1 := by
      have hdiff_eq : |(((k + 1 : ℕ) : ℝ) / (N : ℝ)) - ((k : ℝ) / (N : ℝ))| = 1 / (N : ℝ) := by
        push_cast
        have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
        rw [show ((k : ℝ) + 1) / (N : ℝ) - (k : ℝ) / (N : ℝ) = 1 / (N : ℝ) by ring,
          abs_of_pos (by positivity)]
      calc
        ‖P (((k + 1 : ℕ) : ℝ) / (N : ℝ)) - P ((k : ℝ) / (N : ℝ))‖
            ≤ L_lip * |(((k + 1 : ℕ) : ℝ) / (N : ℝ)) - ((k : ℝ) / (N : ℝ))| :=
          hP_lip _ hk1_mem _ hk_mem
        _ = L_lip / (N : ℝ) := by rw [hdiff_eq]; ring
        _ < 1 := (div_lt_one (Nat.cast_pos.mpr hN_pos)).mpr hN
    refine ⟨@moduleFinite_range_of_idempotent_norm_sub_lt_one _ _ _ _ _ _
        (hP_idem _ hk1_mem) (hP_idem _ hk_mem) hdist_lt hk_fin, ?_⟩
    exact (@finrank_range_eq_of_idempotent_norm_sub_lt_one _ _ _ _ _ _
        (hP_idem _ hk1_mem) (hP_idem _ hk_mem) hdist_lt).trans hk_rank

private lemma rieszProjection_circleCycle_homotopy_lip {ν : ℕ} (hν : ν = 0 ∨ ν = 1) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hbound : ∀ z ∈ Metric.sphere c r,
      (∀ k : ℤ, z ≠ unperturbedEigenvalue ν k) ∧ ‖birmanSchwingerOp ν q z‖ ≤ 1 / 2)
    (hres_t : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
      Metric.sphere c r ⊆ (hillOperator (fun x ↦ (t : ℂ) * q x) ((-1 : ℂ) ^ ν)).resolventSet)
    {M_R : ℝ} (hM_R : ∀ z ∈ Metric.sphere c r, ‖unperturbedResolventToContinuous ν z‖ ≤ M_R) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖rieszProjection (hillOperator (fun x ↦ (t : ℂ) * q x) ((-1 : ℂ) ^ ν))
          (TauCeti.Contour.circleCycle c r) -
        rieszProjection (hillOperator (fun x ↦ (s : ℂ) * q x) ((-1 : ℂ) ^ ν))
          (TauCeti.Contour.circleCycle c r)‖ ≤
        (r * (2 * M_R + 1)) * |t - s| := by
  intro t ht s hs
  let C := TauCeti.Contour.circleCycle c r
  have htr : Cycle.trace C = Metric.sphere c r := by
    dsimp only [C]; rw [Cycle.trace_circleCycle, abs_of_pos hr]
  have hcont_t : ContinuousOn (hillOperator (fun x ↦ (t : ℂ) * q x) ((-1 : ℂ) ^ ν)).resolvent
      (Cycle.trace C) :=
    (hillOperator (fun x ↦ (t : ℂ) * q x) ((-1 : ℂ) ^ ν)).analyticOnNhd_resolvent.continuousOn
      |>.mono (by rw [htr]; exact hres_t t ht)
  have hcont_s : ContinuousOn (hillOperator (fun x ↦ (s : ℂ) * q x) ((-1 : ℂ) ^ ν)).resolvent
      (Cycle.trace C) :=
    (hillOperator (fun x ↦ (s : ℂ) * q x) ((-1 : ℂ) ^ ν)).analyticOnNhd_resolvent.continuousOn
      |>.mono (by rw [htr]; exact hres_t s hs)
  rw [rieszProjection_def, rieszProjection_def,
    rieszIntegral_def, rieszIntegral_def]
  simp only [one_smul]
  have hdiff_int :
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        Cycle.integral (fun z ↦
          (hillOperator (fun x ↦ (t : ℂ) * q x) ((-1 : ℂ) ^ ν)).resolvent z) C) -
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        Cycle.integral (fun z ↦
          (hillOperator (fun x ↦ (s : ℂ) * q x) ((-1 : ℂ) ^ ν)).resolvent z) C) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        Cycle.integral (fun z ↦
          (hillOperator (fun x ↦ (t : ℂ) * q x) ((-1 : ℂ) ^ ν)).resolvent z -
            (hillOperator (fun x ↦ (s : ℂ) * q x) ((-1 : ℂ) ^ ν)).resolvent z) C := by
    have hsub := Cycle.integral_sub hcont_t hcont_s
    rw [hsub]
    exact (smul_sub (2 * (Real.pi : ℂ) * Complex.I)⁻¹
      (Cycle.integral (hillOperator (fun x ↦ (t : ℂ) * q x) ((-1 : ℂ) ^ ν)).resolvent C)
      (Cycle.integral (hillOperator (fun x ↦ (s : ℂ) * q x) ((-1 : ℂ) ^ ν)).resolvent C)).symm
  rw [hdiff_int]
  have hpt_bd : ∀ z ∈ Cycle.trace C,
      ‖(hillOperator (fun x ↦ (t : ℂ) * q x) ((-1 : ℂ) ^ ν)).resolvent z -
        (hillOperator (fun x ↦ (s : ℂ) * q x) ((-1 : ℂ) ^ ν)).resolvent z‖ ≤
        (2 * M_R + 1) * |t - s| := by
    intro z hz
    rw [htr] at hz
    obtain ⟨hze, hK⟩ := hbound z hz
    have hqt : IntegrableOn (fun x ↦ (t : ℂ) * q x) (Set.Icc (0 : ℝ) 1) volume := hq.const_mul _
    have hqs : IntegrableOn (fun x ↦ (s : ℂ) * q x) (Set.Icc (0 : ℝ) 1) volume := hq.const_mul _
    have hsmul_bd : ∀ u : ℝ, u ∈ Set.Icc (0 : ℝ) 1 →
        ‖birmanSchwingerOp ν (fun x ↦ (u : ℂ) * q x) z‖ < 1 := fun u hu ↦ by
      rw [birmanSchwingerOp_smul_potential hq hze (u : ℂ)]
      have hnorm : ‖(u : ℂ) • birmanSchwingerOp ν q z‖ ≤ u * ‖birmanSchwingerOp ν q z‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _
          (mul_nonneg hu.1 (norm_nonneg (birmanSchwingerOp ν q z))) fun v ↦ ?_
        rw [smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu.1,
          mul_assoc]
        exact mul_le_mul_of_nonneg_left ((birmanSchwingerOp ν q z).le_opNorm v) hu.1
      have h1 : u * ‖birmanSchwingerOp ν q z‖ ≤ 1 * (1 / 2) :=
        mul_le_mul hu.2 hK (norm_nonneg (birmanSchwingerOp ν q z)) (by norm_num)
      linarith
    rw [resolvent_hillOperator_eq_of_norm_birmanSchwingerOp_lt_one hν hqt hze (hsmul_bd t ht),
      resolvent_hillOperator_eq_of_norm_birmanSchwingerOp_lt_one hν hqs hze (hsmul_bd s hs),
      birmanSchwingerOp_smul_potential hq hze (t : ℂ),
      birmanSchwingerOp_smul_potential hq hze (s : ℂ)]
    have hcomp_eq :
        continuousToHillSpace.comp
            ((Ring.inverse (1 - (t : ℂ) • birmanSchwingerOp ν q z)).comp
              (unperturbedResolventToContinuous ν z)) -
          continuousToHillSpace.comp
            ((Ring.inverse (1 - (s : ℂ) • birmanSchwingerOp ν q z)).comp
              (unperturbedResolventToContinuous ν z)) =
        continuousToHillSpace.comp
          ((Ring.inverse (1 - (t : ℂ) • birmanSchwingerOp ν q z) -
              Ring.inverse (1 - (s : ℂ) • birmanSchwingerOp ν q z)).comp
            (unperturbedResolventToContinuous ν z)) := by
      ext g
      simp [ContinuousLinearMap.comp_apply]
    rw [hcomp_eq]
    have hinv_diff := norm_inverse_one_sub_smul_sub_le hK ht hs
    calc
      ‖continuousToHillSpace.comp
          ((Ring.inverse (1 - (t : ℂ) • birmanSchwingerOp ν q z) -
              Ring.inverse (1 - (s : ℂ) • birmanSchwingerOp ν q z)).comp
            (unperturbedResolventToContinuous ν z))‖
          ≤ ‖continuousToHillSpace‖ *
              ‖(Ring.inverse (1 - (t : ℂ) • birmanSchwingerOp ν q z) -
                  Ring.inverse (1 - (s : ℂ) • birmanSchwingerOp ν q z)).comp
                (unperturbedResolventToContinuous ν z)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (‖Ring.inverse (1 - (t : ℂ) • birmanSchwingerOp ν q z) -
              Ring.inverse (1 - (s : ℂ) • birmanSchwingerOp ν q z)‖ *
            ‖unperturbedResolventToContinuous ν z‖) := by
        gcongr
        · exact norm_continuousToHillSpace_le
        · exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * ((2 * |t - s|) * M_R) := by
        gcongr
        exact hM_R z hz
      _ = 2 * M_R * |t - s| := by ring
      _ ≤ (2 * M_R + 1) * |t - s| := by
        have : 0 ≤ |t - s| := abs_nonneg _
        linarith
  have hcirc : ‖C.integral (fun z ↦
      (hillOperator (fun x ↦ (t : ℂ) * q x) ((-1 : ℂ) ^ ν)).resolvent z -
        (hillOperator (fun x ↦ (s : ℂ) * q x) ((-1 : ℂ) ^ ν)).resolvent z)‖ ≤
      2 * Real.pi * r * ((2 * M_R + 1) * |t - s|) := by
    dsimp only [C]
    rw [Cycle.integral_circleCycle]
    exact circleIntegral.norm_integral_le_of_norm_le_const hr.le (by simpa [htr] using hpt_bd)
  have hsmul_norm : ‖((2 * (Real.pi : ℂ) * Complex.I)⁻¹)‖ = (2 * Real.pi)⁻¹ := by simp
  rw [norm_smul, hsmul_norm]
  calc
    (2 * Real.pi)⁻¹ * ‖C.integral _‖
        ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * r * ((2 * M_R + 1) * |t - s|)) := by gcongr
    _ = (r * (2 * M_R + 1)) * |t - s| := by field_simp [Real.pi_ne_zero]

private lemma finrank_range_homotopy_circle {ν : ℕ} (hν : ν = 0 ∨ ν = 1) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hbound : ∀ z ∈ Metric.sphere c r,
      (∀ k : ℤ, z ≠ unperturbedEigenvalue ν k) ∧ ‖birmanSchwingerOp ν q z‖ ≤ 1 / 2)
    [Module.Finite ℂ
      (LinearMap.range (rieszProjection (hillOperator 0 ((-1 : ℂ) ^ ν))
        (TauCeti.Contour.circleCycle c r)).toLinearMap)] :
    Module.Finite ℂ
        (LinearMap.range (rieszProjection (hillOperator q ((-1 : ℂ) ^ ν))
          (TauCeti.Contour.circleCycle c r)).toLinearMap) ∧
      Module.finrank ℂ
          (LinearMap.range (rieszProjection (hillOperator q ((-1 : ℂ) ^ ν))
            (TauCeti.Contour.circleCycle c r)).toLinearMap) =
        Module.finrank ℂ
          (LinearMap.range (rieszProjection (hillOperator 0 ((-1 : ℂ) ^ ν))
            (TauCeti.Contour.circleCycle c r)).toLinearMap) := by
  let C := TauCeti.Contour.circleCycle c r
  have hres_t : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
      Metric.sphere c r ⊆ (hillOperator (fun x ↦ (t : ℂ) * q x) ((-1 : ℂ) ^ ν)).resolventSet := by
    intro t ht z hz
    obtain ⟨hze, hK⟩ := hbound z hz
    have hqt : IntegrableOn (fun x ↦ (t : ℂ) * q x) (Set.Icc (0 : ℝ) 1) volume := hq.const_mul _
    have hKt : ‖birmanSchwingerOp ν (fun x ↦ (t : ℂ) * q x) z‖ < 1 := by
      rw [birmanSchwingerOp_smul_potential hq hze (t : ℂ)]
      have hnorm : ‖(t : ℂ) • birmanSchwingerOp ν q z‖ ≤
          ‖(t : ℂ)‖ * ‖birmanSchwingerOp ν q z‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
        rw [smul_apply, norm_smul, mul_assoc]
        exact mul_le_mul_of_nonneg_left ((birmanSchwingerOp ν q z).le_opNorm v) (norm_nonneg _)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1] at hnorm
      have hle : t * ‖birmanSchwingerOp ν q z‖ ≤ 1 * (1 / 2) := by gcongr; exact ht.2
      linarith
    exact mem_resolventSet_hillOperator_of_norm_birmanSchwingerOp_lt_one hν hqt hze hKt
  let P : ℝ → HillSpace →L[ℂ] HillSpace := fun t ↦
    rieszProjection (hillOperator (fun x ↦ (t : ℂ) * q x) ((-1 : ℂ) ^ ν)) C
  have hP_idem : ∀ t ∈ Set.Icc (0 : ℝ) 1, P t * P t = P t := fun t ht ↦
    rieszProjection_mul_self (isSpectralCycle_inter_ball_circleCycle hr (hres_t t ht))
  have hP_zero : P 0 = rieszProjection (hillOperator 0 ((-1 : ℂ) ^ ν)) C := by
    dsimp only [P]
    have hfun : (fun x : ℝ ↦ ((0 : ℝ) : ℂ) * q x) = (0 : ℝ → ℂ) := by ext x; simp
    rw [hfun]
  have hP_one : P 1 = rieszProjection (hillOperator q ((-1 : ℂ) ^ ν)) C := by
    dsimp only [P]
    have hfun : (fun x : ℝ ↦ ((1 : ℝ) : ℂ) * q x) = q := by ext x; simp
    rw [hfun]
  obtain ⟨M_R, hM_R_nn, hM_R⟩ :=
    exists_norm_unperturbedResolventToContinuous_le_on_sphere hr fun z hz ↦ (hbound z hz).1
  let L_lip : ℝ := r * (2 * M_R + 1)
  have hL_lip_pos : 0 < L_lip := mul_pos hr (by linarith)
  have hP_lip : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖P t - P s‖ ≤ L_lip * |t - s| :=
    rieszProjection_circleCycle_homotopy_lip hν hq hr hbound hres_t hM_R
  obtain ⟨N, hN⟩ := exists_nat_gt L_lip
  have hN_pos : 0 < N := by
    have : (0 : ℝ) < (N : ℝ) := hL_lip_pos.trans hN
    exact_mod_cast this
  have hfin0 : Module.Finite ℂ (LinearMap.range (P 0).toLinearMap) := by
    rw [hP_zero]; infer_instance
  have h1 := finrank_step_induction hN_pos hP_idem hP_lip hN N le_rfl
  have hNN : (N : ℝ) / (N : ℝ) = 1 := div_self (Nat.cast_ne_zero.mpr hN_pos.ne')
  rw [hNN, hP_one, hP_zero] at h1
  exact h1

/-- **Two-dimensionality of pair spectral subspaces.** For every
$m \ge \mathrm{spectralThreshold}\,\nu\,q$, the range of `pairProjection ν q m` is two-dimensional.
-/
theorem moduleFinite_range_pairProjection {ν : ℕ} (hν : ν = 0 ∨ ν = 1) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) {m : ℕ} (hm : spectralThreshold ν q ≤ m) :
    Module.Finite ℂ (LinearMap.range (pairProjection ν q m).toLinearMap) := by
  have hfin0 : Module.Finite ℂ
      (LinearMap.range (rieszProjection (hillOperator 0 ((-1 : ℂ) ^ ν))
        (TauCeti.Contour.circleCycle (unperturbedEigenvalue ν (m : ℤ))
          (localizationRadius q))).toLinearMap) := by
    have heq := rieszProjection_pairCycle_zero_eq hν hq hm
    rw [pairCycle_def] at heq
    rw [heq]
    exact moduleFinite_range_pairProjection_zero hν m
  rw [pairProjection_def, pairCycle_def]
  exact (@finrank_range_homotopy_circle ν hν q hq (unperturbedEigenvalue ν (m : ℤ))
    (localizationRadius q) (localizationRadius_pos q)
    (fun z hz ↦ exterior_bound_of_sphere_pair hν hq hm hz) hfin0).1

theorem finrank_range_pairProjection {ν : ℕ} (hν : ν = 0 ∨ ν = 1) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) {m : ℕ} (hm : spectralThreshold ν q ≤ m) :
    Module.finrank ℂ (LinearMap.range (pairProjection ν q m).toLinearMap) = 2 := by
  have hfin0 : Module.Finite ℂ
      (LinearMap.range (rieszProjection (hillOperator 0 ((-1 : ℂ) ^ ν))
        (TauCeti.Contour.circleCycle (unperturbedEigenvalue ν (m : ℤ))
          (localizationRadius q))).toLinearMap) := by
    have heq := rieszProjection_pairCycle_zero_eq hν hq hm
    rw [pairCycle_def] at heq
    rw [heq]
    exact moduleFinite_range_pairProjection_zero hν m
  have heq0 := rieszProjection_pairCycle_zero_eq hν hq hm
  rw [pairCycle_def] at heq0
  rw [pairProjection_def, pairCycle_def,
    (@finrank_range_homotopy_circle ν hν q hq (unperturbedEigenvalue ν (m : ℤ))
      (localizationRadius q) (localizationRadius_pos q)
      (fun z hz ↦ exterior_bound_of_sphere_pair hν hq hm hz) hfin0).2,
    heq0]
  exact finrank_range_pairProjection_zero hν ((one_le_spectralThreshold ν q).trans hm)

/-! ### Big-circle projection convergence, cumulative dimensions, and completeness in `HillSpace` -/

private lemma integral_circle_inv_sub_sq_le_of_half_lt {R a : ℝ} (hR : 0 < R)
    (ha_half : R / 2 < a) (hne : a ≠ R) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), 1 / ‖circleMap 0 R θ - (a : ℂ)‖ ^ 2) ≤
      16 / (|R - a| * R) := by
  have ha_pos : 0 < a := lt_trans (by positivity) ha_half
  have hper : Function.Periodic (fun θ : ℝ ↦ 1 / ‖circleMap 0 R θ - (a : ℂ)‖ ^ 2) (2 * Real.pi) :=
    fun θ ↦ by
      have h1 : circleMap 0 R (θ + 2 * Real.pi) = circleMap 0 R θ := by
        simp only [circleMap, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
        rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      dsimp only
      rw [h1]
  have hint_shift :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), 1 / ‖circleMap 0 R θ - (a : ℂ)‖ ^ 2) =
        ∫ θ in (-Real.pi)..Real.pi, 1 / ‖circleMap 0 R θ - (a : ℂ)‖ ^ 2 := by
    have h1 := hper.intervalIntegral_add_eq (-Real.pi) 0
    have h2 : (-Real.pi) + 2 * Real.pi = Real.pi := by ring
    rw [h2, zero_add] at h1
    exact h1.symm
  rw [hint_shift]
  have hsin_low : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      (R - a) ^ 2 + (4 * R * a / Real.pi ^ 2) * θ ^ 2 ≤ ‖circleMap 0 R θ - (a : ℂ)‖ ^ 2 := by
    intro θ hθ
    have hnormSq : ‖circleMap 0 R θ - (a : ℂ)‖ ^ 2 =
        (R - a) ^ 2 + 4 * R * a * Real.sin (θ / 2) ^ 2 := by
      rw [Complex.sq_norm]
      have hre : (circleMap 0 R θ - (a : ℂ)).re = R * Real.cos θ - a := by
        simp [circleMap, Complex.mul_re, Complex.exp_ofReal_mul_I_re]
      have him : (circleMap 0 R θ - (a : ℂ)).im = R * Real.sin θ := by
        simp [circleMap, Complex.mul_im, Complex.exp_ofReal_mul_I_im]
      rw [Complex.normSq_apply, hre, him]
      have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
        have hcos2 := Real.cos_two_mul (θ / 2)
        rw [show 2 * (θ / 2) = θ by ring] at hcos2
        have hsin2 := Real.sin_sq_add_cos_sq (θ / 2)
        linarith
      have hsin_double : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
        simpa [show 2 * (θ / 2) = θ by ring] using Real.sin_two_mul (θ / 2)
      have hsin2 := Real.sin_sq_add_cos_sq (θ / 2)
      rw [hcos, hsin_double]
      calc
        (R * (1 - 2 * Real.sin (θ / 2) ^ 2) - a) * (R * (1 - 2 * Real.sin (θ / 2) ^ 2) - a) +
            R * (2 * Real.sin (θ / 2) * Real.cos (θ / 2)) *
              (R * (2 * Real.sin (θ / 2) * Real.cos (θ / 2)))
            = (R - a) ^ 2 + 4 * R * a * Real.sin (θ / 2) ^ 2 -
                4 * R ^ 2 * Real.sin (θ / 2) ^ 2 *
                  (1 - Real.sin (θ / 2) ^ 2 - Real.cos (θ / 2) ^ 2) := by ring
        _ = (R - a) ^ 2 + 4 * R * a * Real.sin (θ / 2) ^ 2 := by
              have hzero : 1 - Real.sin (θ / 2) ^ 2 - Real.cos (θ / 2) ^ 2 = 0 := by linarith
              rw [hzero, mul_zero, sub_zero]
    rw [hnormSq]
    have hsin_θ : |θ / 2| ≤ Real.pi / 2 := by
      rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨hθ.1, hθ.2⟩) (by norm_num)
    have hsin_bd := Real.mul_abs_le_abs_sin hsin_θ
    have hsq_sin : θ ^ 2 / Real.pi ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by
      have h1 : |θ| / Real.pi ≤ |Real.sin (θ / 2)| := by
        have h1' := hsin_bd
        rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)] at h1'
        have hdiv : (2 / Real.pi) * (|θ| / 2) = |θ| / Real.pi := by field_simp
        linarith
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      rw [div_pow, sq_abs, sq_abs] at h2
      exact h2
    have h4 : 0 ≤ 4 * R * a := by positivity
    calc
      (R - a) ^ 2 + (4 * R * a / Real.pi ^ 2) * θ ^ 2
          = (R - a) ^ 2 + 4 * R * a * (θ ^ 2 / Real.pi ^ 2) := by ring
      _ ≤ (R - a) ^ 2 + 4 * R * a * Real.sin (θ / 2) ^ 2 := by gcongr
  let c₀ : ℝ := |R - a|
  let c₁ : ℝ := Real.sqrt (4 * R * a / Real.pi ^ 2)
  have hc₀_pos : 0 < c₀ := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
  have hc₁_pos : 0 < c₁ := Real.sqrt_pos.mpr (by positivity)
  have hc₁_sq : c₁ ^ 2 = 4 * R * a / Real.pi ^ 2 := Real.sq_sqrt (by positivity)
  have hc₀_sq : c₀ ^ 2 = (R - a) ^ 2 := sq_abs _
  have hint_le :
      (∫ θ in (-Real.pi)..Real.pi, 1 / ‖circleMap 0 R θ - (a : ℂ)‖ ^ 2) ≤
        ∫ θ in (-Real.pi)..Real.pi, 1 / (c₀ ^ 2 + (c₁ * θ) ^ 2) := by
    refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) ?_ ?_ fun θ hθ ↦ ?_
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])]
      refine continuousOn_const.div ?_ fun θ _ ↦ ?_
      · exact ((continuous_circleMap 0 R).sub continuous_const).norm.pow 2 |>.continuousOn
      · refine pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun heq ↦ ?_))
        have h1 := congrArg (fun z : ℂ ↦ ‖z‖) heq
        simp only [norm_circleMap_zero, abs_of_pos hR, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos ha_pos] at h1
        exact hne h1.symm
    · refine ContinuousOn.intervalIntegrable ?_
      refine (continuous_const.div ?_ fun θ ↦ ?_).continuousOn
      · fun_prop
      · positivity
    · have h1 : c₀ ^ 2 + (c₁ * θ) ^ 2 ≤ ‖circleMap 0 R θ - (a : ℂ)‖ ^ 2 := by
        rw [hc₀_sq, mul_pow, hc₁_sq]
        exact hsin_low θ hθ
      exact one_div_le_one_div_of_le (by positivity) h1
  have hderiv : ∀ θ : ℝ,
      HasDerivAt (fun x : ℝ ↦ (c₀ * c₁)⁻¹ * Real.arctan (c₁ * x / c₀))
        (1 / (c₀ ^ 2 + (c₁ * θ) ^ 2)) θ := fun θ ↦ by
    have hinner : HasDerivAt (fun x : ℝ ↦ c₁ * x / c₀) (c₁ / c₀) θ := by
      simpa using ((hasDerivAt_id θ).const_mul c₁).div_const c₀
    have harctan : HasDerivAt (fun x : ℝ ↦ Real.arctan (c₁ * x / c₀))
        ((1 + (c₁ * θ / c₀) ^ 2)⁻¹ * (c₁ / c₀)) θ := by
      simpa only [Function.comp_def, one_div] using
        (Real.hasDerivAt_arctan (c₁ * θ / c₀)).comp θ hinner
    have hmul := harctan.const_mul (c₀ * c₁)⁻¹
    have hscal : (c₀ * c₁)⁻¹ * ((1 + (c₁ * θ / c₀) ^ 2)⁻¹ * (c₁ / c₀)) =
        1 / (c₀ ^ 2 + (c₁ * θ) ^ 2) := by
      field_simp [hc₀_pos.ne', hc₁_pos.ne']
    exact hscal ▸ hmul
  have hint_eval :
      (∫ θ in (-Real.pi)..Real.pi, 1 / (c₀ ^ 2 + (c₁ * θ) ^ 2)) =
        (c₀ * c₁)⁻¹ * (Real.arctan (c₁ * Real.pi / c₀) - Real.arctan (c₁ * (-Real.pi) / c₀)) := by
    have hanti : (c₀ * c₁)⁻¹ * Real.arctan (c₁ * Real.pi / c₀) -
          (c₀ * c₁)⁻¹ * Real.arctan (c₁ * (-Real.pi) / c₀) =
        (c₀ * c₁)⁻¹ * (Real.arctan (c₁ * Real.pi / c₀) -
          Real.arctan (c₁ * (-Real.pi) / c₀)) := by ring
    rw [← hanti]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hderiv θ) ?_
    refine (continuous_const.div ?_ fun θ ↦ by positivity).continuousOn.intervalIntegrable
    fun_prop
  have harctan_le :
      Real.arctan (c₁ * Real.pi / c₀) - Real.arctan (c₁ * (-Real.pi) / c₀) ≤ Real.pi := by
    linarith [Real.arctan_lt_pi_div_two (c₁ * Real.pi / c₀),
      Real.neg_pi_div_two_lt_arctan (c₁ * (-Real.pi) / c₀)]
  have hc₁_ge : R / Real.pi ≤ c₁ := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ R / Real.pi)]
    refine Real.sqrt_le_sqrt ?_
    rw [div_pow]
    have h1 : R ^ 2 ≤ 4 * R * a := by
      have : 0 ≤ R := hR.le
      nlinarith
    exact div_le_div_of_nonneg_right h1 (sq_nonneg Real.pi)
  calc
    (∫ θ in (-Real.pi)..Real.pi, 1 / ‖circleMap 0 R θ - (a : ℂ)‖ ^ 2)
        ≤ (c₀ * c₁)⁻¹ * (Real.arctan (c₁ * Real.pi / c₀) -
            Real.arctan (c₁ * (-Real.pi) / c₀)) := by
          rw [← hint_eval]; exact hint_le
    _ ≤ (c₀ * c₁)⁻¹ * Real.pi := by gcongr
    _ = Real.pi / (c₀ * c₁) := by rw [inv_mul_eq_div]
    _ ≤ Real.pi / (c₀ * (R / Real.pi)) := by gcongr
    _ = Real.pi ^ 2 / (c₀ * R) := by field_simp [Real.pi_ne_zero]
    _ ≤ 16 / (|R - a| * R) := by
        have hpi16 : Real.pi ^ 2 ≤ 16 := by
          have h1 := Real.pi_lt_four
          have h2 := Real.pi_pos
          nlinarith
        have hc0R : 0 < c₀ * R := mul_pos hc₀_pos hR
        exact div_le_div_of_nonneg_right hpi16 hc0R.le

private lemma integral_circle_inv_sub_sq_le {R a : ℝ} (hR : 0 < R) (ha : 0 ≤ a)
    (hne : a ≠ R) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), 1 / ‖circleMap 0 R θ - (a : ℂ)‖ ^ 2) ≤
      16 / (|R - a| * R) := by
  by_cases ha_half : a ≤ R / 2
  · have hsub_ge : R / 2 ≤ |R - a| := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hpt_le : ∀ θ : ℝ, 1 / ‖circleMap 0 R θ - (a : ℂ)‖ ^ 2 ≤ 1 / (R - a) ^ 2 := fun θ ↦ by
      have htri : |R - a| ≤ ‖circleMap 0 R θ - (a : ℂ)‖ := by
        have h1 : ‖circleMap 0 R θ‖ - ‖(a : ℂ)‖ ≤ ‖circleMap 0 R θ - (a : ℂ)‖ :=
          norm_sub_norm_le _ _
        have h2 : ‖(a : ℂ)‖ - ‖circleMap 0 R θ‖ ≤ ‖circleMap 0 R θ - (a : ℂ)‖ := by
          rw [norm_sub_rev]; exact norm_sub_norm_le _ _
        simp only [norm_circleMap_zero, abs_of_pos hR, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ha] at h1 h2
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hsq : (R - a) ^ 2 ≤ ‖circleMap 0 R θ - (a : ℂ)‖ ^ 2 := by
        rw [← sq_abs (R - a), ← sq_abs ‖circleMap 0 R θ - (a : ℂ)‖]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (by simpa [abs_of_nonneg (norm_nonneg _)] using htri) 2
      exact one_div_le_one_div_of_le (sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm)) hsq
    have hint_le :
        (∫ θ in (0 : ℝ)..(2 * Real.pi), 1 / ‖circleMap 0 R θ - (a : ℂ)‖ ^ 2) ≤
          ∫ _θ in (0 : ℝ)..(2 * Real.pi), (1 / (R - a) ^ 2 : ℝ) := by
      refine intervalIntegral.integral_mono_on (by positivity) ?_ intervalIntegrable_const
        fun θ _ ↦ hpt_le θ
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by positivity)]
      refine continuousOn_const.div ?_ fun θ _ ↦ ?_
      · exact ((continuous_circleMap 0 R).sub continuous_const).norm.pow 2 |>.continuousOn
      · refine pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun heq ↦ ?_))
        have h1 := congrArg (fun z : ℂ ↦ ‖z‖) heq
        simp only [norm_circleMap_zero, abs_of_pos hR, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ha] at h1
        exact hne h1.symm
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint_le
    have hbd : 2 * Real.pi * (1 / (R - a) ^ 2) ≤ 16 / (|R - a| * R) := by
      have habs_pos : 0 < |R - a| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
      have hsq : (R - a) ^ 2 = |R - a| ^ 2 := (sq_abs _).symm
      rw [hsq]
      calc
        2 * Real.pi * (1 / |R - a| ^ 2) = 2 * Real.pi / (|R - a| * |R - a|) := by ring
        _ ≤ 2 * Real.pi / (|R - a| * (R / 2)) := by gcongr
        _ = 4 * Real.pi / (|R - a| * R) := by ring
        _ ≤ 16 / (|R - a| * R) := by
          gcongr; linarith [Real.pi_lt_four]
    exact hint_le.trans hbd
  · exact integral_circle_inv_sub_sq_le_of_half_lt hR (not_le.mp ha_half) hne

private lemma summable_cutoff_inv_norm_circleMap_sq {ν M : ℕ} (hν : ν = 0 ∨ ν = 1)
    {q : ℝ → ℂ} (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume)
    (hM : spectralThreshold ν q ≤ M) :
    let K : ℕ := 2 * M + 1 + ν
    let R_M : ℝ := spectralCutoffRadius ν M
    (∀ k : ℤ, Continuous (fun θ : ℝ ↦ 1 / ‖circleMap 0 R_M θ - unperturbedEigenvalue ν k‖ ^ 2)) ∧
    (∀ k : ℤ, ∀ θ : ℝ, ‖(1 / ‖circleMap 0 R_M θ - unperturbedEigenvalue ν k‖ ^ 2 : ℝ)‖ ≤
      1 / ((K : ℝ) ^ 2 - (2 * (k : ℝ) + (ν : ℝ)) ^ 2) ^ 2) ∧
    Summable (fun k : ℤ ↦ 1 / ((K : ℝ) ^ 2 - (2 * (k : ℝ) + (ν : ℝ)) ^ 2) ^ 2) := by
  let K : ℕ := 2 * M + 1 + ν
  let R_M : ℝ := spectralCutoffRadius ν M
  have hR_M_pos : 0 < R_M := spectralCutoffRadius_pos ν M
  have hR_M_eq : R_M = ((K : ℝ) * Real.pi) ^ 2 := by
    dsimp only [R_M, K]; rw [spectralCutoffRadius_def]; push_cast; ring
  have hterm_cont : ∀ k : ℤ,
      Continuous (fun θ : ℝ ↦ 1 / ‖circleMap 0 R_M θ - unperturbedEigenvalue ν k‖ ^ 2) := fun k ↦ by
    refine continuous_const.div ?_ fun θ ↦ ?_
    · exact ((continuous_circleMap 0 R_M).sub continuous_const).norm.pow 2
    · refine pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ?_))
      have hz_sph : circleMap 0 R_M θ ∈ Metric.sphere (0 : ℂ) R_M := by
        rw [mem_sphere, dist_zero_right, norm_circleMap_zero, abs_of_pos hR_M_pos]
      exact (exterior_bound_of_sphere_cutoff hν hq hM hz_sph).1 k
  have hterm_dom : ∀ k : ℤ, ∀ θ : ℝ,
      ‖(1 / ‖circleMap 0 R_M θ - unperturbedEigenvalue ν k‖ ^ 2 : ℝ)‖ ≤
        1 / ((K : ℝ) ^ 2 - (2 * (k : ℝ) + (ν : ℝ)) ^ 2) ^ 2 := fun k θ ↦ by
    rw [Real.norm_of_nonneg (by positivity)]
    have htri : |((K : ℝ) ^ 2 - (2 * (k : ℝ) + (ν : ℝ)) ^ 2)| * Real.pi ^ 2 ≤
        ‖circleMap 0 R_M θ - unperturbedEigenvalue ν k‖ := by
      have htri0 : |‖circleMap 0 R_M θ‖ - ‖unperturbedEigenvalue ν k‖| ≤
          ‖circleMap 0 R_M θ - unperturbedEigenvalue ν k‖ := by
        rw [abs_sub_le_iff]
        exact ⟨by linarith [norm_sub_norm_le (circleMap 0 R_M θ) (unperturbedEigenvalue ν k)],
          by
            rw [norm_sub_rev]
            linarith [norm_sub_norm_le (unperturbedEigenvalue ν k) (circleMap 0 R_M θ)]⟩
      refine le_trans ?_ htri0
      rw [norm_circleMap_zero, abs_of_pos hR_M_pos, hR_M_eq, norm_unperturbedEigenvalue]
      have heq : ((K : ℝ) * Real.pi) ^ 2 - ((2 * k + (ν : ℤ) : ℝ) * Real.pi) ^ 2 =
          ((K : ℝ) ^ 2 - (2 * (k : ℝ) + (ν : ℝ)) ^ 2) * Real.pi ^ 2 := by
        push_cast; ring
      rw [heq, abs_mul, abs_of_nonneg (sq_nonneg Real.pi)]
    have hne_K : (K : ℤ) ^ 2 ≠ (2 * k + (ν : ℤ)) ^ 2 := by
      dsimp only [K]
      intro hsq
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h2 <;> omega
    have hne_r : ((K : ℝ) ^ 2 - (2 * (k : ℝ) + (ν : ℝ)) ^ 2) ≠ 0 := by
      have : ((K : ℤ) ^ 2 - (2 * k + (ν : ℤ)) ^ 2 : ℤ) ≠ 0 := sub_ne_zero.mpr hne_K
      exact_mod_cast this
    have hlow1 : |((K : ℝ) ^ 2 - (2 * (k : ℝ) + (ν : ℝ)) ^ 2)| ≤
        ‖circleMap 0 R_M θ - unperturbedEigenvalue ν k‖ := by
      have hpi1 : 1 ≤ Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
      have hnn : 0 ≤ |((K : ℝ) ^ 2 - (2 * (k : ℝ) + (ν : ℝ)) ^ 2)| := abs_nonneg _
      nlinarith
    have hsq : ((K : ℝ) ^ 2 - (2 * (k : ℝ) + (ν : ℝ)) ^ 2) ^ 2 ≤
        ‖circleMap 0 R_M θ - unperturbedEigenvalue ν k‖ ^ 2 := by
      rw [← sq_abs ((K : ℝ) ^ 2 - (2 * (k : ℝ) + (ν : ℝ)) ^ 2),
        ← sq_abs ‖circleMap 0 R_M θ - unperturbedEigenvalue ν k‖]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (by simpa [abs_of_nonneg (norm_nonneg _)] using hlow1) 2
    exact one_div_le_one_div_of_le (sq_pos_of_ne_zero hne_r) hsq
  let g_dom : ℤ → ℝ := fun m₁ ↦
    if m₁ = 0 ∨ m₁ = (2 * K : ℤ) then (0 : ℝ) else 1 / ((|m₁| : ℝ) * |(2 * K : ℤ) - m₁|)
  have hg_dom_sum : Summable g_dom := summable_inv_natAbs_mul_sub (2 * K : ℤ)
  let σ : ℤ → ℤ := fun k ↦ (K : ℤ) - (2 * k + (ν : ℤ))
  have hσ_inj : Function.Injective σ := fun a b hab ↦ by dsimp only [σ] at hab; omega
  have hdom_sum : Summable (fun k : ℤ ↦ 1 / ((K : ℝ) ^ 2 - (2 * (k : ℝ) + (ν : ℝ)) ^ 2) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      (hg_dom_sum.comp_injective hσ_inj)
    have hσ_ne0 : (K : ℤ) - (2 * k + (ν : ℤ)) ≠ 0 := by dsimp only [K]; omega
    have hσ_ne2K : (K : ℤ) - (2 * k + (ν : ℤ)) ≠ (2 * K : ℤ) := by dsimp only [K]; omega
    dsimp only [g_dom, σ, Function.comp_apply]
    have hdisj : ¬ ((K : ℤ) - (2 * k + (ν : ℤ)) = 0 ∨
        (K : ℤ) - (2 * k + (ν : ℤ)) = (2 * K : ℤ)) := by
      rintro (h | h) <;> [exact hσ_ne0 h; exact hσ_ne2K h]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdisj]
    have hden_eq : |((K : ℝ) ^ 2 - (2 * (k : ℝ) + (ν : ℝ)) ^ 2)| =
        |(((K : ℤ) - (2 * k + (ν : ℤ)) : ℤ) : ℝ)| *
          ((|2 * (K : ℤ) - ((K : ℤ) - (2 * k + (ν : ℤ)))| : ℤ) : ℝ) := by
      have h1 : (K : ℝ) ^ 2 - (2 * (k : ℝ) + (ν : ℝ)) ^ 2 =
          (((K : ℤ) - (2 * k + (ν : ℤ)) : ℤ) : ℝ) *
            ((2 * (K : ℤ) - ((K : ℤ) - (2 * k + (ν : ℤ))) : ℤ) : ℝ) := by
        push_cast; ring
      rw [h1, abs_mul, Int.cast_abs]
    have hge1 : 1 ≤ |((K : ℝ) ^ 2 - (2 * (k : ℝ) + (ν : ℝ)) ^ 2)| := by
      have h1 : (1 : ℤ) ≤ |(K : ℤ) ^ 2 - (2 * k + (ν : ℤ)) ^ 2| := by
        refine Int.one_le_abs (sub_ne_zero.mpr fun hsq ↦ ?_)
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h2 <;> dsimp only [K] at * <;> omega
      have h2 : (1 : ℝ) ≤ ((|(K : ℤ) ^ 2 - (2 * k + (ν : ℤ)) ^ 2| : ℤ) : ℝ) := by exact_mod_cast h1
      simpa [Int.cast_abs] using h2
    have hpos_den : 0 < |((K : ℝ) ^ 2 - (2 * (k : ℝ) + (ν : ℝ)) ^ 2)| := by linarith
    have hsq_ge : |((K : ℝ) ^ 2 - (2 * (k : ℝ) + (ν : ℝ)) ^ 2)| ≤
        ((K : ℝ) ^ 2 - (2 * (k : ℝ) + (ν : ℝ)) ^ 2) ^ 2 := by
      rw [← sq_abs ((K : ℝ) ^ 2 - (2 * (k : ℝ) + (ν : ℝ)) ^ 2)]
      exact le_self_pow₀ hge1 (by norm_num)
    calc
      1 / ((K : ℝ) ^ 2 - (2 * (k : ℝ) + (ν : ℝ)) ^ 2) ^ 2
          ≤ 1 / |((K : ℝ) ^ 2 - (2 * (k : ℝ) + (ν : ℝ)) ^ 2)| :=
        one_div_le_one_div_of_le hpos_den hsq_ge
      _ = 1 / (|(((K : ℤ) - (2 * k + (ν : ℤ)) : ℤ) : ℝ)| *
            ((|2 * (K : ℤ) - ((K : ℤ) - (2 * k + (ν : ℤ)))| : ℤ) : ℝ)) := by
          rw [hden_eq]
  exact ⟨hterm_cont, hterm_dom, hdom_sum⟩

private lemma integral_cutoff_tsum_inv_norm_circleMap_sq_le {ν M : ℕ}
    (hν : ν = 0 ∨ ν = 1) {q : ℝ → ℂ} (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume)
    (hM : spectralThreshold ν q ≤ M) :
    let R_M : ℝ := spectralCutoffRadius ν M
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∑' k : ℤ, 1 / ‖circleMap 0 R_M θ - unperturbedEigenvalue ν k‖ ^ 2) ≤
      (16 / R_M) * ∑' k : ℤ, 1 / ‖(R_M : ℂ) - unperturbedEigenvalue ν k‖ := by
  let K : ℕ := 2 * M + 1 + ν
  let R_M : ℝ := spectralCutoffRadius ν M
  have hR_M_pos : 0 < R_M := spectralCutoffRadius_pos ν M
  obtain ⟨hterm_cont, hterm_dom, hdom_sum⟩ :=
    summable_cutoff_inv_norm_circleMap_sq hν hq hM
  have hint_tsum_eq :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∑' k : ℤ, 1 / ‖circleMap 0 R_M θ - unperturbedEigenvalue ν k‖ ^ 2) =
        ∑' k : ℤ, ∫ θ in (0 : ℝ)..(2 * Real.pi),
          1 / ‖circleMap 0 R_M θ - unperturbedEigenvalue ν k‖ ^ 2 := by
    have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    simp_rw [intervalIntegral.integral_of_le h2pi]
    refine (integral_tsum_of_summable_integral_norm
      (fun k ↦ (hterm_cont k).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self) ?_).symm
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (hdom_sum.mul_left (2 * Real.pi))
    have hint_le :
        (∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
            ‖(1 / ‖circleMap 0 R_M θ - unperturbedEigenvalue ν k‖ ^ 2 : ℝ)‖) ≤
          ∫ _θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
            1 / ((K : ℝ) ^ 2 - (2 * (k : ℝ) + (ν : ℝ)) ^ 2) ^ 2 := by
      refine setIntegral_mono_on
        ((hterm_cont k).norm.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun θ _ ↦
        hterm_dom k θ
    calc
      (∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
          ‖(1 / ‖circleMap 0 R_M θ - unperturbedEigenvalue ν k‖ ^ 2 : ℝ)‖)
          ≤ ∫ _θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
              1 / ((K : ℝ) ^ 2 - (2 * (k : ℝ) + (ν : ℝ)) ^ 2) ^ 2 := hint_le
      _ = (2 * Real.pi) * (1 / ((K : ℝ) ^ 2 - (2 * (k : ℝ) + (ν : ℝ)) ^ 2) ^ 2) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le h2pi, sub_zero]
  dsimp only
  rw [hint_tsum_eq]
  have hze_R : ∀ k : ℤ, (R_M : ℂ) ≠ unperturbedEigenvalue ν k := by
    have hz_sph : (R_M : ℂ) ∈ Metric.sphere (0 : ℂ) R_M := by
      rw [mem_sphere, dist_zero_right, Complex.norm_of_nonneg hR_M_pos.le]
    exact (exterior_bound_of_sphere_cutoff hν hq hM hz_sph).1
  have hsum_R := summable_inv_norm_sub_unperturbedEigenvalue hze_R
  have hterm_bd : ∀ k : ℤ,
      (∫ θ in (0 : ℝ)..(2 * Real.pi), 1 / ‖circleMap 0 R_M θ - unperturbedEigenvalue ν k‖ ^ 2) ≤
        (16 / R_M) * (1 / ‖(R_M : ℂ) - unperturbedEigenvalue ν k‖) := fun k ↦ by
    let a : ℝ := ((2 * k + (ν : ℤ) : ℝ) * Real.pi) ^ 2
    have ha_nn : 0 ≤ a := sq_nonneg _
    have hμ_eq : unperturbedEigenvalue ν k = (a : ℂ) := by
      dsimp only [a]; rw [unperturbedEigenvalue_eq_ofReal]
    have hne_a : a ≠ R_M := fun h ↦ by apply hze_R k; rw [hμ_eq, h]
    have hnorm_eq : |R_M - a| = ‖(R_M : ℂ) - unperturbedEigenvalue ν k‖ := by
      rw [hμ_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    calc
      (∫ θ in (0 : ℝ)..(2 * Real.pi), 1 / ‖circleMap 0 R_M θ - unperturbedEigenvalue ν k‖ ^ 2)
          = ∫ θ in (0 : ℝ)..(2 * Real.pi), 1 / ‖circleMap 0 R_M θ - (a : ℂ)‖ ^ 2 := by
            simp only [hμ_eq]
      _ ≤ 16 / (|R_M - a| * R_M) := integral_circle_inv_sub_sq_le hR_M_pos ha_nn hne_a
      _ = (16 / R_M) * (1 / ‖(R_M : ℂ) - unperturbedEigenvalue ν k‖) := by
          rw [hnorm_eq]; ring
  have hsum_int : Summable (fun k : ℤ ↦
      ∫ θ in (0 : ℝ)..(2 * Real.pi), 1 / ‖circleMap 0 R_M θ - unperturbedEigenvalue ν k‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun k ↦ intervalIntegral.integral_nonneg (by positivity)
      fun θ _ ↦ by positivity) hterm_bd (hsum_R.mul_left (16 / R_M))
  calc
    ∑' k : ℤ, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        1 / ‖circleMap 0 R_M θ - unperturbedEigenvalue ν k‖ ^ 2
        ≤ ∑' k : ℤ, (16 / R_M) * (1 / ‖(R_M : ℂ) - unperturbedEigenvalue ν k‖) :=
      hsum_int.tsum_le_tsum hterm_bd (hsum_R.mul_left (16 / R_M))
    _ = (16 / R_M) * ∑' k : ℤ, 1 / ‖(R_M : ℂ) - unperturbedEigenvalue ν k‖ := tsum_mul_left

/-- **Big-circle projection convergence.** $\|Q_{M,q,\nu} - Q_{M,0,\nu}\| \to 0$ as $M \to \infty$
(in fact $O(\log M / M)$). -/
theorem exists_norm_cumulativeProjection_sub_zero_le {ν : ℕ} (hν : ν = 0 ∨ ν = 1) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) :
    ∃ C > 0, ∀ M : ℕ, spectralThreshold ν q ≤ M →
      ‖cumulativeProjection ν q M - cumulativeProjection ν 0 M‖ ≤
        C * Real.log (((2 * M + 1 + ν : ℕ) : ℝ) + 2) / ((2 * M + 1 + ν : ℕ) : ℝ) := by
  obtain ⟨C_cut, hC_cut, hcut_sum⟩ := exists_cutoff_sum_inv_sub_unperturbed_le ν
  set Q₁ : ℝ := ∫ t in Set.Icc (0 : ℝ) 1, ‖q t‖
  have hQ₁_nn : 0 ≤ Q₁ := integral_nonneg fun _ ↦ norm_nonneg _
  let C_total : ℝ := (16 * Q₁ / Real.pi) * C_cut + 1
  refine ⟨C_total, by positivity, fun M hM ↦ ?_⟩
  let R_M : ℝ := spectralCutoffRadius ν M
  have hR_M_pos : 0 < R_M := spectralCutoffRadius_pos ν M
  let C := cumulativeCycle ν M
  have htr : Cycle.trace C = Metric.sphere 0 R_M := by
    dsimp only [C]; rw [cumulativeCycle_def, Cycle.trace_circleCycle, abs_of_pos hR_M_pos]
  have hC_res_q : C.IsIn (hillOperator q ((-1 : ℂ) ^ ν)).resolventSet := by
    rw [Cycle.isIn_iff, htr]
    intro z hz
    obtain ⟨hze, hK⟩ := exterior_bound_of_sphere_cutoff hν hq hM hz
    exact mem_resolventSet_hillOperator_of_norm_birmanSchwingerOp_lt_one hν hq hze
      (hK.trans_lt (by norm_num))
  have hC_res_0 : C.IsIn (hillOperator 0 ((-1 : ℂ) ^ ν)).resolventSet := by
    rw [Cycle.isIn_iff, htr]
    intro z hz
    obtain ⟨hze, _⟩ := exterior_bound_of_sphere_cutoff hν hq hM hz
    exact mem_resolventSet_hillOperator_zero hν hze
  rw [cumulativeProjection_def, cumulativeProjection_def,
    rieszProjection_def, rieszProjection_def,
    rieszIntegral_def, rieszIntegral_def]
  simp only [one_smul]
  have hcont_q : ContinuousOn (hillOperator q ((-1 : ℂ) ^ ν)).resolvent (Cycle.trace C) :=
    (hillOperator q ((-1 : ℂ) ^ ν)).analyticOnNhd_resolvent.continuousOn.mono
      (Cycle.isIn_iff.mp hC_res_q)
  have hcont_0 : ContinuousOn (hillOperator 0 ((-1 : ℂ) ^ ν)).resolvent (Cycle.trace C) :=
    (hillOperator 0 ((-1 : ℂ) ^ ν)).analyticOnNhd_resolvent.continuousOn.mono
      (Cycle.isIn_iff.mp hC_res_0)
  have hdiff_int :
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        Cycle.integral (fun z ↦ (hillOperator q ((-1 : ℂ) ^ ν)).resolvent z) C) -
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        Cycle.integral (fun z ↦ (hillOperator 0 ((-1 : ℂ) ^ ν)).resolvent z) C) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        Cycle.integral (fun z ↦
          (hillOperator q ((-1 : ℂ) ^ ν)).resolvent z -
            (hillOperator 0 ((-1 : ℂ) ^ ν)).resolvent z) C := by
    have hsub := Cycle.integral_sub hcont_q hcont_0
    rw [hsub]
    exact (smul_sub (2 * (Real.pi : ℂ) * Complex.I)⁻¹
      (Cycle.integral (hillOperator q ((-1 : ℂ) ^ ν)).resolvent C)
      (Cycle.integral (hillOperator 0 ((-1 : ℂ) ^ ν)).resolvent C)).symm
  rw [hdiff_int]
  have hsmul_norm : ‖((2 * (Real.pi : ℂ) * Complex.I)⁻¹)‖ = (2 * Real.pi)⁻¹ := by simp
  rw [norm_smul, hsmul_norm]
  dsimp only [C]
  rw [cumulativeCycle_def, Cycle.integral_circleCycle, circleIntegral]
  obtain ⟨hterm_cont, hterm_dom, hdom_sum⟩ :=
    summable_cutoff_inv_norm_circleMap_sq hν hq hM
  have htsum_cont :
      Continuous (fun θ : ℝ ↦ ∑' k : ℤ, 1 / ‖circleMap 0 R_M θ - unperturbedEigenvalue ν k‖ ^ 2) :=
    continuous_tsum hterm_cont hdom_sum hterm_dom
  have hint_maj : IntervalIntegrable (fun θ : ℝ ↦
      R_M * (2 * Q₁ * ∑' k : ℤ, 1 / ‖circleMap 0 R_M θ - unperturbedEigenvalue ν k‖ ^ 2))
      volume 0 (2 * Real.pi) :=
    (Continuous.intervalIntegrable (continuous_const.mul (continuous_const.mul htsum_cont)) _ _)
  have hnorm_circ :
      ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
          deriv (circleMap 0 R_M) θ •
            ((hillOperator q ((-1 : ℂ) ^ ν)).resolvent (circleMap 0 R_M θ) -
              (hillOperator 0 ((-1 : ℂ) ^ ν)).resolvent (circleMap 0 R_M θ))‖ ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          R_M * (2 * Q₁ * ∑' k : ℤ, 1 / ‖circleMap 0 R_M θ - unperturbedEigenvalue ν k‖ ^ 2) := by
    have hint_diff : IntervalIntegrable (fun θ : ℝ ↦
        deriv (circleMap 0 R_M) θ •
          ((hillOperator q ((-1 : ℂ) ^ ν)).resolvent (circleMap 0 R_M θ) -
            (hillOperator 0 ((-1 : ℂ) ^ ν)).resolvent (circleMap 0 R_M θ)))
        volume 0 (2 * Real.pi) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by positivity)]
      refine ContinuousOn.smul (f := fun θ : ℝ ↦ deriv (circleMap 0 R_M) θ) ?_ ?_
      · refine Continuous.continuousOn ?_
        simp only [deriv_circleMap]
        fun_prop
      · exact (hcont_q.sub hcont_0).comp (continuous_circleMap 0 R_M).continuousOn fun θ _ ↦ by
          rw [htr, mem_sphere, dist_zero_right, norm_circleMap_zero, abs_of_pos hR_M_pos]
    refine (intervalIntegral.norm_integral_le_integral_norm (by positivity)).trans ?_
    refine intervalIntegral.integral_mono_on (by positivity) hint_diff.norm hint_maj fun θ _ ↦ ?_
    have hz_sph : circleMap 0 R_M θ ∈ Metric.sphere (0 : ℂ) R_M := by
      rw [mem_sphere, dist_zero_right, norm_circleMap_zero, abs_of_pos hR_M_pos]
    obtain ⟨hze, hK_bd⟩ := exterior_bound_of_sphere_cutoff hν hq hM hz_sph
    have hdiff := norm_resolvent_hillOperator_sub_zero_le hν hq hze (hK_bd.trans_lt (by norm_num))
    have hinv_le : (1 - ‖birmanSchwingerOp ν q (circleMap 0 R_M θ)‖)⁻¹ ≤ 2 := by
      have : 1 / 2 ≤ 1 - ‖birmanSchwingerOp ν q (circleMap 0 R_M θ)‖ := by linarith
      exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
    rw [norm_smul, deriv_circleMap, norm_mul, norm_circleMap_zero, abs_of_pos hR_M_pos,
      Complex.norm_I, mul_one]
    gcongr
    calc
      ‖(hillOperator q ((-1 : ℂ) ^ ν)).resolvent (circleMap 0 R_M θ) -
          (hillOperator 0 ((-1 : ℂ) ^ ν)).resolvent (circleMap 0 R_M θ)‖
          ≤ (1 - ‖birmanSchwingerOp ν q (circleMap 0 R_M θ)‖)⁻¹ * Q₁ *
              ∑' k : ℤ, 1 / ‖circleMap 0 R_M θ - unperturbedEigenvalue ν k‖ ^ 2 := hdiff
      _ ≤ 2 * Q₁ * ∑' k : ℤ, 1 / ‖circleMap 0 R_M θ - unperturbedEigenvalue ν k‖ ^ 2 := by
          gcongr
  have hsum_bd := integral_cutoff_tsum_inv_norm_circleMap_sq_le hν hq hM
  have hcut_bd :
      (∑' k : ℤ, 1 / ‖(R_M : ℂ) - unperturbedEigenvalue ν k‖) ≤
        C_cut * Real.log (((2 * M + 1 + ν : ℕ) : ℝ) + 2) / ((2 * M + 1 + ν : ℕ) : ℝ) :=
    hcut_sum M (R_M : ℂ) (by rw [dist_zero_right, Complex.norm_of_nonneg hR_M_pos.le])
  have hlog_nn : 0 ≤ Real.log (((2 * M + 1 + ν : ℕ) : ℝ) + 2) / ((2 * M + 1 + ν : ℕ) : ℝ) := by
    have hge1 : 1 ≤ ((2 * M + 1 + ν : ℕ) : ℝ) + 2 := by
      have : (0 : ℝ) ≤ ((2 * M + 1 + ν : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    exact div_nonneg (Real.log_nonneg hge1) (Nat.cast_nonneg _)
  calc
    (2 * Real.pi)⁻¹ *
        ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
            deriv (circleMap 0 R_M) θ •
              ((hillOperator q ((-1 : ℂ) ^ ν)).resolvent (circleMap 0 R_M θ) -
                (hillOperator 0 ((-1 : ℂ) ^ ν)).resolvent (circleMap 0 R_M θ))‖
        ≤ (2 * Real.pi)⁻¹ *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              R_M * (2 * Q₁ * ∑' k : ℤ,
                1 / ‖circleMap 0 R_M θ - unperturbedEigenvalue ν k‖ ^ 2) := by
          gcongr
    _ = (2 * Real.pi)⁻¹ * (R_M * (2 * Q₁ *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ∑' k : ℤ, 1 / ‖circleMap 0 R_M θ - unperturbedEigenvalue ν k‖ ^ 2)) := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ ≤ (2 * Real.pi)⁻¹ * (R_M * (2 * Q₁ *
            ((16 / R_M) * ∑' k : ℤ, 1 / ‖(R_M : ℂ) - unperturbedEigenvalue ν k‖))) := by
          gcongr
    _ = (16 * Q₁ / Real.pi) * ∑' k : ℤ, 1 / ‖(R_M : ℂ) - unperturbedEigenvalue ν k‖ := by
          field_simp [Real.pi_ne_zero, hR_M_pos.ne']
    _ ≤ (16 * Q₁ / Real.pi) *
          (C_cut * Real.log (((2 * M + 1 + ν : ℕ) : ℝ) + 2) / ((2 * M + 1 + ν : ℕ) : ℝ)) := by
          gcongr
    _ = ((16 * Q₁ / Real.pi) * C_cut) *
          (Real.log (((2 * M + 1 + ν : ℕ) : ℝ) + 2) / ((2 * M + 1 + ν : ℕ) : ℝ)) := by
          ring
    _ ≤ C_total *
          (Real.log (((2 * M + 1 + ν : ℕ) : ℝ) + 2) / ((2 * M + 1 + ν : ℕ) : ℝ)) := by
          dsimp only [C_total]
          gcongr
          linarith
    _ = C_total * Real.log (((2 * M + 1 + ν : ℕ) : ℝ) + 2) / ((2 * M + 1 + ν : ℕ) : ℝ) := by
          ring

theorem tendsto_norm_cumulativeProjection_sub_zero {ν : ℕ} (hν : ν = 0 ∨ ν = 1) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) :
    Tendsto (fun M : ℕ ↦ ‖cumulativeProjection ν q M - cumulativeProjection ν 0 M‖)
      Filter.atTop (𝓝 0) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_cumulativeProjection_sub_zero_le hν hq
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have hsub : Tendsto (fun M : ℕ ↦ 2 * M + 1 + ν) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro N
    refine Filter.eventually_atTop.mpr ⟨N, fun m hm ↦ by omega⟩
  have hlim_rhs : Tendsto (fun M : ℕ ↦
      C * Real.log (((2 * M + 1 + ν : ℕ) : ℝ) + 2) / ((2 * M + 1 + ν : ℕ) : ℝ))
      Filter.atTop (𝓝 0) := by
    have hscaled :=
      ((tendsto_log_add_two_div_atTop.comp tendsto_natCast_atTop_atTop).comp hsub).const_mul C
    rw [mul_zero] at hscaled
    refine hscaled.congr fun M ↦ ?_
    simp only [Function.comp_apply]; ring
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim_rhs
  filter_upwards [Filter.eventually_ge_atTop (spectralThreshold ν q)] with M hM
  simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hbd M hM

/-- For every $M \ge \mathrm{spectralThreshold}\,\nu\,q$, the cumulative spectral subspace has
dimension `2 * M + 1 + ν`. -/
theorem moduleFinite_range_cumulativeProjection {ν : ℕ} (hν : ν = 0 ∨ ν = 1) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) {M : ℕ} (hM : spectralThreshold ν q ≤ M) :
    Module.Finite ℂ (LinearMap.range (cumulativeProjection ν q M).toLinearMap) := by
  have hfin0 : Module.Finite ℂ
      (LinearMap.range (rieszProjection (hillOperator 0 ((-1 : ℂ) ^ ν))
        (TauCeti.Contour.circleCycle 0 (spectralCutoffRadius ν M))).toLinearMap) := by
    rw [← cumulativeCycle_def, ← cumulativeProjection_def]
    exact moduleFinite_range_cumulativeProjection_zero hν M
  rw [cumulativeProjection_def, cumulativeCycle_def]
  exact (@finrank_range_homotopy_circle ν hν q hq 0 (spectralCutoffRadius ν M)
    (spectralCutoffRadius_pos ν M)
    (fun z hz ↦ exterior_bound_of_sphere_cutoff hν hq hM hz) hfin0).1

theorem finrank_range_cumulativeProjection {ν : ℕ} (hν : ν = 0 ∨ ν = 1) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) {M : ℕ} (hM : spectralThreshold ν q ≤ M) :
    Module.finrank ℂ (LinearMap.range (cumulativeProjection ν q M).toLinearMap) =
      2 * M + 1 + ν := by
  have hfin0 : Module.Finite ℂ
      (LinearMap.range (rieszProjection (hillOperator 0 ((-1 : ℂ) ^ ν))
        (TauCeti.Contour.circleCycle 0 (spectralCutoffRadius ν M))).toLinearMap) := by
    rw [← cumulativeCycle_def, ← cumulativeProjection_def]
    exact moduleFinite_range_cumulativeProjection_zero hν M
  rw [cumulativeProjection_def, cumulativeCycle_def,
    (@finrank_range_homotopy_circle ν hν q hq 0 (spectralCutoffRadius ν M)
      (spectralCutoffRadius_pos ν M)
      (fun z hz ↦ exterior_bound_of_sphere_cutoff hν hq hM hz) hfin0).2,
    ← cumulativeCycle_def, ← cumulativeProjection_def]
  exact finrank_range_cumulativeProjection_zero hν M

/-- **Strong completeness of the cumulative Riesz projections in `HillSpace`.** For every
$f \in L^2([0, 1]; \mathbb{C})$, `cumulativeProjection ν q M f → f` as $M \to \infty$. -/
theorem tendsto_cumulativeProjection_apply {ν : ℕ} (hν : ν = 0 ∨ ν = 1) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) (f : HillSpace) :
    Tendsto (fun M : ℕ ↦ cumulativeProjection ν q M f) Filter.atTop (𝓝 f) := by
  have h1 : Tendsto (fun M : ℕ ↦ (cumulativeProjection ν q M - cumulativeProjection ν 0 M) f)
      Filter.atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun M ↦ (cumulativeProjection ν q M - cumulativeProjection ν 0 M).le_opNorm f) ?_)
    simpa only [zero_mul] using
      (tendsto_norm_cumulativeProjection_sub_zero hν hq).mul_const ‖f‖
  have h2 := h1.add (tendsto_cumulativeProjection_zero_apply hν f)
  rw [zero_add] at h2
  refine h2.congr fun M ↦ ?_
  simp only [sub_apply, sub_add_cancel]

/-! ### Bounded two-dimensional spectral part `pairOperator` and eigenvalue / Jordan-chain bridge -/

/-- Bounded linear operator on
`LinearMap.range (rieszProjection (hillOperator q ((-1) ^ ν)) (pairCycle ν q m)).toLinearMap`
induced by `hillOperator q ((-1) ^ ν)` (the subspace equals
`LinearMap.range (pairProjection ν q m).toLinearMap`). -/
def pairOperator (ν : ℕ) (q : ℝ → ℂ) (m : ℕ) :
    LinearMap.range
        (rieszProjection (hillOperator q ((-1 : ℂ) ^ ν)) (pairCycle ν q m)).toLinearMap →L[ℂ]
      LinearMap.range
        (rieszProjection (hillOperator q ((-1 : ℂ) ^ ν)) (pairCycle ν q m)).toLinearMap := by
  classical
  exact if h : (ν = 0 ∨ ν = 1) ∧ IntegrableOn q (Set.Icc (0 : ℝ) 1) volume ∧
      spectralThreshold ν q ≤ m then
    spectralPartOnRange (isSpectralCycle_pairCycle h.1 h.2.1 h.2.2)
  else 0

theorem pairOperator_def {ν : ℕ} (hν : ν = 0 ∨ ν = 1) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) {m : ℕ} (hm : spectralThreshold ν q ≤ m) :
    pairOperator ν q m =
      spectralPartOnRange (isSpectralCycle_pairCycle hν hq hm) := by
  classical
  have h : (ν = 0 ∨ ν = 1) ∧ IntegrableOn q (Set.Icc (0 : ℝ) 1) volume ∧
      spectralThreshold ν q ≤ m := ⟨hν, hq, hm⟩
  unfold pairOperator
  split_ifs
  rfl

theorem coe_pairOperator_apply {ν : ℕ} (hν : ν = 0 ∨ ν = 1) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) {m : ℕ} (hm : spectralThreshold ν q ≤ m)
    (y : LinearMap.range
      (rieszProjection (hillOperator q ((-1 : ℂ) ^ ν)) (pairCycle ν q m)).toLinearMap) :
    (pairOperator ν q m y : HillSpace) =
      hillOperator q ((-1 : ℂ) ^ ν)
        ⟨(y : HillSpace),
          range_rieszProjection_le_domain (isSpectralCycle_pairCycle hν hq hm) y.2⟩ := by
  rw [pairOperator_def hν hq hm]
  exact coe_spectralPartOnRange_apply (isSpectralCycle_pairCycle hν hq hm) y

/-- Spectrum of `pairOperator ν q m` equals `(hillOperator q ((-1) ^ ν)).spectrum ∩ ball μ_{m,ν} r`.
-/
theorem spectrum_pairOperator {ν : ℕ} (hν : ν = 0 ∨ ν = 1) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) {m : ℕ} (hm : spectralThreshold ν q ≤ m) :
    _root_.spectrum ℂ (pairOperator ν q m) =
      (hillOperator q ((-1 : ℂ) ^ ν)).spectrum ∩
        Metric.ball (unperturbedEigenvalue ν (m : ℤ)) (localizationRadius q) := by
  rw [pairOperator_def hν hq hm]
  exact spectrum_spectralPartOnRange (isSpectralCycle_pairCycle hν hq hm)

/-- Every eigenvalue of `pairOperator ν q m` lies within `localizationRadius q` of
`unperturbedEigenvalue ν (m : ℤ)`. -/
theorem norm_sub_unperturbedEigenvalue_lt_of_hasEigenvalue_pairOperator {ν : ℕ}
    (hν : ν = 0 ∨ ν = 1) {q : ℝ → ℂ} (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) {m : ℕ}
    (hm : spectralThreshold ν q ≤ m) {lam₀ : ℂ}
    (hlam : Module.End.HasEigenvalue (pairOperator ν q m).toLinearMap lam₀) :
    ‖lam₀ - unperturbedEigenvalue ν (m : ℤ)‖ < localizationRadius q := by
  have hfin : Module.Finite ℂ
      (LinearMap.range
        (rieszProjection (hillOperator q ((-1 : ℂ) ^ ν)) (pairCycle ν q m)).toLinearMap) := by
    have h0 := moduleFinite_range_pairProjection hν hq hm
    rw [pairProjection_def] at h0
    exact h0
  have hmem_lin : lam₀ ∈ _root_.spectrum ℂ (pairOperator ν q m).toLinearMap :=
    (@Module.End.hasEigenvalue_iff_mem_spectrum _ _ _ _ _ hfin _ _).mp hlam
  have hmem_op : lam₀ ∈ _root_.spectrum ℂ (pairOperator ν q m) := by
    rw [_root_.spectrum.mem_iff] at hmem_lin ⊢
    intro hu
    apply hmem_lin
    exact hu.map (ContinuousLinearMap.toLinearMapRingHom)
  rw [spectrum_pairOperator hν hq hm] at hmem_op
  simpa only [mem_ball, dist_eq_norm] using hmem_op.2

/-- Eigenvalue equation `pairOperator ν q m v = lam₀ • v` in `V_m` is equivalent to the differential
operator equation `L_{q, (-1)^ν} v = lam₀ • v` in `HillSpace`. -/
theorem pairOperator_apply_eq_smul_iff {ν : ℕ} (hν : ν = 0 ∨ ν = 1) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) {m : ℕ} (hm : spectralThreshold ν q ≤ m)
    (v : LinearMap.range
      (rieszProjection (hillOperator q ((-1 : ℂ) ^ ν)) (pairCycle ν q m)).toLinearMap)
    (lam₀ : ℂ) :
    pairOperator ν q m v = lam₀ • v ↔
      hillOperator q ((-1 : ℂ) ^ ν)
          ⟨(v : HillSpace),
            range_rieszProjection_le_domain (isSpectralCycle_pairCycle hν hq hm) v.2⟩ =
        lam₀ • (v : HillSpace) := by
  constructor
  · intro h
    have h1 := congrArg Subtype.val h
    rwa [coe_pairOperator_apply hν hq hm v] at h1
  · intro h
    refine Subtype.ext ?_
    rwa [coe_pairOperator_apply hν hq hm v]

/-- Jordan-chain equation `(pairOperator ν q m - lam₀ • 1) u = v` in `V_m` is equivalent to
`(L_{q, (-1)^ν} - lam₀) u = v` in `HillSpace`. -/
theorem pairOperator_sub_smul_apply_eq_iff {ν : ℕ} (hν : ν = 0 ∨ ν = 1) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) {m : ℕ} (hm : spectralThreshold ν q ≤ m)
    (u v : LinearMap.range
      (rieszProjection (hillOperator q ((-1 : ℂ) ^ ν)) (pairCycle ν q m)).toLinearMap)
    (lam₀ : ℂ) :
    (pairOperator ν q m - lam₀ • 1) u = v ↔
      hillOperator q ((-1 : ℂ) ^ ν)
          ⟨(u : HillSpace),
            range_rieszProjection_le_domain (isSpectralCycle_pairCycle hν hq hm) u.2⟩ -
        lam₀ • (u : HillSpace) = (v : HillSpace) := by
  constructor
  · intro h
    have h1 := congrArg Subtype.val h
    simpa only [sub_apply, smul_apply, one_apply_eq_self, Submodule.coe_sub,
      SetLike.val_smul, coe_pairOperator_apply hν hq hm u] using h1
  · intro h
    refine Subtype.ext ?_
    simpa only [sub_apply, smul_apply, one_apply_eq_self, Submodule.coe_sub,
      SetLike.val_smul, coe_pairOperator_apply hν hq hm u] using h

end Papers.arxiv_1407_0216.SturmLiouville

end

