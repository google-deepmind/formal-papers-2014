module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alp Arslan Kirac, "On the Riesz Basisness
   of Systems Composed of Root Functions of Periodic Boundary Value Problems", arXiv:1407.0216,
   https://arxiv.org/abs/1407.0216. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Papers.arxiv_1407_0216.Defs
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Characterization
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Compact

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Nonself-Adjoint Periodic and Antiperiodic Sturm–Liouville Operators: Resolvent Theory

Unperturbed eigenvalue sequences, continuous-to-$L^2([0, 1])$ factorization of the unperturbed
resolvent, compactness of the unperturbed and perturbed resolvents, Birman–Schwinger Neumann
series in $C([0, 1]; \mathbb{C})$ for integrable potentials $q \in L^1([0, 1]; \mathbb{C})$,
pointwise representative bounds, $L^2 \to L^2$ resolvent difference estimates, and closedness /
compact-resolvent properties of the periodic and antiperiodic Hill operators for Alp Arslan Kıraç,
*On the Riesz Basisness of Systems Composed of Root Functions of Periodic Boundary Value Problems*
(`arXiv:1407.0216v1`, https://arxiv.org/abs/1407.0216).

## Main declarations

* `SturmLiouville.unperturbedEigenvalue`: unperturbed eigenvalues $\mu_{k,\nu} = ((2k + \nu)\pi)^2$,
  reflection symmetry `SturmLiouville.unperturbedEigenvalue_neg_sub`, and $\ell^1$/$\ell^2$
  kernel summability `SturmLiouville.summable_inv_norm_sub_unperturbedEigenvalue` and
  `SturmLiouville.summable_inv_norm_sub_unperturbedEigenvalue_sq`.
* `SturmLiouville.continuousToHillSpace`, `SturmLiouville.hillModeContinuous`,
  `SturmLiouville.unperturbedResolventToContinuous`: inclusion $C([0, 1]) \to L^2([0, 1])$,
  continuous modes, and unperturbed resolvent factor with norm bound
  `SturmLiouville.norm_unperturbedResolventToContinuous_le`, compactness
  `SturmLiouville.isCompactOperator_unperturbedResolventToContinuous`, and resolvent witness
  `SturmLiouville.isResolventAt_hillOperator_zero`.
* `SturmLiouville.birmanSchwingerOp`: Birman–Schwinger operator on $C([0, 1]; \mathbb{C})$,
  norm bound `SturmLiouville.norm_birmanSchwingerOp_le`, mode inner-product formula
  `SturmLiouville.inner_hillMode_continuousToHillSpace_birmanSchwingerOp`, and mode-sum bound
  `SturmLiouville.norm_birmanSchwingerOp_apply_le_sum`.
* `SturmLiouville.isResolventAt_hillOperator_of_norm_birmanSchwingerOp_lt_one`,
  `SturmLiouville.mem_resolventSet_hillOperator_of_norm_birmanSchwingerOp_lt_one`,
  `SturmLiouville.hillRep_resolvent_eq`, `SturmLiouville.norm_resolvent_hillOperator_sub_zero_le`:
  perturbed Neumann resolvent, continuous representative identification and bounds, and
  $L^2 \to L^2$ resolvent difference estimate.
* `SturmLiouville.exists_neg_real_mem_resolventSet_hillOperator`,
  `SturmLiouville.isClosed_hillOperator`, `SturmLiouville.isClosed_periodicHillOperator`,
  `SturmLiouville.isClosed_antiperiodicHillOperator`,
  `SturmLiouville.hasCompactResolvent_hillOperator`,
  `SturmLiouville.hasCompactResolvent_periodicHillOperator`,
  `SturmLiouville.hasCompactResolvent_antiperiodicHillOperator`: negative-ray resolvent points,
  closedness, and compact-resolvent properties for $q \in L^1([0, 1]; \mathbb{C})$.

## Source correspondence

* Eqs. (1), (2), (3), (10), and unperturbed eigenspaces
  (lines 101–115, 184–205): `SturmLiouville.unperturbedEigenvalue`,
  `SturmLiouville.isResolventAt_hillOperator_zero`,
  `SturmLiouville.isClosed_periodicHillOperator`,
  `SturmLiouville.isClosed_antiperiodicHillOperator`,
  `SturmLiouville.hasCompactResolvent_periodicHillOperator`,
  `SturmLiouville.hasCompactResolvent_antiperiodicHillOperator`.
* Perturbed resolvent and Riesz-projection comparison foundation for Eqs. (12)–(29) and
  Section 3 (lines 184–205, 222–242, 341–355):
  `SturmLiouville.birmanSchwingerOp`,
  `SturmLiouville.isResolventAt_hillOperator_of_norm_birmanSchwingerOp_lt_one`,
  `SturmLiouville.hillRep_resolvent_eq`,
  `SturmLiouville.norm_resolvent_hillOperator_sub_zero_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_1407_0216.SturmLiouville

open Complex Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Real Topology

/-! ### Unperturbed eigenvalues and resolvent-kernel summability -/

/-- The unperturbed Sturm–Liouville eigenvalue $\mu_{k,\nu} = ((2k + \nu)\pi)^2 \in \mathbb{C}$. -/
def unperturbedEigenvalue (ν : ℕ) (k : ℤ) : ℂ :=
  (((2 * k + (ν : ℤ) : ℤ) : ℂ) * Real.pi) ^ 2

theorem unperturbedEigenvalue_def (ν : ℕ) (k : ℤ) :
    unperturbedEigenvalue ν k = (((2 * k + (ν : ℤ) : ℤ) : ℂ) * Real.pi) ^ 2 := by rfl

/-- Real-cast representation of `unperturbedEigenvalue`. -/
theorem unperturbedEigenvalue_eq_ofReal (ν : ℕ) (k : ℤ) :
    unperturbedEigenvalue ν k = ((((2 * k + (ν : ℤ) : ℝ) * Real.pi) ^ 2 : ℝ) : ℂ) := by
  rw [unperturbedEigenvalue_def]; push_cast; rfl

@[simp, grind =]
theorem re_unperturbedEigenvalue (ν : ℕ) (k : ℤ) :
    (unperturbedEigenvalue ν k).re = ((2 * k + (ν : ℤ) : ℝ) * Real.pi) ^ 2 := by
  rw [unperturbedEigenvalue_eq_ofReal, Complex.ofReal_re]

@[simp, grind =]
theorem im_unperturbedEigenvalue (ν : ℕ) (k : ℤ) : (unperturbedEigenvalue ν k).im = 0 := by
  rw [unperturbedEigenvalue_eq_ofReal, Complex.ofReal_im]

@[simp, grind =]
theorem norm_unperturbedEigenvalue (ν : ℕ) (k : ℤ) :
    ‖unperturbedEigenvalue ν k‖ = ((2 * k + (ν : ℤ) : ℝ) * Real.pi) ^ 2 := by
  rw [unperturbedEigenvalue_eq_ofReal, Complex.norm_of_nonneg (sq_nonneg _)]

/-- Reflection symmetry $\mu_{-k-\nu, \nu} = \mu_{k, \nu}$ of the unperturbed eigenvalues. -/
@[simp, grind =]
theorem unperturbedEigenvalue_neg_sub (ν : ℕ) (k : ℤ) :
    unperturbedEigenvalue ν (-k - (ν : ℤ)) = unperturbedEigenvalue ν k := by
  rw [unperturbedEigenvalue_def, unperturbedEigenvalue_def]; push_cast; ring

/-- Eigenmode equation $L_{0, (-1)^\nu} e_{k,\nu} = \mu_{k,\nu} e_{k,\nu}$. -/
theorem hillOperator_zero_apply_hillMode_eq_unperturbedEigenvalue (ν : ℕ) (k : ℤ) :
    hillOperator 0 ((-1 : ℂ) ^ ν) ⟨hillMode ν k, hillMode_mem_hillOperator_zero_domain ν k⟩ =
      unperturbedEigenvalue ν k • hillMode ν k := by
  rw [hillOperator_zero_apply_hillMode, unperturbedEigenvalue_def]

private lemma summable_one_div_int_sq_add_one :
    Summable (fun k : ℤ ↦ 1 / ((k : ℝ) ^ 2 + 1)) := by
  have h0 : Summable (fun k : ℤ ↦ if k = 0 then (1 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by simp [Finset.notMem_singleton.mp hk]
  have hsq := (Real.summable_one_div_int_pow (p := 2)).mpr one_lt_two
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) (h0.add hsq)
  by_cases hk : k = 0
  · subst hk; norm_num
  · simp only [hk, ↓reduceIte, zero_add]
    exact one_div_le_one_div_of_le (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hk)) (by linarith)

private lemma int_notMem_Icc_neg_iff {N : ℕ} {k : ℤ}
    (hkS : k ∉ Finset.Icc (-(N : ℤ)) (N : ℤ)) : (N : ℤ) < |k| := by
  rw [Finset.mem_Icc, not_and_or] at hkS
  rcases le_or_gt 0 k with hk0 | hk0 <;> [rw [abs_of_nonneg hk0]; rw [abs_of_neg hk0]] <;> omega

private lemma sq_add_one_le_norm_sub_unperturbedEigenvalue_of_gt (ν : ℕ) (z : ℂ) {k : ℤ}
    (hk : ((max (ν + 1) (Nat.ceil ‖z‖ + 1) : ℕ) : ℤ) < |k|) :
    (k : ℝ) ^ 2 + 1 ≤ ‖z - unperturbedEigenvalue ν k‖ := by
  have hN_ν : (ν : ℤ) < |k| := by
    have : ((ν + 1 : ℕ) : ℤ) ≤ ((max (ν + 1) (Nat.ceil ‖z‖ + 1) : ℕ) : ℤ) := by
      exact_mod_cast le_max_left (ν + 1) (Nat.ceil ‖z‖ + 1)
    omega
  have hN_z : (Nat.ceil ‖z‖ : ℤ) < |k| := by
    have : ((Nat.ceil ‖z‖ + 1 : ℕ) : ℤ) ≤ ((max (ν + 1) (Nat.ceil ‖z‖ + 1) : ℕ) : ℤ) := by
      exact_mod_cast le_max_right (ν + 1) (Nat.ceil ‖z‖ + 1)
    omega
  have habs_k_ge_one : (1 : ℝ) ≤ |(k : ℝ)| := by
    have hk1 : (1 : ℤ) ≤ |k| := by omega
    exact_mod_cast hk1
  have hk_sq_ge_one : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith [sq_abs (k : ℝ)]
  have hz_le_sq : ‖z‖ ≤ (k : ℝ) ^ 2 := by
    have hceil_lt : (Nat.ceil ‖z‖ : ℝ) < |(k : ℝ)| := by exact_mod_cast hN_z
    nlinarith [Nat.le_ceil ‖z‖, sq_abs (k : ℝ)]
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

private lemma exists_pos_le_norm_sub_unperturbedEigenvalue_and_bound {ν : ℕ} {z : ℂ}
    (hz : ∀ k : ℤ, z ≠ unperturbedEigenvalue ν k) :
    ∃ δ > (0 : ℝ), ∃ C > (0 : ℝ),
      (∀ k : ℤ, δ ≤ ‖z - unperturbedEigenvalue ν k‖) ∧
        ∀ k : ℤ, 1 / ‖z - unperturbedEigenvalue ν k‖ ≤ C * (1 / ((k : ℝ) ^ 2 + 1)) := by
  let N : ℕ := max (ν + 1) (Nat.ceil ‖z‖ + 1)
  let S : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  set m : ℝ := S.inf' hS_ne (fun k ↦ ‖z - unperturbedEigenvalue ν k‖)
  have hm_pos : 0 < m :=
    (Finset.lt_inf'_iff hS_ne).mpr fun k _ ↦ norm_pos_iff.mpr (sub_ne_zero.mpr (hz k))
  set δ : ℝ := min 1 m
  have hδ_pos : 0 < δ := lt_min zero_lt_one hm_pos
  have hδ_le : ∀ k : ℤ, δ ≤ ‖z - unperturbedEigenvalue ν k‖ := fun k ↦ by
    by_cases hkS : k ∈ S
    · exact (min_le_right 1 m).trans (Finset.inf'_le _ hkS)
    · have h1 := sq_add_one_le_norm_sub_unperturbedEigenvalue_of_gt ν z
        (int_notMem_Icc_neg_iff hkS)
      have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 + 1 := by linarith [sq_nonneg (k : ℝ)]
      exact (min_le_left 1 m).trans (h2.trans h1)
  set C : ℝ := max 1 (((N : ℝ) ^ 2 + 1) / δ)
  refine ⟨δ, hδ_pos, C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), hδ_le, fun k ↦ ?_⟩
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
      1 / ‖z - unperturbedEigenvalue ν k‖ ≤ 1 / δ := one_div_le_one_div_of_le hδ_pos (hδ_le k)
      _ = ((k : ℝ) ^ 2 + 1) / δ * (1 / ((k : ℝ) ^ 2 + 1)) := by field_simp [hk_pos.ne', hδ_pos.ne']
      _ ≤ (((N : ℝ) ^ 2 + 1) / δ) * (1 / ((k : ℝ) ^ 2 + 1)) := by gcongr
      _ ≤ C * (1 / ((k : ℝ) ^ 2 + 1)) := by gcongr; exact le_max_right _ _
  · calc
      1 / ‖z - unperturbedEigenvalue ν k‖ ≤ 1 * (1 / ((k : ℝ) ^ 2 + 1)) := by
        rw [one_mul]
        exact one_div_le_one_div_of_le hk_pos
          (sq_add_one_le_norm_sub_unperturbedEigenvalue_of_gt ν z (int_notMem_Icc_neg_iff hkS))
      _ ≤ C * (1 / ((k : ℝ) ^ 2 + 1)) := by gcongr; exact le_max_left _ _

/-- Summability of $\sum_{k \in \mathbb{Z}} \frac{1}{|z - \mu_{k,\nu}|}$ away from the unperturbed
eigenvalues. -/
theorem summable_inv_norm_sub_unperturbedEigenvalue {ν : ℕ} {z : ℂ}
    (hz : ∀ k : ℤ, z ≠ unperturbedEigenvalue ν k) :
    Summable (fun k : ℤ ↦ 1 / ‖z - unperturbedEigenvalue ν k‖) := by
  obtain ⟨_, _, C, _, _, hbound⟩ := exists_pos_le_norm_sub_unperturbedEigenvalue_and_bound hz
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) hbound
    (summable_one_div_int_sq_add_one.mul_left C)

/-- Summability of $\sum_{k \in \mathbb{Z}} \frac{1}{|z - \mu_{k,\nu}|^2}$ away from the
unperturbed eigenvalues. -/
theorem summable_inv_norm_sub_unperturbedEigenvalue_sq {ν : ℕ} {z : ℂ}
    (hz : ∀ k : ℤ, z ≠ unperturbedEigenvalue ν k) :
    Summable (fun k : ℤ ↦ 1 / ‖z - unperturbedEigenvalue ν k‖ ^ 2) := by
  obtain ⟨δ, hδ_pos, _, _, hδ_le, _⟩ := exists_pos_le_norm_sub_unperturbedEigenvalue_and_bound hz
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    ((summable_inv_norm_sub_unperturbedEigenvalue hz).mul_left (1 / δ))
  have h1 := one_div_le_one_div_of_le hδ_pos (hδ_le k)
  calc
    1 / ‖z - unperturbedEigenvalue ν k‖ ^ 2 =
        (1 / ‖z - unperturbedEigenvalue ν k‖) * (1 / ‖z - unperturbedEigenvalue ν k‖) := by ring
    _ ≤ (1 / δ) * (1 / ‖z - unperturbedEigenvalue ν k‖) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)

/-! ### Continuous-to-`HillSpace` inclusion and continuous exponential modes -/

private lemma memLp_projIcc_continuous (u : C(Set.Icc (0 : ℝ) 1, ℂ)) :
    MemLp (fun x : ℝ ↦ u (Set.projIcc 0 1 zero_le_one x)) 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
  MemLp.of_bound (u.continuous.comp continuous_projIcc).aestronglyMeasurable ‖u‖
    (Eventually.of_forall fun _ ↦ u.norm_coe_le_norm _)

private def continuousToHillSpaceLM : C(Set.Icc (0 : ℝ) 1, ℂ) →ₗ[ℂ] HillSpace where
  toFun u := (memLp_projIcc_continuous u).toLp (fun x : ℝ ↦ u (Set.projIcc 0 1 zero_le_one x))
  map_add' _ _ := by
    rw [← MemLp.toLp_add]; exact MemLp.toLp_congr _ _ (Eventually.of_forall fun _ ↦ rfl)
  map_smul' _ _ := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun _ ↦ rfl)

private lemma norm_continuousToHillSpaceLM_le (u : C(Set.Icc (0 : ℝ) 1, ℂ)) :
    ‖continuousToHillSpaceLM u‖ ≤ ‖u‖ := by
  have hae : ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)),
      ‖continuousToHillSpaceLM u x‖ ≤ ‖((‖u‖ : ℂ) • hillMode 0 0) x‖ := by
    filter_upwards [(memLp_projIcc_continuous u).coeFn_toLp,
        Lp.coeFn_smul (‖u‖ : ℂ) (hillMode 0 0), coeFn_hillMode 0 0] with x hu hsmul hm
    change ‖(memLp_projIcc_continuous u).toLp _ x‖ ≤ _
    rw [hu, hsmul, Pi.smul_apply, hm, smul_eq_mul, norm_mul, norm_hillModeFun, mul_one,
      Complex.norm_of_nonneg (norm_nonneg u)]
    exact u.norm_coe_le_norm _
  calc
    ‖continuousToHillSpaceLM u‖ ≤ ‖(‖u‖ : ℂ) • hillMode 0 0‖ := Lp.norm_le_norm_of_ae_le hae
    _ = ‖u‖ := by rw [norm_smul, norm_hillMode, mul_one, Complex.norm_of_nonneg (norm_nonneg u)]

/-- Canonical continuous linear inclusion $C([0, 1]; \mathbb{C}) \to L^2([0, 1]; \mathbb{C})$. -/
def continuousToHillSpace : C(Set.Icc (0 : ℝ) 1, ℂ) →L[ℂ] HillSpace :=
  continuousToHillSpaceLM.mkContinuous 1
    (fun u ↦ by simpa only [one_mul] using norm_continuousToHillSpaceLM_le u)

/-- Almost-everywhere evaluation of `continuousToHillSpace u` on $[0, 1]$. -/
theorem coeFn_continuousToHillSpace (u : C(Set.Icc (0 : ℝ) 1, ℂ)) :
    ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)),
      continuousToHillSpace u x = u (Set.projIcc 0 1 zero_le_one x) :=
  (memLp_projIcc_continuous u).coeFn_toLp

/-- Every $u \in C([0, 1]; \mathbb{C})$ satisfies $\|u\|_{L^2([0, 1])} \le \|u\|_{C([0, 1])}$. -/
theorem norm_continuousToHillSpace_apply_le (u : C(Set.Icc (0 : ℝ) 1, ℂ)) :
    ‖continuousToHillSpace u‖ ≤ ‖u‖ :=
  norm_continuousToHillSpaceLM_le u

/-- The inclusion `continuousToHillSpace` has operator norm at most $1$. -/
theorem norm_continuousToHillSpace_le : ‖continuousToHillSpace‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Injectivity of `continuousToHillSpace` via continuity on $[0, 1]$. -/
theorem continuousToHillSpace_injective : Function.Injective continuousToHillSpace := by
  intro u v huv
  have hae : (fun x : ℝ ↦ u (Set.projIcc 0 1 zero_le_one x)) =ᵐ[
      volume.restrict (Icc (0 : ℝ) 1)] fun x : ℝ ↦ v (Set.projIcc 0 1 zero_le_one x) := by
    filter_upwards [coeFn_continuousToHillSpace u, coeFn_continuousToHillSpace v] with x hu hv
    rw [← hu, ← hv, huv]
  have heq := Measure.eqOn_Icc_of_ae_eq volume zero_ne_one hae
    (u.continuous.comp continuous_projIcc).continuousOn
    (v.continuous.comp continuous_projIcc).continuousOn
  ext x; simpa only [Set.projIcc_val] using heq x.2

/-- The exponential mode $x \mapsto \exp(i (2k + \nu) \pi x)$ in $C([0, 1]; \mathbb{C})$. -/
def hillModeContinuous (ν : ℕ) (k : ℤ) : C(Set.Icc (0 : ℝ) 1, ℂ) :=
  ⟨fun x ↦ hillModeFun ν k x, (continuous_hillModeFun ν k).comp continuous_subtype_val⟩

theorem hillModeContinuous_def (ν : ℕ) (k : ℤ) :
    hillModeContinuous ν k =
      ⟨fun x ↦ hillModeFun ν k x, (continuous_hillModeFun ν k).comp continuous_subtype_val⟩ := by
  rfl

@[simp, grind =]
theorem hillModeContinuous_apply (ν : ℕ) (k : ℤ) (x : Set.Icc (0 : ℝ) 1) :
    hillModeContinuous ν k x = hillModeFun ν k x := by rfl

/-- Every continuous exponential mode `hillModeContinuous ν k` has supremum norm $1$. -/
@[simp, grind =]
theorem norm_hillModeContinuous (ν : ℕ) (k : ℤ) : ‖hillModeContinuous ν k‖ = 1 := by
  refine le_antisymm ((ContinuousMap.norm_le _ zero_le_one).mpr fun x ↦ (norm_hillModeFun ν k x).le)
    ?_
  simpa only [hillModeContinuous_apply, norm_hillModeFun] using
    (hillModeContinuous ν k).norm_coe_le_norm ⟨0, left_mem_Icc.mpr zero_le_one⟩

theorem norm_hillModeContinuous_le (ν : ℕ) (k : ℤ) : ‖hillModeContinuous ν k‖ ≤ 1 :=
  (norm_hillModeContinuous ν k).le

/-- Applying `continuousToHillSpace` to `hillModeContinuous ν k` recovers `hillMode ν k`. -/
@[simp, grind =]
theorem continuousToHillSpace_hillModeContinuous (ν : ℕ) (k : ℤ) :
    continuousToHillSpace (hillModeContinuous ν k) = hillMode ν k := by
  refine Lp.ext ?_
  filter_upwards [coeFn_continuousToHillSpace (hillModeContinuous ν k), coeFn_hillMode ν k,
    ae_restrict_mem measurableSet_Icc] with x hc hm hx
  rw [hc, hm, Set.projIcc_of_mem zero_le_one hx, hillModeContinuous_apply]

/-! ### Unperturbed resolvent into $C([0, 1]; \mathbb{C})$ and compactness -/

/-- Norm summability of the mode series of `unperturbedResolventToContinuous ν z f`. -/
theorem summable_norm_unperturbedResolventToContinuous_term {ν : ℕ} {z : ℂ}
    (hz : ∀ k : ℤ, z ≠ unperturbedEigenvalue ν k) (f : HillSpace) :
    Summable (fun k : ℤ ↦
      ‖(⟪hillMode ν k, f⟫_ℂ / (z - unperturbedEigenvalue ν k)) • hillModeContinuous ν k‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((summable_inv_norm_sub_unperturbedEigenvalue hz).mul_left ‖f‖)
  rw [norm_smul, norm_hillModeContinuous, mul_one, norm_div, mul_one_div]
  gcongr
  simpa only [norm_hillMode, one_mul] using norm_inner_le_norm (hillMode ν k) f

/-- Summability of the mode series of `unperturbedResolventToContinuous ν z f`. -/
theorem summable_unperturbedResolventToContinuous_term {ν : ℕ} {z : ℂ}
    (hz : ∀ k : ℤ, z ≠ unperturbedEigenvalue ν k) (f : HillSpace) :
    Summable (fun k : ℤ ↦
      (⟪hillMode ν k, f⟫_ℂ / (z - unperturbedEigenvalue ν k)) • hillModeContinuous ν k) :=
  (summable_norm_unperturbedResolventToContinuous_term hz f).of_norm

private lemma norm_tsum_unperturbedResolvent_term_le {ν : ℕ} {z : ℂ}
    (hz : ∀ k : ℤ, z ≠ unperturbedEigenvalue ν k) (f : HillSpace) :
    ‖∑' k : ℤ, (⟪hillMode ν k, f⟫_ℂ / (z - unperturbedEigenvalue ν k)) • hillModeContinuous ν k‖ ≤
      Real.sqrt (∑' k : ℤ, 1 / ‖z - unperturbedEigenvalue ν k‖ ^ 2) * ‖f‖ := by
  set S₂ : ℝ := ∑' k : ℤ, 1 / ‖z - unperturbedEigenvalue ν k‖ ^ 2
  have hsq_sum := summable_inv_norm_sub_unperturbedEigenvalue_sq hz
  have hnorm_sum := summable_norm_unperturbedResolventToContinuous_term hz f
  refine (norm_tsum_le_tsum_norm hnorm_sum).trans (hnorm_sum.tsum_le_of_sum_le fun s ↦ ?_)
  have hterm_eq : ∀ k : ℤ,
      ‖(⟪hillMode ν k, f⟫_ℂ / (z - unperturbedEigenvalue ν k)) • hillModeContinuous ν k‖ =
        ‖⟪hillMode ν k, f⟫_ℂ‖ * (1 / ‖z - unperturbedEigenvalue ν k‖) := fun k ↦ by
    rw [norm_smul, norm_hillModeContinuous, mul_one, norm_div, mul_one_div]
  simp_rw [hterm_eq]
  have ha_le := sum_le_hasSum s (fun _ _ ↦ sq_nonneg _) (hasSum_sq_inner_hillMode ν f)
  have hb_le : ∑ k ∈ s, (1 / ‖z - unperturbedEigenvalue ν k‖) ^ 2 ≤ S₂ := by
    simpa only [one_pow, div_pow] using hsq_sum.sum_le_tsum s (fun _ _ ↦ by positivity)
  calc
    ∑ k ∈ s, ‖⟪hillMode ν k, f⟫_ℂ‖ * (1 / ‖z - unperturbedEigenvalue ν k‖) ≤
        Real.sqrt (∑ k ∈ s, ‖⟪hillMode ν k, f⟫_ℂ‖ ^ 2) *
          Real.sqrt (∑ k ∈ s, (1 / ‖z - unperturbedEigenvalue ν k‖) ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt s _ _
    _ ≤ Real.sqrt (‖f‖ ^ 2) * Real.sqrt S₂ :=
      mul_le_mul (Real.sqrt_le_sqrt ha_le) (Real.sqrt_le_sqrt hb_le)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt S₂ * ‖f‖ := by rw [Real.sqrt_sq (norm_nonneg f), mul_comm]

private def unperturbedResolventToContinuousLM {ν : ℕ} {z : ℂ}
    (hz : ∀ k : ℤ, z ≠ unperturbedEigenvalue ν k) :
    HillSpace →ₗ[ℂ] C(Set.Icc (0 : ℝ) 1, ℂ) where
  toFun f := ∑' k : ℤ,
    (⟪hillMode ν k, f⟫_ℂ / (z - unperturbedEigenvalue ν k)) • hillModeContinuous ν k
  map_add' f g := by
    rw [← (summable_unperturbedResolventToContinuous_term hz f).tsum_add
      (summable_unperturbedResolventToContinuous_term hz g)]
    exact tsum_congr fun k ↦ by ext x; simp [inner_add_right, add_div, add_mul]
  map_smul' c f := by
    rw [RingHom.id_apply, ← (summable_unperturbedResolventToContinuous_term hz f).tsum_const_smul c]
    exact tsum_congr fun k ↦ by ext x; simp [inner_smul_right, mul_div_assoc, mul_assoc]

private def unperturbedResolventToContinuousAux {ν : ℕ} {z : ℂ}
    (hz : ∀ k : ℤ, z ≠ unperturbedEigenvalue ν k) :
    HillSpace →L[ℂ] C(Set.Icc (0 : ℝ) 1, ℂ) :=
  (unperturbedResolventToContinuousLM hz).mkContinuous
    (Real.sqrt (∑' k : ℤ, 1 / ‖z - unperturbedEigenvalue ν k‖ ^ 2))
    (norm_tsum_unperturbedResolvent_term_le hz)

/-- The unperturbed resolvent operator factored into $C([0, 1]; \mathbb{C})$: maps $f$ to
$\sum_{k \in \mathbb{Z}} \frac{\langle e_{k,\nu}, f \rangle}{z - \mu_{k,\nu}} e_{k,\nu}$ when
$z \neq \mu_{k,\nu}$ for all $k \in \mathbb{Z}$, and is $0$ otherwise. -/
def unperturbedResolventToContinuous (ν : ℕ) (z : ℂ) :
    HillSpace →L[ℂ] C(Set.Icc (0 : ℝ) 1, ℂ) := by
  classical
  exact if h : ∀ k : ℤ, z ≠ unperturbedEigenvalue ν k then
    unperturbedResolventToContinuousAux h
  else 0

/-- Vanishing of `unperturbedResolventToContinuous ν z` at an unperturbed eigenvalue. -/
theorem unperturbedResolventToContinuous_eq_zero_of_not_forall_ne {ν : ℕ} {z : ℂ}
    (hz : ¬ ∀ k : ℤ, z ≠ unperturbedEigenvalue ν k) :
    unperturbedResolventToContinuous ν z = 0 := by
  classical
  unfold unperturbedResolventToContinuous
  exact dite_eq_right_iff.mpr fun hc ↦ absurd hc hz

/-- Evaluation of `unperturbedResolventToContinuous ν z` as a series in $C([0, 1]; \mathbb{C})$. -/
theorem unperturbedResolventToContinuous_apply {ν : ℕ} {z : ℂ}
    (hz : ∀ k : ℤ, z ≠ unperturbedEigenvalue ν k) (f : HillSpace) :
    unperturbedResolventToContinuous ν z f =
      ∑' k : ℤ,
        (⟪hillMode ν k, f⟫_ℂ / (z - unperturbedEigenvalue ν k)) • hillModeContinuous ν k := by
  classical
  have hop : unperturbedResolventToContinuous ν z = unperturbedResolventToContinuousAux hz := by
    unfold unperturbedResolventToContinuous; simp [hz]
  rw [hop]; rfl

/-- Pointwise evaluation of `unperturbedResolventToContinuous ν z f` at $x \in [0, 1]$. -/
theorem unperturbedResolventToContinuous_apply_apply {ν : ℕ} {z : ℂ}
    (hz : ∀ k : ℤ, z ≠ unperturbedEigenvalue ν k) (f : HillSpace) (x : Set.Icc (0 : ℝ) 1) :
    unperturbedResolventToContinuous ν z f x =
      ∑' k : ℤ, (⟪hillMode ν k, f⟫_ℂ / (z - unperturbedEigenvalue ν k)) * hillModeFun ν k x := by
  rw [unperturbedResolventToContinuous_apply hz f]
  have heval := ((summable_unperturbedResolventToContinuous_term hz f).hasSum.mapL
    (ContinuousMap.evalCLM ℂ x)).tsum_eq.symm
  simpa only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, hillModeContinuous_apply,
    smul_eq_mul] using heval

private lemma inner_hillMode_self_ite (ν : ℕ) (m k : ℤ) :
    ⟪hillMode ν m, hillMode ν k⟫_ℂ = if m = k then 1 else 0 := by
  rw [← hillModeBasis_apply ν m, ← hillModeBasis_apply ν k]
  exact orthonormal_iff_ite.mp (hillModeBasis ν).orthonormal m k

/-- Fourier mode coefficients of
`continuousToHillSpace (unperturbedResolventToContinuous ν z f)`. -/
theorem inner_hillMode_continuousToHillSpace_unperturbedResolventToContinuous {ν : ℕ} {z : ℂ}
    (hz : ∀ k : ℤ, z ≠ unperturbedEigenvalue ν k) (f : HillSpace) (k : ℤ) :
    ⟪hillMode ν k, continuousToHillSpace (unperturbedResolventToContinuous ν z f)⟫_ℂ =
      ⟪hillMode ν k, f⟫_ℂ / (z - unperturbedEigenvalue ν k) := by
  rw [unperturbedResolventToContinuous_apply hz f]
  let L : C(Set.Icc (0 : ℝ) 1, ℂ) →L[ℂ] ℂ := (innerSL ℂ (hillMode ν k)).comp continuousToHillSpace
  have hmap := ((summable_unperturbedResolventToContinuous_term hz f).hasSum.mapL L).tsum_eq.symm
  change L (∑' m : ℤ,
    (⟪hillMode ν m, f⟫_ℂ / (z - unperturbedEigenvalue ν m)) • hillModeContinuous ν m) = _
  rw [hmap]
  have hterm : ∀ m : ℤ,
      L ((⟪hillMode ν m, f⟫_ℂ / (z - unperturbedEigenvalue ν m)) • hillModeContinuous ν m) =
        if k = m then ⟪hillMode ν m, f⟫_ℂ / (z - unperturbedEigenvalue ν m) else 0 := fun m ↦ by
    simp [L, inner_hillMode_self_ite]
  simp_rw [hterm]; simp

/-- Action of `unperturbedResolventToContinuous ν z` on an exponential basis mode `hillMode ν k`. -/
@[simp, grind =]
theorem unperturbedResolventToContinuous_hillMode {ν : ℕ} {z : ℂ}
    (hz : ∀ k : ℤ, z ≠ unperturbedEigenvalue ν k) (k : ℤ) :
    unperturbedResolventToContinuous ν z (hillMode ν k) =
      (z - unperturbedEigenvalue ν k)⁻¹ • hillModeContinuous ν k := by
  rw [unperturbedResolventToContinuous_apply hz (hillMode ν k)]
  have hterm : ∀ m : ℤ,
      (⟪hillMode ν m, hillMode ν k⟫_ℂ / (z - unperturbedEigenvalue ν m)) • hillModeContinuous ν m =
        if m = k then (z - unperturbedEigenvalue ν k)⁻¹ • hillModeContinuous ν k else 0 :=
    fun m ↦ by
      rw [inner_hillMode_self_ite]
      split_ifs with hmk
      · subst hmk; rw [one_div]
      · ext x; simp
  simp_rw [hterm]; simp

/-- Operator-norm bound $\|R_0(z)\|_{L^2 \to C([0, 1])} \le
\sqrt{\sum_{k \in \mathbb{Z}} |z - \mu_{k,\nu}|^{-2}}$. -/
theorem norm_unperturbedResolventToContinuous_le {ν : ℕ} {z : ℂ}
    (hz : ∀ k : ℤ, z ≠ unperturbedEigenvalue ν k) :
    ‖unperturbedResolventToContinuous ν z‖ ≤
      Real.sqrt (∑' k : ℤ, 1 / ‖z - unperturbedEigenvalue ν k‖ ^ 2) := by
  classical
  have hop : unperturbedResolventToContinuous ν z = unperturbedResolventToContinuousAux hz := by
    unfold unperturbedResolventToContinuous; simp [hz]
  rw [hop]; exact LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

private def unperturbedModeRankOne (ν : ℕ) (z : ℂ) (k : ℤ) :
    HillSpace →L[ℂ] C(Set.Icc (0 : ℝ) 1, ℂ) :=
  ((z - unperturbedEigenvalue ν k)⁻¹ • innerSL ℂ (hillMode ν k)).smulRight (hillModeContinuous ν k)

private lemma isCompactOperator_rankOne {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    [SeminormedAddCommGroup F] [NormedSpace ℂ F] (φ : E →L[ℂ] ℂ) (v : F) :
    IsCompactOperator (φ.smulRight v) := by
  have hcomp : (φ.smulRight v : E → F) =
      (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) v) ∘ φ := by ext x; simp
  rw [hcomp]
  exact (isCompactOperator_of_locallyCompactSpace_dom φ).clm_comp
    (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) v)

private lemma isCompactOperator_of_opNorm_sub_le_tendsto_zero
    {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {l : Filter ι} [l.NeBot] {G : ι → E →L[ℂ] F} {T : E →L[ℂ] F}
    {b : ι → ℝ} (hb : Tendsto b l (𝓝 0)) (hle : ∀ i, ‖T - G i‖ ≤ b i)
    (hG : ∀ i, IsCompactOperator (G i)) : IsCompactOperator T := by
  have htend_zero : Tendsto (fun i ↦ ‖G i - T‖) l (𝓝 0) :=
    squeeze_zero (fun _ ↦ ContinuousLinearMap.opNorm_nonneg _)
      (fun i ↦ by rw [norm_sub_rev]; exact hle i) hb
  exact isCompactOperator_of_tendsto (tendsto_iff_norm_sub_tendsto_zero.mpr htend_zero)
    (Eventually.of_forall hG)

/-- Compactness of `unperturbedResolventToContinuous ν z` as an operator
$L^2([0, 1]; \mathbb{C}) \to C([0, 1]; \mathbb{C})$. -/
theorem isCompactOperator_unperturbedResolventToContinuous (ν : ℕ) (z : ℂ) :
    IsCompactOperator (unperturbedResolventToContinuous ν z) := by
  classical
  by_cases hz : ∀ k : ℤ, z ≠ unperturbedEigenvalue ν k
  · let F : Finset ℤ → (HillSpace →L[ℂ] C(Set.Icc (0 : ℝ) 1, ℂ)) :=
      fun s ↦ ∑ k ∈ s, unperturbedModeRankOne ν z k
    have hsum_inv := summable_inv_norm_sub_unperturbedEigenvalue hz
    have htend_tail : Tendsto
        (fun s : Finset ℤ ↦ (∑' k : ℤ, 1 / ‖z - unperturbedEigenvalue ν k‖) -
          ∑ k ∈ s, 1 / ‖z - unperturbedEigenvalue ν k‖) atTop (𝓝 0) := by
      have hs : Tendsto (fun s : Finset ℤ ↦ ∑ k ∈ s, 1 / ‖z - unperturbedEigenvalue ν k‖)
          atTop (𝓝 (∑' k : ℤ, 1 / ‖z - unperturbedEigenvalue ν k‖)) := hsum_inv.hasSum
      simpa only [sub_self] using
        (tendsto_const_nhds (x := ∑' k : ℤ, 1 / ‖z - unperturbedEigenvalue ν k‖)).sub hs
    refine isCompactOperator_of_opNorm_sub_le_tendsto_zero (G := F) htend_tail (fun s ↦ ?_)
      (fun s ↦ (compactOperator (RingHom.id ℂ) HillSpace C(Set.Icc (0 : ℝ) 1, ℂ)).sum_mem
        fun k _ ↦ isCompactOperator_rankOne _ _)
    have htail_eq := hsum_inv.sum_add_tsum_compl (s := s)
    have htail_nonneg := sub_nonneg.mpr (hsum_inv.sum_le_tsum s fun _ _ ↦ by positivity)
    refine ContinuousLinearMap.opNorm_le_bound _ htail_nonneg fun f ↦ ?_
    rw [sub_apply, unperturbedResolventToContinuous_apply hz f]
    have hFs : F s f = ∑ k ∈ s,
        (⟪hillMode ν k, f⟫_ℂ / (z - unperturbedEigenvalue ν k)) • hillModeContinuous ν k := by
      simp [F, unperturbedModeRankOne, div_eq_inv_mul]
    rw [hFs, ← (summable_unperturbedResolventToContinuous_term hz f).sum_add_tsum_compl (s := s),
      add_sub_cancel_left]
    have hsub_norm :=
      (summable_norm_unperturbedResolventToContinuous_term hz f).subtype (· ∈ (s : Set ℤ)ᶜ)
    have hsub_inv := (hsum_inv.subtype (· ∈ (s : Set ℤ)ᶜ)).mul_right ‖f‖
    calc
      ‖∑' k : ↥(s : Set ℤ)ᶜ,
          (⟪hillMode ν k, f⟫_ℂ / (z - unperturbedEigenvalue ν k)) • hillModeContinuous ν k‖ ≤
          ∑' k : ↥(s : Set ℤ)ᶜ, (1 / ‖z - unperturbedEigenvalue ν k‖) * ‖f‖ := by
        refine (norm_tsum_le_tsum_norm hsub_norm).trans
          (Summable.tsum_le_tsum (fun k ↦ ?_) hsub_norm hsub_inv)
        rw [norm_smul, norm_hillModeContinuous, mul_one, norm_div, one_div_mul_eq_div]
        gcongr
        simpa only [norm_hillMode, one_mul] using norm_inner_le_norm (hillMode ν k) f
      _ = ((∑' k : ℤ, 1 / ‖z - unperturbedEigenvalue ν k‖) -
            ∑ k ∈ s, 1 / ‖z - unperturbedEigenvalue ν k‖) * ‖f‖ := by
        rw [tsum_mul_right, ← htail_eq, add_sub_cancel_left]
  · rw [unperturbedResolventToContinuous_eq_zero_of_not_forall_ne hz]
    exact isCompactOperator_zero

/-! ### Carathéodory ODE reconstruction from Fourier pairings on $[0, 1]$ -/

private lemma star_hillModeFun (ν : ℕ) (k : ℤ) (t : ℝ) :
    star (hillModeFun ν k t) =
      Complex.exp (-Complex.I * ((2 * k + (ν : ℤ) : ℤ) : ℂ) * Real.pi * t) := by
  rw [RCLike.star_def, hillModeFun_def, ← Complex.exp_conj]; congr 1
  rw [map_mul, map_mul, map_mul, Complex.conj_I, map_intCast, Complex.conj_ofReal,
    Complex.conj_ofReal]

private lemma inner_hillMode_eq_setIntegral_star (ν : ℕ) (k : ℤ) (f : HillSpace) :
    ⟪hillMode ν k, f⟫_ℂ = ∫ t in Set.Icc (0 : ℝ) 1, f t * star (hillModeFun ν k t) := by
  rw [inner_hillMode_left]
  exact setIntegral_congr_fun measurableSet_Icc fun t _ ↦ by rw [star_hillModeFun]

private lemma hillSpace_eq_of_forall_inner_hillMode_eq {ν : ℕ} {f₁ f₂ : HillSpace}
    (h : ∀ k : ℤ, ⟪hillMode ν k, f₁⟫_ℂ = ⟪hillMode ν k, f₂⟫_ℂ) : f₁ = f₂ := by
  refine (hillModeBasis ν).repr.injective ?_
  ext k; simpa only [hillModeBasis_repr_apply] using h k

private lemma intervalIntegrable_zero_one_of_integrableOn_hill {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : IntegrableOn f (Icc (0 : ℝ) 1) volume) : IntervalIntegrable f volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact hf.mono_set Ioc_subset_Icc_self

private lemma integrableOn_mul_continuousOn_Icc {p φ : ℝ → ℂ}
    (hp : IntegrableOn p (Icc (0 : ℝ) 1) volume) (hφ : ContinuousOn φ (Icc (0 : ℝ) 1)) :
    IntegrableOn (fun t ↦ p t * φ t) (Icc (0 : ℝ) 1) volume := by
  have hii := (intervalIntegrable_zero_one_of_integrableOn_hill hp).mul_continuousOn
    (by simpa only [uIcc_of_le zero_le_one] using hφ)
  rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
    IntegrableOn, restrict_Ioc_eq_restrict_Icc] at hii

private lemma ac_antideriv_on_unit {w : ℝ → ℂ} (hw : IntegrableOn w (Icc (0 : ℝ) 1) volume)
    (c : ℂ) :
    AbsolutelyContinuousOnInterval (fun x : ℝ ↦ c + ∫ t in (0 : ℝ)..x, w t) 0 1 ∧
      (∀ᵐ x, x ∈ Ioc (0 : ℝ) 1 →
        HasDerivAt (fun x : ℝ ↦ c + ∫ t in (0 : ℝ)..x, w t) (w x) x) := by
  have hw_int := intervalIntegrable_zero_one_of_integrableOn_hill hw
  have hac_const : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ c) 0 1 :=
    (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval
  refine ⟨hac_const.add (hw_int.absolutelyContinuousOnInterval_intervalIntegral' Set.left_mem_uIcc),
    ?_⟩
  filter_upwards [hw_int.ae_hasDerivAt_integral] with x hx hxIoc
  rw [uIcc_of_le zero_le_one] at hx
  convert (hasDerivAt_const x c).add
    (hx (Ioc_subset_Icc_self hxIoc) 0 (left_mem_Icc.mpr zero_le_one)) using 1
  exact (zero_add (w x)).symm

private lemma exists_ac_double_antideriv_boundary {ν : ℕ} (hν : ν = 0 ∨ ν = 1)
    {w : ℝ → ℂ} (hw : IntegrableOn w (Icc (0 : ℝ) 1) volume)
    (hmean0 : ν = 0 → ∫ t in Icc (0 : ℝ) 1, w t = 0) (target₀ : ℂ) :
    ∃ U U₁ : ℝ → ℂ,
      AbsolutelyContinuousOnInterval U 0 1 ∧ AbsolutelyContinuousOnInterval U₁ 0 1 ∧
      (∀ᵐ x, x ∈ Ioc (0 : ℝ) 1 → HasDerivAt U (U₁ x) x) ∧
      (∀ᵐ x, x ∈ Ioc (0 : ℝ) 1 → HasDerivAt U₁ (w x) x) ∧
      U 1 = (-1 : ℂ) ^ ν * U 0 ∧ U₁ 1 = (-1 : ℂ) ^ ν * U₁ 0 ∧
      (ν = 0 → ∫ x in Icc (0 : ℝ) 1, U x = target₀) := by
  let W : ℝ → ℂ := fun x ↦ ∫ t in (0 : ℝ)..x, w t
  have hw_ii := intervalIntegrable_zero_one_of_integrableOn_hill hw
  have hW_ac := hw_ii.absolutelyContinuousOnInterval_intervalIntegral' Set.left_mem_uIcc
  have hW_cont : ContinuousOn W (Icc (0 : ℝ) 1) := by
    simpa only [uIcc_of_le zero_le_one] using hW_ac.continuousOn
  have hW_int : IntervalIntegrable W volume 0 1 := hW_cont.intervalIntegrable_of_Icc zero_le_one
  rcases hν with rfl | rfl
  · let c₁ : ℂ := -∫ x in (0 : ℝ)..1, W x
    let U₁ : ℝ → ℂ := fun x ↦ c₁ + W x
    obtain ⟨hU₁_ac, hU₁_deriv⟩ := ac_antideriv_on_unit hw c₁
    have hU₁_cont : ContinuousOn U₁ (Icc (0 : ℝ) 1) := by
      simpa only [uIcc_of_le zero_le_one] using hU₁_ac.continuousOn
    have hU₁_intOn : IntegrableOn U₁ (Icc (0 : ℝ) 1) volume := hU₁_cont.integrableOn_Icc
    let V : ℝ → ℂ := fun x ↦ ∫ t in (0 : ℝ)..x, U₁ t
    have hU₁_ii := intervalIntegrable_zero_one_of_integrableOn_hill hU₁_intOn
    have hV_ac := hU₁_ii.absolutelyContinuousOnInterval_intervalIntegral' Set.left_mem_uIcc
    have hV_cont : ContinuousOn V (Icc (0 : ℝ) 1) := by
      simpa only [uIcc_of_le zero_le_one] using hV_ac.continuousOn
    have hV_int : IntervalIntegrable V volume 0 1 := hV_cont.intervalIntegrable_of_Icc zero_le_one
    let c₀ : ℂ := target₀ - ∫ x in (0 : ℝ)..1, V x
    let U : ℝ → ℂ := fun x ↦ c₀ + V x
    obtain ⟨hU_ac, hU_deriv⟩ := ac_antideriv_on_unit hU₁_intOn c₀
    have hW1 : W 1 = 0 := by
      dsimp only [W]
      rw [intervalIntegral.integral_of_le zero_le_one, restrict_Ioc_eq_restrict_Icc]
      exact hmean0 rfl
    have hU₁_int_zero : ∫ x in (0 : ℝ)..1, U₁ x = 0 := by
      dsimp only [U₁]
      rw [intervalIntegral.integral_add intervalIntegrable_const hW_int,
        intervalIntegral.integral_const]; simp [c₁]
    refine ⟨U, U₁, hU_ac, hU₁_ac, hU_deriv, hU₁_deriv, ?_, ?_, fun _ ↦ ?_⟩
    · dsimp only [U, V]
      rw [pow_zero, one_mul, intervalIntegral.integral_same, add_zero, hU₁_int_zero, add_zero]
    · dsimp only [U₁, W]
      rw [pow_zero, one_mul, intervalIntegral.integral_same, add_zero]
      change c₁ + W 1 = c₁; rw [hW1, add_zero]
    · rw [← restrict_Ioc_eq_restrict_Icc, ← intervalIntegral.integral_of_le zero_le_one]
      dsimp only [U]
      rw [intervalIntegral.integral_add intervalIntegrable_const hV_int,
        intervalIntegral.integral_const]; simp [c₀]
  · let c₁ : ℂ := -(2 : ℂ)⁻¹ * W 1
    let U₁ : ℝ → ℂ := fun x ↦ c₁ + W x
    obtain ⟨hU₁_ac, hU₁_deriv⟩ := ac_antideriv_on_unit hw c₁
    have hU₁_cont : ContinuousOn U₁ (Icc (0 : ℝ) 1) := by
      simpa only [uIcc_of_le zero_le_one] using hU₁_ac.continuousOn
    have hU₁_intOn : IntegrableOn U₁ (Icc (0 : ℝ) 1) volume := hU₁_cont.integrableOn_Icc
    let V : ℝ → ℂ := fun x ↦ ∫ t in (0 : ℝ)..x, U₁ t
    let c₀ : ℂ := -(2 : ℂ)⁻¹ * V 1
    let U : ℝ → ℂ := fun x ↦ c₀ + V x
    obtain ⟨hU_ac, hU_deriv⟩ := ac_antideriv_on_unit hU₁_intOn c₀
    refine ⟨U, U₁, hU_ac, hU₁_ac, hU_deriv, hU₁_deriv, ?_, ?_, fun h01 ↦ by omega⟩
    · dsimp only [U, V, c₀]; rw [pow_one, intervalIntegral.integral_same, add_zero]
      change -(2 : ℂ)⁻¹ * V 1 + V 1 = -1 * (-(2 : ℂ)⁻¹ * V 1); ring
    · dsimp only [U₁, W, c₁]; rw [pow_one, intervalIntegral.integral_same, add_zero]
      change -(2 : ℂ)⁻¹ * W 1 + W 1 = -1 * (-(2 : ℂ)⁻¹ * W 1); ring

private lemma integral_star_hillModeFun_mul_second_deriv (ν : ℕ) {U U₁ w : ℝ → ℂ}
    (hU_ac : AbsolutelyContinuousOnInterval U 0 1)
    (hU₁_ac : AbsolutelyContinuousOnInterval U₁ 0 1)
    (hU_deriv : ∀ᵐ x, x ∈ Ioc (0 : ℝ) 1 → HasDerivAt U (U₁ x) x)
    (hU₁_deriv : ∀ᵐ x, x ∈ Ioc (0 : ℝ) 1 → HasDerivAt U₁ (w x) x)
    (hU_bnd : U 1 = (-1 : ℂ) ^ ν * U 0) (hU₁_bnd : U₁ 1 = (-1 : ℂ) ^ ν * U₁ 0) (k : ℤ) :
    ∫ t in Icc (0 : ℝ) 1, w t * star (hillModeFun ν k t) =
      -unperturbedEigenvalue ν k * ∫ t in Icc (0 : ℝ) 1, U t * star (hillModeFun ν k t) := by
  set ω : ℂ := ((2 * k + (ν : ℤ) : ℤ) : ℂ) * Real.pi
  let e : ℝ → ℂ := fun t ↦ Complex.exp (-Complex.I * ω * t)
  have he_eq : ∀ t : ℝ, e t = star (hillModeFun ν k t) := fun t ↦ by
    rw [star_hillModeFun]; dsimp only [e, ω]; congr 1; ring
  have he0 : e 0 = 1 := by simp [he_eq]
  have he1 : e 1 = (-1 : ℂ) ^ ν := by simp [he_eq]
  have he_ac : AbsolutelyContinuousOnInterval e 0 1 := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    apply ContDiff.contDiffOn (𝕜 := ℝ) (n := 1)
    have hcoe : ContDiff ℝ 1 (fun x : ℝ ↦ (x : ℂ)) := Complex.ofRealCLM.contDiff
    fun_prop
  have he_deriv : ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 → HasDerivAt e (-Complex.I * ω * e t) t :=
    Eventually.of_forall fun t _ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ (-Complex.I * ω) * (s : ℂ)) (-Complex.I * ω) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-Complex.I * ω)
      simpa only [e, mul_assoc, mul_comm (-Complex.I * ω)] using hlin.cexp
  have hU_d : ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 → HasDerivAt U (U₁ t) t := by
    simpa only [uIoc_of_le zero_le_one] using hU_deriv
  have hU₁_d : ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 → HasDerivAt U₁ (w t) t := by
    simpa only [uIoc_of_le zero_le_one] using hU₁_deriv
  have hsign : ((-1 : ℂ) ^ ν) * ((-1 : ℂ) ^ ν) = 1 := by rw [← mul_pow]; norm_num
  have hibp₁ := he_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hU₁_ac he_deriv hU₁_d
  rw [he1, he0, hU₁_bnd, ← mul_assoc, hsign, one_mul, sub_self, zero_sub] at hibp₁
  have hibp₂ := he_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hU_ac he_deriv hU_d
  rw [he1, he0, hU_bnd, ← mul_assoc, hsign, one_mul, sub_self, zero_sub] at hibp₂
  have hpull₁ : (∫ t in (0 : ℝ)..1, (-Complex.I * ω * e t) * U₁ t) =
      (-Complex.I * ω) * ∫ t in (0 : ℝ)..1, e t * U₁ t := by
    simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
  have hpull₂ : (∫ t in (0 : ℝ)..1, (-Complex.I * ω * e t) * U t) =
      (-Complex.I * ω) * ∫ t in (0 : ℝ)..1, e t * U t := by
    simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
  rw [hpull₁, hibp₂, hpull₂] at hibp₁
  have hi2 : (Complex.I : ℂ) * Complex.I = -1 := Complex.I_mul_I
  have hcomb : (∫ t in (0 : ℝ)..1, e t * w t) = -(ω ^ 2) * ∫ t in (0 : ℝ)..1, e t * U t := by
    rw [hibp₁]; linear_combination (ω ^ 2 * ∫ t in (0 : ℝ)..1, e t * U t) * hi2
  simp only [intervalIntegral.integral_of_le zero_le_one, restrict_Ioc_eq_restrict_Icc] at hcomb
  have hlhs : (∫ t in Icc (0 : ℝ) 1, w t * star (hillModeFun ν k t)) =
      ∫ t in Icc (0 : ℝ) 1, e t * w t :=
    setIntegral_congr_fun measurableSet_Icc fun t _ ↦ by rw [he_eq, mul_comm]
  have hrhs : (∫ t in Icc (0 : ℝ) 1, U t * star (hillModeFun ν k t)) =
      ∫ t in Icc (0 : ℝ) 1, e t * U t :=
    setIntegral_congr_fun measurableSet_Icc fun t _ ↦ by rw [he_eq, mul_comm]
  rw [hlhs, hrhs, hcomb, unperturbedEigenvalue_def]

private lemma isHillCaratheodoryPair_continuousToHillSpace_of_forall_inner_eq {ν : ℕ}
    (hν : ν = 0 ∨ ν = 1) {q : ℝ → ℂ} (hq : IntegrableOn q (Icc (0 : ℝ) 1) volume)
    (u_c : C(Set.Icc (0 : ℝ) 1, ℂ)) (g : HillSpace)
    (hfour : ∀ k : ℤ,
      ⟪hillMode ν k, g⟫_ℂ =
        unperturbedEigenvalue ν k * ⟪hillMode ν k, continuousToHillSpace u_c⟫_ℂ +
          ∫ t in Icc (0 : ℝ) 1,
            q t * u_c (Set.projIcc 0 1 zero_le_one t) * star (hillModeFun ν k t)) :
    IsHillCaratheodoryPair q ((-1 : ℂ) ^ ν) (continuousToHillSpace u_c) g := by
  let w : ℝ → ℂ := fun t ↦ q t * u_c (Set.projIcc 0 1 zero_le_one t) - g t
  have huc_cont : ContinuousOn (fun t : ℝ ↦ u_c (Set.projIcc 0 1 zero_le_one t)) (Icc (0 : ℝ) 1) :=
    (u_c.continuous.comp (continuous_projIcc (h := zero_le_one))).continuousOn
  have hqu_int := integrableOn_mul_continuousOn_Icc hq huc_cont
  have hg_int : IntegrableOn g (Icc (0 : ℝ) 1) volume := (Lp.memLp g).integrable one_le_two
  have hw_int : IntegrableOn w (Icc (0 : ℝ) 1) volume := hqu_int.sub hg_int
  have hmean0 : ν = 0 → ∫ t in Icc (0 : ℝ) 1, w t = 0 := by
    rintro rfl
    have h0 := hfour 0
    have hmu0 : unperturbedEigenvalue 0 0 = 0 := by simp [unperturbedEigenvalue_def]
    have hstar0 : ∀ t : ℝ, star (hillModeFun 0 0 t) = 1 := fun t ↦ by simp [star_hillModeFun]
    rw [hmu0, zero_mul, zero_add, inner_hillMode_eq_setIntegral_star] at h0
    simp_rw [hstar0, mul_one] at h0; dsimp only [w]
    rw [integral_sub hqu_int hg_int, h0, sub_self]
  obtain ⟨U, U₁, hU_ac, hU₁_ac, hU_deriv, hU₁_deriv, hU_bnd, hU₁_bnd, hU_mean⟩ :=
    exists_ac_double_antideriv_boundary hν hw_int hmean0
      ⟪hillMode 0 0, continuousToHillSpace u_c⟫_ℂ
  have hU_cont : ContinuousOn U (Icc (0 : ℝ) 1) := by
    simpa only [uIcc_of_le zero_le_one] using hU_ac.continuousOn
  let U_c : C(Set.Icc (0 : ℝ) 1, ℂ) := ⟨fun x ↦ U x, hU_cont.domRestrict⟩
  have hU_inner : ∀ k : ℤ,
      ⟪hillMode ν k, continuousToHillSpace U_c⟫_ℂ =
        ⟪hillMode ν k, continuousToHillSpace u_c⟫_ℂ := fun k ↦ by
    have hU_c_int : ⟪hillMode ν k, continuousToHillSpace U_c⟫_ℂ =
        ∫ t in Icc (0 : ℝ) 1, U t * star (hillModeFun ν k t) := by
      rw [inner_hillMode_eq_setIntegral_star]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_continuousToHillSpace U_c, ae_restrict_mem measurableSet_Icc]
        with t ht htIcc
      rw [ht, Set.projIcc_of_mem zero_le_one htIcc]; rfl
    by_cases hfreq : 2 * k + (ν : ℤ) = 0
    · have hν0 : ν = 0 := by rcases hν with rfl | rfl <;> omega
      have hk0 : k = 0 := by omega
      subst hν0 hk0
      have hstar0 : ∀ t : ℝ, star (hillModeFun 0 0 t) = 1 := fun t ↦ by simp [star_hillModeFun]
      rw [hU_c_int]; simp_rw [hstar0, mul_one]; exact hU_mean rfl
    · have hmu_ne : unperturbedEigenvalue ν k ≠ 0 := by
        rw [unperturbedEigenvalue_def]
        exact pow_ne_zero 2 (mul_ne_zero (Int.cast_ne_zero.mpr hfreq)
          (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      have hibp := integral_star_hillModeFun_mul_second_deriv ν hU_ac hU₁_ac hU_deriv hU₁_deriv
        hU_bnd hU₁_bnd k
      rw [← hU_c_int] at hibp
      have hcont_star : ContinuousOn (fun t ↦ star (hillModeFun ν k t)) (Icc (0 : ℝ) 1) :=
        (continuous_star.comp (continuous_hillModeFun ν k)).continuousOn
      have hw_mode : ∫ t in Icc (0 : ℝ) 1, w t * star (hillModeFun ν k t) =
          (∫ t in Icc (0 : ℝ) 1,
            q t * u_c (Set.projIcc 0 1 zero_le_one t) * star (hillModeFun ν k t)) -
            ⟪hillMode ν k, g⟫_ℂ := by
        dsimp only [w]; simp_rw [sub_mul]
        rw [integral_sub (integrableOn_mul_continuousOn_Icc hqu_int hcont_star)
          (integrableOn_mul_continuousOn_Icc hg_int hcont_star), inner_hillMode_eq_setIntegral_star]
      refine mul_left_cancel₀ hmu_ne ?_
      linear_combination hibp - hw_mode + hfour k
  have hUc_eq : U_c = u_c :=
    continuousToHillSpace_injective (hillSpace_eq_of_forall_inner_hillMode_eq hU_inner)
  have hU_eq_uc : ∀ (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1), U x = u_c ⟨x, hx⟩ := fun x hx ↦
    congrArg (fun φ : C(Set.Icc (0 : ℝ) 1, ℂ) ↦ φ ⟨x, hx⟩) hUc_eq
  rw [isHillCaratheodoryPair_iff]
  refine ⟨U, U₁, ?_, hU_ac, hU₁_ac, hU_deriv, ?_, hU_bnd, hU₁_bnd⟩
  · filter_upwards [coeFn_continuousToHillSpace u_c, ae_restrict_mem measurableSet_Icc]
      with x hx hxIcc
    rw [hx, Set.projIcc_of_mem zero_le_one hxIcc, hU_eq_uc x hxIcc]
  · filter_upwards [hU₁_deriv] with x hx hxIoc
    have hxIcc := Ioc_subset_Icc_self hxIoc
    convert hx hxIoc using 1
    dsimp only [w]; rw [Set.projIcc_of_mem zero_le_one hxIcc, hU_eq_uc x hxIcc]

/-! ### Unperturbed Hill resolvent -/

/-- The factored operator `continuousToHillSpace ∘ unperturbedResolventToContinuous ν z` is the
resolvent of `hillOperator 0 ((-1) ^ ν)` at every $z \neq \mu_{k,\nu}$. -/
theorem isResolventAt_hillOperator_zero {ν : ℕ} {z : ℂ} (hν : ν = 0 ∨ ν = 1)
    (hz : ∀ k : ℤ, z ≠ unperturbedEigenvalue ν k) :
    LinearPMap.IsResolventAt (hillOperator 0 ((-1 : ℂ) ^ ν)) z
      (continuousToHillSpace.comp (unperturbedResolventToContinuous ν z)) := by
  have hpair : ∀ y : HillSpace,
      IsHillCaratheodoryPair 0 ((-1 : ℂ) ^ ν)
        (continuousToHillSpace (unperturbedResolventToContinuous ν z y))
        (z • continuousToHillSpace (unperturbedResolventToContinuous ν z y) - y) := fun y ↦ by
    refine isHillCaratheodoryPair_continuousToHillSpace_of_forall_inner_eq hν
      (q := (0 : ℝ → ℂ)) integrableOn_zero (unperturbedResolventToContinuous ν z y)
      (z • continuousToHillSpace (unperturbedResolventToContinuous ν z y) - y) fun k ↦ ?_
    simp only [Pi.zero_apply, zero_mul, integral_zero, add_zero, inner_sub_right, inner_smul_right,
      inner_hillMode_continuousToHillSpace_unperturbedResolventToContinuous hz y k]
    have hsub_ne : z - unperturbedEigenvalue ν k ≠ 0 := sub_ne_zero.mpr (hz k)
    field_simp [hsub_ne]; ring
  have hdom : ∀ y : HillSpace,
      (continuousToHillSpace.comp (unperturbedResolventToContinuous ν z)) y ∈
        (hillOperator 0 ((-1 : ℂ) ^ ν)).domain :=
    fun y ↦ mem_hillOperator_domain_iff.mpr ⟨_, hpair y⟩
  refine ⟨hdom, fun y ↦ ?_, fun x ↦ ?_⟩
  · rw [(hillOperator_apply_iff ⟨_, hdom y⟩ _).mpr (hpair y)]
    simp only [ContinuousLinearMap.comp_apply, sub_sub_cancel]
  · simp only [ContinuousLinearMap.comp_apply]
    refine hillSpace_eq_of_forall_inner_hillMode_eq (ν := ν) fun k ↦ ?_
    rw [inner_hillMode_continuousToHillSpace_unperturbedResolventToContinuous hz _ k,
      inner_sub_right, inner_smul_right]
    have hibp := inner_hillMode_hillOperator_apply ν (q := (0 : ℝ → ℂ)) integrableOn_zero x k
    simp only [Pi.zero_apply, zero_mul, integral_zero, add_zero] at hibp
    rw [hibp, ← unperturbedEigenvalue_def]
    have hsub_ne : z - unperturbedEigenvalue ν k ≠ 0 := sub_ne_zero.mpr (hz k)
    field_simp [hsub_ne]

/-- Every $z \in \mathbb{C}$ distinct from all $\mu_{k,\nu}$ belongs to the resolvent set of
`hillOperator 0 ((-1) ^ ν)`. -/
theorem mem_resolventSet_hillOperator_zero {ν : ℕ} {z : ℂ} (hν : ν = 0 ∨ ν = 1)
    (hz : ∀ k : ℤ, z ≠ unperturbedEigenvalue ν k) :
    z ∈ (hillOperator 0 ((-1 : ℂ) ^ ν)).resolventSet :=
  (isResolventAt_hillOperator_zero hν hz).mem_resolventSet

/-- Explicit factorization of the unperturbed Hill resolvent through $C([0, 1]; \mathbb{C})$. -/
theorem resolvent_hillOperator_zero_eq {ν : ℕ} {z : ℂ} (hν : ν = 0 ∨ ν = 1)
    (hz : ∀ k : ℤ, z ≠ unperturbedEigenvalue ν k) :
    (hillOperator 0 ((-1 : ℂ) ^ ν)).resolvent z =
      continuousToHillSpace.comp (unperturbedResolventToContinuous ν z) :=
  LinearPMap.resolvent_eq_of_isResolventAt (isResolventAt_hillOperator_zero hν hz)

/-- Action of the unperturbed Hill resolvent on an exponential basis mode `hillMode ν k`. -/
theorem resolvent_hillOperator_zero_hillMode {ν : ℕ} {z : ℂ} (hν : ν = 0 ∨ ν = 1)
    (hz : ∀ k : ℤ, z ≠ unperturbedEigenvalue ν k) (k : ℤ) :
    (hillOperator 0 ((-1 : ℂ) ^ ν)).resolvent z (hillMode ν k) =
      (z - unperturbedEigenvalue ν k)⁻¹ • hillMode ν k :=
  LinearPMap.resolvent_apply_of_apply_eq_smul (mem_resolventSet_hillOperator_zero hν hz)
    ⟨hillMode ν k, hillMode_mem_hillOperator_zero_domain ν k⟩
    (hillOperator_zero_apply_hillMode_eq_unperturbedEigenvalue ν k)

/-! ### Birman–Schwinger operator on $C([0, 1]; \mathbb{C})$ -/

private abbrev potentialModePairing (ν : ℕ) (q : ℝ → ℂ) (u : C(Set.Icc (0 : ℝ) 1, ℂ)) (k : ℤ) : ℂ :=
  ∫ t in Icc (0 : ℝ) 1, q t * u (Set.projIcc 0 1 zero_le_one t) * star (hillModeFun ν k t)

private lemma integrableOn_potential_mul_continuous_mul_star_mode {q : ℝ → ℂ}
    (hq : IntegrableOn q (Icc (0 : ℝ) 1) volume) (u : C(Set.Icc (0 : ℝ) 1, ℂ))
    (ν : ℕ) (k : ℤ) :
    IntegrableOn
      (fun t : ℝ ↦ q t * u (Set.projIcc 0 1 zero_le_one t) * star (hillModeFun ν k t))
      (Icc (0 : ℝ) 1) volume := by
  have hcont : Continuous
      (fun t : ℝ ↦ u (Set.projIcc 0 1 zero_le_one t) * star (hillModeFun ν k t)) :=
    (u.continuous.comp (continuous_projIcc (h := zero_le_one))).mul
      (continuous_star.comp (continuous_hillModeFun ν k))
  exact (integrableOn_congr_fun (fun t _ ↦ by ring) measurableSet_Icc).mp
    (integrableOn_mul_continuousOn_Icc hq hcont.continuousOn)

private lemma norm_potentialModePairing_le {q : ℝ → ℂ}
    (hq : IntegrableOn q (Icc (0 : ℝ) 1) volume) (u : C(Set.Icc (0 : ℝ) 1, ℂ))
    (ν : ℕ) (k : ℤ) :
    ‖potentialModePairing ν q u k‖ ≤ (∫ t in Icc (0 : ℝ) 1, ‖q t‖) * ‖u‖ := by
  calc
    ‖potentialModePairing ν q u k‖ ≤ ∫ t in Icc (0 : ℝ) 1, ‖q t‖ * ‖u‖ := by
      refine norm_integral_le_of_norm_le (hq.norm.mul_const ‖u‖) (Eventually.of_forall fun t ↦ ?_)
      rw [norm_mul, norm_mul, norm_star, norm_hillModeFun, mul_one]
      exact mul_le_mul_of_nonneg_left (u.norm_coe_le_norm _) (norm_nonneg _)
    _ = (∫ t in Icc (0 : ℝ) 1, ‖q t‖) * ‖u‖ := integral_mul_const _ _

/-- Norm summability of the mode terms of `birmanSchwingerOp ν q z u`. -/
theorem summable_norm_birmanSchwingerOp_term {ν : ℕ} {q : ℝ → ℂ} {z : ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume)
    (hz : ∀ k : ℤ, z ≠ unperturbedEigenvalue ν k) (u : C(Set.Icc (0 : ℝ) 1, ℂ)) :
    Summable (fun k : ℤ ↦
      ‖∫ t in Set.Icc (0 : ℝ) 1,
        q t * u (Set.projIcc 0 1 zero_le_one t) * star (hillModeFun ν k t)‖ /
        ‖z - unperturbedEigenvalue ν k‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    ((summable_inv_norm_sub_unperturbedEigenvalue hz).mul_left
      ((∫ t in Icc (0 : ℝ) 1, ‖q t‖) * ‖u‖))
  rw [mul_one_div]; gcongr; exact norm_potentialModePairing_le hq u ν k

/-- Summability of the mode series of `birmanSchwingerOp ν q z u` in $C([0, 1]; \mathbb{C})$. -/
theorem summable_birmanSchwingerOp_term {ν : ℕ} {q : ℝ → ℂ} {z : ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume)
    (hz : ∀ k : ℤ, z ≠ unperturbedEigenvalue ν k) (u : C(Set.Icc (0 : ℝ) 1, ℂ)) :
    Summable (fun k : ℤ ↦
      ((∫ t in Set.Icc (0 : ℝ) 1,
        q t * u (Set.projIcc 0 1 zero_le_one t) * star (hillModeFun ν k t)) /
          (z - unperturbedEigenvalue ν k)) • hillModeContinuous ν k) := by
  refine Summable.of_norm ?_
  convert summable_norm_birmanSchwingerOp_term hq hz u using 2 with k
  rw [norm_smul, norm_hillModeContinuous, mul_one, norm_div]

private lemma norm_tsum_birmanSchwingerOp_term_le {ν : ℕ} {q : ℝ → ℂ} {z : ℂ}
    (hq : IntegrableOn q (Icc (0 : ℝ) 1) volume)
    (hz : ∀ k : ℤ, z ≠ unperturbedEigenvalue ν k) (u : C(Set.Icc (0 : ℝ) 1, ℂ)) :
    ‖∑' k : ℤ, (potentialModePairing ν q u k / (z - unperturbedEigenvalue ν k)) •
        hillModeContinuous ν k‖ ≤
      ((∫ t in Icc (0 : ℝ) 1, ‖q t‖) * ∑' k : ℤ, 1 / ‖z - unperturbedEigenvalue ν k‖) * ‖u‖ := by
  have hnorm_sum : Summable (fun k : ℤ ↦
      ‖(potentialModePairing ν q u k / (z - unperturbedEigenvalue ν k)) •
        hillModeContinuous ν k‖) := by
    convert summable_norm_birmanSchwingerOp_term hq hz u using 2 with k
    rw [norm_smul, norm_hillModeContinuous, mul_one, norm_div]
  have hmaj := (summable_inv_norm_sub_unperturbedEigenvalue hz).mul_left
    ((∫ t in Icc (0 : ℝ) 1, ‖q t‖) * ‖u‖)
  calc
    ‖∑' k : ℤ, (potentialModePairing ν q u k / (z - unperturbedEigenvalue ν k)) •
        hillModeContinuous ν k‖ ≤
        ∑' k : ℤ, ((∫ t in Icc (0 : ℝ) 1, ‖q t‖) * ‖u‖) *
          (1 / ‖z - unperturbedEigenvalue ν k‖) := by
      refine (norm_tsum_le_tsum_norm hnorm_sum).trans
        (Summable.tsum_le_tsum (fun k ↦ ?_) hnorm_sum hmaj)
      rw [norm_smul, norm_hillModeContinuous, mul_one, norm_div, mul_one_div]
      gcongr; exact norm_potentialModePairing_le hq u ν k
    _ = ((∫ t in Icc (0 : ℝ) 1, ‖q t‖) * ∑' k : ℤ, 1 / ‖z - unperturbedEigenvalue ν k‖) * ‖u‖ := by
      rw [tsum_mul_left]; ring

private def birmanSchwingerOpLM {ν : ℕ} {q : ℝ → ℂ} {z : ℂ}
    (hq : IntegrableOn q (Icc (0 : ℝ) 1) volume)
    (hz : ∀ k : ℤ, z ≠ unperturbedEigenvalue ν k) :
    C(Set.Icc (0 : ℝ) 1, ℂ) →ₗ[ℂ] C(Set.Icc (0 : ℝ) 1, ℂ) where
  toFun u := ∑' k : ℤ,
    (potentialModePairing ν q u k / (z - unperturbedEigenvalue ν k)) • hillModeContinuous ν k
  map_add' u v := by
    rw [← (summable_birmanSchwingerOp_term hq hz u).tsum_add
      (summable_birmanSchwingerOp_term hq hz v)]
    refine tsum_congr fun k ↦ ?_
    have hu := integrableOn_potential_mul_continuous_mul_star_mode hq u ν k
    have hv := integrableOn_potential_mul_continuous_mul_star_mode hq v ν k
    have hadd : potentialModePairing ν q (u + v) k =
        potentialModePairing ν q u k + potentialModePairing ν q v k := by
      rw [← integral_add hu hv]
      exact setIntegral_congr_fun measurableSet_Icc fun t _ ↦ by
        simp only [ContinuousMap.add_apply]; ring
    ext x
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, hillModeContinuous_apply,
      smul_eq_mul, hadd, add_div, add_mul]
  map_smul' c u := by
    rw [RingHom.id_apply, ← (summable_birmanSchwingerOp_term hq hz u).tsum_const_smul c]
    refine tsum_congr fun k ↦ ?_
    have hsmul : potentialModePairing ν q (c • u) k = c * potentialModePairing ν q u k := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Icc fun t _ ↦ by
        simp only [ContinuousMap.smul_apply, smul_eq_mul]; ring
    ext x
    simp only [ContinuousMap.smul_apply, hillModeContinuous_apply, smul_eq_mul, hsmul]
    ring

private def birmanSchwingerOpAux {ν : ℕ} {q : ℝ → ℂ} {z : ℂ}
    (hq : IntegrableOn q (Icc (0 : ℝ) 1) volume)
    (hz : ∀ k : ℤ, z ≠ unperturbedEigenvalue ν k) :
    C(Set.Icc (0 : ℝ) 1, ℂ) →L[ℂ] C(Set.Icc (0 : ℝ) 1, ℂ) :=
  (birmanSchwingerOpLM hq hz).mkContinuous
    ((∫ t in Icc (0 : ℝ) 1, ‖q t‖) * ∑' k : ℤ, 1 / ‖z - unperturbedEigenvalue ν k‖)
    (norm_tsum_birmanSchwingerOp_term_le hq hz)

/-- The Birman–Schwinger operator $K_{q,z,\nu} = R_0(z) M_q$ on $C([0, 1]; \mathbb{C})$. -/
def birmanSchwingerOp (ν : ℕ) (q : ℝ → ℂ) (z : ℂ) :
    C(Set.Icc (0 : ℝ) 1, ℂ) →L[ℂ] C(Set.Icc (0 : ℝ) 1, ℂ) := by
  classical
  exact if h : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume ∧
      ∀ k : ℤ, z ≠ unperturbedEigenvalue ν k then
    birmanSchwingerOpAux h.1 h.2
  else 0

/-- Series representation of `birmanSchwingerOp ν q z u` in $C([0, 1]; \mathbb{C})$. -/
theorem birmanSchwingerOp_apply {ν : ℕ} {q : ℝ → ℂ} {z : ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume)
    (hz : ∀ k : ℤ, z ≠ unperturbedEigenvalue ν k) (u : C(Set.Icc (0 : ℝ) 1, ℂ)) :
    birmanSchwingerOp ν q z u =
      ∑' k : ℤ,
        ((∫ t in Set.Icc (0 : ℝ) 1,
          q t * u (Set.projIcc 0 1 zero_le_one t) * star (hillModeFun ν k t)) /
            (z - unperturbedEigenvalue ν k)) • hillModeContinuous ν k := by
  classical
  have hop : birmanSchwingerOp ν q z = birmanSchwingerOpAux hq hz := by
    unfold birmanSchwingerOp; simp [hq, hz]
  rw [hop]; rfl

/-- Pointwise evaluation of `birmanSchwingerOp ν q z u` at $x \in [0, 1]$. -/
theorem birmanSchwingerOp_apply_apply {ν : ℕ} {q : ℝ → ℂ} {z : ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume)
    (hz : ∀ k : ℤ, z ≠ unperturbedEigenvalue ν k)
    (u : C(Set.Icc (0 : ℝ) 1, ℂ)) (x : Set.Icc (0 : ℝ) 1) :
    birmanSchwingerOp ν q z u x =
      ∑' k : ℤ,
        ((∫ t in Set.Icc (0 : ℝ) 1,
          q t * u (Set.projIcc 0 1 zero_le_one t) * star (hillModeFun ν k t)) /
            (z - unperturbedEigenvalue ν k)) * hillModeFun ν k x := by
  rw [birmanSchwingerOp_apply hq hz u]
  have heval := ((summable_birmanSchwingerOp_term hq hz u).hasSum.mapL
    (ContinuousMap.evalCLM ℂ x)).tsum_eq.symm
  simpa only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, hillModeContinuous_apply,
    smul_eq_mul] using heval

/-- Vanishing of `birmanSchwingerOp` outside its domain conditions. -/
theorem birmanSchwingerOp_eq_zero_of_not {ν : ℕ} {q : ℝ → ℂ} {z : ℂ}
    (h : ¬ (IntegrableOn q (Set.Icc (0 : ℝ) 1) volume ∧ ∀ k : ℤ, z ≠ unperturbedEigenvalue ν k)) :
    birmanSchwingerOp ν q z = 0 := by
  classical
  unfold birmanSchwingerOp
  exact dite_eq_right_iff.mpr fun hc ↦ absurd hc h

@[simp, grind =]
theorem birmanSchwingerOp_zero_potential (ν : ℕ) (z : ℂ) :
    birmanSchwingerOp ν 0 z = 0 := by
  classical
  by_cases hz : ∀ k : ℤ, z ≠ unperturbedEigenvalue ν k
  · ext u x; rw [birmanSchwingerOp_apply_apply (q := (0 : ℝ → ℂ)) integrableOn_zero hz u x]; simp
  · exact birmanSchwingerOp_eq_zero_of_not fun h ↦ hz h.2

/-- Pointwise-supremum mode bound for `birmanSchwingerOp ν q z u`. -/
theorem norm_birmanSchwingerOp_apply_le_sum {ν : ℕ} {q : ℝ → ℂ} {z : ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume)
    (hz : ∀ k : ℤ, z ≠ unperturbedEigenvalue ν k) (u : C(Set.Icc (0 : ℝ) 1, ℂ)) :
    ‖birmanSchwingerOp ν q z u‖ ≤
      ∑' k : ℤ,
        ‖∫ t in Set.Icc (0 : ℝ) 1,
          q t * u (Set.projIcc 0 1 zero_le_one t) * star (hillModeFun ν k t)‖ /
          ‖z - unperturbedEigenvalue ν k‖ := by
  rw [birmanSchwingerOp_apply hq hz u]
  have hnorm_sum : Summable (fun k : ℤ ↦
      ‖(potentialModePairing ν q u k / (z - unperturbedEigenvalue ν k)) •
        hillModeContinuous ν k‖) := by
    convert summable_norm_birmanSchwingerOp_term hq hz u using 2 with k
    rw [norm_smul, norm_hillModeContinuous, mul_one, norm_div]
  refine (norm_tsum_le_tsum_norm hnorm_sum).trans_eq (tsum_congr fun k ↦ ?_)
  rw [norm_smul, norm_hillModeContinuous, mul_one, norm_div]

/-- Operator-norm bound $\|K_{q,z,\nu}\|_{C([0,1]) \to C([0,1])} \le
\|q\|_{L^1([0,1])} \sum_{k \in \mathbb{Z}} |z - \mu_{k,\nu}|^{-1}$. -/
theorem norm_birmanSchwingerOp_le {ν : ℕ} {q : ℝ → ℂ} {z : ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume)
    (hz : ∀ k : ℤ, z ≠ unperturbedEigenvalue ν k) :
    ‖birmanSchwingerOp ν q z‖ ≤
      (∫ t in Set.Icc (0 : ℝ) 1, ‖q t‖) * ∑' k : ℤ, 1 / ‖z - unperturbedEigenvalue ν k‖ := by
  classical
  have hop : birmanSchwingerOp ν q z = birmanSchwingerOpAux hq hz := by
    unfold birmanSchwingerOp; simp [hq, hz]
  have hq_nn : 0 ≤ ∫ t in Icc (0 : ℝ) 1, ‖q t‖ := integral_nonneg fun _ ↦ norm_nonneg _
  have hs_nn : 0 ≤ ∑' k : ℤ, 1 / ‖z - unperturbedEigenvalue ν k‖ :=
    tsum_nonneg fun _ ↦ by positivity
  rw [hop]; exact LinearMap.mkContinuous_norm_le _ (mul_nonneg hq_nn hs_nn) _

/-- Mode inner-product formula for `continuousToHillSpace (birmanSchwingerOp ν q z u)`. -/
theorem inner_hillMode_continuousToHillSpace_birmanSchwingerOp {ν : ℕ} {q : ℝ → ℂ} {z : ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume)
    (hz : ∀ k : ℤ, z ≠ unperturbedEigenvalue ν k)
    (u : C(Set.Icc (0 : ℝ) 1, ℂ)) (k : ℤ) :
    ⟪hillMode ν k, continuousToHillSpace (birmanSchwingerOp ν q z u)⟫_ℂ =
      (∫ t in Set.Icc (0 : ℝ) 1,
        q t * u (Set.projIcc 0 1 zero_le_one t) * star (hillModeFun ν k t)) /
        (z - unperturbedEigenvalue ν k) := by
  rw [birmanSchwingerOp_apply hq hz u]
  let L : C(Set.Icc (0 : ℝ) 1, ℂ) →L[ℂ] ℂ := (innerSL ℂ (hillMode ν k)).comp continuousToHillSpace
  have hmap := ((summable_birmanSchwingerOp_term hq hz u).hasSum.mapL L).tsum_eq.symm
  change L (∑' m : ℤ, (potentialModePairing ν q u m / (z - unperturbedEigenvalue ν m)) •
    hillModeContinuous ν m) = potentialModePairing ν q u k / (z - unperturbedEigenvalue ν k)
  rw [hmap]
  have hterm : ∀ m : ℤ,
      L ((potentialModePairing ν q u m / (z - unperturbedEigenvalue ν m)) •
          hillModeContinuous ν m) =
        if k = m then potentialModePairing ν q u m / (z - unperturbedEigenvalue ν m) else 0 :=
    fun m ↦ by simp [L, inner_hillMode_self_ite]
  simp_rw [hterm]; simp

/-! ### Perturbed Neumann resolvent, continuous representative, and $L^2 \to L^2$ difference -/

private lemma inverse_one_sub_eq_add_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {K : E →L[ℂ] E} (hK : ‖K‖ < 1) (v : E) :
    Ring.inverse (1 - K) v = v + K (Ring.inverse (1 - K) v) := by
  have h1 := congrArg (fun S : E →L[ℂ] E ↦ S v)
    (Ring.mul_inverse_cancel (1 - K) (isUnit_one_sub_of_norm_lt_one hK))
  simp only [mul_apply_eq_comp, sub_apply, one_apply_eq_self] at h1
  exact eq_add_of_sub_eq h1

private lemma inverse_one_sub_apply_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {K : E →L[ℂ] E} (hK : ‖K‖ < 1) (v : E) :
    Ring.inverse (1 - K) (v - K v) = v := by
  have h1 := congrArg (fun S : E →L[ℂ] E ↦ S v)
    (Ring.inverse_mul_cancel (1 - K) (isUnit_one_sub_of_norm_lt_one hK))
  simpa only [mul_apply_eq_comp, sub_apply, one_apply_eq_self] using h1

private lemma inverse_one_sub_sub_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {K : E →L[ℂ] E} (hK : ‖K‖ < 1) (v : E) :
    Ring.inverse (1 - K) v - v = Ring.inverse (1 - K) (K v) := by
  have hv : K v = v - (v - K v) := by abel
  rw [hv, ContinuousLinearMap.map_sub, inverse_one_sub_apply_sub hK v]

private lemma norm_inverse_one_sub_apply_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {K : E →L[ℂ] E} (hK : ‖K‖ < 1) (v : E) :
    ‖Ring.inverse (1 - K) v‖ ≤ (1 - ‖K‖)⁻¹ * ‖v‖ := by
  set w : E := Ring.inverse (1 - K) v
  have hw : w = v + K w := inverse_one_sub_eq_add_apply hK v
  have hbound : ‖w‖ ≤ ‖v‖ + ‖K‖ * ‖w‖ := by
    calc
      ‖w‖ = ‖v + K w‖ := by rw [← hw]
      _ ≤ ‖v‖ + ‖K w‖ := norm_add_le _ _
      _ ≤ ‖v‖ + ‖K‖ * ‖w‖ := by gcongr; exact K.le_opNorm w
  rw [le_inv_mul_iff₀ (sub_pos.mpr hK)]; linarith

/-- Perturbed Birman–Schwinger Neumann resolvent theorem: when $q \in L^1([0, 1])$,
$z \neq \mu_{k,\nu}$ for all $k \in \mathbb{Z}$, and $\|K_{q,z,\nu}\| < 1$, the operator
$\iota \circ (I - K_{q,z,\nu})^{-1} \circ R_0(z)$ is the resolvent of
`hillOperator q ((-1) ^ ν)` at $z$. -/
theorem isResolventAt_hillOperator_of_norm_birmanSchwingerOp_lt_one {ν : ℕ} {q : ℝ → ℂ} {z : ℂ}
    (hν : ν = 0 ∨ ν = 1) (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume)
    (hz : ∀ k : ℤ, z ≠ unperturbedEigenvalue ν k) (hK : ‖birmanSchwingerOp ν q z‖ < 1) :
    LinearPMap.IsResolventAt (hillOperator q ((-1 : ℂ) ^ ν)) z
      (continuousToHillSpace.comp
        ((Ring.inverse (1 - birmanSchwingerOp ν q z)).comp
          (unperturbedResolventToContinuous ν z))) := by
  let K := birmanSchwingerOp ν q z
  let R := continuousToHillSpace.comp
    ((Ring.inverse (1 - K)).comp (unperturbedResolventToContinuous ν z))
  have hpair : ∀ y : HillSpace,
      IsHillCaratheodoryPair q ((-1 : ℂ) ^ ν) (R y) (z • R y - y) := fun y ↦ by
    let u₀ := unperturbedResolventToContinuous ν z y
    let u := Ring.inverse (1 - K) u₀
    have hu_eq : u = u₀ + K u := inverse_one_sub_eq_add_apply hK u₀
    refine isHillCaratheodoryPair_continuousToHillSpace_of_forall_inner_eq hν hq u
      (z • continuousToHillSpace u - y) fun k ↦ ?_
    have hu_inner : ⟪hillMode ν k, continuousToHillSpace u⟫_ℂ =
        ⟪hillMode ν k, y⟫_ℂ / (z - unperturbedEigenvalue ν k) +
          potentialModePairing ν q u k / (z - unperturbedEigenvalue ν k) := by
      conv_lhs => rw [hu_eq]
      rw [ContinuousLinearMap.map_add, inner_add_right,
        inner_hillMode_continuousToHillSpace_unperturbedResolventToContinuous hz y k,
        inner_hillMode_continuousToHillSpace_birmanSchwingerOp hq hz u k]
    rw [inner_sub_right, inner_smul_right]
    have hsub_ne : z - unperturbedEigenvalue ν k ≠ 0 := sub_ne_zero.mpr (hz k)
    have hmul := congrArg (fun w : ℂ ↦ (z - unperturbedEigenvalue ν k) * w) hu_inner
    rw [mul_add, mul_div_cancel₀ _ hsub_ne, mul_div_cancel₀ _ hsub_ne] at hmul
    exact (by linear_combination hmul)
  have hdom : ∀ y : HillSpace, R y ∈ (hillOperator q ((-1 : ℂ) ^ ν)).domain :=
    fun y ↦ mem_hillOperator_domain_iff.mpr ⟨_, hpair y⟩
  refine ⟨hdom, fun y ↦ ?_, fun f ↦ ?_⟩
  · rw [(hillOperator_apply_iff ⟨R y, hdom y⟩ _).mpr (hpair y), sub_sub_cancel]
  · let h : HillSpace := z • (f : HillSpace) - hillOperator q ((-1 : ℂ) ^ ν) f
    let y_c : C(Set.Icc (0 : ℝ) 1, ℂ) := ⟨fun x ↦ hillRep f x, (continuousOn_hillRep f).domRestrict⟩
    have hyc_L2 : continuousToHillSpace y_c = (f : HillSpace) := by
      refine Lp.ext ?_
      filter_upwards [coeFn_continuousToHillSpace y_c, coeFn_eq_hillRep f,
        ae_restrict_mem measurableSet_Icc] with x h₁ h₂ hx
      rw [h₁, h₂, Set.projIcc_of_mem zero_le_one hx]; rfl
    have hyc_fixed : y_c - K y_c = unperturbedResolventToContinuous ν z h := by
      refine continuousToHillSpace_injective
        (hillSpace_eq_of_forall_inner_hillMode_eq (ν := ν) fun k ↦ ?_)
      rw [ContinuousLinearMap.map_sub, inner_sub_right,
        inner_hillMode_continuousToHillSpace_birmanSchwingerOp hq hz y_c k,
        inner_hillMode_continuousToHillSpace_unperturbedResolventToContinuous hz h k, hyc_L2]
      have hibp := inner_hillMode_hillOperator_apply ν hq f k
      have hint_eq : potentialModePairing ν q y_c k = ∫ x in Icc (0 : ℝ) 1,
          q x * hillRep f x *
            Complex.exp (-Complex.I * ((2 * k + (ν : ℤ) : ℤ) : ℂ) * Real.pi * x) :=
        setIntegral_congr_fun measurableSet_Icc fun x hx ↦ by
          rw [Set.projIcc_of_mem zero_le_one hx, star_hillModeFun]; rfl
      have hh_inner : ⟪hillMode ν k, h⟫_ℂ =
          (z - unperturbedEigenvalue ν k) * ⟪hillMode ν k, (f : HillSpace)⟫_ℂ -
            potentialModePairing ν q y_c k := by
        dsimp only [h]
        rw [inner_sub_right, inner_smul_right, hibp, ← unperturbedEigenvalue_def, ← hint_eq]; ring
      change ⟪hillMode ν k, (f : HillSpace)⟫_ℂ -
        potentialModePairing ν q y_c k / (z - unperturbedEigenvalue ν k) = _
      rw [hh_inner]
      have hsub_ne : z - unperturbedEigenvalue ν k ≠ 0 := sub_ne_zero.mpr (hz k)
      field_simp [hsub_ne]
    change continuousToHillSpace (Ring.inverse (1 - K) (unperturbedResolventToContinuous ν z h)) = _
    rw [← hyc_fixed, inverse_one_sub_apply_sub hK y_c, hyc_L2]

/-- Membership of $z$ in the resolvent set of `hillOperator q ((-1) ^ ν)` when
$\|K_{q,z,\nu}\| < 1$. -/
theorem mem_resolventSet_hillOperator_of_norm_birmanSchwingerOp_lt_one {ν : ℕ} {q : ℝ → ℂ} {z : ℂ}
    (hν : ν = 0 ∨ ν = 1) (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume)
    (hz : ∀ k : ℤ, z ≠ unperturbedEigenvalue ν k) (hK : ‖birmanSchwingerOp ν q z‖ < 1) :
    z ∈ (hillOperator q ((-1 : ℂ) ^ ν)).resolventSet :=
  (isResolventAt_hillOperator_of_norm_birmanSchwingerOp_lt_one hν hq hz hK).mem_resolventSet

/-- Closed-form Birman–Schwinger factorization of `(hillOperator q ((-1) ^ ν)).resolvent z`. -/
theorem resolvent_hillOperator_eq_of_norm_birmanSchwingerOp_lt_one {ν : ℕ} {q : ℝ → ℂ} {z : ℂ}
    (hν : ν = 0 ∨ ν = 1) (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume)
    (hz : ∀ k : ℤ, z ≠ unperturbedEigenvalue ν k) (hK : ‖birmanSchwingerOp ν q z‖ < 1) :
    (hillOperator q ((-1 : ℂ) ^ ν)).resolvent z =
      continuousToHillSpace.comp
        ((Ring.inverse (1 - birmanSchwingerOp ν q z)).comp
          (unperturbedResolventToContinuous ν z)) :=
  LinearPMap.resolvent_eq_of_isResolventAt
    (isResolventAt_hillOperator_of_norm_birmanSchwingerOp_lt_one hν hq hz hK)

/-- Identification of `hillRep` of `(hillOperator q ((-1) ^ ν)).resolvent z g` on $[0, 1]$ with
the continuous Birman–Schwinger Neumann solution. -/
theorem hillRep_resolvent_eq {ν : ℕ} {q : ℝ → ℂ} {z : ℂ}
    (hν : ν = 0 ∨ ν = 1) (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume)
    (hz : ∀ k : ℤ, z ≠ unperturbedEigenvalue ν k) (hK : ‖birmanSchwingerOp ν q z‖ < 1)
    (g : HillSpace) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    hillRep ⟨(hillOperator q ((-1 : ℂ) ^ ν)).resolvent z g,
      LinearPMap.resolvent_mem_domain
        (mem_resolventSet_hillOperator_of_norm_birmanSchwingerOp_lt_one hν hq hz hK) g⟩ x =
      Ring.inverse (1 - birmanSchwingerOp ν q z)
        (unperturbedResolventToContinuous ν z g) ⟨x, hx⟩ := by
  let f : (hillOperator q ((-1 : ℂ) ^ ν)).domain :=
    ⟨(hillOperator q ((-1 : ℂ) ^ ν)).resolvent z g,
      LinearPMap.resolvent_mem_domain
        (mem_resolventSet_hillOperator_of_norm_birmanSchwingerOp_lt_one hν hq hz hK) g⟩
  let u_c := Ring.inverse (1 - birmanSchwingerOp ν q z) (unperturbedResolventToContinuous ν z g)
  have hf_eq : (f : HillSpace) = continuousToHillSpace u_c := by
    change (hillOperator q ((-1 : ℂ) ^ ν)).resolvent z g = continuousToHillSpace u_c
    rw [resolvent_hillOperator_eq_of_norm_birmanSchwingerOp_lt_one hν hq hz hK]; rfl
  have hae : hillRep f =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      fun t : ℝ ↦ u_c (Set.projIcc 0 1 zero_le_one t) := by
    filter_upwards [coeFn_eq_hillRep f, coeFn_continuousToHillSpace u_c] with t ht₁ ht₂
    rw [← ht₁, hf_eq, ht₂]
  have heq := Measure.eqOn_Icc_of_ae_eq volume zero_ne_one hae (continuousOn_hillRep f)
    (u_c.continuous.comp continuous_projIcc).continuousOn
  simpa only [Set.projIcc_of_mem zero_le_one hx] using heq hx

/-- Pointwise supremum bound on `hillRep` of `(hillOperator q ((-1) ^ ν)).resolvent z g`. -/
theorem norm_hillRep_resolvent_le {ν : ℕ} {q : ℝ → ℂ} {z : ℂ}
    (hν : ν = 0 ∨ ν = 1) (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume)
    (hz : ∀ k : ℤ, z ≠ unperturbedEigenvalue ν k) (hK : ‖birmanSchwingerOp ν q z‖ < 1)
    (g : HillSpace) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ‖hillRep ⟨(hillOperator q ((-1 : ℂ) ^ ν)).resolvent z g,
      LinearPMap.resolvent_mem_domain
        (mem_resolventSet_hillOperator_of_norm_birmanSchwingerOp_lt_one hν hq hz hK) g⟩ x‖ ≤
      (1 - ‖birmanSchwingerOp ν q z‖)⁻¹ * ‖unperturbedResolventToContinuous ν z g‖ := by
  rw [hillRep_resolvent_eq hν hq hz hK g hx]
  exact ((Ring.inverse (1 - birmanSchwingerOp ν q z)
    (unperturbedResolventToContinuous ν z g)).norm_coe_le_norm ⟨x, hx⟩).trans
      (norm_inverse_one_sub_apply_le hK _)

/-- Pointwise bound on the difference between `hillRep` of the perturbed resolvent and
`unperturbedResolventToContinuous ν z g` on $[0, 1]$. -/
theorem norm_hillRep_resolvent_sub_unperturbed_le {ν : ℕ} {q : ℝ → ℂ} {z : ℂ}
    (hν : ν = 0 ∨ ν = 1) (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume)
    (hz : ∀ k : ℤ, z ≠ unperturbedEigenvalue ν k) (hK : ‖birmanSchwingerOp ν q z‖ < 1)
    (g : HillSpace) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ‖hillRep ⟨(hillOperator q ((-1 : ℂ) ^ ν)).resolvent z g,
        LinearPMap.resolvent_mem_domain
          (mem_resolventSet_hillOperator_of_norm_birmanSchwingerOp_lt_one hν hq hz hK) g⟩ x -
      unperturbedResolventToContinuous ν z g ⟨x, hx⟩‖ ≤
      (1 - ‖birmanSchwingerOp ν q z‖)⁻¹ *
        ‖birmanSchwingerOp ν q z (unperturbedResolventToContinuous ν z g)‖ := by
  rw [hillRep_resolvent_eq hν hq hz hK g hx]
  let u₀ := unperturbedResolventToContinuous ν z g
  let K := birmanSchwingerOp ν q z
  have hsub : Ring.inverse (1 - K) u₀ ⟨x, hx⟩ - u₀ ⟨x, hx⟩ =
      (Ring.inverse (1 - K) u₀ - u₀) ⟨x, hx⟩ := rfl
  rw [hsub, inverse_one_sub_sub_self hK u₀]
  exact ((Ring.inverse (1 - K) (K u₀)).norm_coe_le_norm ⟨x, hx⟩).trans
    (norm_inverse_one_sub_apply_le hK (K u₀))

/-- Operator-norm bound on the $L^2([0, 1]) \to L^2([0, 1])$ resolvent difference:
$\|R_q(z) - R_0(z)\|_{L^2 \to L^2} \le (1 - \|K_{q,z,\nu}\|)^{-1} \|q\|_{L^1}
\sum_{k \in \mathbb{Z}} |z - \mu_{k,\nu}|^{-2}$. -/
theorem norm_resolvent_hillOperator_sub_zero_le {ν : ℕ} {q : ℝ → ℂ} {z : ℂ}
    (hν : ν = 0 ∨ ν = 1) (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume)
    (hz : ∀ k : ℤ, z ≠ unperturbedEigenvalue ν k) (hK : ‖birmanSchwingerOp ν q z‖ < 1) :
    ‖(hillOperator q ((-1 : ℂ) ^ ν)).resolvent z -
      (hillOperator 0 ((-1 : ℂ) ^ ν)).resolvent z‖ ≤
      (1 - ‖birmanSchwingerOp ν q z‖)⁻¹ * (∫ t in Set.Icc (0 : ℝ) 1, ‖q t‖) *
        (∑' k : ℤ, 1 / ‖z - unperturbedEigenvalue ν k‖ ^ 2) := by
  let K := birmanSchwingerOp ν q z
  set Q₁ : ℝ := ∫ t in Icc (0 : ℝ) 1, ‖q t‖
  set S₂ : ℝ := ∑' k : ℤ, 1 / ‖z - unperturbedEigenvalue ν k‖ ^ 2
  have hQ₁_nn : 0 ≤ Q₁ := integral_nonneg fun _ ↦ norm_nonneg _
  have hsq_sum := summable_inv_norm_sub_unperturbedEigenvalue_sq hz
  have hS₂_nn : 0 ≤ S₂ := tsum_nonneg fun _ ↦ by positivity
  have hinv_pos : 0 < (1 - ‖K‖)⁻¹ := inv_pos.mpr (sub_pos.mpr hK)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g ↦ ?_
  rw [sub_apply, resolvent_hillOperator_eq_of_norm_birmanSchwingerOp_lt_one hν hq hz hK,
    resolvent_hillOperator_zero_eq hν hz]
  let u₀ := unperturbedResolventToContinuous ν z g
  let u := Ring.inverse (1 - K) u₀
  have hu_eq : u = u₀ + K u := inverse_one_sub_eq_add_apply hK u₀
  have hu_diff : u - u₀ = K u := by conv_lhs => rw [hu_eq]; exact add_sub_cancel_left u₀ (K u)
  simp only [ContinuousLinearMap.comp_apply]
  change ‖continuousToHillSpace u - continuousToHillSpace u₀‖ ≤ _
  rw [← ContinuousLinearMap.map_sub, hu_diff]
  have hKu_sq : ‖continuousToHillSpace (K u)‖ ^ 2 ≤ (Q₁ * ‖u‖) ^ 2 * S₂ := by
    rw [← (hasSum_sq_inner_hillMode ν (continuousToHillSpace (K u))).tsum_eq]
    have hterm_le : ∀ k : ℤ,
        ‖⟪hillMode ν k, continuousToHillSpace (K u)⟫_ℂ‖ ^ 2 ≤
          (Q₁ * ‖u‖) ^ 2 * (1 / ‖z - unperturbedEigenvalue ν k‖ ^ 2) := fun k ↦ by
      rw [inner_hillMode_continuousToHillSpace_birmanSchwingerOp hq hz u k, norm_div]
      have hdiv_le : ‖potentialModePairing ν q u k‖ / ‖z - unperturbedEigenvalue ν k‖ ≤
          (Q₁ * ‖u‖) / ‖z - unperturbedEigenvalue ν k‖ := by
        gcongr; exact norm_potentialModePairing_le hq u ν k
      exact (pow_le_pow_left₀ (by positivity) hdiv_le 2).trans_eq (by ring)
    simpa only [tsum_mul_left] using Summable.tsum_le_tsum hterm_le
      (hasSum_sq_inner_hillMode ν (continuousToHillSpace (K u))).summable
      (hsq_sum.mul_left ((Q₁ * ‖u‖) ^ 2))
  have hKu_norm : ‖continuousToHillSpace (K u)‖ ≤ Q₁ * ‖u‖ * Real.sqrt S₂ := by
    have hsqrt := Real.sqrt_le_sqrt hKu_sq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by positivity)] at hsqrt
  have hu₀_norm : ‖u₀‖ ≤ Real.sqrt S₂ * ‖g‖ :=
    (unperturbedResolventToContinuous ν z).le_opNorm g |>.trans
      (mul_le_mul_of_nonneg_right (norm_unperturbedResolventToContinuous_le hz) (norm_nonneg g))
  have hu_norm : ‖u‖ ≤ (1 - ‖K‖)⁻¹ * (Real.sqrt S₂ * ‖g‖) :=
    (norm_inverse_one_sub_apply_le hK u₀).trans (mul_le_mul_of_nonneg_left hu₀_norm hinv_pos.le)
  calc
    ‖continuousToHillSpace (K u)‖ ≤ Q₁ * ‖u‖ * Real.sqrt S₂ := hKu_norm
    _ ≤ Q₁ * ((1 - ‖K‖)⁻¹ * (Real.sqrt S₂ * ‖g‖)) * Real.sqrt S₂ := by gcongr
    _ = (1 - ‖K‖)⁻¹ * Q₁ * (Real.sqrt S₂ * Real.sqrt S₂) * ‖g‖ := by ring
    _ = (1 - ‖K‖)⁻¹ * Q₁ * S₂ * ‖g‖ := by rw [Real.mul_self_sqrt hS₂_nn]

/-! ### Global resolvent nonemptiness, closedness, and compact resolvent -/

private lemma neg_real_ne_unperturbedEigenvalue (ν : ℕ) {R : ℝ} (hR : 0 < R) (k : ℤ) :
    (-(R : ℂ)) ≠ unperturbedEigenvalue ν k := by
  intro heq
  have hre := congrArg Complex.re heq
  simp only [Complex.neg_re, Complex.ofReal_re, re_unperturbedEigenvalue] at hre
  nlinarith [sq_nonneg ((2 * k + (ν : ℤ) : ℝ) * Real.pi)]

private lemma norm_neg_real_sub_unperturbedEigenvalue (ν : ℕ) {R : ℝ} (hR : 0 < R) (k : ℤ) :
    ‖(-(R : ℂ)) - unperturbedEigenvalue ν k‖ =
      R + ((2 * k + (ν : ℤ) : ℝ) * Real.pi) ^ 2 := by
  have heq : (-(R : ℂ)) - unperturbedEigenvalue ν k =
      -(((R + ((2 * k + (ν : ℤ) : ℝ) * Real.pi) ^ 2 : ℝ) : ℂ)) := by
    rw [unperturbedEigenvalue_eq_ofReal]; push_cast; ring
  rw [heq, norm_neg, Complex.norm_of_nonneg (by positivity)]

private lemma exists_neg_real_norm_birmanSchwingerOp_lt_one (ν : ℕ) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Icc (0 : ℝ) 1) volume) :
    ∃ R > (0 : ℝ),
      (∀ k : ℤ, (-(R : ℂ)) ≠ unperturbedEigenvalue ν k) ∧
        ‖birmanSchwingerOp ν q (-(R : ℂ))‖ < 1 := by
  have hz1 : ∀ k : ℤ, (-(1 : ℂ)) ≠ unperturbedEigenvalue ν k := by
    simpa using neg_real_ne_unperturbedEigenvalue ν zero_lt_one
  have hdom_sum : Summable (fun k : ℤ ↦ 1 / (1 + ((2 * k + (ν : ℤ) : ℝ) * Real.pi) ^ 2)) := by
    convert summable_inv_norm_sub_unperturbedEigenvalue hz1 using 2 with k
    simpa using (norm_neg_real_sub_unperturbedEigenvalue ν zero_lt_one k).symm
  have hpt : ∀ k : ℤ,
      Tendsto (fun R : ℝ ↦ 1 / (R + ((2 * k + (ν : ℤ) : ℝ) * Real.pi) ^ 2)) atTop (𝓝 (0 : ℝ)) :=
    fun _ ↦ by
      simp_rw [one_div]
      exact tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add tendsto_const_nhds)
  have hdom_ev : ∀ᶠ R : ℝ in atTop, ∀ k : ℤ,
      ‖1 / (R + ((2 * k + (ν : ℤ) : ℝ) * Real.pi) ^ 2)‖ ≤
        1 / (1 + ((2 * k + (ν : ℤ) : ℝ) * Real.pi) ^ 2) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR k
    have hpos1 : 0 < 1 + ((2 * k + (ν : ℤ) : ℝ) * Real.pi) ^ 2 := by positivity
    have hposR : 0 < R + ((2 * k + (ν : ℤ) : ℝ) * Real.pi) ^ 2 := by positivity
    rw [Real.norm_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le hpos1 (by linarith)
  have htend_sum : Tendsto
      (fun R : ℝ ↦ ∑' k : ℤ, 1 / (R + ((2 * k + (ν : ℤ) : ℝ) * Real.pi) ^ 2))
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence hdom_sum hpt hdom_ev
  have htend_prod : Tendsto
      (fun R : ℝ ↦ (∫ t in Icc (0 : ℝ) 1, ‖q t‖) *
        ∑' k : ℤ, 1 / (R + ((2 * k + (ν : ℤ) : ℝ) * Real.pi) ^ 2)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using htend_sum.const_mul (∫ t in Icc (0 : ℝ) 1, ‖q t‖)
  obtain ⟨R, hR_pos, hR_lt⟩ := ((Filter.eventually_gt_atTop (0 : ℝ)).and
    (htend_prod.eventually (gt_mem_nhds zero_lt_one))).exists
  have hzR := neg_real_ne_unperturbedEigenvalue ν hR_pos
  refine ⟨R, hR_pos, hzR, (norm_birmanSchwingerOp_le hq hzR).trans_lt ?_⟩
  simpa only [norm_neg_real_sub_unperturbedEigenvalue ν hR_pos] using hR_lt

/-- For every integrable potential $q \in L^1([0, 1]; \mathbb{C})$ and $\nu \in \{0, 1\}$, there
exists $R > 0$ such that $-R$ belongs to the resolvent set of `hillOperator q ((-1) ^ ν)`. -/
theorem exists_neg_real_mem_resolventSet_hillOperator {ν : ℕ} {q : ℝ → ℂ}
    (hν : ν = 0 ∨ ν = 1) (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) :
    ∃ R > (0 : ℝ), (-R : ℂ) ∈ (hillOperator q ((-1 : ℂ) ^ ν)).resolventSet := by
  obtain ⟨R, hR_pos, hzR, hKR⟩ := exists_neg_real_norm_birmanSchwingerOp_lt_one ν hq
  exact ⟨R, hR_pos, mem_resolventSet_hillOperator_of_norm_birmanSchwingerOp_lt_one hν hq hzR hKR⟩

/-- Closedness of `hillOperator q ((-1) ^ ν)` for $\nu \in \{0, 1\}$ and $q \in L^1([0, 1])$. -/
theorem isClosed_hillOperator {ν : ℕ} {q : ℝ → ℂ}
    (hν : ν = 0 ∨ ν = 1) (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) :
    (hillOperator q ((-1 : ℂ) ^ ν)).IsClosed := by
  obtain ⟨R, _, hR⟩ := exists_neg_real_mem_resolventSet_hillOperator hν hq
  exact LinearPMap.isClosed_of_mem_resolventSet hR

/-- Closedness of `periodicHillOperator q` for $q \in L^1([0, 1]; \mathbb{C})$. -/
theorem isClosed_periodicHillOperator {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) :
    (periodicHillOperator q).IsClosed := by
  rw [periodicHillOperator_def]; simpa only [pow_zero] using isClosed_hillOperator (Or.inl rfl) hq

/-- Closedness of `antiperiodicHillOperator q` for $q \in L^1([0, 1]; \mathbb{C})$. -/
theorem isClosed_antiperiodicHillOperator {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) :
    (antiperiodicHillOperator q).IsClosed := by
  rw [antiperiodicHillOperator_def]
  simpa only [pow_one] using isClosed_hillOperator (Or.inr rfl) hq

/-- Compactness of the resolvent of `hillOperator q ((-1) ^ ν)` for $\nu \in \{0, 1\}$ and
$q \in L^1([0, 1]; \mathbb{C})$. -/
theorem hasCompactResolvent_hillOperator {ν : ℕ} {q : ℝ → ℂ}
    (hν : ν = 0 ∨ ν = 1) (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) :
    (hillOperator q ((-1 : ℂ) ^ ν)).HasCompactResolvent := by
  obtain ⟨R, _, hzR, hKR⟩ := exists_neg_real_norm_birmanSchwingerOp_lt_one ν hq
  refine LinearPMap.HasCompactResolvent.of_isCompactOperator_resolvent
    (mem_resolventSet_hillOperator_of_norm_birmanSchwingerOp_lt_one hν hq hzR hKR) ?_
  rw [resolvent_hillOperator_eq_of_norm_birmanSchwingerOp_lt_one hν hq hzR hKR,
    ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp]
  exact ((isCompactOperator_unperturbedResolventToContinuous ν (-(R : ℂ))).clm_comp
    (Ring.inverse (1 - birmanSchwingerOp ν q (-(R : ℂ))))).clm_comp continuousToHillSpace

/-- Compactness of the resolvent of `periodicHillOperator q` for $q \in L^1([0, 1])$. -/
theorem hasCompactResolvent_periodicHillOperator {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) :
    (periodicHillOperator q).HasCompactResolvent := by
  rw [periodicHillOperator_def]
  simpa only [pow_zero] using hasCompactResolvent_hillOperator (Or.inl rfl) hq

/-- Compactness of the resolvent of `antiperiodicHillOperator q` for $q \in L^1([0, 1])$. -/
theorem hasCompactResolvent_antiperiodicHillOperator {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) :
    (antiperiodicHillOperator q).HasCompactResolvent := by
  rw [antiperiodicHillOperator_def]
  simpa only [pow_one] using hasCompactResolvent_hillOperator (Or.inr rfl) hq

end Papers.arxiv_1407_0216.SturmLiouville

end
