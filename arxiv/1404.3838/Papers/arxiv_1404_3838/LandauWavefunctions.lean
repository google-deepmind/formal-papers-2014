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
import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.HilbertBasis
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.ZPow
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# General Landau Level Wavefunctions (`arXiv:1404.3838v1`, Section 2)

This module proves the general-`(n, m)` polar-coordinate wavefunction properties for the
symmetric-gauge Landau eigenstates `landauWavefunction ħ M ω n m r φ` (`⟨r, φ | n, m⟩`, Eq. 8) on
the full domain `n : ℕ`, `m : ℤ` with `-(n : ℤ) ≤ m`:
* Polar `L²` orthonormality across all `n, n' : ℕ` and `m, m' : ℤ` with `-(n : ℤ) ≤ m`,
  `-(n' : ℤ) ≤ m'` (Eq. 7).
* General Landau Hamiltonian eigenvalue identity `H ⟨r, φ | n, m⟩ = Eₙ ⟨r, φ | n, m⟩` (Eq. 1).
* Polar differential ladder actions `a |n + 1, m⟩ = √(n + 1) |n, m + 1⟩`,
  `a† |n, m + 1⟩ = √(n + 1) |n + 1, m⟩`, `b |n, m + 1⟩ = √(n + m + 1) |n, m⟩`,
  `b |n, -n⟩ = 0`, and `b† |n, m⟩ = √(n + m + 1) |n, m + 1⟩` (Eqs. 5a, 5b, 6a, 6b).
-/

namespace Papers.arxiv_1404_3838

open scoped ComplexConjugate Nat
open MeasureTheory ProbabilityTheory

noncomputable section

section Helpers

private lemma integral_Ioo_cexp_int_mul_I (k : ℤ) (hk : k ≠ 0) :
    ∫ psi in Set.Ioo (0 : ℝ) (2 * Real.pi),
      Complex.exp ((k : ℂ) * Complex.I * (psi : ℂ)) = 0 := by
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    show (fun psi : ℝ ↦ Complex.exp ((k : ℂ) * Complex.I * (psi : ℂ))) =
      fun psi : ℝ ↦ Complex.exp (((k : ℂ) * Complex.I) * (psi : ℂ)) from by ext; ring,
    integral_exp_mul_complex (mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero),
    Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    show Complex.exp ((k : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 by
      rw [show (k : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) =
        (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I k, sub_self, zero_div]

private lemma ring_choose_nat_add_eq (n m : ℕ) :
    Ring.choose ((n : ℝ) + (m + 1 : ℝ) - 1) n = (((n + m)! : ℝ) / ((n ! : ℝ) * (m ! : ℝ))) := by
  have h1 : (n : ℝ) + (m + 1 : ℝ) - 1 = ((n + m : ℕ) : ℝ) := by push_cast; ring
  have hne : ((n ! * (n + m - n)! : ℕ) : ℝ) ≠ 0 := by
    rw [Nat.add_sub_cancel_left]
    exact Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero m))
  rw [h1, Ring.choose_natCast, Nat.choose_eq_factorial_div_factorial (Nat.le_add_right n m),
    Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial (Nat.le_add_right n m)) hne,
    Nat.add_sub_cancel_left]
  push_cast; ring

private noncomputable def radNorm (α : ℝ) (n m : ℕ) : ℝ :=
  Real.sqrt ((n ! : ℝ) / (Real.pi * ((n + m)! : ℝ)) * α ^ (m + 1))

private noncomputable def radialWavefn (ħ M ω : ℝ) (n m : ℕ) (r : ℝ) : ℝ :=
  let α : ℝ := M * ω / (2 * ħ)
  radNorm α n m * r ^ m * Real.exp (-M * ω / (4 * ħ) * r ^ 2) *
    (Polynomial.genLaguerre ℝ (m : ℝ) n).eval (α * r ^ 2)

private noncomputable def radNormZ (α : ℝ) (n : ℕ) (m : ℤ) : ℝ :=
  Real.sqrt ((n ! : ℝ) / (Real.pi * ((Int.toNat (n + m))! : ℝ)) * α ^ (m + 1))

private noncomputable def radialWavefnZ (ħ M ω : ℝ) (n : ℕ) (m : ℤ) (r : ℝ) : ℝ :=
  let α : ℝ := M * ω / (2 * ħ)
  radNormZ α n m * r ^ m * Real.exp (-M * ω / (4 * ħ) * r ^ 2) *
    (Polynomial.genLaguerre ℝ (m : ℝ) n).eval (α * r ^ 2)

private lemma landauWavefunction_eq_radialWavefnZ_fn (ħ M ω : ℝ) (n : ℕ) (m : ℤ) :
    landauWavefunction ħ M ω n m = fun (r psi : ℝ) ↦
      ((radialWavefnZ ħ M ω n m r : ℝ) : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (psi : ℂ)) := by
  ext r psi; rw [landauWavefunction_def]; rfl

private lemma radNormZ_natCast (α : ℝ) (n k : ℕ) :
    radNormZ α n (k : ℤ) = radNorm α n k := by
  dsimp [radNormZ, radNorm]
  rw [show (n : ℤ) + (k : ℤ) = ((n + k : ℕ) : ℤ) by norm_cast, Int.toNat_natCast,
    show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by norm_cast, zpow_natCast]

private lemma radialWavefnZ_natCast (ħ M ω : ℝ) (n k : ℕ) (r : ℝ) :
    radialWavefnZ ħ M ω n (k : ℤ) r = radialWavefn ħ M ω n k r := by
  dsimp [radialWavefnZ, radialWavefn]
  rw [radNormZ_natCast, zpow_natCast, Int.cast_natCast]

private lemma genLaguerre_neg_natCast (k n : ℕ) (hk : k ≤ n) :
    Polynomial.genLaguerre ℝ (-(k : ℝ)) n =
      Polynomial.C ((-1 : ℝ) ^ k * (((n - k)! : ℝ) / (n ! : ℝ))) * Polynomial.X ^ k *
        Polynomial.genLaguerre ℝ (k : ℝ) (n - k) := by
  ext j
  rw [Polynomial.coeff_genLaguerre, mul_assoc, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow_mul']
  by_cases hj_lt : j < k
  · have hjk : ¬ k ≤ j := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjk), mul_zero]
    by_cases hjn : j ≤ n
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hjn h)]
      have hsub : -(k : ℝ) + (n : ℝ) = ((n - k : ℕ) : ℝ) := by
        have : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hk
        linarith
      rw [hsub, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega : n - k < n - j)]
      simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjn)]
  · have hkj : k ≤ j := by omega
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hkj h), Polynomial.coeff_genLaguerre]
    by_cases hjn : j ≤ n
    · have hjk_le : j - k ≤ n - k := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hjn h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hjk_le h)]
      have hsub1 : -(k : ℝ) + (n : ℝ) = ((n - k : ℕ) : ℝ) := by
        have : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hk
        linarith
      have hsub2 : (k : ℝ) + ((n - k : ℕ) : ℝ) = (n : ℝ) := by
        have : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hk
        linarith
      rw [hsub1, hsub2, Ring.choose_natCast, Ring.choose_natCast]
      have hnk_sub : n - j ≤ n - k := by omega
      have hch1 : ((n - k).choose (n - j) : ℝ) =
          ((n - k)! : ℝ) / (((n - j)! * (n - k - (n - j))! : ℕ) : ℝ) := by
        rw [Nat.choose_eq_factorial_div_factorial hnk_sub,
          Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial hnk_sub)
            (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero
              (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)))]
      have hn_sub : (n - k) - (j - k) ≤ n := by omega
      have hch2 : (n.choose ((n - k) - (j - k)) : ℝ) =
          (n ! : ℝ) / ((((n - k) - (j - k))! * (n - ((n - k) - (j - k)))! : ℕ) : ℝ) := by
        rw [Nat.choose_eq_factorial_div_factorial hn_sub,
          Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial hn_sub)
            (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero
              (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)))]
      rw [hch1, hch2, show n - k - (n - j) = j - k by omega,
        show (n - k) - (j - k) = n - j by omega,
        show n - (n - j) = j by omega]
      have hpow : (-1 : ℝ) ^ j = (-1 : ℝ) ^ k * (-1 : ℝ) ^ (j - k) := by
        rw [← pow_add, show k + (j - k) = j by omega]
      rw [hpow]
      push_cast
      have hfn : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hfj : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have hfjk : ((j - k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j - k))
      have hfnj : ((n - j)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
      field_simp [hfn, hfj, hfjk, hfnj]
    · have hjk_gt : ¬ j - k ≤ n - k := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjn),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hjk_gt)]
      simp

private lemma radialWavefnZ_neg_natCast {ħ M ω r : ℝ} (hħ : 0 < ħ) (hM : 0 < M) (hω : 0 < ω)
    (hr : 0 < r) {k n : ℕ} (hk : k ≤ n) :
    radialWavefnZ ħ M ω n (-(k : ℤ)) r = (-1 : ℝ) ^ k * radialWavefn ħ M ω (n - k) k r := by
  set α : ℝ := M * ω / (2 * ħ)
  have hα : 0 < α := by dsimp [α]; positivity
  dsimp only [radialWavefnZ, radialWavefn]
  have hev := congrArg (Polynomial.eval (α * r ^ 2)) (genLaguerre_neg_natCast k n hk)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X] at hev
  have hα_def : M * ω / (2 * ħ) = α := rfl
  rw [hα_def, Int.cast_neg, Int.cast_natCast, hev]
  have hnorm_id :
      radNormZ α n (-(k : ℤ)) * (((n - k)! : ℝ) / (n ! : ℝ)) * α ^ k =
        radNorm α (n - k) k := by
    dsimp [radNormZ, radNorm]
    have hc : 0 ≤ (((n - k)! : ℝ) / (n ! : ℝ)) * α ^ k := by positivity
    rw [mul_assoc,
      show (((n - k)! : ℝ) / (n ! : ℝ)) * α ^ k =
          Real.sqrt (((((n - k)! : ℝ) / (n ! : ℝ)) * α ^ k) ^ 2) by
        exact (Real.sqrt_sq hc).symm,
      ← Real.sqrt_mul (by positivity)]
    congr 1
    have htonat : Int.toNat ((n : ℤ) + -(k : ℤ)) = n - k := by
      rw [show (n : ℤ) + -(k : ℤ) = ((n - k : ℕ) : ℤ) by omega, Int.toNat_natCast]
    have hadd_n : n - k + k = n := by omega
    rw [htonat, hadd_n]
    have hpow : α ^ (-(k : ℤ) + 1) * (α ^ k) ^ 2 = α ^ (k + 1) := by
      rw [← pow_mul, ← zpow_natCast α (k * 2), ← zpow_natCast α (k + 1), ← zpow_add₀ hα.ne']
      congr 1; omega
    have hfn : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hfnk : ((n - k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    calc (n ! : ℝ) / (Real.pi * ((n - k)! : ℝ)) * α ^ (-(k : ℤ) + 1) *
            (((((n - k)! : ℝ) / (n ! : ℝ)) * α ^ k) ^ 2)
        = (((n ! : ℝ) / (Real.pi * ((n - k)! : ℝ))) * (((n - k)! : ℝ) / (n ! : ℝ)) ^ 2) *
            (α ^ (-(k : ℤ) + 1) * (α ^ k) ^ 2) := by ring
      _ = (((n - k)! : ℝ) / (Real.pi * (n ! : ℝ))) * α ^ (k + 1) := by
            rw [hpow]; field_simp [hfn, hfnk, Real.pi_ne_zero]
  have hr_pow : r ^ (-(k : ℤ)) * (r ^ 2) ^ k = r ^ k := by
    rw [← pow_mul, ← zpow_natCast r (2 * k), ← zpow_natCast r k, ← zpow_add₀ hr.ne']
    congr 1; omega
  calc radNormZ α n (-(k : ℤ)) * r ^ (-(k : ℤ)) * Real.exp (-M * ω / (4 * ħ) * r ^ 2) *
          ((-1 : ℝ) ^ k * (((n - k)! : ℝ) / (n ! : ℝ)) * (α * r ^ 2) ^ k *
            (Polynomial.genLaguerre ℝ (k : ℝ) (n - k)).eval (α * r ^ 2))
      = (-1 : ℝ) ^ k *
          ((radNormZ α n (-(k : ℤ)) * (((n - k)! : ℝ) / (n ! : ℝ)) * α ^ k) *
            (r ^ (-(k : ℤ)) * (r ^ 2) ^ k) * Real.exp (-M * ω / (4 * ħ) * r ^ 2) *
            (Polynomial.genLaguerre ℝ (k : ℝ) (n - k)).eval (α * r ^ 2)) := by
          rw [mul_pow]; ring
    _ = (-1 : ℝ) ^ k * _ := by rw [hnorm_id, hr_pow]

private lemma radial_integral_orthogonality {ħ M ω : ℝ} (hħ : 0 < ħ) (hM : 0 < M) (hω : 0 < ω)
    (n n' m : ℕ) :
    (∫ r in Set.Ioi (0 : ℝ), radialWavefn ħ M ω n m r * radialWavefn ħ M ω n' m r * r) =
      if n = n' then 1 / (2 * Real.pi) else 0 := by
  set α : ℝ := M * ω / (2 * ħ)
  have hα : 0 < α := by dsimp [α]; positivity
  have hm1 : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  let f : ℝ → ℝ := fun r ↦ α * r ^ 2
  have hf_im : f '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext u; simp only [Set.mem_image, Set.mem_Ioi, f]
    refine ⟨by rintro ⟨r, hr, rfl⟩; exact mul_pos hα (sq_pos_of_pos hr), fun hu ↦
      ⟨Real.sqrt (u / α), Real.sqrt_pos.mpr (div_pos hu hα), ?_⟩⟩
    rw [Real.sq_sqrt (div_pos hu hα).le, mul_div_cancel₀ _ hα.ne']
  have hf_deriv : ∀ r ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt f (2 * α * r) (Set.Ioi (0 : ℝ)) r := fun r _ ↦
    (((hasDerivAt_pow 2 r).const_mul α).congr_deriv (by norm_num; ring)).hasDerivWithinAt
  have hf_inj : Set.InjOn f (Set.Ioi (0 : ℝ)) := fun r₁ hr₁ r₂ hr₂ h ↦ by
    have h1 : 0 < r₁ := hr₁; have h2 : 0 < r₂ := hr₂
    have hsq : r₁ ^ 2 = r₂ ^ 2 := mul_left_cancel₀ hα.ne' h; nlinarith
  let h : ℝ → ℝ := fun u ↦
    (radNorm α n m * radNorm α n' m * (Real.Gamma (m + 1 : ℝ) / (2 * α ^ (m + 1)))) *
      ((1 : ℝ) ^ (m + 1 : ℝ) / Real.Gamma (m + 1 : ℝ) * u ^ ((m + 1 : ℝ) - 1) *
        Real.exp (-(1 * u)) * ((Polynomial.genLaguerre ℝ (m : ℝ) n).eval u *
          (Polynomial.genLaguerre ℝ (m : ℝ) n').eval u))
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hf_deriv hf_inj h
  rw [hf_im] at hsub
  have hLHS :
      (∫ r in Set.Ioi (0 : ℝ), radialWavefn ħ M ω n m r * radialWavefn ħ M ω n' m r * r) =
      ∫ r in Set.Ioi (0 : ℝ), |2 * α * r| • h (f r) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    rw [smul_eq_mul, abs_of_pos (by positivity : 0 < 2 * α * r)]; dsimp [h, f, radialWavefn]
    rw [Real.one_rpow, show ((m + 1 : ℝ) - 1) = (m : ℝ) by ring, Real.rpow_natCast,
      one_div, one_mul]
    have hexp : Real.exp (-M * ω / (4 * ħ) * r ^ 2) * Real.exp (-M * ω / (4 * ħ) * r ^ 2) =
        Real.exp (-(α * r ^ 2)) := by rw [← Real.exp_add]; congr 1; dsimp [α]; ring
    have hr2m : r ^ m * r ^ m = r ^ (2 * m) := by rw [← pow_add, two_mul]
    calc _ = radNorm α n m * radNorm α n' m * (r ^ m * r ^ m) * r *
            (Real.exp (-M * ω / (4 * ħ) * r ^ 2) * Real.exp (-M * ω / (4 * ħ) * r ^ 2)) *
            ((Polynomial.genLaguerre ℝ (m : ℝ) n).eval (α * r ^ 2) *
              (Polynomial.genLaguerre ℝ (m : ℝ) n').eval (α * r ^ 2)) := by ring
      _ = _ := by
          rw [hexp, hr2m, mul_pow, ← pow_mul]
          field_simp [(Real.Gamma_pos_of_pos hm1).ne', (pow_pos hα _).ne']; rw [pow_succ]; ring
  rw [hLHS, ← hsub, show (∫ u in Set.Ioi (0 : ℝ), h u) =
      (radNorm α n m * radNorm α n' m * (Real.Gamma (m + 1 : ℝ) / (2 * α ^ (m + 1)))) *
        ∫ u, (Polynomial.genLaguerre ℝ (m : ℝ) n).eval u *
          (Polynomial.genLaguerre ℝ (m : ℝ) n').eval u ∂(gammaMeasure (m + 1 : ℝ) 1) by
    rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hm1 one_pos, ← integral_const_mul]
    simp only [smul_eq_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ rfl]
  have hortho := Polynomial.integral_orthonormalLaguerrePoly_mul_gammaMeasure hm1 one_pos n n'
  set d₁ : ℝ := (-1 : ℝ) ^ n / Real.sqrt (Ring.choose ((n : ℝ) + (m + 1 : ℝ) - 1) n)
  set d₂ : ℝ := (-1 : ℝ) ^ n' / Real.sqrt (Ring.choose ((n' : ℝ) + (m + 1 : ℝ) - 1) n')
  have hpt : ∀ u : ℝ,
      (Polynomial.orthonormalLaguerrePoly (m + 1 : ℝ) 1 n).eval u *
        (Polynomial.orthonormalLaguerrePoly (m + 1 : ℝ) 1 n').eval u =
      (d₁ * d₂) * ((Polynomial.genLaguerre ℝ (m : ℝ) n).eval u *
        (Polynomial.genLaguerre ℝ (m : ℝ) n').eval u) := fun u ↦ by
    simp only [Polynomial.orthonormalLaguerrePoly_def, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp, Polynomial.eval_X, one_mul, show (m + 1 : ℝ) - 1 = (m : ℝ) by ring]
    dsimp [d₁, d₂]; ring
  simp_rw [hpt, integral_const_mul] at hortho
  have hd₁ : d₁ ≠ 0 := div_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (Real.sqrt_pos.mpr (Polynomial.ring_choose_add_sub_one_pos hm1 n)).ne'
  have hd₂ : d₂ ≠ 0 := div_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (Real.sqrt_pos.mpr (Polynomial.ring_choose_add_sub_one_pos hm1 n')).ne'
  by_cases hnn : n = n'
  · subst hnn
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hortho
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    have hch_pos := Polynomial.ring_choose_add_sub_one_pos hm1 n
    have hint_eq : ∫ u, (Polynomial.genLaguerre ℝ (m : ℝ) n).eval u *
        (Polynomial.genLaguerre ℝ (m : ℝ) n).eval u ∂(gammaMeasure (m + 1 : ℝ) 1) =
        Ring.choose ((n : ℝ) + (m + 1 : ℝ) - 1) n := by
      have hd1_sq : d₁ * d₁ = (Ring.choose ((n : ℝ) + (m + 1 : ℝ) - 1) n)⁻¹ := by
        dsimp [d₁]; rw [div_mul_div_comm, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
          ← sq, Real.sq_sqrt hch_pos.le, one_div]
      rw [hd1_sq] at hortho; field_simp [hch_pos.ne'] at hortho ⊢; linarith
    have hΓm : Real.Gamma (m + 1 : ℝ) = (m ! : ℝ) := by
      rw [show (m + 1 : ℝ) = (m : ℝ) + 1 by ring, Real.Gamma_nat_eq_factorial]
    have hnorm_sq : radNorm α n m * radNorm α n m =
        (n ! : ℝ) / (Real.pi * ((n + m)! : ℝ)) * α ^ (m + 1) := by
      dsimp [radNorm]; rw [← sq, Real.sq_sqrt (by positivity)]
    rw [hint_eq, ring_choose_nat_add_eq, hnorm_sq, hΓm]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + m)),
      Real.pi_ne_zero, (pow_pos hα (m + 1)).ne']
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnn)] at hortho
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnn),
      (mul_eq_zero.mp hortho).resolve_left (mul_ne_zero hd₁ hd₂), mul_zero]

private lemma radial_integral_orthogonalityZ {ħ M ω : ℝ} (hħ : 0 < ħ) (hM : 0 < M) (hω : 0 < ω)
    {n n' : ℕ} {m : ℤ} (hm : -(n : ℤ) ≤ m) (hm' : -(n' : ℤ) ≤ m) :
    (∫ r in Set.Ioi (0 : ℝ), radialWavefnZ ħ M ω n m r * radialWavefnZ ħ M ω n' m r * r) =
      if n = n' then 1 / (2 * Real.pi) else 0 := by
  by_cases hm0 : 0 ≤ m
  · lift m to ℕ using hm0
    simp_rw [radialWavefnZ_natCast]
    exact radial_integral_orthogonality hħ hM hω n n' m
  · obtain ⟨k, hk_eq⟩ : ∃ k : ℕ, m = -(k : ℤ) := ⟨Int.toNat (-m), by omega⟩
    subst hk_eq
    have hk : k ≤ n := by omega
    have hk' : k ≤ n' := by omega
    have hcongr : Set.EqOn
        (fun r ↦ radialWavefnZ ħ M ω n (-(k : ℤ)) r *
          radialWavefnZ ħ M ω n' (-(k : ℤ)) r * r)
        (fun r ↦ radialWavefn ħ M ω (n - k) k r * radialWavefn ħ M ω (n' - k) k r * r)
        (Set.Ioi (0 : ℝ)) := by
      intro r (hr : 0 < r)
      dsimp only
      rw [radialWavefnZ_neg_natCast hħ hM hω hr hk, radialWavefnZ_neg_natCast hħ hM hω hr hk']
      have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      calc (-1 : ℝ) ^ k * radialWavefn ħ M ω (n - k) k r *
              ((-1 : ℝ) ^ k * radialWavefn ħ M ω (n' - k) k r) * r
          = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) *
              (radialWavefn ħ M ω (n - k) k r * radialWavefn ħ M ω (n' - k) k r * r) := by ring
        _ = _ := by rw [hsign, one_mul]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      radial_integral_orthogonality hħ hM hω (n - k) (n' - k) k]
    simp only [show (n - k = n' - k) ↔ n = n' by omega]

private lemma deriv_radial_phase_r {f : ℝ → ℝ} {r : ℝ} (hf : DifferentiableAt ℝ f r) (m : ℤ)
    (psi : ℝ) :
    deriv (fun r' ↦ ((f r' : ℝ) : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (psi : ℂ))) r =
      ((deriv f r : ℝ) : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (psi : ℂ)) :=
  (hf.hasDerivAt.ofReal_comp.mul_const _).deriv

private lemma deriv_radial_phase_phi (f : ℝ → ℝ) (m : ℤ) (r psi : ℝ) :
    deriv (fun t : ℝ ↦ ((f r : ℝ) : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (t : ℂ))) psi =
      ((f r : ℝ) : ℂ) *
        (Complex.exp (Complex.I * (m : ℂ) * (psi : ℂ)) * (Complex.I * (m : ℂ))) := by
  have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)))
      (Complex.exp (Complex.I * (m : ℂ) * (psi : ℂ)) * (Complex.I * (m : ℂ))) psi := by
    simpa [mul_one] using ((Complex.ofRealCLM.hasDerivAt).const_mul (Complex.I * (m : ℂ))).cexp
  exact (hexp.const_mul ((f r : ℝ) : ℂ)).deriv

private lemma landauDiffA_radial_phase {ħ M ω r : ℝ} (hr : r ≠ 0) (m : ℤ) {f : ℝ → ℝ}
    (hf : DifferentiableAt ℝ f r) (psi : ℝ) :
    landauDiffA ħ M ω
        (fun (r' t : ℝ) ↦ ((f r' : ℝ) : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (t : ℂ))) r psi =
      -Complex.exp (Complex.I * ((m + 1 : ℤ) : ℂ) * (psi : ℂ)) *
        ((Real.sqrt (ħ / (2 * M * ω)) : ℝ) : ℂ) *
        ((deriv f r - (m : ℝ) / r * f r + M * ω / (2 * ħ) * r * f r : ℝ) : ℂ) := by
  rw [landauDiffA_def, deriv_radial_phase_r hf, deriv_radial_phase_phi]
  set E : ℂ := Complex.exp (Complex.I * (m : ℂ) * (psi : ℂ))
  rw [show ((deriv f r : ℝ) : ℂ) * E +
      Complex.I / (r : ℂ) * (((f r : ℝ) : ℂ) * (E * (Complex.I * (m : ℂ)))) +
      ((M * ω / (2 * ħ) * r : ℝ) : ℂ) * (((f r : ℝ) : ℂ) * E) =
      E * ((deriv f r - (m : ℝ) / r * f r + M * ω / (2 * ħ) * r * f r : ℝ) : ℂ) by
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hr]; rw [Complex.I_sq]; ring,
    show Complex.exp (Complex.I * ((m + 1 : ℤ) : ℂ) * (psi : ℂ)) =
      Complex.exp (Complex.I * (psi : ℂ)) * E by
    dsimp [E]; rw [← Complex.exp_add]; congr 1; push_cast; ring]; ring

private lemma landauDiffADag_radial_phase_succ {ħ M ω r : ℝ} (hr : r ≠ 0) (m : ℤ) {g : ℝ → ℝ}
    (hg : DifferentiableAt ℝ g r) (psi : ℝ) :
    landauDiffADag ħ M ω (fun (r' t : ℝ) ↦ ((g r' : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((m + 1 : ℤ) : ℂ) * (t : ℂ))) r psi =
      Complex.exp (Complex.I * (m : ℂ) * (psi : ℂ)) * ((Real.sqrt (ħ / (2 * M * ω)) : ℝ) : ℂ) *
        ((deriv g r + ((m + 1 : ℤ) : ℝ) / r * g r - M * ω / (2 * ħ) * r * g r : ℝ) : ℂ) := by
  rw [landauDiffADag_def, deriv_radial_phase_r hg, deriv_radial_phase_phi]
  set E : ℂ := Complex.exp (Complex.I * ((m + 1 : ℤ) : ℂ) * (psi : ℂ))
  rw [show ((deriv g r : ℝ) : ℂ) * E -
      Complex.I / (r : ℂ) * (((g r : ℝ) : ℂ) * (E * (Complex.I * ((m + 1 : ℤ) : ℂ)))) -
      ((M * ω / (2 * ħ) * r : ℝ) : ℂ) * (((g r : ℝ) : ℂ) * E) =
      E * ((deriv g r + ((m + 1 : ℤ) : ℝ) / r * g r - M * ω / (2 * ħ) * r * g r : ℝ) : ℂ) by
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hr]; rw [Complex.I_sq]; ring,
    show Complex.exp (Complex.I * (m : ℂ) * (psi : ℂ)) = Complex.exp (-Complex.I * (psi : ℂ)) * E
      by dsimp [E]; rw [← Complex.exp_add]; congr 1; push_cast; ring]; ring

private lemma landauDiffB_radial_phase {ħ M ω r : ℝ} (hr : r ≠ 0) (m : ℤ) {f : ℝ → ℝ}
    (hf : DifferentiableAt ℝ f r) (psi : ℝ) :
    landauDiffB ħ M ω
        (fun (r' t : ℝ) ↦ ((f r' : ℝ) : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (t : ℂ))) r psi =
      Complex.exp (Complex.I * ((m - 1 : ℤ) : ℂ) * (psi : ℂ)) *
        ((Real.sqrt (ħ / (2 * M * ω)) : ℝ) : ℂ) *
        ((deriv f r + (m : ℝ) / r * f r + M * ω / (2 * ħ) * r * f r : ℝ) : ℂ) := by
  rw [landauDiffB_def, deriv_radial_phase_r hf, deriv_radial_phase_phi]
  set E : ℂ := Complex.exp (Complex.I * (m : ℂ) * (psi : ℂ))
  rw [show ((deriv f r : ℝ) : ℂ) * E -
      Complex.I / (r : ℂ) * (((f r : ℝ) : ℂ) * (E * (Complex.I * (m : ℂ)))) +
      ((M * ω / (2 * ħ) * r : ℝ) : ℂ) * (((f r : ℝ) : ℂ) * E) =
      E * ((deriv f r + (m : ℝ) / r * f r + M * ω / (2 * ħ) * r * f r : ℝ) : ℂ) by
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hr]; rw [Complex.I_sq]; ring,
    show Complex.exp (Complex.I * ((m - 1 : ℤ) : ℂ) * (psi : ℂ)) =
      Complex.exp (-Complex.I * (psi : ℂ)) * E by
    dsimp [E]; rw [← Complex.exp_add]; congr 1; push_cast; ring]; ring

private lemma landauDiffB_radial_phase_succ {ħ M ω r : ℝ} (hr : r ≠ 0) (m : ℤ) {f : ℝ → ℝ}
    (hf : DifferentiableAt ℝ f r) (psi : ℝ) :
    landauDiffB ħ M ω (fun (r' t : ℝ) ↦ ((f r' : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((m + 1 : ℤ) : ℂ) * (t : ℂ))) r psi =
      Complex.exp (Complex.I * (m : ℂ) * (psi : ℂ)) * ((Real.sqrt (ħ / (2 * M * ω)) : ℝ) : ℂ) *
        ((deriv f r + ((m + 1 : ℤ) : ℝ) / r * f r + M * ω / (2 * ħ) * r * f r : ℝ) : ℂ) := by
  have h := landauDiffB_radial_phase (ħ := ħ) (M := M) (ω := ω) hr (m + 1) hf psi
  simpa only [add_sub_cancel_right] using h

private lemma landauDiffBDag_radial_phase {ħ M ω r : ℝ} (hr : r ≠ 0) (m : ℤ) {f : ℝ → ℝ}
    (hf : DifferentiableAt ℝ f r) (psi : ℝ) :
    landauDiffBDag ħ M ω
        (fun (r' t : ℝ) ↦ ((f r' : ℝ) : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (t : ℂ))) r psi =
      -Complex.exp (Complex.I * ((m + 1 : ℤ) : ℂ) * (psi : ℂ)) *
        ((Real.sqrt (ħ / (2 * M * ω)) : ℝ) : ℂ) *
        ((deriv f r - (m : ℝ) / r * f r - M * ω / (2 * ħ) * r * f r : ℝ) : ℂ) := by
  rw [landauDiffBDag_def, deriv_radial_phase_r hf, deriv_radial_phase_phi]
  set E : ℂ := Complex.exp (Complex.I * (m : ℂ) * (psi : ℂ))
  rw [show ((deriv f r : ℝ) : ℂ) * E +
      Complex.I / (r : ℂ) * (((f r : ℝ) : ℂ) * (E * (Complex.I * (m : ℂ)))) -
      ((M * ω / (2 * ħ) * r : ℝ) : ℂ) * (((f r : ℝ) : ℂ) * E) =
      E * ((deriv f r - (m : ℝ) / r * f r - M * ω / (2 * ħ) * r * f r : ℝ) : ℂ) by
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hr]; rw [Complex.I_sq]; ring,
    show Complex.exp (Complex.I * ((m + 1 : ℤ) : ℂ) * (psi : ℂ)) =
      Complex.exp (Complex.I * (psi : ℂ)) * E by
    dsimp [E]; rw [← Complex.exp_add]; congr 1; push_cast; ring]; ring

private lemma deriv_radialWavefnZ {ħ : ℝ} (hħ : 0 < ħ) (M ω : ℝ) (n : ℕ) (m : ℤ)
    {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (radialWavefnZ ħ M ω n m)
      (let α : ℝ := M * ω / (2 * ħ); let L := Polynomial.genLaguerre ℝ (m : ℝ) n
       radNormZ α n m * Real.exp (-M * ω / (4 * ħ) * r ^ 2) *
         ((m : ℝ) * r ^ (m - 1) * L.eval (α * r ^ 2) - α * r ^ (m + 1) * L.eval (α * r ^ 2) +
           2 * α * r ^ (m + 1) * L.derivative.eval (α * r ^ 2))) r := by
  let α : ℝ := M * ω / (2 * ħ); let L := Polynomial.genLaguerre ℝ (m : ℝ) n
  have hd_pow : HasDerivAt (fun r' : ℝ ↦ r' ^ m) ((m : ℝ) * r ^ (m - 1)) r :=
    hasDerivAt_zpow m r (Or.inl hr)
  have hd_exp : HasDerivAt (fun r' : ℝ ↦ Real.exp (-M * ω / (4 * ħ) * r' ^ 2))
      (Real.exp (-M * ω / (4 * ħ) * r ^ 2) * (-α * r)) r := by
    refine ((hasDerivAt_pow 2 r).const_mul (-M * ω / (4 * ħ))).exp.congr_deriv ?_
    dsimp [α]; field_simp [hħ.ne']; ring
  have hd_L : HasDerivAt (fun r' : ℝ ↦ L.eval (α * r' ^ 2))
      (L.derivative.eval (α * r ^ 2) * (2 * α * r)) r := by
    refine ((L.hasDerivAt (α * r ^ 2)).comp r ((hasDerivAt_pow 2 r).const_mul α)).congr_deriv ?_
    rw [show ((2 : ℕ) : ℝ) * r ^ (2 - 1) = 2 * r by norm_num]; ring
  refine (((hd_pow.const_mul (radNormZ α n m)).mul hd_exp).mul hd_L).congr_deriv ?_
  change (radNormZ α n m * ((m : ℝ) * r ^ (m - 1)) * Real.exp (-M * ω / (4 * ħ) * r ^ 2) +
      radNormZ α n m * r ^ m * (Real.exp (-M * ω / (4 * ħ) * r ^ 2) * (-α * r))) *
      L.eval (α * r ^ 2) +
    (radNormZ α n m * r ^ m * Real.exp (-M * ω / (4 * ħ) * r ^ 2)) *
      (L.derivative.eval (α * r ^ 2) * (2 * α * r)) = _
  rw [zpow_add_one₀ hr m]; ring

private lemma sqrt_scale_inv_two {ħ M ω : ℝ} (hħ : 0 < ħ) (hM : 0 < M) (hω : 0 < ω) :
    Real.sqrt (ħ / (2 * M * ω)) * 2 = (Real.sqrt (M * ω / (2 * ħ)))⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [mul_comm (Real.sqrt (ħ / (2 * M * ω))) 2, mul_assoc, ← Real.sqrt_mul (by positivity),
    show (ħ / (2 * M * ω)) * (M * ω / (2 * ħ)) = (1 / 2 : ℝ) ^ 2 by
      field_simp [hħ.ne', hM.ne', hω.ne'], Real.sqrt_sq (by norm_num)]; norm_num

private lemma radNormZ_succ_div_alpha {α : ℝ} (hα : 0 < α) (n : ℕ) (m : ℤ) :
    (Real.sqrt α)⁻¹ * radNormZ α n (m + 1) =
      Real.sqrt ((n ! : ℝ) / (Real.pi * ((Int.toNat (n + (m + 1)))! : ℝ)) * α ^ (m + 1)) := by
  dsimp [radNormZ]; rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
  congr 1; rw [show (m + 1 : ℤ) + 1 = (m + 1) + 1 by rfl, zpow_add_one₀ hα.ne']
  field_simp [hα.ne']

private lemma radial_ladderA_succZ {ħ M ω r : ℝ} (hħ : 0 < ħ) (hM : 0 < M) (hω : 0 < ω)
    (hr : 0 < r) {n : ℕ} {m : ℤ} (hm : -(n + 1 : ℤ) ≤ m) :
    -Real.sqrt (ħ / (2 * M * ω)) * (deriv (radialWavefnZ ħ M ω (n + 1) m) r -
        (m : ℝ) / r * radialWavefnZ ħ M ω (n + 1) m r +
        M * ω / (2 * ħ) * r * radialWavefnZ ħ M ω (n + 1) m r) =
      Real.sqrt (n + 1 : ℝ) * radialWavefnZ ħ M ω n (m + 1) r := by
  set α : ℝ := M * ω / (2 * ħ); have hα : 0 < α := by dsimp [α]; positivity
  set L := Polynomial.genLaguerre ℝ (m : ℝ) (n + 1)
  set L' := Polynomial.genLaguerre ℝ ((m + 1 : ℤ) : ℝ) n
  have hder_L : L.derivative = -L' := by
    simpa [L, L', Int.cast_add, Int.cast_one] using
      Polynomial.derivative_genLaguerre_succ ℝ (m : ℝ) n
  rw [(deriv_radialWavefnZ hħ M ω (n + 1) m hr.ne').deriv]; dsimp only [radialWavefnZ]
  have hm_pow : (m : ℝ) * r ^ (m - 1) - (m : ℝ) / r * r ^ m = 0 := by
    rw [zpow_sub_one₀ hr.ne' m]; field_simp [hr.ne']; ring
  have hlin : (m : ℝ) * r ^ (m - 1) * L.eval (α * r ^ 2) - α * r ^ (m + 1) * L.eval (α * r ^ 2) +
          2 * α * r ^ (m + 1) * L.derivative.eval (α * r ^ 2) -
        (m : ℝ) / r * (r ^ m * L.eval (α * r ^ 2)) + α * r * (r ^ m * L.eval (α * r ^ 2)) =
      -(2 * α) * r ^ (m + 1) * L'.eval (α * r ^ 2) := by
    rw [hder_L, Polynomial.eval_neg, zpow_add_one₀ hr.ne' m]
    linear_combination L.eval (α * r ^ 2) * hm_pow
  have hnorm_id : Real.sqrt (ħ / (2 * M * ω)) * (2 * α) * radNormZ α (n + 1) m =
      Real.sqrt (n + 1 : ℝ) * radNormZ α n (m + 1) := by
    have h1 : Real.sqrt (ħ / (2 * M * ω)) * (2 * α) = Real.sqrt α := by
      rw [← mul_assoc, sqrt_scale_inv_two hħ hM hω]
      nth_rw 1 [← Real.mul_self_sqrt hα.le]
      rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hα).ne', one_mul]
    rw [h1]; dsimp [radNormZ]
    have hk_nonneg : 0 ≤ (n : ℤ) + 1 + m := by omega
    set k : ℕ := Int.toNat ((n : ℤ) + 1 + m)
    have hk_eq : (k : ℤ) = (n : ℤ) + 1 + m := Int.toNat_of_nonneg hk_nonneg
    have htonat_rhs : Int.toNat ((n : ℤ) + (m + 1)) = k := by
      rw [show (n : ℤ) + (m + 1) = (k : ℤ) by omega, Int.toNat_natCast]
    rw [← Real.sqrt_mul hα.le, ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (n + 1 : ℝ))]
    congr 1
    rw [htonat_rhs, Nat.factorial_succ,
      zpow_add_one₀ hα.ne' (m + 1), zpow_add_one₀ hα.ne' m]
    push_cast; ring
  have hre : radNormZ α (n + 1) m * Real.exp (-M * ω / (4 * ħ) * r ^ 2) *
          ((m : ℝ) * r ^ (m - 1) * L.eval (α * r ^ 2) - α * r ^ (m + 1) * L.eval (α * r ^ 2) +
            2 * α * r ^ (m + 1) * L.derivative.eval (α * r ^ 2)) -
        (m : ℝ) / r * (radNormZ α (n + 1) m * r ^ m *
          Real.exp (-M * ω / (4 * ħ) * r ^ 2) * L.eval (α * r ^ 2)) +
        α * r * (radNormZ α (n + 1) m * r ^ m *
          Real.exp (-M * ω / (4 * ħ) * r ^ 2) * L.eval (α * r ^ 2)) =
      radNormZ α (n + 1) m * Real.exp (-M * ω / (4 * ħ) * r ^ 2) *
        (-(2 * α) * r ^ (m + 1) * L'.eval (α * r ^ 2)) := by
    linear_combination (radNormZ α (n + 1) m * Real.exp (-M * ω / (4 * ħ) * r ^ 2)) * hlin
  calc -Real.sqrt (ħ / (2 * M * ω)) * _
      = (Real.sqrt (ħ / (2 * M * ω)) * (2 * α) * radNormZ α (n + 1) m) *
          (r ^ (m + 1) * Real.exp (-M * ω / (4 * ħ) * r ^ 2) * L'.eval (α * r ^ 2)) := by
        rw [hre]; ring
    _ = _ := by rw [hnorm_id]; dsimp only [L']; ring

private lemma radial_ladder_succ_stepZ {ħ M ω r : ℝ} (hħ : 0 < ħ) (hr : 0 < r)
    (n : ℕ) (m : ℤ) (s c : ℝ) (P : Polynomial ℝ)
    (hpoly : (M * ω / (2 * ħ) * r ^ 2) *
        (Polynomial.genLaguerre ℝ ((m + 1 : ℤ) : ℝ) n).derivative.eval
          (M * ω / (2 * ħ) * r ^ 2) +
        (((m : ℝ) + 1) + (s - 1) / 2 * (M * ω / (2 * ħ) * r ^ 2)) *
          (Polynomial.genLaguerre ℝ ((m + 1 : ℤ) : ℝ) n).eval (M * ω / (2 * ħ) * r ^ 2) =
        c * P.eval (M * ω / (2 * ħ) * r ^ 2)) :
    deriv (radialWavefnZ ħ M ω n (m + 1)) r +
        ((m + 1 : ℤ) : ℝ) / r * radialWavefnZ ħ M ω n (m + 1) r +
        s * (M * ω / (2 * ħ) * r * radialWavefnZ ħ M ω n (m + 1) r) =
      2 * c * (radNormZ (M * ω / (2 * ħ)) n (m + 1) * r ^ m *
        Real.exp (-M * ω / (4 * ħ) * r ^ 2) * P.eval (M * ω / (2 * ħ) * r ^ 2)) := by
  set α : ℝ := M * ω / (2 * ħ)
  set L' := Polynomial.genLaguerre ℝ ((m + 1 : ℤ) : ℝ) n
  rw [(deriv_radialWavefnZ hħ M ω n (m + 1) hr.ne').deriv]; dsimp only [radialWavefnZ]
  have hm_pow : ((m + 1 : ℤ) : ℝ) * r ^ ((m + 1 : ℤ) - 1) +
      ((m + 1 : ℤ) : ℝ) / r * r ^ (m + 1) = 2 * ((m : ℝ) + 1) * r ^ m := by
    rw [show (m + 1 : ℤ) - 1 = m by omega, zpow_add_one₀ hr.ne' m]
    field_simp [hr.ne']; push_cast; ring
  have hlin : ((m + 1 : ℤ) : ℝ) * r ^ ((m + 1 : ℤ) - 1) * L'.eval (α * r ^ 2) -
          α * r ^ ((m + 1 : ℤ) + 1) * L'.eval (α * r ^ 2) +
          2 * α * r ^ ((m + 1 : ℤ) + 1) * L'.derivative.eval (α * r ^ 2) +
        ((m + 1 : ℤ) : ℝ) / r * (r ^ (m + 1) * L'.eval (α * r ^ 2)) +
        s * (α * r * (r ^ (m + 1) * L'.eval (α * r ^ 2))) =
      2 * r ^ m * c * P.eval (α * r ^ 2) := by
    rw [show r ^ ((m + 1 : ℤ) + 1) = r ^ m * r ^ 2 by
          rw [← zpow_natCast r 2, ← zpow_add₀ hr.ne']; congr 1; omega,
      show α * r * (r ^ (m + 1) * L'.eval (α * r ^ 2)) =
        α * (r * r ^ (m + 1)) * L'.eval (α * r ^ 2) by ring,
      show r * r ^ (m + 1) = r ^ m * r ^ 2 by rw [zpow_add_one₀ hr.ne' m]; ring]
    linear_combination L'.eval (α * r ^ 2) * hm_pow + 2 * r ^ m * hpoly
  linear_combination (radNormZ α n (m + 1) * Real.exp (-M * ω / (4 * ħ) * r ^ 2)) * hlin

private lemma radial_ladderADag_succZ {ħ M ω r : ℝ} (hħ : 0 < ħ) (hM : 0 < M) (hω : 0 < ω)
    (hr : 0 < r) {n : ℕ} {m : ℤ} (hm : -(n + 1 : ℤ) ≤ m) :
    Real.sqrt (ħ / (2 * M * ω)) * (deriv (radialWavefnZ ħ M ω n (m + 1)) r +
        ((m + 1 : ℤ) : ℝ) / r * radialWavefnZ ħ M ω n (m + 1) r -
        M * ω / (2 * ħ) * r * radialWavefnZ ħ M ω n (m + 1) r) =
      Real.sqrt (n + 1 : ℝ) * radialWavefnZ ħ M ω (n + 1) m r := by
  set α : ℝ := M * ω / (2 * ħ); have hα : 0 < α := by dsimp [α]; positivity
  have hladder : (α * r ^ 2) *
      (Polynomial.genLaguerre ℝ ((m + 1 : ℤ) : ℝ) n).derivative.eval (α * r ^ 2) +
      (((m : ℝ) + 1) + (-1 - 1) / 2 * (α * r ^ 2)) *
        (Polynomial.genLaguerre ℝ ((m + 1 : ℤ) : ℝ) n).eval (α * r ^ 2) =
      ((n : ℝ) + 1) * (Polynomial.genLaguerre ℝ (m : ℝ) (n + 1)).eval (α * r ^ 2) := by
    have h := congrArg (Polynomial.eval (α * r ^ 2))
      (Polynomial.X_mul_derivative_genLaguerre_add_mul ℝ (m : ℝ) n)
    rw [show (-1 - 1 : ℝ) / 2 = -1 by norm_num]
    simpa [Int.cast_add, Int.cast_one, sub_eq_add_neg, neg_mul] using h
  have hstep := radial_ladder_succ_stepZ hħ hr n m (-1) ((n : ℝ) + 1) _ hladder
  rw [neg_one_mul, ← sub_eq_add_neg] at hstep; rw [hstep]; dsimp only [radialWavefnZ]
  have hnorm_id : Real.sqrt (ħ / (2 * M * ω)) * 2 * ((n : ℝ) + 1) * radNormZ α n (m + 1) =
      Real.sqrt (n + 1 : ℝ) * radNormZ α (n + 1) m := by
    rw [sqrt_scale_inv_two hħ hM hω, mul_right_comm _ ((n : ℝ) + 1), radNormZ_succ_div_alpha hα]
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [mul_comm (Real.sqrt _) ((n : ℝ) + 1)]
    nth_rw 1 [← Real.mul_self_sqrt hn1_pos.le]
    rw [mul_assoc, ← Real.sqrt_mul hn1_pos.le]; dsimp [radNormZ]
    have hk_nonneg : 0 ≤ (n : ℤ) + 1 + m := by omega
    set k : ℕ := Int.toNat ((n : ℤ) + 1 + m)
    have hk_eq : (k : ℤ) = (n : ℤ) + 1 + m := Int.toNat_of_nonneg hk_nonneg
    have htonat_lhs : Int.toNat ((n : ℤ) + (m + 1)) = k := by
      rw [show (n : ℤ) + (m + 1) = (k : ℤ) by omega, Int.toNat_natCast]
    congr 2
    rw [htonat_lhs, Nat.factorial_succ]
    push_cast; ring
  calc _ = (Real.sqrt (ħ / (2 * M * ω)) * 2 * ((n : ℝ) + 1) * radNormZ α n (m + 1)) *
          (r ^ m * Real.exp (-M * ω / (4 * ħ) * r ^ 2) *
            (Polynomial.genLaguerre ℝ (m : ℝ) (n + 1)).eval (α * r ^ 2)) := by ring
    _ = _ := by rw [hnorm_id]; ring

private lemma pochhammer_shift_eq (a : ℝ) (t : ℕ) :
    a * (ascPochhammer ℝ t).eval (a + 1) = (a + t) * (ascPochhammer ℝ t).eval a := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ← mul_assoc, ih]; push_cast; ring

private lemma genLaguerre_ladder_down (m : ℝ) (n : ℕ) :
    Polynomial.X * (Polynomial.genLaguerre ℝ (m + 1) n).derivative +
      Polynomial.C (m + 1) * Polynomial.genLaguerre ℝ (m + 1) n =
      Polynomial.C ((n : ℝ) + m + 1) * Polynomial.genLaguerre ℝ m n := by
  have hch (s : ℕ) (a : ℝ) : (s ! : ℝ) * Ring.choose (a + s - 1) s =
      (ascPochhammer ℝ s).eval a := by
    have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer a s
    simpa [nsmul_eq_mul, Ring.multichoose_eq, Polynomial.ascPochhammer_smeval_eq_eval] using h
  have hrel (s : ℕ) (b : ℝ) (hb : b = m + 1 + n - s) :
      b * Ring.choose (m + 1 + n) s = (n + m + 1) * Ring.choose (m + n) s := by
    subst hb; have hp := pochhammer_shift_eq (m + 1 + n - s) s
    rw [show m + 1 + n - s + 1 = m + 2 + n - s by ring,
      show m + 1 + n - s + s = n + m + 1 by ring] at hp
    have h1 := hch s (m + 2 + n - s); have h0 := hch s (m + 1 + n - s)
    rw [show m + 2 + n - s + s - 1 = m + 1 + n by ring] at h1
    rw [show m + 1 + n - s + s - 1 = m + n by ring] at h0
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s))
    calc _ = (m + 1 + n - s) * ((s ! : ℝ) * Ring.choose (m + 1 + n) s) := by ring
      _ = (n + m + 1) * (ascPochhammer ℝ s).eval (m + 1 + n - s) := by rw [h1, hp]
      _ = _ := by rw [← h0]; ring
  ext i; rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
  cases i with
  | zero =>
    simp only [Polynomial.coeff_X_mul_zero, zero_add, Polynomial.coeff_genLaguerre_zero]
    exact hrel n (m + 1) (by ring)
  | succ j =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative,
      Polynomial.coeff_genLaguerre, Polynomial.coeff_genLaguerre]
    by_cases hj : j + 1 ≤ n
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h), ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
      have hcast : ((n - (j + 1) : ℕ) : ℝ) + ((j : ℝ) + 1) = (n : ℝ) := by
        exact_mod_cast (show n - (j + 1) + (j + 1) = n by omega)
      have hj1 := hrel (n - (j + 1)) ((j : ℝ) + 1 + (m + 1)) (by linarith)
      rw [show (-1 : ℝ) ^ (j + 1) * Ring.choose (m + 1 + ↑n) (n - (j + 1)) /
            (((j + 1)! : ℕ) : ℝ) * ((j : ℝ) + 1) +
          (m + 1) * ((-1 : ℝ) ^ (j + 1) * Ring.choose (m + 1 + ↑n) (n - (j + 1)) /
            (((j + 1)! : ℕ) : ℝ)) = ((-1 : ℝ) ^ (j + 1) / (((j + 1)! : ℕ) : ℝ)) *
            (((j : ℝ) + 1 + (m + 1)) * Ring.choose (m + 1 + ↑n) (n - (j + 1))) by ring, hj1]
      ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]; simp

private lemma genLaguerre_sub_derivative (m : ℝ) (n : ℕ) :
    Polynomial.genLaguerre ℝ m n - (Polynomial.genLaguerre ℝ m n).derivative =
      Polynomial.genLaguerre ℝ (m + 1) n := by
  cases n with
  | zero => simp [Polynomial.genLaguerre_zero]
  | succ k =>
    rw [Polynomial.derivative_genLaguerre_succ, Polynomial.genLaguerre_succ_eq_sub]
    ring

private lemma radial_ladderB_succZ {ħ M ω r : ℝ} (hħ : 0 < ħ) (hM : 0 < M) (hω : 0 < ω)
    (hr : 0 < r) {n : ℕ} {m : ℤ} (hm : -(n : ℤ) ≤ m) :
    Real.sqrt (ħ / (2 * M * ω)) * (deriv (radialWavefnZ ħ M ω n (m + 1)) r +
        ((m + 1 : ℤ) : ℝ) / r * radialWavefnZ ħ M ω n (m + 1) r +
        M * ω / (2 * ħ) * r * radialWavefnZ ħ M ω n (m + 1) r) =
      Real.sqrt ((n : ℝ) + (m : ℝ) + 1) * radialWavefnZ ħ M ω n m r := by
  set α : ℝ := M * ω / (2 * ħ); have hα : 0 < α := by dsimp [α]; positivity
  have hladder : (α * r ^ 2) *
      (Polynomial.genLaguerre ℝ ((m + 1 : ℤ) : ℝ) n).derivative.eval (α * r ^ 2) +
      (((m : ℝ) + 1) + (1 - 1) / 2 * (α * r ^ 2)) *
        (Polynomial.genLaguerre ℝ ((m + 1 : ℤ) : ℝ) n).eval (α * r ^ 2) =
      ((n : ℝ) + (m : ℝ) + 1) * (Polynomial.genLaguerre ℝ (m : ℝ) n).eval (α * r ^ 2) := by
    rw [sub_self, zero_div, zero_mul, add_zero]
    simpa [Int.cast_add, Int.cast_one, add_assoc] using
      congrArg (Polynomial.eval (α * r ^ 2)) (genLaguerre_ladder_down (m : ℝ) n)
  have hstep := radial_ladder_succ_stepZ hħ hr n m 1 ((n : ℝ) + (m : ℝ) + 1) _ hladder
  rw [one_mul] at hstep; rw [hstep]; dsimp only [radialWavefnZ]
  have hnorm_id : Real.sqrt (ħ / (2 * M * ω)) * 2 * ((n : ℝ) + (m : ℝ) + 1) *
      radNormZ α n (m + 1) = Real.sqrt ((n : ℝ) + (m : ℝ) + 1) * radNormZ α n m := by
    rw [sqrt_scale_inv_two hħ hM hω, mul_right_comm _ ((n : ℝ) + (m : ℝ) + 1),
      radNormZ_succ_div_alpha hα]
    have hk_nonneg : 0 ≤ (n : ℤ) + m := by omega
    set k : ℕ := Int.toNat ((n : ℤ) + m)
    have hk_eq : (k : ℤ) = (n : ℤ) + m := Int.toNat_of_nonneg hk_nonneg
    have hk_cast : (k : ℝ) = (n : ℝ) + (m : ℝ) := by exact_mod_cast hk_eq
    have htonat_succ : Int.toNat ((n : ℤ) + (m + 1)) = k + 1 := by
      rw [show (n : ℤ) + (m + 1) = ((k + 1 : ℕ) : ℤ) by omega, Int.toNat_natCast]
    have hnm1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [htonat_succ, ← hk_cast, mul_comm (Real.sqrt _) ((k : ℝ) + 1)]
    nth_rw 1 [← Real.mul_self_sqrt hnm1_pos.le]
    rw [mul_assoc, ← Real.sqrt_mul hnm1_pos.le]; dsimp [radNormZ]
    congr 2
    have htonat_k : Int.toNat ((n : ℤ) + m) = k := rfl
    rw [htonat_k, Nat.factorial_succ]
    push_cast
    field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)]
  calc _ = (Real.sqrt (ħ / (2 * M * ω)) * 2 * ((n : ℝ) + (m : ℝ) + 1) * radNormZ α n (m + 1)) *
          (r ^ m * Real.exp (-M * ω / (4 * ħ) * r ^ 2) *
            (Polynomial.genLaguerre ℝ (m : ℝ) n).eval (α * r ^ 2)) := by ring
    _ = _ := by rw [hnorm_id]; ring

private lemma radial_ladderBDagZ {ħ M ω r : ℝ} (hħ : 0 < ħ) (hM : 0 < M) (hω : 0 < ω)
    (hr : 0 < r) {n : ℕ} {m : ℤ} (hm : -(n : ℤ) ≤ m) :
    -Real.sqrt (ħ / (2 * M * ω)) * (deriv (radialWavefnZ ħ M ω n m) r -
        (m : ℝ) / r * radialWavefnZ ħ M ω n m r -
        M * ω / (2 * ħ) * r * radialWavefnZ ħ M ω n m r) =
      Real.sqrt ((n : ℝ) + (m : ℝ) + 1) * radialWavefnZ ħ M ω n (m + 1) r := by
  set α : ℝ := M * ω / (2 * ħ); have hα : 0 < α := by dsimp [α]; positivity
  set L := Polynomial.genLaguerre ℝ (m : ℝ) n
  set L' := Polynomial.genLaguerre ℝ ((m + 1 : ℤ) : ℝ) n
  have hpoly : L - L.derivative = L' := by
    simpa [L, L', Int.cast_add, Int.cast_one] using genLaguerre_sub_derivative (m : ℝ) n
  rw [(deriv_radialWavefnZ hħ M ω n m hr.ne').deriv]; dsimp only [radialWavefnZ]
  have hm_pow : (m : ℝ) * r ^ (m - 1) - (m : ℝ) / r * r ^ m = 0 := by
    rw [zpow_sub_one₀ hr.ne' m]; field_simp [hr.ne']; ring
  have hlin : (m : ℝ) * r ^ (m - 1) * L.eval (α * r ^ 2) - α * r ^ (m + 1) * L.eval (α * r ^ 2) +
          2 * α * r ^ (m + 1) * L.derivative.eval (α * r ^ 2) -
        (m : ℝ) / r * (r ^ m * L.eval (α * r ^ 2)) - α * r * (r ^ m * L.eval (α * r ^ 2)) =
      -(2 * α) * r ^ (m + 1) * L'.eval (α * r ^ 2) := by
    have hL' : L'.eval (α * r ^ 2) = L.eval (α * r ^ 2) - L.derivative.eval (α * r ^ 2) := by
      rw [← hpoly, Polynomial.eval_sub]
    rw [hL', zpow_add_one₀ hr.ne' m]
    linear_combination L.eval (α * r ^ 2) * hm_pow
  have hnorm_id : Real.sqrt (ħ / (2 * M * ω)) * (2 * α) * radNormZ α n m =
      Real.sqrt ((n : ℝ) + (m : ℝ) + 1) * radNormZ α n (m + 1) := by
    have h1 : Real.sqrt (ħ / (2 * M * ω)) * (2 * α) = Real.sqrt α := by
      rw [← mul_assoc, sqrt_scale_inv_two hħ hM hω]
      nth_rw 1 [← Real.mul_self_sqrt hα.le]
      rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hα).ne', one_mul]
    rw [h1]; dsimp [radNormZ]
    have hk_nonneg : 0 ≤ (n : ℤ) + m := by omega
    set k : ℕ := Int.toNat ((n : ℤ) + m)
    have hk_eq : (k : ℤ) = (n : ℤ) + m := Int.toNat_of_nonneg hk_nonneg
    have hk_cast : (k : ℝ) = (n : ℝ) + (m : ℝ) := by exact_mod_cast hk_eq
    have htonat_succ : Int.toNat ((n : ℤ) + (m + 1)) = k + 1 := by
      rw [show (n : ℤ) + (m + 1) = ((k + 1 : ℕ) : ℤ) by omega, Int.toNat_natCast]
    rw [htonat_succ, ← hk_cast,
      ← Real.sqrt_mul hα.le, ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
    congr 1
    rw [Nat.factorial_succ, zpow_add_one₀ hα.ne' (m + 1), zpow_add_one₀ hα.ne' m]
    push_cast
    have hfk : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hfk, hk1]
  have hre : radNormZ α n m * Real.exp (-M * ω / (4 * ħ) * r ^ 2) *
          ((m : ℝ) * r ^ (m - 1) * L.eval (α * r ^ 2) - α * r ^ (m + 1) * L.eval (α * r ^ 2) +
            2 * α * r ^ (m + 1) * L.derivative.eval (α * r ^ 2)) -
        (m : ℝ) / r * (radNormZ α n m * r ^ m *
          Real.exp (-M * ω / (4 * ħ) * r ^ 2) * L.eval (α * r ^ 2)) -
        α * r * (radNormZ α n m * r ^ m *
          Real.exp (-M * ω / (4 * ħ) * r ^ 2) * L.eval (α * r ^ 2)) =
      radNormZ α n m * Real.exp (-M * ω / (4 * ħ) * r ^ 2) *
        (-(2 * α) * r ^ (m + 1) * L'.eval (α * r ^ 2)) := by
    linear_combination (radNormZ α n m * Real.exp (-M * ω / (4 * ħ) * r ^ 2)) * hlin
  calc -Real.sqrt (ħ / (2 * M * ω)) * _
      = (Real.sqrt (ħ / (2 * M * ω)) * (2 * α) * radNormZ α n m) *
          (r ^ (m + 1) * Real.exp (-M * ω / (4 * ħ) * r ^ 2) * L'.eval (α * r ^ 2)) := by
        rw [hre]; ring
    _ = _ := by rw [hnorm_id]; dsimp only [L']; ring

private lemma radial_ladderB_lowestZ {ħ M ω r : ℝ} (hħ : 0 < ħ) (hr : 0 < r) (n : ℕ) :
    deriv (radialWavefnZ ħ M ω n (-(n : ℤ))) r +
        ((-(n : ℤ) : ℝ) / r) * radialWavefnZ ħ M ω n (-(n : ℤ)) r +
        M * ω / (2 * ħ) * r * radialWavefnZ ħ M ω n (-(n : ℤ)) r = 0 := by
  set α : ℝ := M * ω / (2 * ħ)
  set L := Polynomial.genLaguerre ℝ (-(n : ℤ) : ℝ) n
  have hL_id : (α * r ^ 2) * L.derivative.eval (α * r ^ 2) -
      (n : ℝ) * L.eval (α * r ^ 2) = 0 := by
    have h := congrArg (Polynomial.eval (α * r ^ 2)) (genLaguerre_ladder_down (-(n : ℝ) - 1) n)
    have he1 : -(n : ℝ) - 1 + 1 = (-(n : ℤ) : ℝ) := by simp
    have he2 : (n : ℝ) + (-(n : ℝ) - 1) + 1 = 0 := by ring
    rw [he1, he2] at h
    simpa [L, sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc] using h
  rw [(deriv_radialWavefnZ hħ M ω n (-(n : ℤ)) hr.ne').deriv]; dsimp only [radialWavefnZ]
  have hpow_sub : r ^ (-(n : ℤ) - 1) = r ^ (-(n : ℤ)) * r⁻¹ := zpow_sub_one₀ hr.ne' (-(n : ℤ))
  have hpow_add : r ^ (-(n : ℤ) + 1) = r ^ (-(n : ℤ)) * r := zpow_add_one₀ hr.ne' (-(n : ℤ))
  have hcore : (-(n : ℤ) : ℝ) * r ^ (-(n : ℤ) - 1) * L.eval (α * r ^ 2) -
        α * r ^ (-(n : ℤ) + 1) * L.eval (α * r ^ 2) +
        2 * α * r ^ (-(n : ℤ) + 1) * L.derivative.eval (α * r ^ 2) +
      ((-(n : ℤ) : ℝ) / r) * (r ^ (-(n : ℤ)) * L.eval (α * r ^ 2)) +
      α * r * (r ^ (-(n : ℤ)) * L.eval (α * r ^ 2)) = 0 := by
    rw [hpow_sub, hpow_add]
    have hscaled : 2 * r⁻¹ * r ^ (-(n : ℤ)) *
        ((α * r ^ 2) * L.derivative.eval (α * r ^ 2) - (n : ℝ) * L.eval (α * r ^ 2)) = 0 := by
      rw [hL_id, mul_zero]
    rw [← hscaled]
    push_cast
    field_simp [hr.ne']
    ring
  dsimp only [α, L] at hcore
  simp only [Int.cast_neg, Int.cast_natCast] at hcore ⊢
  linear_combination
    (radNormZ (M * ω / (2 * ħ)) n (-(n : ℤ)) * Real.exp (-M * ω / (4 * ħ) * r ^ 2)) * hcore

end Helpers

public section

/-- Polar `L²` orthonormality `⟨n, m | n', m'⟩ = δ_{n n'} δ_{m m'}` of the symmetric-gauge Landau
eigenfunctions `landauWavefunction ħ M ω n m` on the full domain `-(n : ℤ) ≤ m`, `-(n' : ℤ) ≤ m'`
(`Text.TEX:206-219`, Eqs. 7–8). -/
theorem landauWavefunction_orthonormal {ħ M ω : ℝ} (hħ : 0 < ħ) (hM : 0 < M) (hω : 0 < ω)
    {n n' : ℕ} {m m' : ℤ} (hm : -(n : ℤ) ≤ m) (hm' : -(n' : ℤ) ≤ m') :
    ∫ psi in Set.Ioo 0 (2 * Real.pi),
      ∫ r in Set.Ioi (0 : ℝ),
        (starRingEnd ℂ) (landauWavefunction ħ M ω n m r psi) *
          landauWavefunction ħ M ω n' m' r psi * (r : ℂ) =
      if n = n' ∧ m = m' then 1 else 0 := by
  have hpt (psi r : ℝ) : (starRingEnd ℂ) (landauWavefunction ħ M ω n m r psi) *
        landauWavefunction ħ M ω n' m' r psi * (r : ℂ) =
      Complex.exp (((m' - m : ℤ) : ℂ) * Complex.I * (psi : ℂ)) *
        ((radialWavefnZ ħ M ω n m r * radialWavefnZ ħ M ω n' m' r * r : ℝ) : ℂ) := by
    rw [landauWavefunction_def, landauWavefunction_def]
    simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, map_intCast]
    have hexp : Complex.exp (-Complex.I * (m : ℂ) * (psi : ℂ)) *
        Complex.exp (Complex.I * (m' : ℂ) * (psi : ℂ)) =
        Complex.exp (((m' - m : ℤ) : ℂ) * Complex.I * (psi : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    change (((radialWavefnZ ħ M ω n m r : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (m : ℂ) * (psi : ℂ))) *
        (((radialWavefnZ ħ M ω n' m' r : ℝ) : ℂ) *
          Complex.exp (Complex.I * (m' : ℂ) * (psi : ℂ))) * (r : ℂ) = _
    calc _ = (Complex.exp (-Complex.I * (m : ℂ) * (psi : ℂ)) *
            Complex.exp (Complex.I * (m' : ℂ) * (psi : ℂ))) *
            (((radialWavefnZ ħ M ω n m r : ℝ) : ℂ) *
              ((radialWavefnZ ħ M ω n' m' r : ℝ) : ℂ) * (r : ℂ)) := by ring
      _ = _ := by rw [hexp]; push_cast; ring
  have hinner (psi : ℝ) : (∫ r in Set.Ioi (0 : ℝ),
        (starRingEnd ℂ) (landauWavefunction ħ M ω n m r psi) *
          landauWavefunction ħ M ω n' m' r psi * (r : ℂ)) =
      Complex.exp (((m' - m : ℤ) : ℂ) * Complex.I * (psi : ℂ)) *
        ((∫ r in Set.Ioi (0 : ℝ),
          radialWavefnZ ħ M ω n m r * radialWavefnZ ħ M ω n' m' r * r : ℝ) : ℂ) := by
    simp_rw [hpt psi, integral_const_mul, integral_complex_ofReal]
  simp_rw [hinner, integral_mul_const]
  by_cases hmm : m = m'
  · subst hmm
    rw [show (fun psi : ℝ ↦ Complex.exp (((m - m : ℤ) : ℂ) * Complex.I * (psi : ℂ))) =
        fun _ ↦ 1 from by ext psi; simp,
      setIntegral_const, MeasureTheory.Measure.real, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.pi), Complex.real_smul,
      radial_integral_orthogonalityZ hħ hM hω hm hm']
    by_cases hnn : n = n'
    · subst hnn; simp only [and_self, ↓reduceIte, one_div, Complex.ofReal_inv, Complex.ofReal_mul,
        Complex.ofReal_ofNat]
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    · simp [hnn]
  · rw [integral_Ioo_cexp_int_mul_I (m' - m) (sub_ne_zero.mpr (Ne.symm hmm)), zero_mul]
    simp [hmm]

/-- Polar differential annihilation action `a ⟨r, φ | n + 1, m⟩ = √(n + 1) ⟨r, φ | n, m + 1⟩`
for all `n : ℕ` and `m : ℤ` with `-(n + 1 : ℤ) ≤ m` (`Text.TEX:193`, Eq. 5a). -/
theorem landauDiffA_landauWavefunction_succ {ħ M ω r : ℝ} (hħ : 0 < ħ) (hM : 0 < M)
    (hω : 0 < ω) (hr : 0 < r) {n : ℕ} {m : ℤ} (hm : -(n + 1 : ℤ) ≤ m) (psi : ℝ) :
    landauDiffA ħ M ω (landauWavefunction ħ M ω (n + 1) m) r psi =
      ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) * landauWavefunction ħ M ω n (m + 1) r psi := by
  have hd := (deriv_radialWavefnZ hħ M ω (n + 1) m hr.ne').differentiableAt
  rw [landauWavefunction_eq_radialWavefnZ_fn, landauDiffA_radial_phase hr.ne' m hd psi,
    landauWavefunction_eq_radialWavefnZ_fn]
  have hrad := radial_ladderA_succZ hħ hM hω hr hm
  calc _ = ((-Real.sqrt (ħ / (2 * M * ω)) * (deriv (radialWavefnZ ħ M ω (n + 1) m) r -
            (m : ℝ) / r * radialWavefnZ ħ M ω (n + 1) m r +
            M * ω / (2 * ħ) * r * radialWavefnZ ħ M ω (n + 1) m r) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((m + 1 : ℤ) : ℂ) * (psi : ℂ)) := by push_cast; ring
    _ = _ := by rw [hrad]; push_cast; ring

/-- Polar differential creation action `a† ⟨r, φ | n, m + 1⟩ = √(n + 1) ⟨r, φ | n + 1, m⟩`
for all `n : ℕ` and `m : ℤ` with `-(n + 1 : ℤ) ≤ m` (`Text.TEX:195`, Eq. 5b). -/
theorem landauDiffADag_landauWavefunction {ħ M ω r : ℝ} (hħ : 0 < ħ) (hM : 0 < M)
    (hω : 0 < ω) (hr : 0 < r) {n : ℕ} {m : ℤ} (hm : -(n + 1 : ℤ) ≤ m) (psi : ℝ) :
    landauDiffADag ħ M ω (landauWavefunction ħ M ω n (m + 1)) r psi =
      ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) * landauWavefunction ħ M ω (n + 1) m r psi := by
  have hd := (deriv_radialWavefnZ hħ M ω n (m + 1) hr.ne').differentiableAt
  rw [landauWavefunction_eq_radialWavefnZ_fn, landauDiffADag_radial_phase_succ hr.ne' m hd psi,
    landauWavefunction_eq_radialWavefnZ_fn]
  have hrad := radial_ladderADag_succZ hħ hM hω hr hm
  calc _ = ((Real.sqrt (ħ / (2 * M * ω)) * (deriv (radialWavefnZ ħ M ω n (m + 1)) r +
            ((m + 1 : ℤ) : ℝ) / r * radialWavefnZ ħ M ω n (m + 1) r -
            M * ω / (2 * ħ) * r * radialWavefnZ ħ M ω n (m + 1) r) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (m : ℂ) * (psi : ℂ)) := by push_cast; ring
    _ = _ := by rw [hrad]; push_cast; ring

/-- Polar differential annihilation action `b ⟨r, φ | n, m + 1⟩ = √(n + m + 1) ⟨r, φ | n, m⟩`
for all `n : ℕ` and `m : ℤ` with `-(n : ℤ) ≤ m` (`Text.TEX:196`, Eq. 6a). -/
theorem landauDiffB_landauWavefunction_succ {ħ M ω r : ℝ} (hħ : 0 < ħ) (hM : 0 < M)
    (hω : 0 < ω) (hr : 0 < r) {n : ℕ} {m : ℤ} (hm : -(n : ℤ) ≤ m) (psi : ℝ) :
    landauDiffB ħ M ω (landauWavefunction ħ M ω n (m + 1)) r psi =
      ((Real.sqrt ((n : ℝ) + (m : ℝ) + 1) : ℝ) : ℂ) * landauWavefunction ħ M ω n m r psi := by
  have hd := (deriv_radialWavefnZ hħ M ω n (m + 1) hr.ne').differentiableAt
  rw [landauWavefunction_eq_radialWavefnZ_fn, landauDiffB_radial_phase_succ hr.ne' m hd psi,
    landauWavefunction_eq_radialWavefnZ_fn]
  have hrad := radial_ladderB_succZ hħ hM hω hr hm
  calc _ = ((Real.sqrt (ħ / (2 * M * ω)) * (deriv (radialWavefnZ ħ M ω n (m + 1)) r +
            ((m + 1 : ℤ) : ℝ) / r * radialWavefnZ ħ M ω n (m + 1) r +
            M * ω / (2 * ħ) * r * radialWavefnZ ħ M ω n (m + 1) r) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (m : ℂ) * (psi : ℂ)) := by push_cast; ring
    _ = _ := by rw [hrad]; push_cast; ring

/-- Boundary polar annihilation action `b ⟨r, φ | n, -n⟩ = 0` (`Text.TEX:196`, Eq. 6a at
`m = -n`). -/
theorem landauDiffB_landauWavefunction_lowest {ħ M ω r : ℝ} (hħ : 0 < ħ) (hr : 0 < r)
    (n : ℕ) (psi : ℝ) :
    landauDiffB ħ M ω (landauWavefunction ħ M ω n (-(n : ℤ))) r psi = 0 := by
  have hd := (deriv_radialWavefnZ hħ M ω n (-(n : ℤ)) hr.ne').differentiableAt
  rw [landauWavefunction_eq_radialWavefnZ_fn, landauDiffB_radial_phase hr.ne' (-(n : ℤ)) hd psi,
    Int.cast_neg, radial_ladderB_lowestZ hħ hr n, Complex.ofReal_zero, mul_zero]

/-- Polar differential creation action `b† ⟨r, φ | n, m⟩ = √(n + m + 1) ⟨r, φ | n, m + 1⟩`
for all `n : ℕ` and `m : ℤ` with `-(n : ℤ) ≤ m` (`Text.TEX:198`, Eq. 6b). -/
theorem landauDiffBDag_landauWavefunction {ħ M ω r : ℝ} (hħ : 0 < ħ) (hM : 0 < M)
    (hω : 0 < ω) (hr : 0 < r) {n : ℕ} {m : ℤ} (hm : -(n : ℤ) ≤ m) (psi : ℝ) :
    landauDiffBDag ħ M ω (landauWavefunction ħ M ω n m) r psi =
      ((Real.sqrt ((n : ℝ) + (m : ℝ) + 1) : ℝ) : ℂ) *
        landauWavefunction ħ M ω n (m + 1) r psi := by
  have hd := (deriv_radialWavefnZ hħ M ω n m hr.ne').differentiableAt
  rw [landauWavefunction_eq_radialWavefnZ_fn, landauDiffBDag_radial_phase hr.ne' m hd psi,
    landauWavefunction_eq_radialWavefnZ_fn]
  have hrad := radial_ladderBDagZ hħ hM hω hr hm
  calc _ = ((-Real.sqrt (ħ / (2 * M * ω)) * (deriv (radialWavefnZ ħ M ω n m) r -
            (m : ℝ) / r * radialWavefnZ ħ M ω n m r -
            M * ω / (2 * ħ) * r * radialWavefnZ ħ M ω n m r) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((m + 1 : ℤ) : ℂ) * (psi : ℂ)) := by push_cast; ring
    _ = _ := by rw [hrad]; push_cast; ring

/-- General Landau Hamiltonian eigenvalue identity `H ⟨r, φ | n, m⟩ = Eₙ ⟨r, φ | n, m⟩` for
all `n : ℕ` and `m : ℤ` with `-(n : ℤ) ≤ m` (`Text.TEX:167`, Eq. 1). -/
theorem landauHamiltonianDiff_landauWavefunction {ħ M ω r : ℝ} (hħ : 0 < ħ) (hM : 0 < M)
    (hω : 0 < ω) (hr : 0 < r) {n : ℕ} {m : ℤ} (hm : -(n : ℤ) ≤ m) (psi : ℝ) :
    landauHamiltonianDiff ħ M ω (landauWavefunction ħ M ω n m) r psi =
      ((landauEnergy ħ ω n : ℝ) : ℂ) * landauWavefunction ħ M ω n m r psi := by
  cases n with
  | zero =>
    have ha (r' t : ℝ) (hr' : 0 < r') :
        landauDiffA ħ M ω (landauWavefunction ħ M ω 0 m) r' t = 0 := by
      have hd := (deriv_radialWavefnZ hħ M ω 0 m hr'.ne').differentiableAt
      rw [landauWavefunction_eq_radialWavefnZ_fn, landauDiffA_radial_phase hr'.ne' m hd t]
      have hz : deriv (radialWavefnZ ħ M ω 0 m) r' - (m : ℝ) / r' * radialWavefnZ ħ M ω 0 m r' +
          M * ω / (2 * ħ) * r' * radialWavefnZ ħ M ω 0 m r' = 0 := by
        rw [(deriv_radialWavefnZ hħ M ω 0 m hr'.ne').deriv]; dsimp [radialWavefnZ]
        simp only [Polynomial.genLaguerre_zero, Polynomial.derivative_one, Polynomial.eval_one,
          Polynomial.eval_zero, mul_zero, add_zero]
        have hm_pow : (m : ℝ) * r' ^ (m - 1) - (m : ℝ) / r' * r' ^ m = 0 := by
          rw [zpow_sub_one₀ hr'.ne' m]; field_simp [hr'.ne']; ring
        rw [zpow_add_one₀ hr'.ne' m]
        linear_combination
          (radNormZ (M * ω / (2 * ħ)) 0 m * Real.exp (-M * ω / (4 * ħ) * r' ^ 2)) * hm_pow
      rw [hz, Complex.ofReal_zero, mul_zero]
    have hDr : deriv (fun r' ↦ landauDiffA ħ M ω (landauWavefunction ħ M ω 0 m) r' psi) r = 0 :=
      (Filter.EventuallyEq.deriv_eq (by
        filter_upwards [Ioi_mem_nhds hr] with r' hr'; exact ha r' psi hr')).trans (deriv_const _ _)
    have hDphi : deriv (fun t ↦ landauDiffA ħ M ω (landauWavefunction ħ M ω 0 m) r t) psi = 0 := by
      rw [show (fun t ↦ landauDiffA ħ M ω (landauWavefunction ħ M ω 0 m) r t) = fun _ ↦ 0 from
        funext fun t ↦ ha r t hr, deriv_const]
    simp only [landauHamiltonianDiff_def, landauDiffADag_def, landauEnergy_def]
    rw [hDr, hDphi, ha r psi hr]; push_cast; ring
  | succ k =>
    set c : ℝ := Real.sqrt (k + 1 : ℝ)
    set g : ℝ → ℝ := fun r' ↦ c * radialWavefnZ ħ M ω k (m + 1) r'
    have hm_succ : -(k + 1 : ℤ) ≤ m := by omega
    have ha_eq (r' t : ℝ) (hr' : 0 < r') :
        landauDiffA ħ M ω (landauWavefunction ħ M ω (k + 1) m) r' t =
          ((g r' : ℝ) : ℂ) * Complex.exp (Complex.I * ((m + 1 : ℤ) : ℂ) * (t : ℂ)) := by
      rw [landauDiffA_landauWavefunction_succ hħ hM hω hr' hm_succ t,
        landauWavefunction_eq_radialWavefnZ_fn]; dsimp [g, c]; push_cast; ring
    have haDag_eq :
        landauDiffADag ħ M ω (landauDiffA ħ M ω (landauWavefunction ħ M ω (k + 1) m)) r psi =
          landauDiffADag ħ M ω (fun (r' t : ℝ) ↦ ((g r' : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((m + 1 : ℤ) : ℂ) * (t : ℂ))) r psi := by
      simp only [landauDiffADag_def]
      rw [Filter.EventuallyEq.deriv_eq (by
            filter_upwards [Ioi_mem_nhds hr] with r' hr'; exact ha_eq r' psi hr'),
        show (fun t : ℝ ↦ landauDiffA ħ M ω (landauWavefunction ħ M ω (k + 1) m) r t) =
          fun t : ℝ ↦ ((g r : ℝ) : ℂ) * Complex.exp (Complex.I * ((m + 1 : ℤ) : ℂ) * (t : ℂ))
          from funext fun t ↦ ha_eq r t hr, ha_eq r psi hr]
    have hd_g := (deriv_radialWavefnZ hħ M ω k (m + 1) hr.ne').differentiableAt.const_mul c
    rw [landauHamiltonianDiff_def, haDag_eq, landauDiffADag_radial_phase_succ hr.ne' m hd_g psi,
      landauWavefunction_eq_radialWavefnZ_fn]
    have hcomb_real : Real.sqrt (ħ / (2 * M * ω)) * (deriv g r +
        ((m + 1 : ℤ) : ℝ) / r * g r - M * ω / (2 * ħ) * r * g r) =
        ((k + 1 : ℕ) : ℝ) * radialWavefnZ ħ M ω (k + 1) m r := by
      rw [((deriv_radialWavefnZ hħ M ω k (m + 1) hr.ne').differentiableAt.hasDerivAt.const_mul
        c).deriv]
      dsimp only [g]
      rw [show Real.sqrt (ħ / (2 * M * ω)) * (c * deriv (radialWavefnZ ħ M ω k (m + 1)) r +
            ((m + 1 : ℤ) : ℝ) / r * (c * radialWavefnZ ħ M ω k (m + 1) r) -
            M * ω / (2 * ħ) * r * (c * radialWavefnZ ħ M ω k (m + 1) r)) =
          c * (Real.sqrt (ħ / (2 * M * ω)) * (deriv (radialWavefnZ ħ M ω k (m + 1)) r +
            ((m + 1 : ℤ) : ℝ) / r * radialWavefnZ ħ M ω k (m + 1) r -
            M * ω / (2 * ħ) * r * radialWavefnZ ħ M ω k (m + 1) r)) by ring,
        radial_ladderADag_succZ hħ hM hω hr hm_succ, ← mul_assoc]
      dsimp only [c]; rw [Real.mul_self_sqrt (by positivity)]; push_cast; ring
    calc _ = ((ħ * ω : ℝ) : ℂ) * (((Real.sqrt (ħ / (2 * M * ω)) * (deriv g r +
            ((m + 1 : ℤ) : ℝ) / r * g r - M * ω / (2 * ħ) * r * g r) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (m : ℂ) * (psi : ℂ)) +
          (1 / 2 : ℂ) * (((radialWavefnZ ħ M ω (k + 1) m r : ℝ) : ℂ) *
            Complex.exp (Complex.I * (m : ℂ) * (psi : ℂ)))) := by
          dsimp only [g]; push_cast; ring
      _ = _ := by rw [hcomb_real, landauEnergy_def]; push_cast; ring

end

end

end Papers.arxiv_1404_3838
