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
public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.HilbertBasis
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Landau Levels and Schwinger `su(2)` Representation (`arXiv:1404.3838v1`, Sections 2–3)

Formalization of Sections 2 and 3 (`Text.TEX:157-263`, Eqs. 1–11) of A. Dehghani and B. Mojaveri,
*Generalized `su(2)` coherent states for the Landau levels and their nonclassical properties*:
* Polar-coordinate Weyl–Heisenberg commutation relations `[a, a†] = 1`, `[b, b†] = 1`, and
  `[a, b†] = [a†, b] = [a, b] = [a†, b†] = 0` (Eq. 4), the alternative Hamiltonian form
  `H = ħ ω (b† b + 1/2) - ω L₃`, and rotational symmetry `[H, L₃] = 0`.
* Lowest Landau level eigenstates `a ⟨r, φ | 0, m⟩ = 0` and
  `H ⟨r, φ | 0, m⟩ = (ħ ω / 2) ⟨r, φ | 0, m⟩`, angular momentum eigenvalues
  `L₃ ⟨r, φ | n, m⟩ = ħ m ⟨r, φ | n, m⟩`, and polar `L²` normalization
  `∫_0^{2π} ∫_0^∞ |⟨r, φ | 0, m⟩|² r dr dφ = 1` (Eqs. 1, 5a, 7, 8).
* Two-mode Fock-space ladder actions (Eqs. 5–6), Schwinger `su(2)` Lie algebra commutation
  relations `[K₊, K₋] = 2 K₃` and `[K₃, K±] = ± K±` (Eq. 10), matrix elements on `|n - k, -n + 2k⟩`
  (Eq. 11), adjointness relations, and an unconditional non-vacuity witness.
-/

namespace Papers.arxiv_1404_3838

open scoped InnerProductSpace ComplexConjugate
open RepresentationTheory.SU2.SchwingerBoson

noncomputable section

section CalculusHelpers

private lemma partialR_eq_fderiv {ψ : ℝ → ℝ → ℂ} {r φ : ℝ}
    (hψ : DifferentiableAt ℝ (Function.uncurry ψ) (r, φ)) :
    deriv (fun r' ↦ ψ r' φ) r = fderiv ℝ (Function.uncurry ψ) (r, φ) (1, 0) := by
  have hline : HasDerivAt (fun r' : ℝ ↦ (r', φ)) (1, 0) r := by
    rw [hasDerivAt_iff_hasFDerivAt]
    convert (hasDerivAt_id' r).hasFDerivAt.prodMk (hasDerivAt_const r φ).hasFDerivAt
    ext <;> simp
  exact (hψ.hasFDerivAt.comp_hasDerivAt r hline).deriv

private lemma partialPhi_eq_fderiv {ψ : ℝ → ℝ → ℂ} {r φ : ℝ}
    (hψ : DifferentiableAt ℝ (Function.uncurry ψ) (r, φ)) :
    deriv (fun φ' ↦ ψ r φ') φ = fderiv ℝ (Function.uncurry ψ) (r, φ) (0, 1) := by
  have hline : HasDerivAt (fun φ' : ℝ ↦ (r, φ')) (0, 1) φ := by
    rw [hasDerivAt_iff_hasFDerivAt]
    convert (hasDerivAt_const φ r).hasFDerivAt.prodMk (hasDerivAt_id' φ).hasFDerivAt
    ext <;> simp
  exact (hψ.hasFDerivAt.comp_hasDerivAt φ hline).deriv

private lemma contDiff_partialDir {n : ℕ} {ψ : ℝ → ℝ → ℂ}
    (hψ : ContDiff ℝ (n + 1 : ℕ) (Function.uncurry ψ)) (v : ℝ × ℝ) :
    ContDiff ℝ (n : ℕ) (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry ψ) p v) :=
  ((ContinuousLinearMap.apply ℝ ℂ v).contDiff).comp (contDiff_succ_iff_fderiv.mp hψ).2.2

private lemma contDiff_partialR {n : ℕ} {ψ : ℝ → ℝ → ℂ}
    (hψ : ContDiff ℝ (n + 1 : ℕ) (Function.uncurry ψ)) :
    ContDiff ℝ (n : ℕ) (Function.uncurry fun r φ ↦ deriv (fun r' ↦ ψ r' φ) r) := by
  have heq :
      (Function.uncurry fun r φ ↦ deriv (fun r' ↦ ψ r' φ) r) =
        fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry ψ) p (1, 0) := by
    ext ⟨r, φ⟩
    exact partialR_eq_fderiv ((hψ.differentiable (by simp)).differentiableAt)
  rw [heq]
  exact contDiff_partialDir hψ (1, 0)

private lemma contDiff_partialPhi {n : ℕ} {ψ : ℝ → ℝ → ℂ}
    (hψ : ContDiff ℝ (n + 1 : ℕ) (Function.uncurry ψ)) :
    ContDiff ℝ (n : ℕ) (Function.uncurry fun r φ ↦ deriv (fun φ' ↦ ψ r φ') φ) := by
  have heq :
      (Function.uncurry fun r φ ↦ deriv (fun φ' ↦ ψ r φ') φ) =
        fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry ψ) p (0, 1) := by
    ext ⟨r, φ⟩
    exact partialPhi_eq_fderiv ((hψ.differentiable (by simp)).differentiableAt)
  rw [heq]
  exact contDiff_partialDir hψ (0, 1)

private lemma partialR_partialPhi_comm {ψ : ℝ → ℝ → ℂ}
    (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) (r φ : ℝ) :
    deriv (fun r' ↦ deriv (fun φ' ↦ ψ r' φ') φ) r =
      deriv (fun φ' ↦ deriv (fun r' ↦ ψ r' φ') r) φ := by
  have h1 := contDiff_partialPhi (n := 1) hψ
  have h2 := contDiff_partialR (n := 1) hψ
  have hdiffF : Differentiable ℝ (fderiv ℝ (Function.uncurry ψ)) :=
    ((contDiff_succ_iff_fderiv.mp hψ).2.2).differentiable one_ne_zero
  have hstep (v w : ℝ × ℝ) :
      fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry ψ) p v) (r, φ) w =
        fderiv ℝ (fderiv ℝ (Function.uncurry ψ)) (r, φ) w v := by
    have hclm :=
      ((ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt).comp (r, φ)
        (hdiffF.differentiableAt.hasFDerivAt)
    exact DFunLike.congr_fun hclm.fderiv w
  have heq1 :
      deriv (fun r' ↦ deriv (fun φ' ↦ ψ r' φ') φ) r =
        fderiv ℝ (fderiv ℝ (Function.uncurry ψ)) (r, φ) (1, 0) (0, 1) := by
    rw [partialR_eq_fderiv (h1.differentiable one_ne_zero).differentiableAt]
    have hc : (Function.uncurry fun r' φ' ↦ deriv (fun φ'' ↦ ψ r' φ'') φ') =
        fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry ψ) p (0, 1) := by
      ext ⟨r', φ'⟩; exact partialPhi_eq_fderiv ((hψ.differentiable (by simp)).differentiableAt)
    rw [hc, hstep]
  have heq2 :
      deriv (fun φ' ↦ deriv (fun r' ↦ ψ r' φ') r) φ =
        fderiv ℝ (fderiv ℝ (Function.uncurry ψ)) (r, φ) (0, 1) (1, 0) := by
    rw [partialPhi_eq_fderiv (h2.differentiable one_ne_zero).differentiableAt]
    have hc : (Function.uncurry fun r' φ' ↦ deriv (fun r'' ↦ ψ r'' φ') r') =
        fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry ψ) p (1, 0) := by
      ext ⟨r', φ'⟩; exact partialR_eq_fderiv ((hψ.differentiable (by simp)).differentiableAt)
    rw [hc, hstep]
  rw [heq1, heq2]
  exact (hψ.contDiffAt.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)

private lemma partialR_exp_mul (s : ℂ) {g : ℝ → ℝ → ℂ} {r φ : ℝ}
    (hg : DifferentiableAt ℝ (Function.uncurry g) (r, φ)) :
    deriv (fun r' ↦ Complex.exp (s * Complex.I * (φ : ℂ)) * g r' φ) r =
      Complex.exp (s * Complex.I * (φ : ℂ)) * deriv (fun r' ↦ g r' φ) r :=
  ((hg.comp r (differentiableAt_id.prodMk (differentiableAt_const φ))).hasDerivAt.const_mul
    (Complex.exp (s * Complex.I * (φ : ℂ)))).deriv

private lemma partialPhi_exp_mul (s : ℂ) {g : ℝ → ℝ → ℂ} {r φ : ℝ}
    (hg : DifferentiableAt ℝ (Function.uncurry g) (r, φ)) :
    deriv (fun φ' : ℝ ↦ Complex.exp (s * Complex.I * (φ' : ℂ)) * g r φ') φ =
      Complex.exp (s * Complex.I * (φ : ℂ)) *
        (s * Complex.I * g r φ + deriv (fun φ' ↦ g r φ') φ) := by
  have hgφ : DifferentiableAt ℝ (fun φ' : ℝ ↦ g r φ') φ :=
    hg.comp φ ((differentiableAt_const r).prodMk differentiableAt_id)
  have hexp :
      HasDerivAt (fun φ' : ℝ ↦ Complex.exp (s * Complex.I * (φ' : ℂ)))
        (Complex.exp (s * Complex.I * (φ : ℂ)) * (s * Complex.I)) φ := by
    simpa [mul_one] using ((Complex.ofRealCLM.hasDerivAt).const_mul (s * Complex.I)).cexp
  have hmul :
      HasDerivAt (fun φ' : ℝ ↦ Complex.exp (s * Complex.I * (φ' : ℂ)) * g r φ')
        (Complex.exp (s * Complex.I * (φ : ℂ)) * (s * Complex.I) * g r φ +
          Complex.exp (s * Complex.I * (φ : ℂ)) * deriv (fun φ' ↦ g r φ') φ) φ :=
    hexp.mul hgφ.hasDerivAt
  rw [hmul.deriv]; ring

private def polarComb (ψ : ℝ → ℝ → ℂ) (s₁ s₂ : ℂ) (r φ : ℝ) : ℂ :=
  deriv (fun r' ↦ ψ r' φ) r +
    s₁ * ((Complex.I / (r : ℂ)) * deriv (fun φ' ↦ ψ r φ') φ) +
    s₂ * ((r : ℂ) * ψ r φ)

private def polarOp (ħ M ω : ℝ) (ε s₁ s₂ : ℂ) (ψ : ℝ → ℝ → ℂ) (r φ : ℝ) : ℂ :=
  ε * Complex.exp (s₁ * Complex.I * (φ : ℂ)) *
    ((Real.sqrt (ħ / (2 * M * ω)) : ℝ) : ℂ) * polarComb ψ s₁ s₂ r φ

private lemma landauDiffA_eq_polarOp (ħ M ω : ℝ) :
    landauDiffA ħ M ω = polarOp ħ M ω (-1) 1 ((M * ω / (2 * ħ) : ℝ) : ℂ) := by
  ext ψ r φ; simp only [landauDiffA_def, polarOp, polarComb, one_mul, Complex.ofReal_mul]; ring

private lemma landauDiffADag_eq_polarOp (ħ M ω : ℝ) :
    landauDiffADag ħ M ω = polarOp ħ M ω 1 (-1) (-((M * ω / (2 * ħ) : ℝ) : ℂ)) := by
  ext ψ r φ
  simp only [landauDiffADag_def, polarOp, polarComb, one_mul, neg_one_mul, Complex.ofReal_mul]
  ring

private lemma landauDiffB_eq_polarOp (ħ M ω : ℝ) :
    landauDiffB ħ M ω = polarOp ħ M ω 1 (-1) ((M * ω / (2 * ħ) : ℝ) : ℂ) := by
  ext ψ r φ
  simp only [landauDiffB_def, polarOp, polarComb, one_mul, neg_one_mul, Complex.ofReal_mul]
  ring

private lemma landauDiffBDag_eq_polarOp (ħ M ω : ℝ) :
    landauDiffBDag ħ M ω = polarOp ħ M ω (-1) 1 (-((M * ω / (2 * ħ) : ℝ) : ℂ)) := by
  ext ψ r φ; simp only [landauDiffBDag_def, polarOp, polarComb, one_mul, Complex.ofReal_mul]; ring

private lemma differentiableAt_polarComb {ψ : ℝ → ℝ → ℂ}
    (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) {r : ℝ} (hr : r ≠ 0) (φ : ℝ) (s₁ s₂ : ℂ) :
    DifferentiableAt ℝ (Function.uncurry (polarComb ψ s₁ s₂)) (r, φ) := by
  have hDr :
      DifferentiableAt ℝ (Function.uncurry fun r' φ' ↦ deriv (fun r'' ↦ ψ r'' φ') r') (r, φ) :=
    ((contDiff_partialR (n := 1) hψ).differentiable one_ne_zero).differentiableAt
  have hDφ :
      DifferentiableAt ℝ (Function.uncurry fun r' φ' ↦ deriv (fun φ'' ↦ ψ r' φ'') φ') (r, φ) :=
    ((contDiff_partialPhi (n := 1) hψ).differentiable one_ne_zero).differentiableAt
  have hψ0 : DifferentiableAt ℝ (Function.uncurry ψ) (r, φ) :=
    (hψ.differentiable (by simp)).differentiableAt
  have hr1 : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ (p.1 : ℂ)) (r, φ) :=
    Complex.ofRealCLM.differentiableAt.comp (r, φ) differentiableAt_fst
  have hinv : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ Complex.I / (p.1 : ℂ)) (r, φ) := by
    simpa [div_eq_mul_inv] using (hr1.inv (Complex.ofReal_ne_zero.mpr hr)).const_mul Complex.I
  exact (hDr.add ((hinv.mul hDφ).const_mul s₁)).add ((hr1.mul hψ0).const_mul s₂)

private lemma partialR_polarComb {ψ : ℝ → ℝ → ℂ}
    (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) {r : ℝ} (hr : r ≠ 0) (φ : ℝ) (s₁ s₂ : ℂ) :
    deriv (fun r' ↦ polarComb ψ s₁ s₂ r' φ) r =
      deriv (fun r' ↦ deriv (fun r'' ↦ ψ r'' φ) r') r +
        s₁ * (-(Complex.I / (r : ℂ) ^ 2) * deriv (fun φ' ↦ ψ r φ') φ +
          (Complex.I / (r : ℂ)) * deriv (fun r' ↦ deriv (fun φ' ↦ ψ r' φ') φ) r) +
        s₂ * (ψ r φ + (r : ℂ) * deriv (fun r' ↦ ψ r' φ) r) := by
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hDr : DifferentiableAt ℝ (fun r' ↦ deriv (fun r'' ↦ ψ r'' φ) r') r :=
    (((contDiff_partialR (n := 1) hψ).differentiable one_ne_zero).differentiableAt).comp r
      (differentiableAt_id.prodMk (differentiableAt_const φ))
  have hDφ_at : DifferentiableAt ℝ (fun r' ↦ deriv (fun φ' ↦ ψ r' φ') φ) r :=
    (((contDiff_partialPhi (n := 1) hψ).differentiable one_ne_zero).differentiableAt).comp r
      (differentiableAt_id.prodMk (differentiableAt_const φ))
  have hψ_at : DifferentiableAt ℝ (fun r' ↦ ψ r' φ) r :=
    ((hψ.differentiable (by simp)).differentiableAt).comp r
      (differentiableAt_id.prodMk (differentiableAt_const φ))
  have hinv_d :
      HasDerivAt (fun r' : ℝ ↦ Complex.I / (r' : ℂ)) (-(Complex.I / (r : ℂ) ^ 2)) r := by
    simpa [div_eq_mul_inv] using
      ((Complex.ofRealCLM.hasDerivAt.inv hrc).const_mul Complex.I)
  have htot :
      HasDerivAt (fun r' : ℝ ↦ polarComb ψ s₁ s₂ r' φ)
        (deriv (fun r' ↦ deriv (fun r'' ↦ ψ r'' φ) r') r +
          s₁ * (-(Complex.I / (r : ℂ) ^ 2) * deriv (fun φ' ↦ ψ r φ') φ +
            (Complex.I / (r : ℂ)) * deriv (fun r' ↦ deriv (fun φ' ↦ ψ r' φ') φ) r) +
          s₂ * (Complex.ofRealCLM 1 * ψ r φ +
            Complex.ofRealCLM r * deriv (fun r' ↦ ψ r' φ) r)) r :=
    (hDr.hasDerivAt.add ((hinv_d.mul hDφ_at.hasDerivAt).const_mul s₁)).add
      ((Complex.ofRealCLM.hasDerivAt.mul hψ_at.hasDerivAt).const_mul s₂)
  rw [htot.deriv]
  simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul]

private lemma partialPhi_polarComb {ψ : ℝ → ℝ → ℂ}
    (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) (r φ : ℝ) (s₁ s₂ : ℂ) :
    deriv (fun φ' ↦ polarComb ψ s₁ s₂ r φ') φ =
      deriv (fun φ' ↦ deriv (fun r' ↦ ψ r' φ') r) φ +
        s₁ * ((Complex.I / (r : ℂ)) * deriv (fun φ' ↦ deriv (fun φ'' ↦ ψ r φ'') φ') φ) +
        s₂ * ((r : ℂ) * deriv (fun φ' ↦ ψ r φ') φ) := by
  have hDr : DifferentiableAt ℝ (fun φ' ↦ deriv (fun r' ↦ ψ r' φ') r) φ :=
    (((contDiff_partialR (n := 1) hψ).differentiable one_ne_zero).differentiableAt).comp φ
      ((differentiableAt_const r).prodMk differentiableAt_id)
  have hDφ_at :=
    (((contDiff_partialPhi (n := 1) hψ).differentiable one_ne_zero).differentiableAt).comp φ
      ((differentiableAt_const r).prodMk differentiableAt_id)
  have hψ_at := ((hψ.differentiable (by simp)).differentiableAt).comp φ
    ((differentiableAt_const r).prodMk differentiableAt_id)
  have htot :=
    (hDr.hasDerivAt.add ((hDφ_at.hasDerivAt.const_mul (Complex.I / (r : ℂ))).const_mul s₁)).add
      ((hψ_at.hasDerivAt.const_mul (r : ℂ)).const_mul s₂)
  simp only [polarComb]
  exact htot.deriv

private lemma polarOp_comp {ħ M ω r φ : ℝ} (hr : r ≠ 0)
    {ψ : ℝ → ℝ → ℂ} (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) (ε' s₁' s₂' ε s₁ s₂ : ℂ) :
    polarOp ħ M ω ε' s₁' s₂' (polarOp ħ M ω ε s₁ s₂ ψ) r φ =
      ε' * ε * Complex.exp ((s₁' + s₁) * Complex.I * (φ : ℂ)) *
        ((Real.sqrt (ħ / (2 * M * ω)) : ℝ) : ℂ) ^ 2 *
        (deriv (fun r' ↦ deriv (fun r'' ↦ ψ r'' φ) r') r +
          s₁ * (-(Complex.I / (r : ℂ) ^ 2) * deriv (fun φ' ↦ ψ r φ') φ +
            (Complex.I / (r : ℂ)) * deriv (fun φ' ↦ deriv (fun r' ↦ ψ r' φ') r) φ) +
          s₂ * (ψ r φ + (r : ℂ) * deriv (fun r' ↦ ψ r' φ) r) +
          s₁' * (Complex.I / (r : ℂ)) *
            (s₁ * Complex.I * polarComb ψ s₁ s₂ r φ +
              (deriv (fun φ' ↦ deriv (fun r' ↦ ψ r' φ') r) φ +
                s₁ * ((Complex.I / (r : ℂ)) * deriv (fun φ' ↦ deriv (fun φ'' ↦ ψ r φ'') φ') φ) +
                s₂ * ((r : ℂ) * deriv (fun φ' ↦ ψ r φ') φ))) +
          s₂' * (r : ℂ) * polarComb ψ s₁ s₂ r φ) := by
  let c : ℂ := ((Real.sqrt (ħ / (2 * M * ω)) : ℝ) : ℂ)
  let g : ℝ → ℝ → ℂ := fun r' φ' ↦ ε * c * polarComb ψ s₁ s₂ r' φ'
  have hfn :
      polarOp ħ M ω ε s₁ s₂ ψ =
        fun r' (φ' : ℝ) ↦ Complex.exp (s₁ * Complex.I * (φ' : ℂ)) * g r' φ' := by
    ext r' φ'; simp only [polarOp, g, c]; ring
  have hg : DifferentiableAt ℝ (Function.uncurry g) (r, φ) :=
    (differentiableAt_polarComb hψ hr φ s₁ s₂).const_mul (ε * c)
  have hDr_g : deriv (fun r' ↦ g r' φ) r = ε * c * deriv (fun r' ↦ polarComb ψ s₁ s₂ r' φ) r :=
    (((differentiableAt_polarComb hψ hr φ s₁ s₂).comp r
      (differentiableAt_id.prodMk (differentiableAt_const φ))).hasDerivAt.const_mul (ε * c)).deriv
  have hDφ_g : deriv (fun φ' ↦ g r φ') φ = ε * c * deriv (fun φ' ↦ polarComb ψ s₁ s₂ r φ') φ :=
    (((differentiableAt_polarComb hψ hr φ s₁ s₂).comp φ
      ((differentiableAt_const r).prodMk differentiableAt_id)).hasDerivAt.const_mul (ε * c)).deriv
  rw [hfn]
  simp only [polarOp, polarComb]
  rw [partialR_exp_mul s₁ hg, partialPhi_exp_mul s₁ hg, hDr_g, hDφ_g,
    partialR_polarComb hψ hr φ s₁ s₂, partialPhi_polarComb hψ r φ s₁ s₂,
    partialR_partialPhi_comm hψ r φ]
  have hexp :
      Complex.exp (s₁' * Complex.I * (φ : ℂ)) * Complex.exp (s₁ * Complex.I * (φ : ℂ)) =
        Complex.exp ((s₁' + s₁) * Complex.I * (φ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  simp only [g, c, polarComb]
  rw [← hexp]
  ring

private lemma landauDiffADag_comp_landauDiffA_eq {ħ M ω r φ : ℝ}
    (hħ : 0 < ħ) (hM : 0 < M) (hω : 0 < ω) (hr : r ≠ 0)
    {ψ : ℝ → ℝ → ℂ} (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) :
    landauDiffADag ħ M ω (landauDiffA ħ M ω ψ) r φ =
      -((ħ / (2 * M * ω) : ℝ) : ℂ) *
        (deriv (fun r' ↦ deriv (fun r'' ↦ ψ r'' φ) r') r +
          (1 / (r : ℂ)) * deriv (fun r' ↦ ψ r' φ) r +
          (1 / (r : ℂ) ^ 2) * deriv (fun φ' ↦ deriv (fun φ'' ↦ ψ r φ'') φ') φ +
          2 * ((M * ω / (2 * ħ) : ℝ) : ℂ) * ψ r φ -
          2 * ((M * ω / (2 * ħ) : ℝ) : ℂ) * Complex.I * deriv (fun φ' ↦ ψ r φ') φ -
          ((M * ω / (2 * ħ) : ℝ) : ℂ) ^ 2 * (r : ℂ) ^ 2 * ψ r φ) := by
  rw [landauDiffADag_eq_polarOp, landauDiffA_eq_polarOp, polarOp_comp hr hψ]
  have hc2 : ((Real.sqrt (ħ / (2 * M * ω)) : ℝ) : ℂ) ^ 2 = ((ħ / (2 * M * ω) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, sq, Real.mul_self_sqrt (by positivity)]
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hexp0 : Complex.exp (((-1 : ℂ) + 1) * Complex.I * (φ : ℂ)) = 1 := by simp
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  rw [hc2, hexp0]; simp only [polarComb, one_mul, neg_mul]
  field_simp [hrc]
  ring_nf
  simp only [Complex.I_sq, hI3]
  ring

private lemma landauDiffBDag_comp_landauDiffB_eq {ħ M ω r φ : ℝ}
    (hħ : 0 < ħ) (hM : 0 < M) (hω : 0 < ω) (hr : r ≠ 0)
    {ψ : ℝ → ℝ → ℂ} (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) :
    landauDiffBDag ħ M ω (landauDiffB ħ M ω ψ) r φ =
      -((ħ / (2 * M * ω) : ℝ) : ℂ) *
        (deriv (fun r' ↦ deriv (fun r'' ↦ ψ r'' φ) r') r +
          (1 / (r : ℂ)) * deriv (fun r' ↦ ψ r' φ) r +
          (1 / (r : ℂ) ^ 2) * deriv (fun φ' ↦ deriv (fun φ'' ↦ ψ r φ'') φ') φ +
          2 * ((M * ω / (2 * ħ) : ℝ) : ℂ) * ψ r φ +
          2 * ((M * ω / (2 * ħ) : ℝ) : ℂ) * Complex.I * deriv (fun φ' ↦ ψ r φ') φ -
          ((M * ω / (2 * ħ) : ℝ) : ℂ) ^ 2 * (r : ℂ) ^ 2 * ψ r φ) := by
  rw [landauDiffBDag_eq_polarOp, landauDiffB_eq_polarOp, polarOp_comp hr hψ]
  have hc2 : ((Real.sqrt (ħ / (2 * M * ω)) : ℝ) : ℂ) ^ 2 = ((ħ / (2 * M * ω) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, sq, Real.mul_self_sqrt (by positivity)]
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hexp0 : Complex.exp ((1 + (-1 : ℂ)) * Complex.I * (φ : ℂ)) = 1 := by simp
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  rw [hc2, hexp0]; simp only [polarComb, one_mul, neg_mul]
  field_simp [hrc]
  ring_nf
  simp only [Complex.I_sq, hI3]
  ring

end CalculusHelpers

public section

/-! ### 1. Polar-Coordinate Weyl–Heisenberg Commutation Relations (`Text.TEX:158-205`, Eqs. 1–4) -/

/-- Canonical Weyl–Heisenberg commutation relation `[a, a†] ψ = ψ` in polar coordinates
(`Text.TEX:189`, Eq. 4a). -/
theorem landauDiffA_comm_landauDiffADag {ħ M ω r φ : ℝ}
    (hħ : 0 < ħ) (hM : 0 < M) (hω : 0 < ω) (hr : r ≠ 0)
    {ψ : ℝ → ℝ → ℂ} (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) :
    landauDiffA ħ M ω (landauDiffADag ħ M ω ψ) r φ -
      landauDiffADag ħ M ω (landauDiffA ħ M ω ψ) r φ = ψ r φ := by
  rw [landauDiffA_eq_polarOp, landauDiffADag_eq_polarOp, polarOp_comp hr hψ, polarOp_comp hr hψ]
  have hc2 : ((Real.sqrt (ħ / (2 * M * ω)) : ℝ) : ℂ) ^ 2 = ((ħ / (2 * M * ω) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, sq, Real.mul_self_sqrt (by positivity)]
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ.ne'
  have hMc : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM.ne'
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
  have hexp1 : Complex.exp ((1 + (-1 : ℂ)) * Complex.I * (φ : ℂ)) = 1 := by simp
  have hexp2 : Complex.exp (((-1 : ℂ) + 1) * Complex.I * (φ : ℂ)) = 1 := by simp
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  rw [hc2, hexp1, hexp2]
  simp only [polarComb, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
  field_simp [hrc, hħc, hMc, hωc]
  ring_nf
  simp only [Complex.I_sq, hI3]
  ring

/-- Canonical Weyl–Heisenberg commutation relation `[b, b†] ψ = ψ` in polar coordinates
(`Text.TEX:189`, Eq. 4b). -/
theorem landauDiffB_comm_landauDiffBDag {ħ M ω r φ : ℝ}
    (hħ : 0 < ħ) (hM : 0 < M) (hω : 0 < ω) (hr : r ≠ 0)
    {ψ : ℝ → ℝ → ℂ} (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) :
    landauDiffB ħ M ω (landauDiffBDag ħ M ω ψ) r φ -
      landauDiffBDag ħ M ω (landauDiffB ħ M ω ψ) r φ = ψ r φ := by
  rw [landauDiffB_eq_polarOp, landauDiffBDag_eq_polarOp, polarOp_comp hr hψ, polarOp_comp hr hψ]
  have hc2 : ((Real.sqrt (ħ / (2 * M * ω)) : ℝ) : ℂ) ^ 2 = ((ħ / (2 * M * ω) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, sq, Real.mul_self_sqrt (by positivity)]
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ.ne'
  have hMc : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM.ne'
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
  have hexp1 : Complex.exp (((-1 : ℂ) + 1) * Complex.I * (φ : ℂ)) = 1 := by simp
  have hexp2 : Complex.exp ((1 + (-1 : ℂ)) * Complex.I * (φ : ℂ)) = 1 := by simp
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  rw [hc2, hexp1, hexp2]
  simp only [polarComb, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
  field_simp [hrc, hħc, hMc, hωc]
  ring_nf
  simp only [Complex.I_sq, hI3]
  ring

/-- Mutual commutativity `[a, b†] ψ = 0` of the two polar Landau modes (`Text.TEX:189`, Eq. 4c). -/
theorem landauDiffA_comm_landauDiffBDag {ħ M ω r φ : ℝ}
    (hr : r ≠ 0) {ψ : ℝ → ℝ → ℂ} (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) :
    landauDiffA ħ M ω (landauDiffBDag ħ M ω ψ) r φ -
      landauDiffBDag ħ M ω (landauDiffA ħ M ω ψ) r φ = 0 := by
  rw [landauDiffA_eq_polarOp, landauDiffBDag_eq_polarOp, polarOp_comp hr hψ, polarOp_comp hr hψ]
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  simp only [polarComb]
  field_simp [hrc]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Mutual commutativity `[a†, b] ψ = 0` of the two polar Landau modes (`Text.TEX:189`, Eq. 4c). -/
theorem landauDiffADag_comm_landauDiffB {ħ M ω r φ : ℝ}
    (hr : r ≠ 0) {ψ : ℝ → ℝ → ℂ} (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) :
    landauDiffADag ħ M ω (landauDiffB ħ M ω ψ) r φ -
      landauDiffB ħ M ω (landauDiffADag ħ M ω ψ) r φ = 0 := by
  rw [landauDiffADag_eq_polarOp, landauDiffB_eq_polarOp, polarOp_comp hr hψ, polarOp_comp hr hψ]
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  simp only [polarComb]
  field_simp [hrc]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Mutual commutativity `[a, b] ψ = 0` of the two polar Landau modes (`Text.TEX:189`, Eq. 4c). -/
theorem landauDiffA_comm_landauDiffB {ħ M ω r φ : ℝ}
    (hr : r ≠ 0) {ψ : ℝ → ℝ → ℂ} (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) :
    landauDiffA ħ M ω (landauDiffB ħ M ω ψ) r φ -
      landauDiffB ħ M ω (landauDiffA ħ M ω ψ) r φ = 0 := by
  rw [landauDiffA_eq_polarOp, landauDiffB_eq_polarOp, polarOp_comp hr hψ, polarOp_comp hr hψ]
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hexp1 : Complex.exp ((1 + (-1 : ℂ)) * Complex.I * (φ : ℂ)) = 1 := by simp
  have hexp2 : Complex.exp (((-1 : ℂ) + 1) * Complex.I * (φ : ℂ)) = 1 := by simp
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  rw [hexp1, hexp2]; simp only [polarComb]
  field_simp [hrc]
  ring_nf
  simp only [hI3]
  ring

/-- Mutual commutativity `[a†, b†] ψ = 0` of the two polar Landau modes (`Text.TEX:189`, Eq. 4c). -/
theorem landauDiffADag_comm_landauDiffBDag {ħ M ω r φ : ℝ}
    (hr : r ≠ 0) {ψ : ℝ → ℝ → ℂ} (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) :
    landauDiffADag ħ M ω (landauDiffBDag ħ M ω ψ) r φ -
      landauDiffBDag ħ M ω (landauDiffADag ħ M ω ψ) r φ = 0 := by
  rw [landauDiffADag_eq_polarOp, landauDiffBDag_eq_polarOp, polarOp_comp hr hψ, polarOp_comp hr hψ]
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hexp1 : Complex.exp (((-1 : ℂ) + 1) * Complex.I * (φ : ℂ)) = 1 := by simp
  have hexp2 : Complex.exp ((1 + (-1 : ℂ)) * Complex.I * (φ : ℂ)) = 1 := by simp
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  rw [hexp1, hexp2]; simp only [polarComb]
  field_simp [hrc]
  ring_nf
  simp only [hI3]
  ring

/-- Alternative form `H = ħ ω (b† b + 1/2) - ω L₃` of the symmetric-gauge Landau Hamiltonian
(`Text.TEX:162`). -/
theorem landauHamiltonianDiff_eq_diffB_sub_angularMom {ħ M ω r φ : ℝ}
    (hħ : 0 < ħ) (hM : 0 < M) (hω : 0 < ω) (hr : r ≠ 0)
    {ψ : ℝ → ℝ → ℂ} (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) :
    landauHamiltonianDiff ħ M ω ψ r φ =
      ((ħ * ω : ℝ) : ℂ) *
        (landauDiffBDag ħ M ω (landauDiffB ħ M ω ψ) r φ + (1 / 2 : ℂ) * ψ r φ) -
        (ω : ℂ) * landauAngularMomDiff ħ ψ r φ := by
  simp only [landauHamiltonianDiff_def, landauAngularMomDiff_def]
  rw [landauDiffADag_comp_landauDiffA_eq hħ hM hω hr hψ,
    landauDiffBDag_comp_landauDiffB_eq hħ hM hω hr hψ]
  have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ.ne'
  have hMc : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM.ne'
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
  field_simp [hħc, hMc, hωc]
  ring

/-- Rotational invariance `[H, L₃] ψ = 0` of the symmetric-gauge Landau Hamiltonian
(`Text.TEX:201`). -/
theorem landauHamiltonianDiff_comm_angularMom {ħ M ω r φ : ℝ}
    (hħ : 0 < ħ) (hM : 0 < M) (hω : 0 < ω) (hr : r ≠ 0)
    {ψ : ℝ → ℝ → ℂ} (hψ : ContDiff ℝ 3 (Function.uncurry ψ)) :
    landauHamiltonianDiff ħ M ω (landauAngularMomDiff ħ ψ) r φ -
      landauAngularMomDiff ħ (landauHamiltonianDiff ħ M ω ψ) r φ = 0 := by
  have hψ2 : ContDiff ℝ 2 (Function.uncurry ψ) := hψ.of_le (by norm_num)
  have hDr_cd := contDiff_partialR (n := 2) hψ
  have hDφ_cd := contDiff_partialPhi (n := 2) hψ
  have hDrr_cd := contDiff_partialR (n := 1) hDr_cd
  have hDφφ_cd := contDiff_partialPhi (n := 1) hDφ_cd
  have hL3_fn :
      landauAngularMomDiff ħ ψ =
        fun r' φ' ↦ -Complex.I * (ħ : ℂ) * deriv (fun φ'' ↦ ψ r' φ'') φ' := by
    ext r' φ'; exact landauAngularMomDiff_def ħ ψ r' φ'
  have hL3 : ContDiff ℝ 2 (Function.uncurry (landauAngularMomDiff ħ ψ)) := by
    have heq :
        Function.uncurry (landauAngularMomDiff ħ ψ) =
          fun y ↦ (-Complex.I * (ħ : ℂ)) •
            Function.uncurry (fun r' φ' ↦ deriv (fun φ'' ↦ ψ r' φ'') φ') y := by
      ext ⟨r', φ'⟩; simp [landauAngularMomDiff_def, smul_eq_mul]
    rw [heq]
    exact hDφ_cd.const_smul (-Complex.I * (ħ : ℂ))
  have hH_expand :
      (fun φ' ↦ landauHamiltonianDiff ħ M ω ψ r φ') = fun φ' ↦
        ((ħ * ω : ℝ) : ℂ) *
          (-((ħ / (2 * M * ω) : ℝ) : ℂ) *
            (deriv (fun r'' ↦ deriv (fun r''' ↦ ψ r''' φ') r'') r +
              (1 / (r : ℂ)) * deriv (fun r'' ↦ ψ r'' φ') r +
              (1 / (r : ℂ) ^ 2) * deriv (fun φ'' ↦ deriv (fun φ''' ↦ ψ r φ''') φ'') φ' +
              2 * ((M * ω / (2 * ħ) : ℝ) : ℂ) * ψ r φ' -
              2 * ((M * ω / (2 * ħ) : ℝ) : ℂ) * Complex.I * deriv (fun φ'' ↦ ψ r φ'') φ' -
              ((M * ω / (2 * ħ) : ℝ) : ℂ) ^ 2 * (r : ℂ) ^ 2 * ψ r φ') +
            (1 / 2 : ℂ) * ψ r φ') := by
    ext φ'
    rw [landauHamiltonianDiff_def, landauDiffADag_comp_landauDiffA_eq hħ hM hω hr hψ2]
  have hDφ_H :
      deriv (fun φ' ↦ landauHamiltonianDiff ħ M ω ψ r φ') φ =
        ((ħ * ω : ℝ) : ℂ) *
          (-((ħ / (2 * M * ω) : ℝ) : ℂ) *
            (deriv (fun φ' ↦ deriv (fun r' ↦ deriv (fun r'' ↦ ψ r'' φ') r') r) φ +
              (1 / (r : ℂ)) * deriv (fun φ' ↦ deriv (fun r' ↦ ψ r' φ') r) φ +
              (1 / (r : ℂ) ^ 2) *
                deriv (fun φ' ↦ deriv (fun φ'' ↦ deriv (fun φ''' ↦ ψ r φ''') φ'') φ') φ +
              2 * ((M * ω / (2 * ħ) : ℝ) : ℂ) * deriv (fun φ' ↦ ψ r φ') φ -
              2 * ((M * ω / (2 * ħ) : ℝ) : ℂ) * Complex.I *
                deriv (fun φ' ↦ deriv (fun φ'' ↦ ψ r φ'') φ') φ -
              ((M * ω / (2 * ħ) : ℝ) : ℂ) ^ 2 * (r : ℂ) ^ 2 * deriv (fun φ' ↦ ψ r φ') φ) +
            (1 / 2 : ℂ) * deriv (fun φ' ↦ ψ r φ') φ) := by
    rw [hH_expand]
    have d1 : HasDerivAt (fun φ' ↦ deriv (fun r' ↦ deriv (fun r'' ↦ ψ r'' φ') r') r)
        (deriv (fun φ' ↦ deriv (fun r' ↦ deriv (fun r'' ↦ ψ r'' φ') r') r) φ) φ :=
      (((hDrr_cd.differentiable one_ne_zero).differentiableAt).comp φ
        ((differentiableAt_const r).prodMk differentiableAt_id)).hasDerivAt
    have d2 : HasDerivAt (fun φ' ↦ deriv (fun r' ↦ ψ r' φ') r)
        (deriv (fun φ' ↦ deriv (fun r' ↦ ψ r' φ') r) φ) φ :=
      (((hDr_cd.differentiable (by simp)).differentiableAt).comp φ
        ((differentiableAt_const r).prodMk differentiableAt_id)).hasDerivAt
    have d3 : HasDerivAt (fun φ' ↦ deriv (fun φ'' ↦ ψ r φ'') φ')
        (deriv (fun φ' ↦ deriv (fun φ'' ↦ ψ r φ'') φ') φ) φ :=
      (((hDφ_cd.differentiable (by simp)).differentiableAt).comp φ
        ((differentiableAt_const r).prodMk differentiableAt_id)).hasDerivAt
    have d4 : HasDerivAt (fun φ' ↦ deriv (fun φ'' ↦ deriv (fun φ''' ↦ ψ r φ''') φ'') φ')
        (deriv (fun φ' ↦ deriv (fun φ'' ↦ deriv (fun φ''' ↦ ψ r φ''') φ'') φ') φ) φ :=
      (((hDφφ_cd.differentiable one_ne_zero).differentiableAt).comp φ
        ((differentiableAt_const r).prodMk differentiableAt_id)).hasDerivAt
    have d5 : HasDerivAt (fun φ' ↦ ψ r φ') (deriv (fun φ' ↦ ψ r φ') φ) φ :=
      (((hψ.differentiable (by simp)).differentiableAt).comp φ
        ((differentiableAt_const r).prodMk differentiableAt_id)).hasDerivAt
    have hinner :=
      ((((d1.add (d2.const_mul (1 / (r : ℂ)))).add
        (d4.const_mul (1 / (r : ℂ) ^ 2))).add
        (d5.const_mul (2 * ((M * ω / (2 * ħ) : ℝ) : ℂ)))).sub
        (d3.const_mul (2 * ((M * ω / (2 * ħ) : ℝ) : ℂ) * Complex.I))).sub
        (d5.const_mul (((M * ω / (2 * ħ) : ℝ) : ℂ) ^ 2 * (r : ℂ) ^ 2))
    have htot :=
      ((hinner.const_mul (-((ħ / (2 * M * ω) : ℝ) : ℂ))).add (d5.const_mul (1 / 2 : ℂ))).const_mul
        ((ħ * ω : ℝ) : ℂ)
    exact htot.deriv
  rw [landauAngularMomDiff_def, hDφ_H, landauHamiltonianDiff_def,
    landauDiffADag_comp_landauDiffA_eq hħ hM hω hr hL3, hL3_fn]
  have hcomm1 := partialR_partialPhi_comm hψ2 r φ
  have hcomm2 :
      deriv (fun r' ↦ deriv (fun r'' ↦ deriv (fun φ' ↦ ψ r'' φ') φ) r') r =
        deriv (fun φ' ↦ deriv (fun r' ↦ deriv (fun r'' ↦ ψ r'' φ') r') r) φ := by
    have heqfn :
        (fun r' ↦ deriv (fun r'' ↦ deriv (fun φ' ↦ ψ r'' φ') φ) r') =
          (fun r' ↦ deriv (fun φ' ↦ deriv (fun r'' ↦ ψ r'' φ') r') φ) := by
      ext r'; exact partialR_partialPhi_comm hψ2 r' φ
    rw [heqfn]; exact partialR_partialPhi_comm hDr_cd r φ
  have h1 :
      deriv (fun r' ↦ -Complex.I * (ħ : ℂ) * deriv (fun φ' ↦ ψ r' φ') φ) r =
        -Complex.I * (ħ : ℂ) * deriv (fun r' ↦ deriv (fun φ' ↦ ψ r' φ') φ) r :=
    ((((hDφ_cd.differentiable (by simp)).differentiableAt).comp r
      (differentiableAt_id.prodMk (differentiableAt_const φ))).hasDerivAt.const_mul _).deriv
  have h2 :
      deriv (fun r' ↦ deriv (fun r'' ↦ -Complex.I * (ħ : ℂ) * deriv (fun φ' ↦ ψ r'' φ') φ) r') r =
        -Complex.I * (ħ : ℂ) *
          deriv (fun r' ↦ deriv (fun r'' ↦ deriv (fun φ' ↦ ψ r'' φ') φ) r') r := by
    have hfun :
        (fun r' ↦ deriv (fun r'' ↦ -Complex.I * (ħ : ℂ) * deriv (fun φ' ↦ ψ r'' φ') φ) r') =
          (fun r' ↦ -Complex.I * (ħ : ℂ) * deriv (fun r'' ↦ deriv (fun φ' ↦ ψ r'' φ') φ) r') := by
      ext r'
      exact ((((hDφ_cd.differentiable (by simp)).differentiableAt).comp r'
        (differentiableAt_id.prodMk (differentiableAt_const φ))).hasDerivAt.const_mul _).deriv
    rw [hfun]
    exact (((((contDiff_partialR (n := 1) hDφ_cd).differentiable one_ne_zero).differentiableAt).comp
      r (differentiableAt_id.prodMk (differentiableAt_const φ))).hasDerivAt.const_mul _).deriv
  have h3 :
      deriv (fun φ' ↦ -Complex.I * (ħ : ℂ) * deriv (fun φ'' ↦ ψ r φ'') φ') φ =
        -Complex.I * (ħ : ℂ) * deriv (fun φ' ↦ deriv (fun φ'' ↦ ψ r φ'') φ') φ :=
    ((((hDφ_cd.differentiable (by simp)).differentiableAt).comp φ
      ((differentiableAt_const r).prodMk differentiableAt_id)).hasDerivAt.const_mul _).deriv
  have h4 :
      deriv (fun φ' ↦
          deriv (fun φ'' ↦ -Complex.I * (ħ : ℂ) * deriv (fun φ''' ↦ ψ r φ''') φ'') φ') φ =
        -Complex.I * (ħ : ℂ) *
          deriv (fun φ' ↦ deriv (fun φ'' ↦ deriv (fun φ''' ↦ ψ r φ''') φ'') φ') φ := by
    have hfun :
        (fun φ' ↦ deriv (fun φ'' ↦ -Complex.I * (ħ : ℂ) * deriv (fun φ''' ↦ ψ r φ''') φ'') φ') =
          (fun φ' ↦ -Complex.I * (ħ : ℂ) * deriv (fun φ'' ↦ deriv (fun φ''' ↦ ψ r φ''') φ'') φ')
            := by
      ext φ'
      exact ((((hDφ_cd.differentiable (by simp)).differentiableAt).comp φ'
        ((differentiableAt_const r).prodMk differentiableAt_id)).hasDerivAt.const_mul _).deriv
    rw [hfun]
    exact ((((hDφφ_cd.differentiable one_ne_zero).differentiableAt).comp φ
      ((differentiableAt_const r).prodMk differentiableAt_id)).hasDerivAt.const_mul _).deriv
  rw [h1, h2, h3, h4, hcomm1, hcomm2]
  ring

/-! ### 2. Lowest Landau Level Eigenstates & Polar `L²` Normalization (`Text.TEX:167, 207-219`,
  Eqs. 1, 7, 8) -/

/-- Angular momentum eigenvalue equation `L₃ ⟨r, φ | n, m⟩ = ħ m ⟨r, φ | n, m⟩` (`Text.TEX:163`). -/
theorem landauAngularMomDiff_landauWavefunction (ħ M ω : ℝ) (n : ℕ) (m : ℤ) (r φ : ℝ) :
    landauAngularMomDiff ħ (landauWavefunction ħ M ω n m) r φ =
      ((ħ * (m : ℝ) : ℝ) : ℂ) * landauWavefunction ħ M ω n m r φ := by
  let α : ℝ := M * ω / (2 * ħ)
  let norm : ℝ :=
    Real.sqrt ((n.factorial : ℝ) / (Real.pi * ((Int.toNat (n + m)).factorial : ℝ)) *
      α ^ (m + 1))
  let radial : ℂ :=
    ((norm * r ^ m * Real.exp (-M * ω / (4 * ħ) * r ^ 2) *
      (Polynomial.genLaguerre ℝ (m : ℝ) n).eval (α * r ^ 2) : ℝ) : ℂ)
  have hfn :
      (fun φ' ↦ landauWavefunction ħ M ω n m r φ') =
        fun φ' : ℝ ↦ radial * Complex.exp ((m : ℂ) * Complex.I * (φ' : ℂ)) := by
    ext φ'; simp only [landauWavefunction_def, radial, α, norm]; congr 2; ring
  simp only [landauAngularMomDiff_def]; rw [hfn]
  have hexp :
      HasDerivAt (fun φ' : ℝ ↦ Complex.exp ((m : ℂ) * Complex.I * (φ' : ℂ)))
        (Complex.exp ((m : ℂ) * Complex.I * (φ : ℂ)) * ((m : ℂ) * Complex.I)) φ := by
    simpa [mul_one] using ((Complex.ofRealCLM.hasDerivAt).const_mul ((m : ℂ) * Complex.I)).cexp
  rw [(hexp.const_mul radial).deriv]
  have hval :
      landauWavefunction ħ M ω n m r φ = radial * Complex.exp ((m : ℂ) * Complex.I * (φ : ℂ)) := by
    simp only [landauWavefunction_def, radial, α, norm]; congr 2; ring
  rw [hval]
  calc
    -Complex.I * (ħ : ℂ) *
        (radial * (Complex.exp ((m : ℂ) * Complex.I * (φ : ℂ)) * ((m : ℂ) * Complex.I)))
      = -(Complex.I ^ 2) * ((ħ : ℂ) * (m : ℂ)) *
          (radial * Complex.exp ((m : ℂ) * Complex.I * (φ : ℂ))) := by ring
    _ = ((ħ * (m : ℝ) : ℝ) : ℂ) * (radial * Complex.exp ((m : ℂ) * Complex.I * (φ : ℂ))) := by
        rw [Complex.I_sq]; simp [Complex.ofReal_mul]

/-- Lowest Landau level annihilation property `a ⟨r, φ | 0, m⟩ = 0` (`Text.TEX:193`, Eq. 5a at
`n = 0`). -/
theorem landauDiffA_landauWavefunction_zero {ħ M ω r : ℝ}
    (hħ : 0 < ħ) (hr : 0 < r) (m : ℤ) (hm : 0 ≤ m) (φ : ℝ) :
    landauDiffA ħ M ω (landauWavefunction ħ M ω 0 m) r φ = 0 := by
  lift m to ℕ using hm
  let α : ℝ := M * ω / (2 * ħ)
  let norm : ℝ :=
    Real.sqrt (((0 : ℕ).factorial : ℝ) / (Real.pi * ((0 + m).factorial : ℝ)) * α ^ (m + 1))
  let phase : ℂ := Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))
  have hnorm_eq :
      Real.sqrt (((0 : ℕ).factorial : ℝ) /
        (Real.pi * ((Int.toNat (m : ℤ)).factorial : ℝ)) *
          (M * ω / (2 * ħ)) ^ ((m : ℤ) + 1)) = norm := by
    dsimp [norm, α]
    rw [zero_add, show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by norm_cast, zpow_natCast]
  have hfn_r :
      (fun r' ↦ landauWavefunction ħ M ω 0 (m : ℤ) r' φ) =
        fun r' ↦ (((norm * r' ^ m * Real.exp (-M * ω / (4 * ħ) * r' ^ 2) : ℝ) : ℂ) * phase) := by
    ext r'
    simp only [landauWavefunction_def, Polynomial.genLaguerre_zero, Polynomial.eval_one, mul_one,
      Int.cast_natCast, zpow_natCast, Nat.cast_zero, zero_add]
    rw [hnorm_eq]
  have hfn_φ :
      (fun φ' ↦ landauWavefunction ħ M ω 0 (m : ℤ) r φ') =
        fun φ' : ℝ ↦
          (((norm * r ^ m * Real.exp (-M * ω / (4 * ħ) * r ^ 2) : ℝ) : ℂ)) *
            Complex.exp ((m : ℂ) * Complex.I * (φ' : ℂ)) := by
    ext φ'
    simp only [landauWavefunction_def, Polynomial.genLaguerre_zero, Polynomial.eval_one, mul_one,
      Int.cast_natCast, zpow_natCast, Nat.cast_zero, zero_add]
    rw [hnorm_eq]
    congr 2
    ring
  have hd_pow : HasDerivAt (fun r' : ℝ ↦ r' ^ m) ((m : ℝ) * r ^ (m - 1)) r := by
    simpa using (hasDerivAt_pow m r)
  have hd_exp :
      HasDerivAt (fun r' : ℝ ↦ Real.exp (-M * ω / (4 * ħ) * r' ^ 2))
        (Real.exp (-M * ω / (4 * ħ) * r ^ 2) * (-M * ω / (4 * ħ) * (2 * r))) r := by
    simpa using ((hasDerivAt_pow 2 r).const_mul (-M * ω / (4 * ħ))).exp
  have hd_rad :
      HasDerivAt (fun r' : ℝ ↦ norm * r' ^ m * Real.exp (-M * ω / (4 * ħ) * r' ^ 2))
        (norm * ((m : ℝ) * r ^ (m - 1) * Real.exp (-M * ω / (4 * ħ) * r ^ 2) +
          r ^ m * (Real.exp (-M * ω / (4 * ħ) * r ^ 2) * (-M * ω / (4 * ħ) * (2 * r))))) r := by
    convert (hd_pow.const_mul norm).mul hd_exp using 1
    ring
  have hd_r :
      deriv (fun r' ↦ landauWavefunction ħ M ω 0 (m : ℤ) r' φ) r =
        (((norm * ((m : ℝ) * r ^ (m - 1) * Real.exp (-M * ω / (4 * ħ) * r ^ 2) +
          r ^ m * (Real.exp (-M * ω / (4 * ħ) * r ^ 2) * (-M * ω / (4 * ħ) * (2 * r)))) : ℝ) : ℂ)) *
          phase := by
    rw [hfn_r]; exact (hd_rad.ofReal_comp.mul_const phase).deriv
  have hd_φ :
      deriv (fun φ' ↦ landauWavefunction ħ M ω 0 (m : ℤ) r φ') φ =
        (((norm * r ^ m * Real.exp (-M * ω / (4 * ħ) * r ^ 2) : ℝ) : ℂ)) *
          (phase * ((m : ℂ) * Complex.I)) := by
    rw [hfn_φ]
    have hexp :
        HasDerivAt (fun φ' : ℝ ↦ Complex.exp ((m : ℂ) * Complex.I * (φ' : ℂ)))
          (phase * ((m : ℂ) * Complex.I)) φ := by
      have hcomp := ((Complex.ofRealCLM.hasDerivAt (x := φ)).const_mul ((m : ℂ) * Complex.I)).cexp
      have heq1 : Complex.exp ((m : ℂ) * Complex.I * (φ : ℂ)) = phase := by
        simp only [phase]; congr 1; ring
      simpa [heq1, mul_one] using hcomp
    exact (hexp.const_mul _).deriv
  have hval :
      landauWavefunction ħ M ω 0 (m : ℤ) r φ =
        (((norm * r ^ m * Real.exp (-M * ω / (4 * ħ) * r ^ 2) : ℝ) : ℂ)) * phase := by
    simp only [landauWavefunction_def, Polynomial.genLaguerre_zero, Polynomial.eval_one, mul_one,
      Int.cast_natCast, zpow_natCast, Nat.cast_zero, zero_add]
    rw [hnorm_eq]
  have hm_pow : r * ((m : ℝ) * r ^ (m - 1)) = (m : ℝ) * r ^ m := by
    cases m with
    | zero => simp
    | succ k => simp only [Nat.succ_sub_one, pow_succ]; ring
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  simp only [landauDiffA_def]; rw [hd_r, hd_φ, hval]
  suffices hzero :
      (((norm * ((m : ℝ) * r ^ (m - 1) * Real.exp (-M * ω / (4 * ħ) * r ^ 2) +
        r ^ m * (Real.exp (-M * ω / (4 * ħ) * r ^ 2) * (-M * ω / (4 * ħ) * (2 * r)))) : ℝ) : ℂ)) *
        phase +
      (Complex.I / (r : ℂ)) *
        ((((norm * r ^ m * Real.exp (-M * ω / (4 * ħ) * r ^ 2) : ℝ) : ℂ)) *
          (phase * ((m : ℂ) * Complex.I))) +
      ((M * ω / (2 * ħ) * r : ℝ) : ℂ) *
        ((((norm * r ^ m * Real.exp (-M * ω / (4 * ħ) * r ^ 2) : ℝ) : ℂ)) * phase) = 0 by
    rw [hzero, mul_zero]
  have hreal_id :
      r * ((m : ℝ) * r ^ (m - 1) * Real.exp (-M * ω / (4 * ħ) * r ^ 2) +
        r ^ m * (Real.exp (-M * ω / (4 * ħ) * r ^ 2) * (-M * ω / (4 * ħ) * (2 * r)))) -
      (m : ℝ) * (r ^ m * Real.exp (-M * ω / (4 * ħ) * r ^ 2)) +
      (M * ω / (2 * ħ) * r) * (r * (r ^ m * Real.exp (-M * ω / (4 * ħ) * r ^ 2))) = 0 := by
    have h1 :
        r * ((m : ℝ) * r ^ (m - 1) * Real.exp (-M * ω / (4 * ħ) * r ^ 2)) =
          (m : ℝ) * (r ^ m * Real.exp (-M * ω / (4 * ħ) * r ^ 2)) := by
      calc
        r * ((m : ℝ) * r ^ (m - 1) * Real.exp (-M * ω / (4 * ħ) * r ^ 2))
          = (r * ((m : ℝ) * r ^ (m - 1))) * Real.exp (-M * ω / (4 * ħ) * r ^ 2) := by ring
        _ = ((m : ℝ) * r ^ m) * Real.exp (-M * ω / (4 * ħ) * r ^ 2) := by rw [hm_pow]
        _ = (m : ℝ) * (r ^ m * Real.exp (-M * ω / (4 * ħ) * r ^ 2)) := by ring
    rw [mul_add, h1]; field_simp [hħ.ne']; ring
  have hcast := congrArg (fun x : ℝ ↦ ((norm * x : ℝ) : ℂ) * phase) hreal_id
  simp only [mul_zero, Complex.ofReal_zero, zero_mul] at hcast
  apply mul_left_cancel₀ hrc
  calc
    (r : ℂ) * (_ + _ + _)
      = (r : ℂ) * (((norm * ((m : ℝ) * r ^ (m - 1) * Real.exp (-M * ω / (4 * ħ) * r ^ 2) +
          r ^ m * (Real.exp (-M * ω / (4 * ħ) * r ^ 2) * (-M * ω / (4 * ħ) * (2 * r)))) : ℝ) : ℂ)) *
          phase +
        Complex.I * ((((norm * r ^ m * Real.exp (-M * ω / (4 * ħ) * r ^ 2) : ℝ) : ℂ)) *
          (phase * ((m : ℂ) * Complex.I))) +
        (r : ℂ) * (((M * ω / (2 * ħ) * r : ℝ) : ℂ) *
          ((((norm * r ^ m * Real.exp (-M * ω / (4 * ħ) * r ^ 2) : ℝ) : ℂ)) * phase)) := by
        field_simp [hrc]
    _ = 0 := by
        push_cast at hcast ⊢
        rw [← hcast]
        ring_nf
        simp only [Complex.I_sq]
        ring
    _ = (r : ℂ) * 0 := (mul_zero _).symm

/-- Lowest Landau level energy eigenvalue equation `H ⟨r, φ | 0, m⟩ = E₀ ⟨r, φ | 0, m⟩`
(`Text.TEX:167`, Eq. 1 at `n = 0`). -/
theorem landauHamiltonianDiff_landauWavefunction_zero {ħ M ω r : ℝ}
    (hħ : 0 < ħ) (hr : 0 < r) (m : ℤ) (hm : 0 ≤ m) (φ : ℝ) :
    landauHamiltonianDiff ħ M ω (landauWavefunction ħ M ω 0 m) r φ =
      ((landauEnergy ħ ω 0 : ℝ) : ℂ) * landauWavefunction ħ M ω 0 m r φ := by
  have hev_r :
      (fun r' ↦ landauDiffA ħ M ω (landauWavefunction ħ M ω 0 m) r' φ) =ᶠ[nhds r] fun _ ↦ 0 := by
    filter_upwards [Ioi_mem_nhds hr] with r' hr'
    exact landauDiffA_landauWavefunction_zero hħ hr' m hm φ
  have hDr : deriv (fun r' ↦ landauDiffA ħ M ω (landauWavefunction ħ M ω 0 m) r' φ) r = 0 := by
    rw [hev_r.deriv_eq, deriv_const]
  have hDφ : deriv (fun φ' ↦ landauDiffA ħ M ω (landauWavefunction ħ M ω 0 m) r φ') φ = 0 := by
    have hfun :
        (fun φ' ↦ landauDiffA ħ M ω (landauWavefunction ħ M ω 0 m) r φ') = fun _ ↦ 0 := by
      ext φ'; exact landauDiffA_landauWavefunction_zero hħ hr m hm φ'
    rw [hfun, deriv_const]
  have h0 := landauDiffA_landauWavefunction_zero (M := M) (ω := ω) hħ hr m hm φ
  have haDag :
      landauDiffADag ħ M ω (landauDiffA ħ M ω (landauWavefunction ħ M ω 0 m)) r φ = 0 := by
    simp only [landauDiffADag_def]; rw [hDr, hDφ, h0]; ring
  simp only [landauHamiltonianDiff_def, landauEnergy_def]; rw [haDag]
  simp [Complex.ofReal_mul]; ring

/-- Polar `L²` normalization `∫_0^{2π} ∫_0^∞ |⟨r, φ | 0, m⟩|² r dr dφ = 1` of the lowest Landau
level eigenstates (`Text.TEX:207-211`, Eq. 7 at `n = 0`). -/
theorem landauWavefunction_zero_norm_sq {ħ M ω : ℝ}
    (hħ : 0 < ħ) (hM : 0 < M) (hω : 0 < ω) (m : ℤ) (hm : 0 ≤ m) :
    ∫ φ in Set.Ioo 0 (2 * Real.pi),
      ∫ r in Set.Ioi (0 : ℝ), ‖landauWavefunction ħ M ω 0 m r φ‖ ^ 2 * r = 1 := by
  lift m to ℕ using hm
  let α : ℝ := M * ω / (2 * ħ)
  have hα : 0 < α := by dsimp [α]; positivity
  let cNorm : ℝ := ((0 : ℕ).factorial : ℝ) / (Real.pi * ((0 + m).factorial : ℝ)) * α ^ (m + 1)
  have hcNorm : 0 ≤ cNorm := by dsimp [cNorm]; positivity
  have hcNorm_eq :
      ((0 : ℕ).factorial : ℝ) / (Real.pi * ((Int.toNat (0 + (m : ℤ))).factorial : ℝ)) *
        α ^ ((m : ℤ) + 1) = cNorm := by
    dsimp [cNorm]
    rw [zero_add, Int.toNat_natCast, zero_add,
      show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by norm_cast, zpow_natCast]
  have hinteg_pointwise :
      ∀ (φ r : ℝ), 0 < r →
        ‖landauWavefunction ħ M ω 0 (m : ℤ) r φ‖ ^ 2 * r =
          cNorm * (r ^ ((2 * m + 1 : ℕ) : ℝ) * Real.exp (-α * r ^ (2 : ℝ))) := by
    intro φ r _
    have hphase : ‖Complex.exp (Complex.I * ((m : ℤ) : ℂ) * (φ : ℂ))‖ = 1 := by
      have harg : Complex.I * ((m : ℤ) : ℂ) * (φ : ℂ) = (((m : ℝ) * φ : ℝ) : ℂ) * Complex.I := by
        simp [Complex.ofReal_mul]; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    simp only [landauWavefunction_def, norm_mul, hphase, mul_one, Complex.norm_real,
      Real.norm_eq_abs, Polynomial.genLaguerre_zero, Polynomial.eval_one, mul_pow, sq_abs,
      zpow_natCast]
    change
      (Real.sqrt (((0 : ℕ).factorial : ℝ) /
        (Real.pi * ((Int.toNat (0 + (m : ℤ))).factorial : ℝ)) * α ^ ((m : ℤ) + 1))) ^ 2 *
        (r ^ m) ^ 2 * (Real.exp (-M * ω / (4 * ħ) * r ^ 2)) ^ 2 * r = _
    rw [hcNorm_eq]
    have hsq : (Real.sqrt cNorm) ^ 2 = cNorm := Real.sq_sqrt hcNorm
    have hexp_sq :
        (Real.exp (-M * ω / (4 * ħ) * r ^ 2)) ^ 2 = Real.exp (-α * r ^ (2 : ℝ)) := by
      rw [← Real.exp_nat_mul]; congr 1; dsimp [α]; norm_num; ring
    calc
      (Real.sqrt cNorm) ^ 2 * (r ^ m) ^ 2 * (Real.exp (-M * ω / (4 * ħ) * r ^ 2)) ^ 2 * r
        = (Real.sqrt cNorm) ^ 2 * (r ^ (2 * m +
          1) * (Real.exp (-M * ω / (4 * ħ) * r ^ 2)) ^ 2) := by
          rw [pow_add, pow_mul]; ring
      _ = cNorm * (r ^ ((2 * m + 1 : ℕ) : ℝ) * Real.exp (-α * r ^ (2 : ℝ))) := by
          rw [hsq, hexp_sq, Real.rpow_natCast]
  have hradial :
      ∀ φ : ℝ,
        (∫ r in Set.Ioi (0 : ℝ), ‖landauWavefunction ħ M ω 0 (m : ℤ) r φ‖ ^ 2 * r) =
          1 / (2 * Real.pi) := by
    intro φ
    have hcongr :
        Set.EqOn (fun r ↦ ‖landauWavefunction ħ M ω 0 (m : ℤ) r φ‖ ^ 2 * r)
          (fun r ↦ cNorm * (r ^ ((2 * m + 1 : ℕ) : ℝ) * Real.exp (-α * r ^ (2 : ℝ))))
          (Set.Ioi (0 : ℝ)) := fun r hr ↦ hinteg_pointwise φ r hr
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr,
      MeasureTheory.integral_const_mul]
    have hq_gt : (-1 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) (2 * m + 1)]
    have hgamma :=
      integral_rpow_mul_exp_neg_mul_rpow (p := (2 : ℝ)) (q := ((2 * m + 1 : ℕ) : ℝ)) (b := α)
        (by norm_num) hq_gt hα
    rw [hgamma]
    have hq_simp : (((2 * m + 1 : ℕ) : ℝ) + 1) / 2 = ((m : ℝ) + 1) := by push_cast; ring
    have hq_neg : -((((2 * m + 1 : ℕ) : ℝ) + 1) / 2) = -(((m + 1 : ℕ) : ℝ)) := by
      push_cast; ring
    rw [hq_simp, Real.Gamma_nat_eq_factorial, neg_div, hq_neg, Real.rpow_neg hα.le,
      Real.rpow_natCast]
    dsimp [cNorm]; simp only [Nat.zero_add, Nat.cast_one]
    have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hα_ne : α ≠ 0 := hα.ne'
    field_simp [hfac_ne, hpi_ne, hα_ne]
  simp_rw [hradial]
  rw [MeasureTheory.setIntegral_const]
  simp only [MeasureTheory.Measure.real, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.pi), smul_eq_mul]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi_ne]

/-! ### 3. Fock-Space Ladder & Schwinger `su(2)` Representation (`Text.TEX:189-199, 223-263`,
  Eqs. 4–6, 9–11) -/

/-- Fock-space Weyl–Heisenberg commutator `[a, a†] = 1` on `LandauSubspace (n + 1)`
(`Text.TEX:189`, Eq. 4a). -/
theorem fock_comm_opA_opADag (n : ℕ) :
    opA (n + 1) ∘ₗ opADag (n + 1) - opADag n ∘ₗ opA n =
      (LinearMap.id : LandauSubspace (n + 1) →ₗ[ℂ] LandauSubspace (n + 1)) :=
  annihilateA_comp_createA_sub_createA_comp_annihilateA n

/-- Fock-space Weyl–Heisenberg commutator `[b, b†] = 1` on `LandauSubspace (n + 1)`
(`Text.TEX:189`, Eq. 4b). -/
theorem fock_comm_opB_opBDag (n : ℕ) :
    opB (n + 1) ∘ₗ opBDag (n + 1) - opBDag n ∘ₗ opB n =
      (LinearMap.id : LandauSubspace (n + 1) →ₗ[ℂ] LandauSubspace (n + 1)) :=
  annihilateB_comp_createB_sub_createB_comp_annihilateB n

/-- Fock-space cross commutator `[a, b†] = 0` (`Text.TEX:189`, Eq. 4c). -/
theorem fock_comm_opA_opBDag (n : ℕ) :
    opA (n + 1) ∘ₗ opBDag (n + 1) - opBDag n ∘ₗ opA n = 0 :=
  sub_eq_zero.mpr (annihilateA_comp_createB_eq_createB_comp_annihilateA n)

/-- Fock-space cross commutator `[a†, b] = 0` (`Text.TEX:189`, Eq. 4c). -/
theorem fock_comm_opADag_opB (n : ℕ) :
    opADag n ∘ₗ opB n - opB (n + 1) ∘ₗ opADag (n + 1) = 0 :=
  sub_eq_zero.mpr (annihilateB_comp_createA_eq_createA_comp_annihilateB n).symm

/-- Fock-space cross commutator `[a, b] = 0` (`Text.TEX:189`, Eq. 4c). -/
theorem fock_comm_opA_opB (n : ℕ) :
    opA n ∘ₗ opB (n + 1) - opB n ∘ₗ opA (n + 1) = 0 :=
  sub_eq_zero.mpr (annihilateA_comp_annihilateB_eq n)

/-- Fock-space cross commutator `[a†, b†] = 0` (`Text.TEX:189`, Eq. 4c). -/
theorem fock_comm_opADag_opBDag (n : ℕ) :
    opADag (n + 1) ∘ₗ opBDag n - opBDag (n + 1) ∘ₗ opADag n = 0 :=
  sub_eq_zero.mpr (createA_comp_createB_eq n)

/-- Fock-space dynamical symmetry commutator `[H, b] = 0` (`Text.TEX:204`). -/
theorem fock_comm_hamiltonian_opB (ħ ω : ℝ) (n : ℕ) :
    ((ħ * ω : ℂ) •
        (numA n + (1 / 2 : ℂ) • (LinearMap.id : LandauSubspace n →ₗ[ℂ] LandauSubspace n))) ∘ₗ
        opB n -
      opB n ∘ₗ
        ((ħ * ω : ℂ) •
          (numA (n + 1) +
            (1 / 2 : ℂ) •
              (LinearMap.id : LandauSubspace (n + 1) →ₗ[ℂ] LandauSubspace (n + 1)))) = 0 := by
  ext u j
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.id_apply, LinearMap.zero_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
    PiLp.zero_apply, numA_def, opB_def, numberA_apply, annihilateB_apply, smul_eq_mul]
  have hsub : n + 1 - (j.1 + 1) = n - j.1 := by omega
  rw [hsub]
  ring

/-- Fock-space dynamical symmetry commutator `[H, b†] = 0` (`Text.TEX:204`). -/
theorem fock_comm_hamiltonian_opBDag (ħ ω : ℝ) (n : ℕ) :
    ((ħ * ω : ℂ) •
        (numA (n + 1) +
          (1 / 2 : ℂ) •
            (LinearMap.id : LandauSubspace (n + 1) →ₗ[ℂ] LandauSubspace (n + 1)))) ∘ₗ
        opBDag n -
      opBDag n ∘ₗ
        ((ħ * ω : ℂ) •
          (numA n + (1 / 2 : ℂ) • (LinearMap.id : LandauSubspace n →ₗ[ℂ] LandauSubspace n))) =
      0 := by
  ext u j
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.id_apply, LinearMap.zero_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
    PiLp.zero_apply, numA_def, opBDag_def, numberA_apply, createB_apply, smul_eq_mul]
  by_cases hj : 0 < j.1
  · have hsub : n - (j.1 - 1) = n + 1 - j.1 := by omega
    simp only [hj, ↓reduceDIte, hsub]
    ring
  · simp [hj]

/-- Mode-`a` annihilation action `a |n + 1 - k, -(n + 1) + 2k⟩ = √(n + 1 - k) |n - k, -n + 2k⟩`
(`Text.TEX:193`, Eq. 5a). -/
theorem opA_landauKet (n : ℕ) (k : Fin (n + 2)) :
    opA n (landauKet (n + 1) k) =
      if h : k.1 < n + 1 then csqrt (n + 1 - k.1) • landauKet n ⟨k.1, h⟩ else 0 := by
  ext j
  by_cases hk : k.1 < n + 1
  · simp only [hk, ↓reduceDIte, opA_def, landauKet_def, annihilateA_apply, PiLp.smul_apply,
      fockKet_apply, smul_eq_mul, Fin.ext_iff]
    by_cases hjk : j.1 = k.1 <;> simp [hjk]
  · have hjk : j.1 ≠ k.1 := by omega
    simp [hk, opA_def, landauKet_def, annihilateA_apply, fockKet_apply, Fin.ext_iff, hjk]

/-- Mode-`a` creation action `a† |n - k, -n + 2k⟩ = √(n + 1 - k) |n + 1 - k, -(n + 1) + 2k⟩`
(`Text.TEX:195`, Eq. 5b). -/
theorem opADag_landauKet (n : ℕ) (k : Fin (n + 1)) :
    opADag n (landauKet n k) =
      csqrt (n + 1 - k.1) • landauKet (n + 1) ⟨k.1, Nat.lt_succ_of_lt k.2⟩ := by
  ext j
  simp only [opADag_def, landauKet_def, createA_apply, fockKet_apply, PiLp.smul_apply,
    smul_eq_mul, Fin.ext_iff]
  by_cases hj : j.1 < n + 1
  · by_cases hjk : j.1 = k.1
    · simp [hjk, k.2]
    · simp [hj, hjk]
  · have hjk : j.1 ≠ k.1 := by omega
    simp [hj, hjk]

/-- Mode-`b` annihilation action `b |n + 1 - k, -(n + 1) + 2k⟩ = √k |n - (k - 1), -n + 2(k - 1)⟩`
(`Text.TEX:196`, Eq. 6a). -/
theorem opB_landauKet (n : ℕ) (k : Fin (n + 2)) :
    opB n (landauKet (n + 1) k) =
      if h : 0 < k.1 then csqrt k.1 • landauKet n ⟨k.1 - 1, by omega⟩
      else 0 := by
  ext j
  by_cases hk : 0 < k.1
  · simp only [hk, ↓reduceDIte, opB_def, landauKet_def, annihilateB_apply, PiLp.smul_apply,
      fockKet_apply, smul_eq_mul, Fin.ext_iff]
    by_cases hjk : j.1 + 1 = k.1
    · have hjk' : j.1 = k.1 - 1 := by omega
      simp only [hjk, ↓reduceIte, mul_one]
      simp only [hjk', ↓reduceIte, mul_one]
    · have hjk' : j.1 ≠ k.1 - 1 := by omega
      simp [hjk, hjk']
  · have hjk : j.1 + 1 ≠ k.1 := by omega
    simp [hk, opB_def, landauKet_def, annihilateB_apply, fockKet_apply, Fin.ext_iff, hjk]

/-- Mode-`b` creation action `b† |n - k, -n + 2k⟩ = √(k + 1) |n + 1 - (k + 1), -(n + 1) + 2(k + 1)⟩`
(`Text.TEX:198`, Eq. 6b). -/
theorem opBDag_landauKet (n : ℕ) (k : Fin (n + 1)) :
    opBDag n (landauKet n k) =
      csqrt (k.1 + 1) • landauKet (n + 1) ⟨k.1 + 1, Nat.add_lt_add_right k.2 1⟩ := by
  ext j
  simp only [opBDag_def, landauKet_def, createB_apply, fockKet_apply, PiLp.smul_apply,
    smul_eq_mul, Fin.ext_iff]
  by_cases hj : 0 < j.1
  · by_cases hjk : j.1 - 1 = k.1
    · have hjk' : j.1 = k.1 + 1 := by omega
      simp [hjk']
    · have hjk' : j.1 ≠ k.1 + 1 := by omega
      simp [hj, hjk, hjk']
  · have hjk' : j.1 ≠ k.1 + 1 := by omega
    simp [hj, hjk']

/-- Landau Hamiltonian eigenvalue equation `H |n - k, -n + 2k⟩ = E_{n - k} |n - k, -n + 2k⟩`
(`Text.TEX:167`, Eq. 1). -/
theorem landauHamiltonian_fockKet (ħ ω : ℝ) (n : ℕ) (k : Fin (n + 1)) :
    ((ħ * ω : ℂ) •
        (numA n + (1 / 2 : ℂ) • (LinearMap.id : LandauSubspace n →ₗ[ℂ] LandauSubspace n)))
        (landauKet n k) =
      ((landauEnergy ħ ω (n - k.1) : ℝ) : ℂ) • landauKet n k := by
  ext j
  simp only [landauKet_def, numA_def, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.id_apply, PiLp.smul_apply, PiLp.add_apply, numberA_apply, fockKet_apply,
    smul_eq_mul, landauEnergy_def]
  by_cases h : j = k
  · subst h
    simp [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_natCast]
  · simp [h]

/-- Schwinger `su(2)` commutator `[K₊, K₋] = 2 K₃` (`Text.TEX:247`, Eq. 10a). -/
theorem comm_genPlus_genMinus (n : ℕ) :
    genPlus n ∘ₗ genMinus n - genMinus n ∘ₗ genPlus n = (2 : ℂ) • genThird n :=
  comm_schwingerPlus_schwingerMinus n

/-- Schwinger `su(2)` commutator `[K₃, K₊] = K₊` (`Text.TEX:248`, Eq. 10b). -/
theorem comm_genThird_genPlus (n : ℕ) :
    genThird n ∘ₗ genPlus n - genPlus n ∘ₗ genThird n = genPlus n :=
  comm_schwingerThird_schwingerPlus n

/-- Schwinger `su(2)` commutator `[K₃, K₋] = -K₋` (`Text.TEX:248`, Eq. 10b). -/
theorem comm_genThird_genMinus (n : ℕ) :
    genThird n ∘ₗ genMinus n - genMinus n ∘ₗ genThird n = -genMinus n :=
  comm_schwingerThird_schwingerMinus n

attribute [local instance] LieRing.ofAssociativeRing in
/-- `(2 K₃, K₊, K₋)` forms an `𝔰𝔩₂(ℂ)` triple on `LandauSubspace n` for every `1 ≤ n`
(`Text.TEX:241-249`, Eq. 10). -/
theorem isSl2Triple_gen {n : ℕ} (hn : 1 ≤ n) :
    IsSl2Triple (L := Module.End ℂ (LandauSubspace n))
      ((2 : ℂ) • genThird n) (genPlus n) (genMinus n) :=
  isSl2Triple_schwinger hn

/-- Schwinger raising action `K₊ |n - k, -n + 2k⟩ = √((n - k)(k + 1)) |n - k - 1, -n + 2(k + 1)⟩`
(`Text.TEX:256`, Eq. 11a). -/
theorem genPlus_landauKet (n : ℕ) (k : Fin (n + 1)) :
    genPlus n (landauKet n k) =
      if h : k.1 + 1 < n + 1 then
        (csqrt (n - k.1) * csqrt (k.1 + 1)) • landauKet n ⟨k.1 + 1, h⟩
      else 0 :=
  schwingerPlus_fockKet n k

/-- Schwinger lowering action `K₋ |n - k, -n + 2k⟩ = √((n + 1 - k) k) |n + 1 - k, -n + 2(k - 1)⟩`
(`Text.TEX:257`, Eq. 11b). -/
theorem genMinus_landauKet (n : ℕ) (k : Fin (n + 1)) :
    genMinus n (landauKet n k) =
      if h : 0 < k.1 then
        (csqrt (n + 1 - k.1) * csqrt k.1) • landauKet n ⟨k.1 - 1, by omega⟩
      else 0 :=
  schwingerMinus_fockKet n k

/-- Schwinger Cartan action `K₃ |n - k, -n + 2k⟩ = ((-n + 2k) / 2) |n - k, -n + 2k⟩`
(`Text.TEX:258`, Eq. 11c). -/
theorem genThird_landauKet (n : ℕ) (k : Fin (n + 1)) :
    genThird n (landauKet n k) = ((k.1 : ℂ) - (n : ℂ) / 2) • landauKet n k :=
  schwingerThird_fockKet n k

/-- Hermitian adjointness `⟨K₊ u, v⟩ = ⟨u, K₋ v⟩` on `LandauSubspace n` (`Text.TEX:260-262`). -/
theorem inner_genPlus_left (n : ℕ) (u v : LandauSubspace n) :
    ⟪genPlus n u, v⟫_ℂ = ⟪u, genMinus n v⟫_ℂ :=
  inner_schwingerPlus_left n u v

/-- Self-adjointness `⟨K₃ u, v⟩ = ⟨u, K₃ v⟩` on `LandauSubspace n` (`Text.TEX:260-262`). -/
theorem inner_genThird_left (n : ℕ) (u v : LandauSubspace n) :
    ⟪genThird n u, v⟫_ℂ = ⟪u, genThird n v⟫_ℂ :=
  inner_schwingerThird_left n u v

attribute [local instance] LieRing.ofAssociativeRing in
/-- Unconditional non-vacuity witness showing that all standing hypotheses (`0 < ħ`, `0 < M`,
`0 < ω`, `2 ≤ n`, `2 ≤ r`) are jointly satisfiable on a non-degenerate `su(2)` Landau sector
(`n = 2`, `r = 2`) with strictly positive normalization `M₂(1) > 0`. -/
theorem nonvacuity_landau_system :
    ∃ (ħ M ω : ℝ) (n r : ℕ),
      0 < ħ ∧ 0 < M ∧ 0 < ω ∧ 2 ≤ n ∧ 2 ≤ r ∧
        IsSl2Triple (L := Module.End ℂ (LandauSubspace n))
          ((2 : ℂ) • genThird n) (genPlus n) (genMinus n) ∧
        normConstM n r 1 > 0 := by
  refine ⟨(1 : ℝ), (1 : ℝ), (1 : ℝ), (2 : ℕ), (2 : ℕ), zero_lt_one, zero_lt_one, zero_lt_one,
    by decide, by decide, isSl2Triple_gen (n := 2) (by decide), ?_⟩
  rw [normConstM_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hc0 : genCoherentCoeff 2 2 0 = 1 := by
    simp [genCoherentCoeff_def, pochhammerRatio_def]
    norm_num
  rw [hc0]
  have h1 : 0 ≤ (genCoherentCoeff 2 2 1) ^ 2 * (1 : ℝ) ^ 1 := by positivity
  have h2 : 0 ≤ (genCoherentCoeff 2 2 2) ^ 2 * (1 : ℝ) ^ 2 := by positivity
  linarith

end

end

end Papers.arxiv_1404_3838
