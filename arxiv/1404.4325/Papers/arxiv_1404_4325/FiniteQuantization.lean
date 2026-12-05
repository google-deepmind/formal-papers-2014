module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei B. Rutkevich, "On the spectrum of
   the discrete $1d$ Schr\"odinger operator with an arbitrary even potential", arXiv:1404.4325
   (v1), https://arxiv.org/abs/1404.4325. Original paper copyright (c) 2014 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_1404_4325.ScatteringPhase

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Finite-Interval Quantization for Truncated Even Potentials and Witnesses

Standing-wave asymptotics of the regular solution for $j \ge J$, unique quantized momenta
$p_l \in (0, \pi)$ solving $(2M + 1)p_l + 2\eta(p_l) = (2M + 1)k_l$, complete characteristic
polynomial factorizations and sorted eigenvalue identifications for `truncatedEvenPotential v M`
($M \ge J$), together with concrete intended-domain admissible witnesses and the $J = 2$
degree-$3$ root-count counterexample, under standard Lean axioms.

## Main declarations

- `regularSol_exp_of_ge`: exact standing-wave formula for $j \ge J$.
- `quantizedMomentum`, `existsUnique_quantizedMomentum`, `quantizedMomentum_mem_Ioo`,
  `quantizedMomentum_eq`, `quantizedMomentum_eq_pi_mul`, `quantizedMomentum_unique`,
  `quantizedMomentum_strictMono`, `realDispersion_quantizedMomentum_strictMono`: quantization
  condition Eq. (4.5) and strict ordering.
- `charpoly_evenHalfMatrix_truncatedEvenPotential`,
  `charpoly_oddHalfMatrix_truncatedEvenPotential`,
  `eigenvalues_truncatedEvenPotential_eq_realDispersion`: exact spectrum of
  `truncatedEvenPotential`.
- `singleSitePotential`, `jostPoly_singleSitePotential`,
  `isAdmissiblePotential_singleSitePotential`, `isAdmissiblePotential_singleSitePotential_witness`:
  concrete intended-domain witness family.
- `degreeThreeCounterexamplePotential`, `jostPoly_degreeThreeCounterexamplePotential`,
  `isAdmissiblePotential_degreeThreeCounterexample`: $J = 2$ counterexample to the $n \le J$ root
  count bound in Eq. (3.15).

## Source correspondence

Corresponds to Section 3 (Eq. (3.15), lines 342–395) and Section 4 (Eq. (4.5), lines 439–446) of
`main.tex` (`arXiv:1404.4325v1`).

## Formalization notes

In Eq. (3.15), the root-index range is printed as $n = 1, \dots, J$, whereas `jostPoly v J` has
degree $2J - 1$ when $v_J \ne 0$; `isAdmissiblePotential_degreeThreeCounterexample` exhibits an
explicit $J = 2$ admissible potential with $3$ complex roots strictly outside the closed unit disk
(see `README.md`, `## Formalization Notes`).
-/

public section

noncomputable section

open scoped BigOperators Matrix
open Polynomial

namespace Papers.arxiv_1404_4325

/-! ### 1. Regular-Solution Asymptotics and Finite-Interval Quantization -/

/-- Exact standing-wave formula $\varphi(j, \mathrm{e}^{\mathrm{i}p}) =
\frac{\mathrm{e}^{\sigma(p)}}{\sin p}\sin(pj + \eta(p))$ for all $j \ge J$. -/
theorem regularSol_exp_of_ge {v : ℕ → ℝ} {J : ℕ} (hv : IsAdmissiblePotential v J) {p : ℝ}
    (hsin : Real.sin p ≠ 0) {j : ℕ} (hj : J ≤ j) :
    regularSol (fun k ↦ (v k : ℂ)) (Complex.exp (Complex.I * (p : ℂ))) j =
      ((Real.exp (scatteringLogAmp v J p) / Real.sin p *
        Real.sin (p * (j : ℝ) + scatteringPhase v J p) : ℝ) : ℂ) := by
  let θ : ℝ := p * (j : ℝ) + scatteringPhase v J p
  have hsupp := ((isAdmissiblePotential_iff v J).mp hv).1
  rw [regularSol_exp_eq_jostFun hsupp hsin j, jostSol_of_ge _ _ _ hj, jostSol_of_ge _ _ _ hj,
    ← exp_scatteringLogAmp_sub_I_mul_scatteringPhase hv p,
    ← exp_scatteringLogAmp_sub_I_mul_scatteringPhase hv (-p),
    scatteringLogAmp_neg hv p, scatteringPhase_neg hv p]
  have h1 : Complex.exp ((scatteringLogAmp v J p : ℂ) -
      Complex.I * (scatteringPhase v J p : ℂ)) * (Complex.exp (Complex.I * (-p : ℂ))) ^ j =
      Complex.exp (scatteringLogAmp v J p : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]; congr 1
    simp only [θ]; push_cast; ring
  have h2 : Complex.exp ((scatteringLogAmp v J p : ℂ) -
      Complex.I * ((-scatteringPhase v J p : ℝ) : ℂ)) * (Complex.exp (Complex.I * (p : ℂ))) ^ j =
      Complex.exp (scatteringLogAmp v J p : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]; congr 1
    simp only [θ]; push_cast; ring
  rw [h1, h2, ← mul_sub, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_exp,
    Complex.ofReal_sin θ, Complex.sin]
  have hsC : (Real.sin p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  field_simp [hsC]

/-- Unique quantized momentum $p_l \in (0, \pi)$ solving
$(2M + 1) p_l + 2\eta(p_l) = (2M + 1) k_l$ (default $0$ outside the admissible domain). -/
def quantizedMomentum (v : ℕ → ℝ) (J M l : ℕ) : ℝ := by
  classical
  exact if h : ∃ p : ℝ, p ∈ Set.Ioo 0 Real.pi ∧
      (2 * (M : ℝ) + 1) * p + 2 * scatteringPhase v J p =
        (2 * (M : ℝ) + 1) * unperturbedMomentum (2 * M) l
    then h.choose else 0

section Quantization
variable {v : ℕ → ℝ} {J M : ℕ}

private lemma strictMono_quantizationPhase (hv : IsAdmissiblePotential v J) (hJM : J ≤ M) :
    StrictMono (fun p : ℝ ↦ (2 * (M : ℝ) + 1) * p + 2 * scatteringPhase v J p) := by
  refine strictMono_of_deriv_pos fun p ↦ ?_
  have hdiff : DifferentiableAt ℝ (scatteringPhase v J) p :=
    ((contDiff_scatteringPhase hv).differentiable (by simp)).differentiableAt
  have hd := ((hasDerivAt_id' p).const_mul (2 * (M : ℝ) + 1)).add (hdiff.hasDerivAt.const_mul 2)
  have hderiv : deriv (fun q : ℝ ↦ (2 * (M : ℝ) + 1) * q + 2 * scatteringPhase v J q) p =
      (2 * (M : ℝ) + 1) + 2 * deriv (scatteringPhase v J) p := by
    simpa only [Pi.add_def, mul_one] using hd.deriv
  rw [hderiv]; have hJM' : (J : ℝ) ≤ (M : ℝ) := by exact_mod_cast hJM
  linarith [quantization_deriv_lower_bound (M := M) hv p]

/-- Existence and uniqueness of the quantized momentum $p_l \in (0, \pi)$ solving
$(2M + 1) p_l + 2\eta(p_l) = (2M + 1) k_l = \pi l$ for every $M \ge J$ and $1 \le l \le 2M$. -/
theorem existsUnique_quantizedMomentum (hv : IsAdmissiblePotential v J) (hJM : J ≤ M)
    {l : ℕ} (hl1 : 1 ≤ l) (hl2 : l ≤ 2 * M) :
    ∃! p : ℝ, p ∈ Set.Ioo 0 Real.pi ∧
      (2 * (M : ℝ) + 1) * p + 2 * scatteringPhase v J p =
        (2 * (M : ℝ) + 1) * unperturbedMomentum (2 * M) l := by
  let Φ : ℝ → ℝ := fun p ↦ (2 * (M : ℝ) + 1) * p + 2 * scatteringPhase v J p
  have hcont : ContinuousOn Φ (Set.Icc 0 Real.pi) :=
    ((continuous_const.mul continuous_id).add
      (continuous_const.mul (contDiff_scatteringPhase hv).continuous)).continuousOn
  have hrhs : (2 * (M : ℝ) + 1) * unperturbedMomentum (2 * M) l = Real.pi * (l : ℝ) := by
    rw [unperturbedMomentum_def]; push_cast
    have hne : (2 * (M : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hne]
  have hmem : Real.pi * (l : ℝ) ∈ Set.Ioo (Φ 0) (Φ Real.pi) := by
    simp only [Φ, mul_zero, scatteringPhase_zero hv, scatteringPhase_pi hv, add_zero]
    have hl1' : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl1
    have hl2' : (l : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hl2
    exact ⟨by positivity, by nlinarith [Real.pi_pos]⟩
  obtain ⟨p, hpIoo, hpeq⟩ := intermediate_value_Ioo Real.pi_pos.le hcont hmem
  exact ⟨p, ⟨hpIoo, hpeq.trans hrhs.symm⟩, fun q ⟨_, hqeq⟩ ↦
    (strictMono_quantizationPhase hv hJM).injective (hqeq.trans (hrhs.trans hpeq.symm))⟩

/-- Membership $p_l \in (0, \pi)$ of `quantizedMomentum`. -/
theorem quantizedMomentum_mem_Ioo (hv : IsAdmissiblePotential v J) (hJM : J ≤ M)
    {l : ℕ} (hl1 : 1 ≤ l) (hl2 : l ≤ 2 * M) :
    quantizedMomentum v J M l ∈ Set.Ioo 0 Real.pi := by
  classical
  have hex := (existsUnique_quantizedMomentum hv hJM hl1 hl2).exists
  simpa only [quantizedMomentum, hex, ↓reduceDIte] using hex.choose_spec.1

/-- Quantization equation $(2M + 1) p_l + 2\eta(p_l) = (2M + 1) k_l$ for `quantizedMomentum`. -/
theorem quantizedMomentum_eq (hv : IsAdmissiblePotential v J) (hJM : J ≤ M)
    {l : ℕ} (hl1 : 1 ≤ l) (hl2 : l ≤ 2 * M) :
    (2 * (M : ℝ) + 1) * quantizedMomentum v J M l +
      2 * scatteringPhase v J (quantizedMomentum v J M l) =
      (2 * (M : ℝ) + 1) * unperturbedMomentum (2 * M) l := by
  classical
  have hex := (existsUnique_quantizedMomentum hv hJM hl1 hl2).exists
  simpa only [quantizedMomentum, hex, ↓reduceDIte] using hex.choose_spec.2

/-- Simplified quantization identity $(2M + 1) p_l + 2\eta(p_l) = \pi l$. -/
theorem quantizedMomentum_eq_pi_mul (hv : IsAdmissiblePotential v J) (hJM : J ≤ M)
    {l : ℕ} (hl1 : 1 ≤ l) (hl2 : l ≤ 2 * M) :
    (2 * (M : ℝ) + 1) * quantizedMomentum v J M l +
      2 * scatteringPhase v J (quantizedMomentum v J M l) = Real.pi * (l : ℝ) := by
  rw [quantizedMomentum_eq hv hJM hl1 hl2, unperturbedMomentum_def]; push_cast
  have hne : (2 * (M : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hne]

/-- Uniqueness characterization of `quantizedMomentum`. -/
theorem quantizedMomentum_unique (hv : IsAdmissiblePotential v J) (hJM : J ≤ M)
    {l : ℕ} (hl1 : 1 ≤ l) (hl2 : l ≤ 2 * M) {p : ℝ}
    (hp : (2 * (M : ℝ) + 1) * p + 2 * scatteringPhase v J p =
      (2 * (M : ℝ) + 1) * unperturbedMomentum (2 * M) l) :
    p = quantizedMomentum v J M l :=
  (strictMono_quantizationPhase hv hJM).injective
    (hp.trans (quantizedMomentum_eq hv hJM hl1 hl2).symm)

/-- Strict monotonicity $p_{l_1} < p_{l_2}$ of the quantized momenta for $1 \le l_1 < l_2 \le 2M$.
-/
theorem quantizedMomentum_strictMono (hv : IsAdmissiblePotential v J) (hJM : J ≤ M)
    {l₁ l₂ : ℕ} (hl1 : 1 ≤ l₁) (hlt : l₁ < l₂) (hl2 : l₂ ≤ 2 * M) :
    quantizedMomentum v J M l₁ < quantizedMomentum v J M l₂ := by
  have hltΦ : (2 * (M : ℝ) + 1) * quantizedMomentum v J M l₁ +
      2 * scatteringPhase v J (quantizedMomentum v J M l₁) <
      (2 * (M : ℝ) + 1) * quantizedMomentum v J M l₂ +
      2 * scatteringPhase v J (quantizedMomentum v J M l₂) := by
    rw [quantizedMomentum_eq_pi_mul hv hJM hl1 (by omega),
      quantizedMomentum_eq_pi_mul hv hJM (by omega) hl2]
    have hcast : (l₁ : ℝ) < (l₂ : ℝ) := by exact_mod_cast hlt
    nlinarith [Real.pi_pos]
  exact (strictMono_quantizationPhase hv hJM).lt_iff_lt.mp hltΦ

/-- Strict monotonicity $\omega(p_{l_1}) < \omega(p_{l_2})$ of the quantized energy levels. -/
theorem realDispersion_quantizedMomentum_strictMono (hv : IsAdmissiblePotential v J) (hJM : J ≤ M)
    {l₁ l₂ : ℕ} (hl1 : 1 ≤ l₁) (hlt : l₁ < l₂) (hl2 : l₂ ≤ 2 * M) :
    realDispersion (quantizedMomentum v J M l₁) <
      realDispersion (quantizedMomentum v J M l₂) := by
  have hm1 := quantizedMomentum_mem_Ioo hv hJM hl1 (by omega)
  have hm2 := quantizedMomentum_mem_Ioo hv hJM (by omega) hl2
  rw [realDispersion_def, realDispersion_def]
  linarith [Real.strictAntiOn_cos ⟨hm1.1.le, hm1.2.le⟩ ⟨hm2.1.le, hm2.2.le⟩
    (quantizedMomentum_strictMono hv hJM hl1 hlt hl2)]

private lemma realRegularSol_step (p : ℝ) (j : ℕ) :
    (v (j + 1) + 2) * (regularSol (fun k ↦ (v k : ℂ)) (Complex.exp (Complex.I * p)) (j + 1)).re -
      (regularSol (fun k ↦ (v k : ℂ)) (Complex.exp (Complex.I * p)) j).re -
      (regularSol (fun k ↦ (v k : ℂ)) (Complex.exp (Complex.I * p)) (j + 2)).re =
      realDispersion p *
        (regularSol (fun k ↦ (v k : ℂ)) (Complex.exp (Complex.I * p)) (j + 1)).re := by
  have hact := halfLineAction_regularSol (fun k ↦ (v k : ℂ))
    (Complex.exp (Complex.I * (p : ℂ))) (j := j + 1) (by omega)
  rw [halfLineAction_apply, Nat.add_sub_cancel, dispersion_exp_I_mul] at hact
  have hre := congrArg Complex.re hact
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at hre
  linarith

private lemma tridiag_mulVec {n : ℕ} (d x : Fin n → ℝ) (i : Fin n) :
    (Matrix.of (fun r c : Fin n ↦
      if r = c then d r else if r.1 + 1 = c.1 ∨ c.1 + 1 = r.1 then -1 else 0) *ᵥ x) i =
      d i * x i - (if h : 0 < i.1 then x ⟨i.1 - 1, by omega⟩ else 0) -
        (if h : i.1 + 1 < n then x ⟨i.1 + 1, h⟩ else 0) := by
  classical
  rw [Matrix.mulVec, dotProduct]
  have hsplit : ∀ j : Fin n,
      (Matrix.of (fun r c : Fin n ↦ if r = c then d r
        else if r.1 + 1 = c.1 ∨ c.1 + 1 = r.1 then -1 else 0) i j) * x j =
      (if j = i then d i * x i else 0) + (if j.1 + 1 = i.1 then -x j else 0) +
        (if i.1 + 1 = j.1 then -x j else 0) := fun j ↦ by
    rw [Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, Nat.succ_ne_self, add_zero]
    · by_cases h1 : i.1 + 1 = j.1 <;> by_cases h2 : j.1 + 1 = i.1
      · exfalso; omega
      · simp [hij, Ne.symm hij, h1, h2]
      · simp [hij, Ne.symm hij, h1, h2]
      · simp [hij, Ne.symm hij, h1, h2]
  simp_rw [hsplit, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hL : ∑ j : Fin n, (if j.1 + 1 = i.1 then -x j else 0) =
      if h : 0 < i.1 then -x ⟨i.1 - 1, by omega⟩ else 0 := by
    split_ifs with hi
    · have heq : ∀ j : Fin n, (j.1 + 1 = i.1) ↔ j = ⟨i.1 - 1, by omega⟩ := fun j ↦
        ⟨fun h ↦ Fin.ext (by dsimp; omega), fun h ↦ by subst h; dsimp; omega⟩
      simp only [heq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
  have hR : ∑ j : Fin n, (if i.1 + 1 = j.1 then -x j else 0) =
      if h : i.1 + 1 < n then -x ⟨i.1 + 1, h⟩ else 0 := by
    split_ifs with hi
    · have heq : ∀ j : Fin n, (i.1 + 1 = j.1) ↔ j = ⟨i.1 + 1, hi⟩ := fun j ↦
        ⟨fun h ↦ Fin.ext h.symm, fun h ↦ by subst h; rfl⟩
      simp only [heq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
  rw [hL, hR]; split_ifs <;> ring

private lemma mulVec_halfMatrix_of_bc (b : Fin M → ℝ) (s : ℝ) (u : ℕ → ℝ)
    (hu0 : u 0 = 0) (hubc : u (M + 1) = -s * u M) (i : Fin M) :
    (Matrix.of (fun r c : Fin M ↦ if r = c then (if (r : ℕ) + 1 = M then b r + s else b r)
        else if (r : ℕ) + 1 = c ∨ (c : ℕ) + 1 = r then -1 else 0) *ᵥ
      fun k : Fin M ↦ u (k.1 + 1)) i = b i * u (i.1 + 1) - u i.1 - u (i.1 + 2) := by
  rw [tridiag_mulVec]
  have hprev : (if h : 0 < i.1 then u ((⟨i.1 - 1, by omega⟩ : Fin M).1 + 1) else 0) = u i.1 := by
    by_cases h0 : 0 < i.1
    · simp only [h0, ↓reduceDIte, Nat.sub_add_cancel h0]
    · have hi0 : i.1 = 0 := by omega
      simp only [hi0, Nat.lt_irrefl, ↓reduceDIte, hu0]
  dsimp only at hprev ⊢
  rw [hprev]
  by_cases hM : (i : ℕ) + 1 = M
  · simp only [hM, ↓reduceIte, Nat.lt_irrefl, ↓reduceDIte]
    rw [show i.1 + 2 = M + 1 by omega, hubc]
    ring
  · have h1 : (i : ℕ) + 1 < M := by omega
    simp only [hM, h1, ↓reduceIte, ↓reduceDIte]

private lemma sin_quantized_bc (hv : IsAdmissiblePotential v J) (hJM : J ≤ M)
    {l : ℕ} (hl1 : 1 ≤ l) (hl2 : l ≤ 2 * M) :
    (Odd l → (regularSol (fun k ↦ (v k : ℂ))
        (Complex.exp (Complex.I * (quantizedMomentum v J M l : ℂ))) (M + 1)).re =
      (regularSol (fun k ↦ (v k : ℂ))
        (Complex.exp (Complex.I * (quantizedMomentum v J M l : ℂ))) M).re) ∧
    (Even l → (regularSol (fun k ↦ (v k : ℂ))
        (Complex.exp (Complex.I * (quantizedMomentum v J M l : ℂ))) (M + 1)).re =
      -(regularSol (fun k ↦ (v k : ℂ))
        (Complex.exp (Complex.I * (quantizedMomentum v J M l : ℂ))) M).re) := by
  let p := quantizedMomentum v J M l
  have hpIoo := quantizedMomentum_mem_Ioo hv hJM hl1 hl2
  have hsin : Real.sin p ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hpIoo.1 hpIoo.2).ne'
  have hM := congrArg Complex.re (regularSol_exp_of_ge hv hsin hJM)
  have hM1 := congrArg Complex.re (regularSol_exp_of_ge hv hsin (by omega : J ≤ M + 1))
  simp only [Complex.ofReal_re] at hM hM1
  have hq := quantizedMomentum_eq_pi_mul hv hJM hl1 hl2
  constructor
  · rintro ⟨m, rfl⟩; rw [hM, hM1]; congr 1
    rw [show p * ((M + 1 : ℕ) : ℝ) + scatteringPhase v J p =
        Real.pi - (p * (M : ℝ) + scatteringPhase v J p) + (m : ℤ) * (2 * Real.pi) by
          push_cast at hq ⊢; linarith, Real.sin_add_int_mul_two_pi, Real.sin_pi_sub]
  · rintro ⟨m, rfl⟩; rw [hM, hM1, ← mul_neg]; congr 1
    rw [show p * ((M + 1 : ℕ) : ℝ) + scatteringPhase v J p =
        -(p * (M : ℝ) + scatteringPhase v J p) + (m : ℤ) * (2 * Real.pi) by
          push_cast at hq ⊢; linarith, Real.sin_add_int_mul_two_pi, Real.sin_neg]

private lemma isRoot_charpoly_of_mulVec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    {μ : ℝ} (hx : x ≠ 0) (heig : A *ᵥ x = μ • x) : A.charpoly.IsRoot μ := by
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly]; by_contra hdet
  have h0 : (Matrix.scalar (Fin n) μ - A) *ᵥ x = 0 := by
    ext i; simp only [Matrix.sub_mulVec, Pi.sub_apply, Matrix.scalar_apply,
      Matrix.mulVec_diagonal, heig, Pi.smul_apply, smul_eq_mul, sub_self, Pi.zero_apply]
  have hmul : (Matrix.scalar (Fin n) μ - A)⁻¹ *ᵥ ((Matrix.scalar (Fin n) μ - A) *ᵥ x) = 0 := by
    rw [h0, Matrix.mulVec_zero]
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
    Matrix.one_mulVec] at hmul
  exact hx hmul

private lemma charpoly_eq_prod_of_roots {n : ℕ} {P : ℝ[X]} (hmon : P.Monic)
    (hdeg : P.natDegree = n) {μ : Fin n → ℝ} (hinj : Function.Injective μ)
    (hroots : ∀ i : Fin n, P.IsRoot (μ i)) :
    P = ∏ i : Fin n, (X - C (μ i)) := by
  obtain ⟨Q, hQ⟩ : (∏ i : Fin n, (X - C (μ i))) ∣ P :=
    Finset.prod_dvd_of_coprime
      (fun i _ j _ hij ↦ Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun h ↦ hij (hinj h))))
      (fun i _ ↦ Polynomial.dvd_iff_isRoot.mpr (hroots i))
  have hpm : (∏ i : Fin n, (X - C (μ i))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (μ i)
  have hpd : (∏ i : Fin n, (X - C (μ i))).natDegree = n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (μ i)]; simp
  have hQne : Q ≠ 0 := fun h0 ↦ hmon.ne_zero (by rw [hQ, h0, mul_zero])
  have hQdeg : Q.natDegree = 0 := by
    have := congrArg Polynomial.natDegree hQ
    rw [hdeg, Polynomial.natDegree_mul hpm.ne_zero hQne, hpd] at this; omega
  have hQlc : Q.coeff 0 = 1 := by
    have := congrArg Polynomial.leadingCoeff hQ
    rw [hmon.leadingCoeff, Polynomial.leadingCoeff_mul, hpm.leadingCoeff, one_mul,
      Polynomial.leadingCoeff, hQdeg] at this
    exact this.symm
  rw [hQ, Polynomial.eq_C_of_natDegree_eq_zero hQdeg, hQlc, map_one, mul_one]

private lemma strictMono_even_odd_levels (hv : IsAdmissiblePotential v J) (hJM : J ≤ M)
    (c : ℕ) (hc1 : 1 ≤ c) (hc2 : c ≤ 2) :
    StrictMono (fun m : Fin M ↦ realDispersion (quantizedMomentum v J M (2 * m.1 + c))) :=
  fun a b hab ↦ realDispersion_quantizedMomentum_strictMono hv hJM (by omega)
    (by omega : 2 * a.1 + c < 2 * b.1 + c) (by omega)

private lemma charpoly_halfMatrix_truncated (hv : IsAdmissiblePotential v J) (hJM : J ≤ M)
    (s : ℝ) (c : ℕ) (hc1 : 1 ≤ c) (hc2 : c ≤ 2)
    (hbc : ∀ m : Fin M,
      (regularSol (fun j ↦ (v j : ℂ))
        (Complex.exp (Complex.I * (quantizedMomentum v J M (2 * m.1 + c) : ℂ))) (M + 1)).re =
      -s * (regularSol (fun j ↦ (v j : ℂ))
        (Complex.exp (Complex.I * (quantizedMomentum v J M (2 * m.1 + c) : ℂ))) M).re) :
    (Matrix.of (fun r k : Fin M ↦ if r = k then
        (if (r : ℕ) + 1 = M then (v (r.1 + 1) + 2) + s else v (r.1 + 1) + 2)
      else if (r : ℕ) + 1 = k ∨ (k : ℕ) + 1 = r then -1 else 0)).charpoly =
      ∏ m : Fin M, (X - C (realDispersion (quantizedMomentum v J M (2 * m.1 + c)))) := by
  refine charpoly_eq_prod_of_roots (Matrix.charpoly_monic _)
    (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin])
    (strictMono_even_odd_levels hv hJM c hc1 hc2).injective fun m ↦ ?_
  let p := quantizedMomentum v J M (2 * m.1 + c)
  let u : ℕ → ℝ := fun k ↦
    (regularSol (fun j ↦ (v j : ℂ)) (Complex.exp (Complex.I * (p : ℂ))) k).re
  have hune : (fun k : Fin M ↦ u (k.1 + 1)) ≠ 0 := fun h0 ↦ by
    have hval := congrFun h0 ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) m.isLt⟩; simp [u] at hval
  refine isRoot_charpoly_of_mulVec hune ?_
  ext i
  rw [mulVec_halfMatrix_of_bc (fun k : Fin M ↦ v (k.1 + 1) + 2) s u (by simp [u]) (hbc m) i,
    Pi.smul_apply, smul_eq_mul]
  exact realRegularSol_step p i.1

/-- Complete factorization of the characteristic polynomial of the even-sector half-chain matrix
$H^{(ev)}(b^{(M)})$ into $\prod_{m=0}^{M-1} (X - \omega(p_{2m+1}))$ for every $M \ge J$. -/
theorem charpoly_evenHalfMatrix_truncatedEvenPotential (hv : IsAdmissiblePotential v J)
    (hJM : J ≤ M) :
    (evenHalfMatrix (fun i : Fin M ↦ v (i.1 + 1) + 2)).charpoly =
      ∏ m : Fin M, (X - C (realDispersion (quantizedMomentum v J M (2 * m.1 + 1)))) := by
  have hmat : evenHalfMatrix (fun k : Fin M ↦ v (k.1 + 1) + 2) =
      Matrix.of (fun r c : Fin M ↦ if r = c then
        (if (r : ℕ) + 1 = M then (v (r.1 + 1) + 2) + (-1) else v (r.1 + 1) + 2)
        else if (r : ℕ) + 1 = c ∨ (c : ℕ) + 1 = r then -1 else 0) := by
    ext r c; rw [evenHalfMatrix_apply, Matrix.of_apply]; split_ifs <;> ring
  rw [hmat]
  exact charpoly_halfMatrix_truncated hv hJM (-1) 1 (by omega) (by omega) fun m ↦ by
    simpa using (sin_quantized_bc hv hJM (by omega) (by omega)).1 ⟨m.1, rfl⟩

/-- Complete factorization of the characteristic polynomial of the odd-sector half-chain matrix
$H^{(od)}(b^{(M)})$ into $\prod_{m=0}^{M-1} (X - \omega(p_{2m+2}))$ for every $M \ge J$. -/
theorem charpoly_oddHalfMatrix_truncatedEvenPotential (hv : IsAdmissiblePotential v J)
    (hJM : J ≤ M) :
    (oddHalfMatrix (fun i : Fin M ↦ v (i.1 + 1) + 2)).charpoly =
      ∏ m : Fin M, (X - C (realDispersion (quantizedMomentum v J M (2 * m.1 + 2)))) := by
  rw [oddHalfMatrix_def]
  exact charpoly_halfMatrix_truncated hv hJM 1 2 (by omega) (by omega) fun m ↦ by
    simpa using (sin_quantized_bc hv hJM (by omega) (by omega)).2 ⟨m.1 + 1, by omega⟩

private lemma eigenvalues₀_eq_of_charpoly_prod {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {μ : Fin n → ℝ} (hmono : StrictMono μ)
    (hcp : A.charpoly = ∏ i : Fin n, (X - C (μ i))) (i : Fin n) :
    hA.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm ⟨n - 1 - i.1, by omega⟩) = μ i := by
  let rev : Fin n → Fin n := fun k ↦ ⟨n - 1 - k.1, by omega⟩
  let g : Fin n → ℝ := μ ∘ rev
  have hbij : Function.Bijective rev :=
    ⟨fun a b h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp [rev] at this; omega),
     fun b ↦ ⟨rev b, Fin.ext (by dsimp [rev]; omega)⟩⟩
  have hroots : A.charpoly.roots = Finset.univ.val.map g := by
    rw [hcp, Polynomial.roots_prod _ Finset.univ
      (Finset.prod_ne_zero_iff.mpr fun k _ ↦ Polynomial.X_sub_C_ne_zero _)]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    rw [← Multiset.map_map]
    have hmap : (Finset.univ : Finset (Fin n)).val.map rev =
        (Finset.univ.map (Equiv.ofBijective rev hbij).toEmbedding).val := rfl
    rw [hmap, Finset.map_univ_equiv]
  have hlist_sorted : (List.ofFn g).Pairwise (· ≥ ·) := by
    rw [List.pairwise_iff_getElem]; intro a b ha hb hab
    simp only [List.getElem_ofFn]; exact hmono.monotone (Fin.mk_le_mk.mpr (by dsimp [rev]; omega))
  have hperm : (A.charpoly.roots.map RCLike.re).sort (· ≥ ·) = List.ofFn g := by
    have hms : (A.charpoly.roots.map RCLike.re : Multiset ℝ) = ↑(List.ofFn g) := by
      rw [hroots, Multiset.map_map]; simp only [Function.comp_def, RCLike.re_to_real]
      exact Fin.univ_val_map g
    rw [hms, Multiset.coe_sort]; exact List.mergeSort_eq_self (· ≥ ·) hlist_sorted
  have hget := congrArg (fun L : List ℝ ↦ L[n - 1 - i.1]?)
    (hA.sort_roots_charpoly_eq_eigenvalues₀.symm.trans hperm)
  simp only [List.getElem?_ofFn, Fintype.card_fin, (by omega : n - 1 - i.1 < n), ↓reduceDIte,
    Option.some.injEq] at hget
  simpa [g, rev, show n - 1 - (n - 1 - i.1) = i.1 by omega] using hget

/-- Ordered eigenvalues of the even-sector and odd-sector half-chain matrices $H^{(ev)}(b^{(M)})$
and $H^{(od)}(b^{(M)})$ equal $\omega(p_{2m+1})$ and $\omega(p_{2m+2})$ respectively (listed in
descending order by `eigenvalues₀`) for every $M \ge J$. -/
theorem eigenvalues_truncatedEvenPotential_eq_realDispersion (hv : IsAdmissiblePotential v J)
    (hJM : J ≤ M) (m : Fin M) :
    (isHermitian_evenHalfMatrix_real (fun i : Fin M ↦ v (i.1 + 1) + 2)).eigenvalues₀
        (Fin.cast (Fintype.card_fin M).symm ⟨M - 1 - m.1, by omega⟩) =
      realDispersion (quantizedMomentum v J M (2 * m.1 + 1)) ∧
    (isHermitian_oddHalfMatrix_real (fun i : Fin M ↦ v (i.1 + 1) + 2)).eigenvalues₀
        (Fin.cast (Fintype.card_fin M).symm ⟨M - 1 - m.1, by omega⟩) =
      realDispersion (quantizedMomentum v J M (2 * m.1 + 2)) :=
  ⟨eigenvalues₀_eq_of_charpoly_prod _ (strictMono_even_odd_levels hv hJM 1 (by omega) (by omega))
      (charpoly_evenHalfMatrix_truncatedEvenPotential hv hJM) m,
   eigenvalues₀_eq_of_charpoly_prod _ (strictMono_even_odd_levels hv hJM 2 (by omega) (by omega))
      (charpoly_oddHalfMatrix_truncatedEvenPotential hv hJM) m⟩

end Quantization

/-! ### 2. Concrete Intended-Domain Witnesses and Degree-$3$ Counterexample -/

/-- Single-site potential supported at $j = 1$ with amplitude $c \in \mathbb{R}$. -/
def singleSitePotential (c : ℝ) : ℕ → ℝ := fun j ↦ if j = 1 then c else 0

/-- Definitional formula for `singleSitePotential`. -/
theorem singleSitePotential_def (c : ℝ) :
    singleSitePotential c = fun j ↦ if j = 1 then c else 0 := by rfl

/-- Pointwise evaluation of `singleSitePotential`. -/
@[simp, grind =] theorem singleSitePotential_apply (c : ℝ) (j : ℕ) :
    singleSitePotential c j = if j = 1 then c else 0 := by rfl

/-- Exact Jost polynomial $\hat{F}(z) = 1 + c z$ for `singleSitePotential c` at $J = 1$. -/
theorem jostPoly_singleSitePotential (c : ℝ) :
    jostPoly (singleSitePotential c) 1 = 1 + C c * X := by rw [jostPoly_def]; simp

/-- Admissibility of `singleSitePotential c` at $J = 1$ whenever $|c| < 1$. -/
theorem isAdmissiblePotential_singleSitePotential {c : ℝ} (hc : |c| < 1) :
    IsAdmissiblePotential (singleSitePotential c) 1 := by
  rw [isAdmissiblePotential_iff, hasCompactSupportAt_iff, hasNoBoundStates_iff,
    hasNoSemiBoundStates_iff, jostPoly_singleSitePotential]
  refine ⟨fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ by omega, fun z hz h0 ↦ ?_,
    by simp only [eval_add, eval_one, eval_mul, eval_C, eval_X, mul_one, mul_neg_one]
       exact ⟨by linarith [(abs_lt.mp hc).1], by linarith [(abs_lt.mp hc).2]⟩⟩
  simp only [map_add, map_one, map_mul, aeval_C, aeval_X, Complex.coe_algebraMap] at h0
  have hnorm : ‖(c : ℂ) * z‖ = 1 := by rw [show (c : ℂ) * z = -1 by linear_combination h0]; simp
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at hnorm
  nlinarith [abs_nonneg c, norm_nonneg z]

/-- Concrete non-trivial admissible witness with $c = 3/10$ at $J = 1$. -/
theorem isAdmissiblePotential_singleSitePotential_witness :
    IsAdmissiblePotential (singleSitePotential (3 / 10)) 1 :=
  isAdmissiblePotential_singleSitePotential (by norm_num)

/-- Admissible potential supported at $j = 2$ ($v_1 = 0$, $v_2 = 1/4$) whose Jost polynomial has
degree $2J - 1 = 3 > J = 2$. -/
def degreeThreeCounterexamplePotential : ℕ → ℝ := fun j ↦ if j = 2 then (1 / 4 : ℝ) else 0

/-- Exact Jost polynomial $\hat{F}(z) = 1 + \frac{1}{4} z (z^2 + 1)$ of
`degreeThreeCounterexamplePotential` at $J = 2$. -/
theorem jostPoly_degreeThreeCounterexamplePotential :
    jostPoly degreeThreeCounterexamplePotential 2 = 1 + C (1 / 4 : ℝ) * X * (X ^ 2 + 1) := by
  rw [jostPoly_def, show Finset.Icc 1 2 = {1, 2} by decide,
    Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2)]
  simp only [degreeThreeCounterexamplePotential, show (1 : ℕ) ≠ 2 by norm_num, ↓reduceIte,
    map_zero, zero_mul, zero_add, regularPoly_succ_succ, regularPoly_one, regularPoly_zero]; ring

/-- Counterexample showing that for $J = 2$, an admissible potential can have $2J - 1 = 3 > J$
complex roots outside the closed unit disk, refuting the literal $n = 1, \dots, J$ index bound. -/
theorem isAdmissiblePotential_degreeThreeCounterexample :
    IsAdmissiblePotential degreeThreeCounterexamplePotential 2 ∧
      (jostPoly degreeThreeCounterexamplePotential 2).natDegree = 3 ∧
      ((jostPoly degreeThreeCounterexamplePotential 2).map (algebraMap ℝ ℂ)).roots.card = 3 := by
  have hadm : IsAdmissiblePotential degreeThreeCounterexamplePotential 2 := by
    rw [isAdmissiblePotential_iff, hasCompactSupportAt_iff, hasNoBoundStates_iff,
      hasNoSemiBoundStates_iff, jostPoly_degreeThreeCounterexamplePotential]
    refine ⟨fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ by omega, fun z hz h0 ↦ ?_,
      by simp only [eval_add, eval_one, eval_mul, eval_pow, eval_C, eval_X]
         constructor <;> norm_num⟩
    simp only [map_add, map_one, map_mul, map_pow, aeval_C, aeval_X, Complex.coe_algebraMap] at h0
    have hnorm : ‖((1 / 4 : ℝ) : ℂ) * z * (z ^ 2 + 1)‖ = 1 := by
      rw [show ((1 / 4 : ℝ) : ℂ) * z * (z ^ 2 + 1) = -1 by linear_combination h0]; simp
    have hle : ‖((1 / 4 : ℝ) : ℂ) * z * (z ^ 2 + 1)‖ < 1 := by
      calc ‖((1 / 4 : ℝ) : ℂ) * z * (z ^ 2 + 1)‖
          = (1 / 4 : ℝ) * ‖z‖ * ‖z ^ 2 + 1‖ := by
              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]; norm_num
        _ ≤ (1 / 4 : ℝ) * ‖z‖ * (‖z‖ ^ 2 + 1) := by
              gcongr; exact (norm_add_le _ _).trans (by rw [norm_pow, norm_one])
        _ < 1 := by nlinarith [norm_nonneg z]
    linarith
  have hdeg : (jostPoly degreeThreeCounterexamplePotential 2).natDegree = 3 := by
    simpa using (natDegree_and_leadingCoeff_jostPoly degreeThreeCounterexamplePotential
      (J := 2) (by omega) (by simp [degreeThreeCounterexamplePotential])).1
  exact ⟨hadm, hdeg, by
    rw [IsAlgClosed.card_roots_eq_natDegree,
      Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, hdeg]⟩

end Papers.arxiv_1404_4325
