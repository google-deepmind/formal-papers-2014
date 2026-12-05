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

public import Mathlib.Order.Filter.AtTopBot.Defs
public import Papers.arxiv_1404_4325.DispersionFlowBounds
public import Papers.arxiv_1404_4325.FiniteIntervalProduct

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Finite-Volume Coulomb Cancellation and Large-$M$ Asymptotic Expansion

Logarithmic dispersion-difference sum $S_m$ (Eq. (4.8)), quotient $R_m(q)$ (Eq. (4.14)),
leading and quadratic asymptotic terms $S_m^{(0)}$ (Eq. (4.10)) and $S_m^{(1)}$ (Eq. (4.11)),
finite-volume Coulomb energy cancellation $\sum_{m=1}^M S_m = 0$ (Eq. (4.7)), uniform
$O(M^{-2})$ approximation of $S_m$, and zero-limit law Eq. (4.22), proved under standard Lean
axioms.

## Main declarations

- `quantizedLogDiffSum`, `quantizedLogDiffSum_def`: logarithmic dispersion-difference sum $S_m$
  (Eq. (4.8)).
- `leadQuotient`, `leadQuotient_def`, `leadQuotient_two_pi_sub`: integrand quotient $R_m(q)$
  (Eq. (4.14)) and its reflection symmetry $R_m(2\pi - q) = R_m(q)$.
- `leadingAsympTerm`, `leadingAsympTerm_def`, `leadingAsympTerm_eq_sum_leadQuotient`: leading
  asymptotic sum $S_m^{(0)}$ (Eqs. (4.10) and (4.13)).
- `quadraticAsympTerm`, `quadraticAsympTerm_def`: quadratic asymptotic sum $S_m^{(1)}$
  (Eq. (4.11)).
- `realDispersion_unperturbedMomentum_ne`, `realDispersion_quantizedMomentum_ne`,
  `sum_quantizedLogDiffSum_eq_zero`, `abs_quantizedLogDiffSum_sub_le`,
  `tendsto_sum_leading_add_quadratic_zero`: finite-volume cancellation (Eq. (4.7)), uniform
  $O(M^{-2})$ expansion, and zero-limit law (Eq. (4.22)).

## Source correspondence

Corresponds to Section 4 (Eqs. (4.7)–(4.14) and Eq. (4.22), lines 452–556) of
`main.tex` (`arXiv:1404.4325v1`).
-/

public section

noncomputable section

open scoped BigOperators Topology
open Filter

namespace Papers.arxiv_1404_4325

private lemma deriv_realDispersion_fun : deriv realDispersion = fun p ↦ 2 * Real.sin p :=
  funext deriv_realDispersion

private lemma abs_le_of_deriv_le_ball' {g g' : ℝ → ℝ} {M x y : ℝ}
    (hd : ∀ z, |z - x| ≤ |y - x| → HasDerivAt g (g' z) z)
    (hb : ∀ z, |z - x| ≤ |y - x| → |g' z| ≤ M) (hx0 : g x = 0) :
    |g y| ≤ M * |y - x| := by
  let s := Set.Icc (x - |y - x|) (x + |y - x|)
  have hx : x ∈ s := ⟨by linarith [abs_nonneg (y - x)], by linarith [abs_nonneg (y - x)]⟩
  have hy : y ∈ s := ⟨by linarith [neg_abs_le (y - x)], by linarith [le_abs_self (y - x)]⟩
  have hball : ∀ z ∈ s, |z - x| ≤ |y - x| :=
    fun z hz ↦ abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hmvt := (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le
    (fun z hz ↦ (hd z (hball z hz)).differentiableAt)
    (fun z hz ↦ by rw [Real.norm_eq_abs, (hd z (hball z hz)).deriv]; exact hb z (hball z hz)) hx hy
  rwa [hx0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt

private lemma abs_log_one_add_sub_le {r : ℝ} (hr : |r| ≤ 1 / 2) :
    |Real.log (1 + r) - (r - r ^ 2 / 2)| ≤ 2 * |r| ^ 3 := by
  have h := abs_le_of_deriv_le_ball' (g := fun x ↦ Real.log (1 + x) - (x - x ^ 2 / 2))
    (g' := fun x ↦ x ^ 2 / (1 + x)) (M := 2 * |r| ^ 2) (x := 0) (y := r)
    (fun z hz ↦ by
      rw [sub_zero, sub_zero] at hz
      have h1z : 0 < 1 + z := by linarith [(abs_le.mp (hz.trans hr)).1]
      exact (((Real.hasDerivAt_log h1z.ne').comp z ((hasDerivAt_id' z).const_add 1)).sub
        ((hasDerivAt_id' z).sub (((hasDerivAt_id' z).pow 2).div_const 2))).congr_deriv
        (by field_simp [h1z.ne']; ring))
    (fun z hz ↦ by
      rw [sub_zero, sub_zero] at hz
      have h1z : 1 / 2 ≤ 1 + z := by linarith [(abs_le.mp (hz.trans hr)).1]
      rw [abs_div, abs_of_nonneg (sq_nonneg z), abs_of_pos (by linarith)]
      calc z ^ 2 / (1 + z) ≤ z ^ 2 / (1 / 2) :=
            div_le_div_of_nonneg_left (sq_nonneg z) (by positivity) h1z
        _ = 2 * |z| ^ 2 := by rw [sq_abs]; ring
        _ ≤ 2 * |r| ^ 2 := by gcongr)
    (by simp)
  simpa only [sub_zero, show 2 * |r| ^ 2 * |r| = 2 * |r| ^ 3 by ring] using h

/-- Logarithmic dispersion-difference sum $S_m$ (Eq. (4.8)). -/
def quantizedLogDiffSum (v : ℕ → ℝ) (J M m : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 M,
    (Real.log |realDispersion (quantizedMomentum v J M (2 * n - 1)) -
        realDispersion (quantizedMomentum v J M (2 * m))| -
      Real.log |realDispersion (unperturbedMomentum (2 * M) (2 * n - 1)) -
        realDispersion (unperturbedMomentum (2 * M) (2 * m))|)

/-- Definitional formula for `quantizedLogDiffSum`. -/
theorem quantizedLogDiffSum_def (v : ℕ → ℝ) (J M m : ℕ) :
    quantizedLogDiffSum v J M m = ∑ n ∈ Finset.Icc 1 M,
      (Real.log |realDispersion (quantizedMomentum v J M (2 * n - 1)) -
          realDispersion (quantizedMomentum v J M (2 * m))| -
        Real.log |realDispersion (unperturbedMomentum (2 * M) (2 * n - 1)) -
          realDispersion (unperturbedMomentum (2 * M) (2 * m))|) := by rfl

/-- Integrand quotient $R_m(q) = \frac{\omega'(k_{2m})\eta(k_{2m}) - \omega'(q)\eta(q)}
{\omega(q) - \omega(k_{2m})}$ (Eq. (4.14)). -/
def leadQuotient (v : ℕ → ℝ) (J M m : ℕ) (q : ℝ) : ℝ :=
  (deriv realDispersion (unperturbedMomentum (2 * M) (2 * m)) *
      scatteringPhase v J (unperturbedMomentum (2 * M) (2 * m)) -
    deriv realDispersion q * scatteringPhase v J q) /
    (realDispersion q - realDispersion (unperturbedMomentum (2 * M) (2 * m)))

/-- Definitional formula for `leadQuotient`. -/
theorem leadQuotient_def (v : ℕ → ℝ) (J M m : ℕ) (q : ℝ) :
    leadQuotient v J M m q =
      (deriv realDispersion (unperturbedMomentum (2 * M) (2 * m)) *
          scatteringPhase v J (unperturbedMomentum (2 * M) (2 * m)) -
        deriv realDispersion q * scatteringPhase v J q) /
        (realDispersion q - realDispersion (unperturbedMomentum (2 * M) (2 * m))) := by rfl

/-- Reflection symmetry $R_m(2\pi - q) = R_m(q)$ of `leadQuotient`. -/
theorem leadQuotient_two_pi_sub {v : ℕ → ℝ} {J : ℕ} (hv : IsAdmissiblePotential v J)
    (M m : ℕ) (q : ℝ) :
    leadQuotient v J M m (2 * Real.pi - q) = leadQuotient v J M m q := by
  simp only [leadQuotient_def, realDispersion_two_pi_sub, deriv_realDispersion,
    Real.sin_two_pi_sub]
  have hη : scatteringPhase v J (2 * Real.pi - q) = -scatteringPhase v J q := by
    have h1 := scatteringPhase_periodic v J (-q)
    rwa [show -q + 2 * Real.pi = 2 * Real.pi - q by ring, scatteringPhase_neg hv] at h1
  rw [hη]; ring

/-- Leading asymptotic term $S_m^{(0)}$ (Eq. (4.10)). -/
def leadingAsympTerm (v : ℕ → ℝ) (J M m : ℕ) : ℝ :=
  (2 / (2 * (M : ℝ) + 1)) * ∑ n ∈ Finset.Icc 1 M,
    (deriv realDispersion (unperturbedMomentum (2 * M) (2 * m)) *
        scatteringPhase v J (unperturbedMomentum (2 * M) (2 * m)) -
      deriv realDispersion (unperturbedMomentum (2 * M) (2 * n - 1)) *
        scatteringPhase v J (unperturbedMomentum (2 * M) (2 * n - 1))) /
      (realDispersion (unperturbedMomentum (2 * M) (2 * n - 1)) -
        realDispersion (unperturbedMomentum (2 * M) (2 * m)))

/-- Definitional formula for `leadingAsympTerm`. -/
theorem leadingAsympTerm_def (v : ℕ → ℝ) (J M m : ℕ) :
    leadingAsympTerm v J M m = (2 / (2 * (M : ℝ) + 1)) * ∑ n ∈ Finset.Icc 1 M,
      (deriv realDispersion (unperturbedMomentum (2 * M) (2 * m)) *
          scatteringPhase v J (unperturbedMomentum (2 * M) (2 * m)) -
        deriv realDispersion (unperturbedMomentum (2 * M) (2 * n - 1)) *
          scatteringPhase v J (unperturbedMomentum (2 * M) (2 * n - 1))) /
        (realDispersion (unperturbedMomentum (2 * M) (2 * n - 1)) -
          realDispersion (unperturbedMomentum (2 * M) (2 * m))) := by rfl

/-- Expression of `leadingAsympTerm` as the discrete sum of `leadQuotient` (Eq. (4.13)). -/
theorem leadingAsympTerm_eq_sum_leadQuotient (v : ℕ → ℝ) (J M m : ℕ) :
    leadingAsympTerm v J M m =
      (2 / (2 * (M : ℝ) + 1)) *
        ∑ n ∈ Finset.Icc 1 M, leadQuotient v J M m (unperturbedMomentum (2 * M) (2 * n - 1)) := by
  rfl

/-- Quadratic asymptotic term $S_m^{(1)}$ (Eq. (4.11)). -/
def quadraticAsympTerm (v : ℕ → ℝ) (J M m : ℕ) : ℝ :=
  (2 / (2 * (M : ℝ) + 1) ^ 2) * ∑ n ∈ Finset.Icc 1 M,
    ((deriv (fun q ↦ deriv realDispersion q * scatteringPhase v J q ^ 2)
          (unperturbedMomentum (2 * M) (2 * n - 1)) -
        deriv (fun q ↦ deriv realDispersion q * scatteringPhase v J q ^ 2)
          (unperturbedMomentum (2 * M) (2 * m))) /
        (realDispersion (unperturbedMomentum (2 * M) (2 * n - 1)) -
          realDispersion (unperturbedMomentum (2 * M) (2 * m))) -
      ((deriv realDispersion (unperturbedMomentum (2 * M) (2 * m)) *
            scatteringPhase v J (unperturbedMomentum (2 * M) (2 * m)) -
          deriv realDispersion (unperturbedMomentum (2 * M) (2 * n - 1)) *
            scatteringPhase v J (unperturbedMomentum (2 * M) (2 * n - 1))) /
          (realDispersion (unperturbedMomentum (2 * M) (2 * n - 1)) -
            realDispersion (unperturbedMomentum (2 * M) (2 * m)))) ^ 2)

/-- Definitional formula for `quadraticAsympTerm`. -/
theorem quadraticAsympTerm_def (v : ℕ → ℝ) (J M m : ℕ) :
    quadraticAsympTerm v J M m = (2 / (2 * (M : ℝ) + 1) ^ 2) * ∑ n ∈ Finset.Icc 1 M,
      ((deriv (fun q ↦ deriv realDispersion q * scatteringPhase v J q ^ 2)
            (unperturbedMomentum (2 * M) (2 * n - 1)) -
          deriv (fun q ↦ deriv realDispersion q * scatteringPhase v J q ^ 2)
            (unperturbedMomentum (2 * M) (2 * m))) /
          (realDispersion (unperturbedMomentum (2 * M) (2 * n - 1)) -
            realDispersion (unperturbedMomentum (2 * M) (2 * m))) -
        ((deriv realDispersion (unperturbedMomentum (2 * M) (2 * m)) *
              scatteringPhase v J (unperturbedMomentum (2 * M) (2 * m)) -
            deriv realDispersion (unperturbedMomentum (2 * M) (2 * n - 1)) *
              scatteringPhase v J (unperturbedMomentum (2 * M) (2 * n - 1))) /
            (realDispersion (unperturbedMomentum (2 * M) (2 * n - 1)) -
              realDispersion (unperturbedMomentum (2 * M) (2 * m)))) ^ 2) := by rfl

/-- Nonvanishing $\omega(k_{2n-1}) \ne \omega(k_{2m})$ for all $1 \le n \le M$ and $0 \le m \le M$.
-/
theorem realDispersion_unperturbedMomentum_ne {M n m : ℕ} (hn1 : 1 ≤ n) (hnM : n ≤ M)
    (hmM : m ≤ M) :
    realDispersion (unperturbedMomentum (2 * M) (2 * n - 1)) ≠
      realDispersion (unperturbedMomentum (2 * M) (2 * m)) := by
  rcases lt_or_gt_of_ne (by omega : 2 * n - 1 ≠ 2 * m) with hlt | hgt
  · exact (realDispersion_unperturbedMomentum_strictMono_of_le (2 * M) hlt (by omega)).ne
  · exact (realDispersion_unperturbedMomentum_strictMono_of_le (2 * M) hgt (by omega)).ne'

/-- Nonvanishing $\omega(p_{2n-1}) \ne \omega(p_{2m})$ for all $M \ge J$ and $1 \le n, m \le M$. -/
theorem realDispersion_quantizedMomentum_ne {v : ℕ → ℝ} {J M : ℕ}
    (hv : IsAdmissiblePotential v J) (hJM : J ≤ M) {n m : ℕ} (hn1 : 1 ≤ n) (hnM : n ≤ M)
    (hm1 : 1 ≤ m) (hmM : m ≤ M) :
    realDispersion (quantizedMomentum v J M (2 * n - 1)) ≠
      realDispersion (quantizedMomentum v J M (2 * m)) := by
  rcases lt_or_gt_of_ne (by omega : 2 * n - 1 ≠ 2 * m) with hlt | hgt
  · exact (realDispersion_quantizedMomentum_strictMono hv hJM (by omega) hlt (by omega)).ne
  · exact (realDispersion_quantizedMomentum_strictMono hv hJM (by omega) hgt (by omega)).ne'

private lemma sum_fin_eq_sum_Icc (M : ℕ) (f : ℕ → ℝ) :
    ∑ i : Fin M, f (i.1 + 1) = ∑ k ∈ Finset.Icc 1 M, f k :=
  Finset.sum_bij (fun (i : Fin M) _ ↦ i.1 + 1)
    (fun i _ ↦ Finset.mem_Icc.mpr ⟨by omega, by have := i.2; omega⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by omega))
    (fun k hk ↦ ⟨⟨k - 1, by
        have := (Finset.mem_Icc.mp hk).1; have := (Finset.mem_Icc.mp hk).2; omega⟩,
      Finset.mem_univ _, by dsimp; have := (Finset.mem_Icc.mp hk).1; omega⟩)
    (fun _ _ ↦ rfl)

private lemma prod_fin_eq_prod_Icc (M : ℕ) (f : ℕ → ℝ) :
    ∏ i : Fin M, f (i.1 + 1) = ∏ k ∈ Finset.Icc 1 M, f k :=
  Finset.prod_bij (fun (i : Fin M) _ ↦ i.1 + 1)
    (fun i _ ↦ Finset.mem_Icc.mpr ⟨by omega, by have := i.2; omega⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by omega))
    (fun k hk ↦ ⟨⟨k - 1, by
        have := (Finset.mem_Icc.mp hk).1; have := (Finset.mem_Icc.mp hk).2; omega⟩,
      Finset.mem_univ _, by dsimp; have := (Finset.mem_Icc.mp hk).1; omega⟩)
    (fun _ _ ↦ rfl)

private lemma double_sum_fin_eq_Icc (M : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ n : Fin M, ∑ m : Fin M, f (n.1 + 1) (m.1 + 1) =
      ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M, f n m := by
  rw [sum_fin_eq_sum_Icc M (fun n ↦ ∑ m : Fin M, f n (m.1 + 1))]
  simp_rw [sum_fin_eq_sum_Icc M]
  exact Finset.sum_comm

/-- **Finite-volume Coulomb cancellation (Eq. (4.7))**: for every admissible potential $(v, J)$
and every $M \ge J$, $\sum_{m=1}^M S_m = 0$. -/
theorem sum_quantizedLogDiffSum_eq_zero {v : ℕ → ℝ} {J M : ℕ}
    (hv : IsAdmissiblePotential v J) (hJM : J ≤ M) :
    ∑ m ∈ Finset.Icc 1 M, quantizedLogDiffSum v J M m = 0 := by
  have hfree : ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M,
      Real.log |realDispersion (unperturbedMomentum (2 * M) (2 * n - 1)) -
        realDispersion (unperturbedMomentum (2 * M) (2 * m))| = (M : ℝ) * Real.log 2 := by
    have hprod : ∏ n : Fin M, ∏ m : Fin M,
        (realDispersion (unperturbedMomentum (2 * M) (2 * (n.1 + 1) - 1)) -
          realDispersion (unperturbedMomentum (2 * M) (2 * (m.1 + 1)))) =
        (2 : ℝ) ^ M * (-1 : ℝ) ^ (M * (M + 1) / 2) := by
      rw [prod_fin_eq_prod_Icc M (fun n ↦ ∏ m : Fin M,
        (realDispersion (unperturbedMomentum (2 * M) (2 * n - 1)) -
          realDispersion (unperturbedMomentum (2 * M) (2 * (m.1 + 1)))))]
      rw [Finset.prod_congr rfl fun n _ ↦ prod_fin_eq_prod_Icc M (fun m ↦
        realDispersion (unperturbedMomentum (2 * M) (2 * n - 1)) -
          realDispersion (unperturbedMomentum (2 * M) (2 * m)))]
      exact free_dispersion_double_product M
    have hlog := (coulomb_energy_of_prod_eq hprod).2
    have hsum : ∑ n : Fin M, ∑ m : Fin M,
        Real.log |realDispersion (unperturbedMomentum (2 * M) (2 * (n.1 + 1) - 1)) -
          realDispersion (unperturbedMomentum (2 * M) (2 * (m.1 + 1)))| =
        (M : ℝ) * Real.log 2 := by linarith
    rwa [double_sum_fin_eq_Icc M (fun n m ↦
      Real.log |realDispersion (unperturbedMomentum (2 * M) (2 * n - 1)) -
        realDispersion (unperturbedMomentum (2 * M) (2 * m))|)] at hsum
  have hpert : ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M,
      Real.log |realDispersion (quantizedMomentum v J M (2 * n - 1)) -
        realDispersion (quantizedMomentum v J M (2 * m))| = (M : ℝ) * Real.log 2 := by
    have hcoul := coulomb_energy_of_evenPotential (isEvenPotential_truncatedEvenPotential v M)
    let b : Fin M → ℝ := fun i ↦ v (i.1 + 1) + 2
    have hb : (fun i : Fin M ↦ truncatedEvenPotential v M ⟨i.1, by omega⟩ + 2) = b := by
      ext i; exact congrArg (· + 2) (truncatedEvenPotential_apply_of_lt v M i.2)
    have hev : ∀ n : Fin M,
        (isHermitian_chainSchrodingerMatrix_real (truncatedEvenPotential v M)).eigenvaluesInc
          (Fin.cast (Fintype.card_fin (2 * M)).symm ⟨2 * n.1, by omega⟩) =
        realDispersion (quantizedMomentum v J M (2 * (n.1 + 1) - 1)) := fun n ↦ by
      rw [eigenvaluesInc_chainSchrodingerMatrix_two_mul
          (isEvenPotential_truncatedEvenPotential v M) n,
        Matrix.IsHermitian.eigenvaluesInc_congr (congrArg evenHalfMatrix hb)
          (isHermitian_evenHalfMatrix_real _) (isHermitian_evenHalfMatrix_real b),
        Matrix.IsHermitian.eigenvaluesInc_def,
        show (Fin.cast (Fintype.card_fin M).symm n).rev =
          Fin.cast (Fintype.card_fin M).symm ⟨M - 1 - n.1, by omega⟩ from
            Fin.ext (by simp [Fin.val_rev]; omega),
        (eigenvalues_truncatedEvenPotential_eq_realDispersion hv hJM n).1,
        show 2 * (n.1 + 1) - 1 = 2 * n.1 + 1 by omega]
    have hod : ∀ m : Fin M,
        (isHermitian_chainSchrodingerMatrix_real (truncatedEvenPotential v M)).eigenvaluesInc
          (Fin.cast (Fintype.card_fin (2 * M)).symm ⟨2 * m.1 + 1, by omega⟩) =
        realDispersion (quantizedMomentum v J M (2 * (m.1 + 1))) := fun m ↦ by
      rw [eigenvaluesInc_chainSchrodingerMatrix_two_mul_add_one
          (isEvenPotential_truncatedEvenPotential v M) m,
        Matrix.IsHermitian.eigenvaluesInc_congr (congrArg oddHalfMatrix hb)
          (isHermitian_oddHalfMatrix_real _) (isHermitian_oddHalfMatrix_real b),
        Matrix.IsHermitian.eigenvaluesInc_def,
        show (Fin.cast (Fintype.card_fin M).symm m).rev =
          Fin.cast (Fintype.card_fin M).symm ⟨M - 1 - m.1, by omega⟩ from
            Fin.ext (by simp [Fin.val_rev]; omega),
        (eigenvalues_truncatedEvenPotential_eq_realDispersion hv hJM m).2,
        show 2 * (m.1 + 1) = 2 * m.1 + 2 by omega]
    simp_rw [hev, hod] at hcoul
    have hsum : ∑ n : Fin M, ∑ m : Fin M,
        Real.log |realDispersion (quantizedMomentum v J M (2 * (n.1 + 1) - 1)) -
          realDispersion (quantizedMomentum v J M (2 * (m.1 + 1)))| =
        (M : ℝ) * Real.log 2 := by linarith
    rwa [double_sum_fin_eq_Icc M (fun n m ↦
      Real.log |realDispersion (quantizedMomentum v J M (2 * n - 1)) -
        realDispersion (quantizedMomentum v J M (2 * m))|)] at hsum
  simp_rw [quantizedLogDiffSum_def, Finset.sum_sub_distrib]; linarith

private lemma unperturbedMomentum_mem_Icc {N l : ℕ} (hl : l ≤ N + 1) :
    unperturbedMomentum N l ∈ Set.Icc 0 Real.pi := by
  rw [unperturbedMomentum_def]
  have hden : 0 < (N : ℝ) + 1 := by positivity
  refine ⟨by positivity, (div_le_iff₀ hden).mpr ?_⟩
  have hl' : (l : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hl
  nlinarith [Real.pi_pos]

/-- Uniform $O(M^{-2})$ asymptotic approximation of `quantizedLogDiffSum` by
`leadingAsympTerm + quadraticAsympTerm`. -/
theorem abs_quantizedLogDiffSum_sub_le {v : ℕ → ℝ} {J : ℕ} (hv : IsAdmissiblePotential v J) :
    ∃ M₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ M ≥ M₀, ∀ m ∈ Finset.Icc 1 M,
      |quantizedLogDiffSum v J M m - (leadingAsympTerm v J M m + quadraticAsympTerm v J M m)| ≤
        C / (2 * (M : ℝ) + 1) ^ 2 := by
  obtain ⟨ε_W, C_W, hεW, hCW, hW⟩ := abs_dispersion_flow_shift_sub_le hv
  obtain ⟨ε_R, C_R, hεR, hCR, hR⟩ := abs_dispersion_flow_remainder_sub_le hv
  obtain ⟨B₁, B₂, hB₁, hB₂, hD1, hD2⟩ := exists_bound_second_deriv_dispersionFlowTerms hv
  have hd1_ep := deriv_dispersionFlowFirstTerm_endpoints hv
  have hd2_ep := deriv_dispersionFlowSecondTerm_endpoints hv
  let K_D1 := (Real.pi / 4) * B₁; let K_D2 := (Real.pi / 4) * B₂
  let εStar := min (min ε_W ε_R) (1 / (2 * (C_W + 1)))
  have hεstar : 0 < εStar := lt_min (lt_min hεW hεR) (by positivity)
  let C_sq := (1 / 2 : ℝ) * (K_D2 + C_R * εStar) * (C_W + K_D1)
  let C_term := 2 * C_W ^ 3 + C_R + C_sq
  refine ⟨max J ⌈εStar⁻¹⌉₊, C_term / 2, by positivity, fun M hM m hm ↦ ?_⟩
  rw [Finset.mem_Icc] at hm
  have hJM : J ≤ M := le_trans (le_max_left _ _) hM
  have hMceil : (⌈εStar⁻¹⌉₊ : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hM
  have hden : 0 < 2 * (M : ℝ) + 1 := by positivity
  set ε : ℝ := 1 / (2 * (M : ℝ) + 1)
  have hε0 : 0 < ε := by positivity
  have hεle : ε ≤ εStar := by
    dsimp [ε]; rw [one_div, inv_le_comm₀ hden hεstar]; exact (Nat.le_ceil _).trans (by linarith)
  have hMle : (M : ℝ) * ε ≤ 1 / 2 := by dsimp [ε]; rw [mul_one_div, div_le_iff₀ hden]; linarith
  set k := unperturbedMomentum (2 * M) (2 * m)
  have hk : k ∈ Set.Icc 0 Real.pi := unperturbedMomentum_mem_Icc (by omega)
  let t0 : ℕ → ℝ := fun n ↦
    (deriv realDispersion k * scatteringPhase v J k -
      deriv realDispersion (unperturbedMomentum (2 * M) (2 * n - 1)) *
        scatteringPhase v J (unperturbedMomentum (2 * M) (2 * n - 1))) /
    (realDispersion (unperturbedMomentum (2 * M) (2 * n - 1)) - realDispersion k)
  let t1 : ℕ → ℝ := fun n ↦
    (deriv (fun s ↦ deriv realDispersion s * scatteringPhase v J s ^ 2)
        (unperturbedMomentum (2 * M) (2 * n - 1)) -
      deriv (fun s ↦ deriv realDispersion s * scatteringPhase v J s ^ 2) k) /
    (realDispersion (unperturbedMomentum (2 * M) (2 * n - 1)) - realDispersion k) - t0 n ^ 2
  have hterm : ∀ n ∈ Finset.Icc 1 M,
      |(Real.log |realDispersion (quantizedMomentum v J M (2 * n - 1)) -
            realDispersion (quantizedMomentum v J M (2 * m))| -
          Real.log |realDispersion (unperturbedMomentum (2 * M) (2 * n - 1)) -
            realDispersion k|) -
        (2 * ε * t0 n + 2 * ε ^ 2 * t1 n)| ≤ C_term * ε ^ 3 := by
    intro n hn; rw [Finset.mem_Icc] at hn
    set q := unperturbedMomentum (2 * M) (2 * n - 1)
    have hq : q ∈ Set.Icc 0 Real.pi := unperturbedMomentum_mem_Icc (by omega)
    have hne : realDispersion q - realDispersion k ≠ 0 :=
      sub_ne_zero.mpr (realDispersion_unperturbedMomentum_ne hn.1 hn.2 hm.2)
    let W_q := realDispersion (quantizationFlow v J ε q) - realDispersion q
    let W_k := realDispersion (quantizationFlow v J ε k) - realDispersion k
    let r := (W_q - W_k) / (realDispersion q - realDispersion k)
    have hr_bd : |r| ≤ C_W * ε := by
      dsimp [r]; rw [abs_div, div_le_iff₀ (abs_pos.mpr hne)]
      exact hW ε ⟨hε0.le, hεle.trans ((min_le_left _ _).trans (min_le_left _ _))⟩ q hq k hk
    have hr_half : |r| ≤ 1 / 2 := by
      have hnz : C_W + 1 ≠ 0 := by positivity
      calc |r| ≤ C_W * ε := hr_bd
        _ ≤ C_W * (1 / (2 * (C_W + 1))) :=
          mul_le_mul_of_nonneg_left (hεle.trans (min_le_right _ _)) hCW
        _ ≤ (C_W + 1) * (1 / (2 * (C_W + 1))) := by gcongr; linarith
        _ = 1 / 2 := by field_simp
    have h1r_pos : 0 < 1 + r := by linarith [(abs_le.mp hr_half).1]
    have hlog_eq : Real.log |realDispersion (quantizedMomentum v J M (2 * n - 1)) -
          realDispersion (quantizedMomentum v J M (2 * m))| -
        Real.log |realDispersion q - realDispersion k| = Real.log (1 + r) := by
      rw [quantizationFlow_eq_quantizedMomentum hv hJM (by omega) (by omega),
        quantizationFlow_eq_quantizedMomentum hv hJM (by omega) (by omega),
        show realDispersion (quantizationFlow v J ε q) - realDispersion (quantizationFlow v J ε k) =
          (realDispersion q - realDispersion k) * (1 + r) by
            dsimp [r, W_q, W_k]; field_simp [hne]; ring,
        abs_mul, Real.log_mul (abs_ne_zero.mpr hne) (abs_ne_zero.mpr h1r_pos.ne'),
        abs_of_pos h1r_pos]
      ring
    let D1_q := dispersionFlowFirstTerm v J q
    let D1_k := dispersionFlowFirstTerm v J k
    let D2_q := dispersionFlowSecondTerm v J q
    let D2_k := dispersionFlowSecondTerm v J k
    let r₀ := -(ε * (D1_q - D1_k) / (realDispersion q - realDispersion k))
    let s₀ := ε ^ 2 * (D2_q - D2_k) / (realDispersion q - realDispersion k)
    have hr₀_eq : r₀ = 2 * ε * t0 n := by
      dsimp [r₀, t0, D1_q, D1_k]
      simp only [dispersionFlowFirstTerm_apply]
      rw [deriv_realDispersion q, deriv_realDispersion k]; ring
    have hs₀_eq : s₀ - r₀ ^ 2 / 2 = 2 * ε ^ 2 * t1 n := by
      rw [hr₀_eq]; dsimp [s₀, t1, t0, D2_q, D2_k]
      simp only [dispersionFlowSecondTerm_apply]
      rw [deriv_realDispersion_fun]; ring
    have hrem_bd : |r - (r₀ + s₀)| ≤ C_R * ε ^ 3 := by
      rw [show r - (r₀ + s₀) = ((W_q + ε * D1_q - ε ^ 2 * D2_q) -
          (W_k + ε * D1_k - ε ^ 2 * D2_k)) / (realDispersion q - realDispersion k) by
            dsimp [r, r₀, s₀, W_q, W_k, D1_q, D1_k, D2_q, D2_k]; ring,
        abs_div, div_le_iff₀ (abs_pos.mpr hne)]
      simpa only [D1_q, D1_k, D2_q, D2_k, dispersionFlowFirstTerm_apply,
          dispersionFlowSecondTerm_apply] using
        hR ε ⟨hε0.le, hεle.trans ((min_le_left _ _).trans (min_le_right _ _))⟩ q hq k hk
    have hr₀_bd : |r₀| ≤ K_D1 * ε := by
      rw [show r₀ = -ε * ((D1_q - D1_k) / (realDispersion q - realDispersion k)) by
          dsimp [r₀]; ring,
        abs_mul, abs_neg, abs_of_nonneg hε0.le]
      have hq1 := abs_sub_div_realDispersion_sub_le
        ((contDiff_dispersionFlowFirstTerm hv).of_le (by simp))
        hd1_ep.1 hd1_ep.2 (fun t _ ↦ hD1 t) hq hk
      exact (mul_le_mul_of_nonneg_left hq1 hε0.le).trans_eq (by ring)
    have hs₀_bd : |s₀| ≤ K_D2 * ε ^ 2 := by
      rw [show s₀ = ε ^ 2 * ((D2_q - D2_k) / (realDispersion q - realDispersion k)) by
          dsimp [s₀]; ring,
        abs_mul, abs_of_nonneg (sq_nonneg ε)]
      have hq2 := abs_sub_div_realDispersion_sub_le
        ((contDiff_dispersionFlowSecondTerm hv).of_le (by simp))
        hd2_ep.1 hd2_ep.2 (fun t _ ↦ hD2 t) hq hk
      exact (mul_le_mul_of_nonneg_left hq2 (sq_nonneg ε)).trans_eq (by ring)
    have hrr₀_bd : |r - r₀| ≤ (K_D2 + C_R * εStar) * ε ^ 2 := by
      rw [show r - r₀ = (r - (r₀ + s₀)) + s₀ by ring]
      have hcr : C_R * ε ^ 3 ≤ C_R * εStar * ε ^ 2 := by
        calc C_R * ε ^ 3 = C_R * ε * ε ^ 2 := by ring
          _ ≤ C_R * εStar * ε ^ 2 := by gcongr
      exact (abs_add_le _ _).trans (by linarith)
    have hsq_bd : |r ^ 2 / 2 - r₀ ^ 2 / 2| ≤ C_sq * ε ^ 3 := by
      rw [show r ^ 2 / 2 - r₀ ^ 2 / 2 = (1 / 2) * (r - r₀) * (r + r₀) by ring,
        abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
      have hsum : |r + r₀| ≤ (C_W + K_D1) * ε := (abs_add_le _ _).trans (by linarith)
      calc (1 / 2 : ℝ) * |r - r₀| * |r + r₀|
          ≤ (1 / 2 : ℝ) * ((K_D2 + C_R * εStar) * ε ^ 2) * ((C_W + K_D1) * ε) := by gcongr
        _ = C_sq * ε ^ 3 := by dsimp [C_sq]; ring
    have hlog_bd : |Real.log (1 + r) - (r - r ^ 2 / 2)| ≤ 2 * C_W ^ 3 * ε ^ 3 :=
      (abs_log_one_add_sub_le hr_half).trans (by
        calc 2 * |r| ^ 3 ≤ 2 * (C_W * ε) ^ 3 := by gcongr
          _ = 2 * C_W ^ 3 * ε ^ 3 := by ring)
    rw [hlog_eq, ← hr₀_eq, ← hs₀_eq, show Real.log (1 + r) - (r₀ + (s₀ - r₀ ^ 2 / 2)) =
        (Real.log (1 + r) - (r - r ^ 2 / 2)) + (r - (r₀ + s₀)) - (r ^ 2 / 2 - r₀ ^ 2 / 2) by ring]
    exact ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hlog_bd hrem_bd))
      hsq_bd)).trans_eq (by dsimp [C_term]; ring)
  have h2e : 2 / (2 * (M : ℝ) + 1) = 2 * ε := by dsimp [ε]; rw [one_div, div_eq_mul_inv]
  have h2e2 : 2 / (2 * (M : ℝ) + 1) ^ 2 = 2 * ε ^ 2 := by
    dsimp [ε]; rw [one_div, inv_pow, div_eq_mul_inv]
  change |quantizedLogDiffSum v J M m -
      ((2 / (2 * (M : ℝ) + 1)) * ∑ n ∈ Finset.Icc 1 M, t0 n +
        (2 / (2 * (M : ℝ) + 1) ^ 2) * ∑ n ∈ Finset.Icc 1 M, t1 n)| ≤ _
  rw [quantizedLogDiffSum_def, h2e, h2e2, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ (Finset.Icc 1 M)).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  calc (M : ℝ) * (C_term * ε ^ 3) = C_term * ((M : ℝ) * ε) * ε ^ 2 := by ring
    _ ≤ C_term * (1 / 2) * ε ^ 2 := by gcongr
    _ = (C_term / 2) / (2 * (M : ℝ) + 1) ^ 2 := by dsimp [ε]; field_simp

/-- **Zero-limit theorem (Eq. (4.22))**:
$\lim_{M \to \infty} \left(\sum_{m=1}^M S_m^{(0)} + \sum_{m=1}^M S_m^{(1)}\right) = 0$. -/
theorem tendsto_sum_leading_add_quadratic_zero {v : ℕ → ℝ} {J : ℕ}
    (hv : IsAdmissiblePotential v J) :
    Tendsto (fun M : ℕ ↦
        (∑ m ∈ Finset.Icc 1 M, leadingAsympTerm v J M m) +
          ∑ m ∈ Finset.Icc 1 M, quadraticAsympTerm v J M m)
      atTop (𝓝 0) := by
  obtain ⟨M₀, C, hC, hbound⟩ := abs_quantizedLogDiffSum_sub_le hv
  have hle : ∀ᶠ M in atTop,
      ‖(∑ m ∈ Finset.Icc 1 M, leadingAsympTerm v J M m) +
          ∑ m ∈ Finset.Icc 1 M, quadraticAsympTerm v J M m‖ ≤
        (C / 2) / (2 * (M : ℝ) + 1) := by
    rw [eventually_atTop]
    refine ⟨max M₀ J, fun M hM ↦ ?_⟩
    have hS0 := sum_quantizedLogDiffSum_eq_zero hv (le_trans (le_max_right _ _) hM)
    have heq : (∑ m ∈ Finset.Icc 1 M, leadingAsympTerm v J M m) +
          ∑ m ∈ Finset.Icc 1 M, quadraticAsympTerm v J M m =
        -∑ m ∈ Finset.Icc 1 M, (quantizedLogDiffSum v J M m -
          (leadingAsympTerm v J M m + quadraticAsympTerm v J M m)) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hS0]; ring
    rw [Real.norm_eq_abs, heq, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (hbound M (le_trans (le_max_left _ _) hM))).trans ?_)
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have hden : 0 < 2 * (M : ℝ) + 1 := by positivity
    have hMhalf : (M : ℝ) / (2 * (M : ℝ) + 1) ≤ 1 / 2 := (div_le_iff₀ hden).mpr (by linarith)
    calc (M : ℝ) * (C / (2 * (M : ℝ) + 1) ^ 2)
        = (C / (2 * (M : ℝ) + 1)) * ((M : ℝ) / (2 * (M : ℝ) + 1)) := by
            rw [sq, div_mul_div_comm]; ring
      _ ≤ (C / (2 * (M : ℝ) + 1)) * (1 / 2) := by gcongr
      _ = (C / 2) / (2 * (M : ℝ) + 1) := by ring
  exact squeeze_zero_norm' hle (tendsto_const_nhds.div_atTop
    ((tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)).atTop_add tendsto_const_nhds))

end Papers.arxiv_1404_4325
