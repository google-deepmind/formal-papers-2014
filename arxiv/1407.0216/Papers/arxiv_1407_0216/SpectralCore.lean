module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alp Arslan Kirac, "On the Riesz Basisness
   of Systems Composed of Root Functions of Periodic Boundary Value Problems", arXiv:1407.0216,
   https://arxiv.org/abs/1407.0216. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1407_0216.Resolvent
public import Papers.arxiv_1407_0216.RieszDecomposition

import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_1407_0216.Oscillatory

/-!
# Nonself-Adjoint Periodic and Antiperiodic Sturm–Liouville Operators: Spectral Localization Core

Idempotent Riesz-projection range equivalences, disc spectral cycles, unperturbed pair and
cumulative Riesz projections ($q = 0$), and the uniform Naimark exterior Birman–Schwinger
localization threshold `spectralThreshold` for Alp Arslan Kıraç, *On the Riesz Basisness of Systems
Composed of Root Functions of Periodic Boundary Value Problems* (`arXiv:1407.0216v1`,
https://arxiv.org/abs/1407.0216).

## Main declarations

* `SturmLiouville.idempotentRangeEquiv`,
  `SturmLiouville.moduleFinite_range_of_idempotent_norm_sub_lt_one`,
  `SturmLiouville.finrank_range_eq_of_idempotent_norm_sub_lt_one`,
  `SturmLiouville.isSpectralCycle_inter_ball_circleCycle`: Banach-space equivalence between ranges
  of close idempotents (`‖P - Q‖ < 1`), transfer of finite-dimensionality and `Module.finrank`, and
  disc spectral cycle constructor.
* `SturmLiouville.localizationRadius`, `SturmLiouville.spectralCutoffRadius`,
  `SturmLiouville.pairCycle`, `SturmLiouville.pairProjection`,
  `SturmLiouville.cumulativeCycle`, `SturmLiouville.cumulativeProjection`: pair and cumulative
  contours and Riesz projections, together with unperturbed ($q = 0$) mode evaluations, dimensions,
  and strong completeness `SturmLiouville.tendsto_cumulativeProjection_zero_apply`.
* `SturmLiouville.spectralThreshold`, `SturmLiouville.one_le_spectralThreshold`,
  `SturmLiouville.spectralThreshold_spec`: uniform high-frequency threshold $M_0$ governing ball
  separation and exterior Birman–Schwinger operator bounds (`‖birmanSchwingerOp ν q z‖ ≤ 1 / 2`).

## Source correspondence

* Unperturbed two-dimensional eigenspaces, isolation bound Eq. (10), and exterior resolvent
  localization foundation (lines 159–220): `SturmLiouville.localizationRadius`,
  `SturmLiouville.spectralCutoffRadius`, `SturmLiouville.pairProjection`,
  `SturmLiouville.cumulativeProjection`, `SturmLiouville.spectralThreshold`.
-/

public section

noncomputable section

namespace Papers.arxiv_1407_0216.SturmLiouville

open Complex Filter MeasureTheory Metric Set TauCeti.Contour
open scoped ENNReal InnerProductSpace Real Topology

/-! ### Close idempotent projections and disc spectral cycles -/

section IdempotentAndDisc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
private lemma idempotent_mul_sub_sq {A B : E →L[ℂ] E} (hA : A * A = A) (hB : B * B = B) :
    A * (A - B) ^ 2 = A - A * B * A ∧ (A - B) ^ 2 * A = A - A * B * A := by
  have hsq : (A - B) ^ 2 = A - A * B - B * A + B := by
    calc
      (A - B) ^ 2 = (A - B) * (A - B) := sq (A - B)
      _ = A * A - A * B - (B * A - B * B) := by rw [sub_mul, mul_sub, mul_sub]
      _ = A - A * B - B * A + B := by rw [hA, hB]; abel
  refine ⟨?_, ?_⟩
  · calc
      A * (A - B) ^ 2 = A * (A - A * B - B * A + B) := by rw [hsq]
      _ = A * A - A * (A * B) - A * (B * A) + A * B := by rw [mul_add, mul_sub, mul_sub]
      _ = (A * A) - (A * A) * B - A * B * A + A * B := by
        rw [← mul_assoc A A B, ← mul_assoc A B A]
      _ = A - A * B * A := by rw [hA]; abel
  · calc
      (A - B) ^ 2 * A = (A - A * B - B * A + B) * A := by rw [hsq]
      _ = A * A - A * B * A - B * A * A + B * A := by rw [add_mul, sub_mul, sub_mul]
      _ = A * A - A * B * A - B * (A * A) + B * A := by rw [mul_assoc B A A]
      _ = A - A * B * A := by rw [hA]; abel

omit [CompleteSpace E] in
private lemma comm_inverse_of_comm {A S : E →L[ℂ] E} (hS : IsUnit S) (hcomm : A * S = S * A) :
    A * Ring.inverse S = Ring.inverse S * A := by
  have hST : S * Ring.inverse S = 1 := Ring.mul_inverse_cancel S hS
  have hTS : Ring.inverse S * S = 1 := Ring.inverse_mul_cancel S hS
  calc
    A * Ring.inverse S = (Ring.inverse S * S) * (A * Ring.inverse S) := by rw [hTS, one_mul]
    _ = Ring.inverse S * (S * A) * Ring.inverse S := by simp only [mul_assoc]
    _ = Ring.inverse S * (A * S) * Ring.inverse S := by rw [← hcomm]
    _ = Ring.inverse S * A * (S * Ring.inverse S) := by simp only [mul_assoc]
    _ = Ring.inverse S * A := by rw [hST, mul_one]

/-- Continuous linear equivalence between the ranges of two idempotent bounded operators `Q` and `P`
on a complex Banach space satisfying `‖P - Q‖ < 1`, given in the forward direction by restriction
of `P` and in the inverse direction by `Q ∘ (1 - (P - Q)^2)⁻¹`. -/
def idempotentRangeEquiv {P Q : E →L[ℂ] E} (hP : P * P = P) (hQ : Q * Q = Q)
    (hPQ : ‖P - Q‖ < 1) :
    LinearMap.range Q.toLinearMap ≃L[ℂ] LinearMap.range P.toLinearMap := by
  let S : E →L[ℂ] E := 1 - (P - Q) ^ 2
  let T : E →L[ℂ] E := Ring.inverse S
  have hnorm_sq : ‖(P - Q) ^ 2‖ < 1 := by
    have hle : ‖(P - Q) ^ 2‖ ≤ ‖P - Q‖ ^ 2 := norm_pow_le' (P - Q) two_pos
    have hsq_lt : ‖P - Q‖ ^ 2 < 1 := by nlinarith [norm_nonneg (P - Q)]
    exact hle.trans_lt hsq_lt
  have hS : IsUnit S := isUnit_one_sub_of_norm_lt_one hnorm_sq
  have hST : S * T = 1 := Ring.mul_inverse_cancel S hS
  have hTS : T * S = 1 := Ring.inverse_mul_cancel S hS
  obtain ⟨hP1, hP2⟩ := idempotent_mul_sub_sq hP hQ
  obtain ⟨hQ1, hQ2⟩ := idempotent_mul_sub_sq hQ hP
  have hsymm_sq : (Q - P) ^ 2 = (P - Q) ^ 2 := by rw [← neg_sub P Q, neg_sq]
  rw [hsymm_sq] at hQ1 hQ2
  have hPS : P * S = P * Q * P := by
    change P * (1 - (P - Q) ^ 2) = P * Q * P
    rw [mul_sub, mul_one, hP1]; abel
  have hSP : S * P = P * Q * P := by
    change (1 - (P - Q) ^ 2) * P = P * Q * P
    rw [sub_mul, one_mul, hP2]; abel
  have hQS : Q * S = Q * P * Q := by
    change Q * (1 - (P - Q) ^ 2) = Q * P * Q
    rw [mul_sub, mul_one, hQ1]; abel
  have hSQ : S * Q = Q * P * Q := by
    change (1 - (P - Q) ^ 2) * Q = Q * P * Q
    rw [sub_mul, one_mul, hQ2]; abel
  have hPT : P * T = T * P := comm_inverse_of_comm hS (hPS.trans hSP.symm)
  have hQT : Q * T = T * Q := comm_inverse_of_comm hS (hQS.trans hSQ.symm)
  let fwd : LinearMap.range Q.toLinearMap →L[ℂ] LinearMap.range P.toLinearMap :=
    (P.comp (LinearMap.range Q.toLinearMap).subtypeL).codRestrict
      (LinearMap.range P.toLinearMap) fun x ↦ ⟨(x : E), rfl⟩
  let bwd : LinearMap.range P.toLinearMap →L[ℂ] LinearMap.range Q.toLinearMap :=
    ((Q.comp T).comp (LinearMap.range P.toLinearMap).subtypeL).codRestrict
      (LinearMap.range Q.toLinearMap) fun y ↦ ⟨T (y : E), rfl⟩
  refine ContinuousLinearEquiv.equivOfInverse fwd bwd (fun x ↦ Subtype.ext ?_)
    (fun y ↦ Subtype.ext ?_)
  · obtain ⟨u, hu⟩ := x.2
    have hxQ : Q (x : E) = (x : E) := by
      have hu' : Q u = (x : E) := hu
      rw [← hu', ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, hQ]
    change Q (T (P (x : E))) = (x : E)
    calc
      Q (T (P (x : E))) = (Q * T * P * Q) (x : E) := by
        change Q (T (P (x : E))) = (Q * T * P) (Q (x : E))
        rw [hxQ]; rfl
      _ = (T * (Q * P * Q)) (x : E) := by rw [hQT]; simp only [mul_assoc]
      _ = (T * (S * Q)) (x : E) := by rw [← hSQ]
      _ = ((T * S) * Q) (x : E) := by simp only [mul_assoc]
      _ = (x : E) := by rw [hTS, one_mul, hxQ]
  · obtain ⟨v, hv⟩ := y.2
    have hyP : P (y : E) = (y : E) := by
      have hv' : P v = (y : E) := hv
      rw [← hv', ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, hP]
    change P (Q (T (y : E))) = (y : E)
    calc
      P (Q (T (y : E))) = (P * Q * T * P) (y : E) := by
        change P (Q (T (y : E))) = (P * Q * T) (P (y : E))
        rw [hyP]; rfl
      _ = ((P * Q * P) * T) (y : E) := by
        have : P * Q * T * P = P * Q * (T * P) := by simp only [mul_assoc]
        rw [this, ← hPT]; simp only [mul_assoc]
      _ = ((S * P) * T) (y : E) := by rw [← hSP]
      _ = (S * (T * P)) (y : E) := by rw [mul_assoc, hPT]
      _ = ((S * T) * P) (y : E) := by simp only [mul_assoc]
      _ = (y : E) := by rw [hST, one_mul, hyP]

@[simp, grind =]
theorem coe_idempotentRangeEquiv_apply {P Q : E →L[ℂ] E} (hP : P * P = P) (hQ : Q * Q = Q)
    (hPQ : ‖P - Q‖ < 1) (x : LinearMap.range Q.toLinearMap) :
    (idempotentRangeEquiv hP hQ hPQ x : E) = P (x : E) := by
  rfl

@[simp, grind =]
theorem coe_idempotentRangeEquiv_symm_apply {P Q : E →L[ℂ] E} (hP : P * P = P) (hQ : Q * Q = Q)
    (hPQ : ‖P - Q‖ < 1) (y : LinearMap.range P.toLinearMap) :
    ((idempotentRangeEquiv hP hQ hPQ).symm y : E) =
      Q (Ring.inverse (1 - (P - Q) ^ 2 : E →L[ℂ] E) (y : E)) := by
  rfl

/-- Transfer of finite-dimensionality between ranges of idempotents at operator-norm distance
strictly less than $1$. -/
theorem moduleFinite_range_of_idempotent_norm_sub_lt_one {P Q : E →L[ℂ] E}
    (hP : P * P = P) (hQ : Q * Q = Q) (hPQ : ‖P - Q‖ < 1)
    [Module.Finite ℂ (LinearMap.range Q.toLinearMap)] :
    Module.Finite ℂ (LinearMap.range P.toLinearMap) :=
  Module.Finite.equiv (idempotentRangeEquiv hP hQ hPQ).toLinearEquiv

/-- Equality of `Module.finrank` for the ranges of two idempotents satisfying `‖P - Q‖ < 1`. -/
theorem finrank_range_eq_of_idempotent_norm_sub_lt_one {P Q : E →L[ℂ] E}
    (hP : P * P = P) (hQ : Q * Q = Q) (hPQ : ‖P - Q‖ < 1) :
    Module.finrank ℂ (LinearMap.range P.toLinearMap) =
      Module.finrank ℂ (LinearMap.range Q.toLinearMap) :=
  (idempotentRangeEquiv hP hQ hPQ).toLinearEquiv.symm.finrank_eq

/-- **Disc spectral cycle constructor.** If a circle `Metric.sphere c r` of positive radius `r` lies
in the resolvent set of `A : E →ₗ.[ℂ] E`, then `TauCeti.Contour.circleCycle c r` is a spectral cycle
for `A.spectrum ∩ Metric.ball c r`. -/
theorem isSpectralCycle_inter_ball_circleCycle {A : E →ₗ.[ℂ] E} {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hsph : Metric.sphere c r ⊆ A.resolventSet) :
    IsSpectralCycle A (A.spectrum ∩ Metric.ball c r) (TauCeti.Contour.circleCycle c r) where
  isIn_resolventSet := by
    rwa [Cycle.isIn_iff, Cycle.trace_circleCycle, abs_of_pos hr]
  subset_spectrum := inter_subset_left
  isCompact := by
    have heq : A.spectrum ∩ Metric.ball c r = A.spectrum ∩ Metric.closedBall c r := by
      ext s
      refine ⟨fun hs ↦ ⟨hs.1, ball_subset_closedBall hs.2⟩, fun ⟨hsA, hscl⟩ ↦ ⟨hsA, ?_⟩⟩
      rcases lt_or_eq_of_le (mem_closedBall.mp hscl) with hlt | heq'
      · exact mem_ball.mpr hlt
      · exact False.elim ((LinearPMap.mem_spectrum_iff A s).mp hsA (hsph (mem_sphere.mpr heq')))
    rw [heq]
    exact (isCompact_closedBall c r).inter_left A.isClosed_spectrum
  isClosed_sdiff := by
    have heq : A.spectrum \ (A.spectrum ∩ Metric.ball c r) =
        A.spectrum ∩ (Metric.ball c r)ᶜ := by
      ext s; simp only [Set.mem_sdiff, mem_inter_iff, mem_compl_iff]; tauto
    rw [heq]
    exact A.isClosed_spectrum.inter isOpen_ball.isClosed_compl
  windingNumber_eq_one _ hs := Cycle.windingNumber_circleCycle_eq_one_of_dist_lt hs.2
  windingNumber_eq_zero s hs := by
    have hge : r ≤ dist s c := not_lt.mp fun hlt ↦ hs.2 ⟨hs.1, hlt⟩
    have hne : dist s c ≠ r := fun heq ↦
      (LinearPMap.mem_spectrum_iff A s).mp hs.1 (hsph (mem_sphere.mpr heq))
    exact Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hr.le
      (lt_of_le_of_ne hge hne.symm)

end IdempotentAndDisc

/-! ### Radii, spectral cycles, and unperturbed Riesz projections ($q = 0$) -/

/-- Spectral pair localization radius $8 \|q\|_{L^1([0, 1])} + 1$. -/
def localizationRadius (q : ℝ → ℂ) : ℝ :=
  8 * (∫ t in Set.Icc (0 : ℝ) 1, ‖q t‖) + 1

theorem localizationRadius_def (q : ℝ → ℂ) :
    localizationRadius q = 8 * (∫ t in Set.Icc (0 : ℝ) 1, ‖q t‖) + 1 := by rfl

/-- Lower bound $1 \le \mathrm{localizationRadius}(q)$. -/
theorem one_le_localizationRadius (q : ℝ → ℂ) : 1 ≤ localizationRadius q := by
  rw [localizationRadius_def]
  have hnn : 0 ≤ ∫ t in Set.Icc (0 : ℝ) 1, ‖q t‖ := integral_nonneg fun _ ↦ norm_nonneg _
  linarith

/-- Strict positivity of `localizationRadius q`. -/
theorem localizationRadius_pos (q : ℝ → ℂ) : 0 < localizationRadius q :=
  zero_lt_one.trans_le (one_le_localizationRadius q)

@[simp, grind =]
theorem localizationRadius_zero : localizationRadius 0 = 1 := by
  simp [localizationRadius_def]

/-- Cumulative spectral cutoff radius $((2M + 1 + \nu)\pi)^2$ separating modes $\le M$ from modes
$> M$. -/
def spectralCutoffRadius (ν : ℕ) (M : ℕ) : ℝ :=
  ((2 * (M : ℝ) + 1 + (ν : ℝ)) * Real.pi) ^ 2

theorem spectralCutoffRadius_def (ν : ℕ) (M : ℕ) :
    spectralCutoffRadius ν M = ((2 * (M : ℝ) + 1 + (ν : ℝ)) * Real.pi) ^ 2 := by rfl

/-- Strict positivity of `spectralCutoffRadius ν M`. -/
theorem spectralCutoffRadius_pos (ν : ℕ) (M : ℕ) : 0 < spectralCutoffRadius ν M := by
  rw [spectralCutoffRadius_def]
  have hpos : 0 < 2 * (M : ℝ) + 1 + (ν : ℝ) := by positivity
  positivity

/-- Counterclockwise circular contour of radius `localizationRadius q` centered at the unperturbed
eigenvalue $\mu_{m,\nu}$. -/
def pairCycle (ν : ℕ) (q : ℝ → ℂ) (m : ℕ) : TauCeti.Contour.Cycle :=
  TauCeti.Contour.circleCycle (unperturbedEigenvalue ν (m : ℤ)) (localizationRadius q)

theorem pairCycle_def (ν : ℕ) (q : ℝ → ℂ) (m : ℕ) :
    pairCycle ν q m =
      TauCeti.Contour.circleCycle (unperturbedEigenvalue ν (m : ℤ)) (localizationRadius q) := by
  rfl

/-- Riesz spectral projection of `hillOperator q ((-1) ^ ν)` associated with `pairCycle ν q m`. -/
def pairProjection (ν : ℕ) (q : ℝ → ℂ) (m : ℕ) : HillSpace →L[ℂ] HillSpace :=
  rieszProjection (hillOperator q ((-1 : ℂ) ^ ν)) (pairCycle ν q m)

theorem pairProjection_def (ν : ℕ) (q : ℝ → ℂ) (m : ℕ) :
    pairProjection ν q m = rieszProjection (hillOperator q ((-1 : ℂ) ^ ν)) (pairCycle ν q m) := by
  rfl

/-- Counterclockwise circular contour of radius `spectralCutoffRadius ν M` centered at $0$. -/
def cumulativeCycle (ν : ℕ) (M : ℕ) : TauCeti.Contour.Cycle :=
  TauCeti.Contour.circleCycle 0 (spectralCutoffRadius ν M)

theorem cumulativeCycle_def (ν : ℕ) (M : ℕ) :
    cumulativeCycle ν M = TauCeti.Contour.circleCycle 0 (spectralCutoffRadius ν M) := by rfl

/-- Cumulative Riesz spectral projection of `hillOperator q ((-1) ^ ν)` inside the disc of radius
`spectralCutoffRadius ν M`. -/
def cumulativeProjection (ν : ℕ) (q : ℝ → ℂ) (M : ℕ) : HillSpace →L[ℂ] HillSpace :=
  rieszProjection (hillOperator q ((-1 : ℂ) ^ ν)) (cumulativeCycle ν M)

theorem cumulativeProjection_def (ν : ℕ) (q : ℝ → ℂ) (M : ℕ) :
    cumulativeProjection ν q M =
      rieszProjection (hillOperator q ((-1 : ℂ) ^ ν)) (cumulativeCycle ν M) := by rfl

/-- Equality characterization $\mu_{k,\nu} = \mu_{l,\nu} \iff k = l \lor k = -l - \nu$. -/
theorem unperturbedEigenvalue_eq_iff {ν : ℕ} {k l : ℤ} :
    unperturbedEigenvalue ν k = unperturbedEigenvalue ν l ↔
      k = l ∨ k = -l - (ν : ℤ) := by
  constructor
  · intro h
    have hre := congrArg Complex.re h
    rw [re_unperturbedEigenvalue, re_unperturbedEigenvalue] at hre
    have hpi : (Real.pi : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
    have hsq : ((2 * k + (ν : ℤ) : ℤ) : ℝ) ^ 2 = ((2 * l + (ν : ℤ) : ℤ) : ℝ) ^ 2 := by
      apply mul_right_cancel₀ hpi
      push_cast
      simpa only [Int.cast_natCast, mul_pow] using hre
    have hsq_int : (2 * k + (ν : ℤ)) ^ 2 = (2 * l + (ν : ℤ)) ^ 2 := by exact_mod_cast hsq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_int with h1 | h2
    · left; omega
    · right; omega
  · rintro (rfl | rfl)
    · rfl
    · exact unperturbedEigenvalue_neg_sub ν l

/-- Exact norm of the difference of two unperturbed eigenvalues. -/
theorem norm_unperturbedEigenvalue_sub_eq (ν : ℕ) (k l : ℤ) :
    ‖unperturbedEigenvalue ν k - unperturbedEigenvalue ν l‖ =
      |(2 * (k : ℝ) + (ν : ℝ)) ^ 2 - (2 * (l : ℝ) + (ν : ℝ)) ^ 2| * Real.pi ^ 2 := by
  have heq : unperturbedEigenvalue ν k - unperturbedEigenvalue ν l =
      ((((2 * (k : ℝ) + (ν : ℝ)) ^ 2 - (2 * (l : ℝ) + (ν : ℝ)) ^ 2) * Real.pi ^ 2 : ℝ) : ℂ) := by
    rw [unperturbedEigenvalue_eq_ofReal, unperturbedEigenvalue_eq_ofReal]
    push_cast; ring
  rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg Real.pi)]

private lemma pi_sq_gt_nine : (9 : ℝ) < Real.pi ^ 2 := by
  nlinarith [Real.pi_gt_three]

private lemma dist_unperturbedEigenvalue_gt_one_of_ne {ν : ℕ} {k l : ℤ}
    (hne : ¬ (k = l ∨ k = -l - (ν : ℤ))) :
    1 < dist (unperturbedEigenvalue ν k) (unperturbedEigenvalue ν l) := by
  rw [dist_eq_norm, norm_unperturbedEigenvalue_sub_eq]
  have hne_sq : (2 * k + (ν : ℤ)) ^ 2 ≠ (2 * l + (ν : ℤ)) ^ 2 := by
    intro hsq
    apply hne
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h2
    · left; omega
    · right; omega
  have habs_int : (1 : ℤ) ≤ |(2 * k + (ν : ℤ)) ^ 2 - (2 * l + (ν : ℤ)) ^ 2| :=
    Int.one_le_abs (sub_ne_zero.mpr hne_sq)
  have habs_real : (1 : ℝ) ≤ |(2 * (k : ℝ) + (ν : ℝ)) ^ 2 - (2 * (l : ℝ) + (ν : ℝ)) ^ 2| := by
    have hcast : (((|(2 * k + (ν : ℤ)) ^ 2 - (2 * l + (ν : ℤ)) ^ 2| : ℤ) : ℝ)) =
        |(2 * (k : ℝ) + (ν : ℝ)) ^ 2 - (2 * (l : ℝ) + (ν : ℝ)) ^ 2| := by
      rw [Int.cast_abs]; push_cast; rfl
    rw [← hcast]; exact_mod_cast habs_int
  nlinarith [pi_sq_gt_nine]

private lemma sphere_pairCycle_zero_subset_resolventSet {ν : ℕ} (hν : ν = 0 ∨ ν = 1) (m : ℕ) :
    Metric.sphere (unperturbedEigenvalue ν (m : ℤ)) (localizationRadius 0) ⊆
      (hillOperator 0 ((-1 : ℂ) ^ ν)).resolventSet := by
  rw [localizationRadius_zero]
  intro z hz
  refine mem_resolventSet_hillOperator_zero hν fun k hzk ↦ ?_
  rw [mem_sphere, hzk] at hz
  by_cases hkm : k = (m : ℤ) ∨ k = -(m : ℤ) - (ν : ℤ)
  · rw [unperturbedEigenvalue_eq_iff.mpr hkm, dist_self] at hz; linarith
  · linarith [dist_unperturbedEigenvalue_gt_one_of_ne hkm]

private lemma abs_spectralCutoffRadius_sub_unperturbedEigenvalue_ge (ν : ℕ) (M : ℕ) (k : ℤ) :
    Real.pi ^ 2 ≤ |spectralCutoffRadius ν M - ‖unperturbedEigenvalue ν k‖| := by
  rw [spectralCutoffRadius_def, norm_unperturbedEigenvalue]
  have hfac : ((2 * (M : ℝ) + 1 + (ν : ℝ)) * Real.pi) ^ 2 -
      ((2 * k + (ν : ℤ) : ℝ) * Real.pi) ^ 2 =
      (((2 * (M : ℤ) - 2 * k + 1) * (2 * (M : ℤ) + 2 * k + 2 * (ν : ℤ) + 1) : ℤ) : ℝ) *
        Real.pi ^ 2 := by
    push_cast; ring
  rw [hfac, abs_mul, abs_of_nonneg (sq_nonneg Real.pi)]
  have hodd1 : (2 * (M : ℤ) - 2 * k + 1) ≠ 0 := by omega
  have hodd2 : (2 * (M : ℤ) + 2 * k + 2 * (ν : ℤ) + 1) ≠ 0 := by omega
  have hge1 : (1 : ℤ) ≤ |(2 * (M : ℤ) - 2 * k + 1) * (2 * (M : ℤ) + 2 * k + 2 * (ν : ℤ) + 1)| :=
    Int.one_le_abs (mul_ne_zero hodd1 hodd2)
  have hge_r : (1 : ℝ) ≤
      |(((2 * (M : ℤ) - 2 * k + 1) * (2 * (M : ℤ) + 2 * k + 2 * (ν : ℤ) + 1) : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast hge1
  nlinarith [sq_nonneg Real.pi]

private lemma sphere_cumulativeCycle_subset_resolventSet_zero {ν : ℕ} (hν : ν = 0 ∨ ν = 1)
    (M : ℕ) :
    Metric.sphere 0 (spectralCutoffRadius ν M) ⊆
      (hillOperator 0 ((-1 : ℂ) ^ ν)).resolventSet := by
  intro z hz
  refine mem_resolventSet_hillOperator_zero hν fun k hzk ↦ ?_
  rw [mem_sphere, dist_zero_right, hzk] at hz
  have hge := abs_spectralCutoffRadius_sub_unperturbedEigenvalue_ge ν M k
  rw [← hz, sub_self, abs_zero] at hge
  linarith [pi_sq_gt_nine]

private lemma rieszProjection_zero_circleCycle_hillMode {ν : ℕ} (hν : ν = 0 ∨ ν = 1)
    {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hsph : ∀ l : ℤ, unperturbedEigenvalue ν l ∉ Metric.sphere c r) (k : ℤ) :
    rieszProjection (hillOperator 0 ((-1 : ℂ) ^ ν)) (TauCeti.Contour.circleCycle c r)
        (hillMode ν k) =
      Cycle.windingNumber (unperturbedEigenvalue ν k) (TauCeti.Contour.circleCycle c r) •
        hillMode ν k := by
  set C := TauCeti.Contour.circleCycle c r
  have hC_res : C.IsIn (hillOperator 0 ((-1 : ℂ) ^ ν)).resolventSet := by
    rw [Cycle.isIn_iff, Cycle.trace_circleCycle, abs_of_pos hr]
    exact fun z hz ↦ mem_resolventSet_hillOperator_zero hν fun l hzl ↦ hsph l (hzl ▸ hz)
  rw [rieszProjection_def,
    rieszIntegral_apply hC_res continuousOn_const (hillMode ν k)]
  have hcongr : Cycle.integral
      (fun s ↦ (1 : ℂ) • (hillOperator 0 ((-1 : ℂ) ^ ν)).resolvent s (hillMode ν k)) C =
      Cycle.integral (fun s ↦ (s - unperturbedEigenvalue ν k)⁻¹ • hillMode ν k) C := by
    refine Cycle.integral_congr fun s hs ↦ ?_
    rw [Cycle.trace_circleCycle, abs_of_pos hr] at hs
    rw [one_smul, resolvent_hillOperator_zero_hillMode hν
      (fun l hsl ↦ hsph l (hsl ▸ hs)) k]
  have hoff : unperturbedEigenvalue ν k ∉ Cycle.trace C := by
    rw [Cycle.trace_circleCycle, abs_of_pos hr]; exact hsph k
  rw [hcongr, Cycle.cauchyIntegralFormula_smul_nullHomologous isOpen_univ
    (differentiableOn_const (hillMode ν k)) (Cycle.isIn_iff.mpr (subset_univ _))
    (Cycle.isNullHomologous_univ C) hoff, smul_smul]
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  congr 1
  field_simp [h2pi]

/-- For the unperturbed Hill operator ($q = 0$) and any $m \in \mathbb{N}$, `pairCycle ν 0 m` is a
spectral cycle. -/
theorem isSpectralCycle_pairCycle_zero {ν : ℕ} (hν : ν = 0 ∨ ν = 1) (m : ℕ) :
    IsSpectralCycle (hillOperator 0 ((-1 : ℂ) ^ ν))
      ((hillOperator 0 ((-1 : ℂ) ^ ν)).spectrum ∩
        Metric.ball (unperturbedEigenvalue ν (m : ℤ)) (localizationRadius 0))
      (pairCycle ν 0 m) :=
  isSpectralCycle_inter_ball_circleCycle (localizationRadius_pos 0)
    (sphere_pairCycle_zero_subset_resolventSet hν m)

/-- For the unperturbed Hill operator ($q = 0$) and any $M \in \mathbb{N}$, `cumulativeCycle ν M`
is a spectral cycle. -/
theorem isSpectralCycle_cumulativeCycle_zero {ν : ℕ} (hν : ν = 0 ∨ ν = 1) (M : ℕ) :
    IsSpectralCycle (hillOperator 0 ((-1 : ℂ) ^ ν))
      ((hillOperator 0 ((-1 : ℂ) ^ ν)).spectrum ∩ Metric.ball 0 (spectralCutoffRadius ν M))
      (cumulativeCycle ν M) :=
  isSpectralCycle_inter_ball_circleCycle (spectralCutoffRadius_pos ν M)
    (sphere_cumulativeCycle_subset_resolventSet_zero hν M)

private lemma unperturbedEigenvalue_mem_spectrum_zero (ν : ℕ) (l : ℤ) :
    unperturbedEigenvalue ν l ∈ (hillOperator 0 ((-1 : ℂ) ^ ν)).spectrum := by
  rw [LinearPMap.mem_spectrum_iff]
  intro hres
  have h := LinearPMap.resolvent_smul_sub_apply hres
    ⟨hillMode ν l, hillMode_mem_hillOperator_zero_domain ν l⟩
  rw [hillOperator_zero_apply_hillMode_eq_unperturbedEigenvalue, sub_self, map_zero] at h
  have hnorm := congrArg norm h.symm
  simp at hnorm

/-- Action of the unperturbed pair projection `pairProjection ν 0 m` on `hillMode ν k`. -/
theorem pairProjection_zero_hillMode {ν : ℕ} (hν : ν = 0 ∨ ν = 1) (m : ℕ) (k : ℤ) :
    pairProjection ν 0 m (hillMode ν k) =
      if k = (m : ℤ) ∨ k = -(m : ℤ) - (ν : ℤ) then hillMode ν k else 0 := by
  have hsph : ∀ l : ℤ,
      unperturbedEigenvalue ν l ∉
        Metric.sphere (unperturbedEigenvalue ν (m : ℤ)) (localizationRadius 0) := fun l hl ↦
    (LinearPMap.mem_spectrum_iff _ _).mp (unperturbedEigenvalue_mem_spectrum_zero ν l)
      (sphere_pairCycle_zero_subset_resolventSet hν m hl)
  rw [pairProjection_def, pairCycle_def,
    rieszProjection_zero_circleCycle_hillMode hν (localizationRadius_pos 0) hsph k]
  split_ifs with hkm
  · have heq := unperturbedEigenvalue_eq_iff.mpr hkm
    rw [heq, Cycle.windingNumber_circleCycle_eq_one_of_dist_lt
      (by rw [dist_self]; exact localizationRadius_pos 0), one_smul]
  · rw [localizationRadius_zero, Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist zero_le_one
      (dist_unperturbedEigenvalue_gt_one_of_ne hkm), zero_smul]

private lemma mem_Icc_cutoff_iff_abs_le {ν : ℕ} (hν : ν = 0 ∨ ν = 1) (M : ℕ) (k : ℤ) :
    k ∈ Finset.Icc (-(M : ℤ) - (ν : ℤ)) (M : ℤ) ↔
      |2 * k + (ν : ℤ)| ≤ 2 * (M : ℤ) + (ν : ℤ) := by
  rw [Finset.mem_Icc, abs_le]
  rcases hν with rfl | rfl <;> omega

private lemma dist_unperturbedEigenvalue_lt_cutoff_iff {ν : ℕ} (hν : ν = 0 ∨ ν = 1)
    (M : ℕ) (k : ℤ) :
    dist (unperturbedEigenvalue ν k) 0 < spectralCutoffRadius ν M ↔
      k ∈ Finset.Icc (-(M : ℤ) - (ν : ℤ)) (M : ℤ) := by
  rw [dist_zero_right, norm_unperturbedEigenvalue, spectralCutoffRadius_def,
    mem_Icc_cutoff_iff_abs_le hν M k]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hrhs_pos : 0 < (2 * (M : ℝ) + 1 + (ν : ℝ)) * Real.pi := by positivity
  rw [sq_lt_sq, abs_mul, abs_of_pos hpi, abs_of_pos hrhs_pos, mul_lt_mul_iff_left₀ hpi,
    Int.cast_natCast]
  have hcast : |2 * (k : ℝ) + (ν : ℝ)| = ((|2 * k + (ν : ℤ)| : ℤ) : ℝ) := by
    rw [Int.cast_abs]; push_cast; rfl
  rw [hcast]
  constructor
  · intro hlt
    have hint : |2 * k + (ν : ℤ)| < 2 * (M : ℤ) + 1 + (ν : ℤ) := by exact_mod_cast hlt
    omega
  · intro hle
    have hint : |2 * k + (ν : ℤ)| < 2 * (M : ℤ) + 1 + (ν : ℤ) := by omega
    exact_mod_cast hint

/-- Action of the unperturbed cumulative projection `cumulativeProjection ν 0 M` on
`hillMode ν k`. -/
theorem cumulativeProjection_zero_hillMode {ν : ℕ} (hν : ν = 0 ∨ ν = 1) (M : ℕ) (k : ℤ) :
    cumulativeProjection ν 0 M (hillMode ν k) =
      if k ∈ Finset.Icc (-(M : ℤ) - (ν : ℤ)) (M : ℤ) then hillMode ν k else 0 := by
  have hsph : ∀ l : ℤ,
      unperturbedEigenvalue ν l ∉ Metric.sphere 0 (spectralCutoffRadius ν M) := fun l hl ↦ by
    rw [mem_sphere, dist_zero_right] at hl
    have hge := abs_spectralCutoffRadius_sub_unperturbedEigenvalue_ge ν M l
    rw [hl, sub_self, abs_zero] at hge
    linarith [pi_sq_gt_nine]
  rw [cumulativeProjection_def, cumulativeCycle_def,
    rieszProjection_zero_circleCycle_hillMode hν (spectralCutoffRadius_pos ν M) hsph k]
  split_ifs with hk
  · rw [Cycle.windingNumber_circleCycle_eq_one_of_dist_lt
      ((dist_unperturbedEigenvalue_lt_cutoff_iff hν M k).mpr hk), one_smul]
  · have hge : spectralCutoffRadius ν M ≤ dist (unperturbedEigenvalue ν k) 0 :=
      not_lt.mp (mt (dist_unperturbedEigenvalue_lt_cutoff_iff hν M k).mp hk)
    have hne : dist (unperturbedEigenvalue ν k) 0 ≠ spectralCutoffRadius ν M :=
      fun heq ↦ hsph k (mem_sphere.mpr heq)
    rw [Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist (spectralCutoffRadius_pos ν M).le
      (lt_of_le_of_ne hge hne.symm), zero_smul]

private lemma mode_projection_apply_and_finrank (ν : ℕ) (P : HillSpace →L[ℂ] HillSpace)
    (S : Finset ℤ) (hP : ∀ k : ℤ, P (hillMode ν k) = if k ∈ S then hillMode ν k else 0) :
    (∀ f : HillSpace, P f = ∑ k ∈ S, ⟪hillMode ν k, f⟫_ℂ • hillMode ν k) ∧
      Module.Finite ℂ (LinearMap.range P.toLinearMap) ∧
      Module.finrank ℂ (LinearMap.range P.toLinearMap) = S.card := by
  have happly : ∀ f : HillSpace, P f = ∑ k ∈ S, ⟪hillMode ν k, f⟫_ℂ • hillMode ν k := fun f ↦ by
    have hrep : HasSum (fun k : ℤ ↦ ⟪hillMode ν k, f⟫_ℂ • hillMode ν k) f := by
      simpa only [hillModeBasis_apply, hillModeBasis_repr_apply] using
        (hillModeBasis ν).hasSum_repr f
    have hmap := hrep.mapL P
    have hterm : (fun k : ℤ ↦ P (⟪hillMode ν k, f⟫_ℂ • hillMode ν k)) =
        fun k : ℤ ↦ if k ∈ S then ⟪hillMode ν k, f⟫_ℂ • hillMode ν k else 0 := by
      ext k; rw [map_smul, hP k]; split_ifs <;> simp
    rw [hterm] at hmap
    have h0 : HasSum (fun k : ℤ ↦ if k ∈ S then ⟪hillMode ν k, f⟫_ℂ • hillMode ν k else 0)
        (∑ k ∈ S, if k ∈ S then ⟪hillMode ν k, f⟫_ℂ • hillMode ν k else 0) :=
      hasSum_sum_of_ne_finset_zero fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk
    have h1 : (∑ k ∈ S, if k ∈ S then ⟪hillMode ν k, f⟫_ℂ • hillMode ν k else 0) =
        ∑ k ∈ S, ⟪hillMode ν k, f⟫_ℂ • hillMode ν k :=
      Finset.sum_congr rfl fun k hk ↦ ite_eq_left_iff.mpr fun h ↦ absurd hk h
    exact hmap.unique (h1 ▸ h0)
  have hrange : LinearMap.range P.toLinearMap =
      Submodule.span ℂ ((hillMode ν) '' (S : Set ℤ)) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨f, rfl⟩
      change P f ∈ _
      rw [happly f]
      exact Submodule.sum_mem _ fun k hk ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨k, hk, rfl⟩
      refine ⟨hillMode ν k, ?_⟩
      change P (hillMode ν k) = hillMode ν k
      simpa only [Finset.mem_coe.mp hk, ↓reduceIte] using hP k
  have hfin_mod : Module.Finite ℂ (LinearMap.range P.toLinearMap) := by
    rw [hrange]
    exact Module.Finite.span_of_finite ℂ (S.finite_toSet.image (hillMode ν))
  let b : S → HillSpace := fun k ↦ hillMode ν k.1
  have hb_range : Set.range b = (hillMode ν) '' (S : Set ℤ) := by
    ext x; simp [b]
  have hli_all : LinearIndependent ℂ (hillMode ν) := by
    have hfun : (⇑(hillModeBasis ν) : ℤ → HillSpace) = hillMode ν := funext (hillModeBasis_apply ν)
    rw [← hfun]
    exact (hillModeBasis ν).orthonormal.linearIndependent
  have hli : LinearIndependent ℂ b := hli_all.comp Subtype.val Subtype.val_injective
  have hrank : Module.finrank ℂ (LinearMap.range P.toLinearMap) = S.card := by
    rw [hrange, ← hb_range, finrank_span_eq_card hli, Fintype.card_coe]
  exact ⟨happly, hfin_mod, hrank⟩

/-- Explicit two-mode formula for `pairProjection ν 0 m f` when $m \ge 1$. -/
theorem pairProjection_zero_apply {ν : ℕ} (hν : ν = 0 ∨ ν = 1) {m : ℕ} (hm : 1 ≤ m)
    (f : HillSpace) :
    pairProjection ν 0 m f =
      ⟪hillMode ν (m : ℤ), f⟫_ℂ • hillMode ν (m : ℤ) +
        ⟪hillMode ν (-(m : ℤ) - (ν : ℤ)), f⟫_ℂ • hillMode ν (-(m : ℤ) - (ν : ℤ)) := by
  let S : Finset ℤ := {(m : ℤ), -(m : ℤ) - (ν : ℤ)}
  have hne : (m : ℤ) ≠ -(m : ℤ) - (ν : ℤ) := by omega
  have hmode : ∀ k : ℤ,
      pairProjection ν 0 m (hillMode ν k) = if k ∈ S then hillMode ν k else 0 := fun k ↦ by
    rw [pairProjection_zero_hillMode hν m k]
    simp only [S, Finset.mem_insert, Finset.mem_singleton]
  have h := (mode_projection_apply_and_finrank ν (pairProjection ν 0 m) S hmode).1 f
  rwa [Finset.sum_pair hne] at h

/-- Finite-dimensionality of the unperturbed pair spectral subspace for $m \ge 1$. -/
theorem moduleFinite_range_pairProjection_zero {ν : ℕ} (hν : ν = 0 ∨ ν = 1) (m : ℕ) :
    Module.Finite ℂ (LinearMap.range (pairProjection ν 0 m).toLinearMap) := by
  let S : Finset ℤ := {(m : ℤ), -(m : ℤ) - (ν : ℤ)}
  have hmode : ∀ k : ℤ,
      pairProjection ν 0 m (hillMode ν k) = if k ∈ S then hillMode ν k else 0 := fun k ↦ by
    rw [pairProjection_zero_hillMode hν m k]
    simp only [S, Finset.mem_insert, Finset.mem_singleton]
  exact (mode_projection_apply_and_finrank ν (pairProjection ν 0 m) S hmode).2.1

/-- For $m \ge 1$, the unperturbed pair projection `pairProjection ν 0 m` has two-dimensional
range. -/
theorem finrank_range_pairProjection_zero {ν : ℕ} (hν : ν = 0 ∨ ν = 1) {m : ℕ} (hm : 1 ≤ m) :
    Module.finrank ℂ (LinearMap.range (pairProjection ν 0 m).toLinearMap) = 2 := by
  let S : Finset ℤ := {(m : ℤ), -(m : ℤ) - (ν : ℤ)}
  have hne : (m : ℤ) ≠ -(m : ℤ) - (ν : ℤ) := by omega
  have hmode : ∀ k : ℤ,
      pairProjection ν 0 m (hillMode ν k) = if k ∈ S then hillMode ν k else 0 := fun k ↦ by
    rw [pairProjection_zero_hillMode hν m k]
    simp only [S, Finset.mem_insert, Finset.mem_singleton]
  rw [(mode_projection_apply_and_finrank ν (pairProjection ν 0 m) S hmode).2.2]
  exact Finset.card_pair hne

/-- Explicit partial-Fourier-sum formula for `cumulativeProjection ν 0 M f`. -/
theorem cumulativeProjection_zero_apply {ν : ℕ} (hν : ν = 0 ∨ ν = 1) (M : ℕ) (f : HillSpace) :
    cumulativeProjection ν 0 M f =
      ∑ k ∈ Finset.Icc (-(M : ℤ) - (ν : ℤ)) (M : ℤ), ⟪hillMode ν k, f⟫_ℂ • hillMode ν k :=
  (mode_projection_apply_and_finrank ν (cumulativeProjection ν 0 M)
    (Finset.Icc (-(M : ℤ) - (ν : ℤ)) (M : ℤ)) (cumulativeProjection_zero_hillMode hν M)).1 f

/-- Finite-dimensionality of the range of `cumulativeProjection ν 0 M`. -/
theorem moduleFinite_range_cumulativeProjection_zero {ν : ℕ} (hν : ν = 0 ∨ ν = 1) (M : ℕ) :
    Module.Finite ℂ (LinearMap.range (cumulativeProjection ν 0 M).toLinearMap) :=
  (mode_projection_apply_and_finrank ν (cumulativeProjection ν 0 M)
    (Finset.Icc (-(M : ℤ) - (ν : ℤ)) (M : ℤ)) (cumulativeProjection_zero_hillMode hν M)).2.1

/-- Dimension formula `2 * M + 1 + ν` for the range of `cumulativeProjection ν 0 M`. -/
theorem finrank_range_cumulativeProjection_zero {ν : ℕ} (hν : ν = 0 ∨ ν = 1) (M : ℕ) :
    Module.finrank ℂ (LinearMap.range (cumulativeProjection ν 0 M).toLinearMap) =
      2 * M + 1 + ν := by
  rw [(mode_projection_apply_and_finrank ν (cumulativeProjection ν 0 M)
    (Finset.Icc (-(M : ℤ) - (ν : ℤ)) (M : ℤ)) (cumulativeProjection_zero_hillMode hν M)).2.2,
    Int.card_Icc]
  omega

/-- Strong convergence `cumulativeProjection ν 0 M f → f` as $M \to \infty$ in `HillSpace`. -/
theorem tendsto_cumulativeProjection_zero_apply {ν : ℕ} (hν : ν = 0 ∨ ν = 1) (f : HillSpace) :
    Tendsto (fun M : ℕ ↦ cumulativeProjection ν 0 M f) Filter.atTop (𝓝 f) := by
  have hrep : HasSum (fun k : ℤ ↦ ⟪hillMode ν k, f⟫_ℂ • hillMode ν k) f := by
    simpa only [hillModeBasis_apply, hillModeBasis_repr_apply] using
      (hillModeBasis ν).hasSum_repr f
  have hexh : Tendsto (fun M : ℕ ↦ Finset.Icc (-(M : ℤ) - (ν : ℤ)) (M : ℤ))
      Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro s
    refine Filter.eventually_atTop.mpr ⟨s.sup Int.natAbs, fun M hM k hk ↦ ?_⟩
    rw [Finset.mem_Icc]
    have hk_le : k.natAbs ≤ M := (Finset.le_sup (f := Int.natAbs) hk).trans hM
    have hk_abs : -(M : ℤ) ≤ k ∧ k ≤ (M : ℤ) :=
      abs_le.mp (by rw [← Int.natCast_natAbs]; exact_mod_cast hk_le)
    omega
  simpa only [Function.comp_def, ← cumulativeProjection_zero_apply hν _ f] using
    hrep.comp hexh

/-! ### Naimark exterior resolvent localization and spectral dichotomy -/

/-- Parity-preserving off-pair quadratic gap $|(2k + \nu)^2 - (2m + \nu)^2| \ge 2(2m + \nu)$. -/
theorem abs_sq_sub_ge_two_mul {ν m : ℕ} (hm : 1 ≤ m) {k : ℤ}
    (hkm : ¬ (k = (m : ℤ) ∨ k = -(m : ℤ) - (ν : ℤ))) :
    2 * (2 * (m : ℝ) + (ν : ℝ)) ≤
      |(2 * (k : ℝ) + (ν : ℝ)) ^ 2 - (2 * (m : ℝ) + (ν : ℝ)) ^ 2| := by
  let a : ℤ := 2 * k + (ν : ℤ)
  let b : ℤ := 2 * (m : ℤ) + (ν : ℤ)
  have hb_ge2 : 2 ≤ b := by dsimp only [b]; omega
  have hne_abs : |a| ≠ b := by
    intro h
    apply hkm
    rcases le_or_gt 0 a with ha0 | ha0
    · rw [abs_of_nonneg ha0] at h; left; dsimp only [a, b] at h; omega
    · rw [abs_of_neg ha0] at h; right; dsimp only [a, b] at h; omega
  have hdiv2 : 2 ∣ |a| - b := by
    rcases le_or_gt 0 a with ha0 | ha0
    · rw [abs_of_nonneg ha0]
      exact ⟨k - (m : ℤ), by dsimp only [a, b]; ring⟩
    · rw [abs_of_neg ha0]
      exact ⟨-(k + (m : ℤ) + (ν : ℤ)), by dsimp only [a, b]; ring⟩
  have hgap : b + 2 ≤ |a| ∨ |a| ≤ b - 2 := by
    rcases hdiv2 with ⟨t, ht⟩
    have ht0 : t ≠ 0 := by
      intro h0; subst h0; apply hne_abs; omega
    rcases lt_or_gt_of_ne ht0 with hlt | hgt
    · right; omega
    · left; omega
  have hprod_int : 2 * b ≤ |a ^ 2 - b ^ 2| := by
    have ha_sq : a ^ 2 = |a| ^ 2 := (sq_abs a).symm
    rw [ha_sq]
    rcases hgap with hbig | hsmall
    · have hnn : 0 ≤ |a| ^ 2 - b ^ 2 := by nlinarith
      rw [abs_of_nonneg hnn]
      nlinarith
    · have hnn : 0 ≤ b ^ 2 - |a| ^ 2 := by
        have ha0 : 0 ≤ |a| := abs_nonneg a
        nlinarith
      rw [abs_sub_comm, abs_of_nonneg hnn]
      have ha0 : 0 ≤ |a| := abs_nonneg a
      nlinarith
  have hcast : ((|a ^ 2 - b ^ 2| : ℤ) : ℝ) =
      |(2 * (k : ℝ) + (ν : ℝ)) ^ 2 - (2 * (m : ℝ) + (ν : ℝ)) ^ 2| := by
    rw [Int.cast_abs]; dsimp only [a, b]; push_cast; rfl
  rw [← hcast]
  have h2b : ((2 * b : ℤ) : ℝ) = 2 * (2 * (m : ℝ) + (ν : ℝ)) := by
    dsimp only [b]; push_cast; ring
  rw [← h2b]
  exact_mod_cast hprod_int

/-- Half-gap lower bound on $|z - \mu_{k,\nu}|$ when $|z - \mu_{m,\nu}| = R$ and
$2 R \le |\mu_{k,\nu} - \mu_{m,\nu}|$. -/
theorem half_unperturbed_diff_le_norm_sub {ν m : ℕ} {z : ℂ} {k : ℤ} {R : ℝ}
    (hz : ‖z - unperturbedEigenvalue ν (m : ℤ)‖ = R)
    (h2R : 2 * R ≤ ‖unperturbedEigenvalue ν k - unperturbedEigenvalue ν (m : ℤ)‖) :
    Real.pi ^ 2 * |((2 * (k : ℝ) + (ν : ℝ)) ^ 2 - (2 * (m : ℝ) + (ν : ℝ)) ^ 2)| / 2 ≤
      ‖z - unperturbedEigenvalue ν k‖ := by
  have h1 : Real.pi ^ 2 * |(2 * (k : ℝ) + (ν : ℝ)) ^ 2 - (2 * (m : ℝ) + (ν : ℝ)) ^ 2| =
      ‖unperturbedEigenvalue ν k - unperturbedEigenvalue ν (m : ℤ)‖ := by
    rw [norm_unperturbedEigenvalue_sub_eq, mul_comm]; push_cast; rfl
  have htri : ‖unperturbedEigenvalue ν k - unperturbedEigenvalue ν (m : ℤ)‖ -
      ‖z - unperturbedEigenvalue ν (m : ℤ)‖ ≤ ‖z - unperturbedEigenvalue ν k‖ := by
    calc
      ‖unperturbedEigenvalue ν k - unperturbedEigenvalue ν (m : ℤ)‖ -
          ‖z - unperturbedEigenvalue ν (m : ℤ)‖
          ≤ ‖(unperturbedEigenvalue ν k - unperturbedEigenvalue ν (m : ℤ)) -
              (z - unperturbedEigenvalue ν (m : ℤ))‖ := norm_sub_norm_le _ _
      _ = ‖z - unperturbedEigenvalue ν k‖ := by
        rw [norm_sub_rev]; congr 1; ring
  rw [hz] at htri
  rw [h1]
  linarith

private lemma abs_unperturbed_sub_ge_of_abs_dist_ge {ν : ℕ} {q : ℝ → ℂ} {z : ℂ} {m : ℕ} {k : ℤ}
    (hz : dist z (unperturbedEigenvalue ν (m : ℤ)) = localizationRadius q)
    (hkm : ¬ (k = (m : ℤ) ∨ k = -(m : ℤ) - (ν : ℤ)))
    (hm_ge : 1 ≤ m)
    (hm : 2 * localizationRadius q ≤ (2 * (m : ℝ) + (ν : ℝ)) * Real.pi ^ 2) :
    Real.pi ^ 2 * |((2 * (k : ℝ) + (ν : ℝ)) ^ 2 - (2 * (m : ℝ) + (ν : ℝ)) ^ 2)| / 2 ≤
      ‖z - unperturbedEigenvalue ν k‖ := by
  have hrad : ‖z - unperturbedEigenvalue ν (m : ℤ)‖ = localizationRadius q := by
    rwa [← dist_eq_norm]
  have h2R : 2 * localizationRadius q ≤
      ‖unperturbedEigenvalue ν k - unperturbedEigenvalue ν (m : ℤ)‖ := by
    rw [norm_unperturbedEigenvalue_sub_eq, mul_comm]
    have hsq := abs_sq_sub_ge_two_mul (ν := ν) hm_ge hkm
    push_cast
    nlinarith [sq_nonneg Real.pi]
  exact half_unperturbed_diff_le_norm_sub hrad h2R

/-- Off-pair tail bound for $\sum_{k \notin \{m, -m-\nu\}} |z - \mu_{k,\nu}|^{-1}$. -/
theorem pair_tail_sum_inv_sub_le {ν m : ℕ} {z : ℂ} {C₁ : ℝ}
    (hconv : ∀ K : ℕ, 1 ≤ K →
      (∑' m₁ : ℤ, if m₁ = 0 ∨ m₁ = (K : ℤ) then (0 : ℝ)
        else 1 / ((|m₁| : ℝ) * |(K : ℤ) - m₁|)) ≤ C₁ * Real.log ((K : ℝ) + 2) / (K : ℝ))
    (hm : 1 ≤ m)
    (htail : ∀ k : ℤ, ¬ (k = (m : ℤ) ∨ k = -(m : ℤ) - (ν : ℤ)) →
      Real.pi ^ 2 * |((2 * (m : ℝ) + (ν : ℝ)) ^ 2 - (2 * (k : ℝ) + (ν : ℝ)) ^ 2)| / 2 ≤
        ‖z - unperturbedEigenvalue ν k‖) :
    (∑' k : ℤ, if k = (m : ℤ) ∨ k = -(m : ℤ) - (ν : ℤ) then (0 : ℝ)
      else 1 / ‖z - unperturbedEigenvalue ν k‖) ≤
      (2 / Real.pi ^ 2) * C₁ * Real.log (((2 * m + ν : ℕ) : ℝ) + 2) / ((2 * m + ν : ℕ) : ℝ) := by
  let K : ℕ := 2 * m + ν
  have hK : 1 ≤ K := by omega
  let f : ℤ → ℝ := fun k ↦
    if k = (m : ℤ) ∨ k = -(m : ℤ) - (ν : ℤ) then (0 : ℝ)
    else 1 / ‖z - unperturbedEigenvalue ν k‖
  let g : ℤ → ℝ := fun m₁ ↦
    if m₁ = 0 ∨ m₁ = (K : ℤ) then (0 : ℝ) else 1 / ((|m₁| : ℝ) * |(K : ℤ) - m₁|)
  have hg_sum : Summable g := summable_inv_natAbs_mul_sub (K : ℤ)
  let σ : ℤ → ℤ := fun k ↦ (m : ℤ) - k
  have hσ_inj : Function.Injective σ := fun a b hab ↦ by dsimp only [σ] at hab; omega
  have hpt : ∀ k : ℤ, f k ≤ (2 / Real.pi ^ 2) * g (σ k) := fun k ↦ by
    dsimp only [f, g, σ]
    by_cases hkm : k = (m : ℤ) ∨ k = -(m : ℤ) - (ν : ℤ)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hkm h]; split_ifs <;> positivity
    · have hkm_σ : ¬ ((m : ℤ) - k = 0 ∨ (m : ℤ) - k = (K : ℤ)) := by dsimp only [K]; omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkm,
        ite_eq_right_iff.mpr fun h ↦ absurd h hkm_σ]
      have hden := htail k hkm
      have hfac_eq :
          |(2 * (m : ℝ) + (ν : ℝ)) ^ 2 - (2 * (k : ℝ) + (ν : ℝ)) ^ 2| =
            4 * |((m : ℤ) - k : ℝ)| * |((K : ℤ) - ((m : ℤ) - k) : ℝ)| := by
        have h1 : (2 * (m : ℝ) + (ν : ℝ)) ^ 2 - (2 * (k : ℝ) + (ν : ℝ)) ^ 2 =
            4 * ((m : ℤ) - k : ℝ) * ((K : ℤ) - ((m : ℤ) - k) : ℝ) := by
          dsimp only [K]; push_cast; ring
        rw [h1, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      have hpos_den : 0 < Real.pi ^ 2 * |(2 * (m : ℝ) + (ν : ℝ)) ^ 2 -
          (2 * (k : ℝ) + (ν : ℝ)) ^ 2| / 2 := by
        have h1 : ((m : ℤ) - k : ℝ) ≠ 0 := by exact_mod_cast show (m : ℤ) - k ≠ 0 by omega
        have h2 : ((K : ℤ) - ((m : ℤ) - k) : ℝ) ≠ 0 := by
          exact_mod_cast show (K : ℤ) - ((m : ℤ) - k) ≠ 0 by dsimp only [K]; omega
        rw [hfac_eq]
        positivity
      have hcast_id :
          Real.pi ^ 2 * |(2 * (m : ℝ) + (ν : ℝ)) ^ 2 - (2 * (k : ℝ) + (ν : ℝ)) ^ 2| / 2 =
            2 * Real.pi ^ 2 * |((m : ℤ) - k : ℝ)| * |((K : ℤ) - ((m : ℤ) - k) : ℝ)| := by
        rw [hfac_eq]; ring
      have hcast_abs :
          (|((m : ℤ) - k : ℤ)| : ℝ) * |((K : ℤ) - ((m : ℤ) - k) : ℤ)| =
            |((m : ℤ) - k : ℝ)| * |((K : ℤ) - ((m : ℤ) - k) : ℝ)| := by
        simp only [Int.cast_abs, Int.cast_sub, Int.cast_natCast]
      have hcoef_le : 1 / (2 * Real.pi ^ 2) ≤ 2 / Real.pi ^ 2 := by
        calc
          1 / (2 * Real.pi ^ 2) = (1 / 2) / Real.pi ^ 2 := by ring
          _ ≤ 2 / Real.pi ^ 2 := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg Real.pi)
      calc
        1 / ‖z - unperturbedEigenvalue ν k‖
            ≤ 1 / (Real.pi ^ 2 * |(2 * (m : ℝ) + (ν : ℝ)) ^ 2 -
                (2 * (k : ℝ) + (ν : ℝ)) ^ 2| / 2) :=
          one_div_le_one_div_of_le hpos_den hden
        _ = 1 / (2 * Real.pi ^ 2 * |((m : ℤ) - k : ℝ)| * |((K : ℤ) - ((m : ℤ) - k) : ℝ)|) := by
          rw [hcast_id]
        _ = (1 / (2 * Real.pi ^ 2)) *
              (1 / ((|((m : ℤ) - k : ℤ)| : ℝ) * |((K : ℤ) - ((m : ℤ) - k) : ℤ)|)) := by
          rw [hcast_abs]; ring
        _ ≤ (2 / Real.pi ^ 2) *
              (1 / ((|((m : ℤ) - k : ℤ)| : ℝ) * |((K : ℤ) - ((m : ℤ) - k) : ℤ)|)) :=
          mul_le_mul_of_nonneg_right hcoef_le (by positivity)
  have hf_sum : Summable f :=
    Summable.of_nonneg_of_le (fun _ ↦ by dsimp only [f]; split_ifs <;> positivity) hpt
      ((hg_sum.comp_injective hσ_inj).mul_left (2 / Real.pi ^ 2))
  calc
    ∑' k : ℤ, f k ≤ ∑' k : ℤ, (2 / Real.pi ^ 2) * g (σ k) :=
      hf_sum.tsum_le_tsum hpt ((hg_sum.comp_injective hσ_inj).mul_left (2 / Real.pi ^ 2))
    _ = (2 / Real.pi ^ 2) * ∑' k : ℤ, g (σ k) := tsum_mul_left
    _ ≤ (2 / Real.pi ^ 2) * ∑' m₁ : ℤ, g m₁ := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (hg_sum.comp_injective hσ_inj).tsum_le_tsum_of_inj σ hσ_inj
        (fun _ _ ↦ by dsimp only [g]; split_ifs <;> positivity) (fun _ ↦ le_rfl) hg_sum
    _ ≤ (2 / Real.pi ^ 2) * (C₁ * Real.log ((K : ℝ) + 2) / (K : ℝ)) := by
      gcongr; exact hconv K hK
    _ = (2 / Real.pi ^ 2) * C₁ * Real.log ((K : ℝ) + 2) / (K : ℝ) := by ring

private lemma exists_pair_sum_inv_sub_unperturbed_le (ν : ℕ) :
    ∃ C > 0, ∀ (q : ℝ → ℂ) (m : ℕ) (z : ℂ),
      1 ≤ m →
      dist z (unperturbedEigenvalue ν (m : ℤ)) = localizationRadius q →
      2 * localizationRadius q ≤ (2 * (m : ℝ) + (ν : ℝ)) * Real.pi ^ 2 →
      (∑' k : ℤ, if k = (m : ℤ) ∨ k = -(m : ℤ) - (ν : ℤ) then (0 : ℝ)
        else 1 / ‖z - unperturbedEigenvalue ν k‖) ≤
        C * Real.log (((2 * m + ν : ℕ) : ℝ) + 2) / ((2 * m + ν : ℕ) : ℝ) := by
  obtain ⟨C₀, hC₀, hconv⟩ := exists_tsum_inv_natAbs_mul_sub_le
  refine ⟨(2 / Real.pi ^ 2) * C₀, by positivity, fun q m z hm hz hmR ↦ ?_⟩
  have htail : ∀ k : ℤ, ¬ (k = (m : ℤ) ∨ k = -(m : ℤ) - (ν : ℤ)) →
      Real.pi ^ 2 * |((2 * (m : ℝ) + (ν : ℝ)) ^ 2 - (2 * (k : ℝ) + (ν : ℝ)) ^ 2)| / 2 ≤
        ‖z - unperturbedEigenvalue ν k‖ := fun k hkm ↦ by
    simpa only [abs_sub_comm] using abs_unperturbed_sub_ge_of_abs_dist_ge hz hkm hm hmR
  simpa only [mul_assoc] using pair_tail_sum_inv_sub_le hconv hm htail

/-- Cutoff-circle resolvent kernel sum bound $O(\log(2M + 1 + \nu) / (2M + 1 + \nu))$. -/
theorem exists_cutoff_sum_inv_sub_unperturbed_le (ν : ℕ) :
    ∃ C > 0, ∀ (M : ℕ) (z : ℂ),
      dist z 0 = spectralCutoffRadius ν M →
      (∑' k : ℤ, 1 / ‖z - unperturbedEigenvalue ν k‖) ≤
        C * Real.log (((2 * M + 1 + ν : ℕ) : ℝ) + 2) / ((2 * M + 1 + ν : ℕ) : ℝ) := by
  obtain ⟨C₀, hC₀, hconv⟩ := exists_tsum_inv_natAbs_mul_sub_le
  refine ⟨(1 / Real.pi ^ 2) * C₀, by positivity, fun M z hz ↦ ?_⟩
  let K : ℕ := 2 * M + 1 + ν
  have hK : 1 ≤ K := by omega
  have hz_norm : ‖z‖ = ((K : ℝ) * Real.pi) ^ 2 := by
    rw [← dist_zero_right, hz, spectralCutoffRadius_def]
    dsimp only [K]; push_cast; ring_nf
  let f : ℤ → ℝ := fun k ↦ 1 / ‖z - unperturbedEigenvalue ν k‖
  let g : ℤ → ℝ := fun m₁ ↦
    if m₁ = 0 ∨ m₁ = (2 * K : ℤ) then (0 : ℝ) else 1 / ((|m₁| : ℝ) * |(2 * K : ℤ) - m₁|)
  have hg_sum : Summable g := summable_inv_natAbs_mul_sub (2 * K : ℤ)
  let σ : ℤ → ℤ := fun k ↦ (K : ℤ) - (2 * k + (ν : ℤ))
  have hσ_inj : Function.Injective σ := fun a b hab ↦ by dsimp only [σ] at hab; omega
  have hpt : ∀ k : ℤ, f k ≤ (1 / Real.pi ^ 2) * g (σ k) := fun k ↦ by
    dsimp only [f, g, σ]
    have hσ_ne0 : (K : ℤ) - (2 * k + (ν : ℤ)) ≠ 0 := by dsimp only [K]; omega
    have hσ_ne2K : (K : ℤ) - (2 * k + (ν : ℤ)) ≠ (2 * K : ℤ) := by dsimp only [K]; omega
    have hdisj : ¬ ((K : ℤ) - (2 * k + (ν : ℤ)) = 0 ∨
        (K : ℤ) - (2 * k + (ν : ℤ)) = (2 * K : ℤ)) := by
      rintro (h | h) <;> [exact hσ_ne0 h; exact hσ_ne2K h]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdisj]
    have hlow : |((K : ℝ) ^ 2 - (2 * (k : ℝ) + (ν : ℝ)) ^ 2)| * Real.pi ^ 2 ≤
        ‖z - unperturbedEigenvalue ν k‖ := by
      have htri : |‖z‖ - ‖unperturbedEigenvalue ν k‖| ≤ ‖z - unperturbedEigenvalue ν k‖ := by
        rw [abs_sub_le_iff]
        exact ⟨by linarith [norm_sub_norm_le z (unperturbedEigenvalue ν k)],
          by rw [norm_sub_rev]; linarith [norm_sub_norm_le (unperturbedEigenvalue ν k) z]⟩
      refine le_trans ?_ htri
      rw [hz_norm, norm_unperturbedEigenvalue]
      have heq : ((K : ℝ) * Real.pi) ^ 2 - ((2 * k + (ν : ℤ) : ℝ) * Real.pi) ^ 2 =
          ((K : ℝ) ^ 2 - (2 * (k : ℝ) + (ν : ℝ)) ^ 2) * Real.pi ^ 2 := by
        push_cast; ring
      rw [heq, abs_mul, abs_of_nonneg (sq_nonneg Real.pi)]
    have hfac : |((K : ℝ) ^ 2 - (2 * (k : ℝ) + (ν : ℝ)) ^ 2)| =
        |((K : ℤ) - (2 * k + (ν : ℤ)) : ℝ)| *
          |((2 * K : ℤ) - ((K : ℤ) - (2 * k + (ν : ℤ))) : ℝ)| := by
      have h1 : (K : ℝ) ^ 2 - (2 * (k : ℝ) + (ν : ℝ)) ^ 2 =
          ((K : ℤ) - (2 * k + (ν : ℤ)) : ℝ) *
            ((2 * K : ℤ) - ((K : ℤ) - (2 * k + (ν : ℤ))) : ℝ) := by
        push_cast; ring
      rw [h1, abs_mul]
    have hpos_den : 0 < |((K : ℝ) ^ 2 - (2 * (k : ℝ) + (ν : ℝ)) ^ 2)| * Real.pi ^ 2 := by
      have h1 : ((K : ℤ) - (2 * k + (ν : ℤ)) : ℝ) ≠ 0 := by exact_mod_cast hσ_ne0
      have h2 : ((2 * K : ℤ) - ((K : ℤ) - (2 * k + (ν : ℤ))) : ℝ) ≠ 0 := by
        exact_mod_cast show (2 * K : ℤ) - ((K : ℤ) - (2 * k + (ν : ℤ))) ≠ 0 by omega
      rw [hfac]
      positivity
    have hcast_abs :
        (|((K : ℤ) - (2 * k + (ν : ℤ)) : ℤ)| : ℝ) *
            |((2 * K : ℤ) - ((K : ℤ) - (2 * k + (ν : ℤ))) : ℤ)| =
          |((K : ℤ) - (2 * k + (ν : ℤ)) : ℝ)| *
            |((2 * K : ℤ) - ((K : ℤ) - (2 * k + (ν : ℤ))) : ℝ)| := by
      simp only [Int.cast_abs, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_natCast,
        Int.cast_ofNat]
    calc
      1 / ‖z - unperturbedEigenvalue ν k‖
          ≤ 1 / (|((K : ℝ) ^ 2 - (2 * (k : ℝ) + (ν : ℝ)) ^ 2)| * Real.pi ^ 2) :=
        one_div_le_one_div_of_le hpos_den hlow
      _ = (1 / Real.pi ^ 2) *
            (1 / ((|((K : ℤ) - (2 * k + (ν : ℤ)) : ℤ)| : ℝ) *
              |((2 * K : ℤ) - ((K : ℤ) - (2 * k + (ν : ℤ))) : ℤ)|)) := by
          rw [hfac, hcast_abs]; ring
  have hf_sum : Summable f :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hpt
      ((hg_sum.comp_injective hσ_inj).mul_left (1 / Real.pi ^ 2))
  have hlog_le : Real.log ((2 * K : ℝ) + 2) ≤ 2 * Real.log ((K : ℝ) + 2) := by
    have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
    have hsq : (2 * K : ℝ) + 2 ≤ ((K : ℝ) + 2) ^ 2 := by nlinarith
    calc
      Real.log ((2 * K : ℝ) + 2) ≤ Real.log (((K : ℝ) + 2) ^ 2) :=
        Real.log_le_log (by positivity) hsq
      _ = 2 * Real.log ((K : ℝ) + 2) := Real.log_pow ((K : ℝ) + 2) 2
  calc
    ∑' k : ℤ, f k ≤ ∑' k : ℤ, (1 / Real.pi ^ 2) * g (σ k) :=
      hf_sum.tsum_le_tsum hpt ((hg_sum.comp_injective hσ_inj).mul_left (1 / Real.pi ^ 2))
    _ = (1 / Real.pi ^ 2) * ∑' k : ℤ, g (σ k) := tsum_mul_left
    _ ≤ (1 / Real.pi ^ 2) * ∑' m₁ : ℤ, g m₁ := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (hg_sum.comp_injective hσ_inj).tsum_le_tsum_of_inj σ hσ_inj
        (fun _ _ ↦ by dsimp only [g]; split_ifs <;> positivity) (fun _ ↦ le_rfl) hg_sum
    _ ≤ (1 / Real.pi ^ 2) * (C₀ * Real.log (((2 * K : ℕ) : ℝ) + 2) / ((2 * K : ℕ) : ℝ)) := by
      gcongr; exact hconv (2 * K) (by omega)
    _ ≤ (1 / Real.pi ^ 2) * (C₀ * (2 * Real.log ((K : ℝ) + 2)) / (2 * (K : ℝ))) := by
      push_cast; gcongr
    _ = ((1 / Real.pi ^ 2) * C₀) * Real.log ((K : ℝ) + 2) / (K : ℝ) := by
      have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp

/-- Every integer mode $k \in \mathbb{Z}$ for $\nu \in \{0, 1\}$ belongs to a nonnegative pair
$\{n, -n - \nu\}$. -/
theorem nat_pair_index_of_int {ν : ℕ} (hν : ν = 0 ∨ ν = 1) (k : ℤ) :
    ∃ n : ℕ, (k = (n : ℤ) ∨ k = -(n : ℤ) - (ν : ℤ)) ∧
      (2 * (n : ℤ) + (ν : ℤ)) = |2 * k + (ν : ℤ)| := by
  by_cases h0 : 0 ≤ k
  · refine ⟨k.toNat, Or.inl (by omega), ?_⟩
    rw [Int.toNat_of_nonneg h0, abs_of_nonneg (by omega)]
  · refine ⟨(-k - (ν : ℤ)).toNat, Or.inr ?_, ?_⟩
    · rcases hν with rfl | rfl <;> omega
    · rcases hν with rfl | rfl
      · rw [Int.toNat_of_nonneg (by omega), abs_of_neg (by omega)]; omega
      · have hle : 0 ≤ -k - 1 := by omega
        have hcast : ((-k - (1 : ℕ) : ℤ).toNat : ℤ) = -k - 1 := Int.toNat_of_nonneg hle
        have hneg : 2 * k + (1 : ℤ) < 0 := by omega
        have habs : |2 * k + (1 : ℤ)| = -(2 * k + 1) := abs_of_neg hneg
        rw [show (1 : ℕ) = (1 : ℤ) from rfl] at *
        omega

private lemma exists_nearest_unperturbed_index {ν : ℕ} (hν : ν = 0 ∨ ν = 1) (q : ℝ → ℂ)
    {M₀ : ℕ} {z : ℂ} (hgap_M₀ : 2 * localizationRadius q <
      ((2 * (M₀ : ℝ) + (ν : ℝ)) * Real.pi) ^ 2 -
        ((2 * (M₀ : ℝ) - 2 + (ν : ℝ)) * Real.pi) ^ 2)
    (hM₀ : 1 ≤ M₀)
    (hz : ‖unperturbedEigenvalue ν (M₀ : ℤ)‖ - localizationRadius q ≤ dist z 0) :
    ∃ m : ℕ, M₀ ≤ m ∧
      (∀ k : ℤ, ¬ (k = (m : ℤ) ∨ k = -(m : ℤ) - (ν : ℤ)) →
        (Real.pi ^ 2 * |((2 * (m : ℝ) + (ν : ℝ)) ^ 2 - (2 * (k : ℝ) + (ν : ℝ)) ^ 2)|) / 2 ≤
          ‖z - unperturbedEigenvalue ν k‖) := by
  have hz_norm : ‖unperturbedEigenvalue ν (M₀ : ℤ)‖ - localizationRadius q ≤ ‖z‖ := by
    simpa [dist_zero_right] using hz
  let a : ℕ → ℝ := fun n ↦ ((2 * (n : ℝ) + (ν : ℝ)) * Real.pi) ^ 2
  have ha_mono : StrictMono a := by
    intro i j hij
    dsimp only [a]
    have hi : 0 ≤ (2 * (i : ℝ) + (ν : ℝ)) * Real.pi := by positivity
    have hij' : (2 * (i : ℝ) + (ν : ℝ)) * Real.pi < (2 * (j : ℝ) + (ν : ℝ)) * Real.pi := by
      have : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
      nlinarith [Real.pi_pos]
    exact sq_lt_sq' (by linarith) hij'
  have hex : ∃ n : ℕ, ‖z‖ < a n := by
    obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
    refine ⟨n + 1, lt_of_lt_of_le hn ?_⟩
    dsimp only [a]
    have h1 : (n : ℝ) ≤ (2 * ((n + 1 : ℕ) : ℝ) + (ν : ℝ)) * Real.pi := by
      push_cast; nlinarith [Real.pi_gt_three]
    have h2 : (1 : ℝ) ≤ (2 * ((n + 1 : ℕ) : ℝ) + (ν : ℝ)) * Real.pi := by
      push_cast; nlinarith [Real.pi_gt_three]
    nlinarith
  classical
  let n₁ : ℕ := Nat.find hex
  have hn₁_gt : ‖z‖ < a n₁ := Nat.find_spec hex
  have ha_M₀_sub : a (M₀ - 1) = ((2 * (M₀ : ℝ) - 2 + (ν : ℝ)) * Real.pi) ^ 2 := by
    dsimp only [a]
    have hcast : ((M₀ - 1 : ℕ) : ℝ) = (M₀ : ℝ) - 1 := by
      have h1 := Nat.cast_sub (R := ℝ) hM₀
      simpa only [Nat.cast_one] using h1
    rw [hcast]; ring_nf
  have ha_M₀ : a M₀ = ‖unperturbedEigenvalue ν (M₀ : ℤ)‖ := by
    dsimp only [a]; rw [norm_unperturbedEigenvalue]; push_cast; rfl
  have hmid_sub : (a (M₀ - 1) + a M₀) / 2 < ‖z‖ := by
    have : 2 * localizationRadius q < a M₀ - a (M₀ - 1) := by
      rw [ha_M₀_sub]; dsimp only [a]; exact hgap_M₀
    linarith [ha_M₀]
  have hgt_sub : a (M₀ - 1) < ‖z‖ := by
    have : a (M₀ - 1) < a M₀ := ha_mono (Nat.sub_lt hM₀ zero_lt_one)
    linarith
  have hn₁_gt_sub : M₀ - 1 < n₁ := by
    by_contra hle
    push Not at hle
    have := (ha_mono.monotone hle).trans_lt hgt_sub
    linarith
  let m₀ : ℕ := n₁ - 1
  have hm₀_ge_sub : M₀ - 1 ≤ m₀ := by omega
  have hm₀_succ : m₀ + 1 = n₁ := by omega
  have hm₀_le : a m₀ ≤ ‖z‖ := by
    by_contra hlt
    push Not at hlt
    have : n₁ ≤ m₀ := Nat.find_min' hex hlt
    omega
  have hm₀_lt : ‖z‖ < a (m₀ + 1) := by rwa [hm₀_succ]
  have hnorm_k : ∀ k : ℤ, ∃ n : ℕ, (k = (n : ℤ) ∨ k = -(n : ℤ) - (ν : ℤ)) ∧
      ‖unperturbedEigenvalue ν k‖ = a n ∧
      (∀ m : ℕ, Real.pi ^ 2 * |((2 * (m : ℝ) + (ν : ℝ)) ^ 2 - (2 * (k : ℝ) + (ν : ℝ)) ^ 2)| =
        |a m - a n|) := fun k ↦ by
    obtain ⟨n, hn_disj, hn_freq⟩ := nat_pair_index_of_int hν k
    have hsq_int : (2 * k + (ν : ℤ)) ^ 2 = (2 * (n : ℤ) + (ν : ℤ)) ^ 2 := by
      rw [← sq_abs (2 * k + (ν : ℤ)), ← hn_freq]
    have hsq_real : (2 * (k : ℝ) + (ν : ℝ)) ^ 2 = (2 * (n : ℝ) + (ν : ℝ)) ^ 2 := by
      exact_mod_cast hsq_int
    refine ⟨n, hn_disj, ?_, fun m ↦ ?_⟩
    · rw [norm_unperturbedEigenvalue]; dsimp only [a]; push_cast; rw [mul_pow, mul_pow, hsq_real]
    · dsimp only [a]
      rw [hsq_real, show ((2 * (m : ℝ) + (ν : ℝ)) * Real.pi) ^ 2 -
          ((2 * (n : ℝ) + (ν : ℝ)) * Real.pi) ^ 2 =
          Real.pi ^ 2 * ((2 * (m : ℝ) + (ν : ℝ)) ^ 2 - (2 * (n : ℝ) + (ν : ℝ)) ^ 2) by ring,
        abs_mul, abs_of_nonneg (sq_nonneg Real.pi)]
  by_cases hmid : ‖z‖ ≤ (a m₀ + a (m₀ + 1)) / 2
  · have hm₀_ne : m₀ ≠ M₀ - 1 := by
      intro heq
      rw [heq, show M₀ - 1 + 1 = M₀ by omega] at hmid
      linarith
    have hm₀_ge : M₀ ≤ m₀ := by omega
    refine ⟨m₀, hm₀_ge, fun k hkm ↦ ?_⟩
    obtain ⟨n, hn_disj, hnk, hdiff_eq⟩ := hnorm_k k
    have hn_ne : n ≠ m₀ := by rintro rfl; exact hkm hn_disj
    have htri : |‖z‖ - a n| ≤ ‖z - unperturbedEigenvalue ν k‖ := by
      rw [← hnk, abs_sub_le_iff]
      exact ⟨by linarith [norm_sub_norm_le z (unperturbedEigenvalue ν k)],
        by rw [norm_sub_rev]; linarith [norm_sub_norm_le (unperturbedEigenvalue ν k) z]⟩
    rw [hdiff_eq]
    refine le_trans ?_ htri
    rcases lt_or_gt_of_ne hn_ne with hn_lt | hn_gt
    · have han_lt : a n < a m₀ := ha_mono hn_lt
      rw [abs_of_pos (sub_pos.mpr han_lt), abs_of_nonneg (by linarith)]
      linarith
    · have hm1_le : m₀ + 1 ≤ n := hn_gt
      have ham1_le : a (m₀ + 1) ≤ a n := ha_mono.monotone hm1_le
      have ham0_lt : a m₀ < a (m₀ + 1) := ha_mono (Nat.lt_succ_self m₀)
      rw [abs_of_neg (by linarith), neg_sub, abs_of_neg (by linarith), neg_sub]
      linarith
  · push Not at hmid
    refine ⟨m₀ + 1, by omega, fun k hkm ↦ ?_⟩
    obtain ⟨n, hn_disj, hnk, hdiff_eq⟩ := hnorm_k k
    have hn_ne : n ≠ m₀ + 1 := by rintro rfl; exact hkm hn_disj
    have htri : |‖z‖ - a n| ≤ ‖z - unperturbedEigenvalue ν k‖ := by
      rw [← hnk, abs_sub_le_iff]
      exact ⟨by linarith [norm_sub_norm_le z (unperturbedEigenvalue ν k)],
        by rw [norm_sub_rev]; linarith [norm_sub_norm_le (unperturbedEigenvalue ν k) z]⟩
    rw [hdiff_eq]
    refine le_trans ?_ htri
    rcases lt_or_gt_of_ne hn_ne with hn_lt | hn_gt
    · have hn_le : n ≤ m₀ := by omega
      have han_le : a n ≤ a m₀ := ha_mono.monotone hn_le
      have ham0_lt : a m₀ < a (m₀ + 1) := ha_mono (Nat.lt_succ_self m₀)
      rw [abs_of_pos (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · have han_gt : a (m₀ + 1) < a n := ha_mono hn_gt
      rw [abs_of_neg (by linarith), neg_sub, abs_of_neg (by linarith), neg_sub]
      linarith

/-- Vanishing of $\log(x + 2) / x$ as $x \to +\infty$. -/
theorem tendsto_log_add_two_div_atTop :
    Tendsto (fun x : ℝ ↦ Real.log (x + 2) / x) Filter.atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ Real.log (x + 2) / (x + 2)) Filter.atTop (𝓝 0) := by
    have hbase : Tendsto (fun y : ℝ ↦ Real.log y / y) Filter.atTop (𝓝 0) := by
      simpa only [id_eq] using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    exact hbase.comp (tendsto_id.atTop_add tendsto_const_nhds)
  have h2 : Tendsto (fun x : ℝ ↦ (x + 2) / x) Filter.atTop (𝓝 1) := by
    have hev : (fun x : ℝ ↦ (x + 2) / x) =ᶠ[Filter.atTop] fun x : ℝ ↦ 1 + 2 / x := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      field_simp [hx.ne']
    have hlim : Tendsto (fun x : ℝ ↦ 1 + 2 / x) Filter.atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    rw [add_zero] at hlim
    exact hlim.congr' hev.symm
  have hmul := h1.mul h2
  rw [zero_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hx2 : x + 2 ≠ 0 := by linarith
  field_simp [hx.ne', hx2]

/-- Two-point resonant-pair series bound $\sum_{k \in \{m, -m-\nu\}} f(k) \le 2 B$. -/
theorem pair_finset_sum_le {f : ℤ → ℝ} {ν m : ℕ} {B : ℝ} (hB_nn : 0 ≤ B)
    (hbound : ∀ k : ℤ, k = (m : ℤ) ∨ k = -(m : ℤ) - (ν : ℤ) → f k ≤ B) :
    (∑' k : ℤ, if k = (m : ℤ) ∨ k = -(m : ℤ) - (ν : ℤ) then f k else 0) ≤ 2 * B := by
  let S : Finset ℤ := {(m : ℤ), -(m : ℤ) - (ν : ℤ)}
  have hfin : (∑' k : ℤ, if k = (m : ℤ) ∨ k = -(m : ℤ) - (ν : ℤ) then f k else 0) =
      ∑ k ∈ S, if k = (m : ℤ) ∨ k = -(m : ℤ) - (ν : ℤ) then f k else 0 := by
    refine tsum_eq_sum fun k hk ↦ ?_
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have hk' : ¬ (k = (m : ℤ) ∨ k = -(m : ℤ) - (ν : ℤ)) := fun h ↦
      h.elim hk.1 hk.2
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hk'
  rw [hfin]
  have hterm_le : ∀ k ∈ S, (if k = (m : ℤ) ∨ k = -(m : ℤ) - (ν : ℤ) then f k else 0) ≤ B := by
    intro k _
    split_ifs with hkm
    · exact hbound k hkm
    · exact hB_nn
  calc
    ∑ k ∈ S, (if k = (m : ℤ) ∨ k = -(m : ℤ) - (ν : ℤ) then f k else 0)
        ≤ ∑ _k ∈ S, B := Finset.sum_le_sum hterm_le
    _ = (S.card : ℝ) * B := by simp
    _ ≤ 2 * B := by gcongr; exact_mod_cast (Finset.card_le_two : S.card ≤ 2)

/-- Summability of a series supported on the two-element resonant pair $\{m, -m - \nu\}$. -/
theorem summable_pair_finset {f : ℤ → ℝ} (ν m : ℕ) :
    Summable (fun k : ℤ ↦ if k = (m : ℤ) ∨ k = -(m : ℤ) - (ν : ℤ) then f k else 0) :=
  summable_of_ne_finset_zero (s := {(m : ℤ), -(m : ℤ) - (ν : ℤ)}) fun k hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have hk' : ¬ (k = (m : ℤ) ∨ k = -(m : ℤ) - (ν : ℤ)) := fun h ↦
      h.elim hk.1 hk.2
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hk'

private lemma exterior_birmanSchwinger_ne_of_outside_balls {ν : ℕ} (hν : ν = 0 ∨ ν = 1)
    {q : ℝ → ℂ} {M₀ : ℕ} (hM₀_ge1 : 1 ≤ M₀)
    (hgap_M₀ : 2 * localizationRadius q <
      ((2 * (M₀ : ℝ) + (ν : ℝ)) * Real.pi) ^ 2 -
        ((2 * (M₀ : ℝ) - 2 + (ν : ℝ)) * Real.pi) ^ 2)
    {z : ℂ} (hball : ∀ m : ℕ, M₀ ≤ m →
      localizationRadius q ≤ dist z (unperturbedEigenvalue ν (m : ℤ)))
    (hz_cut : ‖unperturbedEigenvalue ν (M₀ : ℤ)‖ - localizationRadius q ≤ dist z 0) :
    ∃ m : ℕ, M₀ ≤ m ∧
      (∀ k : ℤ, ¬ (k = (m : ℤ) ∨ k = -(m : ℤ) - (ν : ℤ)) →
        Real.pi ^ 2 * |(2 * (m : ℝ) + (ν : ℝ)) ^ 2 - (2 * (k : ℝ) + (ν : ℝ)) ^ 2| / 2 ≤
          ‖z - unperturbedEigenvalue ν k‖) ∧
      (∀ k : ℤ, z ≠ unperturbedEigenvalue ν k) := by
  obtain ⟨m, hm_ge, htail_low⟩ := exists_nearest_unperturbed_index hν q hgap_M₀ hM₀_ge1 hz_cut
  refine ⟨m, hm_ge, htail_low, fun k hzk ↦ ?_⟩
  by_cases hkm : k = (m : ℤ) ∨ k = -(m : ℤ) - (ν : ℤ)
  · have hm_eq := unperturbedEigenvalue_eq_iff.mpr hkm
    have hdist := hball m hm_ge
    rw [hzk, hm_eq, dist_self] at hdist
    linarith [localizationRadius_pos q]
  · have hlow := htail_low k hkm
    rw [hzk, sub_self, norm_zero] at hlow
    have hne_sq : (2 * (m : ℝ) + (ν : ℝ)) ^ 2 ≠ (2 * (k : ℝ) + (ν : ℝ)) ^ 2 := by
      intro hsq; apply hkm
      have hsq_int : (2 * (m : ℤ) + (ν : ℤ)) ^ 2 = (2 * k + (ν : ℤ)) ^ 2 := by exact_mod_cast hsq
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_int with h1 | h2 <;> [left; right] <;> omega
    have hpos :
        0 < Real.pi ^ 2 * |(2 * (m : ℝ) + (ν : ℝ)) ^ 2 - (2 * (k : ℝ) + (ν : ℝ)) ^ 2| / 2 :=
      div_pos (mul_pos (pow_pos Real.pi_pos 2) (abs_pos.mpr (sub_ne_zero.mpr hne_sq))) two_pos
    linarith

private lemma exists_exterior_birmanSchwinger_bound (ν : ℕ) (hν : ν = 0 ∨ ν = 1) (q : ℝ → ℂ)
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) :
    ∃ M₀ : ℕ, 1 ≤ M₀ ∧
      (2 * localizationRadius q ≤ (2 * (M₀ : ℝ) + (ν : ℝ)) * Real.pi ^ 2) ∧
      (∀ m ≥ M₀, (2 * localizationRadius q <
        Real.pi ^ 2 * ((2 * (m : ℝ) + (ν : ℝ) + 2) ^ 2 - (2 * (m : ℝ) + (ν : ℝ)) ^ 2))) ∧
      (∀ M ≥ M₀, spectralCutoffRadius ν M + localizationRadius q <
        ‖unperturbedEigenvalue ν (M + 1 : ℤ)‖) ∧
      (∀ z : ℂ,
        (∀ m : ℕ, M₀ ≤ m → localizationRadius q ≤ dist z (unperturbedEigenvalue ν (m : ℤ))) →
        (‖unperturbedEigenvalue ν (M₀ : ℤ)‖ - localizationRadius q ≤ dist z 0) →
        (∀ k : ℤ, z ≠ unperturbedEigenvalue ν k) ∧
          ‖birmanSchwingerOp ν q z‖ ≤ 1 / 2) := by
  obtain ⟨C₁, hC₁, hconv⟩ := exists_tsum_inv_natAbs_mul_sub_le
  set Q₁ : ℝ := ∫ t in Set.Icc (0 : ℝ) 1, ‖q t‖
  have hQ₁_nn : 0 ≤ Q₁ := integral_nonneg fun _ ↦ norm_nonneg _
  have hlim_log : Tendsto (fun K : ℕ ↦ (2 / Real.pi ^ 2) * C₁ * Real.log ((K : ℝ) + 2) / (K : ℝ))
      Filter.atTop (𝓝 0) := by
    have hnat := tendsto_log_add_two_div_atTop.comp tendsto_natCast_atTop_atTop
    have hscaled := hnat.const_mul ((2 / Real.pi ^ 2) * C₁)
    rw [mul_zero] at hscaled
    refine hscaled.congr fun K ↦ ?_
    simp only [Function.comp_apply]; ring
  have hlim_prod :
      Tendsto (fun m : ℕ ↦
        Q₁ * ((2 / Real.pi ^ 2) * C₁ * Real.log (((2 * m + ν : ℕ) : ℝ) + 2) /
          ((2 * m + ν : ℕ) : ℝ))) Filter.atTop (𝓝 0) := by
    have hsub : Tendsto (fun m : ℕ ↦ 2 * m + ν) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop]
      intro N
      refine Filter.eventually_atTop.mpr ⟨N, fun m hm ↦ by omega⟩
    simpa only [Function.comp_def, mul_zero] using (hlim_log.comp hsub).const_mul Q₁
  obtain ⟨M₁, hM₁⟩ :=
    ((tendsto_order.1 hlim_prod).2 (1 / 4) (by norm_num)).exists_forall_of_atTop
  have hM₁' : ∀ m ≥ M₁,
      Q₁ * ((2 / Real.pi ^ 2) * C₁ * Real.log (((2 * m + ν : ℕ) : ℝ) + 2) /
        ((2 * m + ν : ℕ) : ℝ)) ≤ 1 / 4 := fun m hm ↦ (hM₁ m hm).le
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((localizationRadius q) / Real.pi ^ 2)
  let M₀ : ℕ := max 1 (max M₁ (N₁ + 2))
  have hM₀_ge1 : 1 ≤ M₀ := le_max_left _ _
  have hM₀_ge_M₁ : M₁ ≤ M₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hM₀_gt_N₁ : N₁ + 1 < M₀ := by
    have : N₁ + 2 ≤ M₀ := (le_max_right _ _).trans (le_max_right _ _)
    omega
  have hgap_rad : 2 * localizationRadius q ≤ (2 * (M₀ : ℝ) + (ν : ℝ)) * Real.pi ^ 2 := by
    have hN₁' : localizationRadius q / Real.pi ^ 2 < (N₁ : ℝ) := hN₁
    have hM₀' : (N₁ : ℝ) + 1 < (M₀ : ℝ) := by exact_mod_cast hM₀_gt_N₁
    have h1 : localizationRadius q < (M₀ : ℝ) * Real.pi ^ 2 := by
      have hpi2 : 0 < Real.pi ^ 2 := by positivity
      rw [div_lt_iff₀ hpi2] at hN₁'
      nlinarith
    have hν0 : (0 : ℝ) ≤ (ν : ℝ) := Nat.cast_nonneg ν
    nlinarith [sq_nonneg Real.pi]
  have hgap_M₀ : 2 * localizationRadius q <
      ((2 * (M₀ : ℝ) + (ν : ℝ)) * Real.pi) ^ 2 -
        ((2 * (M₀ : ℝ) - 2 + (ν : ℝ)) * Real.pi) ^ 2 := by
    have hN₁' : localizationRadius q / Real.pi ^ 2 < (N₁ : ℝ) := hN₁
    have hM₀' : (N₁ : ℝ) + 1 < (M₀ : ℝ) := by exact_mod_cast hM₀_gt_N₁
    have hpi2 : 0 < Real.pi ^ 2 := by positivity
    rw [div_lt_iff₀ hpi2] at hN₁'
    have h1 : 2 * localizationRadius q < 2 * (N₁ : ℝ) * Real.pi ^ 2 := by linarith
    have h2 : ((2 * (M₀ : ℝ) + (ν : ℝ)) * Real.pi) ^ 2 -
        ((2 * (M₀ : ℝ) - 2 + (ν : ℝ)) * Real.pi) ^ 2 =
        Real.pi ^ 2 * (8 * (M₀ : ℝ) + 4 * (ν : ℝ) - 4) := by ring
    rw [h2]
    have hν0 : (0 : ℝ) ≤ (ν : ℝ) := Nat.cast_nonneg ν
    nlinarith
  have hgap_sep : ∀ m ≥ M₀, 2 * localizationRadius q <
      Real.pi ^ 2 * ((2 * (m : ℝ) + (ν : ℝ) + 2) ^ 2 - (2 * (m : ℝ) + (ν : ℝ)) ^ 2) :=
    fun m hm ↦ by
      have hm' : (M₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      have h1 : Real.pi ^ 2 * ((2 * (m : ℝ) + (ν : ℝ) + 2) ^ 2 - (2 * (m : ℝ) + (ν : ℝ)) ^ 2) =
          Real.pi ^ 2 * (8 * (m : ℝ) + 4 * (ν : ℝ) + 4) := by ring
      rw [h1]
      have h2 : 2 * localizationRadius q ≤ (2 * (M₀ : ℝ) + (ν : ℝ)) * Real.pi ^ 2 := hgap_rad
      have h3 : (2 * (M₀ : ℝ) + (ν : ℝ)) * Real.pi ^ 2 <
          Real.pi ^ 2 * (8 * (m : ℝ) + 4 * (ν : ℝ) + 4) := by
        have hpi2 : 0 < Real.pi ^ 2 := by positivity
        nlinarith
      linarith
  have hcutoff_sep : ∀ M ≥ M₀, spectralCutoffRadius ν M + localizationRadius q <
      ‖unperturbedEigenvalue ν (M + 1 : ℤ)‖ := fun M hM ↦ by
    rw [spectralCutoffRadius_def, norm_unperturbedEigenvalue]
    push_cast
    have hdiff : ((2 * ((M : ℝ) + 1) + (ν : ℝ)) * Real.pi) ^ 2 -
        ((2 * (M : ℝ) + 1 + (ν : ℝ)) * Real.pi) ^ 2 =
        Real.pi ^ 2 * (4 * (M : ℝ) + 2 * (ν : ℝ) + 3) := by ring
    have hM' : (M₀ : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM
    have h1 : localizationRadius q < Real.pi ^ 2 * (4 * (M : ℝ) + 2 * (ν : ℝ) + 3) := by
      have hpi2 : 0 < Real.pi ^ 2 := by positivity
      nlinarith
    linarith
  refine ⟨M₀, hM₀_ge1, hgap_rad, hgap_sep, hcutoff_sep, fun z hball hz_cut ↦ ?_⟩
  obtain ⟨m, hm_ge, htail_low, hz_ne⟩ :=
    exterior_birmanSchwinger_ne_of_outside_balls hν hM₀_ge1 hgap_M₀ hball hz_cut
  refine ⟨hz_ne, ?_⟩
  refine (norm_birmanSchwingerOp_le hq hz_ne).trans ?_
  let f : ℤ → ℝ := fun k ↦ 1 / ‖z - unperturbedEigenvalue ν k‖
  let fpair : ℤ → ℝ := fun k ↦
    if k = (m : ℤ) ∨ k = -(m : ℤ) - (ν : ℤ) then f k else 0
  let frest : ℤ → ℝ := fun k ↦
    if k = (m : ℤ) ∨ k = -(m : ℤ) - (ν : ℤ) then 0 else f k
  have hf_sum : Summable f := summable_inv_norm_sub_unperturbedEigenvalue hz_ne
  have hf_split : ∑' k : ℤ, f k = (∑' k : ℤ, fpair k) + ∑' k : ℤ, frest k := by
    have hfpair_sum : Summable fpair := summable_pair_finset (f := f) ν m
    have hfrest_sum : Summable frest :=
      Summable.of_nonneg_of_le (fun _ ↦ by dsimp only [frest]; split_ifs <;> positivity)
        (fun k ↦ by
          dsimp only [frest]
          split_ifs
          · positivity
          · exact le_rfl) hf_sum
    have hfun : f = fun k ↦ fpair k + frest k := by
      ext k; dsimp only [fpair, frest]; split_ifs <;> ring
    rw [hfun, hfpair_sum.tsum_add hfrest_sum]
  have hfpair_le : ∑' k : ℤ, fpair k ≤ 2 / localizationRadius q := by
    have hrad_pos : 0 < localizationRadius q := localizationRadius_pos q
    have h2 : ∑' k : ℤ, fpair k ≤ 2 * (1 / localizationRadius q) :=
      pair_finset_sum_le (f := f) (one_div_nonneg.mpr hrad_pos.le)
        fun k hkm ↦ by
          dsimp only [f]
          have hdist := hball m hm_ge
          rw [← unperturbedEigenvalue_eq_iff.mpr hkm, dist_eq_norm] at hdist
          exact one_div_le_one_div_of_le hrad_pos hdist
    linarith [show 2 * (1 / localizationRadius q) = 2 / localizationRadius q by ring]
  have hfrest_le : ∑' k : ℤ, frest k ≤
      (2 / Real.pi ^ 2) * C₁ * Real.log (((2 * m + ν : ℕ) : ℝ) + 2) /
        ((2 * m + ν : ℕ) : ℝ) := by
    have hm1 : 1 ≤ m := hM₀_ge1.trans hm_ge
    simpa only [frest, f] using pair_tail_sum_inv_sub_le hconv hm1 htail_low
  have hterm1 : Q₁ * (2 / localizationRadius q) ≤ 1 / 4 := by
    rw [localizationRadius_def]
    have hden_pos : 0 < 8 * Q₁ + 1 := by positivity
    rw [mul_div_assoc', div_le_iff₀ hden_pos]
    linarith
  have hterm2 : Q₁ * ((2 / Real.pi ^ 2) * C₁ * Real.log (((2 * m + ν : ℕ) : ℝ) + 2) /
      ((2 * m + ν : ℕ) : ℝ)) ≤ 1 / 4 :=
    hM₁' m (hM₀_ge_M₁.trans hm_ge)
  calc
    Q₁ * ∑' k : ℤ, f k = Q₁ * ((∑' k : ℤ, fpair k) + ∑' k : ℤ, frest k) := by rw [hf_split]
    _ = Q₁ * (∑' k : ℤ, fpair k) + Q₁ * (∑' k : ℤ, frest k) := mul_add _ _ _
    _ ≤ Q₁ * (2 / localizationRadius q) +
          Q₁ * ((2 / Real.pi ^ 2) * C₁ * Real.log (((2 * m + ν : ℕ) : ℝ) + 2) /
            ((2 * m + ν : ℕ) : ℝ)) := by gcongr
    _ ≤ 1 / 4 + 1 / 4 := add_le_add hterm1 hterm2
    _ = 1 / 2 := by norm_num

/-- Uniform spectral localization threshold $M_0 \ge 1$ for `hillOperator q ((-1) ^ ν)`,
depending only on $\nu$ and $q \in L^1([0, 1]; \mathbb{C})$. -/
def spectralThreshold (ν : ℕ) (q : ℝ → ℂ) : ℕ := by
  classical
  exact if h : (ν = 0 ∨ ν = 1) ∧ IntegrableOn q (Set.Icc (0 : ℝ) 1) volume then
    (exists_exterior_birmanSchwinger_bound ν h.1 q h.2).choose
  else 1

theorem one_le_spectralThreshold (ν : ℕ) (q : ℝ → ℂ) : 1 ≤ spectralThreshold ν q := by
  classical
  unfold spectralThreshold
  split_ifs with h
  · exact (exists_exterior_birmanSchwinger_bound ν h.1 q h.2).choose_spec.1
  · exact le_rfl

/-- Defining separation and Naimark exterior Birman–Schwinger properties of
`spectralThreshold`. -/
theorem spectralThreshold_spec {ν : ℕ} (hν : ν = 0 ∨ ν = 1) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) :
    1 ≤ spectralThreshold ν q ∧
      (2 * localizationRadius q ≤ (2 * (spectralThreshold ν q : ℝ) + (ν : ℝ)) * Real.pi ^ 2) ∧
      (∀ m ≥ spectralThreshold ν q, (2 * localizationRadius q <
        Real.pi ^ 2 * ((2 * (m : ℝ) + (ν : ℝ) + 2) ^ 2 - (2 * (m : ℝ) + (ν : ℝ)) ^ 2))) ∧
      (∀ M ≥ spectralThreshold ν q, spectralCutoffRadius ν M + localizationRadius q <
        ‖unperturbedEigenvalue ν (M + 1 : ℤ)‖) ∧
      (∀ z : ℂ,
        (∀ m : ℕ, spectralThreshold ν q ≤ m →
          localizationRadius q ≤ dist z (unperturbedEigenvalue ν (m : ℤ))) →
        (‖unperturbedEigenvalue ν (spectralThreshold ν q : ℤ)‖ - localizationRadius q ≤
          dist z 0) →
        (∀ k : ℤ, z ≠ unperturbedEigenvalue ν k) ∧
          ‖birmanSchwingerOp ν q z‖ ≤ 1 / 2) := by
  classical
  have h : (ν = 0 ∨ ν = 1) ∧ IntegrableOn q (Set.Icc (0 : ℝ) 1) volume := ⟨hν, hq⟩
  have heq :
      spectralThreshold ν q = (exists_exterior_birmanSchwinger_bound ν h.1 q h.2).choose := by
    unfold spectralThreshold; simp [h]
  rw [heq]
  exact (exists_exterior_birmanSchwinger_bound ν h.1 q h.2).choose_spec

end Papers.arxiv_1407_0216.SturmLiouville

end
