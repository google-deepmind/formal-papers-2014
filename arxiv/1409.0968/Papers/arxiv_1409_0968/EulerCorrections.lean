module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaodong Cao, Hongmin Xu, Xu You,
   "Multiple-correction and Faster Approximation", arXiv:1409.0968,
   https://arxiv.org/abs/1409.0968. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1409_0968.EulerLu
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Real.Basic

import Papers.arxiv_1409_0968.Lemmas
import Papers.arxiv_1409_0968.PolyEval
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Multiple-Correction Sequences and Theorem 2 for Euler's Constant

Formalizes Section 4.1 (Steps 1–4), Theorem 2, Remark 5, and Remark 6 of `arXiv:1409.0968`,
together with a disproof and sharp repair of `(4.10)`, verified under standard Lean axioms.

## Source correspondence (`main.tex` L536–643)

* Step 1 `(4.1)–(4.3)`: `eta0Euler`, `nu0Euler`, `C0Euler`, `tendsto_nu0Euler_diff`,
  `tendsto_nu0Euler_sub_gamma`.
* Step 2 `(4.4)–(4.7)`: `eta1EulerParam`, `nu1EulerParam`, `nu1EulerParam_diff_isBigO`,
  `eulerStep2_b_unique`, `eta1Euler`, `nu1Euler`, `C1Euler`, `tendsto_nu1Euler_diff`,
  `tendsto_nu1Euler_sub_gamma`.
* Step 3 `(4.8)–(4.11)`: `eta2Euler`, `eta2Euler_centered`, `nu2Euler`, `C2Euler`,
  `nu2Euler_diff_isBigO`, `tendsto_nu2Euler_diff`, `erratum_nu2Euler_diff_disproof`,
  `tendsto_nu2Euler_sub_gamma`.
* Step 4 `(4.12)–(4.13)` & Theorem 2 `(4.14)–(4.15)`: `phi3Euler`, `eta3Euler`, `nu3Euler`,
  `C3Euler`, `nu3Euler_diff_isBigO`, `theorem2_nu3Euler_diff`, `theorem2_nu3Euler_rate`.
* Remark 5 `(4.16)–(4.18)` & Remark 6 (`L625–643`): `eulerSeq_orders_doubling`,
  `nu1Euler_eq_luSeq_two`, `tendsto_nu2Euler_div_luSeq_six`, `nu3Euler_bounds_at_ge_one`,
  `nu3Euler_32768_bounds`.

## Formalization notes

* Equation `(4.10)` (`main.tex:583`): states `n⁸ (ν₂(n) - ν₂(n + 1)) → -7061 / 5400`, missing
  two zeros in the denominator; the true limit `-7061 / 540000` (`tendsto_nu2Euler_diff`) and
  disproof (`erratum_nu2Euler_diff_disproof`) are proved.
-/

open Filter Finset Set Topology
namespace Papers.arxiv_1409_0968
public section

private lemma isBigO_inv_pow_le {a b : ℕ} (hab : a ≤ b) :
    (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ b) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ a) :=
  Asymptotics.isBigO_iff.mpr ⟨1, (eventually_ge_atTop 1).mono fun n hn ↦ by
    have hp : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hp b),
      abs_of_nonneg (pow_nonneg hp a), one_mul]
    exact pow_le_pow_of_le_one hp (inv_le_one_of_one_le₀ (by exact_mod_cast hn)) hab⟩

private lemma const_eq_zero_of_mul_inv_pow_isBigO {c : ℝ} {k : ℕ}
    (hc : (fun n : ℕ ↦ c * (n : ℝ)⁻¹ ^ k) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ (k + 1))) :
    c = 0 :=
  tendsto_nhds_unique (tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ by
    rw [mul_left_comm, ← mul_pow, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),
      one_pow, mul_one])) (tendsto_nat_pow_mul_of_sub_isBigO
    (f := fun n : ℕ ↦ c * (n : ℝ)⁻¹ ^ k) (c := 0) (by simpa using hc))

private def polyShift (a : ℤ) : List ℤ → List ℤ
  | [] => [] | [c] => [c] | c :: cs => polyAdd [c] (polyMul [a, 1] (polyShift a cs))
private def polyPow (p : List ℤ) : ℕ → List ℤ
  | 0 => [1] | k + 1 => polyMul p (polyPow p k)
private def polyDeriv : List ℤ → List ℤ
  | [] => [] | [_] => [] | _ :: cs => polyAdd cs (0 :: polyDeriv cs)
private lemma polyEval_polyShift (a : ℤ) (p : List ℤ) (t : ℝ) :
    polyEval (polyShift a p) t = polyEval p (t + (a : ℝ)) := by
  induction p with
  | nil => simp [polyShift]
  | cons _ cs ih => cases cs with | nil => simp [polyShift] | cons _ _ =>
    simp only [polyShift, polyEval_add, polyEval_mul, polyEval_cons, polyEval_nil, ih]; ring
private lemma polyEval_polyPow (p : List ℤ) (k : ℕ) (t : ℝ) :
    polyEval (polyPow p k) t = polyEval p t ^ k := by
  induction k with | zero => simp [polyPow] | succ k ih => simp [polyPow, ih, pow_succ']
private lemma hasDerivAt_polyEval (p : List ℤ) (x : ℝ) :
    HasDerivAt (fun y ↦ polyEval p y) (polyEval (polyDeriv p) x) x := by
  induction p with
  | nil => simpa [polyDeriv] using hasDerivAt_const x (0 : ℝ)
  | cons c cs ih => cases cs with
    | nil => simpa [polyDeriv] using hasDerivAt_const x (c : ℝ)
    | cons _ _ =>
      exact (((hasDerivAt_const x (c : ℝ)).add ((hasDerivAt_id x).mul ih)).congr_deriv
        (by simp [polyDeriv])).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp)
private lemma polyEval_append_singleton (q : List ℤ) (c : ℤ) (x : ℝ) :
    polyEval (q ++ [c]) x = polyEval q x + x ^ q.length * (c : ℝ) := by
  induction q with | nil => simp | cons _ _ ih => simp [ih, pow_succ']; ring
private lemma polyEval_replicate_zero_append (d : ℕ) (c : ℤ) (x : ℝ) :
    polyEval (List.replicate d 0 ++ [c]) x = x ^ d * (c : ℝ) := by
  induction d with | zero => simp | succ d ih => simp [List.replicate_succ, ih, pow_succ']; ring
private lemma polyEval_reverse_mul_pow (p : List ℤ) {x : ℝ} (hx : x ≠ 0) :
    polyEval p.reverse x⁻¹ * x ^ (p.length - 1) = polyEval p x := by
  induction p with
  | nil => simp
  | cons c cs ih => cases cs with
    | nil => simp
    | cons d ds =>
      have h1 : x ^ (d :: ds).length = x ^ ((d :: ds).length - 1) * x := by
        rw [← pow_succ, show (d :: ds).length - 1 + 1 = (d :: ds).length by simp]
      rw [List.reverse_cons, polyEval_append_singleton, List.length_reverse,
        show (c :: d :: ds).length - 1 = (d :: ds).length from rfl, polyEval_cons, add_mul, h1,
        ← mul_assoc, ih, show x⁻¹ ^ (d :: ds).length * (c : ℝ) *
          (x ^ ((d :: ds).length - 1) * x) = (x⁻¹ * x) ^ (d :: ds).length * (c : ℝ) by
            rw [← h1, mul_pow]; ring, inv_mul_cancel₀ hx, one_pow, one_mul]; ring
private lemma hasDerivAt_const_div_polyEval {f : ℝ → ℝ} (c : ℝ) (Q : List ℤ) {x : ℝ}
    (hf : ∀ y : ℝ, f y = c / polyEval Q y) (hQ : polyEval Q x ≠ 0) :
    HasDerivAt f (-c * polyEval (polyDeriv Q) x / polyEval Q x ^ 2) x := by
  rw [show f = fun y ↦ c / polyEval Q y from funext hf]
  exact ((hasDerivAt_const x c).div (hasDerivAt_polyEval Q x) hQ).congr_deriv (by ring)

private lemma tendsto_div_polyEval_atTop {f : ℝ → ℝ} (c : ℝ) (Q : List ℤ) (d : ℕ) (den : ℤ)
    (hd : 1 ≤ d) (hden : 0 < den)
    (hsub : polyAllNonneg (polySub Q (List.replicate d 0 ++ [den])) = true)
    (hf : ∀ x : ℝ, f x = c / polyEval Q x) : Tendsto f atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr <| tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds ((tendsto_const_nhds (x := |c| / (den : ℝ))).div_atTop
      (tendsto_pow_atTop (by omega : d ≠ 0))) (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hQ : (den : ℝ) * x ^ d ≤ polyEval Q x := by
    have hp := polyEval_nonneg_of_polyAllNonneg hsub (by linarith)
    rw [polyEval_sub, polyEval_replicate_zero_append] at hp; linarith
  have hden_pos : (0 : ℝ) < den := by exact_mod_cast hden
  have hxd : (0 : ℝ) < (den : ℝ) * x ^ d := by positivity
  rw [hf x, Real.norm_eq_abs, abs_div, abs_of_pos (hxd.trans_le hQ), div_div]
  exact div_le_div_of_nonneg_left (abs_nonneg c) hxd hQ

private lemma inv_poly_diff_isBigO_17 (f : ℝ → ℝ) (Q : List ℤ) (dScale pC sDen : ℤ) (d : ℕ)
    (hQp : ∀ x : ℝ, 0 ≤ x → 0 < polyEval Q x)
    (hf : ∀ x : ℝ, 0 ≤ x → f x = (pC : ℝ) / ((dScale : ℝ) * polyEval Q x))
    (hdScale : 0 < dScale) (hl0 : (polyShift 0 Q).length = d + 1)
    (hl1 : (polyShift 1 Q).length = d + 1) (s0 s1 : List ℤ)
    (hc0 : checkSeriesRem (List.replicate d 0 ++ [pC])
      (polyScale dScale (polyShift 0 Q)).reverse s0 sDen 17 = true)
    (hc1 : checkSeriesRem (List.replicate d 0 ++ [pC])
      (polyScale dScale (polyShift 1 Q)).reverse s1 sDen 17 = true) :
    (fun n : ℕ ↦ (f ((n : ℝ) + 1) - f (n : ℝ)) -
      (polyEval s1 (n : ℝ)⁻¹ - polyEval s0 (n : ℝ)⁻¹) / (sDen : ℤ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 17) := by
  have hs (a : ℤ) (ha : 0 ≤ a) (hl : (polyShift a Q).length = d + 1) (sN : List ℤ)
      (hc : checkSeriesRem (List.replicate d 0 ++ [pC])
        (polyScale dScale (polyShift a Q)).reverse sN sDen 17 = true) :
      (fun n : ℕ ↦ f ((n : ℝ) + (a : ℝ)) - polyEval sN (n : ℝ)⁻¹ / (sDen : ℤ)) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 17) :=
    (isBigO_rat_sub_polyEval hc).congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ by
      have hp : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hxa : 0 ≤ (n : ℝ) + (a : ℝ) := add_nonneg hp.le (by exact_mod_cast ha)
      have hd_pos : (0 : ℝ) < (dScale : ℝ) := by exact_mod_cast hdScale
      have hden : polyEval (polyScale dScale (polyShift a Q)).reverse (n : ℝ)⁻¹ * (n : ℝ) ^ d =
          (dScale : ℝ) * polyEval Q ((n : ℝ) + (a : ℝ)) := by
        rw [show (polyScale dScale (polyShift a Q)).reverse =
          polyScale dScale (polyShift a Q).reverse from List.map_reverse.symm, polyEval_scale,
          mul_assoc, show d = (polyShift a Q).length - 1 by omega,
          polyEval_reverse_mul_pow _ hp.ne', polyEval_polyShift]
      have hnum : polyEval (List.replicate d 0 ++ [pC]) (n : ℝ)⁻¹ * (n : ℝ) ^ d = (pC : ℝ) := by
        rw [polyEval_replicate_zero_append, inv_pow, mul_right_comm,
          inv_mul_cancel₀ (pow_ne_zero d hp.ne'), one_mul]
      dsimp only; congr 1
      rw [hf _ hxa, div_eq_div_iff (pos_of_mul_pos_left (hden.symm ▸ mul_pos hd_pos
        (hQp _ hxa)) (pow_pos hp d).le).ne' (mul_pos hd_pos (hQp _ hxa)).ne']
      apply mul_right_cancel₀ (pow_ne_zero d hp.ne')
      linear_combination ((dScale : ℝ) * polyEval Q ((n : ℝ) + (a : ℝ))) * hnum - (pC : ℝ) * hden)
      (Eventually.of_forall fun _ ↦ rfl)
  exact ((hs 1 (by omega) hl1 s1 hc1).sub (by simpa using hs 0 le_rfl hl0 s0 hc0)).congr
    (fun _ ↦ by push_cast; ring) (fun _ ↦ rfl)

private def euler_log17_sNum : List ℤ :=
  [0, 0, 360360, -480480, 540540, -576576, 600600, -617760, 630630, -640640, 648648, -655200,
   660660, -665280, 669240, -672672, 675675]
private lemma eulerSeq_diff_isBigO_17 :
    (fun n : ℕ ↦ eulerSeq n - eulerSeq (n + 1) -
      polyEval euler_log17_sNum (n : ℝ)⁻¹ / (720720 : ℤ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 17) := by
  have hinv : (fun n : ℕ ↦ -((n : ℝ) + 1)⁻¹ -
      polyEval [0, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1] (n : ℝ)⁻¹ /
        (1 : ℤ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 17) :=
    (isBigO_rat_sub_polyEval (by decide : checkSeriesRem [0, -1] [1, 1]
      [0, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1] 1 17 = true)).congr'
      (eventually_ge_atTop 1 |>.mono fun n hn ↦ by
        simp; field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)])
      (Eventually.of_forall fun _ ↦ rfl)
  refine (hinv.add (isBigO_log_one_add_mul_inv_sub_taylor 1 16)).congr'
    (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only; rw [eulerSeq_diff n hn]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, euler_log17_sNum,
    polyEval_cons, polyEval_nil]; norm_num; ring

/-! ### Initial Correction Sequence -/

/-- Zero initial correction function for Euler's sequence. -/
noncomputable def eta0Euler (_x : ℝ) : ℝ := 0
theorem eta0Euler_def (x : ℝ) : eta0Euler x = 0 := (rfl)
/-- Uncorrected Euler sequence `∑_{m=1}^n 1/m - ln n`. -/
noncomputable def nu0Euler (n : ℕ) : ℝ := eulerSeq n
theorem nu0Euler_def (n : ℕ) : nu0Euler n = eulerSeq n := (rfl)
/-- Leading constant `1 / 2` in the asymptotic error of `nu0Euler`. -/
noncomputable def C0Euler : ℝ := 1 / 2
theorem C0Euler_def : C0Euler = 1 / 2 := (rfl)

private lemma nu0Euler_diff_isBigO :
    (fun n : ℕ ↦ (nu0Euler n - nu0Euler (n + 1)) - (1 / 2 : ℝ) * (n : ℝ)⁻¹ ^ 2) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 3) :=
  ((eulerSeq_diff_isBigO_17.trans (isBigO_inv_pow_le (by omega : 3 ≤ 17))).add
    ((isBigO_polyEval_inv_sub (by decide : checkPolySubPrefix euler_log17_sNum
      [0, 0, 360360] 3 = true)).const_mul_left ((720720 : ℤ) : ℝ)⁻¹)).congr'
    (Eventually.of_forall fun _ ↦ by
      dsimp only; rw [nu0Euler_def, nu0Euler_def]; simp [polyEval_cons]; norm_num; ring)
    (Eventually.of_forall fun _ ↦ rfl)

/-- Forward-difference limit `n² * (ν₀(n) - ν₀(n + 1)) → 1 / 2`. -/
theorem tendsto_nu0Euler_diff :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (nu0Euler n - nu0Euler (n + 1))) atTop (𝓝 (1 / 2 : ℝ)) :=
  tendsto_nat_pow_mul_of_sub_isBigO nu0Euler_diff_isBigO

/-- Asymptotic convergence rate `n * (ν₀(n) - γ) → 1 / 2`. -/
theorem tendsto_nu0Euler_sub_gamma :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (nu0Euler n - Real.eulerMascheroniConstant))
      atTop (𝓝 (1 / 2 : ℝ)) := by
  have h : Tendsto (fun n : ℕ ↦ (n : ℝ) * (nu0Euler n - Real.eulerMascheroniConstant))
      atTop (𝓝 ((1 / 2 : ℝ) / ((2 : ℝ) - 1))) := by
    simpa using (tendsto_sub_limit_of_diff_isBigO (by norm_num : 2 ≤ 2)
      (tendsto_eulerSeq_atTop.congr fun n ↦ (nu0Euler_def n).symm) nu0Euler_diff_isBigO).2
  rwa [show (1 / 2 : ℝ) / ((2 : ℝ) - 1) = 1 / 2 by norm_num] at h

/-! ### First Correction Sequence -/

/-- Parametric first-order rational correction `(1 / 2) / (x + b)`. -/
noncomputable def eta1EulerParam (b x : ℝ) : ℝ := (1 / 2 : ℝ) / (x + b)
theorem eta1EulerParam_def (b x : ℝ) : eta1EulerParam b x = (1 / 2 : ℝ) / (x + b) := (rfl)
/-- Parametric first-order corrected Euler sequence `∑_{m=1}^n 1/m - ln n - (1/2) / (n + b)`. -/
noncomputable def nu1EulerParam (b : ℝ) (n : ℕ) : ℝ := eulerSeq n - eta1EulerParam b (n : ℝ)
theorem nu1EulerParam_def (b : ℝ) (n : ℕ) :
    nu1EulerParam b n = eulerSeq n - eta1EulerParam b (n : ℝ) := (rfl)

/-- Asymptotic expansion of the forward difference of `nu1EulerParam b` up to order `n⁻⁵`. -/
theorem nu1EulerParam_diff_isBigO (b : ℝ) :
    (fun n : ℕ ↦ (nu1EulerParam b n - nu1EulerParam b (n + 1)) -
      ((b - 1 / 6 : ℝ) * (n : ℝ)⁻¹ ^ 3 +
        (-(6 * b ^ 2 + 6 * b - 1) / 4 : ℝ) * (n : ℝ)⁻¹ ^ 4)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 5) := by
  have heu : (fun n : ℕ ↦ eulerSeq n - eulerSeq (n + 1) - ((1 / 2 : ℝ) * (n : ℝ)⁻¹ ^ 2 -
      (2 / 3 : ℝ) * (n : ℝ)⁻¹ ^ 3 + (3 / 4 : ℝ) * (n : ℝ)⁻¹ ^ 4)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 5) :=
    ((eulerSeq_diff_isBigO_17.trans (isBigO_inv_pow_le (by omega : 5 ≤ 17))).add
      ((isBigO_polyEval_inv_sub (by decide : checkPolySubPrefix euler_log17_sNum
        [0, 0, 360360, -480480, 540540] 5 = true)).const_mul_left ((720720 : ℤ) : ℝ)⁻¹)).congr'
      (Eventually.of_forall fun _ ↦ by simp; norm_num; ring) (Eventually.of_forall fun _ ↦ rfl)
  have hgeom (c : ℝ) : (fun n : ℕ ↦ (1 / 2 : ℝ) * (n : ℝ)⁻¹ * (1 + c * (n : ℝ)⁻¹)⁻¹ -
      (1 / 2 : ℝ) * (n : ℝ)⁻¹ * (1 - c * (n : ℝ)⁻¹ + c ^ 2 * (n : ℝ)⁻¹ ^ 2 -
        c ^ 3 * (n : ℝ)⁻¹ ^ 3)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 5) :=
    (((Asymptotics.isBigO_refl (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop).mul
      (isBigO_inv_one_add_sub_geom ((Asymptotics.isBigO_refl _ _).const_mul_left c)
        4)).const_mul_left (1 / 2 : ℝ)).congr
      (fun _ ↦ by simp [Finset.sum_range_succ]; ring) (fun _ ↦ by ring)
  refine ((heu.add (hgeom (b + 1))).sub (hgeom b)).congr'
    (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hinv (c : ℝ) : eta1EulerParam b ((n : ℝ) + c) =
      (1 / 2 : ℝ) * (n : ℝ)⁻¹ * (1 + (b + c) * (n : ℝ)⁻¹)⁻¹ := by
    rw [eta1EulerParam_def, show (n : ℝ) + c + b = (n : ℝ) * (1 + (b + c) * (n : ℝ)⁻¹) by
      field_simp [hn_ne]; ring, div_mul_eq_div_div_swap, div_eq_mul_inv]; ring
  have h0 := by simpa using hinv 0
  dsimp only; rw [nu1EulerParam_def, nu1EulerParam_def]; push_cast; rw [h0, hinv 1]; ring

/-- The parameter `b` eliminates the `n⁻³` term in the forward difference iff `b = 1 / 6`. -/
theorem eulerStep2_b_unique (b : ℝ) :
    (fun n : ℕ ↦ nu1EulerParam b n - nu1EulerParam b (n + 1)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 4) ↔ b = 1 / 6 := by
  refine ⟨fun h4 ↦ sub_eq_zero.mp <| const_eq_zero_of_mul_inv_pow_isBigO <|
    ((h4.sub ((nu1EulerParam_diff_isBigO b).trans (isBigO_inv_pow_le (by omega : 4 ≤ 5)))).sub
      ((isBigO_inv_pow_le (le_refl 4)).const_mul_left (-(6 * b ^ 2 + 6 * b - 1) / 4 : ℝ))).congr
      (fun _ ↦ by ring) (fun _ ↦ rfl), ?_⟩
  rintro rfl
  exact (((nu1EulerParam_diff_isBigO (1 / 6)).trans (isBigO_inv_pow_le (by omega : 4 ≤ 5))).add
    ((isBigO_inv_pow_le (le_refl 4)).const_mul_left (-1 / 24 : ℝ))).congr
    (fun _ ↦ by norm_num) (fun _ ↦ rfl)

/-- Optimal first-order rational correction `(1 / 2) / (x + 1 / 6)`. -/
noncomputable def eta1Euler (x : ℝ) : ℝ := (1 / 2 : ℝ) / (x + 1 / 6)
theorem eta1Euler_def (x : ℝ) : eta1Euler x = (1 / 2 : ℝ) / (x + 1 / 6) := (rfl)
/-- First-order corrected Euler sequence `∑_{m=1}^n 1/m - ln n - (1/2) / (n + 1/6)`. -/
noncomputable def nu1Euler (n : ℕ) : ℝ := eulerSeq n - eta1Euler (n : ℝ)
theorem nu1Euler_def (n : ℕ) : nu1Euler n = eulerSeq n - eta1Euler (n : ℝ) := (rfl)
/-- Leading constant `-1 / 72` in the asymptotic error of `nu1Euler`. -/
noncomputable def C1Euler : ℝ := -1 / 72
theorem C1Euler_def : C1Euler = -1 / 72 := (rfl)

private lemma nu1Euler_diff_isBigO :
    (fun n : ℕ ↦ (nu1Euler n - nu1Euler (n + 1)) - (-1 / 24 : ℝ) * (n : ℝ)⁻¹ ^ 4) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 5) :=
  (nu1EulerParam_diff_isBigO (1 / 6)).congr (fun _ ↦ by
    simp only [nu1Euler_def, nu1EulerParam_def, eta1Euler_def, eta1EulerParam_def]; norm_num)
    (fun _ ↦ rfl)
private lemma eta1Euler_eq_polyEval (y : ℝ) : eta1Euler y = 3 / polyEval [1, 6] y := by
  rw [eta1Euler_def]; simp only [polyEval_cons, polyEval_nil]; push_cast
  by_cases h : 6 * y + 1 = 0
  · rw [show y + 1 / 6 = 0 by linarith, show (1 : ℝ) + y * (6 + y * 0) = 0 by linarith]; simp
  · rw [div_eq_div_iff (fun h0 ↦ h (by linarith)) (fun h0 ↦ h (by linarith))]; ring
private lemma tendsto_eta1Euler_atTop : Tendsto eta1Euler atTop (𝓝 0) :=
  tendsto_div_polyEval_atTop 3 [1, 6] 1 6 le_rfl (by norm_num) (by decide) eta1Euler_eq_polyEval

/-- Forward-difference limit `n⁴ * (ν₁(n) - ν₁(n + 1)) → -1 / 24`. -/
theorem tendsto_nu1Euler_diff :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 4 * (nu1Euler n - nu1Euler (n + 1)))
      atTop (𝓝 (-1 / 24 : ℝ)) :=
  tendsto_nat_pow_mul_of_sub_isBigO nu1Euler_diff_isBigO

/-- Asymptotic convergence rate `n³ * (ν₁(n) - γ) → -1 / 72`. -/
theorem tendsto_nu1Euler_sub_gamma :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 3 * (nu1Euler n - Real.eulerMascheroniConstant))
      atTop (𝓝 (-1 / 72 : ℝ)) := by
  have hlim : Tendsto nu1Euler atTop (𝓝 Real.eulerMascheroniConstant) := by
    simpa [sub_zero] using (tendsto_eulerSeq_atTop.sub
      (tendsto_eta1Euler_atTop.comp tendsto_natCast_atTop_atTop)).congr
      fun n ↦ (nu1Euler_def n).symm
  convert (tendsto_sub_limit_of_diff_isBigO (by norm_num : 2 ≤ 4) hlim
    nu1Euler_diff_isBigO).2 using 2; norm_num

/-! ### Second Correction Sequence and Erratum Disproof -/

/-- Second-order rational correction `(-1 / 72) / (x³ + 23/30 x² + 14/25 x + 1333/10500)`. -/
noncomputable def eta2Euler (x : ℝ) : ℝ :=
  (-1 / 72 : ℝ) / (x ^ 3 + (23 / 30 : ℝ) * x ^ 2 + (14 / 25 : ℝ) * x + 1333 / 10500)
theorem eta2Euler_def (x : ℝ) : eta2Euler x =
    (-1 / 72 : ℝ) / (x ^ 3 + (23 / 30 : ℝ) * x ^ 2 + (14 / 25 : ℝ) * x + 1333 / 10500) := (rfl)

/-- Depressed-cubic identity for the second-order correction `eta2Euler`. -/
theorem eta2Euler_centered (x : ℝ) : eta2Euler x =
    (-1 / 72 : ℝ) / ((x + 23 / 90) ^ 3 + (983 / 2700 : ℝ) * (x + 23 / 90) + 2197 / 127575) := by
  rw [eta2Euler_def]; congr 1; ring

/-- Twice-corrected Euler sequence `ν₁(n) - η₂(n)`. -/
noncomputable def nu2Euler (n : ℕ) : ℝ := nu1Euler n - eta2Euler (n : ℝ)
theorem nu2Euler_def (n : ℕ) : nu2Euler n = nu1Euler n - eta2Euler (n : ℝ) := (rfl)
/-- Leading constant `-7061 / 3780000` in the asymptotic error of `nu2Euler`. -/
noncomputable def C2Euler : ℝ := -7061 / 3780000
theorem C2Euler_def : C2Euler = -7061 / 3780000 := (rfl)

private def eta2Q : List ℤ := [1333, 5880, 8050, 10500]
private lemma eta2Euler_eq_polyEval (x : ℝ) :
    eta2Euler x = (-875 / 6 : ℝ) / polyEval eta2Q x := by
  rw [eta2Euler_def, show x ^ 3 + (23 / 30 : ℝ) * x ^ 2 + (14 / 25 : ℝ) * x + 1333 / 10500 =
    polyEval eta2Q x / 10500 by dsimp [eta2Q]; simp; ring, div_div_eq_mul_div]; norm_num
private def s4_e1_0_sNum : List ℤ :=
  [0, 470184984576, -78364164096, 13060694016, -2176782336, 362797056, -60466176, 10077696,
   -1679616, 279936, -46656, 7776, -1296, 216, -36, 6, -1]
private def s4_e1_1_sNum : List ℤ :=
  [0, 470184984576, -548549148672, 639974006784, -746636341248, 871075731456, -1016255020032,
   1185630856704, -1383235999488, 1613775332736, -1882737888192, 2196527536224, -2562615458928,
   2989718035416, -3488004374652, 4069338437094, -4747561509943]
private def s4_e2_0_sNum : List ℤ :=
  [0, 0, 0, -38279695230000000000000, 29347766343000000000000, -1063324867500000000000,
   -10759834968750000000000, 5118899922297000000000, 2236009265727300000000,
   -3214871058939750000000, 562712756720625000000, 1085047979404781700000, -738853725919912470000,
   -112610069519372775000, 362343048713663062500, -120935458735222134630, -95898805804616829967]
private def s4_e2_1_sNum : List ℤ :=
  [0, 0, 0, -38279695230000000000000, 144186852033000000000000, -348132561619500000000000,
   670831405098750000000000, -1107422718587703000000000, 1608708967663398300000000,
   -2064962111483442150000000, 2301526420714913175000000, -2098701462004996218300000,
   1249297973391615613830000, 336628015572427819065000, -2481642654022705304722500,
   4567660667171082093245370, -5390978839492807142273017]
private lemma eta1Euler_diff_isBigO_17 :
    (fun n : ℕ ↦ (eta1Euler ((n : ℝ) + 1) - eta1Euler (n : ℝ)) -
      (polyEval s4_e1_1_sNum (n : ℝ)⁻¹ - polyEval s4_e1_0_sNum (n : ℝ)⁻¹) /
        (940369969152 : ℤ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 17) :=
  inv_poly_diff_isBigO_17 eta1Euler [1, 6] 1 3 940369969152 1
    (fun _ hx ↦ by simp; linarith) (fun x _ ↦ by rw [eta1Euler_eq_polyEval]; norm_num) one_pos
    (by decide) (by decide) s4_e1_0_sNum s4_e1_1_sNum (by decide) (by decide)
private lemma eta2Euler_diff_isBigO_17 :
    (fun n : ℕ ↦ (eta2Euler ((n : ℝ) + 1) - eta2Euler (n : ℝ)) -
      (polyEval s4_e2_1_sNum (n : ℝ)⁻¹ - polyEval s4_e2_0_sNum (n : ℝ)⁻¹) /
        (2756138056560000000000000 : ℤ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 17) :=
  inv_poly_diff_isBigO_17 eta2Euler eta2Q 6 (-875) 2756138056560000000000000 3
    (fun _ hx ↦ polyEval_pos_of_polyStrictPosAtNonneg (by decide :
      polyStrictPosAtNonneg eta2Q = true) hx)
    (fun x _ ↦ by rw [eta2Euler_eq_polyEval, div_div]; push_cast; ring) (by norm_num)
    (by decide) (by decide) s4_e2_0_sNum s4_e2_1_sNum (by decide) (by decide)
private lemma tendsto_eta2Euler_atTop : Tendsto eta2Euler atTop (𝓝 0) :=
  tendsto_div_polyEval_atTop (-875 / 6) eta2Q 3 10500 (by norm_num) (by norm_num) (by decide)
    eta2Euler_eq_polyEval
private lemma tendsto_nu2Euler_atTop :
    Tendsto nu2Euler atTop (𝓝 Real.eulerMascheroniConstant) := by
  simpa [sub_zero, Function.comp_def] using ((tendsto_eulerSeq_atTop.sub
    (tendsto_eta1Euler_atTop.comp tendsto_natCast_atTop_atTop)).sub
    (tendsto_eta2Euler_atTop.comp tendsto_natCast_atTop_atTop)).congr
    fun n ↦ by simp only [Function.comp_def, nu2Euler_def, nu1Euler_def]

/-- Asymptotic expansion `ν₂(n) - ν₂(n + 1) = (-7061 / 540000) * n⁻⁸ + O(n⁻⁹)`. -/
theorem nu2Euler_diff_isBigO :
    (fun n : ℕ ↦ (nu2Euler n - nu2Euler (n + 1)) -
      (-7061 / 540000 : ℝ) * (n : ℝ)⁻¹ ^ 8) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 9) := by
  let L2 : ℤ := 394127742088080000000000000
  let sTar : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, -5153585160896172000000000]
  refine ((((eulerSeq_diff_isBigO_17.add eta1Euler_diff_isBigO_17).add
    eta2Euler_diff_isBigO_17).trans (isBigO_inv_pow_le (by omega : 9 ≤ 17))).add
    ((isBigO_polyEval_inv_sub (by decide : checkPolySubPrefix (polyAdd
      (polyScale 546852789000000000000 euler_log17_sNum)
      (polyAdd (polyScale 419119873046875 (polySub s4_e1_1_sNum s4_e1_0_sNum))
        (polyScale 143 (polySub s4_e2_1_sNum s4_e2_0_sNum)))) sTar 9 = true)).const_mul_left
      (L2 : ℝ)⁻¹)).congr' (eventually_ge_atTop 1 |>.mono fun n _ ↦ ?_)
    (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  rw [show nu2Euler n - nu2Euler (n + 1) = (eulerSeq n - eulerSeq (n + 1)) +
    (eta1Euler ((n : ℝ) + 1) - eta1Euler (n : ℝ)) + (eta2Euler ((n : ℝ) + 1) - eta2Euler (n : ℝ))
    by rw [nu2Euler_def, nu2Euler_def, nu1Euler_def, nu1Euler_def]; push_cast; ring]
  simp only [polyEval_add, polyEval_scale, polyEval_sub, polyEval_cons, polyEval_nil, L2, sTar]
  norm_num; ring

/-- Repaired forward-difference limit `n⁸ * (ν₂(n) - ν₂(n + 1)) → -7061 / 540000`. -/
theorem tendsto_nu2Euler_diff :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 8 * (nu2Euler n - nu2Euler (n + 1)))
      atTop (𝓝 (-7061 / 540000 : ℝ)) :=
  tendsto_nat_pow_mul_of_sub_isBigO nu2Euler_diff_isBigO

/-- Disproof of the stated limit `-7061 / 5400` for `n⁸ * (ν₂(n) - ν₂(n + 1))`. -/
theorem erratum_nu2Euler_diff_disproof :
    ¬ Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 8 * (nu2Euler n - nu2Euler (n + 1)))
      atTop (𝓝 (-7061 / 5400 : ℝ)) := fun h ↦ by
  have heq := tendsto_nhds_unique tendsto_nu2Euler_diff h; norm_num at heq

/-- Asymptotic convergence rate `n⁷ * (ν₂(n) - γ) → -7061 / 3780000`. -/
theorem tendsto_nu2Euler_sub_gamma :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 7 * (nu2Euler n - Real.eulerMascheroniConstant))
      atTop (𝓝 (-7061 / 3780000 : ℝ)) := by
  convert (tendsto_sub_limit_of_diff_isBigO (by norm_num : 2 ≤ 8)
    tendsto_nu2Euler_atTop nu2Euler_diff_isBigO).2 using 2; norm_num

/-! ### Third Correction Sequence and Theorem 2 -/

/-- Degree-7 denominator polynomial `Φ₃(7; x)` for the third-order Euler correction. -/
noncomputable def phi3Euler (x : ℝ) : ℝ :=
  x ^ 7 + (126901 / 70610 : ℝ) * x ^ 6 + (302657774122 / 78525910575 : ℝ) * x ^ 5 +
    (203050524517143511 / 52278737145178500 : ℝ) * x ^ 4 +
    (4586975399311716291806 / 2713180197918474605475 : ℝ) * x ^ 3 +
    (139644786102811402696525439 / 298861139889036647352440010 : ℝ) * x ^ 2 +
    (1335669056713380727335512329403306 / 243734857761374337083369364175455 : ℝ) * x +
    (1768275723433572920281319954725767947341 /
      1032607098391838516487402648265732653000 : ℝ)
theorem phi3Euler_def (x : ℝ) : phi3Euler x =
    x ^ 7 + (126901 / 70610 : ℝ) * x ^ 6 + (302657774122 / 78525910575 : ℝ) * x ^ 5 +
      (203050524517143511 / 52278737145178500 : ℝ) * x ^ 4 +
      (4586975399311716291806 / 2713180197918474605475 : ℝ) * x ^ 3 +
      (139644786102811402696525439 / 298861139889036647352440010 : ℝ) * x ^ 2 +
      (1335669056713380727335512329403306 / 243734857761374337083369364175455 : ℝ) * x +
      (1768275723433572920281319954725767947341 /
        1032607098391838516487402648265732653000 : ℝ) := (rfl)

/-- Third-order rational correction `C₂ / Φ₃(7; x)`. -/
noncomputable def eta3Euler (x : ℝ) : ℝ := C2Euler / phi3Euler x
theorem eta3Euler_def (x : ℝ) : eta3Euler x = C2Euler / phi3Euler x := (rfl)
/-- Three-times corrected Euler sequence `ν₂(n) - η₃(n)`. -/
noncomputable def nu3Euler (n : ℕ) : ℝ := nu2Euler n - eta3Euler (n : ℝ)
theorem nu3Euler_def (n : ℕ) : nu3Euler n = nu2Euler n - eta3Euler (n : ℝ) := (rfl)
/-- Leading constant in the asymptotic error of the three-times corrected sequence `nu3Euler`. -/
noncomputable def C3Euler : ℝ :=
  -6044981017774921659252823535814990412377703 / 102460439337930176798462527774167322493925000
theorem C3Euler_def : C3Euler = -6044981017774921659252823535814990412377703 /
    102460439337930176798462527774167322493925000 := (rfl)

private def phi3IntCoeffs : List ℤ :=
  [1768275723433572920281319954725767947341, 5658695525671908789429631534750046199600,
   482492295374072322426457501389571166700, 1745753327077886708741556725997449660880,
   4010644181521239163353283600056880029438, 3979916484296697901377298146373958533680,
   1855811831086569885012999340993764897300, 1032607098391838516487402648265732653000]
private def phi3Den : ℤ := 1032607098391838516487402648265732653000
private def phi3QList : List (ℤ × ℤ) :=
  [(1768275723433572920281319954725767947341, 1032607098391838516487402648265732653000),
   (1335669056713380727335512329403306, 243734857761374337083369364175455),
   (139644786102811402696525439, 298861139889036647352440010),
   (4586975399311716291806, 2713180197918474605475),
   (203050524517143511, 52278737145178500), (302657774122, 78525910575), (126901, 70610), (1, 1)]
private lemma phi3Euler_eq_polyEval (x : ℝ) :
    phi3Euler x = polyEval phi3IntCoeffs x / (phi3Den : ℝ) := by
  have hr := ratPolyEval_eq_div
    (by decide : checkRatListEq phi3IntCoeffs phi3Den phi3QList = true) x
  rw [← hr, phi3Euler_def]; simp only [phi3QList, ratPolyEval_cons, ratPolyEval_nil]; ring
private lemma eta3Euler_eq_polyEval (y : ℝ) :
    eta3Euler y =
      (-38577982654734242142420899996848350597 / 20 : ℝ) / polyEval phi3IntCoeffs y := by
  rw [eta3Euler_def, phi3Euler_eq_polyEval, C2Euler_def, div_div_eq_mul_div]
  dsimp [phi3Den]; norm_num
private def s4_e3_0_sNum : List ℤ :=
  [0, 0, 0, 0, 0, 0, 0, -11892673857889401522811131709187521501462540803000000000,
   21373632704149878808189426781300179380499899312300000000,
   7424322664116645023621021425722890897336881235250000000,
   -49531071242102660420942483127988469531282450716875000000,
   -2506468171493772392424150812395009221180727552878300000,
   135995362645834297145488326513111333449382617944993530000,
   260123096133631774737020710135432433820997527822225000,
   -531383982656784136568106170717766633680231143610286937500,
   375895132324627048855143670059941098302382336131173039370,
   1401479784312575639808816795805793622995879864780091191633]
private def s4_e3_1_sNum : List ℤ :=
  [0, 0, 0, 0, 0, 0, 0, -11892673857889401522811131709187521501462540803000000000,
   104622349709375689467867348745612829890737684933300000000,
   -496559606989985628080606080681929146187613455747150000000,
   1652085406192952899377422751739063776213535420860675000000,
   -4235398670519977918893122228060381264495318050903878300000,
   8762058469351736551654102565639507741841911051827279830000,
   -15141983482348653355734876667253988823200111024454417935000,
   22904885454153653433564537518677907804697656993883138277500,
   -31783906000333630547511789541682516621111395877284910580630,
   34393603741926145826416734588489848204165691411655333138583]
private def s4_e3_Den : ℤ := 6366563827053099809690706395797880084340518940000000000000
private lemma eta3Euler_diff_isBigO_17 :
    (fun n : ℕ ↦ (eta3Euler ((n : ℝ) + 1) - eta3Euler (n : ℝ)) -
      (polyEval s4_e3_1_sNum (n : ℝ)⁻¹ - polyEval s4_e3_0_sNum (n : ℝ)⁻¹) /
        (s4_e3_Den : ℤ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 17) :=
  inv_poly_diff_isBigO_17 eta3Euler phi3IntCoeffs 20 (-38577982654734242142420899996848350597)
    s4_e3_Den 7 (fun _ hx ↦ polyEval_pos_of_polyStrictPosAtNonneg (by decide :
      polyStrictPosAtNonneg phi3IntCoeffs = true) hx)
    (fun x _ ↦ by rw [eta3Euler_eq_polyEval, div_div]; push_cast; ring) (by norm_num)
    (by decide) (by decide) s4_e3_0_sNum s4_e3_1_sNum (by decide) (by decide)
private lemma tendsto_eta3Euler_atTop : Tendsto eta3Euler atTop (𝓝 0) :=
  tendsto_div_polyEval_atTop (-38577982654734242142420899996848350597 / 20) phi3IntCoeffs
    7 phi3Den (by norm_num) (by dsimp [phi3Den]; norm_num) (by decide) eta3Euler_eq_polyEval
private lemma tendsto_nu3Euler_atTop :
    Tendsto nu3Euler atTop (𝓝 Real.eulerMascheroniConstant) := by
  simpa [sub_zero] using (tendsto_nu2Euler_atTop.sub
    (tendsto_eta3Euler_atTop.comp tendsto_natCast_atTop_atTop)).congr
    fun n ↦ (nu3Euler_def n).symm

/-- Asymptotic expansion `ν₃(n) - ν₃(n + 1) = (15 * C₃) * n⁻¹⁶ + O(n⁻¹⁷)`. -/
theorem nu3Euler_diff_isBigO :
    (fun n : ℕ ↦ (nu3Euler n - nu3Euler (n + 1)) -
      (15 * C3Euler) * (n : ℝ)⁻¹ ^ 16) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 17) := by
  let L3 : ℤ := 2062766679965204338339788872238513147326328136560000000000000
  let sTar : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    -1825492673815645015481371709033912435803337959044144000000000]
  refine ((((eulerSeq_diff_isBigO_17.add eta1Euler_diff_isBigO_17).add
    eta2Euler_diff_isBigO_17).add eta3Euler_diff_isBigO_17).add
    ((isBigO_polyEval_inv_sub (by decide : checkPolySubPrefix (polyAdd
      (polyScale 2862091630543351562798019858250795242710523000000000000 euler_log17_sNum)
      (polyAdd (polyScale 2193569284039717996530099459998746545899658203125
          (polySub s4_e1_1_sNum s4_e1_0_sNum))
        (polyAdd (polyScale 748426471255867131510811111049968001
            (polySub s4_e2_1_sNum s4_e2_0_sNum))
          (polyScale 324 (polySub s4_e3_1_sNum s4_e3_0_sNum))))) sTar 17 = true)).const_mul_left
      (L3 : ℝ)⁻¹)).congr' (eventually_ge_atTop 1 |>.mono fun n _ ↦ ?_)
    (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  rw [show nu3Euler n - nu3Euler (n + 1) = (eulerSeq n - eulerSeq (n + 1)) +
    (eta1Euler ((n : ℝ) + 1) - eta1Euler (n : ℝ)) + (eta2Euler ((n : ℝ) + 1) - eta2Euler (n : ℝ))
    + (eta3Euler ((n : ℝ) + 1) - eta3Euler (n : ℝ)) by
    rw [nu3Euler_def, nu3Euler_def, nu2Euler_def, nu2Euler_def, nu1Euler_def, nu1Euler_def]
    push_cast; ring]
  simp only [polyEval_add, polyEval_scale, polyEval_sub, polyEval_cons, polyEval_nil,
    C3Euler_def, s4_e3_Den, L3, sTar]; norm_num; ring

/-- Forward-difference limit `n¹⁶ * (ν₃(n) - ν₃(n + 1)) → 15 * C₃`. -/
theorem theorem2_nu3Euler_diff :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 16 * (nu3Euler n - nu3Euler (n + 1)))
      atTop (𝓝 (15 * C3Euler)) :=
  tendsto_nat_pow_mul_of_sub_isBigO nu3Euler_diff_isBigO

/-- Asymptotic convergence rate `n¹⁵ * (ν₃(n) - γ) → C₃`. -/
theorem theorem2_nu3Euler_rate :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 15 * (nu3Euler n - Real.eulerMascheroniConstant))
      atTop (𝓝 C3Euler) := by
  convert (tendsto_sub_limit_of_diff_isBigO (by norm_num : 2 ≤ 16)
    tendsto_nu3Euler_atTop nu3Euler_diff_isBigO).2 using 2; norm_num

/-! ### Order Doubling and Comparisons with Lu's Approximants -/

/-- Summary of convergence-order doubling `l_k ≥ 2 * l_{k-1} + 1` and `O(n^{-l_k})` rates for
`l₀ = 1`, `l₁ = 3`, `l₂ = 7`, `l₃ = 15`. -/
theorem eulerSeq_orders_doubling :
    3 ≥ 2 * 1 + 1 ∧ 7 ≥ 2 * 3 + 1 ∧ 15 ≥ 2 * 7 + 1 ∧
      C0Euler ≠ 0 ∧ C1Euler ≠ 0 ∧ C2Euler ≠ 0 ∧ C3Euler ≠ 0 ∧
      (Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 1 * (nu0Euler n - Real.eulerMascheroniConstant))
        atTop (𝓝 C0Euler) ∧ (fun n : ℕ ↦ nu0Euler n - Real.eulerMascheroniConstant) =O[atTop]
          (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 1)) ∧
      (Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 3 * (nu1Euler n - Real.eulerMascheroniConstant))
        atTop (𝓝 C1Euler) ∧ (fun n : ℕ ↦ nu1Euler n - Real.eulerMascheroniConstant) =O[atTop]
          (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 3)) ∧
      (Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 7 * (nu2Euler n - Real.eulerMascheroniConstant))
        atTop (𝓝 C2Euler) ∧ (fun n : ℕ ↦ nu2Euler n - Real.eulerMascheroniConstant) =O[atTop]
          (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 7)) ∧
      (Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 15 * (nu3Euler n - Real.eulerMascheroniConstant))
        atTop (𝓝 C3Euler) ∧ (fun n : ℕ ↦ nu3Euler n - Real.eulerMascheroniConstant) =O[atTop]
          (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 15)) := by
  have toO {f : ℕ → ℝ} {L C : ℝ} {k : ℕ}
      (ht : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k * (f n - L)) atTop (𝓝 C)) :
      (fun n : ℕ ↦ f n - L) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ k) :=
    Asymptotics.isBigO_iff.mpr ⟨|C| + 1, by
      filter_upwards [ht.eventually (Metric.ball_mem_nhds C one_pos),
        eventually_ge_atTop 1] with n hn _
      have hp : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hbd : |(n : ℝ) ^ k * (f n - L)| ≤ |C| + 1 := by
        rw [Real.dist_eq] at hn; linarith [abs_sub_abs_le_abs_sub ((n : ℝ) ^ k * (f n - L)) C]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos (inv_pos.mpr hp) k), inv_pow,
        show |f n - L| = |(n : ℝ) ^ k * (f n - L)| * ((n : ℝ) ^ k)⁻¹ by
          rw [abs_mul, abs_of_pos (pow_pos hp k), mul_right_comm,
            mul_inv_cancel₀ (pow_pos hp k).ne', one_mul]]
      exact mul_le_mul_of_nonneg_right hbd (inv_pos.mpr (pow_pos hp k)).le⟩
  have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 1 * (nu0Euler n - Real.eulerMascheroniConstant))
      atTop (𝓝 C0Euler) := by simpa [C0Euler_def, pow_one] using tendsto_nu0Euler_sub_gamma
  have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 3 * (nu1Euler n - Real.eulerMascheroniConstant))
      atTop (𝓝 C1Euler) := by simpa [C1Euler_def] using tendsto_nu1Euler_sub_gamma
  have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 7 * (nu2Euler n - Real.eulerMascheroniConstant))
      atTop (𝓝 C2Euler) := by simpa [C2Euler_def] using tendsto_nu2Euler_sub_gamma
  refine ⟨by omega, by omega, by omega, by rw [C0Euler_def]; norm_num,
    by rw [C1Euler_def]; norm_num, by rw [C2Euler_def]; norm_num, by rw [C3Euler_def]; norm_num,
    ⟨h0, toO h0⟩, ⟨h1, toO h1⟩, ⟨h2, toO h2⟩,
    ⟨theorem2_nu3Euler_rate, toO theorem2_nu3Euler_rate⟩⟩

/-- Identity `ν₁(n) = r₂(n)` comparing the first-order correction to Lu's second approximant. -/
theorem nu1Euler_eq_luSeq_two : ∀ n : ℕ, 1 ≤ n → nu1Euler n = luSeq 2 n := fun n _ ↦ by
  rw [nu1Euler_def, eta1Euler_def, luSeq_def, luRatFrac_two]

/-- Asymptotic error ratio `(ν₂(n) - γ) / (r₆(n) - γ) → 148281 / 156025 < 1`. -/
theorem tendsto_nu2Euler_div_luSeq_six :
    Tendsto (fun n : ℕ ↦ (nu2Euler n - Real.eulerMascheroniConstant) /
        (luSeq 6 n - Real.eulerMascheroniConstant))
      atTop (𝓝 (148281 / 156025 : ℝ)) ∧ (148281 / 156025 : ℝ) < 1 := by
  refine ⟨?_, by norm_num⟩
  have hdiv := tendsto_nu2Euler_sub_gamma.div tendsto_luSeq_six_sub_gamma (by norm_num)
  rw [show (-7061 / 3780000 : ℝ) / (-6241 / 3175200 : ℝ) = 148281 / 156025 by norm_num] at hdiv
  exact hdiv.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ by
    dsimp only [Pi.div_apply]
    rw [mul_div_mul_left _ _ (pow_ne_zero 7 (Nat.cast_ne_zero.mpr (by omega)))])

/-! ### Non-Asymptotic Error Bounds for `nu3Euler` -/

private noncomputable def nu3ContDiff (x : ℝ) : ℝ :=
  1 / (x + 1) - Real.log (1 + 1 / x) + (eta1Euler x - eta1Euler (x + 1)) +
    (eta2Euler x - eta2Euler (x + 1)) + (eta3Euler x - eta3Euler (x + 1))
private lemma nu3ContDiff_nat_eq {n : ℕ} (hn : 1 ≤ n) :
    nu3ContDiff (n : ℝ) = nu3Euler (n + 1) - nu3Euler n := by
  have hdiff := eulerSeq_diff n hn; dsimp [nu3ContDiff]
  rw [nu3Euler_def, nu3Euler_def, nu2Euler_def, nu2Euler_def, nu1Euler_def, nu1Euler_def,
    one_div, one_div]; push_cast; linarith
private lemma tendsto_nu3ContDiff_atTop : Tendsto nu3ContDiff atTop (𝓝 0) := by
  have hadd : Tendsto (fun x : ℝ ↦ x + 1) atTop atTop :=
    tendsto_id.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
  have hl : Tendsto (fun x : ℝ ↦ 1 + 1 / x) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
  have htot := (((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hadd).sub
    (by simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp hl)).add
    ((tendsto_eta1Euler_atTop.sub (tendsto_eta1Euler_atTop.comp hadd)).add
      ((tendsto_eta2Euler_atTop.sub (tendsto_eta2Euler_atTop.comp hadd)).add
        (tendsto_eta3Euler_atTop.sub (tendsto_eta3Euler_atTop.comp hadd))))
  change Tendsto (fun x ↦ nu3ContDiff x) atTop (𝓝 0); dsimp only [nu3ContDiff]
  simpa only [sub_zero, add_zero, Function.comp_def, one_div, add_assoc] using htot
private noncomputable def nu3ContDeriv (x : ℝ) : ℝ :=
  1 / (x * (x + 1) ^ 2) + (-18 / (6 * x + 1) ^ 2 + 18 / (6 * x + 7) ^ 2) +
    (875 / 6 : ℝ) * (polyEval (polyDeriv eta2Q) x / polyEval eta2Q x ^ 2 -
      polyEval (polyDeriv eta2Q) (x + 1) / polyEval eta2Q (x + 1) ^ 2) +
    (38577982654734242142420899996848350597 / 20 : ℝ) *
      (polyEval (polyDeriv phi3IntCoeffs) x / polyEval phi3IntCoeffs x ^ 2 -
       polyEval (polyDeriv phi3IntCoeffs) (x + 1) / polyEval phi3IntCoeffs (x + 1) ^ 2)
private lemma hasDerivAt_nu3ContDiff {x : ℝ} (hx : 1 ≤ x) :
    HasDerivAt nu3ContDiff (nu3ContDeriv x) x := by
  have hx0 : 0 < x := by linarith
  have hx1 : x + 1 ≠ 0 := by linarith
  have hd1 : HasDerivAt (fun y : ℝ ↦ y + 1) 1 x := (hasDerivAt_id x).add_const 1
  have h_inv1 : HasDerivAt (fun y : ℝ ↦ 1 / (y + 1)) (-(1 / (x + 1) ^ 2)) x :=
    ((hasDerivAt_const x (1 : ℝ)).div hd1 hx1).congr_deriv (by simp; ring)
  have h_log : HasDerivAt (fun y : ℝ ↦ Real.log (1 + 1 / y)) (-(1 / x ^ 2) / (1 + 1 / x)) x :=
    ((((hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_id x) hx0.ne').const_add 1).congr_deriv
      (by simp; ring)).log (add_pos zero_lt_one (one_div_pos.mpr hx0)).ne'
  have hd_e1 (y : ℝ) (hy : 0 < y) : HasDerivAt eta1Euler (-18 / (6 * y + 1) ^ 2) y := by
    refine (hasDerivAt_const_div_polyEval 3 [1, 6] eta1Euler_eq_polyEval
      (by simp; linarith)).congr_deriv ?_; simp [polyDeriv]; ring
  have hd_p (f : ℝ → ℝ) (c : ℝ) (Q : List ℤ) (hq : polyStrictPosAtNonneg Q = true)
      (hf : ∀ z : ℝ, f z = -c / polyEval Q z) (y : ℝ) (hy : 0 ≤ y) :
      HasDerivAt f (c * (polyEval (polyDeriv Q) y / polyEval Q y ^ 2)) y :=
    (hasDerivAt_const_div_polyEval (-c) Q hf
      (polyEval_pos_of_polyStrictPosAtNonneg hq hy).ne').congr_deriv (by ring)
  have hd_e2 := hd_p eta2Euler (875 / 6) eta2Q (by decide)
    (fun z ↦ by rw [eta2Euler_eq_polyEval]; ring)
  have hd_e3 := hd_p eta3Euler (38577982654734242142420899996848350597 / 20) phi3IntCoeffs
    (by decide) (fun z ↦ by rw [eta3Euler_eq_polyEval]; ring)
  have htot := (((h_inv1.sub h_log).add ((hd_e1 x hx0).sub
    ((hd_e1 (x + 1) (by linarith)).comp x hd1))).add
    ((hd_e2 x hx0.le).sub ((hd_e2 (x + 1) (by linarith)).comp x hd1))).add
    ((hd_e3 x hx0.le).sub ((hd_e3 (x + 1) (by linarith)).comp x hd1))
  change HasDerivAt nu3ContDiff _ x at htot; refine htot.congr_deriv ?_; dsimp [nu3ContDeriv]
  rw [mul_one, mul_one, mul_one, show 6 * (x + 1) + 1 = 6 * x + 7 by ring,
    show -(1 / (x + 1) ^ 2) - -(1 / x ^ 2) / (1 + 1 / x) = 1 / (x * (x + 1) ^ 2) by
      field_simp [hx0.ne', hx1]; ring]; ring
private def r6_hTerms : List (List ℤ × List ℤ) :=
  let Q1 := polyShift 1 eta2Q; let Q2 := polyShift 2 eta2Q
  let P1 := polyShift 1 phi3IntCoeffs; let P2 := polyShift 2 phi3IntCoeffs
  let c3 := (38577982654734242142420899996848350597 : ℤ)
  [([1], [4, 8, 5, 1]), ([-2160, -1296], [8281, 21840, 20952, 8640, 1296]),
   (polyScale 875 (polySub (polyMul (polyShift 1 (polyDeriv eta2Q)) (polyMul Q2 Q2))
      (polyMul (polyShift 2 (polyDeriv eta2Q)) (polyMul Q1 Q1))),
    polyScale 6 (polyMul (polyMul Q1 Q2) (polyMul Q1 Q2))),
   (polyScale c3 (polyShift 1 (polyDeriv phi3IntCoeffs)), polyScale 20 (polyMul P1 P1)),
   (polyScale (-c3) (polyShift 2 (polyDeriv phi3IntCoeffs)), polyScale 20 (polyMul P2 P2))]
private def r6_guTerms : List (List ℤ × List ℤ) :=
  (polyScale 12089962035549843318505647071629980824755406000000000000
      (polySub (polyPow [11, 10] 16) (polyPow [21, 10] 16)),
   polyScale 1366139191172402357312833703655564299919
      (polyMul (polyPow [11, 10] 16) (polyPow [21, 10] 16))) ::
    r6_hTerms.map (fun pq ↦ (polyNeg pq.1, pq.2))
private lemma ratSumVal_map_neg (terms : List (List ℤ × List ℤ)) (t : ℝ) :
    ratSumVal (terms.map (fun pq ↦ (polyNeg pq.1, pq.2))) t = -ratSumVal terms t := by
  induction terms with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, ratSumVal_cons, polyEval_neg, neg_div, ih]; ring
private lemma nu3ContDeriv_eq_ratSumVal {t : ℝ} (ht : 0 ≤ t) :
    nu3ContDeriv (t + 1) = ratSumVal r6_hTerms t := by
  have hne (p : List ℤ) (hp : polyStrictPosAtNonneg p = true) : polyEval p t ≠ 0 :=
    (polyEval_pos_of_polyStrictPosAtNonneg hp ht).ne'
  have hs (k : ℤ) (q : List ℤ) : polyEval q (t + (k : ℝ)) = polyEval (polyShift k q) t := by
    rw [polyEval_polyShift]
  dsimp [nu3ContDeriv, r6_hTerms]
  simp only [ratSumVal_cons, ratSumVal_nil, add_zero, polyEval_scale, polyEval_sub, polyEval_mul]
  rw [show t + 1 + 1 = t + (2 : ℤ) by ring, show t + 1 = t + (1 : ℤ) by ring,
    hs, hs, hs, hs, hs, hs, hs, hs,
    show polyEval [1] t / polyEval [4, 8, 5, 1] t = 1 / ((t + 1) * (t + 2) ^ 2) by
      simp; field_simp [show t + 1 ≠ 0 by linarith, show t + 2 ≠ 0 by linarith]; ring,
    show polyEval [-2160, -1296] t / polyEval [8281, 21840, 20952, 8640, 1296] t =
      -18 / (6 * (t + 1) + 1) ^ 2 + 18 / (6 * (t + 1) + 7) ^ 2 by
      simp; field_simp [show 6 * (t + 1) + 1 ≠ 0 by linarith,
        show 6 * (t + 1) + 7 ≠ 0 by linarith]; ring]
  push_cast
  field_simp [hne _ (by decide : polyStrictPosAtNonneg (polyShift 1 eta2Q) = true),
    hne _ (by decide : polyStrictPosAtNonneg (polyShift 2 eta2Q) = true),
    hne _ (by decide : polyStrictPosAtNonneg (polyShift 1 phi3IntCoeffs) = true),
    hne _ (by decide : polyStrictPosAtNonneg (polyShift 2 phi3IntCoeffs) = true)]
  ring
private lemma pos_of_neg_deriv_tendsto_zero {g g' : ℝ → ℝ} {y : ℝ} (hy : 1 ≤ y)
    (hd : ∀ z : ℝ, 1 ≤ z → HasDerivAt g (g' z) z)
    (hneg : ∀ z : ℝ, 1 ≤ z → g' z < 0) (ht : Tendsto g atTop (𝓝 0)) : 0 < g y := by
  have hg : StrictAntiOn g (Set.Ici 1) := strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici 1)
    (fun z hz ↦ (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz ↦ (hd z (interior_subset hz)).hasDerivWithinAt)
    fun z hz ↦ hneg z (interior_subset hz)
  have hge0 : 0 ≤ g (y + 1) := le_of_tendsto ht <| (eventually_ge_atTop (y + 1)).mono fun _ hz ↦
    hg.antitoneOn (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) hz
  exact hge0.trans_lt (hg (Set.mem_Ici.mpr hy) (Set.mem_Ici.mpr (by linarith)) (by linarith))
private lemma nu3ContDiff_pos {x : ℝ} (hx : 1 ≤ x) : 0 < nu3ContDiff x :=
  pos_of_neg_deriv_tendsto_zero hx (fun _ hz ↦ hasDerivAt_nu3ContDiff hz) (fun z hz ↦ by
    have hr := ratSumVal_neg_of_check (by decide : checkRatSumNeg r6_hTerms = true)
      (by linarith : 0 ≤ z - 1)
    have heq := nu3ContDeriv_eq_ratSumVal (by linarith : 0 ≤ z - 1)
    rw [show z - 1 + 1 = z by ring] at heq; rwa [← heq] at hr) tendsto_nu3ContDiff_atTop
private lemma nu3ContDiff_lt_upper {x : ℝ} (hx : 1 ≤ x) :
    nu3ContDiff x < (-C3Euler) * ((x + 1 / 10)⁻¹ ^ 15 - (x + 11 / 10)⁻¹ ^ 15) := by
  let U : ℝ → ℝ := fun z ↦ (-C3Euler) * ((z + 1 / 10)⁻¹ ^ 15 - (z + 11 / 10)⁻¹ ^ 15)
  let U' : ℝ → ℝ := fun z ↦ (-C3Euler) * (-15 / (z + 1 / 10) ^ 16 + 15 / (z + 11 / 10) ^ 16)
  have hU_deriv (z : ℝ) (hz : 1 ≤ z) : HasDerivAt U (U' z) z := by
    have hd (c : ℝ) (hc : 0 < z + c) :
        HasDerivAt (fun w : ℝ ↦ (w + c)⁻¹ ^ 15) (-15 / (z + c) ^ 16) z := by
      have hp := ((hasDerivAt_inv hc.ne').comp z ((hasDerivAt_id z).add_const c)).pow 15
      change HasDerivAt (fun w : ℝ ↦ (w + c)⁻¹ ^ 15) _ z at hp
      exact hp.congr_deriv (by dsimp; field_simp [hc.ne'])
    exact (((hd (1 / 10) (by linarith)).sub
      (hd (11 / 10) (by linarith))).const_mul (-C3Euler)).congr_deriv (by ring)
  have hU_tend : Tendsto U atTop (𝓝 0) := by
    have ht (c : ℝ) : Tendsto (fun z : ℝ ↦ (z + c)⁻¹ ^ 15) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp
        (tendsto_id.atTop_add (tendsto_const_nhds (x := c)))).pow 15
    simpa [U, sub_zero, mul_zero] using ((ht (1 / 10)).sub (ht (11 / 10))).const_mul (-C3Euler)
  have hneg (z : ℝ) (hz : 1 ≤ z) : U' z - nu3ContDeriv z < 0 := by
    let t := z - 1
    have hrat := ratSumVal_neg_of_check (by decide : checkRatSumNeg r6_guTerms = true)
      (by linarith : 0 ≤ z - 1)
    have hp : 0 < (10 * t + 11) ^ 16 ∧ 0 < (10 * t + 21) ^ 16 := by
      dsimp [t]; constructor <;> positivity
    have hgu : U' z - nu3ContDeriv z = ratSumVal r6_guTerms t := by
      dsimp [U', r6_guTerms]
      rw [ratSumVal_cons, ratSumVal_map_neg, ← nu3ContDeriv_eq_ratSumVal (by linarith),
        show t + 1 = z by dsimp [t]; ring,
        show z + 1 / 10 = (10 * t + 11) / 10 by dsimp [t]; ring,
        show z + 11 / 10 = (10 * t + 21) / 10 by dsimp [t]; ring, div_pow, div_pow,
        div_div_eq_mul_div, div_div_eq_mul_div, div_add_div _ _ hp.1.ne' hp.2.ne', mul_div_assoc',
        C3Euler_def]
      simp only [polyEval_scale, polyEval_sub, polyEval_mul, polyEval_polyPow, polyEval_cons,
        polyEval_nil]; norm_num
      rw [sub_eq_add_neg _ (nu3ContDeriv z)]; congr 1
      rw [div_eq_div_iff (mul_ne_zero hp.1.ne' hp.2.ne') (by positivity)]; ring
    linarith
  linarith [pos_of_neg_deriv_tendsto_zero hx (g := fun z ↦ U z - nu3ContDiff z)
    (g' := fun z ↦ U' z - nu3ContDeriv z)
    (fun z hz ↦ (hU_deriv z hz).sub (hasDerivAt_nu3ContDiff hz))
    hneg (by simpa [sub_zero] using hU_tend.sub tendsto_nu3ContDiff_atTop)]
private lemma sum_Ico_sub_add (f : ℕ → ℝ) (a d : ℕ) :
    ∑ m ∈ Finset.Ico a (a + d), (f (m + 1) - f m) = f (a + d) - f a := by
  induction d with
  | zero => simp
  | succ d ih => rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega : a ≤ a + d), ih]; ring
private lemma telescope_diff_lt {a b : ℕ → ℝ} {La Lb : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (ha : Tendsto a atTop (𝓝 La)) (hb : Tendsto b atTop (𝓝 Lb))
    (hstep : ∀ m : ℕ, 1 ≤ m → a (m + 1) - a m < b m - b (m + 1)) : La - a n < b n - Lb := by
  let δ := (b n - b (n + 1)) - (a (n + 1) - a n)
  have htel (d : ℕ) : a (n + 1 + d) - a n ≤ (b n - b (n + 1 + d)) - δ := by
    have hs := Finset.sum_le_sum (s := Finset.Ico (n + 1) (n + 1 + d)) fun m hm ↦
      (hstep m (by rw [Finset.mem_Ico] at hm; omega)).le
    have hr := sum_Ico_sub_add (fun m ↦ -b m) (n + 1) d
    simp only [sub_neg_eq_add, neg_add_eq_sub] at hr
    rw [sum_Ico_sub_add, hr] at hs; dsimp [δ]; linarith
  have hS := (((tendsto_add_atTop_iff_nat (n + 1)).mpr ha).congr
    fun d ↦ by rw [Nat.add_comm]).sub_const (a n)
  have hT := ((tendsto_const_nhds (x := b n)).sub (((tendsto_add_atTop_iff_nat
    (n + 1)).mpr hb).congr fun d ↦ by rw [Nat.add_comm])).sub_const δ
  have hδ : 0 < δ := sub_pos.mpr (hstep n hn)
  linarith [le_of_tendsto_of_tendsto hS hT (Eventually.of_forall htel)]

/-- Two-sided error bounds `0 < γ - ν₃(n) < (-C₃) / (n + 1 / 10)¹⁵` for all `n ≥ 1`. -/
theorem nu3Euler_bounds_at_ge_one {n : ℕ} (hn : 1 ≤ n) :
    0 < Real.eulerMascheroniConstant - nu3Euler n ∧
      Real.eulerMascheroniConstant - nu3Euler n < (-C3Euler) / ((n : ℝ) + 1 / 10) ^ 15 := by
  have hmono (m : ℕ) (hm : 1 ≤ m) : nu3Euler m < nu3Euler (m + 1) := by
    have hp := nu3ContDiff_pos (by exact_mod_cast hm : (1 : ℝ) ≤ m)
    rw [nu3ContDiff_nat_eq hm] at hp; linarith
  have hle_succ (d : ℕ) : nu3Euler (n + 1) ≤ nu3Euler (n + 1 + d) := by
    induction d with
    | zero => rfl
    | succ d ih => rw [← Nat.add_assoc]; exact ih.trans (hmono _ (by omega)).le
  have hlo : 0 < Real.eulerMascheroniConstant - nu3Euler n := by
    have h1 := hmono n hn
    have h2 : nu3Euler (n + 1) ≤ Real.eulerMascheroniConstant :=
      ge_of_tendsto (((tendsto_add_atTop_iff_nat (n + 1)).mpr tendsto_nu3Euler_atTop).congr
        fun d ↦ by rw [Nat.add_comm]) (Eventually.of_forall hle_succ)
    linarith
  have hstep (m : ℕ) (hm : 1 ≤ m) : nu3Euler (m + 1) - nu3Euler m <
      (-C3Euler) * ((m : ℝ) + 1 / 10)⁻¹ ^ 15 -
        (-C3Euler) * (((m + 1 : ℕ) : ℝ) + 1 / 10)⁻¹ ^ 15 := by
    have hlt := nu3ContDiff_lt_upper (by exact_mod_cast hm : (1 : ℝ) ≤ m)
    rw [nu3ContDiff_nat_eq hm, show (m : ℝ) + 11 / 10 = ((m + 1 : ℕ) : ℝ) + 1 / 10 by
      push_cast; ring] at hlt; linarith
  have hb_tend : Tendsto (fun m : ℕ ↦ (-C3Euler) * ((m : ℝ) + 1 / 10)⁻¹ ^ 15) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + (1 / 10 : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
        (tendsto_const_nhds (x := (1 / 10 : ℝ))))
    simpa using (h1.pow 15).const_mul (-C3Euler)
  have hhi := telescope_diff_lt hn tendsto_nu3Euler_atTop hb_tend hstep
  rw [sub_zero, inv_pow, ← div_eq_mul_inv] at hhi; exact ⟨hlo, hhi⟩

/-- Explicit numerical estimate `-1.09418 * 10⁻⁶⁹ < ν₃(32768) - γ < 0`. -/
theorem nu3Euler_32768_bounds :
    -1.09418 * (10 : ℝ) ^ (-69 : ℤ) < nu3Euler 32768 - Real.eulerMascheroniConstant ∧
      nu3Euler 32768 - Real.eulerMascheroniConstant < 0 := by
  have hb := nu3Euler_bounds_at_ge_one (n := 32768) (by norm_num)
  have hr : (6044981017774921659252823535814990412377703 : ℝ) * 10 ^ 89 <
      109418 * 102460439337930176798462527774167322493925000 * 327681 ^ 15 := by
    exact_mod_cast (by decide : 6044981017774921659252823535814990412377703 * 10 ^ 89 <
      109418 * 102460439337930176798462527774167322493925000 * 327681 ^ 15)
  have hnum : (-C3Euler) / ((32768 : ℝ) + 1 / 10) ^ 15 < 1.09418 * (10 : ℝ) ^ (-69 : ℤ) := by
    rw [C3Euler_def, show (32768 : ℝ) + 1 / 10 = 327681 / 10 by norm_num, div_pow,
      show (1.09418 : ℝ) = 109418 / 100000 by norm_num,
      show (10 : ℝ) ^ (-69 : ℤ) = ((10 : ℝ) ^ 69)⁻¹ by
        rw [zpow_neg, show (69 : ℤ) = ((69 : ℕ) : ℤ) from rfl, zpow_natCast],
      show -(-6044981017774921659252823535814990412377703 /
        102460439337930176798462527774167322493925000 : ℝ) / (327681 ^ 15 / 10 ^ 15) =
        6044981017774921659252823535814990412377703 * 10 ^ 15 /
        (102460439337930176798462527774167322493925000 * 327681 ^ 15) by ring,
      div_lt_iff₀ (by positivity)]
    have hlt := div_lt_div_of_pos_right hr (by positivity : (0 : ℝ) < 10 ^ 5 * 10 ^ 69); linarith
  refine ⟨by linarith [hb.2, hnum], by linarith [hb.1]⟩

end
end Papers.arxiv_1409_0968
