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
public import Mathlib.Basic.Real.Basic

import Papers.arxiv_1409_0968.Lemmas
import Papers.arxiv_1409_0968.PolyEval
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Alternative Initial-Correction Multiple Correction for Euler's Sequence

Formalizes Section 4.1 Remark 7 of `arXiv:1409.0968` (`L648–688`), replacing the standard
initial correction by `η₀(x) = -ln x + (1/2) ln(x^2 + x + 1/3)`:

* Initial-correction sequence `ν₀(n)` with `n^4 (ν₀(n) - γ) → -1/180 =: C₀`.
* Correction polynomials `Φ₁(4; x)` and `Φ₂(10; x)` and rational corrections
  `η₁(x) = C₀ / Φ₁(4; x)`, `η₂(x) = C₁ / Φ₂(10; x)`.
* Two-step corrected sequence `ν₂(n)` with exact convergence rate `n^22 (ν₂(n) - γ) → C₂`.

## Source correspondence

* `main.tex` (Section 4.1, Remark 7, `L648–688`):
  - `(4.19)–(4.20)` (`L648–652`): `eta0R7`, `nu0R7`, `nu0R7_eq`, `C0R7`,
    `tendsto_nu0R7_sub_gamma`.
  - `(4.21)–(4.23)` (`L653–671`): `C1R7`, `phi1R7`, `phi2R7`, `eta1R7`, `eta2R7`.
  - `(4.24)` (`L673–675`): `nu2R7`.
  - `(4.25)–(4.26)` (`L677–686`): `C2R7`, `tendsto_nu2R7_sub_gamma`.

## Formalization notes

* In `(4.22)` (`L661`) and `(4.23)` (`L663–670`), the display equations for the degree-4 and
  degree-10 polynomials are labeled `\eta_1(n) = ...` and `\eta_2(n) = ...`, whereas `(4.21)`
  (`L655–657`) defines `\eta_1(n) = C_0 / \Phi_1(4; n)` and `\eta_2(n) = C_1 / \Phi_2(10; n)` so
  the RHS polynomials of `(4.22)–(4.23)` are the denominators `\Phi_1(4; n)` and `\Phi_2(10; n)`.
  Witnessed by `erratum_rem7_phi_typo`, `tendsto_phi2R7_atTop`, `erratum_rem7_eta1_ne_phi1`, and
  `erratum_rem7_eta2_ne_phi2`.
-/

open Filter Topology

namespace Papers.arxiv_1409_0968

public section

/-! ### Initial Correction and Order-4 Rate -/

/-- Alternative initial-correction function `x ↦ -ln x + (1/2) ln(x^2 + x + 1/3)`. -/
noncomputable def eta0R7 (x : ℝ) : ℝ :=
  -Real.log x + (1 / 2 : ℝ) * Real.log (x ^ 2 + x + 1 / 3)

theorem eta0R7_def (x : ℝ) :
    eta0R7 x = -Real.log x + (1 / 2 : ℝ) * Real.log (x ^ 2 + x + 1 / 3) := (rfl)

/-- Initial-correction sequence `γ(n) - η₀(n)`. -/
noncomputable def nu0R7 (n : ℕ) : ℝ :=
  eulerSeq n - eta0R7 (n : ℝ)

theorem nu0R7_def (n : ℕ) : nu0R7 n = eulerSeq n - eta0R7 (n : ℝ) := (rfl)

/-- Simplified form of the initial-correction sequence as `H_n - (1/2) ln(n^2 + n + 1/3)`. -/
theorem nu0R7_eq {n : ℕ} (_hn : 1 ≤ n) :
    nu0R7 n = (harmonic n : ℝ) - (1 / 2 : ℝ) * Real.log ((n : ℝ) ^ 2 + n + 1 / 3) := by
  rw [nu0R7_def, eulerSeq_def, eta0R7_def]
  ring

/-- Leading asymptotic constant `-1 / 180` for the initial-correction sequence. -/
noncomputable def C0R7 : ℝ := -1 / 180

theorem C0R7_def : C0R7 = -1 / 180 := (rfl)

/-- Convergence of the initial-correction sequence to the Euler–Mascheroni constant `γ`. -/
theorem tendsto_nu0R7_atTop : Tendsto nu0R7 atTop (𝓝 Real.eulerMascheroniConstant) := by
  have heta0 : Tendsto (fun n : ℕ ↦ eta0R7 (n : ℝ)) atTop (𝓝 0) := by
    have harg : Tendsto (fun n : ℕ ↦ 1 + (n : ℝ)⁻¹ + (1 / 3 : ℝ) * (n : ℝ)⁻¹ ^ 2)
        atTop (𝓝 1) := by
      have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hsq : Tendsto (fun n : ℕ ↦ (1 / 3 : ℝ) * (n : ℝ)⁻¹ ^ 2) atTop (𝓝 0) := by
        simpa using (hinv.pow 2).const_mul (1 / 3 : ℝ)
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hinv).add hsq
    have hlog : Tendsto (fun n : ℕ ↦
        (1 / 2 : ℝ) * Real.log (1 + (n : ℝ)⁻¹ + (1 / 3 : ℝ) * (n : ℝ)⁻¹ ^ 2))
        atTop (𝓝 0) := by
      have hc := (Real.continuousAt_log one_ne_zero).tendsto.comp harg
      rw [Real.log_one] at hc
      simpa using hc.const_mul (1 / 2 : ℝ)
    refine hlog.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hdiv : ((n : ℝ) ^ 2 + (n : ℝ) + 1 / 3) / (n : ℝ) ^ 2 =
        1 + (n : ℝ)⁻¹ + (1 / 3 : ℝ) * (n : ℝ)⁻¹ ^ 2 := by
      field_simp [hn_pos.ne']
    rw [eta0R7_def, ← hdiv, Real.log_div (by positivity) (by positivity),
      Real.log_pow, Nat.cast_ofNat]
    ring
  simpa [sub_zero] using (tendsto_eulerSeq_atTop.sub heta0).congr fun n ↦ (nu0R7_def n).symm

/-! ### Logarithmic Expansion to Order 24 -/

private def polyPow (p : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | k + 1 => polyMul p (polyPow p k)

private lemma polyEval_polyPow (p : List ℤ) (k : ℕ) (x : ℝ) :
    polyEval (polyPow p k) x = polyEval p x ^ k := by
  induction k with
  | zero => simp [polyPow]
  | succ k ih => simp [polyPow, ih, pow_succ']

private lemma isBigO_inv_pow_of_le {a b : ℕ} (hab : a ≤ b) :
    (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ b) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ a) := by
  refine Asymptotics.isBigO_iff.mpr ⟨1, (eventually_ge_atTop 1).mono fun n hn ↦ ?_⟩
  have hnn : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hnn _),
    abs_of_nonneg (pow_nonneg hnn _), one_mul, ← Nat.add_sub_of_le hab, pow_add]
  exact mul_le_of_le_one_right (pow_nonneg hnn _)
    (pow_le_one₀ hnn (inv_le_one_of_one_le₀ (by exact_mod_cast hn)))

private def logR7L : ℤ := 5354228880

private def logR7Term (j : ℕ) : List ℤ :=
  polyScale ((-1 : ℤ) ^ j * (logR7L / ((j : ℤ) + 1)))
    (polyMul (polyPow [0, 6, 6] (j + 1)) (polyPow [3, 3, 1] (22 - j)))

private def logR7Prefix : ℕ → List ℤ
  | 0 => []
  | k + 1 => polyAdd (logR7Prefix k) (logR7Term k)

private def logR7Den : List ℤ := polyScale (2 * logR7L) (polyPow [3, 3, 1] 23)

private def negInv24Num : List ℤ :=
  [0, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1]

private def r7HalfLog24Num : List ℤ :=
  [0, 6586705440315, -6586705440315, 6586705440315, -6586705440315, 6440334208308,
    -5854849280280, 4356286666875, -1219760266725, -4635089013555, 14783494432707,
    -31467350719350, 57789530859060, -97905395722365, 157158043169985, -242056455537897,
    359919631296225, -517892197782960, 720861251029920, -967550002223805, 1243708862443047,
    -1510848321820695, 1688349874961295, -1626066258306490]

private def r7Log24Den : ℤ := 6586705440315

private def r7Log24Num : List ℤ :=
  [0, 0, 0, 0, 0, -146371232007, 731856160035, -2230418773440, 5366945173590, -11221794453870,
    21370199873022, -38054056159665, 64376236299375, -104492101162680, 163744748610300,
    -248643160978212, 366506336736540, -524478903223275, 727447956470235, -974136707664120,
    1250295567883362, -1517435027261010, 1694936580401610, -1632652963746805]

private lemma logR7_div_exact :
    ∀ j ∈ List.range 23, ((j : ℤ) + 1) * (logR7L / ((j : ℤ) + 1)) = logR7L := by
  decide

private lemma logR7Term_eval {j : ℕ} (hj : j < 23) {t : ℝ} (ht : 3 + 3 * t + t ^ 2 ≠ 0) :
    polyEval (logR7Term j) t / polyEval logR7Den t =
      (1 / 2 : ℝ) * ((-1 : ℝ) ^ j * ((6 * t + 6 * t ^ 2) / (3 + 3 * t + t ^ 2)) ^ (j + 1) /
        ((j : ℝ) + 1)) := by
  have hdiv' : ((logR7L / ((j : ℤ) + 1) : ℤ) : ℝ) = (logR7L : ℝ) / ((j : ℝ) + 1) := by
    have hdiv_r : (((j : ℝ) + 1) * ((logR7L / ((j : ℤ) + 1) : ℤ) : ℝ)) = (logR7L : ℝ) := by
      exact_mod_cast logR7_div_exact j (List.mem_range.mpr hj)
    exact (eq_div_iff (by positivity)).mpr (by linarith)
  set d : ℝ := 3 + 3 * t + t ^ 2
  have hd : d ≠ 0 := ht
  have hpow23 : d ^ 23 = d ^ (j + 1) * d ^ (22 - j) := by
    rw [← pow_add]
    congr 1
    omega
  simp only [logR7Term, logR7Den, polyEval_scale, polyEval_mul, polyEval_polyPow,
    show polyEval [0, 6, 6] t = 6 * t + 6 * t ^ 2 by simp; ring,
    show polyEval [3, 3, 1] t = d by simp [d]; ring]
  rw [Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    hdiv', hpow23, div_pow]
  have hL : (logR7L : ℝ) ≠ 0 := by norm_num [logR7L]
  have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hd, hL, hj1]

private lemma nu0R7_diff_series_isBigO :
    (fun n : ℕ ↦ (nu0R7 n - nu0R7 (n + 1)) -
      polyEval r7Log24Num (n : ℝ)⁻¹ / (r7Log24Den : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 24) := by
  let w : ℕ → ℝ := fun n ↦ (2 * (n : ℝ) + 2) / ((n : ℝ) ^ 2 + n + 1 / 3)
  have hw : w =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
    refine Asymptotics.isBigO_iff.mpr ⟨4, (eventually_ge_atTop 1).mono fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hden_pos : 0 < (n : ℝ) ^ 2 + n + 1 / 3 := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (div_pos (by positivity) hden_pos),
      abs_of_pos (inv_pos.mpr hn_pos), div_le_iff₀ hden_pos]
    have hmul : (n : ℝ) * ((2 * (n : ℝ) + 2) : ℝ) ≤
        (n : ℝ) * (4 * (n : ℝ)⁻¹ * ((n : ℝ) ^ 2 + n + 1 / 3)) := by
      rw [show (n : ℝ) * (4 * (n : ℝ)⁻¹ * ((n : ℝ) ^ 2 + n + 1 / 3)) =
          4 * ((n : ℝ) ^ 2 + n + 1 / 3) by field_simp [hn_pos.ne']]
      nlinarith
    exact le_of_mul_le_mul_left hmul hn_pos
  have hhalflog : (fun n : ℕ ↦ (1 / 2 : ℝ) * Real.log (1 + w n) -
      polyEval r7HalfLog24Num (n : ℝ)⁻¹ / (r7Log24Den : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 24) := by
    have htay := (isBigO_log_one_add_sub_taylor hw 23).const_mul_left (1 / 2 : ℝ)
    have hrat := isBigO_rat_sub_polyEval
      (by decide : checkSeriesRem (logR7Prefix 23) logR7Den r7HalfLog24Num r7Log24Den 24 = true)
    refine (htay.add hrat).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hw_eq : w n =
        (6 * (n : ℝ)⁻¹ + 6 * (n : ℝ)⁻¹ ^ 2) / (3 + 3 * (n : ℝ)⁻¹ + (n : ℝ)⁻¹ ^ 2) := by
      dsimp [w]
      field_simp [hn_pos.ne']
      ring
    have hpref : ∀ k ≤ 23, polyEval (logR7Prefix k) (n : ℝ)⁻¹ / polyEval logR7Den (n : ℝ)⁻¹ =
        (1 / 2 : ℝ) * ∑ j ∈ Finset.range k,
          (-1 : ℝ) ^ j * (w n) ^ (j + 1) / ((j : ℝ) + 1) := by
      intro k hk
      induction k with
      | zero => simp [logR7Prefix]
      | succ k ih =>
        rw [logR7Prefix, polyEval_add, add_div, ih (by omega), Finset.sum_range_succ, mul_add,
          logR7Term_eval (by omega) (by positivity), ← hw_eq]
    rw [hpref 23 le_rfl]
    ring
  have hneg : (fun n : ℕ ↦ -((n : ℝ) + 1)⁻¹ -
      polyEval negInv24Num (n : ℝ)⁻¹ / ((1 : ℤ) : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 24) := by
    have hchk : checkSeriesRem [0, -1] [1, 1] negInv24Num 1 24 = true := by decide
    refine (isBigO_rat_sub_polyEval hchk).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [polyEval_cons, polyEval_nil, Int.cast_zero, Int.cast_neg, Int.cast_one]
    field_simp [hn_ne]
    ring
  have hadd_id : polyAdd (polyScale r7Log24Den negInv24Num) r7HalfLog24Num = r7Log24Num := by
    decide
  refine (hneg.add hhalflog).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hstep : nu0R7 n - nu0R7 (n + 1) =
      -((n : ℝ) + 1)⁻¹ + (1 / 2 : ℝ) * Real.log (1 + w n) := by
    rw [nu0R7_eq hn, nu0R7_eq (by omega : 1 ≤ n + 1), harmonic_succ]
    push_cast
    have hden0 : (0 : ℝ) < (n : ℝ) ^ 2 + (n : ℝ) + 1 / 3 := by positivity
    have h1w : 1 + w n = (((n : ℝ) + 1) ^ 2 + ((n : ℝ) + 1) + 1 / 3) /
        ((n : ℝ) ^ 2 + (n : ℝ) + 1 / 3) := by
      dsimp [w]
      field_simp [hden0.ne']
      ring
    rw [h1w, Real.log_div (by positivity) hden0.ne']
    ring
  have hsum_poly : polyEval negInv24Num (n : ℝ)⁻¹ / ((1 : ℤ) : ℝ) +
      polyEval r7HalfLog24Num (n : ℝ)⁻¹ / (r7Log24Den : ℝ) =
      polyEval r7Log24Num (n : ℝ)⁻¹ / (r7Log24Den : ℝ) := by
    rw [← hadd_id, polyEval_add, polyEval_scale]
    have hden_ne : (r7Log24Den : ℝ) ≠ 0 := by norm_num [r7Log24Den]
    field_simp [hden_ne]
    ring
  rw [hstep, ← hsum_poly]
  ring

/-- Order-4 asymptotic convergence rate for the initial-correction sequence `ν₀(n) - γ`. -/
theorem tendsto_nu0R7_sub_gamma :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 4 * (nu0R7 n - Real.eulerMascheroniConstant))
      atTop (𝓝 (-1 / 180 : ℝ)) := by
  have htrunc : (fun n : ℕ ↦ polyEval r7Log24Num (n : ℝ)⁻¹ -
      polyEval [0, 0, 0, 0, 0, -146371232007] (n : ℝ)⁻¹) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 6) :=
    isBigO_polyEval_inv_sub (by decide :
      checkPolySubPrefix r7Log24Num [0, 0, 0, 0, 0, -146371232007] 6 = true)
  have hdiff : (fun n : ℕ ↦ (nu0R7 n - nu0R7 (n + 1)) - (-1 / 45 : ℝ) * (n : ℝ)⁻¹ ^ 5) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 6) := by
    refine ((nu0R7_diff_series_isBigO.trans (isBigO_inv_pow_of_le (by omega : 6 ≤ 24))).add
      (htrunc.const_mul_left (r7Log24Den : ℝ)⁻¹)).congr (fun n ↦ ?_) (fun _ ↦ rfl)
    simp only [polyEval_cons, polyEval_nil, r7Log24Den]
    norm_num
    ring
  simpa [show (-1 / 45 : ℝ) / ((5 : ℝ) - 1) = -1 / 180 by norm_num] using
    (tendsto_sub_limit_of_diff_isBigO (by norm_num : 2 ≤ 5) tendsto_nu0R7_atTop hdiff).2

/-! ### Higher-Order Corrections and Remark 7 Erratum -/

/-- Second-level rate constant `C₁ = 457528 / 123773265`. -/
noncomputable def C1R7 : ℝ := 457528 / 123773265

theorem C1R7_def : C1R7 = 457528 / 123773265 := (rfl)

/-- Degree-4 denominator polynomial `Φ₁(4; x)`. -/
noncomputable def phi1R7 (x : ℝ) : ℝ :=
  (x + 1 / 2) ^ 4 + (85 / 126 : ℝ) * (x + 1 / 2) ^ 2 - 18287 / 63504

theorem phi1R7_def (x : ℝ) :
    phi1R7 x = (x + 1 / 2) ^ 4 + (85 / 126 : ℝ) * (x + 1 / 2) ^ 2 - 18287 / 63504 := (rfl)

/-- Strict positivity of `Φ₁(4; x)` on `[1 / 2, ∞)`. -/
theorem phi1R7_pos_of_half_le {x : ℝ} (hx : 1 / 2 ≤ x) : 0 < phi1R7 x := by
  have ht : (1 : ℝ) ≤ x + 1 / 2 := by linarith
  have ht2 : (1 : ℝ) ≤ (x + 1 / 2) ^ 2 := by nlinarith
  have ht4 : (1 : ℝ) ≤ (x + 1 / 2) ^ 4 := by nlinarith
  rw [phi1R7_def]
  linarith

/-- Degree-10 denominator polynomial `Φ₂(10; x)`. -/
noncomputable def phi2R7 (x : ℝ) : ℝ :=
  (x + 1 / 2) ^ 10 +
    (28038237821 / 5995446912 : ℝ) * (x + 1 / 2) ^ 8 +
    (11612938185382451401 / 35945383674610335744 : ℝ) * (x + 1 / 2) ^ 6 +
    (163544744039006129564874642269 / 8307589279805355451415003136 : ℝ) * (x + 1 / 2) ^ 4 -
    (2762081970439756978947606523226093660107 /
      15021373006058621011789214048600457216 : ℝ) * (x + 1 / 2) ^ 2 +
    (2771007475606973680958970352585491511233080640189551 /
      1350897666047614749541649384438829437061829754880 : ℝ)

theorem phi2R7_def (x : ℝ) : phi2R7 x =
    (x + 1 / 2) ^ 10 +
      (28038237821 / 5995446912 : ℝ) * (x + 1 / 2) ^ 8 +
      (11612938185382451401 / 35945383674610335744 : ℝ) * (x + 1 / 2) ^ 6 +
      (163544744039006129564874642269 / 8307589279805355451415003136 : ℝ) * (x + 1 / 2) ^ 4 -
      (2762081970439756978947606523226093660107 /
        15021373006058621011789214048600457216 : ℝ) * (x + 1 / 2) ^ 2 +
      (2771007475606973680958970352585491511233080640189551 /
        1350897666047614749541649384438829437061829754880 : ℝ) := (rfl)

private lemma phi2R7_lower_pos (t : ℝ) :
    0 < (163544744039006129564874642269 / 8307589279805355451415003136 : ℝ) * t ^ 4 -
      (2762081970439756978947606523226093660107 /
        15021373006058621011789214048600457216 : ℝ) * t ^ 2 +
      (2771007475606973680958970352585491511233080640189551 /
        1350897666047614749541649384438829437061829754880 : ℝ) := by
  let a : ℝ := 163544744039006129564874642269 / 8307589279805355451415003136
  let b : ℝ := 2762081970439756978947606523226093660107 / 15021373006058621011789214048600457216
  let c : ℝ := 2771007475606973680958970352585491511233080640189551 /
    1350897666047614749541649384438829437061829754880
  have ha : 0 < a := by norm_num [a]
  have hdisc : 0 < 4 * a * c - b ^ 2 := by norm_num [a, b, c]
  have hsq : 0 ≤ (2 * a * t ^ 2 - b) ^ 2 := sq_nonneg _
  have hid : 4 * a * (a * t ^ 4 - b * t ^ 2 + c) =
      (2 * a * t ^ 2 - b) ^ 2 + (4 * a * c - b ^ 2) := by ring
  have hpos : 0 < 4 * a * (a * t ^ 4 - b * t ^ 2 + c) := by
    rw [hid]
    linarith
  exact pos_of_mul_pos_right hpos (by positivity)

/-- Global strict positivity of `Φ₂(10; x)` on `ℝ`. -/
theorem phi2R7_pos (x : ℝ) : 0 < phi2R7 x := by
  have hlo := phi2R7_lower_pos (x + 1 / 2)
  have hhi : 0 ≤ (x + 1 / 2) ^ 10 +
      (28038237821 / 5995446912 : ℝ) * (x + 1 / 2) ^ 8 +
      (11612938185382451401 / 35945383674610335744 : ℝ) * (x + 1 / 2) ^ 6 := by
    have h2 : 0 ≤ (x + 1 / 2) ^ 2 := sq_nonneg _
    have h6 : 0 ≤ (x + 1 / 2) ^ 6 := by
      rw [show (x + 1 / 2) ^ 6 = ((x + 1 / 2) ^ 2) ^ 3 by ring]
      positivity
    have h8 : 0 ≤ (x + 1 / 2) ^ 8 := by
      rw [show (x + 1 / 2) ^ 8 = ((x + 1 / 2) ^ 2) ^ 4 by ring]
      positivity
    have h10 : 0 ≤ (x + 1 / 2) ^ 10 := by
      rw [show (x + 1 / 2) ^ 10 = ((x + 1 / 2) ^ 2) ^ 5 by ring]
      positivity
    positivity
  rw [phi2R7_def]
  linarith

/-- First rational correction `C₀ / Φ₁(4; x)`. -/
noncomputable def eta1R7 (x : ℝ) : ℝ := C0R7 / phi1R7 x

theorem eta1R7_def (x : ℝ) : eta1R7 x = C0R7 / phi1R7 x := (rfl)

/-- Second rational correction `C₁ / Φ₂(10; x)`. -/
noncomputable def eta2R7 (x : ℝ) : ℝ := C1R7 / phi2R7 x

theorem eta2R7_def (x : ℝ) : eta2R7 x = C1R7 / phi2R7 x := (rfl)

/-- Two-step corrected remainder sequence `γ(n) - η₀(n) - η₁(n) - η₂(n)`. -/
noncomputable def nu2R7 (n : ℕ) : ℝ :=
  eulerSeq n - eta0R7 (n : ℝ) - eta1R7 (n : ℝ) - eta2R7 (n : ℝ)

theorem nu2R7_def (n : ℕ) :
    nu2R7 n = eulerSeq n - eta0R7 (n : ℝ) - eta1R7 (n : ℝ) - eta2R7 (n : ℝ) := (rfl)

theorem nu2R7_eq_nu0R7_sub (n : ℕ) :
    nu2R7 n = nu0R7 n - eta1R7 (n : ℝ) - eta2R7 (n : ℝ) := by
  rw [nu2R7_def, nu0R7_def]

/-- Divergence of the degree-4 polynomial denominator to `+∞`, confirming that the printed
left-hand label in the display defining it denotes the denominator rather than the vanishing
rational correction. -/
theorem erratum_rem7_phi_typo : Tendsto phi1R7 atTop atTop := by
  have h4 : Tendsto (fun x : ℝ ↦ (x + 1 / 2) ^ 4 + (-18287 / 63504 : ℝ)) atTop atTop :=
    ((tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp
      (tendsto_id.atTop_add tendsto_const_nhds)).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono (fun x ↦ ?_) h4
  rw [phi1R7_def]
  have hsq : 0 ≤ (85 / 126 : ℝ) * (x + 1 / 2) ^ 2 := by positivity
  linarith

/-- Divergence of the degree-10 polynomial denominator to `+∞`. -/
theorem tendsto_phi2R7_atTop : Tendsto phi2R7 atTop atTop := by
  have h10 : Tendsto (fun x : ℝ ↦ (x + 1 / 2) ^ 10) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 10 ≠ 0)).comp (tendsto_id.atTop_add tendsto_const_nhds)
  refine tendsto_atTop_mono (fun x ↦ ?_) h10
  have hlo := phi2R7_lower_pos (x + 1 / 2)
  have h6 : 0 ≤ (x + 1 / 2) ^ 6 := by
    rw [show (x + 1 / 2) ^ 6 = ((x + 1 / 2) ^ 2) ^ 3 by ring]
    exact pow_nonneg (sq_nonneg _) 3
  have h8 : 0 ≤ (x + 1 / 2) ^ 8 := by
    rw [show (x + 1 / 2) ^ 8 = ((x + 1 / 2) ^ 2) ^ 4 by ring]
    exact pow_nonneg (sq_nonneg _) 4
  rw [phi2R7_def]
  linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 28038237821 / 5995446912) h8,
    mul_nonneg (by norm_num : (0 : ℝ) ≤ 11612938185382451401 / 35945383674610335744) h6]

/-- Disproof of literal equality between the rational correction and its degree-4 denominator. -/
theorem erratum_rem7_eta1_ne_phi1 : ¬ (∀ x : ℝ, eta1R7 x = phi1R7 x) := by
  intro h
  have h1 := h (1 / 2)
  have hp : 0 < phi1R7 (1 / 2) := phi1R7_pos_of_half_le le_rfl
  rw [eta1R7_def, C0R7_def] at h1
  have hneg : (-1 / 180 : ℝ) / phi1R7 (1 / 2) < 0 := div_neg_of_neg_of_pos (by norm_num) hp
  linarith

/-- Disproof of literal equality between the rational correction and its degree-10 denominator. -/
theorem erratum_rem7_eta2_ne_phi2 : ¬ (∀ x : ℝ, eta2R7 x = phi2R7 x) := by
  intro h
  have h1 := h (1 / 2)
  have hp : 10 < phi2R7 (1 / 2) := by rw [phi2R7_def]; norm_num
  rw [eta2R7_def, C1R7_def] at h1
  have hlt : (457528 / 123773265 : ℝ) / phi2R7 (1 / 2) < 1 :=
    (div_lt_one (by linarith)).mpr (by linarith)
  linarith

/-! ### Order-22 Convergence Rate for the Two-Step Sequence -/

/-- Order-22 convergence-rate constant `C₂` for the two-step corrected sequence. -/
noncomputable def C2R7 : ℝ :=
  1864841554154123790589398711158437373230857062719102654146029 /
    18653565767176841210967548892254397636853629986414159462400

theorem C2R7_def : C2R7 =
    1864841554154123790589398711158437373230857062719102654146029 /
      18653565767176841210967548892254397636853629986414159462400 := (rfl)

private def r7E1Num : List ℤ := [0, 0, 0, 0, -1764]
private def r7E1Den0 : List ℤ := [317520, 635040, 690480, 372960, -18040]
private def r7E1Den1 : List ℤ := [317520, 1905120, 4500720, 4929120, 1997960]
private def r7E1SerDen : ℤ := 45025384771739010240

private def r7E1Ser0 : List ℤ :=
  [0, 0, 0, 0, -250141026509661168, 500282053019322336, -456606635692238640,
    119114774528410080, 152863960644792936, 0, -498273297940351584, 823759646304016800,
    -555287582442103812, -95501779497765144, 402633446700978108, 101456303481857016,
    -997852725960502986, 1296717763548969216, -519796969989408720, -602407373280978384,
    755344765359940833, 483536059745988942, -1931590061623078859, 1890224746463457958]

private def r7E1Ser1 : List ℤ :=
  [0, 0, 0, 0, -250141026509661168, 1500846159057967008, -5459427165885462000,
    15365805914164900320, -36534486594105511704, 76709914796296091520, -146580632779582473696,
    262617946508959665120, -458926206458134129092, 823853103791267862648, -1592510079971389072788,
    3349057862904808205592, -7422744255961509711306, 16602716585796909680448,
    -36371285424741856554000, 77046479640753478731792, -157760940476475511064127,
    314612490094658022023946, -618668737110939708136631, 1216749434631926664811926]

private def r7E2Num : List ℤ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1153520351896518539287425248571855499902064787456]

private def r7E2Den0 : List ℤ :=
  [312057360856999007144121007805369599961282673377280,
    1560286804284995035720605039026847999806413366886400,
    4970009161231649599513994159583469864767728532848640,
    10518315819216628183732346404172791460232433930076160,
    14412116741591829511601417641619538920616087099801600,
    12975449435514269041767581674166608250221678685061120,
    13929937621268910917539162397662773578610023302840320,
    15384921030530116241712216065195760777508928315228160,
    -47377438275454589681763826125019882332216735120816000,
    -54192290480051209148897880100910738856031067809200000,
    626149231628008095311091997105652979595964045101833801]

private def r7E2Den1 : List ℤ :=
  [312057360856999007144121007805369599961282673377280,
    4680860412854985107161815117080543999419240100659200,
    33055171638361560242484884862066733861283169136803840,
    143895597366169527123080602022451430366759064206049280,
    423796721330503790084915913856549083331347607757783040,
    873887887393459939843653763832522762031643429573754880,
    1273158814001394323198071697266189954248313353714155520,
    1304074042266918868422814176527525313520708179389153280,
    858550990933629514892503215534677144653094395950794880,
    234828733044332465636479213191010775038946668939401600,
    598642596846997694019161735268955518859440818077937481]

private def r7E2SerDen : ℤ :=
  344953049526710443995141016915759637278255638646919354964875673600

private def r7E2Ser0 : List ℤ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    1275119298532334717196067173209284535918526071351900740748574720,
    -6375596492661673585980335866046422679592630356759503703742873600,
    11569682162476543039045553807732018870378641146113522666192240640,
    713468444419151211510371680118536253247087047673404744018165760,
    -31825150530251879929471491192455039537443809075840982958022328320,
    -777287333738475853817405531694826487881589596035198159673098240,
    160547028708700185572183475665901877428149044405857072028644802560,
    -9932999432577696942573107639942699394909094411820685718286499840,
    -1049489511652238365417408514059483052823128146545912596224435814400,
    4615685729970095704413330293308863825389974177993640414187356160,
    9120363980081057420663254851188637673241652782553871554171189067776,
    -3704515557415109976217774432705095218270235813925331741316218880,
    -131561517617941128646174812033899342238281006987762501181321059340121,
    379329107650239214441847567065187119311692335087413181737647842601171]

private def r7E2Ser1 : List ℤ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    1275119298532334717196067173209284535918526071351900740748574720,
    -19126789477985020757941007598139268038777891070278511111228620800,
    151832805001033361930612942860753317821416508994822604148535459840,
    -839438331698083459714873219277772184946485945949234274662004817920,
    3596465863717327479752010960503016790605116491751086612238429061120,
    -12636424783425600426199196974638449085917120900344072345960946073600,
    37826441899225438416110164624183693295243085441601693944442005749760,
    -99730876247178621038907202965494620129812479726612927666396143288320,
    239500658953376770898460532601398184625371743968575459164166710886400,
    -539259695499043116572374646714392590745872131691365116446607335751680,
    1152300924699515547475193530782993996210972476256417000347372561104896,
    -2330871402891807514398553103105350167047817488451075339955387540439040,
    4519465726510084396038496235875786843857657638413465734546699437371559,
    -8098349703519958135553709904766486402356085251701030372646624870040967]

private lemma etaR7_isBigO (eta phi : ℕ → ℝ) (C : ℝ) (pNum den ser : List ℤ) (serDen : ℤ)
    (hchk : checkSeriesRem pNum den ser serDen 24 = true) (heta : ∀ n, eta n = C / phi n)
    (hden : ∀ n : ℕ, 1 ≤ n → polyEval den (n : ℝ)⁻¹ ≠ 0)
    (hphi : ∀ n : ℕ, 1 ≤ n → phi n ≠ 0)
    (hnum : ∀ n : ℕ, 1 ≤ n →
      polyEval pNum (n : ℝ)⁻¹ * phi n = C * polyEval den (n : ℝ)⁻¹) :
    (fun n : ℕ ↦ eta n - polyEval ser (n : ℝ)⁻¹ / (serDen : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 24) := by
  refine (isBigO_rat_sub_polyEval hchk).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_ge_atTop 1] with n hn
  congr 1
  rw [heta, div_eq_div_iff (hden n hn) (hphi n hn)]
  exact hnum n hn

private lemma eta1R7_zero_isBigO :
    (fun n : ℕ ↦ eta1R7 (n : ℝ) -
      polyEval r7E1Ser0 (n : ℝ)⁻¹ / (r7E1SerDen : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 24) := by
  have hden_eq : ∀ n : ℕ, (n : ℝ) ≠ 0 →
      polyEval r7E1Den0 (n : ℝ)⁻¹ = 317520 * (n : ℝ)⁻¹ ^ 4 * phi1R7 (n : ℝ) := fun n hn ↦ by
    simp only [r7E1Den0, phi1R7_def, polyEval_cons, polyEval_nil]
    field_simp [hn]
    ring
  refine etaR7_isBigO (fun n ↦ eta1R7 (n : ℝ)) (fun n ↦ phi1R7 (n : ℝ)) C0R7
    r7E1Num r7E1Den0 r7E1Ser0 r7E1SerDen (by decide) (fun _ ↦ eta1R7_def _)
    (fun n hn ↦ ?_)
    (fun n hn ↦ (phi1R7_pos_of_half_le (le_trans (by norm_num)
      (by exact_mod_cast hn : (1 : ℝ) ≤ n))).ne')
    (fun n hn ↦ ?_)
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hden_eq n hn_ne]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 (inv_ne_zero hn_ne)))
      (phi1R7_pos_of_half_le (le_trans (by norm_num) (by exact_mod_cast hn : (1 : ℝ) ≤ n))).ne'
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hden_eq n hn_ne, C0R7_def]
    simp only [r7E1Num, polyEval_cons, polyEval_nil]
    ring

private lemma eta1R7_succ_isBigO :
    (fun n : ℕ ↦ eta1R7 (((n + 1 : ℕ) : ℝ)) -
      polyEval r7E1Ser1 (n : ℝ)⁻¹ / (r7E1SerDen : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 24) :=
  etaR7_isBigO (fun n ↦ eta1R7 (((n + 1 : ℕ) : ℝ))) (fun n ↦ phi1R7 (((n + 1 : ℕ) : ℝ)))
    C0R7 r7E1Num r7E1Den1 r7E1Ser1 r7E1SerDen (by decide) (fun _ ↦ eta1R7_def _)
    (fun n _ ↦ (polyEval_pos_of_polyStrictPosAtNonneg (by decide : polyStrictPosAtNonneg
      r7E1Den1 = true) (inv_nonneg.mpr n.cast_nonneg)).ne')
    (fun n _ ↦ (phi1R7_pos_of_half_le (by push_cast; linarith)).ne') fun n hn ↦ by
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [C0R7_def, phi1R7_def, r7E1Num, r7E1Den1, polyEval_cons, polyEval_nil]
      push_cast
      field_simp [hn_ne]
      ring

private lemma eta2R7_zero_isBigO :
    (fun n : ℕ ↦ eta2R7 (n : ℝ) -
      polyEval r7E2Ser0 (n : ℝ)⁻¹ / (r7E2SerDen : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 24) := by
  have hden_eq : ∀ n : ℕ, (n : ℝ) ≠ 0 →
      polyEval r7E2Den0 (n : ℝ)⁻¹ =
        312057360856999007144121007805369599961282673377280 * (n : ℝ)⁻¹ ^ 10 *
          phi2R7 (n : ℝ) := fun n hn ↦ by
    simp only [r7E2Den0, phi2R7_def, polyEval_cons, polyEval_nil]
    field_simp [hn]
    ring
  refine etaR7_isBigO (fun n ↦ eta2R7 (n : ℝ)) (fun n ↦ phi2R7 (n : ℝ)) C1R7
    r7E2Num r7E2Den0 r7E2Ser0 r7E2SerDen (by decide) (fun _ ↦ eta2R7_def _)
    (fun n hn ↦ ?_) (fun n _ ↦ (phi2R7_pos _).ne') (fun n hn ↦ ?_)
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hden_eq n hn_ne]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 10 (inv_ne_zero hn_ne)))
      (phi2R7_pos _).ne'
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hden_eq n hn_ne, C1R7_def]
    simp only [r7E2Num, polyEval_cons, polyEval_nil]
    ring

private lemma eta2R7_succ_isBigO :
    (fun n : ℕ ↦ eta2R7 (((n + 1 : ℕ) : ℝ)) -
      polyEval r7E2Ser1 (n : ℝ)⁻¹ / (r7E2SerDen : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 24) :=
  etaR7_isBigO (fun n ↦ eta2R7 (((n + 1 : ℕ) : ℝ))) (fun n ↦ phi2R7 (((n + 1 : ℕ) : ℝ)))
    C1R7 r7E2Num r7E2Den1 r7E2Ser1 r7E2SerDen (by decide) (fun _ ↦ eta2R7_def _)
    (fun n _ ↦ (polyEval_pos_of_polyStrictPosAtNonneg (by decide : polyStrictPosAtNonneg
      r7E2Den1 = true) (inv_nonneg.mpr n.cast_nonneg)).ne')
    (fun n _ ↦ (phi2R7_pos _).ne') fun n hn ↦ by
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [C1R7_def, phi2R7_def, r7E2Num, r7E2Den1, polyEval_cons, polyEval_nil]
      push_cast
      field_simp [hn_ne]
      ring

private def nu2LcmDen : ℤ :=
  7933920139114340211888243389062471657399879688879145164192140492800

private def nu2CombNum : List ℤ :=
  polySub
    (polySub
      (polyScale 1204535440518334693911098590205132294709882003778437120 r7Log24Num)
      (polyScale 176209935336170794703214360441869559256548638720
        (polySub r7E1Ser0 r7E1Ser1)))
    (polyScale 23 (polySub r7E2Ser0 r7E2Ser1))

private def nu2LeadTarget : List ℤ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    17449805106618964237022217156735502484300192371519615371060776586270186]

/-- Convergence of the two-step corrected sequence to the Euler–Mascheroni constant `γ`. -/
theorem tendsto_nu2R7_atTop : Tendsto nu2R7 atTop (𝓝 Real.eulerMascheroniConstant) := by
  have heta1 : Tendsto (fun n : ℕ ↦ eta1R7 (n : ℝ)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ polyEval r7E1Ser0 (n : ℝ)⁻¹ / (r7E1SerDen : ℝ))
        atTop (𝓝 0) := by
      simpa [r7E1Ser0] using (tendsto_polyEval_inv 0 r7E1Ser0.tail).div_const (r7E1SerDen : ℝ)
    simpa using (eta1R7_zero_isBigO.trans_tendsto (tendsto_inv_pow_atTop_zero (by omega))).add h0
  have heta2 : Tendsto (fun n : ℕ ↦ eta2R7 (n : ℝ)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ polyEval r7E2Ser0 (n : ℝ)⁻¹ / (r7E2SerDen : ℝ))
        atTop (𝓝 0) := by
      simpa [r7E2Ser0] using (tendsto_polyEval_inv 0 r7E2Ser0.tail).div_const (r7E2SerDen : ℝ)
    simpa using (eta2R7_zero_isBigO.trans_tendsto (tendsto_inv_pow_atTop_zero (by omega))).add h0
  simpa [sub_zero] using ((tendsto_nu0R7_atTop.sub heta1).sub heta2).congr fun n ↦
    (nu2R7_eq_nu0R7_sub n).symm

/-- Order-22 asymptotic convergence rate for the two-step corrected sequence `ν₂(n) - γ`. -/
theorem tendsto_nu2R7_sub_gamma :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 22 * (nu2R7 n - Real.eulerMascheroniConstant))
      atTop (𝓝 C2R7) := by
  have hcomb := (nu0R7_diff_series_isBigO.sub (eta1R7_zero_isBigO.sub eta1R7_succ_isBigO)).sub
    (eta2R7_zero_isBigO.sub eta2R7_succ_isBigO)
  have hpoly : (fun n : ℕ ↦ polyEval nu2CombNum (n : ℝ)⁻¹ -
      polyEval nu2LeadTarget (n : ℝ)⁻¹) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 24) :=
    isBigO_polyEval_inv_sub (by decide : checkPolySubPrefix nu2CombNum nu2LeadTarget 24 = true)
  have hdiff : (fun n : ℕ ↦ (nu2R7 n - nu2R7 (n + 1)) - (22 * C2R7) * (n : ℝ)⁻¹ ^ 23) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 24) := by
    refine (hcomb.add (hpoly.const_mul_left (nu2LcmDen : ℝ)⁻¹)).congr (fun n ↦ ?_)
      (fun _ ↦ rfl)
    have hstep : nu2R7 n - nu2R7 (n + 1) = (nu0R7 n - nu0R7 (n + 1)) -
        (eta1R7 (n : ℝ) - eta1R7 (((n + 1 : ℕ) : ℝ))) -
        (eta2R7 (n : ℝ) - eta2R7 (((n + 1 : ℕ) : ℝ))) := by
      rw [nu2R7_eq_nu0R7_sub, nu2R7_eq_nu0R7_sub]
      ring
    have hden : (r7Log24Den : ℝ) = (nu2LcmDen : ℝ) /
        1204535440518334693911098590205132294709882003778437120 ∧
        (r7E1SerDen : ℝ) = (nu2LcmDen : ℝ) /
        176209935336170794703214360441869559256548638720 ∧
        (r7E2SerDen : ℝ) = (nu2LcmDen : ℝ) / 23 := by
      simp only [r7Log24Den, r7E1SerDen, r7E2SerDen, nu2LcmDen]
      norm_num
    have hlead : (nu2LcmDen : ℝ)⁻¹ * polyEval nu2LeadTarget (n : ℝ)⁻¹ =
        (22 * C2R7) * (n : ℝ)⁻¹ ^ 23 := by
      simp only [nu2LeadTarget, nu2LcmDen, C2R7_def, polyEval_cons, polyEval_nil]
      norm_num
      ring
    rw [hstep, ← hlead]
    simp only [nu2CombNum, polyEval_sub, polyEval_scale, hden.1, hden.2.1, hden.2.2]
    push_cast
    ring
  simpa [show (22 * C2R7) / ((23 : ℝ) - 1) = C2R7 by ring] using
    (tendsto_sub_limit_of_diff_isBigO (by norm_num : 2 ≤ 23) tendsto_nu2R7_atTop hdiff).2

end

end Papers.arxiv_1409_0968
