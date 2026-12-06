module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali S. Janfada and Sajad Salami,
"On $\theta$-congruent numbers on real quadratic number fields", arXiv:1412.3258 (v1),
https://arxiv.org/abs/1412.3258. Original paper copyright (c) 2014 the author(s), licensed
under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import Papers.arxiv_1412_3258.Defs
public import Papers.arxiv_1412_3258.FujiwaraTorsion
public import Papers.arxiv_1412_3258.QuadraticTwist
public import Papers.arxiv_1412_3258.ThetaTwoTorsion
public import Papers.arxiv_1412_3258.TriangleClassification
public import Papers.arxiv_1412_3258.TwoDivisibility

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Torsion Subgroup Classification of `E_{n,θ}` over Real Quadratic Fields `ℚ(√m)`

This module formalizes Proposition 3.1 (`\label{p1}`) of `arXiv:1412.3258v1`, classifying the
torsion subgroup `T_{n,θ}(ℚ(√m))` of the `θ`-congruent elliptic curve `E_{n,θ}` over a real
quadratic field `ℚ(√m)` (`m > 1` squarefree, `gcd(m, n) = 1`, `mn ∉ {2, 3, 6}`), together with
intended-domain inhabitation witnesses for Cases (1) and (2) and counterexamples documenting the
two statement discrepancies in the printed proposition.

## Main declarations

* `thetaFourTorsionCase1Add`, `thetaFourTorsionCase1Sub`,
  `thetaFourTorsionCase2Add`, `thetaFourTorsionCase2Sub`: explicit `4`-torsion points over
  `ℚ(√m)` when `m = sqf(2r(r - s))` and `n = sqf(2r)` or `n = sqf(r - s)`.
* `torsion_thetaCongruentCurve_ratSqrtSubfield_case1`,
  `torsion_thetaCongruentCurve_ratSqrtSubfield_case2`,
  `torsion_thetaCongruentCurve_ratSqrtSubfield_case3`,
  `two_nsmul_eq_zero_of_torsion_thetaCongruentCurve_ratSqrtSubfield`: explicit elementwise and
  group-isomorphism descriptions of `T_{n,θ}(ℚ(√m))` in all three cases under the condition that
  `T_{n,θ}(ℚ)` is `2`-torsion (stated on line 312 of the proof and automatic when
  `n ∉ {1, 2, 3, 6}`).
* `torsion_thetaCongruentCurve_ratSqrtSubfield_of_not_mem`,
  `two_nsmul_eq_zero_of_torsion_thetaCongruentCurve_ratSqrtSubfield_of_not_mem`: direct
  specialization for squarefree `n ∉ {1, 2, 3, 6}`.
* `nonvacuity_prop31_case1`, `nonvacuity_prop31_case2`,
  `exists_counterexample_prop31_case1_printed_xcoord`,
  `exists_counterexample_prop31_without_rational_two_torsion`: Case (1) and Case (2) inhabitation
  witnesses and counterexamples to the printed `(nh)^2 ± nd√m` abscissa and to omitting the
  rational `2`-torsion condition.

## Source correspondence

`main.tex` (`arXiv:1412.3258v1`):

* Section 3, `\label{p1}` (lines 283–322): `thetaFourTorsionCase1Add`,
  `thetaFourTorsionCase1Sub`, `thetaFourTorsionCase2Add`, `thetaFourTorsionCase2Sub`,
  `torsion_thetaCongruentCurve_ratSqrtSubfield_case1`,
  `torsion_thetaCongruentCurve_ratSqrtSubfield_case2`,
  `torsion_thetaCongruentCurve_ratSqrtSubfield_case3`,
  `two_nsmul_eq_zero_of_torsion_thetaCongruentCurve_ratSqrtSubfield`,
  `torsion_thetaCongruentCurve_ratSqrtSubfield_of_not_mem`.

## Formalization notes

1. **Printed `(nh)^2 ± nd√m` abscissa in `\label{p1}`(1) (lines 293–294)**:
   halving `((r - s)n, 0)` yields abscissa `x = (r - s)n ± nd√m = d^2 m / h^2 ± nd√m` rather than
   `(nh)^2 ± nd√m` (since `2rn = (nh)^2` whereas `(r - s)n = d^2 m / h^2`). Refuted at
   `(r, s, n, m) = (8, 3, 1, 5)` (`exists_counterexample_prop31_case1_printed_xcoord`).
2. **Unstated rational `2`-torsion hypothesis in `\label{p1}` (lines 287–303 vs. line 312)**:
   the proof assumes `T_{n,θ}(ℚ) ≅ ZMod 2 × ZMod 2` on line 312, which can fail when
   `n ∈ {1, 2, 3, 6}` even if `mn ∉ {2, 3, 6}` and `m ≠ sqf(2r(r - s))`. Refuted at
   `(r, s, n, m) = (2, 1, 1, 5)` via `(3, 6) ∈ T_{1,π/3}(ℚ(√5)) \ E_{1,π/3}[2](ℚ(√5))`
   (`exists_counterexample_prop31_without_rational_two_torsion`). Stating `T_{n,θ}(ℚ) ⊆ E[2]`
   directly (rather than narrowing to `n ∉ {1, 2, 3, 6}`) preserves non-vacuity of Cases (1) and
   (2), where `gcd(m, n) = 1` forces `n ∈ {1, 2}`.
-/

public section

namespace Papers.arxiv_1412_3258

open PaperLib.Nat

open PaperLib.WeierstrassCurve WeierstrassCurve WeierstrassCurve.Affine

/-! ### Explicit `4`-torsion points and complete classification of `T_{n,θ}(ℚ(√m))` -/

section QuadraticTorsionClassification

private lemma case1_roots_sq {r s : ℤ} {n m : ℕ} (hrs : IsRationalCosinePair r s)
    (hm_eq : m = sqfreeCore (2 * r * (r - s)).toNat)
    (hn_eq : n = sqfreeCore (2 * r).toNat) :
    let h := sqfreeRoot (2 * r).toNat
    let d := sqfreeRoot (2 * r * (r - s)).toNat
    let K := Real.ratSqrtSubfield m
    let u : K := (n : K) * (h : K)
    let v : K := (d : K) / (h : K) * ratSqrtGen m
    0 < h ∧
      u ^ 2 = (((r : K) - (s : K)) * (n : K)) - (-((r : K) + (s : K)) * (n : K)) ∧
      v ^ 2 = (((r : K) - (s : K)) * (n : K)) - 0 ∧
      u * v = (n : K) * (d : K) * ratSqrtGen m ∧
      u * v * (u + v) =
        (d : K) ^ 2 * (m : K) * (n : K) / (h : K) +
          (n : K) ^ 2 * (h : K) * (d : K) * ratSqrtGen m ∧
      u * v * (u - v) =
        -((d : K) ^ 2 * (m : K) * (n : K) / (h : K) -
          (n : K) ^ 2 * (h : K) * (d : K) * ratSqrtGen m) := by
  set A := (2 * r).toNat
  have hA_pos : 0 < A := by have := hrs.r_pos; omega
  dsimp only
  set h := (sqfreeRoot A)
  set d := sqfreeRoot (2 * r * (r - s)).toNat
  set K := Real.ratSqrtSubfield m
  have hh_pos : 0 < h := sqfreeRoot_pos hA_pos
  have hhK : (h : K) ≠ 0 := Nat.cast_ne_zero.mpr hh_pos.ne'
  have h2r_eq : 2 * (r : K) = (h : K) ^ 2 * (n : K) := by
    have hfac := sqfreeRoot_sq_mul_sqfreeCore A
    rw [← hn_eq] at hfac
    have hZ : (2 * r : ℤ) = ((h ^ 2 * n : ℕ) : ℤ) :=
      (Int.toNat_of_nonneg (by have := hrs.r_pos; omega)).symm.trans (congrArg Int.ofNat hfac.symm)
    exact_mod_cast hZ
  have hprod_eq : 2 * (r : K) * ((r : K) - (s : K)) = (d : K) ^ 2 * (m : K) := by
    have hfac := sqfreeRoot_sq_mul_sqfreeCore (2 * r * (r - s)).toNat
    rw [← hm_eq] at hfac
    have hZ : (2 * r * (r - s) : ℤ) = ((d ^ 2 * m : ℕ) : ℤ) :=
      (Int.toNat_of_nonneg (by have := hrs.r_pos; have := hrs.r_sub_s_pos; positivity)).symm.trans
        (congrArg Int.ofNat hfac.symm)
    exact_mod_cast hZ
  have hrs_mul_h2 : (h : K) ^ 2 * (((r : K) - (s : K)) * (n : K)) = (d : K) ^ 2 * (m : K) := by
    linear_combination hprod_eq - ((r : K) - (s : K)) * h2r_eq
  refine ⟨hh_pos, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination -(n : K) * h2r_eq
  · rw [mul_pow, div_pow, ratSqrtGen_sq, sub_zero, div_mul_eq_mul_div,
      div_eq_iff (pow_ne_zero 2 hhK)]
    linear_combination -hrs_mul_h2
  · field_simp
  · calc (n : K) * (h : K) * ((d : K) / (h : K) * ratSqrtGen m) *
          ((n : K) * (h : K) + (d : K) / (h : K) * ratSqrtGen m)
      _ = (d : K) ^ 2 * (ratSqrtGen m) ^ 2 * (n : K) * ((h : K) / (h : K)) / (h : K) +
          (n : K) ^ 2 * (h : K) * (d : K) * ((h : K) / (h : K)) * ratSqrtGen m := by ring
      _ = (d : K) ^ 2 * (m : K) * (n : K) / (h : K) +
          (n : K) ^ 2 * (h : K) * (d : K) * ratSqrtGen m := by
        rw [div_self hhK, ratSqrtGen_sq]; ring
  · calc (n : K) * (h : K) * ((d : K) / (h : K) * ratSqrtGen m) *
          ((n : K) * (h : K) - (d : K) / (h : K) * ratSqrtGen m)
      _ = -((d : K) ^ 2 * (ratSqrtGen m) ^ 2 * (n : K) * ((h : K) / (h : K)) / (h : K) -
          (n : K) ^ 2 * (h : K) * (d : K) * ((h : K) / (h : K)) * ratSqrtGen m) := by ring
      _ = -((d : K) ^ 2 * (m : K) * (n : K) / (h : K) -
          (n : K) ^ 2 * (h : K) * (d : K) * ratSqrtGen m) := by
        rw [div_self hhK, ratSqrtGen_sq]; ring

private lemma case2_roots_sq {r s : ℤ} {n m : ℕ} (hrs : IsRationalCosinePair r s)
    (hm_eq : m = sqfreeCore (2 * r * (r - s)).toNat)
    (hn_eq : n = sqfreeCore (r - s).toNat) :
    let k := sqfreeRoot (r - s).toNat
    let d := sqfreeRoot (2 * r * (r - s)).toNat
    let K := Real.ratSqrtSubfield m
    let u : K := (d : K) / (k : K) * ratSqrtGen m
    let v : K := (n : K) * (k : K)
    0 < k ∧
      ((r : K) - (s : K)) * (n : K) = ((n : K) * (k : K)) ^ 2 ∧
      u ^ 2 = (((r : K) - (s : K)) * (n : K)) - (-((r : K) + (s : K)) * (n : K)) ∧
      v ^ 2 = (((r : K) - (s : K)) * (n : K)) - 0 ∧
      u * v = (n : K) * (d : K) * ratSqrtGen m ∧
      u * v * (u + v) =
        (d : K) ^ 2 * (m : K) * (n : K) / (k : K) +
          (n : K) ^ 2 * (k : K) * (d : K) * ratSqrtGen m ∧
      u * v * (u - v) =
        (d : K) ^ 2 * (m : K) * (n : K) / (k : K) -
          (n : K) ^ 2 * (k : K) * (d : K) * ratSqrtGen m := by
  set B := (r - s).toNat
  have hB_pos : 0 < B := by have := hrs.r_sub_s_pos; omega
  dsimp only
  set k := (sqfreeRoot B)
  set d := sqfreeRoot (2 * r * (r - s)).toNat
  set K := Real.ratSqrtSubfield m
  have hk_pos : 0 < k := sqfreeRoot_pos hB_pos
  have hkK : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
  have hrs_eq : (r : K) - (s : K) = (k : K) ^ 2 * (n : K) := by
    have hfac := sqfreeRoot_sq_mul_sqfreeCore B
    rw [← hn_eq] at hfac
    have hZ : (r - s : ℤ) = ((k ^ 2 * n : ℕ) : ℤ) :=
      (Int.toNat_of_nonneg (by have := hrs.r_sub_s_pos; omega)).symm.trans
        (congrArg Int.ofNat hfac.symm)
    exact_mod_cast hZ
  have hprod_eq : 2 * (r : K) * ((r : K) - (s : K)) = (d : K) ^ 2 * (m : K) := by
    have hfac := sqfreeRoot_sq_mul_sqfreeCore (2 * r * (r - s)).toNat
    rw [← hm_eq] at hfac
    have hZ : (2 * r * (r - s) : ℤ) = ((d ^ 2 * m : ℕ) : ℤ) :=
      (Int.toNat_of_nonneg (by have := hrs.r_pos; have := hrs.r_sub_s_pos; positivity)).symm.trans
        (congrArg Int.ofNat hfac.symm)
    exact_mod_cast hZ
  have h2r_mul_k2 : (k : K) ^ 2 * (2 * (r : K) * (n : K)) = (d : K) ^ 2 * (m : K) := by
    linear_combination hprod_eq - 2 * (r : K) * hrs_eq
  refine ⟨hk_pos, by linear_combination (n : K) * hrs_eq, ?_, ?_, ?_, ?_, ?_⟩
  · have hrhs : (((r : K) - (s : K)) * (n : K)) - (-((r : K) + (s : K)) * (n : K)) =
        2 * (r : K) * (n : K) := by ring
    rw [hrhs, mul_pow, div_pow, ratSqrtGen_sq, div_mul_eq_mul_div,
      div_eq_iff (pow_ne_zero 2 hkK)]
    linear_combination -h2r_mul_k2
  · linear_combination -(n : K) * hrs_eq
  · field_simp
  · calc (d : K) / (k : K) * ratSqrtGen m * ((n : K) * (k : K)) *
          ((d : K) / (k : K) * ratSqrtGen m + (n : K) * (k : K))
      _ = (d : K) ^ 2 * (ratSqrtGen m) ^ 2 * (n : K) * ((k : K) / (k : K)) / (k : K) +
          (n : K) ^ 2 * (k : K) * (d : K) * ((k : K) / (k : K)) * ratSqrtGen m := by ring
      _ = (d : K) ^ 2 * (m : K) * (n : K) / (k : K) +
          (n : K) ^ 2 * (k : K) * (d : K) * ratSqrtGen m := by
        rw [div_self hkK, ratSqrtGen_sq]; ring
  · calc (d : K) / (k : K) * ratSqrtGen m * ((n : K) * (k : K)) *
          ((d : K) / (k : K) * ratSqrtGen m - (n : K) * (k : K))
      _ = (d : K) ^ 2 * (ratSqrtGen m) ^ 2 * (n : K) * ((k : K) / (k : K)) / (k : K) -
          (n : K) ^ 2 * (k : K) * (d : K) * ((k : K) / (k : K)) * ratSqrtGen m := by ring
      _ = (d : K) ^ 2 * (m : K) * (n : K) / (k : K) -
          (n : K) ^ 2 * (k : K) * (d : K) * ratSqrtGen m := by
        rw [div_self hkK, ratSqrtGen_sq]; ring

/-- Explicit `4`-torsion point `((r - s)n + nd√m, d^2 m n / h + n^2 h d √m)` on
`E_{n,θ}(ℚ(√m))` in Case (1) (`m = sqf(2r(r - s))`, `n = sqf(2r)`). -/
noncomputable def thetaFourTorsionCase1Add {r s : ℤ} {n m : ℕ}
    (hrs : IsRationalCosinePair r s) (hn : 0 < n)
    (hm_eq : m = sqfreeCore (2 * r * (r - s)).toNat)
    (hn_eq : n = sqfreeCore (2 * r).toNat) :
    ((thetaCongruentCurve r s n).baseChange (Real.ratSqrtSubfield m)).toAffine.Point :=
  (splitEquivTheta (F := Real.ratSqrtSubfield m) r s n).symm <|
    halveRootPoint₃Add (two_ne_zero (α := Real.ratSqrtSubfield m))
      (theta_roots_ne hrs hn).1 (theta_roots_ne hrs hn).2.1 (theta_roots_ne hrs hn).2.2
      (case1_roots_sq hrs hm_eq hn_eq).2.1 (case1_roots_sq hrs hm_eq hn_eq).2.2.1

/-- Explicit `4`-torsion point `((r - s)n - nd√m, d^2 m n / h - n^2 h d √m)` on
`E_{n,θ}(ℚ(√m))` in Case (1) (`m = sqf(2r(r - s))`, `n = sqf(2r)`). -/
noncomputable def thetaFourTorsionCase1Sub {r s : ℤ} {n m : ℕ}
    (hrs : IsRationalCosinePair r s) (hn : 0 < n)
    (hm_eq : m = sqfreeCore (2 * r * (r - s)).toNat)
    (hn_eq : n = sqfreeCore (2 * r).toNat) :
    ((thetaCongruentCurve r s n).baseChange (Real.ratSqrtSubfield m)).toAffine.Point :=
  -(splitEquivTheta (F := Real.ratSqrtSubfield m) r s n).symm
    (halveRootPoint₃Sub (two_ne_zero (α := Real.ratSqrtSubfield m))
      (theta_roots_ne hrs hn).1 (theta_roots_ne hrs hn).2.1 (theta_roots_ne hrs hn).2.2
      (case1_roots_sq hrs hm_eq hn_eq).2.1 (case1_roots_sq hrs hm_eq hn_eq).2.2.1)

/-- `x`-coordinate of `thetaFourTorsionCase1Add`. -/
@[simp]
theorem xCoord_thetaFourTorsionCase1Add {r s : ℤ} {n m : ℕ}
    (hrs : IsRationalCosinePair r s) (hn : 0 < n)
    (hm_eq : m = sqfreeCore (2 * r * (r - s)).toNat)
    (hn_eq : n = sqfreeCore (2 * r).toNat) :
    (thetaFourTorsionCase1Add hrs hn hm_eq hn_eq).xCoord =
      ((r : Real.ratSqrtSubfield m) - (s : Real.ratSqrtSubfield m)) *
          (n : Real.ratSqrtSubfield m) +
        (n : Real.ratSqrtSubfield m) *
          (sqfreeRoot (2 * r * (r - s)).toNat : Real.ratSqrtSubfield m) * ratSqrtGen m := by
  have hx := xCoord_splitEquivTheta (F := Real.ratSqrtSubfield m) r s n
    (thetaFourTorsionCase1Add hrs hn hm_eq hn_eq)
  rw [thetaFourTorsionCase1Add, AddEquiv.apply_symm_apply, xCoord_halveRootPoint₃Add] at hx
  exact hx.symm.trans (by rw [(case1_roots_sq hrs hm_eq hn_eq).2.2.2.1])

/-- `y`-coordinate of `thetaFourTorsionCase1Add`. -/
@[simp]
theorem yCoord_thetaFourTorsionCase1Add {r s : ℤ} {n m : ℕ}
    (hrs : IsRationalCosinePair r s) (hn : 0 < n)
    (hm_eq : m = sqfreeCore (2 * r * (r - s)).toNat)
    (hn_eq : n = sqfreeCore (2 * r).toNat) :
    (thetaFourTorsionCase1Add hrs hn hm_eq hn_eq).yCoord =
      (sqfreeRoot (2 * r * (r - s)).toNat : Real.ratSqrtSubfield m) ^ 2 *
          (m : Real.ratSqrtSubfield m) * (n : Real.ratSqrtSubfield m) /
          (sqfreeRoot (2 * r).toNat : Real.ratSqrtSubfield m) +
        (n : Real.ratSqrtSubfield m) ^ 2 *
          (sqfreeRoot (2 * r).toNat : Real.ratSqrtSubfield m) *
          (sqfreeRoot (2 * r * (r - s)).toNat : Real.ratSqrtSubfield m) * ratSqrtGen m := by
  have hy := yCoord_splitEquivTheta (F := Real.ratSqrtSubfield m) r s n
    (thetaFourTorsionCase1Add hrs hn hm_eq hn_eq)
  rw [thetaFourTorsionCase1Add, AddEquiv.apply_symm_apply, yCoord_halveRootPoint₃Add] at hy
  exact hy.symm.trans (case1_roots_sq hrs hm_eq hn_eq).2.2.2.2.1

/-- `x`-coordinate of `thetaFourTorsionCase1Sub`. -/
@[simp]
theorem xCoord_thetaFourTorsionCase1Sub {r s : ℤ} {n m : ℕ}
    (hrs : IsRationalCosinePair r s) (hn : 0 < n)
    (hm_eq : m = sqfreeCore (2 * r * (r - s)).toNat)
    (hn_eq : n = sqfreeCore (2 * r).toNat) :
    (thetaFourTorsionCase1Sub hrs hn hm_eq hn_eq).xCoord =
      ((r : Real.ratSqrtSubfield m) - (s : Real.ratSqrtSubfield m)) *
          (n : Real.ratSqrtSubfield m) -
        (n : Real.ratSqrtSubfield m) *
          (sqfreeRoot (2 * r * (r - s)).toNat : Real.ratSqrtSubfield m) * ratSqrtGen m := by
  rw [thetaFourTorsionCase1Sub, Point.xCoord_neg]
  have hx := xCoord_splitEquivTheta (F := Real.ratSqrtSubfield m) r s n
    ((splitEquivTheta (F := Real.ratSqrtSubfield m) r s n).symm
      (halveRootPoint₃Sub (two_ne_zero (α := Real.ratSqrtSubfield m))
        (theta_roots_ne hrs hn).1 (theta_roots_ne hrs hn).2.1 (theta_roots_ne hrs hn).2.2
        (case1_roots_sq hrs hm_eq hn_eq).2.1 (case1_roots_sq hrs hm_eq hn_eq).2.2.1))
  rw [AddEquiv.apply_symm_apply, xCoord_halveRootPoint₃Sub] at hx
  exact hx.symm.trans (by rw [(case1_roots_sq hrs hm_eq hn_eq).2.2.2.1])

/-- `y`-coordinate of `thetaFourTorsionCase1Sub`. -/
@[simp]
theorem yCoord_thetaFourTorsionCase1Sub {r s : ℤ} {n m : ℕ}
    (hrs : IsRationalCosinePair r s) (hn : 0 < n)
    (hm_eq : m = sqfreeCore (2 * r * (r - s)).toNat)
    (hn_eq : n = sqfreeCore (2 * r).toNat) :
    (thetaFourTorsionCase1Sub hrs hn hm_eq hn_eq).yCoord =
      (sqfreeRoot (2 * r * (r - s)).toNat : Real.ratSqrtSubfield m) ^ 2 *
          (m : Real.ratSqrtSubfield m) * (n : Real.ratSqrtSubfield m) /
          (sqfreeRoot (2 * r).toNat : Real.ratSqrtSubfield m) -
        (n : Real.ratSqrtSubfield m) ^ 2 *
          (sqfreeRoot (2 * r).toNat : Real.ratSqrtSubfield m) *
          (sqfreeRoot (2 * r * (r - s)).toNat : Real.ratSqrtSubfield m) * ratSqrtGen m := by
  set Q := (splitEquivTheta (F := Real.ratSqrtSubfield m) r s n).symm
    (halveRootPoint₃Sub (two_ne_zero (α := Real.ratSqrtSubfield m))
      (theta_roots_ne hrs hn).1 (theta_roots_ne hrs hn).2.1 (theta_roots_ne hrs hn).2.2
      (case1_roots_sq hrs hm_eq hn_eq).2.1 (case1_roots_sq hrs hm_eq hn_eq).2.2.1)
  have hQ_ne : Q ≠ 0 := fun h0 ↦
    halveRootPoint₃Sub_ne_zero (two_ne_zero (α := Real.ratSqrtSubfield m))
      (theta_roots_ne hrs hn).1 (theta_roots_ne hrs hn).2.1 (theta_roots_ne hrs hn).2.2
      (case1_roots_sq hrs hm_eq hn_eq).2.1 (case1_roots_sq hrs hm_eq hn_eq).2.2.1
      ((splitEquivTheta r s n).symm.injective (h0.trans (map_zero _).symm))
  have hy := yCoord_splitEquivTheta (F := Real.ratSqrtSubfield m) r s n Q
  rw [AddEquiv.apply_symm_apply, yCoord_halveRootPoint₃Sub] at hy
  rw [thetaFourTorsionCase1Sub, Point.yCoord_neg hQ_ne]
  simp only [Affine.negY, a₁_of_isCharNeTwoNF, a₃_of_isCharNeTwoNF, zero_mul, sub_zero, ← hy]
  exact neg_eq_iff_eq_neg.mpr (case1_roots_sq hrs hm_eq hn_eq).2.2.2.2.2

/-- Explicit `4`-torsion point `((nk)^2 + nd√m, d^2 m n / k + n^2 k d √m)` on
`E_{n,θ}(ℚ(√m))` in Case (2) (`m = sqf(2r(r - s))`, `n = sqf(r - s)`). -/
noncomputable def thetaFourTorsionCase2Add {r s : ℤ} {n m : ℕ}
    (hrs : IsRationalCosinePair r s) (hn : 0 < n)
    (hm_eq : m = sqfreeCore (2 * r * (r - s)).toNat)
    (hn_eq : n = sqfreeCore (r - s).toNat) :
    ((thetaCongruentCurve r s n).baseChange (Real.ratSqrtSubfield m)).toAffine.Point :=
  (splitEquivTheta (F := Real.ratSqrtSubfield m) r s n).symm <|
    halveRootPoint₃Add (two_ne_zero (α := Real.ratSqrtSubfield m))
      (theta_roots_ne hrs hn).1 (theta_roots_ne hrs hn).2.1 (theta_roots_ne hrs hn).2.2
      (case2_roots_sq hrs hm_eq hn_eq).2.2.1 (case2_roots_sq hrs hm_eq hn_eq).2.2.2.1

/-- Explicit `4`-torsion point `((nk)^2 - nd√m, d^2 m n / k - n^2 k d √m)` on
`E_{n,θ}(ℚ(√m))` in Case (2) (`m = sqf(2r(r - s))`, `n = sqf(r - s)`). -/
noncomputable def thetaFourTorsionCase2Sub {r s : ℤ} {n m : ℕ}
    (hrs : IsRationalCosinePair r s) (hn : 0 < n)
    (hm_eq : m = sqfreeCore (2 * r * (r - s)).toNat)
    (hn_eq : n = sqfreeCore (r - s).toNat) :
    ((thetaCongruentCurve r s n).baseChange (Real.ratSqrtSubfield m)).toAffine.Point :=
  (splitEquivTheta (F := Real.ratSqrtSubfield m) r s n).symm <|
    halveRootPoint₃Sub (two_ne_zero (α := Real.ratSqrtSubfield m))
      (theta_roots_ne hrs hn).1 (theta_roots_ne hrs hn).2.1 (theta_roots_ne hrs hn).2.2
      (case2_roots_sq hrs hm_eq hn_eq).2.2.1 (case2_roots_sq hrs hm_eq hn_eq).2.2.2.1

/-- `x`-coordinate of `thetaFourTorsionCase2Add`. -/
@[simp]
theorem xCoord_thetaFourTorsionCase2Add {r s : ℤ} {n m : ℕ}
    (hrs : IsRationalCosinePair r s) (hn : 0 < n)
    (hm_eq : m = sqfreeCore (2 * r * (r - s)).toNat)
    (hn_eq : n = sqfreeCore (r - s).toNat) :
    (thetaFourTorsionCase2Add hrs hn hm_eq hn_eq).xCoord =
      ((n : Real.ratSqrtSubfield m) *
          (sqfreeRoot (r - s).toNat : Real.ratSqrtSubfield m)) ^ 2 +
        (n : Real.ratSqrtSubfield m) *
          (sqfreeRoot (2 * r * (r - s)).toNat : Real.ratSqrtSubfield m) * ratSqrtGen m := by
  have hx := xCoord_splitEquivTheta (F := Real.ratSqrtSubfield m) r s n
    (thetaFourTorsionCase2Add hrs hn hm_eq hn_eq)
  rw [thetaFourTorsionCase2Add, AddEquiv.apply_symm_apply, xCoord_halveRootPoint₃Add] at hx
  exact hx.symm.trans (by
    rw [(case2_roots_sq hrs hm_eq hn_eq).2.1, (case2_roots_sq hrs hm_eq hn_eq).2.2.2.2.1])

/-- `y`-coordinate of `thetaFourTorsionCase2Add`. -/
@[simp]
theorem yCoord_thetaFourTorsionCase2Add {r s : ℤ} {n m : ℕ}
    (hrs : IsRationalCosinePair r s) (hn : 0 < n)
    (hm_eq : m = sqfreeCore (2 * r * (r - s)).toNat)
    (hn_eq : n = sqfreeCore (r - s).toNat) :
    (thetaFourTorsionCase2Add hrs hn hm_eq hn_eq).yCoord =
      (sqfreeRoot (2 * r * (r - s)).toNat : Real.ratSqrtSubfield m) ^ 2 *
          (m : Real.ratSqrtSubfield m) * (n : Real.ratSqrtSubfield m) /
          (sqfreeRoot (r - s).toNat : Real.ratSqrtSubfield m) +
        (n : Real.ratSqrtSubfield m) ^ 2 *
          (sqfreeRoot (r - s).toNat : Real.ratSqrtSubfield m) *
          (sqfreeRoot (2 * r * (r - s)).toNat : Real.ratSqrtSubfield m) * ratSqrtGen m := by
  have hy := yCoord_splitEquivTheta (F := Real.ratSqrtSubfield m) r s n
    (thetaFourTorsionCase2Add hrs hn hm_eq hn_eq)
  rw [thetaFourTorsionCase2Add, AddEquiv.apply_symm_apply, yCoord_halveRootPoint₃Add] at hy
  exact hy.symm.trans (case2_roots_sq hrs hm_eq hn_eq).2.2.2.2.2.1

/-- `x`-coordinate of `thetaFourTorsionCase2Sub`. -/
@[simp]
theorem xCoord_thetaFourTorsionCase2Sub {r s : ℤ} {n m : ℕ}
    (hrs : IsRationalCosinePair r s) (hn : 0 < n)
    (hm_eq : m = sqfreeCore (2 * r * (r - s)).toNat)
    (hn_eq : n = sqfreeCore (r - s).toNat) :
    (thetaFourTorsionCase2Sub hrs hn hm_eq hn_eq).xCoord =
      ((n : Real.ratSqrtSubfield m) *
          (sqfreeRoot (r - s).toNat : Real.ratSqrtSubfield m)) ^ 2 -
        (n : Real.ratSqrtSubfield m) *
          (sqfreeRoot (2 * r * (r - s)).toNat : Real.ratSqrtSubfield m) * ratSqrtGen m := by
  have hx := xCoord_splitEquivTheta (F := Real.ratSqrtSubfield m) r s n
    (thetaFourTorsionCase2Sub hrs hn hm_eq hn_eq)
  rw [thetaFourTorsionCase2Sub, AddEquiv.apply_symm_apply, xCoord_halveRootPoint₃Sub] at hx
  exact hx.symm.trans (by
    rw [(case2_roots_sq hrs hm_eq hn_eq).2.1, (case2_roots_sq hrs hm_eq hn_eq).2.2.2.2.1])

/-- `y`-coordinate of `thetaFourTorsionCase2Sub`. -/
@[simp]
theorem yCoord_thetaFourTorsionCase2Sub {r s : ℤ} {n m : ℕ}
    (hrs : IsRationalCosinePair r s) (hn : 0 < n)
    (hm_eq : m = sqfreeCore (2 * r * (r - s)).toNat)
    (hn_eq : n = sqfreeCore (r - s).toNat) :
    (thetaFourTorsionCase2Sub hrs hn hm_eq hn_eq).yCoord =
      (sqfreeRoot (2 * r * (r - s)).toNat : Real.ratSqrtSubfield m) ^ 2 *
          (m : Real.ratSqrtSubfield m) * (n : Real.ratSqrtSubfield m) /
          (sqfreeRoot (r - s).toNat : Real.ratSqrtSubfield m) -
        (n : Real.ratSqrtSubfield m) ^ 2 *
          (sqfreeRoot (r - s).toNat : Real.ratSqrtSubfield m) *
          (sqfreeRoot (2 * r * (r - s)).toNat : Real.ratSqrtSubfield m) * ratSqrtGen m := by
  have hy := yCoord_splitEquivTheta (F := Real.ratSqrtSubfield m) r s n
    (thetaFourTorsionCase2Sub hrs hn hm_eq hn_eq)
  rw [thetaFourTorsionCase2Sub, AddEquiv.apply_symm_apply, yCoord_halveRootPoint₃Sub] at hy
  exact hy.symm.trans (case2_roots_sq hrs hm_eq hn_eq).2.2.2.2.2.2

private lemma isOfFinAddOrder_ratSqrtSubfield_iff_two_nsmul {r s : ℤ} {n m : ℕ}
    (hrs : IsRationalCosinePair r s) (hn : 0 < n) (hnsq : Squarefree n)
    (hm : 1 < m) (hmsq : Squarefree m) (hcop : Nat.Coprime m n)
    (hmn : m * n ∉ ({2, 3, 6} : Finset ℕ))
    (hQ : ∀ Q : (thetaCongruentCurve r s n).toAffine.Point, IsOfFinAddOrder Q → 2 • Q = 0)
    (P : ((thetaCongruentCurve r s n).baseChange (Real.ratSqrtSubfield m)).toAffine.Point) :
    IsOfFinAddOrder P ↔
      2 • P = 0 ∨ 2 • P = thetaTwoTorsionPos (F := Real.ratSqrtSubfield m) hrs hn := by
  have hmn_pos : 0 < m * n := Nat.mul_pos (Nat.zero_lt_of_lt hm) hn
  have hmn_sq : Squarefree (m * n) := Nat.squarefree_mul_iff.mpr ⟨hcop, hmsq, hnsq⟩
  have hmn_not : m * n ∉ ({1, 2, 3, 6} : Finset ℕ) := by
    have hgt : 1 < m * n := by nlinarith
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmn ⊢
    omega
  have hQm : ∀ Q : (shortQuadTwist (thetaCongruentCurve r s n) (m : ℚ)).toAffine.Point,
      IsOfFinAddOrder Q → 2 • Q = 0 := by
    intro Q hQfin
    let e := shortQuadTwistThetaPointAddEquiv r s n m
    have hefin : IsOfFinAddOrder (e Q) := by
      obtain ⟨k, hk0, hkQ⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hQfin
      exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨k, hk0, by rw [← map_nsmul, hkQ, map_zero]⟩
    have h2e := two_nsmul_eq_zero_of_torsion_thetaCongruentCurve_of_not_mem hrs hmn_pos hmn_sq
      hmn_not hefin
    apply e.injective
    rw [map_nsmul, map_zero]
    exact h2e
  constructor
  · intro hP
    have h4 := four_nsmul_eq_zero_of_torsion_ratSqrtSubfield (thetaCongruentCurve r s n)
      hm hmsq hQ hQm hP
    have h22 : 2 • (2 • P) = 0 := by rw [← mul_nsmul', h4]
    rcases (two_nsmul_eq_zero_thetaCongruentCurve_iff hrs hn (2 • P)).mp h22 with
      h0 | hzero | hneg | hpos
    · exact Or.inl h0
    · exfalso
      obtain ⟨hlt1, hlt2⟩ := theta_roots_lt (F := Real.ratSqrtSubfield m) hrs hn
      have he := congrArg (splitEquivTheta (F := Real.ratSqrtSubfield m) r s n) hzero
      rw [map_nsmul, splitEquivTheta_thetaTwoTorsionZero hrs hn] at he
      exact two_nsmul_ne_rootPoint₂ hlt1 hlt2 _ he
    · exfalso
      obtain ⟨hlt1, hlt2⟩ := theta_roots_lt (F := Real.ratSqrtSubfield m) hrs hn
      have he := congrArg (splitEquivTheta (F := Real.ratSqrtSubfield m) r s n) hneg
      rw [map_nsmul, splitEquivTheta_thetaTwoTorsionNeg hrs hn] at he
      exact two_nsmul_ne_rootPoint₁ hlt1 hlt2 _ he
    · exact Or.inr hpos
  · rintro (h20 | h2pos)
    · exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, zero_lt_two, h20⟩
    · refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨4, by decide, ?_⟩
      have hpos2 : 2 • thetaTwoTorsionPos (F := Real.ratSqrtSubfield m) hrs hn = 0 :=
        (two_nsmul_eq_zero_thetaCongruentCurve_iff hrs hn _).mpr (Or.inr (Or.inr (Or.inr rfl)))
      calc 4 • P = 2 • (2 • P) := mul_nsmul' P 2 2
        _ = 2 • thetaTwoTorsionPos hrs hn := by rw [h2pos]
        _ = 0 := hpos2

private noncomputable def zmodTwoProdFourEquiv {G : Type*} [AddCommGroup G]
    (Q₂ P₄ : G) (hQ₂_ne : Q₂ ≠ 0) (h2Q₂ : 2 • Q₂ = 0)
    (h2P₄_ne : 2 • P₄ ≠ 0) (h2P₄_ne_Q₂ : 2 • P₄ ≠ Q₂) (h4P₄ : 4 • P₄ = 0)
    (hexh : ∀ P : G, IsOfFinAddOrder P →
      P = 0 ∨ P = Q₂ ∨ P = Q₂ + 2 • P₄ ∨ P = 2 • P₄ ∨
        P = P₄ ∨ P = -P₄ ∨ P = Q₂ + P₄ ∨ P = Q₂ - P₄) :
    AddCommGroup.torsion G ≃+ ZMod 2 × ZMod 4 := by
  have hval2 : ∀ (a b : ZMod 2), (a + b).val • Q₂ = a.val • Q₂ + b.val • Q₂ := fun a b ↦ by
    rw [ZMod.val_add, ← nsmul_eq_mod_nsmul _ h2Q₂, add_nsmul]
  have hval4 : ∀ (a b : ZMod 4), (a + b).val • P₄ = a.val • P₄ + b.val • P₄ := fun a b ↦ by
    rw [ZMod.val_add, ← nsmul_eq_mod_nsmul _ h4P₄, add_nsmul]
  let φ : ZMod 2 × ZMod 4 →+ AddCommGroup.torsion G :=
    { toFun ab := ⟨ab.1.val • Q₂ + ab.2.val • P₄, by
        refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨4, by decide, ?_⟩
        have h4Q₂ : 4 • Q₂ = 0 := by rw [show 4 = 2 * 2 by rfl, mul_nsmul', h2Q₂, smul_zero]
        rw [smul_add, smul_comm 4 ab.1.val, h4Q₂, smul_zero, smul_comm 4 ab.2.val, h4P₄,
          smul_zero, add_zero]⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ↦ Subtype.ext <| by
        simp only [Prod.fst_add, Prod.snd_add, AddSubgroup.coe_add, hval2, hval4]
        abel }
  have hinj : Function.Injective φ := by
    rw [← AddMonoidHom.ker_eq_bot_iff, AddSubgroup.eq_bot_iff_forall]
    rintro ⟨a, b⟩ hab
    have h0 : a.val • Q₂ + b.val • P₄ = 0 := congrArg Subtype.val hab
    have h20 : (2 * b.val) • P₄ = 0 := by
      have := congrArg (2 • ·) h0
      simp only [smul_add, smul_comm 2 a.val, h2Q₂, smul_zero, zero_add, ← mul_nsmul'] at this
      exact this
    have ha_cases : a = 0 ∨ a = 1 :=
      (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) a
    have hb_cases : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 :=
      (by decide : ∀ x : ZMod 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) b
    rcases hb_cases with rfl | rfl | rfl | rfl
    · rcases ha_cases with rfl | rfl
      · rfl
      · exfalso
        rw [show (1 : ZMod 2).val = 1 from rfl, show (0 : ZMod 4).val = 0 from rfl,
          one_smul, zero_smul, add_zero] at h0
        exact hQ₂_ne h0
    · exfalso
      rw [show (1 : ZMod 4).val = 1 from rfl, mul_one] at h20
      exact h2P₄_ne h20
    · exfalso
      rcases ha_cases with rfl | rfl
      · rw [show (0 : ZMod 2).val = 0 from rfl, show (2 : ZMod 4).val = 2 from rfl,
          zero_smul, zero_add] at h0
        exact h2P₄_ne h0
      · have hsum : Q₂ + 2 • P₄ = 0 := by
          rw [show (1 : ZMod 2).val = 1 from rfl, show (2 : ZMod 4).val = 2 from rfl,
            one_smul] at h0
          exact h0
        have heq : 2 • P₄ = Q₂ := by
          calc 2 • P₄ = 0 - Q₂ + (Q₂ + 2 • P₄) := by abel
            _ = -Q₂ := by rw [hsum]; abel
            _ = Q₂ := (eq_neg_of_add_eq_zero_left (two_nsmul Q₂ ▸ h2Q₂)).symm
        exact h2P₄_ne_Q₂ heq
    · exfalso
      rw [show (3 : ZMod 4).val = 3 from rfl] at h20
      have h6 : 6 • P₄ = 0 := h20
      have h2' : 2 • P₄ = 0 := by
        have : 6 • P₄ = 4 • P₄ + 2 • P₄ := by rw [← add_nsmul]
        rw [this, h4P₄, zero_add] at h6
        exact h6
      exact h2P₄_ne h2'
  have hsurj : Function.Surjective φ := by
    rintro ⟨P, hP⟩
    have h3P₄ : 3 • P₄ = -P₄ := by
      apply eq_neg_of_add_eq_zero_left
      have : 3 • P₄ + P₄ = 4 • P₄ := (succ_nsmul P₄ 3).symm
      rw [this, h4P₄]
    rcases hexh P hP with h | h | h | h | h | h | h | h
    · exact ⟨(0, 0), Subtype.ext (by change 0 • Q₂ + 0 • P₄ = P; rw [h]; simp)⟩
    · exact ⟨(1, 0), Subtype.ext (by change 1 • Q₂ + 0 • P₄ = P; rw [h]; simp)⟩
    · exact ⟨(1, 2), Subtype.ext (by change 1 • Q₂ + 2 • P₄ = P; rw [h]; simp)⟩
    · exact ⟨(0, 2), Subtype.ext (by change 0 • Q₂ + 2 • P₄ = P; rw [h]; simp)⟩
    · exact ⟨(0, 1), Subtype.ext (by change 0 • Q₂ + 1 • P₄ = P; rw [h]; simp)⟩
    · exact ⟨(0, 3), Subtype.ext (by
        change 0 • Q₂ + 3 • P₄ = P; rw [h, zero_smul, zero_add, h3P₄])⟩
    · exact ⟨(1, 1), Subtype.ext (by change 1 • Q₂ + 1 • P₄ = P; rw [h]; simp)⟩
    · exact ⟨(1, 3), Subtype.ext (by
        change 1 • Q₂ + 3 • P₄ = P; rw [h, one_smul, h3P₄, sub_eq_add_neg])⟩
  exact (AddEquiv.ofBijective φ ⟨hinj, hsurj⟩).symm

private noncomputable def torsionRatSqrtSubfieldFourEquiv {r s : ℤ} {n m : ℕ}
    (hrs : IsRationalCosinePair r s) (hn : 0 < n) (hnsq : Squarefree n)
    (hm : 1 < m) (hmsq : Squarefree m) (hcop : Nat.Coprime m n)
    (hmn : m * n ∉ ({2, 3, 6} : Finset ℕ))
    (hQ : ∀ Q : (thetaCongruentCurve r s n).toAffine.Point, IsOfFinAddOrder Q → 2 • Q = 0)
    (P₄ : ((thetaCongruentCurve r s n).baseChange (Real.ratSqrtSubfield m)).toAffine.Point)
    (h2P₄ : 2 • P₄ = thetaTwoTorsionPos (F := Real.ratSqrtSubfield m) hrs hn) :
    AddCommGroup.torsion
        ((thetaCongruentCurve r s n).baseChange (Real.ratSqrtSubfield m)).toAffine.Point ≃+
      ZMod 2 × ZMod 4 := by
  set e := splitEquivTheta (F := Real.ratSqrtSubfield m) r s n
  obtain ⟨h12, h13, h23⟩ := theta_roots_ne (F := Real.ratSqrtSubfield m) hrs hn
  set Q₂ := thetaTwoTorsionZero (F := Real.ratSqrtSubfield m) hrs hn
  have h2Q₂ : 2 • Q₂ = 0 :=
    (two_nsmul_eq_zero_thetaCongruentCurve_iff hrs hn Q₂).mpr (Or.inr (Or.inl rfl))
  have h2Pos : 2 • thetaTwoTorsionPos (F := Real.ratSqrtSubfield m) hrs hn = 0 :=
    (two_nsmul_eq_zero_thetaCongruentCurve_iff hrs hn _).mpr (Or.inr (Or.inr (Or.inr rfl)))
  have h4P₄ : 4 • P₄ = 0 := by rw [show 4 = 2 * 2 by rfl, mul_nsmul', h2P₄, h2Pos]
  have hPos_ne_Q₂ : thetaTwoTorsionPos (F := Real.ratSqrtSubfield m) hrs hn ≠ Q₂ := by
    intro h
    have hx := congrArg Point.xCoord h
    rw [xCoord_thetaTwoTorsionPos, xCoord_thetaTwoTorsionZero] at hx
    exact h23 hx.symm
  have hQ₂_add_Pos : Q₂ + thetaTwoTorsionPos hrs hn = thetaTwoTorsionNeg hrs hn := by
    apply e.injective
    rw [map_add, splitEquivTheta_thetaTwoTorsionZero, splitEquivTheta_thetaTwoTorsionPos,
      splitEquivTheta_thetaTwoTorsionNeg]
    have hsum := rootPoint₁_add_rootPoint₂ h12 h13 h23
    have h22 := add_self_rootPoint₂ h12 h23
    calc rootPoint₂ h12 h23 + rootPoint₃ h13 h23
      _ = rootPoint₂ h12 h23 + (rootPoint₁ h12 h13 + rootPoint₂ h12 h23) := by rw [← hsum]
      _ = rootPoint₁ h12 h13 + (rootPoint₂ h12 h23 + rootPoint₂ h12 h23) := by abel
      _ = rootPoint₁ h12 h13 := by rw [h22, add_zero]
  refine zmodTwoProdFourEquiv Q₂ P₄ (thetaTwoTorsionZero_ne_zero hrs hn) h2Q₂
    (h2P₄ ▸ thetaTwoTorsionPos_ne_zero hrs hn) (h2P₄ ▸ hPos_ne_Q₂) h4P₄ ?_
  intro P hP
  rcases (isOfFinAddOrder_ratSqrtSubfield_iff_two_nsmul hrs hn hnsq hm hmsq hcop hmn hQ P).mp hP
    with h20 | h2pos
  · rcases (two_nsmul_eq_zero_thetaCongruentCurve_iff hrs hn P).mp h20 with
      rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl (by rw [h2P₄, hQ₂_add_Pos])))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h2P₄.symm)))
  · have hdiff : 2 • (P - P₄) = 0 := by rw [smul_sub, h2pos, h2P₄, sub_self]
    rcases (two_nsmul_eq_zero_thetaCongruentCurve_iff hrs hn (P - P₄)).mp hdiff with
      hd | hd | hd | hd
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (sub_eq_zero.mp hd)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (eq_add_of_sub_eq hd)))))))
    · have : P = Q₂ - P₄ := by
        have h1 : P = thetaTwoTorsionNeg hrs hn + P₄ := eq_add_of_sub_eq hd
        rw [h1, ← hQ₂_add_Pos, ← h2P₄, two_nsmul]
        have h40 : P₄ + (P₄ + P₄) + P₄ = 0 := by
          have : P₄ + (P₄ + P₄) + P₄ = 4 • P₄ := by
            rw [show (4 : ℕ) = 1 + 1 + 1 + 1 by rfl, add_nsmul, add_nsmul, add_nsmul, one_nsmul]
            abel
          rw [this, h4P₄]
        apply eq_sub_of_add_eq
        calc Q₂ + (P₄ + P₄) + P₄ + P₄
          _ = Q₂ + (P₄ + (P₄ + P₄) + P₄) := by abel
          _ = Q₂ := by rw [h40, add_zero]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr this))))))
    · have : P = -P₄ := by
        have h1 : P = thetaTwoTorsionPos hrs hn + P₄ := eq_add_of_sub_eq hd
        rw [h1, ← h2P₄, two_nsmul]
        apply eq_neg_of_add_eq_zero_left
        have : P₄ + P₄ + P₄ + P₄ = 4 • P₄ := by
          rw [show (4 : ℕ) = 1 + 1 + 1 + 1 by rfl, add_nsmul, add_nsmul, add_nsmul, one_nsmul]
        rw [this, h4P₄]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl this)))))

/-- **Quadratic torsion classification, Case (1)**: when `m = sqf(2r(r - s))` and `n = sqf(2r)`
(with `T_{n,θ}(ℚ)` killed by `2`), the torsion subgroup `T_{n,θ}(ℚ(√m))` consists precisely of
the `4` `2`-torsion points together with `± thetaFourTorsionCase1Sub` and
`± thetaFourTorsionCase1Add`, and is isomorphic to `ZMod 2 × ZMod 4`. -/
theorem torsion_thetaCongruentCurve_ratSqrtSubfield_case1 {r s : ℤ} {n m : ℕ}
    (hrs : IsRationalCosinePair r s) (hn : 0 < n) (hnsq : Squarefree n)
    (hm : 1 < m) (hmsq : Squarefree m) (hcop : Nat.Coprime m n)
    (hmn : m * n ∉ ({2, 3, 6} : Finset ℕ))
    (hQ : ∀ Q : (thetaCongruentCurve r s n).toAffine.Point, IsOfFinAddOrder Q → 2 • Q = 0)
    (hm_eq : m = sqfreeCore (2 * r * (r - s)).toNat)
    (hn_eq : n = sqfreeCore (2 * r).toNat) :
    (∀ P : ((thetaCongruentCurve r s n).baseChange (Real.ratSqrtSubfield m)).toAffine.Point,
      IsOfFinAddOrder P ↔
        P = 0 ∨ P = thetaTwoTorsionZero hrs hn ∨ P = thetaTwoTorsionNeg hrs hn ∨
          P = thetaTwoTorsionPos hrs hn ∨
          P = thetaFourTorsionCase1Sub hrs hn hm_eq hn_eq ∨
          P = -thetaFourTorsionCase1Sub hrs hn hm_eq hn_eq ∨
          P = thetaFourTorsionCase1Add hrs hn hm_eq hn_eq ∨
          P = -thetaFourTorsionCase1Add hrs hn hm_eq hn_eq) ∧
      Nonempty (AddCommGroup.torsion
          ((thetaCongruentCurve r s n).baseChange (Real.ratSqrtSubfield m)).toAffine.Point ≃+
        ZMod 2 × ZMod 4) := by
  set e := splitEquivTheta (F := Real.ratSqrtSubfield m) r s n
  obtain ⟨h12, h13, h23⟩ := theta_roots_ne (F := Real.ratSqrtSubfield m) hrs hn
  have h2ne := two_ne_zero (α := Real.ratSqrtSubfield m)
  have hu := (case1_roots_sq hrs hm_eq hn_eq).2.1
  have hv := (case1_roots_sq hrs hm_eq hn_eq).2.2.1
  have hfiber : ∀ P, 2 • P = thetaTwoTorsionPos (F := Real.ratSqrtSubfield m) hrs hn ↔
      P = thetaFourTorsionCase1Sub hrs hn hm_eq hn_eq ∨
        P = -thetaFourTorsionCase1Sub hrs hn hm_eq hn_eq ∨
        P = thetaFourTorsionCase1Add hrs hn hm_eq hn_eq ∨
        P = -thetaFourTorsionCase1Add hrs hn hm_eq hn_eq := by
    intro P
    have he : 2 • P = thetaTwoTorsionPos hrs hn ↔ 2 • e P = rootPoint₃ h13 h23 := by
      rw [← splitEquivTheta_thetaTwoTorsionPos hrs hn, ← map_nsmul]
      exact ⟨fun h ↦ congrArg e h, fun h ↦ e.injective h⟩
    rw [he, two_nsmul_eq_rootPoint₃_iff_of_sq h2ne h12 h13 h23 hu hv]
    have hAdd : e.symm (halveRootPoint₃Add h2ne h12 h13 h23 hu hv) =
        thetaFourTorsionCase1Add hrs hn hm_eq hn_eq := rfl
    have hSub : e.symm (halveRootPoint₃Sub h2ne h12 h13 h23 hu hv) =
        -thetaFourTorsionCase1Sub hrs hn hm_eq hn_eq := by
      rw [thetaFourTorsionCase1Sub, neg_neg]
    constructor
    · rintro (h | h | h | h)
      · exact Or.inr (Or.inr (Or.inl (e.eq_symm_apply.mpr h |>.trans hAdd)))
      · exact Or.inr (Or.inr (Or.inr (by rw [← hAdd, ← map_neg]; exact e.eq_symm_apply.mpr h)))
      · exact Or.inr (Or.inl (e.eq_symm_apply.mpr h |>.trans hSub))
      · exact Or.inl (by
          have := e.eq_symm_apply.mpr h
          rw [map_neg, hSub, neg_neg] at this; exact this)
    · rintro (rfl | rfl | rfl | rfl)
      · right; right; right; rw [thetaFourTorsionCase1Sub, map_neg, e.apply_symm_apply]
      · right; right; left; rw [thetaFourTorsionCase1Sub, neg_neg, e.apply_symm_apply]
      · left; exact e.apply_symm_apply _
      · right; left; rw [map_neg, thetaFourTorsionCase1Add, e.apply_symm_apply]
  refine ⟨fun P ↦ ?_, ⟨torsionRatSqrtSubfieldFourEquiv hrs hn hnsq hm hmsq hcop hmn hQ
    (thetaFourTorsionCase1Add hrs hn hm_eq hn_eq)
    ((hfiber _).mpr (Or.inr (Or.inr (Or.inl rfl))))⟩⟩
  rw [isOfFinAddOrder_ratSqrtSubfield_iff_two_nsmul hrs hn hnsq hm hmsq hcop hmn hQ P,
    two_nsmul_eq_zero_thetaCongruentCurve_iff hrs hn P, hfiber P]
  tauto

/-- **Quadratic torsion classification, Case (2)**: when `m = sqf(2r(r - s))` and `n = sqf(r - s)`
(with `T_{n,θ}(ℚ)` killed by `2`), the torsion subgroup `T_{n,θ}(ℚ(√m))` consists precisely of
the `4` `2`-torsion points together with `± thetaFourTorsionCase2Sub` and
`± thetaFourTorsionCase2Add`, and is isomorphic to `ZMod 2 × ZMod 4`. -/
theorem torsion_thetaCongruentCurve_ratSqrtSubfield_case2 {r s : ℤ} {n m : ℕ}
    (hrs : IsRationalCosinePair r s) (hn : 0 < n) (hnsq : Squarefree n)
    (hm : 1 < m) (hmsq : Squarefree m) (hcop : Nat.Coprime m n)
    (hmn : m * n ∉ ({2, 3, 6} : Finset ℕ))
    (hQ : ∀ Q : (thetaCongruentCurve r s n).toAffine.Point, IsOfFinAddOrder Q → 2 • Q = 0)
    (hm_eq : m = sqfreeCore (2 * r * (r - s)).toNat)
    (hn_eq : n = sqfreeCore (r - s).toNat) :
    (∀ P : ((thetaCongruentCurve r s n).baseChange (Real.ratSqrtSubfield m)).toAffine.Point,
      IsOfFinAddOrder P ↔
        P = 0 ∨ P = thetaTwoTorsionZero hrs hn ∨ P = thetaTwoTorsionNeg hrs hn ∨
          P = thetaTwoTorsionPos hrs hn ∨
          P = thetaFourTorsionCase2Sub hrs hn hm_eq hn_eq ∨
          P = -thetaFourTorsionCase2Sub hrs hn hm_eq hn_eq ∨
          P = thetaFourTorsionCase2Add hrs hn hm_eq hn_eq ∨
          P = -thetaFourTorsionCase2Add hrs hn hm_eq hn_eq) ∧
      Nonempty (AddCommGroup.torsion
          ((thetaCongruentCurve r s n).baseChange (Real.ratSqrtSubfield m)).toAffine.Point ≃+
        ZMod 2 × ZMod 4) := by
  set e := splitEquivTheta (F := Real.ratSqrtSubfield m) r s n
  obtain ⟨h12, h13, h23⟩ := theta_roots_ne (F := Real.ratSqrtSubfield m) hrs hn
  have h2ne := two_ne_zero (α := Real.ratSqrtSubfield m)
  have hu := (case2_roots_sq hrs hm_eq hn_eq).2.2.1
  have hv := (case2_roots_sq hrs hm_eq hn_eq).2.2.2.1
  have hfiber : ∀ P, 2 • P = thetaTwoTorsionPos (F := Real.ratSqrtSubfield m) hrs hn ↔
      P = thetaFourTorsionCase2Sub hrs hn hm_eq hn_eq ∨
        P = -thetaFourTorsionCase2Sub hrs hn hm_eq hn_eq ∨
        P = thetaFourTorsionCase2Add hrs hn hm_eq hn_eq ∨
        P = -thetaFourTorsionCase2Add hrs hn hm_eq hn_eq := by
    intro P
    have he : 2 • P = thetaTwoTorsionPos hrs hn ↔ 2 • e P = rootPoint₃ h13 h23 := by
      rw [← splitEquivTheta_thetaTwoTorsionPos hrs hn, ← map_nsmul]
      exact ⟨fun h ↦ congrArg e h, fun h ↦ e.injective h⟩
    rw [he, two_nsmul_eq_rootPoint₃_iff_of_sq h2ne h12 h13 h23 hu hv]
    have hAdd : e.symm (halveRootPoint₃Add h2ne h12 h13 h23 hu hv) =
        thetaFourTorsionCase2Add hrs hn hm_eq hn_eq := rfl
    have hSub : e.symm (halveRootPoint₃Sub h2ne h12 h13 h23 hu hv) =
        thetaFourTorsionCase2Sub hrs hn hm_eq hn_eq := rfl
    constructor
    · rintro (h | h | h | h)
      · exact Or.inr (Or.inr (Or.inl (e.eq_symm_apply.mpr h |>.trans hAdd)))
      · exact Or.inr (Or.inr (Or.inr (by rw [← hAdd, ← map_neg]; exact e.eq_symm_apply.mpr h)))
      · exact Or.inl (e.eq_symm_apply.mpr h |>.trans hSub)
      · exact Or.inr (Or.inl (by rw [← hSub, ← map_neg]; exact e.eq_symm_apply.mpr h))
    · rintro (rfl | rfl | rfl | rfl)
      · right; right; left; exact e.apply_symm_apply _
      · right; right; right; rw [map_neg, thetaFourTorsionCase2Sub, e.apply_symm_apply]
      · left; exact e.apply_symm_apply _
      · right; left; rw [map_neg, thetaFourTorsionCase2Add, e.apply_symm_apply]
  refine ⟨fun P ↦ ?_, ⟨torsionRatSqrtSubfieldFourEquiv hrs hn hnsq hm hmsq hcop hmn hQ
    (thetaFourTorsionCase2Add hrs hn hm_eq hn_eq)
    ((hfiber _).mpr (Or.inr (Or.inr (Or.inl rfl))))⟩⟩
  rw [isOfFinAddOrder_ratSqrtSubfield_iff_two_nsmul hrs hn hnsq hm hmsq hcop hmn hQ P,
    two_nsmul_eq_zero_thetaCongruentCurve_iff hrs hn P, hfiber P]
  tauto

/-- **Quadratic torsion `2`-torsion criterion, Case (3)**: when neither Case (1) nor Case (2)
holds (and `T_{n,θ}(ℚ)` is killed by `2`), every torsion point of `E_{n,θ}(ℚ(√m))` satisfies
`2 • P = 0`. -/
theorem two_nsmul_eq_zero_of_torsion_thetaCongruentCurve_ratSqrtSubfield {r s : ℤ} {n m : ℕ}
    (hrs : IsRationalCosinePair r s) (hn : 0 < n) (hnsq : Squarefree n)
    (hm : 1 < m) (hmsq : Squarefree m) (hcop : Nat.Coprime m n)
    (hmn : m * n ∉ ({2, 3, 6} : Finset ℕ))
    (hQ : ∀ Q : (thetaCongruentCurve r s n).toAffine.Point, IsOfFinAddOrder Q → 2 • Q = 0)
    (hnot : ¬ (m = sqfreeCore (2 * r * (r - s)).toNat ∧
      (n = sqfreeCore (2 * r).toNat ∨ n = sqfreeCore (r - s).toNat)))
    {P : ((thetaCongruentCurve r s n).baseChange (Real.ratSqrtSubfield m)).toAffine.Point}
    (hP : IsOfFinAddOrder P) :
    2 • P = 0 := by
  rcases (isOfFinAddOrder_ratSqrtSubfield_iff_two_nsmul hrs hn hnsq hm hmsq hcop hmn hQ P).mp hP
    with h20 | h2pos
  · exact h20
  exfalso
  let K := Real.ratSqrtSubfield m
  let e := splitEquivTheta (F := K) r s n
  obtain ⟨h12, h13, h23⟩ := theta_roots_ne (F := K) hrs hn
  have hepos : 2 • e P = rootPoint₃ h13 h23 := by
    rw [← map_nsmul, h2pos, splitEquivTheta_thetaTwoTorsionPos]
  rw [rootPoint₃_def] at hepos
  obtain ⟨hsq1, hsq2, _⟩ := (exists_two_nsmul_eq_some_splitCubicCurve_iff
    (two_ne_zero (α := K)) h12 h13 h23 _).mp ⟨e P, hepos⟩
  set A := (2 * r).toNat
  set B := (r - s).toNat
  have hA_pos : 0 < A := by have := hrs.r_pos; omega
  have hB_pos : 0 < B := by have := hrs.r_sub_s_pos; omega
  have hAB_eq : (2 * r * (r - s)).toNat = A * B := by
    have hr := hrs.r_pos; have hrs' := hrs.r_sub_s_pos
    zify [A, B]; rw [Int.toNat_of_nonneg (by positivity), Int.toNat_of_nonneg (by omega),
      Int.toNat_of_nonneg (by omega)]
  have hcastA : (((r : K) - (s : K)) * (n : K)) - (-((r : K) + (s : K)) * (n : K)) =
      ((A * n : ℕ) : K) := by
    have hZ : 2 * r = (A : ℤ) := (Int.toNat_of_nonneg (by have := hrs.r_pos; omega)).symm
    have hK : 2 * (r : K) = (A : K) := by exact_mod_cast hZ
    push_cast; linear_combination (n : K) * hK
  have hcastB : (((r : K) - (s : K)) * (n : K)) - 0 = ((B * n : ℕ) : K) := by
    have hZ : r - s = (B : ℤ) := (Int.toNat_of_nonneg (by have := hrs.r_sub_s_pos; omega)).symm
    have hK : (r : K) - (s : K) = (B : K) := by exact_mod_cast hZ
    push_cast; linear_combination (n : K) * hK
  rw [hcastA, isSquare_natCast_ratSqrtSubfield_iff hm hmsq (Nat.mul_pos hA_pos hn)] at hsq1
  rw [hcastB, isSquare_natCast_ratSqrtSubfield_iff hm hmsq (Nat.mul_pos hB_pos hn)] at hsq2
  rcases hsq1 with hA1 | hAm <;> rcases hsq2 with hB1 | hBm
  · obtain ⟨h12Q, h13Q, h23Q⟩ := theta_roots_ne (F := ℚ) hrs hn
    have huQ : ((sqfreeRoot (A * n)) : ℚ) ^ 2 =
        (((r : ℚ) - (s : ℚ)) * (n : ℚ)) - (-((r : ℚ) + (s : ℚ)) * (n : ℚ)) := by
      have hfac := sqfreeRoot_sq_mul_sqfreeCore (A * n)
      rw [hA1, mul_one] at hfac
      have hZ : ((sqfreeRoot (A * n)) : ℤ) ^ 2 = 2 * r * (n : ℤ) := by
        have hA_Z : (A : ℤ) = 2 * r := Int.toNat_of_nonneg (by have := hrs.r_pos; omega)
        have : ((sqfreeRoot (A * n)) ^ 2 : ℤ) = (A : ℤ) * (n : ℤ) := by exact_mod_cast hfac
        rw [hA_Z] at this; exact this
      have hQ' : ((sqfreeRoot (A * n)) : ℚ) ^ 2 = 2 * (r : ℚ) * (n : ℚ) := by exact_mod_cast hZ
      linear_combination hQ'
    have hvQ : ((sqfreeRoot (B * n)) : ℚ) ^ 2 = (((r : ℚ) - (s : ℚ)) * (n : ℚ)) - 0 := by
      have hfac := sqfreeRoot_sq_mul_sqfreeCore (B * n)
      rw [hB1, mul_one] at hfac
      have hZ : ((sqfreeRoot (B * n)) : ℤ) ^ 2 = (r - s) * (n : ℤ) := by
        have hB_Z : (B : ℤ) = r - s := Int.toNat_of_nonneg (by have := hrs.r_sub_s_pos; omega)
        have : ((sqfreeRoot (B * n)) ^ 2 : ℤ) = (B : ℤ) * (n : ℤ) := by exact_mod_cast hfac
        rw [hB_Z] at this; exact this
      have hQ' : ((sqfreeRoot (B * n)) : ℚ) ^ 2 = ((r : ℚ) - (s : ℚ)) * (n : ℚ) := by
        exact_mod_cast hZ
      linear_combination hQ'
    let eQ : (thetaCongruentCurve r s n).toAffine.Point ≃+
        (splitCubic (-((r : ℚ) + (s : ℚ)) * (n : ℚ)) 0
          (((r : ℚ) - (s : ℚ)) * (n : ℚ))).toAffine.Point :=
      AddEquiv.cast (M := fun V : WeierstrassCurve ℚ ↦ V.toAffine.Point)
        (thetaCongruentCurve_eq_splitCubicCurve r s n)
    let P_rat := eQ.symm (halveRootPoint₃Add (two_ne_zero (α := ℚ)) h12Q h13Q h23Q huQ hvQ)
    have h2Prat : 2 • eQ P_rat = rootPoint₃ h13Q h23Q := by
      rw [eQ.apply_symm_apply]
      exact (two_nsmul_eq_rootPoint₃_iff_of_sq (two_ne_zero (α := ℚ)) h12Q h13Q h23Q huQ hvQ _).mpr
        (Or.inl rfl)
    have hfinPrat : IsOfFinAddOrder P_rat := by
      refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨4, by decide, eQ.injective ?_⟩
      rw [map_nsmul, map_zero, show 4 = 2 * 2 by rfl, mul_nsmul', h2Prat, two_nsmul_rootPoint₃]
    have h0 := congrArg eQ (hQ P_rat hfinPrat)
    rw [map_nsmul, map_zero, h2Prat] at h0
    exact rootPoint₃_ne_zero h13Q h23Q h0
  · have hm_core := sqfreeCore_mul_eq_of_sqfreeCore_eq_one_left hA_pos hB_pos hn hmsq hA1 hBm
    have hn_core : n = (sqfreeCore A) := by
      have := (sqfreeCore_mul_eq_one_iff hA_pos hn).mp hA1
      rw [sqfreeCore_of_squarefree hnsq] at this
      exact this.symm
    exact hnot ⟨by rw [hAB_eq, hm_core], Or.inl hn_core⟩
  · have hm_core : sqfreeCore (B * A) = m :=
      sqfreeCore_mul_eq_of_sqfreeCore_eq_one_left hB_pos hA_pos hn hmsq hB1 hAm
    rw [mul_comm] at hm_core
    have hn_core : n = (sqfreeCore B) := by
      have := (sqfreeCore_mul_eq_one_iff hB_pos hn).mp hB1
      rw [sqfreeCore_of_squarefree hnsq] at this
      exact this.symm
    exact hnot ⟨by rw [hAB_eq, hm_core], Or.inr hn_core⟩
  · exact not_both_sqfreeCore_eq_m hrs hn hnsq hm hmsq hcop hmn hAm hBm

/-- **Quadratic torsion classification, Case (3)**: when neither Case (1) nor Case (2) holds
(and `T_{n,θ}(ℚ)` is killed by `2`), `T_{n,θ}(ℚ(√m))` equals
`{0, (0, 0), (-(r + s)n, 0), ((r - s)n, 0)}` and is isomorphic to `ZMod 2 × ZMod 2`. -/
theorem torsion_thetaCongruentCurve_ratSqrtSubfield_case3 {r s : ℤ} {n m : ℕ}
    (hrs : IsRationalCosinePair r s) (hn : 0 < n) (hnsq : Squarefree n)
    (hm : 1 < m) (hmsq : Squarefree m) (hcop : Nat.Coprime m n)
    (hmn : m * n ∉ ({2, 3, 6} : Finset ℕ))
    (hQ : ∀ Q : (thetaCongruentCurve r s n).toAffine.Point, IsOfFinAddOrder Q → 2 • Q = 0)
    (hnot : ¬ (m = sqfreeCore (2 * r * (r - s)).toNat ∧
      (n = sqfreeCore (2 * r).toNat ∨ n = sqfreeCore (r - s).toNat))) :
    (∀ P : ((thetaCongruentCurve r s n).baseChange (Real.ratSqrtSubfield m)).toAffine.Point,
      IsOfFinAddOrder P ↔
        P = 0 ∨ P = thetaTwoTorsionZero hrs hn ∨ P = thetaTwoTorsionNeg hrs hn ∨
          P = thetaTwoTorsionPos hrs hn) ∧
      Nonempty (AddCommGroup.torsion
          ((thetaCongruentCurve r s n).baseChange (Real.ratSqrtSubfield m)).toAffine.Point ≃+
        ZMod 2 × ZMod 2) := by
  have helem : ∀ P : ((thetaCongruentCurve r s n).baseChange
      (Real.ratSqrtSubfield m)).toAffine.Point,
      IsOfFinAddOrder P ↔
        P = 0 ∨ P = thetaTwoTorsionZero hrs hn ∨ P = thetaTwoTorsionNeg hrs hn ∨
          P = thetaTwoTorsionPos hrs hn := by
    intro P
    rw [← two_nsmul_eq_zero_thetaCongruentCurve_iff hrs hn P]
    exact ⟨two_nsmul_eq_zero_of_torsion_thetaCongruentCurve_ratSqrtSubfield hrs hn hnsq hm hmsq
      hcop hmn hQ hnot, fun h2 ↦ isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, zero_lt_two, h2⟩⟩
  refine ⟨helem, ⟨?_⟩⟩
  let esub : AddCommGroup.torsion
      ((thetaCongruentCurve r s n).baseChange (Real.ratSqrtSubfield m)).toAffine.Point ≃+
      AddSubgroup.torsionBy
        ((thetaCongruentCurve r s n).baseChange (Real.ratSqrtSubfield m)).toAffine.Point 2 :=
    { toFun P := ⟨P.1, (ofNat_zsmul P.1 2).trans
        (two_nsmul_eq_zero_of_torsion_thetaCongruentCurve_ratSqrtSubfield hrs hn hnsq hm hmsq hcop
          hmn hQ hnot P.2)⟩
      invFun Q := ⟨Q.1, isOfFinAddOrder_iff_nsmul_eq_zero.mpr
        ⟨2, zero_lt_two, (ofNat_zsmul Q.1 2).symm.trans Q.2⟩⟩
      left_inv P := Subtype.ext rfl
      right_inv Q := Subtype.ext rfl
      map_add' P Q := Subtype.ext rfl }
  exact esub.trans (twoTorsionThetaCongruentCurveAddEquiv hrs hn)

private lemma dvd_of_squarefree_of_dvd_sq {n v : ℕ} (hnsq : Squarefree n) (h : n ∣ v ^ 2) :
    n ∣ v := by
  rcases eq_or_ne v 0 with rfl | hv
  · exact dvd_zero n
  obtain ⟨k, hk⟩ := h
  obtain ⟨c, rfl⟩ := hnsq.dvd_of_squarefree_of_mul_dvd_mul_left (d := v) (x := k)
    ⟨1, by linear_combination -hk⟩
  exact ⟨c, Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hv) (by linear_combination hk)⟩

/-- For squarefree `n ∉ {1, 2, 3, 6}` coprime to squarefree `m > 1` with `mn ∉ {2, 3, 6}`, every
torsion point of `E_{n,θ}(ℚ(√m))` satisfies `2 • P = 0` (even without assuming
`m ≠ sqf(2r(r - s))`, since `gcd(m, n) = 1` and `m = sqf(2r(r - s))` force `n ∈ {1, 2}` in Cases
(1) and (2)). -/
theorem two_nsmul_eq_zero_of_torsion_thetaCongruentCurve_ratSqrtSubfield_of_not_mem
    {r s : ℤ} {n m : ℕ} (hrs : IsRationalCosinePair r s) (hn : 0 < n) (hnsq : Squarefree n)
    (hn_not : n ∉ ({1, 2, 3, 6} : Finset ℕ)) (hm : 1 < m) (hmsq : Squarefree m)
    (hcop : Nat.Coprime m n) (hmn : m * n ∉ ({2, 3, 6} : Finset ℕ))
    {P : ((thetaCongruentCurve r s n).baseChange (Real.ratSqrtSubfield m)).toAffine.Point}
    (hP : IsOfFinAddOrder P) :
    2 • P = 0 := by
  have hQ : ∀ Q : (thetaCongruentCurve r s n).toAffine.Point, IsOfFinAddOrder Q → 2 • Q = 0 :=
    fun _ hQfin ↦
      two_nsmul_eq_zero_of_torsion_thetaCongruentCurve_of_not_mem hrs hn hnsq hn_not hQfin
  refine two_nsmul_eq_zero_of_torsion_thetaCongruentCurve_ratSqrtSubfield hrs hn hnsq hm hmsq hcop
    hmn hQ ?_ hP
  rintro ⟨hm_eq, hn_case⟩
  set A := (2 * r).toNat
  set B := (r - s).toNat
  have hA_pos : 0 < A := by have := hrs.r_pos; omega
  have hB_pos : 0 < B := by have := hrs.r_sub_s_pos; omega
  have hAB_eq : (2 * r * (r - s)).toNat = A * B := by
    have hr := hrs.r_pos; have hrs' := hrs.r_sub_s_pos
    zify [A, B]; rw [Int.toNat_of_nonneg (by positivity), Int.toNat_of_nonneg (by omega),
      Int.toNat_of_nonneg (by omega)]
  rw [hAB_eq] at hm_eq
  have hdvd_both : n ∣ A ∧ n ∣ B := by
    rcases hn_case with hnA | hnB
    · obtain ⟨_, hBn⟩ := sqfreeCore_mul_eq_of_sqfreeCore_prod hA_pos hB_pos hn hnsq hmsq hm_eq hnA
      have hdA : n ∣ A := ⟨(sqfreeRoot A) ^ 2, by
        have := sqfreeRoot_sq_mul_sqfreeCore A; rw [← hnA] at this; linarith⟩
      have hBn_fac := sqfreeRoot_sq_mul_sqfreeCore (B * n)
      rw [hBn] at hBn_fac
      have hn_dvd_v2 : n ∣ (sqfreeRoot (B * n)) ^ 2 :=
        hcop.symm.dvd_of_dvd_mul_right ⟨B, by linarith⟩
      obtain ⟨c, hc⟩ := dvd_of_squarefree_of_dvd_sq hnsq hn_dvd_v2
      refine ⟨hdA, ⟨c ^ 2 * m, ?_⟩⟩
      apply Nat.eq_of_mul_eq_mul_right hn
      calc B * n = (sqfreeRoot (B * n)) ^ 2 * m := hBn_fac.symm
        _ = (n * c) ^ 2 * m := by rw [hc]
        _ = n * (c ^ 2 * m) * n := by ring
    · have hm_eq' : m = sqfreeCore (B * A) := by rwa [mul_comm]
      obtain ⟨_, hAn⟩ := sqfreeCore_mul_eq_of_sqfreeCore_prod hB_pos hA_pos hn hnsq hmsq hm_eq' hnB
      have hdB : n ∣ B := ⟨(sqfreeRoot B) ^ 2, by
        have := sqfreeRoot_sq_mul_sqfreeCore B; rw [← hnB] at this; linarith⟩
      have hAn_fac := sqfreeRoot_sq_mul_sqfreeCore (A * n)
      rw [hAn] at hAn_fac
      have hn_dvd_u2 : n ∣ (sqfreeRoot (A * n)) ^ 2 :=
        hcop.symm.dvd_of_dvd_mul_right ⟨A, by linarith⟩
      obtain ⟨c, hc⟩ := dvd_of_squarefree_of_dvd_sq hnsq hn_dvd_u2
      refine ⟨⟨c ^ 2 * m, ?_⟩, hdB⟩
      apply Nat.eq_of_mul_eq_mul_right hn
      calc A * n = (sqfreeRoot (A * n)) ^ 2 * m := hAn_fac.symm
        _ = (n * c) ^ 2 * m := by rw [hc]
        _ = n * (c ^ 2 * m) * n := by ring
  rcases mem_one_or_two_of_dvd_two_mul_r_and_r_sub_s hrs hn hnsq hdvd_both.1 hdvd_both.2 with
    rfl | rfl <;> exact hn_not (by decide)

/-- Direct specialization of `torsion_thetaCongruentCurve_ratSqrtSubfield_case3` for squarefree
`n ∉ {1, 2, 3, 6}`: `T_{n,θ}(ℚ(√m))` equals `E_{n,θ}[2](ℚ(√m))` and is isomorphic to
`ZMod 2 × ZMod 2`. -/
theorem torsion_thetaCongruentCurve_ratSqrtSubfield_of_not_mem
    {r s : ℤ} {n m : ℕ} (hrs : IsRationalCosinePair r s) (hn : 0 < n) (hnsq : Squarefree n)
    (hn_not : n ∉ ({1, 2, 3, 6} : Finset ℕ)) (hm : 1 < m) (hmsq : Squarefree m)
    (hcop : Nat.Coprime m n) (hmn : m * n ∉ ({2, 3, 6} : Finset ℕ)) :
    (∀ P : ((thetaCongruentCurve r s n).baseChange (Real.ratSqrtSubfield m)).toAffine.Point,
      IsOfFinAddOrder P ↔
        P = 0 ∨ P = thetaTwoTorsionZero hrs hn ∨ P = thetaTwoTorsionNeg hrs hn ∨
          P = thetaTwoTorsionPos hrs hn) ∧
      Nonempty (AddCommGroup.torsion
          ((thetaCongruentCurve r s n).baseChange (Real.ratSqrtSubfield m)).toAffine.Point ≃+
        ZMod 2 × ZMod 2) := by
  have helem : ∀ P : ((thetaCongruentCurve r s n).baseChange
      (Real.ratSqrtSubfield m)).toAffine.Point,
      IsOfFinAddOrder P ↔
        P = 0 ∨ P = thetaTwoTorsionZero hrs hn ∨ P = thetaTwoTorsionNeg hrs hn ∨
          P = thetaTwoTorsionPos hrs hn := by
    intro P
    rw [← two_nsmul_eq_zero_thetaCongruentCurve_iff hrs hn P]
    exact ⟨two_nsmul_eq_zero_of_torsion_thetaCongruentCurve_ratSqrtSubfield_of_not_mem hrs hn hnsq
      hn_not hm hmsq hcop hmn, fun h2 ↦ isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, zero_lt_two, h2⟩⟩
  refine ⟨helem, ⟨?_⟩⟩
  let esub : AddCommGroup.torsion
      ((thetaCongruentCurve r s n).baseChange (Real.ratSqrtSubfield m)).toAffine.Point ≃+
      AddSubgroup.torsionBy
        ((thetaCongruentCurve r s n).baseChange (Real.ratSqrtSubfield m)).toAffine.Point 2 :=
    { toFun P := ⟨P.1, (ofNat_zsmul P.1 2).trans
        (two_nsmul_eq_zero_of_torsion_thetaCongruentCurve_ratSqrtSubfield_of_not_mem hrs hn hnsq
          hn_not hm hmsq hcop hmn P.2)⟩
      invFun Q := ⟨Q.1, isOfFinAddOrder_iff_nsmul_eq_zero.mpr
        ⟨2, zero_lt_two, (ofNat_zsmul Q.1 2).symm.trans Q.2⟩⟩
      left_inv P := Subtype.ext rfl
      right_inv Q := Subtype.ext rfl
      map_add' P Q := Subtype.ext rfl }
  exact esub.trans (twoTorsionThetaCongruentCurveAddEquiv hrs hn)

end QuadraticTorsionClassification

/-! ### Inhabitation witnesses and counterexamples for Proposition 3.1 -/

section CounterexamplesAndInhabitation

/-- Intended-domain inhabitation witness for Case (1) of `\label{p1}`: at
`(r, s, n, m) = (8, 3, 1, 5)`, all hypotheses of
`torsion_thetaCongruentCurve_ratSqrtSubfield_case1` hold simultaneously (`m = 5 = sqf(80)`,
`n = 1 = sqf(16)`, `T_{1,θ}(ℚ) ⊆ E[2]`), yielding `T_{1,θ}(ℚ(√5)) ≃+ ZMod 2 × ZMod 4`. -/
theorem nonvacuity_prop31_case1 :
    ∃ (r s : ℤ) (n m : ℕ),
      IsRationalCosinePair r s ∧ 0 < n ∧ Squarefree n ∧ 1 < m ∧ Squarefree m ∧
        Nat.Coprime m n ∧ m * n ∉ ({2, 3, 6} : Finset ℕ) ∧
        (∀ Q : (thetaCongruentCurve r s n).toAffine.Point, IsOfFinAddOrder Q → 2 • Q = 0) ∧
        m = sqfreeCore (2 * r * (r - s)).toNat ∧ n = sqfreeCore (2 * r).toNat ∧
        Nonempty (AddCommGroup.torsion
          ((thetaCongruentCurve r s n).baseChange (Real.ratSqrtSubfield m)).toAffine.Point ≃+
          ZMod 2 × ZMod 4) := by
  have hrs : IsRationalCosinePair 8 3 :=
    isRationalCosinePair_iff.mpr ⟨by norm_num, by norm_num, ⟨2, -5, by norm_num⟩⟩
  have hmsq : Squarefree (5 : ℕ) := (by decide : Nat.Prime 5).squarefree
  have hm_eq : (5 : ℕ) = sqfreeCore (2 * (8 : ℤ) * (8 - 3)).toNat :=
    (sqfreeCore_eq_of_sq_mul_squarefree hmsq (b := 4) (by decide) (by norm_num)).symm
  have hn_eq : (1 : ℕ) = sqfreeCore (2 * (8 : ℤ)).toNat :=
    (sqfreeCore_eq_of_sq_mul_squarefree squarefree_one (b := 4) (by decide) (by norm_num)).symm
  have hQ : ∀ Q : (thetaCongruentCurve 8 3 1).toAffine.Point, IsOfFinAddOrder Q → 2 • Q = 0 := by
    have hnot8 : ¬ IsFujiwaraEightTorsionParam 8 3 1 := by
      rw [isFujiwaraEightTorsionParam_iff]
      rintro ⟨a, b, ha, hb, _, hpar, ⟨_, hr_eq, _, _, _⟩ | ⟨h2, _⟩⟩
      · have hab : ((a : ℤ) * b) ^ 4 = 1 :=
          mul_left_cancel₀ (by decide : (8 : ℤ) ≠ 0) (by
            calc (8 : ℤ) * ((a : ℤ) * b) ^ 4 = 8 * (a : ℤ) ^ 4 * (b : ℤ) ^ 4 := by ring
              _ = 8 * 1 := by rw [← hr_eq]; norm_num)
        have hle : a * b ≤ 1 := by
          by_contra hgt; push Not at hgt
          have : (2 : ℤ) ^ 4 ≤ ((a : ℤ) * b) ^ 4 :=
            pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hgt) 4
          linarith
        have ha1 : a = 1 ∧ b = 1 := by
          have : a ≤ 1 := by nlinarith
          have : b ≤ 1 := by nlinarith
          omega
        rcases ha1 with ⟨rfl, rfl⟩
        exact hpar rfl
      · exact absurd h2 (by decide)
    have hnot6 : ¬ IsFujiwaraSixTorsionParam 8 3 1 := by
      rw [isFujiwaraSixTorsionParam_iff]
      rintro ⟨u, v, hv, huv, _, ⟨_, h2r, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨h6, _⟩⟩
      · have hle : u - v ≤ 2 := by
          by_contra hgt; push Not at hgt
          have h1 : (3 : ℤ) ^ 3 ≤ ((u : ℤ) - v) ^ 3 :=
            pow_le_pow_left₀ (by norm_num) (by omega) 3
          have h2 : (4 : ℤ) ≤ (u : ℤ) + v := by omega
          nlinarith
        have huv1 : u = 3 ∧ v = 1 := by omega
        rcases huv1 with ⟨rfl, rfl⟩
        norm_num at h2r
      · exact absurd h2 (by decide)
      · exact absurd h3 (by decide)
      · exact absurd h6 (by decide)
    have hnot4 : ¬ IsFujiwaraFourTorsionParam 8 3 1 := by
      rw [isFujiwaraFourTorsionParam_iff]
      rintro ⟨_, ⟨_, _, ⟨c, hc⟩⟩ | ⟨h2, _⟩⟩
      · have hc0 : 0 ≤ |c| := abs_nonneg c
        have hcsq : |c| * |c| = 5 := by rw [← abs_mul, ← hc]; norm_num
        have hlt : |c| < 3 := by nlinarith
        interval_cases |c| <;> omega
      · exact absurd h2 (by decide)
    obtain ⟨e⟩ := (torsion_thetaCongruentCurve_addEquiv_zmod_two_prod_zmod_two_iff hrs
      (by decide) squarefree_one).mpr ⟨hnot8, hnot6, hnot4⟩
    intro Q hQfin
    have hz2 : ∀ x : ZMod 2, 2 • x = 0 := by decide
    have h2e : 2 • e ⟨Q, hQfin⟩ = 0 := by
      rcases e ⟨Q, hQfin⟩ with ⟨a, b⟩
      exact Prod.ext (hz2 a) (hz2 b)
    rw [← map_nsmul] at h2e
    exact congrArg Subtype.val (e.injective (h2e.trans (map_zero e).symm))
  have hcase1 := torsion_thetaCongruentCurve_ratSqrtSubfield_case1 hrs (by decide) squarefree_one
    (by decide) hmsq (by decide) (by decide) hQ hm_eq hn_eq
  exact ⟨8, 3, 1, 5, hrs, by decide, squarefree_one, by decide, hmsq, by decide, by decide, hQ,
    hm_eq, hn_eq, hcase1.2⟩

/-- Counterexample (proved under standard Lean axioms) to the printed `(nh)^2 ± nd√m` abscissa in
`\label{p1}`(1) (lines 293–294): at `(r, s, n, m) = (8, 3, 1, 5)`, all Case (1) conditions hold and
`thetaFourTorsionCase1Add` gives an explicit order-`4` point over `ℚ(√5)` at abscissa
`(r - s)n + nd√m = 5 + 4√5`, whereas the printed abscissa `(nh)^2 + nd√m = 16 + 4√5` admits no
point on `E_{1,θ}(ℚ(√5))`. -/
theorem exists_counterexample_prop31_case1_printed_xcoord :
    ∃ (r s : ℤ) (n m : ℕ),
      IsRationalCosinePair r s ∧ 0 < n ∧ Squarefree n ∧ 1 < m ∧ Squarefree m ∧
        Nat.Coprime m n ∧ m * n ∉ ({2, 3, 6} : Finset ℕ) ∧
        m = sqfreeCore (2 * r * (r - s)).toNat ∧ n = sqfreeCore (2 * r).toNat ∧
        (∃ P : ((thetaCongruentCurve r s n).baseChange (Real.ratSqrtSubfield m)).toAffine.Point,
          addOrderOf P = 4) ∧
        ¬ ∃ y : Real.ratSqrtSubfield m,
          ((thetaCongruentCurve r s n).baseChange (Real.ratSqrtSubfield m)).toAffine.Equation
            (((n : Real.ratSqrtSubfield m) *
                (sqfreeRoot (2 * r).toNat : Real.ratSqrtSubfield m)) ^ 2 +
              (n : Real.ratSqrtSubfield m) *
                (sqfreeRoot (2 * r * (r - s)).toNat : Real.ratSqrtSubfield m) *
                ratSqrtGen m) y := by
  have hrs : IsRationalCosinePair 8 3 :=
    isRationalCosinePair_iff.mpr ⟨by norm_num, by norm_num, ⟨2, -5, by norm_num⟩⟩
  have hmsq : Squarefree (5 : ℕ) := (by decide : Nat.Prime 5).squarefree
  have hm_eq : (5 : ℕ) = sqfreeCore (2 * (8 : ℤ) * (8 - 3)).toNat :=
    (sqfreeCore_eq_of_sq_mul_squarefree hmsq (b := 4) (by decide) (by norm_num)).symm
  have hn_eq : (1 : ℕ) = sqfreeCore (2 * (8 : ℤ)).toNat :=
    (sqfreeCore_eq_of_sq_mul_squarefree squarefree_one (b := 4) (by decide) (by norm_num)).symm
  let P₄ := thetaFourTorsionCase1Add (r := 8) (s := 3) (n := 1) (m := 5) hrs (by decide)
    hm_eq hn_eq
  have h2P₄ : 2 • P₄ = thetaTwoTorsionPos (F := Real.ratSqrtSubfield 5) (n := 1) hrs
      (by decide) := by
    have h12 := (theta_roots_ne (F := Real.ratSqrtSubfield 5) (n := 1) hrs (by decide)).1
    have h13 := (theta_roots_ne (F := Real.ratSqrtSubfield 5) (n := 1) hrs (by decide)).2.1
    have h23 := (theta_roots_ne (F := Real.ratSqrtSubfield 5) (n := 1) hrs (by decide)).2.2
    have hu := (case1_roots_sq hrs hm_eq hn_eq).2.1
    have hv := (case1_roots_sq hrs hm_eq hn_eq).2.2.1
    apply (splitEquivTheta (F := Real.ratSqrtSubfield 5) 8 3 1).injective
    rw [map_nsmul, splitEquivTheta_thetaTwoTorsionPos]
    exact (two_nsmul_eq_rootPoint₃_iff_of_sq (two_ne_zero (α := Real.ratSqrtSubfield 5))
      h12 h13 h23 hu hv _).mpr (Or.inl (by
        dsimp only [P₄]
        rw [thetaFourTorsionCase1Add, AddEquiv.apply_symm_apply]))
  have hord4 : addOrderOf P₄ = 4 := by
    have h2ne : 2 • P₄ ≠ 0 := h2P₄ ▸ thetaTwoTorsionPos_ne_zero hrs (by decide)
    have h4eq : 4 • P₄ = 0 := by
      have hpos2 :
          2 • thetaTwoTorsionPos (F := Real.ratSqrtSubfield 5) (n := 1) hrs (by decide) = 0 :=
        (two_nsmul_eq_zero_thetaCongruentCurve_iff hrs (by decide) _).mpr
          (Or.inr (Or.inr (Or.inr rfl)))
      rw [show 4 = 2 * 2 by rfl, mul_nsmul', h2P₄, hpos2]
    refine (addOrderOf_eq_iff (by decide)).mpr ⟨h4eq, fun k hk hk0 ↦ ?_⟩
    interval_cases k
    · exact fun h1 ↦ h2ne (by rw [one_nsmul] at h1; rw [h1, smul_zero])
    · exact h2ne
    · intro h3
      have hP0 : P₄ = 0 := by
        calc P₄ = 3 • P₄ + P₄ := by rw [h3, zero_add]
          _ = 4 • P₄ := by rw [show 4 = 3 + 1 by rfl, add_nsmul, one_nsmul]
          _ = 0 := h4eq
      exact h2ne (by rw [hP0, smul_zero])
  refine ⟨8, 3, 1, 5, hrs, by decide, squarefree_one, by decide, hmsq, by decide, by decide,
    hm_eq, hn_eq, ⟨P₄, hord4⟩, ?_⟩
  rintro ⟨y, hy⟩
  rw [equation_baseChange_thetaCongruentCurve_iff] at hy
  have hh_val : sqfreeRoot (2 * (8 : ℤ)).toNat = 4 :=
    sqfreeRoot_eq_of_sq_mul_squarefree squarefree_one (a := 1) (b := 4) (by norm_num)
  have hd_val : sqfreeRoot (2 * (8 : ℤ) * (8 - 3)).toNat = 4 :=
    sqfreeRoot_eq_of_sq_mul_squarefree hmsq (a := 5) (b := 4) (by norm_num)
  rw [hh_val, hd_val] at hy
  let K := Real.ratSqrtSubfield 5
  have hd5 : ¬ IsSquare (5 : ℕ) := not_isSquare_of_one_lt_of_squarefree (by decide) hmsq
  let σ := ratSqrtConjAlgEquiv hd5
  have hsq5 : (ratSqrtGen 5) ^ 2 = (5 : K) := ratSqrtGen_sq 5
  have hy1 : y ^ 2 =
      ((16 : K) + 4 * ratSqrtGen 5) * ((27 : K) + 4 * ratSqrtGen 5) *
        ((11 : K) + 4 * ratSqrtGen 5) := by
    push_cast at hy
    linear_combination hy
  have hy2 : (σ y) ^ 2 =
      ((16 : K) - 4 * ratSqrtGen 5) * ((27 : K) - 4 * ratSqrtGen 5) *
        ((11 : K) - 4 * ratSqrtGen 5) := by
    have h := congrArg σ hy1
    simp only [σ, map_pow, map_mul, map_add, map_ofNat, ratSqrtConjAlgEquiv_ratSqrtGen hd5] at h
    linear_combination h
  have hfix : σ (y * σ y) = y * σ y := by
    rw [map_mul, ratSqrtConjAlgEquiv_apply_apply, mul_comm]
  obtain ⟨q, hq⟩ := (ratSqrtConjAlgEquiv_eq_self_iff hd5 (y * σ y)).mp hfix
  have hqK : (q : K) = y * σ y := hq
  have hnorm_K : ((q : K)) ^ 2 = (4683184 : K) := by
    calc ((q : K)) ^ 2 = y ^ 2 * (σ y) ^ 2 := by rw [hqK, mul_pow]
      _ = ((16 + 4 * ratSqrtGen 5) * (16 - 4 * ratSqrtGen 5)) *
            ((27 + 4 * ratSqrtGen 5) * (27 - 4 * ratSqrtGen 5)) *
            ((11 + 4 * ratSqrtGen 5) * (11 - 4 * ratSqrtGen 5)) := by rw [hy1, hy2]; ring
      _ = (256 - 16 * (ratSqrtGen 5) ^ 2) * (729 - 16 * (ratSqrtGen 5) ^ 2) *
            (121 - 16 * (ratSqrtGen 5) ^ 2) := by ring
      _ = (4683184 : K) := by rw [hsq5]; norm_num
  have hq_sq : q ^ 2 = 4683184 := by exact_mod_cast hnorm_K
  have hZ : q.num ^ 2 = 4683184 * (q.den : ℤ) ^ 2 := by
    have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have h1 : (q.num : ℚ) ^ 2 / (q.den : ℚ) ^ 2 = 4683184 := by
      rwa [← div_pow, Rat.num_div_den]
    have h2 : (q.num : ℚ) ^ 2 = 4683184 * (q.den : ℚ) ^ 2 :=
      (div_eq_iff (pow_ne_zero 2 hden)).mp h1
    exact_mod_cast h2
  have : Fact (Nat.Prime 41) := ⟨by decide⟩
  have hnum_mod : (q.num : ZMod 41) = 0 := by
    have hmod : (q.num : ZMod 41) ^ 2 = 0 := by
      have h := congrArg (Int.cast : ℤ → ZMod 41) hZ
      push_cast at h
      have h41 : (4683184 : ZMod 41) = 0 := by
        rw [show (4683184 : ZMod 41) = ((4683184 : ℕ) : ZMod 41) by norm_num,
          ZMod.natCast_eq_zero_iff]
        norm_num
      rw [h41, zero_mul] at h
      exact h
    exact sq_eq_zero_iff.mp hmod
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd q.num 41).mp hnum_mod
  have hcZ : 41 * c ^ 2 = 114224 * (q.den : ℤ) ^ 2 := by
    have h1 : 41 * (41 * c ^ 2) = 41 * (114224 * (q.den : ℤ) ^ 2) := by
      rw [hc] at hZ
      linear_combination hZ
    omega
  have hden_mod : (q.den : ZMod 41) = 0 := by
    have h := congrArg (Int.cast : ℤ → ZMod 41) hcZ
    push_cast at h
    have h0 : (41 : ZMod 41) = 0 := by
      rw [show (41 : ZMod 41) = ((41 : ℕ) : ZMod 41) by norm_num, ZMod.natCast_self]
    have hne : (114224 : ZMod 41) ≠ 0 := by
      rw [show (114224 : ZMod 41) = ((114224 : ℕ) : ZMod 41) by norm_num,
        ne_eq, ZMod.natCast_eq_zero_iff]
      norm_num
    rw [h0, zero_mul] at h
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h.symm).resolve_left hne)
  have h41_den : 41 ∣ q.den := (ZMod.natCast_eq_zero_iff q.den 41).mp hden_mod
  have h41_num : 41 ∣ q.num.natAbs :=
    Int.natCast_dvd.mp ⟨c, hc⟩
  have h41_gcd : 41 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd h41_num h41_den
  rw [q.reduced] at h41_gcd
  omega

/-- Intended-domain inhabitation witness for Case (2) of `\label{p1}`: at
`(r, s, n, m) = (5, 1, 1, 10)`, all hypotheses of
`torsion_thetaCongruentCurve_ratSqrtSubfield_case2` hold simultaneously (`m = 10 = sqf(40)`,
`n = 1 = sqf(4)`, `T_{1,θ}(ℚ) ⊆ E[2]`), yielding `T_{1,θ}(ℚ(√10)) ≃+ ZMod 2 × ZMod 4`. -/
theorem nonvacuity_prop31_case2 :
    ∃ (r s : ℤ) (n m : ℕ),
      IsRationalCosinePair r s ∧ 0 < n ∧ Squarefree n ∧ 1 < m ∧ Squarefree m ∧
        Nat.Coprime m n ∧ m * n ∉ ({2, 3, 6} : Finset ℕ) ∧
        (∀ Q : (thetaCongruentCurve r s n).toAffine.Point, IsOfFinAddOrder Q → 2 • Q = 0) ∧
        m = sqfreeCore (2 * r * (r - s)).toNat ∧ n = sqfreeCore (r - s).toNat ∧
        Nonempty (AddCommGroup.torsion
          ((thetaCongruentCurve r s n).baseChange (Real.ratSqrtSubfield m)).toAffine.Point ≃+
          ZMod 2 × ZMod 4) := by
  have hrs : IsRationalCosinePair 5 1 :=
    isRationalCosinePair_iff.mpr ⟨by norm_num, by norm_num, ⟨0, 1, by norm_num⟩⟩
  have hmsq : Squarefree (10 : ℕ) :=
    Nat.squarefree_mul_iff.mpr
      ⟨by decide, Nat.prime_two.squarefree, (by decide : Nat.Prime 5).squarefree⟩
  have hm_eq : (10 : ℕ) = sqfreeCore (2 * (5 : ℤ) * (5 - 1)).toNat :=
    (sqfreeCore_eq_of_sq_mul_squarefree hmsq (b := 2) (by decide) (by norm_num)).symm
  have hn_eq : (1 : ℕ) = sqfreeCore ((5 : ℤ) - 1).toNat :=
    (sqfreeCore_eq_of_sq_mul_squarefree squarefree_one (b := 2) (by decide) (by norm_num)).symm
  have hQ : ∀ Q : (thetaCongruentCurve 5 1 1).toAffine.Point, IsOfFinAddOrder Q → 2 • Q = 0 := by
    have hnot8 : ¬ IsFujiwaraEightTorsionParam 5 1 1 := by
      rw [isFujiwaraEightTorsionParam_iff]
      rintro ⟨a, b, _, _, _, _, ⟨_, hr_eq, _⟩ | ⟨h2, _⟩⟩
      · have h8 : (8 : ℤ) ∣ 5 := ⟨(a : ℤ) ^ 4 * b ^ 4, by linarith⟩
        norm_num at h8
      · exact absurd h2 (by decide)
    have hnot6 : ¬ IsFujiwaraSixTorsionParam 5 1 1 := by
      rw [isFujiwaraSixTorsionParam_iff]
      rintro ⟨u, v, hv, huv, _, ⟨_, h2r, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨h6, _⟩⟩
      · have h1 : (2 : ℤ) ^ 3 ≤ ((u : ℤ) - v) ^ 3 :=
          pow_le_pow_left₀ (by norm_num) (by omega) 3
        have h2 : (4 : ℤ) ≤ (u : ℤ) + v := by omega
        nlinarith
      · exact absurd h2 (by decide)
      · exact absurd h3 (by decide)
      · exact absurd h6 (by decide)
    have hnot4 : ¬ IsFujiwaraFourTorsionParam 5 1 1 := by
      rw [isFujiwaraFourTorsionParam_iff]
      rintro ⟨_, ⟨_, ⟨c, hc⟩, _⟩ | ⟨h2, _⟩⟩
      · have hc0 : 0 ≤ |c| := abs_nonneg c
        have hcsq : |c| * |c| = 10 := by rw [← abs_mul, ← hc]; norm_num
        have hlt : |c| < 4 := by nlinarith
        interval_cases |c| <;> omega
      · exact absurd h2 (by decide)
    obtain ⟨e⟩ := (torsion_thetaCongruentCurve_addEquiv_zmod_two_prod_zmod_two_iff hrs
      (by decide) squarefree_one).mpr ⟨hnot8, hnot6, hnot4⟩
    intro Q hQfin
    have hz2 : ∀ x : ZMod 2, 2 • x = 0 := by decide
    have h2e : 2 • e ⟨Q, hQfin⟩ = 0 := by
      rcases e ⟨Q, hQfin⟩ with ⟨a, b⟩
      exact Prod.ext (hz2 a) (hz2 b)
    rw [← map_nsmul] at h2e
    exact congrArg Subtype.val (e.injective (h2e.trans (map_zero e).symm))
  have hcase2 := torsion_thetaCongruentCurve_ratSqrtSubfield_case2 hrs (by decide) squarefree_one
    (by decide) hmsq (by decide) (by decide) hQ hm_eq hn_eq
  exact ⟨5, 1, 1, 10, hrs, by decide, squarefree_one, by decide, hmsq, by decide, by decide, hQ,
    hm_eq, hn_eq, hcase2.2⟩

/-- Counterexample to `\label{p1}`(3) when the rational `2`-torsion condition `T_{n,θ}(ℚ) ⊆ E[2]`
(used on line 312 of the proof) is omitted from the statement: at `(r, s, n, m) = (2, 1, 1, 5)`,
all printed hypotheses hold (`m = 5 > 1` squarefree, `n = 1` squarefree, `gcd(5, 1) = 1`,
`5 * 1 ∉ {2, 3, 6}`, `m = 5 ≠ 1 = sqf(2r(r - s))`), yet `(3, 6) ∈ E_{1,π/3}(ℚ(√5))` has finite
order `4` (`4 • P = 0` and `2 • P = (1, 0) ≠ 0`). -/
theorem exists_counterexample_prop31_without_rational_two_torsion :
    ∃ (r s : ℤ) (n m : ℕ) (hrs : IsRationalCosinePair r s) (hn : 0 < n),
      Squarefree n ∧ 1 < m ∧ Squarefree m ∧ Nat.Coprime m n ∧
        m * n ∉ ({2, 3, 6} : Finset ℕ) ∧
        m ≠ sqfreeCore (2 * r * (r - s)).toNat ∧
        ∃ P : ((thetaCongruentCurve r s n).baseChange (Real.ratSqrtSubfield m)).toAffine.Point,
          P.xCoord = 3 ∧ P.yCoord = 6 ∧ IsOfFinAddOrder P ∧ 2 • P ≠ 0 ∧
          P ∉ ({0, thetaTwoTorsionZero hrs hn, thetaTwoTorsionNeg hrs hn,
            thetaTwoTorsionPos hrs hn} : Set _) := by
  have hrs : IsRationalCosinePair 2 1 :=
    isRationalCosinePair_iff.mpr ⟨by norm_num, by norm_num, ⟨1, -1, by norm_num⟩⟩
  have hn : (0 : ℕ) < 1 := by decide
  have hmsq : Squarefree (5 : ℕ) := (by decide : Nat.Prime 5).squarefree
  have hm_ne : (5 : ℕ) ≠ sqfreeCore (2 * (2 : ℤ) * (2 - 1)).toNat := by
    have hcore : sqfreeCore (2 * (2 : ℤ) * (2 - 1)).toNat = 1 :=
      sqfreeCore_eq_of_sq_mul_squarefree squarefree_one (b := 2) (by decide) (by norm_num)
    omega
  set K := Real.ratSqrtSubfield 5
  set e := splitEquivTheta (F := K) 2 1 1
  obtain ⟨h12, h13, h23⟩ := theta_roots_ne (F := K) hrs hn
  have hu : (2 : K) ^ 2 = (((2 : ℤ) : K) - ((1 : ℤ) : K)) * ((1 : ℕ) : K) -
      (-(((2 : ℤ) : K) + ((1 : ℤ) : K)) * ((1 : ℕ) : K)) := by norm_num
  have hv : (1 : K) ^ 2 = (((2 : ℤ) : K) - ((1 : ℤ) : K)) * ((1 : ℕ) : K) - 0 := by norm_num
  let P : ((thetaCongruentCurve 2 1 1).baseChange K).toAffine.Point :=
    e.symm (halveRootPoint₃Add (two_ne_zero (α := K)) h12 h13 h23 hu hv)
  have hxP : P.xCoord = 3 := by
    have hx := xCoord_splitEquivTheta (F := K) 2 1 1 P
    rw [ e.apply_symm_apply, xCoord_halveRootPoint₃Add] at hx
    exact hx.symm.trans (by norm_num)
  have hyP : P.yCoord = 6 := by
    have hy := yCoord_splitEquivTheta (F := K) 2 1 1 P
    rw [e.apply_symm_apply, yCoord_halveRootPoint₃Add] at hy
    exact hy.symm.trans (by norm_num)
  have h2P : 2 • P = thetaTwoTorsionPos (F := K) hrs hn := by
    apply e.injective
    rw [map_nsmul, e.apply_symm_apply, splitEquivTheta_thetaTwoTorsionPos hrs hn]
    exact (two_nsmul_eq_rootPoint₃_iff_of_sq (two_ne_zero (α := K)) h12 h13 h23 hu hv _).mpr
      (Or.inl rfl)
  have h2pos_zero : 2 • thetaTwoTorsionPos (F := K) hrs hn = 0 :=
    (two_nsmul_eq_zero_thetaCongruentCurve_iff hrs hn _).mpr (Or.inr (Or.inr (Or.inr rfl)))
  have hfinP : IsOfFinAddOrder P :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨4, by decide, by
      rw [show 4 = 2 * 2 by rfl, mul_nsmul', h2P, h2pos_zero]⟩
  have h2P_ne : 2 • P ≠ 0 := h2P ▸ thetaTwoTorsionPos_ne_zero hrs hn
  have hnot_mem : P ∉ ({0, thetaTwoTorsionZero hrs hn, thetaTwoTorsionNeg hrs hn,
      thetaTwoTorsionPos hrs hn} : Set _) := by
    intro hmem
    exact h2P_ne ((two_nsmul_eq_zero_thetaCongruentCurve_iff hrs hn P).mpr hmem)
  exact ⟨2, 1, 1, 5, hrs, hn, squarefree_one, by decide, hmsq, by decide, by decide, hm_ne,
    P, hxP, hyP, hfinP, h2P_ne, hnot_mem⟩

end CounterexamplesAndInhabitation

end Papers.arxiv_1412_3258
