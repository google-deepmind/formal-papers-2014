module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali S. Janfada and Sajad Salami,
"On $\theta$-congruent numbers on real quadratic number fields", arXiv:1412.3258 (v2),
https://arxiv.org/abs/1412.3258. Original paper copyright (c) 2014 the author(s), licensed
under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import Mathlib.GroupTheory.OrderOfElement
public import PaperLib.AlgebraicGeometry.EllipticCurve.SplitTwoDescent
public import Papers.arxiv_1412_3258.Defs
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
import Papers.arxiv_1412_3258.QuadraticTwist
import Papers.arxiv_1412_3258.TwoDivisibility

/-!
# Point-Triangle Bijection, Fujiwara's Order-Greater-Than-2 Criterion, and Classification of
Quadratic θ-Triangles

This module establishes the explicit correspondence between `(F, θ, n)`-triangles and
non-`2`-torsion points on the `θ`-congruent number elliptic curve `E_{n,θ}` over any linearly
ordered field `F`, derives Fujiwara's point-of-order-greater-than-`2` characterization of
`θ`-congruent numbers over `ℚ`, and classifies all `(ℚ(√m), θ, n)`-triangles into four
Galois/rationality types whenever `n` is not `θ`-congruent over `ℚ` (`arXiv:1412.3258v2`).

## Main declarations

* `thetaCongruentCurve_eq_splitCubicCurve`,
  `baseChange_thetaCongruentCurve_eq_splitCubicCurve`: identification of
  `thetaCongruentCurve r s n` and its base change with the split cubic model
  `splitCubic (-(r + s)n) 0 ((r - s)n)`.
* `thetaTriangleLift`, `sub_lt_xCoord_thetaTriangleLift`,
  `yCoord_thetaTriangleLift_pos`,
  `two_nsmul_thetaTriangleLift_ne_zero`,
  `xCoord_two_nsmul_thetaTriangleLift`,
  `yCoord_two_nsmul_thetaTriangleLift`,
  `abscissa_sq_ge_thetaTriangleLift`,
  `recover_sides_thetaTriangleLift`: explicit rational lift from any
  `(F, θ, n)`-triangle `(U, V, W)` to `P = (x, y) ∈ E_{n,θ}(F) \ E_{n,θ}[2](F)` with
  `2 • P = (W ^ 2 / 4, W * (V ^ 2 - U ^ 2) / 8)`.
* `thetaTriangleOfAbscissaGe`,
  `exists_add_twoTorsion_thetaTriangle`: converse `2`-torsion coset normalization
  constructing an ordered `(F, θ, n)`-triangle from any non-`2`-torsion point on `E_{n,θ}(F)`.
* `thetaTriangleToDoublePoint`, `doublePointToThetaTriangle`,
  `thetaTriangleDoublePointEquiv`: mutually inverse maps and `Equiv` between
  ordered `(F, θ, n)`-triangles with `U ≤ V` and nonzero doubled points `Q ∈ 2 • E_{n,θ}(F)` with
  `0 ≤ Q.yCoord`.
* `isThetaCongruentOver_iff_exists_two_nsmul_ne_zero`,
  `isThetaCongruentOver_rat_iff_exists_two_nsmul_ne_zero`,
  `isThetaCongruentOver_rat_iff_exists_order_gt_two`: Fujiwara's characterization
  of `θ`-congruent numbers via points not killed by `2` (equivalently of infinite order or finite
  order strictly greater than `2`).
* `isThetaTriangle_type_classification`,
  `isThetaTriangle_type_classification_of_isThetaTriangle`,
  `setOf_isThetaTriangle_le_lt_subset_types`,
  `mem_rat_or_mul_ratSqrtGen_mem_rat_of_not_isThetaCongruentOver_mul`:
  classification of `(ℚ(√m), θ, n)`-triangles into Types 1–4 when `n` is not `θ`-congruent over
  `ℚ`, together with the `√m`-scaled hypotenuse dichotomy when `m * n` is not `θ`-congruent over
  `ℚ`.

## Source correspondence

`main.tex` (`arXiv:1412.3258v2`):

* Section 2, Theorem 2.4 Part (1) (lines 233–234):
  `isThetaCongruentOver_iff_exists_two_nsmul_ne_zero`,
  `isThetaCongruentOver_rat_iff_exists_two_nsmul_ne_zero`,
  `isThetaCongruentOver_rat_iff_exists_order_gt_two`.
* Section 3, Proof of Theorem 1.1 (lines 326–335):
  `thetaTriangleToDoublePoint`, `doublePointToThetaTriangle`,
  `thetaTriangleDoublePointEquiv`.
* Section 1 and Section 3, Theorem 1.2 (lines 139–151 and 347–409):
  `isThetaTriangle_type_classification`,
  `isThetaTriangle_type_classification_of_isThetaTriangle`,
  `setOf_isThetaTriangle_le_lt_subset_types`.
* Section 3, Case 2 of Theorem 1.4 (lines 493–516):
  `mem_rat_or_mul_ratSqrtGen_mem_rat_of_not_isThetaCongruentOver_mul`.

## Formalization notes

* In `main.tex` (`arXiv:1412.3258v2`), the set `S` in the proof of Theorem 1.1 (line 327) and the
  hypothesis of Theorem 1.2 (line 143) include the condition `V < W` alongside `0 < U ≤ V`. For
  acute angles with `cos θ ≥ 1 / 2` such as `θ = π / 3` (`(r, s) = (2, 1)`, illustrated in
  Section 4, lines 548–599, e.g. `(3, 4, √13)` on line 573), `W ≤ V` holds whenever `U ≤ V`
  (`IsThetaTriangle.le_of_r_le_two_mul_s`). Dropping `V < W` generalizes both the
  `S ↔ T` bijection (`thetaTriangleDoublePointEquiv`) and the four-type
  classification (`isThetaTriangle_type_classification`) uniformly to all
  rational-cosine angles `0 < θ < π`.
-/

public section

namespace Papers.arxiv_1412_3258

open PaperLib.WeierstrassCurve

open WeierstrassCurve

open WeierstrassCurve.Affine

/-! ### Split-cubic identification of `thetaCongruentCurve` -/

section SplitCubicModel

/-- Identification of `thetaCongruentCurve r s n` over `ℚ` with
`splitCubic (-(r + s) * n) 0 ((r - s) * n)`. -/
theorem thetaCongruentCurve_eq_splitCubicCurve (r s : ℤ) (n : ℕ) :
    thetaCongruentCurve r s n =
      splitCubic (-((r : ℚ) + (s : ℚ)) * (n : ℚ)) 0 (((r : ℚ) - (s : ℚ)) * (n : ℚ)) := by
  rw [thetaCongruentCurve_def, splitCubic_def]
  ext <;> ring

/-- Identification of the base change `(thetaCongruentCurve r s n).baseChange F` to any
characteristic-zero field `F` with `splitCubic (-(r + s) * n) 0 ((r - s) * n)`. -/
theorem baseChange_thetaCongruentCurve_eq_splitCubicCurve
    {F : Type*} [Field F] [CharZero F] (r s : ℤ) (n : ℕ) :
    (thetaCongruentCurve r s n).baseChange F =
      splitCubic (-((r : F) + (s : F)) * (n : F)) 0 (((r : F) - (s : F)) * (n : F)) := by
  rw [thetaCongruentCurve_eq_splitCubicCurve, baseChange_splitCubic]
  simp only [map_mul, map_neg, map_add, map_sub, map_intCast, map_natCast, map_zero]

/-- Any `(F, θ, n)`-triangle over a linearly ordered field `F` forces `0 < n`. -/
theorem IsThetaTriangle.n_pos
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {r s : ℤ} {n : ℕ} {U V W : F}
    (hT : IsThetaTriangle r s n U V W) : 0 < n := by
  by_contra hn0
  have hn_eq : n = 0 := by omega
  subst hn_eq
  obtain ⟨hU, hV, _, hUV, _⟩ := isThetaTriangle_iff.mp hT
  have h0 : U * V = 0 := by simpa using hUV
  linarith [mul_pos hU hV]

end SplitCubicModel

/-! ### Ordered-field point-triangle correspondence and `S(F) ≃ T(F)` bijection -/

section PointTriangleHelpers

private noncomputable def splitCurvePointAddEquiv
    {F : Type*} [Field F] [CharZero F] [DecidableEq F] (r s : ℤ) (n : ℕ) :
    ((thetaCongruentCurve r s n).baseChange F).toAffine.Point ≃+
      (splitCubic (-((r : F) + (s : F)) * (n : F)) 0
        (((r : F) - (s : F)) * (n : F))).toAffine.Point :=
  AddEquiv.cast (M := fun V : WeierstrassCurve F ↦ V.toAffine.Point)
    (baseChange_thetaCongruentCurve_eq_splitCubicCurve r s n)

private lemma xCoord_splitCurvePointAddEquiv
    {F : Type*} [Field F] [CharZero F] [DecidableEq F] (r s : ℤ) (n : ℕ)
    (P : ((thetaCongruentCurve r s n).baseChange F).toAffine.Point) :
    (splitCurvePointAddEquiv r s n P).xCoord = P.xCoord :=
  Point.xCoord_cast (baseChange_thetaCongruentCurve_eq_splitCubicCurve r s n) P

private lemma yCoord_splitCurvePointAddEquiv
    {F : Type*} [Field F] [CharZero F] [DecidableEq F] (r s : ℤ) (n : ℕ)
    (P : ((thetaCongruentCurve r s n).baseChange F).toAffine.Point) :
    (splitCurvePointAddEquiv r s n P).yCoord = P.yCoord :=
  Point.yCoord_cast (baseChange_thetaCongruentCurve_eq_splitCubicCurve r s n) P

private lemma two_s_div_r_mul_two_r_n {F : Type*} [Field F] {r s : ℤ} {n : ℕ}
    (hr_ne : (r : F) ≠ 0) :
    (2 * s : F) / (r : F) * (2 * (r : F) * (n : F)) = 4 * (s : F) * (n : F) := by
  apply mul_right_cancel₀ hr_ne
  calc ((2 * s : F) / (r : F) * (2 * (r : F) * (n : F))) * (r : F)
    _ = ((2 * s : F) / (r : F) * (r : F)) * (2 * (r : F) * (n : F)) := by ring
    _ = (2 * s : F) * (2 * (r : F) * (n : F)) := by rw [div_mul_cancel₀ _ hr_ne]
    _ = (4 * (s : F) * (n : F)) * (r : F) := by ring

private lemma div_mul_mul_cancel {F : Type*} [Field F] {a b y : F} (hy : y ≠ 0) :
    (a / y) * b * y = a * b := by
  rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hy]

private noncomputable def nonnegSqrtOfIsSquare {F : Type*} [CommRing F] [LinearOrder F]
    {z : F} (hz : IsSquare z) : F :=
  |hz.choose|

private lemma nonnegSqrtOfIsSquare_nonneg {F : Type*} [CommRing F] [LinearOrder F] [AddLeftMono F]
    {z : F} (hz : IsSquare z) : 0 ≤ nonnegSqrtOfIsSquare hz :=
  abs_nonneg _

private lemma nonnegSqrtOfIsSquare_sq {F : Type*} [CommRing F] [LinearOrder F]
    {z : F} (hz : IsSquare z) : (nonnegSqrtOfIsSquare hz) ^ 2 = z := by
  rw [nonnegSqrtOfIsSquare, sq_abs, sq, ← hz.choose_spec]

private lemma nonneg_eq_of_sq_eq {F : Type*} [CommRing F] [LinearOrder F] [IsStrictOrderedRing F]
    {a b : F} (ha : 0 ≤ a) (hb : 0 ≤ b) (hsq : a ^ 2 = b ^ 2) : a = b := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | hneg
  · rfl
  · linarith

end PointTriangleHelpers

section PointTriangleBijection

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  {r s : ℤ} {n : ℕ}

private lemma roots_lt_of_isRationalCosinePair
    (hrs : IsRationalCosinePair r s) (hn : 0 < n) :
    -((r : F) + (s : F)) * (n : F) < 0 ∧ (0 : F) < ((r : F) - (s : F)) * (n : F) := by
  have hnF : (0 : F) < (n : F) := Nat.cast_pos.mpr hn
  have hadd : (0 : F) < (r : F) + (s : F) := by exact_mod_cast hrs.r_add_s_pos
  have hsub : (0 : F) < (r : F) - (s : F) := by exact_mod_cast hrs.r_sub_s_pos
  exact ⟨by linarith [mul_pos hadd hnF], mul_pos hsub hnF⟩

private lemma thetaTriangle_cleared_eqs {U V W : F} (hrs : IsRationalCosinePair r s)
    (hT : IsThetaTriangle r s n U V W) :
    U * V = 2 * (r : F) * (n : F) ∧
      W ^ 2 = U ^ 2 + V ^ 2 - 4 * (s : F) * (n : F) ∧
      (r : F) * (n : F) * (V + W) / U = V * (V + W) / 2 := by
  obtain ⟨hU, _, _, hUV_raw, hW2⟩ := isThetaTriangle_iff.mp hT
  have hr_ne : (r : F) ≠ 0 := (Int.cast_pos.mpr hrs.r_pos).ne'
  have hUV : U * V = 2 * (r : F) * (n : F) := by simpa using hUV_raw
  refine ⟨hUV, ?_, ?_⟩
  · rw [hW2, hUV, two_s_div_r_mul_two_r_n hr_ne]
  · rw [div_eq_iff hU.ne']; linear_combination -((V + W) / 2) * hUV

private lemma liftAbscissa_identities {U V W : F} (hrs : IsRationalCosinePair r s)
    (hT : IsThetaTriangle r s n U V W) :
    let x := (r : F) * (n : F) * (V + W) / U - (s : F) * (n : F)
    let y := 2 * (r : F) * (n : F) * x / U
    ((r : F) - (s : F)) * (n : F) < x ∧ 0 < x ∧ 0 < y ∧ y = V * x ∧
      x - ((r : F) - (s : F)) * (n : F) = V * (V + W - U) / 2 ∧
      x + ((r : F) + (s : F)) * (n : F) = V * (U + V + W) / 2 ∧
      4 * x = (V + W) ^ 2 - U ^ 2 := by
  obtain ⟨hU, hV, _, _, _⟩ := isThetaTriangle_iff.mp hT
  obtain ⟨hUV, hW2, hx_div⟩ := thetaTriangle_cleared_eqs hrs hT
  have hVWU : 0 < V + W - U := by linarith [(abs_lt.mp (hT.abs_sub_lt_and_lt_add hrs).1).2]
  obtain ⟨_, hroot_pos⟩ := roots_lt_of_isRationalCosinePair (F := F) hrs hT.n_pos
  dsimp only
  set x := (r : F) * (n : F) * (V + W) / U - (s : F) * (n : F)
  set y := 2 * (r : F) * (n : F) * x / U
  have hx_val : x = V * (V + W) / 2 - (s : F) * (n : F) := by
    change (r : F) * (n : F) * (V + W) / U - (s : F) * (n : F) = _; rw [hx_div]
  have hsub_eq : x - ((r : F) - (s : F)) * (n : F) = V * (V + W - U) / 2 := by
    rw [hx_val]; linear_combination hUV / 2
  have hadd_eq : x + ((r : F) + (s : F)) * (n : F) = V * (U + V + W) / 2 := by
    rw [hx_val]; linear_combination -hUV / 2
  have h4x : 4 * x = (V + W) ^ 2 - U ^ 2 := by
    rw [hx_val]; linear_combination -hW2
  have hx_gt : ((r : F) - (s : F)) * (n : F) < x := by
    linarith [hsub_eq, div_pos (mul_pos hV hVWU) zero_lt_two]
  have hx_pos : 0 < x := hroot_pos.trans hx_gt
  have hy_eq : y = V * x := by
    change 2 * (r : F) * (n : F) * x / U = V * x
    rw [← hUV, mul_assoc, mul_div_cancel_left₀ _ hU.ne']
  exact ⟨hx_gt, hx_pos, hy_eq ▸ mul_pos hV hx_pos, hy_eq, hsub_eq, hadd_eq, h4x⟩

private lemma nonsingular_thetaTriangleLift {U V W : F} (hrs : IsRationalCosinePair r s)
    (hT : IsThetaTriangle r s n U V W) :
    let x := (r : F) * (n : F) * (V + W) / U - (s : F) * (n : F)
    let y := 2 * (r : F) * (n : F) * x / U
    ((thetaCongruentCurve r s n).baseChange F).toAffine.Nonsingular x y := by
  have hEll := isElliptic_baseChange_thetaCongruentCurve (F := F) hrs hT.n_pos
  have hid := liftAbscissa_identities hrs hT
  dsimp only at hid ⊢
  generalize (r : F) * (n : F) * (V + W) / U - (s : F) * (n : F) = x at hid ⊢
  generalize 2 * (r : F) * (n : F) * x / U = y at hid ⊢
  obtain ⟨_, _, _, hy_eq, hsub_eq, hadd_eq, h4x⟩ := hid
  rw [← Affine.equation_iff_nonsingular, equation_baseChange_thetaCongruentCurve_iff,
    hy_eq, hadd_eq, hsub_eq]
  linear_combination (V ^ 2 * x / 4) * h4x

/-- Canonical affine lift `(x, y)` on `(thetaCongruentCurve r s n).baseChange F` associated to an
`(F, θ, n)`-triangle `(U, V, W)`, with `x = r * n * (V + W) / U - s * n` and
`y = 2 * r * n * x / U`. -/
noncomputable def thetaTriangleLift {U V W : F} (hrs : IsRationalCosinePair r s)
    (hT : IsThetaTriangle r s n U V W) :
    ((thetaCongruentCurve r s n).baseChange F).toAffine.Point :=
  Point.some ((r : F) * (n : F) * (V + W) / U - (s : F) * (n : F))
    (2 * (r : F) * (n : F) * ((r : F) * (n : F) * (V + W) / U - (s : F) * (n : F)) / U)
    (nonsingular_thetaTriangleLift hrs hT)

/-- Explicit `Point.some` characterization of `thetaTriangleLift`. -/
theorem thetaTriangleLift_def {U V W : F} (hrs : IsRationalCosinePair r s)
    (hT : IsThetaTriangle r s n U V W) :
    ∃ hns, thetaTriangleLift hrs hT =
      Point.some ((r : F) * (n : F) * (V + W) / U - (s : F) * (n : F))
        (2 * (r : F) * (n : F) * ((r : F) * (n : F) * (V + W) / U - (s : F) * (n : F)) / U) hns :=
  ⟨_, rfl⟩

/-- `thetaTriangleLift` is a finite affine point (distinct from `0`). -/
@[simp]
theorem thetaTriangleLift_ne_zero {U V W : F} (hrs : IsRationalCosinePair r s)
    (hT : IsThetaTriangle r s n U V W) : thetaTriangleLift hrs hT ≠ 0 :=
  Point.some_ne_zero _

/-- Abscissa of `thetaTriangleLift`. -/
@[simp, grind =]
theorem xCoord_thetaTriangleLift {U V W : F} (hrs : IsRationalCosinePair r s)
    (hT : IsThetaTriangle r s n U V W) :
    (thetaTriangleLift hrs hT).xCoord =
      (r : F) * (n : F) * (V + W) / U - (s : F) * (n : F) := by
  rw [thetaTriangleLift, Point.xCoord_some]

/-- Ordinate of `thetaTriangleLift`. -/
@[simp, grind =]
theorem yCoord_thetaTriangleLift {U V W : F} (hrs : IsRationalCosinePair r s)
    (hT : IsThetaTriangle r s n U V W) :
    (thetaTriangleLift hrs hT).yCoord =
      2 * (r : F) * (n : F) *
        ((r : F) * (n : F) * (V + W) / U - (s : F) * (n : F)) / U := by
  rw [thetaTriangleLift, Point.yCoord_some]

/-- The abscissa of `thetaTriangleLift` strictly exceeds `(r - s) * n`. -/
theorem sub_lt_xCoord_thetaTriangleLift {U V W : F} (hrs : IsRationalCosinePair r s)
    (hT : IsThetaTriangle r s n U V W) :
    ((r : F) - (s : F)) * (n : F) < (thetaTriangleLift hrs hT).xCoord := by
  rw [xCoord_thetaTriangleLift]; exact (liftAbscissa_identities hrs hT).1

/-- The abscissa of `thetaTriangleLift` is strictly positive. -/
theorem xCoord_thetaTriangleLift_pos {U V W : F} (hrs : IsRationalCosinePair r s)
    (hT : IsThetaTriangle r s n U V W) : 0 < (thetaTriangleLift hrs hT).xCoord := by
  rw [xCoord_thetaTriangleLift]; exact (liftAbscissa_identities hrs hT).2.1

/-- The ordinate of `thetaTriangleLift` is strictly positive. -/
theorem yCoord_thetaTriangleLift_pos {U V W : F} (hrs : IsRationalCosinePair r s)
    (hT : IsThetaTriangle r s n U V W) : 0 < (thetaTriangleLift hrs hT).yCoord := by
  rw [yCoord_thetaTriangleLift]; exact (liftAbscissa_identities hrs hT).2.2.1

/-- Recovering `(U, V, W)` rationally from the coordinates `(x, y)` of
`thetaTriangleLift`. -/
theorem recover_sides_thetaTriangleLift {U V W : F} (hrs : IsRationalCosinePair r s)
    (hT : IsThetaTriangle r s n U V W) :
    let x := (thetaTriangleLift hrs hT).xCoord
    let y := (thetaTriangleLift hrs hT).yCoord
    U = 2 * (r : F) * (n : F) * x / y ∧
      V = (x ^ 2 + 2 * (s : F) * (n : F) * x - ((r : F) ^ 2 - (s : F) ^ 2) * (n : F) ^ 2) / y ∧
      W = (x ^ 2 + ((r : F) ^ 2 - (s : F) ^ 2) * (n : F) ^ 2) / y := by
  obtain ⟨hUV, _, hx_div⟩ := thetaTriangle_cleared_eqs hrs hT
  have hid := liftAbscissa_identities hrs hT
  dsimp only at hid ⊢
  rw [xCoord_thetaTriangleLift, yCoord_thetaTriangleLift]
  set x := (r : F) * (n : F) * (V + W) / U - (s : F) * (n : F)
  set y := 2 * (r : F) * (n : F) * x / U
  obtain ⟨_, _, hy_pos, hy_eq, hsub_eq, hadd_eq, h4x⟩ := hid
  have hy_ne : y ≠ 0 := hy_pos.ne'
  have hV_num : x ^ 2 + 2 * (s : F) * (n : F) * x - ((r : F) ^ 2 - (s : F) ^ 2) * (n : F) ^ 2 =
      V * y := by
    have hfac : x ^ 2 + 2 * (s : F) * (n : F) * x - ((r : F) ^ 2 - (s : F) ^ 2) * (n : F) ^ 2 =
        (x + ((r : F) + (s : F)) * (n : F)) * (x - ((r : F) - (s : F)) * (n : F)) := by ring
    rw [hfac, hadd_eq, hsub_eq, hy_eq]
    linear_combination -(V ^ 2 / 4) * h4x
  have hW_num : x ^ 2 + ((r : F) ^ 2 - (s : F) ^ 2) * (n : F) ^ 2 = W * y := by
    have hxs : 2 * (x + (s : F) * (n : F)) = V * (V + W) := by
      change 2 * ((r : F) * (n : F) * (V + W) / U - (s : F) * (n : F) + (s : F) * (n : F)) = _
      rw [hx_div]; ring
    linear_combination -hV_num + x * hxs + (V + W) * hy_eq.symm
  exact ⟨by rw [eq_div_iff hy_ne, hy_eq]; linear_combination x * hUV,
    by rw [hV_num, mul_div_cancel_right₀ _ hy_ne],
    by rw [hW_num, mul_div_cancel_right₀ _ hy_ne]⟩

/-- When `U ≤ V`, the abscissa `x` of `thetaTriangleLift` satisfies the canonical
`2`-torsion coset bound `2 * r * (r - s) * n ^ 2 ≤ (x - (r - s) * n) ^ 2`. -/
theorem abscissa_sq_ge_thetaTriangleLift {U V W : F} (hrs : IsRationalCosinePair r s)
    (hUV : U ≤ V) (hT : IsThetaTriangle r s n U V W) :
    2 * (r : F) * ((r : F) - (s : F)) * (n : F) ^ 2 ≤
      ((thetaTriangleLift hrs hT).xCoord - ((r : F) - (s : F)) * (n : F)) ^ 2 := by
  have hy_pos := yCoord_thetaTriangleLift_pos hrs hT
  obtain ⟨hU_rec, hV_rec, _⟩ := recover_sides_thetaTriangleLift hrs hT
  set x := (thetaTriangleLift hrs hT).xCoord
  set y := (thetaTriangleLift hrs hT).yCoord
  have hUy := (eq_div_iff hy_pos.ne').mp hU_rec
  have hVy := (eq_div_iff hy_pos.ne').mp hV_rec
  have hid : (x - ((r : F) - (s : F)) * (n : F)) ^ 2 -
      2 * (r : F) * ((r : F) - (s : F)) * (n : F) ^ 2 = (V - U) * y := by
    linear_combination hUy - hVy
  linarith [mul_nonneg (sub_nonneg.mpr hUV) hy_pos.le]

/-- Doubling `thetaTriangleLift` produces a nonzero point on
`(thetaCongruentCurve r s n).baseChange F`. -/
theorem two_nsmul_thetaTriangleLift_ne_zero {U V W : F} (hrs : IsRationalCosinePair r s)
    (hT : IsThetaTriangle r s n U V W) : 2 • thetaTriangleLift hrs hT ≠ 0 := by
  have hy_pos := yCoord_thetaTriangleLift_pos hrs hT
  rw [yCoord_thetaTriangleLift] at hy_pos
  obtain ⟨hns, hdef⟩ := thetaTriangleLift_def hrs hT
  have hne : 2 * (r : F) * (n : F) *
      ((r : F) * (n : F) * (V + W) / U - (s : F) * (n : F)) / U ≠
      ((thetaCongruentCurve r s n).baseChange F).toAffine.negY
        ((r : F) * (n : F) * (V + W) / U - (s : F) * (n : F))
        (2 * (r : F) * (n : F) *
          ((r : F) * (n : F) * (V + W) / U - (s : F) * (n : F)) / U) := by
    simp only [Affine.negY, a₁_of_isCharNeTwoNF, a₃_of_isCharNeTwoNF, zero_mul, sub_zero]; linarith
  rw [hdef, two_nsmul, Point.add_self_of_Y_ne hne]
  exact Point.some_ne_zero _

/-- The `x`-coordinate of `2 • thetaTriangleLift hrs hT` is `W ^ 2 / 4`. -/
@[simp]
theorem xCoord_two_nsmul_thetaTriangleLift {U V W : F} (hrs : IsRationalCosinePair r s)
    (hT : IsThetaTriangle r s n U V W) :
    (2 • thetaTriangleLift hrs hT).xCoord = W ^ 2 / 4 := by
  have hy_ne : (thetaTriangleLift hrs hT).yCoord ≠ 0 := (yCoord_thetaTriangleLift_pos hrs hT).ne'
  obtain ⟨_, _, hW_rec⟩ := recover_sides_thetaTriangleLift hrs hT
  set P := thetaTriangleLift hrs hT
  set e := splitCurvePointAddEquiv (F := F) r s n
  have heP_ne : e P ≠ 0 :=
    fun h0 ↦ thetaTriangleLift_ne_zero hrs hT (e.injective (h0.trans (map_zero e).symm))
  have hxP := xCoord_splitCurvePointAddEquiv r s n P
  have hyP := yCoord_splitCurvePointAddEquiv r s n P
  have hdup := xCoord_two_nsmul_some_sub_second (two_ne_zero (α := F))
    (Point.nonsingular_coords heP_ne) (hyP ▸ hy_ne)
  rw [Point.some_coords heP_ne, ← map_nsmul, xCoord_splitCurvePointAddEquiv,
    hxP, hyP, sub_zero] at hdup
  have hWy := ((eq_div_iff hy_ne).mp hW_rec).symm
  have hnum : (P.xCoord - 0) ^ 2 -
      (-((r : F) + (s : F)) * (n : F) - 0) * (((r : F) - (s : F)) * (n : F) - 0) =
      W * P.yCoord := by linear_combination hWy
  rw [hdup, hnum]
  field_simp [hy_ne]

/-- The `y`-coordinate of `2 • thetaTriangleLift hrs hT` is `W * (V ^ 2 - U ^ 2) / 8`. -/
@[simp]
theorem yCoord_two_nsmul_thetaTriangleLift {U V W : F} (hrs : IsRationalCosinePair r s)
    (hT : IsThetaTriangle r s n U V W) :
    (2 • thetaTriangleLift hrs hT).yCoord = W * (V ^ 2 - U ^ 2) / 8 := by
  have hid := liftAbscissa_identities hrs hT
  obtain ⟨_, hV_rec, hW_rec⟩ := recover_sides_thetaTriangleLift hrs hT
  rw [xCoord_thetaTriangleLift, yCoord_thetaTriangleLift] at hV_rec hW_rec
  obtain ⟨hns, hdef⟩ := thetaTriangleLift_def hrs hT
  dsimp only at hid
  have hx2_raw := xCoord_two_nsmul_thetaTriangleLift hrs hT
  rw [hdef] at hx2_raw ⊢
  generalize (r : F) * (n : F) * (V + W) / U - (s : F) * (n : F) = x at *
  generalize 2 * (r : F) * (n : F) * x / U = y at *
  obtain ⟨_, _, hy_pos, hy_eq, _, _, h4x⟩ := hid
  have hy_ne : y ≠ 0 := hy_pos.ne'
  have hne : y ≠ ((thetaCongruentCurve r s n).baseChange F).toAffine.negY x y := by
    simp only [Affine.negY, a₁_of_isCharNeTwoNF, a₃_of_isCharNeTwoNF, zero_mul, sub_zero]; linarith
  have hVy := ((eq_div_iff hy_ne).mp hV_rec).symm
  have hWy := ((eq_div_iff hy_ne).mp hW_rec).symm
  have hslope : ((thetaCongruentCurve r s n).baseChange F).toAffine.slope x x y y =
      (2 * V + W) / 2 := by
    rw [Affine.slope_of_Y_ne rfl hne]
    simp only [Affine.negY, WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄,
      a₁_of_isCharNeTwoNF, thetaCongruentCurve_a₂, a₃_of_isCharNeTwoNF, thetaCongruentCurve_a₄,
      map_zero, map_mul, map_neg, map_sub, map_pow, map_ofNat, map_intCast, map_natCast,
      zero_mul, sub_zero, sub_neg_eq_add]
    rw [div_eq_iff (add_pos hy_pos hy_pos).ne']
    linear_combination 2 * hVy + hWy
  rw [two_nsmul, Point.add_self_of_Y_ne hne, Point.xCoord_some] at hx2_raw
  rw [two_nsmul, Point.add_self_of_Y_ne hne, Point.yCoord_some,
    Affine.addY, Affine.negY, Affine.negAddY]
  simp only [a₁_of_isCharNeTwoNF, a₃_of_isCharNeTwoNF, zero_mul, sub_zero]
  rw [hx2_raw, hslope, hy_eq]
  linear_combination (W / 8) * h4x

/-- Constructing an ordered `(F, θ, n)`-triangle `(U, V, W)` with `U ≤ V` from any affine solution
`(x, y)` of `(thetaCongruentCurve r s n).baseChange F` satisfying `(r - s) * n < x`, `y ≠ 0`, and
`2 * r * (r - s) * n ^ 2 ≤ (x - (r - s) * n) ^ 2`. -/
theorem thetaTriangleOfAbscissaGe (hrs : IsRationalCosinePair r s) (hn : 0 < n)
    {x y : F} (heq : ((thetaCongruentCurve r s n).baseChange F).toAffine.Equation x y)
    (hx : ((r : F) - (s : F)) * (n : F) < x) (hy : y ≠ 0)
    (hge : 2 * (r : F) * ((r : F) - (s : F)) * (n : F) ^ 2 ≤
      (x - ((r : F) - (s : F)) * (n : F)) ^ 2) :
    let U := 2 * (r : F) * (n : F) * x / |y|
    let V := (x ^ 2 + 2 * (s : F) * (n : F) * x -
      ((r : F) ^ 2 - (s : F) ^ 2) * (n : F) ^ 2) / |y|
    let W := (x ^ 2 + ((r : F) ^ 2 - (s : F) ^ 2) * (n : F) ^ 2) / |y|
    U ≤ V ∧ IsThetaTriangle r s n U V W := by
  have heq' := (equation_baseChange_thetaCongruentCurve_iff r s n x y).mp heq
  obtain ⟨hroot₁, hroot₃⟩ := roots_lt_of_isRationalCosinePair (F := F) hrs hn
  have hr : (0 : F) < (r : F) := Int.cast_pos.mpr hrs.r_pos
  have hnF : (0 : F) < (n : F) := Nat.cast_pos.mpr hn
  have hr2s2 : (0 : F) < (r : F) ^ 2 - (s : F) ^ 2 := by exact_mod_cast hrs.r_sq_sub_s_sq_pos
  have hx_pos : 0 < x := hroot₃.trans hx
  have hy_abs_pos : 0 < |y| := abs_pos.mpr hy
  have hy2_ne : |y| ^ 2 ≠ 0 := pow_ne_zero 2 hy_abs_pos.ne'
  have hy_sq : |y| ^ 2 = x * (x + ((r : F) + (s : F)) * (n : F)) *
      (x - ((r : F) - (s : F)) * (n : F)) := by rw [sq_abs, heq']
  dsimp only
  set U := 2 * (r : F) * (n : F) * x / |y|
  set V := (x ^ 2 + 2 * (s : F) * (n : F) * x -
    ((r : F) ^ 2 - (s : F) ^ 2) * (n : F) ^ 2) / |y|
  set W := (x ^ 2 + ((r : F) ^ 2 - (s : F) ^ 2) * (n : F) ^ 2) / |y|
  have hV_fac : x ^ 2 + 2 * (s : F) * (n : F) * x -
      ((r : F) ^ 2 - (s : F) ^ 2) * (n : F) ^ 2 =
      (x + ((r : F) + (s : F)) * (n : F)) * (x - ((r : F) - (s : F)) * (n : F)) := by ring
  have hU_pos : 0 < U :=
    div_pos (mul_pos (mul_pos (mul_pos zero_lt_two hr) hnF) hx_pos) hy_abs_pos
  have hV_pos : 0 < V := by
    change 0 < _ / |y|; rw [hV_fac]
    exact div_pos (mul_pos (by linarith) (sub_pos.mpr hx)) hy_abs_pos
  have hW_pos : 0 < W :=
    div_pos (add_pos (sq_pos_of_pos hx_pos) (mul_pos hr2s2 (sq_pos_of_pos hnF))) hy_abs_pos
  have hUV_le : U ≤ V := by
    have hdiff : V - U =
        ((x - ((r : F) - (s : F)) * (n : F)) ^ 2 -
          2 * (r : F) * ((r : F) - (s : F)) * (n : F) ^ 2) / |y| := by
      change _ / |y| - _ / |y| = _; rw [← sub_div]; congr 1; ring
    linarith [hdiff ▸ div_nonneg (sub_nonneg.mpr hge) hy_abs_pos.le]
  have hUV_val : U * V = 2 * (r : F) * (n : F) := by
    change (_ / |y|) * (_ / |y|) = _
    rw [div_mul_div_comm, ← sq, div_eq_iff hy2_ne]
    linear_combination -2 * (r : F) * (n : F) * hy_sq
  refine ⟨hUV_le, isThetaTriangle_iff.mpr ⟨hU_pos, hV_pos, hW_pos, by simpa using hUV_val, ?_⟩⟩
  rw [hUV_val, two_s_div_r_mul_two_r_n hr.ne']
  apply mul_right_cancel₀ hy2_ne
  have hW2_mul : W ^ 2 * |y| ^ 2 =
      (x ^ 2 + ((r : F) ^ 2 - (s : F) ^ 2) * (n : F) ^ 2) ^ 2 := by
    change (_ / |y|) ^ 2 * |y| ^ 2 = _; rw [div_pow, div_mul_cancel₀ _ hy2_ne]
  have hU2_mul : U ^ 2 * |y| ^ 2 = (2 * (r : F) * (n : F) * x) ^ 2 := by
    change (_ / |y|) ^ 2 * |y| ^ 2 = _; rw [div_pow, div_mul_cancel₀ _ hy2_ne]
  have hV2_mul : V ^ 2 * |y| ^ 2 =
      (x ^ 2 + 2 * (s : F) * (n : F) * x - ((r : F) ^ 2 - (s : F) ^ 2) * (n : F) ^ 2) ^ 2 := by
    change (_ / |y|) ^ 2 * |y| ^ 2 = _; rw [div_pow, div_mul_cancel₀ _ hy2_ne]
  linear_combination hW2_mul - hU2_mul - hV2_mul + 4 * (s : F) * (n : F) * hy_sq

/-- Every point `P` on `(thetaCongruentCurve r s n).baseChange F` with `2 • P ≠ 0` admits a
`2`-torsion translate `P + T = (x, y)` with `(r - s) * n < x`, `y ≠ 0`, and
`2 * r * (r - s) * n ^ 2 ≤ (x - (r - s) * n) ^ 2`, whose associated `(F, θ, n)`-triangle `(U, V, W)`
satisfies `U ≤ V` and `2 • P = ± (W ^ 2 / 4, W * (V ^ 2 - U ^ 2) / 8)`. -/
theorem exists_add_twoTorsion_thetaTriangle (hrs : IsRationalCosinePair r s) (hn : 0 < n)
    {P : ((thetaCongruentCurve r s n).baseChange F).toAffine.Point} (hP : 2 • P ≠ 0) :
    ∃ T : ((thetaCongruentCurve r s n).baseChange F).toAffine.Point, 2 • T = 0 ∧
      ∃ (x y : F) (hns : ((thetaCongruentCurve r s n).baseChange F).toAffine.Nonsingular x y),
        P + T = Point.some x y hns ∧
          ((r : F) - (s : F)) * (n : F) < x ∧ y ≠ 0 ∧
          2 * (r : F) * ((r : F) - (s : F)) * (n : F) ^ 2 ≤
            (x - ((r : F) - (s : F)) * (n : F)) ^ 2 ∧
          let U := 2 * (r : F) * (n : F) * x / |y|
          let V := (x ^ 2 + 2 * (s : F) * (n : F) * x -
            ((r : F) ^ 2 - (s : F) ^ 2) * (n : F) ^ 2) / |y|
          let W := (x ^ 2 + ((r : F) ^ 2 - (s : F) ^ 2) * (n : F) ^ 2) / |y|
          U ≤ V ∧ IsThetaTriangle r s n U V W ∧
            (2 • P).xCoord = W ^ 2 / 4 ∧
            ((2 • P).yCoord = W * (V ^ 2 - U ^ 2) / 8 ∨
              (2 • P).yCoord = -(W * (V ^ 2 - U ^ 2) / 8)) := by
  set e := splitCurvePointAddEquiv (F := F) r s n
  obtain ⟨h12, h23⟩ := roots_lt_of_isRationalCosinePair (F := F) hrs hn
  have heP : 2 • e P ≠ 0 := by
    rw [← map_nsmul]; exact fun h0 ↦ hP (e.injective (h0.trans (map_zero e).symm))
  obtain ⟨Ts, h2Ts, x, y, hns_s, hePTs, hx, hy, hge_s⟩ :=
    exists_add_twoTorsion_abscissa_ge h12 h23 heP
  let T := e.symm Ts
  have h2T : 2 • T = 0 := by rw [← map_nsmul, h2Ts, map_zero]
  have hPT_ne : P + T ≠ 0 := fun h0 ↦
    Point.some_ne_zero hns_s (hePTs ▸ by simpa [T, map_add] using congrArg e h0)
  have hxPT : (P + T).xCoord = x := by
    rw [← xCoord_splitCurvePointAddEquiv r s n (P + T), map_add, e.apply_symm_apply,
      hePTs, Point.xCoord_some]
  have hyPT : (P + T).yCoord = y := by
    rw [← yCoord_splitCurvePointAddEquiv r s n (P + T), map_add, e.apply_symm_apply,
      hePTs, Point.yCoord_some]
  have hns : ((thetaCongruentCurve r s n).baseChange F).toAffine.Nonsingular x y := by
    rw [← hxPT, ← hyPT]; exact Point.nonsingular_coords hPT_ne
  have hPT_eq : P + T = Point.some x y hns :=
    Point.eq_of_coords hPT_ne (Point.some_ne_zero hns)
      (hxPT.trans (Point.xCoord_some hns).symm) (hyPT.trans (Point.yCoord_some hns).symm)
  have hge : 2 * (r : F) * ((r : F) - (s : F)) * (n : F) ^ 2 ≤
      (x - ((r : F) - (s : F)) * (n : F)) ^ 2 := by
    have hprod : (((r : F) - (s : F)) * (n : F) - -((r : F) + (s : F)) * (n : F)) *
        (((r : F) - (s : F)) * (n : F) - 0) =
        2 * (r : F) * ((r : F) - (s : F)) * (n : F) ^ 2 := by ring
    linarith
  obtain ⟨hUV_le, hTri⟩ := thetaTriangleOfAbscissaGe hrs hn hns.1 hx hy hge
  set U := 2 * (r : F) * (n : F) * x / |y|
  set V := (x ^ 2 + 2 * (s : F) * (n : F) * x -
    ((r : F) ^ 2 - (s : F) ^ 2) * (n : F) ^ 2) / |y|
  set W := (x ^ 2 + ((r : F) ^ 2 - (s : F) ^ 2) * (n : F) ^ 2) / |y|
  have hy_abs_ne : |y| ≠ 0 := (abs_pos.mpr hy).ne'
  have hr_ne : (r : F) ≠ 0 := (Int.cast_pos.mpr hrs.r_pos).ne'
  have hn_ne : (n : F) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hx_ne : x ≠ 0 := (h23.trans hx).ne'
  have hlift_x : (thetaTriangleLift hrs hTri).xCoord = x := by
    rw [xCoord_thetaTriangleLift]
    have hVW : V + W = 2 * x * (x + (s : F) * (n : F)) / |y| := by
      change _ / |y| + _ / |y| = _; rw [← add_div]; congr 1; ring
    rw [hVW]
    change (r : F) * (n : F) * (2 * x * (x + (s : F) * (n : F)) / |y|) /
        (2 * (r : F) * (n : F) * x / |y|) - (s : F) * (n : F) = x
    field_simp [hy_abs_ne, hr_ne, hn_ne, hx_ne]
    ring
  have h2P_eq_PT : 2 • P = 2 • Point.some x y hns := by rw [← hPT_eq, smul_add, h2T, add_zero]
  have hPorNeg := Point.eq_or_eq_neg_of_xCoord_eq (Point.some_ne_zero hns)
    (thetaTriangleLift_ne_zero hrs hTri) (by simp [hlift_x])
  refine ⟨T, h2T, x, y, hns, hPT_eq, hx, hy, hge, hUV_le, hTri, ?_, ?_⟩
  · rcases hPorNeg with hEq | hNeg
    · rw [h2P_eq_PT, hEq, xCoord_two_nsmul_thetaTriangleLift]
    · rw [h2P_eq_PT, hNeg, smul_neg, Point.xCoord_neg, xCoord_two_nsmul_thetaTriangleLift]
  · rcases hPorNeg with hEq | hNeg
    · exact Or.inl (by rw [h2P_eq_PT, hEq, yCoord_two_nsmul_thetaTriangleLift])
    · right
      have h2ne := two_nsmul_thetaTriangleLift_ne_zero hrs hTri
      rw [h2P_eq_PT, hNeg, smul_neg, Point.yCoord_neg h2ne]
      simp only [Affine.negY, a₁_of_isCharNeTwoNF, a₃_of_isCharNeTwoNF, zero_mul, sub_zero,
        yCoord_two_nsmul_thetaTriangleLift]
      rfl

private lemma isSquares_of_mem_doublePoints (hrs : IsRationalCosinePair r s) (hn : 0 < n)
    {Q : ((thetaCongruentCurve r s n).baseChange F).toAffine.Point}
    (h2Q : ∃ P, 2 • P = Q) (hQ_ne : Q ≠ 0) :
    IsSquare (Q.xCoord + ((r : F) + (s : F)) * (n : F)) ∧
      IsSquare Q.xCoord ∧
      IsSquare (Q.xCoord - ((r : F) - (s : F)) * (n : F)) := by
  set e := splitCurvePointAddEquiv (F := F) r s n
  obtain ⟨h12, h23⟩ := roots_lt_of_isRationalCosinePair (F := F) hrs hn
  have h13 := h12.trans h23
  have heQ_ne : e Q ≠ 0 := fun h0 ↦ hQ_ne (e.injective (h0.trans (map_zero e).symm))
  obtain ⟨P, hP⟩ := h2Q
  have h2eP : 2 • e P = Point.some (e Q).xCoord (e Q).yCoord (Point.nonsingular_coords heQ_ne) := by
    rw [Point.some_coords heQ_ne, ← map_nsmul, hP]
  obtain ⟨hsq₁, hsq₂, hsq₃⟩ := (exists_two_nsmul_eq_some_splitCubicCurve_iff
    (two_ne_zero (α := F)) h12.ne h13.ne h23.ne (Point.nonsingular_coords heQ_ne)).mp ⟨e P, h2eP⟩
  rw [xCoord_splitCurvePointAddEquiv] at hsq₁ hsq₂ hsq₃
  exact ⟨by convert hsq₁ using 1; ring, by simpa using hsq₂, hsq₃⟩

private lemma isThetaTriangle_of_nonneg_sq_roots (hrs : IsRationalCosinePair r s) (hn : 0 < n)
    {u a b c : F} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ha_sq : a ^ 2 = u + ((r : F) + (s : F)) * (n : F))
    (hb_sq : b ^ 2 = u - ((r : F) - (s : F)) * (n : F))
    (hc_sq : c ^ 2 = u) :
    a - b ≤ a + b ∧ IsThetaTriangle r s n (a - b) (a + b) (2 * c) := by
  have hr : (0 : F) < (r : F) := Int.cast_pos.mpr hrs.r_pos
  have hnF : (0 : F) < (n : F) := Nat.cast_pos.mpr hn
  obtain ⟨_, hroot₃⟩ := roots_lt_of_isRationalCosinePair (F := F) hrs hn
  have hprod : (a - b) * (a + b) = 2 * (r : F) * (n : F) := by linear_combination ha_sq - hb_sq
  have hprod_pos : 0 < (a - b) * (a + b) := hprod ▸ mul_pos (mul_pos zero_lt_two hr) hnF
  have hab_pos : 0 < a + b := by
    by_contra hle
    have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    rw [ha0, hb0] at hprod_pos; norm_num at hprod_pos
  have hc_pos : 0 < c := by
    by_contra hle
    have hc0 : c = 0 := le_antisymm (not_lt.mp hle) hc
    linarith [hc0 ▸ hc_sq, sq_nonneg b]
  refine ⟨by linarith,
    isThetaTriangle_iff.mpr ⟨pos_of_mul_pos_left hprod_pos hab_pos.le, hab_pos,
      mul_pos zero_lt_two hc_pos, by simpa using hprod, ?_⟩⟩
  rw [hprod, two_s_div_r_mul_two_r_n hr.ne']
  linear_combination 4 * hc_sq - 2 * ha_sq - 2 * hb_sq

end PointTriangleBijection

section PointTriangleEquiv

/-- Forward map `φ : S(F) → T(F)` sending an ordered `(F, θ, n)`-triangle `(U, V, W)` with `U ≤ V`
to `2 • thetaTriangleLift = (W ^ 2 / 4, W * (V ^ 2 - U ^ 2) / 8)`. -/
noncomputable def thetaTriangleToDoublePoint
    (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {r s : ℤ} {n : ℕ} (hrs : IsRationalCosinePair r s)
    (T : {T : F × F × F // T.1 ≤ T.2.1 ∧ IsThetaTriangle r s n T.1 T.2.1 T.2.2}) :
    {Q : ((thetaCongruentCurve r s n).baseChange F).toAffine.Point //
      (∃ P, 2 • P = Q) ∧ Q ≠ 0 ∧ 0 ≤ Q.yCoord} :=
  ⟨2 • thetaTriangleLift hrs T.2.2,
    ⟨thetaTriangleLift hrs T.2.2, rfl⟩,
    two_nsmul_thetaTriangleLift_ne_zero hrs T.2.2,
    by
      rw [yCoord_two_nsmul_thetaTriangleLift]
      obtain ⟨hU, _, hW, _, _⟩ := isThetaTriangle_iff.mp T.2.2
      exact div_nonneg (mul_nonneg hW.le (sub_nonneg.mpr (pow_le_pow_left₀ hU.le T.2.1 2)))
        (by norm_num)⟩

/-- Definitional unfolding of `thetaTriangleToDoublePoint`. -/
theorem thetaTriangleToDoublePoint_def
    (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {r s : ℤ} {n : ℕ} (hrs : IsRationalCosinePair r s)
    (T : {T : F × F × F // T.1 ≤ T.2.1 ∧ IsThetaTriangle r s n T.1 T.2.1 T.2.2}) :
    (thetaTriangleToDoublePoint F hrs T :
        ((thetaCongruentCurve r s n).baseChange F).toAffine.Point) =
      2 • thetaTriangleLift hrs T.2.2 := by
  rfl

/-- Inverse map `ψ : T(F) → S(F)` sending a nonzero point `Q = (u, v) ∈ 2 • E_{n,θ}(F)` with
`0 ≤ v` to `(√(u + (r + s) * n) - √(u - (r - s) * n), √(u + (r + s) * n) + √(u - (r - s) * n),
2 * √u)`, defined over any linearly ordered field `F` via nonnegative square roots in `F`. -/
noncomputable def doublePointToThetaTriangle
    (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {r s : ℤ} {n : ℕ} (hrs : IsRationalCosinePair r s) (hn : 0 < n)
    (Q : {Q : ((thetaCongruentCurve r s n).baseChange F).toAffine.Point //
      (∃ P, 2 • P = Q) ∧ Q ≠ 0 ∧ 0 ≤ Q.yCoord}) :
    {T : F × F × F // T.1 ≤ T.2.1 ∧ IsThetaTriangle r s n T.1 T.2.1 T.2.2} :=
  let hsq := isSquares_of_mem_doublePoints hrs hn Q.2.1 Q.2.2.1
  ⟨(nonnegSqrtOfIsSquare hsq.1 - nonnegSqrtOfIsSquare hsq.2.2,
      nonnegSqrtOfIsSquare hsq.1 + nonnegSqrtOfIsSquare hsq.2.2,
      2 * nonnegSqrtOfIsSquare hsq.2.1),
    isThetaTriangle_of_nonneg_sq_roots hrs hn
      (nonnegSqrtOfIsSquare_nonneg hsq.1)
      (nonnegSqrtOfIsSquare_nonneg hsq.2.2)
      (nonnegSqrtOfIsSquare_nonneg hsq.2.1)
      (nonnegSqrtOfIsSquare_sq hsq.1)
      (nonnegSqrtOfIsSquare_sq hsq.2.2)
      (nonnegSqrtOfIsSquare_sq hsq.2.1)⟩

/-- Explicit characterization of `doublePointToThetaTriangle` in terms of any
nonnegative square roots `a, b, c` of `u + (r + s) * n`, `u - (r - s) * n`, and `u`. -/
theorem doublePointToThetaTriangle_eq_of_sq
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {r s : ℤ} {n : ℕ} (hrs : IsRationalCosinePair r s) (hn : 0 < n)
    (Q : {Q : ((thetaCongruentCurve r s n).baseChange F).toAffine.Point //
      (∃ P, 2 • P = Q) ∧ Q ≠ 0 ∧ 0 ≤ Q.yCoord})
    {a b c : F} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ha_sq : a ^ 2 = Q.1.xCoord + ((r : F) + (s : F)) * (n : F))
    (hb_sq : b ^ 2 = Q.1.xCoord - ((r : F) - (s : F)) * (n : F))
    (hc_sq : c ^ 2 = Q.1.xCoord) :
    (doublePointToThetaTriangle F hrs hn Q).1 = (a - b, a + b, 2 * c) := by
  let hsq := isSquares_of_mem_doublePoints hrs hn Q.2.1 Q.2.2.1
  have ha' := nonneg_eq_of_sq_eq (nonnegSqrtOfIsSquare_nonneg hsq.1) ha
    ((nonnegSqrtOfIsSquare_sq hsq.1).trans ha_sq.symm)
  have hb' := nonneg_eq_of_sq_eq (nonnegSqrtOfIsSquare_nonneg hsq.2.2) hb
    ((nonnegSqrtOfIsSquare_sq hsq.2.2).trans hb_sq.symm)
  have hc' := nonneg_eq_of_sq_eq (nonnegSqrtOfIsSquare_nonneg hsq.2.1) hc
    ((nonnegSqrtOfIsSquare_sq hsq.2.1).trans hc_sq.symm)
  change (nonnegSqrtOfIsSquare hsq.1 - nonnegSqrtOfIsSquare hsq.2.2,
      nonnegSqrtOfIsSquare hsq.1 + nonnegSqrtOfIsSquare hsq.2.2,
      2 * nonnegSqrtOfIsSquare hsq.2.1) = (a - b, a + b, 2 * c)
  rw [ha', hb', hc']

/-- Explicit bijection `S(F) ≃ T(F)` between ordered `(F, θ, n)`-triangles `(U, V, W)` satisfying
`U ≤ V` and nonzero doubled points `Q ∈ 2 • E_{n,θ}(F)` satisfying `0 ≤ Q.yCoord`, over any
linearly ordered field `F`. -/
noncomputable def thetaTriangleDoublePointEquiv
    (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {r s : ℤ} {n : ℕ} (hrs : IsRationalCosinePair r s) (hn : 0 < n) :
    {T : F × F × F // T.1 ≤ T.2.1 ∧ IsThetaTriangle r s n T.1 T.2.1 T.2.2} ≃
      {Q : ((thetaCongruentCurve r s n).baseChange F).toAffine.Point //
        (∃ P, 2 • P = Q) ∧ Q ≠ 0 ∧ 0 ≤ Q.yCoord} where
  toFun := thetaTriangleToDoublePoint F hrs
  invFun := doublePointToThetaTriangle F hrs hn
  left_inv T := by
    rcases T with ⟨⟨U, V, W⟩, hUV, hTri⟩
    obtain ⟨hU, hV, hW, _, _⟩ := isThetaTriangle_iff.mp hTri
    obtain ⟨hUV_eq, hW2_eq, _⟩ := thetaTriangle_cleared_eqs hrs hTri
    dsimp only at hU hV hW hUV hUV_eq hW2_eq
    apply Subtype.ext
    rw [doublePointToThetaTriangle_eq_of_sq hrs hn
      (thetaTriangleToDoublePoint F hrs ⟨(U, V, W), hUV, hTri⟩)
      (a := (U + V) / 2) (b := (V - U) / 2) (c := W / 2)]
    · ext <;> ring
    · exact div_nonneg (add_nonneg hU.le hV.le) zero_le_two
    · exact div_nonneg (sub_nonneg.mpr hUV) zero_le_two
    · exact div_nonneg hW.le zero_le_two
    · rw [thetaTriangleToDoublePoint_def, xCoord_two_nsmul_thetaTriangleLift]
      dsimp only; linear_combination -hW2_eq / 4 + hUV_eq / 2
    · rw [thetaTriangleToDoublePoint_def, xCoord_two_nsmul_thetaTriangleLift]
      dsimp only; linear_combination -hW2_eq / 4 - hUV_eq / 2
    · rw [thetaTriangleToDoublePoint_def, xCoord_two_nsmul_thetaTriangleLift]
      dsimp only; ring
  right_inv Q := by
    apply Subtype.ext
    let hsq := isSquares_of_mem_doublePoints hrs hn Q.2.1 Q.2.2.1
    set a := nonnegSqrtOfIsSquare hsq.1
    set c := nonnegSqrtOfIsSquare hsq.2.1
    set b := nonnegSqrtOfIsSquare hsq.2.2
    have ha_sq := nonnegSqrtOfIsSquare_sq hsq.1
    have hb_sq := nonnegSqrtOfIsSquare_sq hsq.2.2
    have hc_sq := nonnegSqrtOfIsSquare_sq hsq.2.1
    let T' := doublePointToThetaTriangle F hrs hn Q
    have hT' : T'.1 = (a - b, a + b, 2 * c) := rfl
    refine Point.eq_of_coords (thetaTriangleToDoublePoint F hrs T').2.2.1 Q.2.2.1 ?_ ?_
    · rw [thetaTriangleToDoublePoint_def, xCoord_two_nsmul_thetaTriangleLift, hT']
      dsimp only; linear_combination hc_sq
    · rw [thetaTriangleToDoublePoint_def, yCoord_two_nsmul_thetaTriangleLift, hT']
      dsimp only
      have hlhs : 2 * c * ((a + b) ^ 2 - (a - b) ^ 2) / 8 = c * a * b := by ring
      rw [hlhs]
      have hQ_eq := (equation_baseChange_thetaCongruentCurve_iff r s n Q.1.xCoord Q.1.yCoord).mp
        (Point.nonsingular_coords Q.2.2.1).1
      have hsq_eq : (c * a * b) ^ 2 = Q.1.yCoord ^ 2 := by
        linear_combination -hQ_eq + a ^ 2 * b ^ 2 * hc_sq + Q.1.xCoord * b ^ 2 * ha_sq +
          Q.1.xCoord * (Q.1.xCoord + ((r : F) + (s : F)) * (n : F)) * hb_sq
      exact nonneg_eq_of_sq_eq
        (mul_nonneg (mul_nonneg (nonnegSqrtOfIsSquare_nonneg hsq.2.1)
          (nonnegSqrtOfIsSquare_nonneg hsq.1)) (nonnegSqrtOfIsSquare_nonneg hsq.2.2))
        Q.2.2.2 hsq_eq

/-- Definitional unfolding of `thetaTriangleDoublePointEquiv` on triangles. -/
theorem thetaTriangleDoublePointEquiv_def
    (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {r s : ℤ} {n : ℕ} (hrs : IsRationalCosinePair r s) (hn : 0 < n)
    (T : {T : F × F × F // T.1 ≤ T.2.1 ∧ IsThetaTriangle r s n T.1 T.2.1 T.2.2}) :
    thetaTriangleDoublePointEquiv F hrs hn T = thetaTriangleToDoublePoint F hrs T := by
  rfl

/-- Abscissa `(W ^ 2 / 4)` of `thetaTriangleDoublePointEquiv` applied to `T`. -/
@[simp, grind =]
theorem xCoord_thetaTriangleDoublePointEquiv_apply
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {r s : ℤ} {n : ℕ} (hrs : IsRationalCosinePair r s) (hn : 0 < n)
    (T : {T : F × F × F // T.1 ≤ T.2.1 ∧ IsThetaTriangle r s n T.1 T.2.1 T.2.2}) :
    (thetaTriangleDoublePointEquiv F hrs hn T :
        ((thetaCongruentCurve r s n).baseChange F).toAffine.Point).xCoord =
      T.1.2.2 ^ 2 / 4 := by
  rw [thetaTriangleDoublePointEquiv_def, thetaTriangleToDoublePoint_def,
    xCoord_two_nsmul_thetaTriangleLift]

/-- Ordinate `(W * (V ^ 2 - U ^ 2) / 8)` of `thetaTriangleDoublePointEquiv` applied
to `T`. -/
@[simp, grind =]
theorem yCoord_thetaTriangleDoublePointEquiv_apply
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {r s : ℤ} {n : ℕ} (hrs : IsRationalCosinePair r s) (hn : 0 < n)
    (T : {T : F × F × F // T.1 ≤ T.2.1 ∧ IsThetaTriangle r s n T.1 T.2.1 T.2.2}) :
    (thetaTriangleDoublePointEquiv F hrs hn T :
        ((thetaCongruentCurve r s n).baseChange F).toAffine.Point).yCoord =
      T.1.2.2 * (T.1.2.1 ^ 2 - T.1.1 ^ 2) / 8 := by
  rw [thetaTriangleDoublePointEquiv_def, thetaTriangleToDoublePoint_def,
    yCoord_two_nsmul_thetaTriangleLift]

/-- Characterization of `(thetaTriangleDoublePointEquiv F hrs hn).symm Q` in terms of nonnegative
square roots `a, b, c` in `F` of `u + (r + s) * n`, `u - (r - s) * n`, and `u`. -/
theorem thetaTriangleDoublePointEquiv_symm_apply_of_sq
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {r s : ℤ} {n : ℕ} (hrs : IsRationalCosinePair r s) (hn : 0 < n)
    (Q : {Q : ((thetaCongruentCurve r s n).baseChange F).toAffine.Point //
      (∃ P, 2 • P = Q) ∧ Q ≠ 0 ∧ 0 ≤ Q.yCoord})
    {a b c : F} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ha_sq : a ^ 2 = Q.1.xCoord + ((r : F) + (s : F)) * (n : F))
    (hb_sq : b ^ 2 = Q.1.xCoord - ((r : F) - (s : F)) * (n : F))
    (hc_sq : c ^ 2 = Q.1.xCoord) :
    ((thetaTriangleDoublePointEquiv F hrs hn).symm Q).1 = (a - b, a + b, 2 * c) :=
  doublePointToThetaTriangle_eq_of_sq hrs hn Q ha hb hc ha_sq hb_sq hc_sq

/-- Over `ℝ`, `(thetaTriangleDoublePointEquiv ℝ hrs hn).symm Q` evaluates explicitly to
`(√(u + (r + s) * n) - √(u - (r - s) * n), √(u + (r + s) * n) + √(u - (r - s) * n), 2 * √u)` where
`u = Q.1.xCoord`. -/
@[simp]
theorem thetaTriangleDoublePointEquiv_symm_real_apply
    {r s : ℤ} {n : ℕ} (hrs : IsRationalCosinePair r s) (hn : 0 < n)
    (Q : {Q : ((thetaCongruentCurve r s n).baseChange ℝ).toAffine.Point //
      (∃ P, 2 • P = Q) ∧ Q ≠ 0 ∧ 0 ≤ Q.yCoord}) :
    ((thetaTriangleDoublePointEquiv ℝ hrs hn).symm Q).1 =
      (√(Q.1.xCoord + ((r : ℝ) + (s : ℝ)) * (n : ℝ)) -
          √(Q.1.xCoord - ((r : ℝ) - (s : ℝ)) * (n : ℝ)),
        √(Q.1.xCoord + ((r : ℝ) + (s : ℝ)) * (n : ℝ)) +
          √(Q.1.xCoord - ((r : ℝ) - (s : ℝ)) * (n : ℝ)),
        2 * √Q.1.xCoord) := by
  obtain ⟨⟨a₀, ha₀⟩, ⟨c₀, hc₀⟩, ⟨b₀, hb₀⟩⟩ :=
    isSquares_of_mem_doublePoints hrs hn Q.2.1 Q.2.2.1
  exact thetaTriangleDoublePointEquiv_symm_apply_of_sq hrs hn Q
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (Real.sq_sqrt (ha₀ ▸ mul_self_nonneg a₀))
    (Real.sq_sqrt (hb₀ ▸ mul_self_nonneg b₀))
    (Real.sq_sqrt (hc₀ ▸ mul_self_nonneg c₀))

end PointTriangleEquiv

/-! ### Fujiwara's criterion (Theorem 2.4, Part (1)) -/

section FujiwaraCriterion

/-- Over any linearly ordered field `F` and rational-cosine pair `(r, s)`, `n` is `(F, θ)`-congruent
if and only if `0 < n` and `(thetaCongruentCurve r s n).baseChange F` has an `F`-rational point `P`
with `2 • P ≠ 0`. -/
theorem isThetaCongruentOver_iff_exists_two_nsmul_ne_zero
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {r s : ℤ} {n : ℕ} (hrs : IsRationalCosinePair r s) :
    IsThetaCongruentOver F r s n ↔
      0 < n ∧ ∃ P : ((thetaCongruentCurve r s n).baseChange F).toAffine.Point, 2 • P ≠ 0 := by
  rw [isThetaCongruentOver_iff]
  refine ⟨fun ⟨hn, U, V, W, hT⟩ ↦
    ⟨hn, thetaTriangleLift hrs hT, two_nsmul_thetaTriangleLift_ne_zero hrs hT⟩,
    fun ⟨hn, P, hP⟩ ↦ ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hTri, _, _⟩ :=
    exists_add_twoTorsion_thetaTriangle hrs hn hP
  exact ⟨hn, _, _, _, hTri⟩

/-- Over `ℚ`, a positive natural number `n` is `θ`-congruent if and only if
`thetaCongruentCurve r s n` has a rational point `P` satisfying `2 • P ≠ 0`. -/
theorem isThetaCongruentOver_rat_iff_exists_two_nsmul_ne_zero
    {r s : ℤ} {n : ℕ} (hrs : IsRationalCosinePair r s) (hn : 0 < n) :
    IsThetaCongruentOver ℚ r s n ↔
      ∃ P : (thetaCongruentCurve r s n).toAffine.Point, 2 • P ≠ 0 := by
  rw [isThetaCongruentOver_iff_exists_two_nsmul_ne_zero hrs, and_iff_right hn]
  let e := Point.equivBaseChangeSelf (thetaCongruentCurve r s n).toAffine
  refine ⟨fun ⟨P, hP⟩ ↦ ⟨e.symm P, ?_⟩, fun ⟨P, hP⟩ ↦ ⟨e P, ?_⟩⟩
  · rw [← map_nsmul]; exact fun h0 ↦ hP (e.symm.injective (h0.trans (map_zero _).symm))
  · rw [← map_nsmul]; exact fun h0 ↦ hP (e.injective (h0.trans (map_zero _).symm))

private lemma two_nsmul_ne_zero_iff_order_gt_two {G : Type*} [AddGroup G] (P : G) :
    2 • P ≠ 0 ↔ ¬ IsOfFinAddOrder P ∨ 2 < addOrderOf P := by
  refine ⟨fun h2P ↦ ?_, fun h h2P ↦ ?_⟩
  · by_cases hfin : IsOfFinAddOrder P
    · right
      have hpos : 0 < addOrderOf P := addOrderOf_pos_iff.mpr hfin
      have h0P := addOrderOf_nsmul_eq_zero (x := P)
      have hne1 : addOrderOf P ≠ 1 := fun h1 ↦ by
        rw [h1, one_nsmul] at h0P; exact h2P (by rw [h0P, smul_zero])
      have hne2 : addOrderOf P ≠ 2 := fun h2 ↦ h2P (h2 ▸ h0P)
      omega
    · exact Or.inl hfin
  · have hfin : IsOfFinAddOrder P := isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, zero_lt_two, h2P⟩
    have hle : addOrderOf P ≤ 2 := addOrderOf_le_of_nsmul_eq_zero zero_lt_two h2P
    rcases h with hinf | hgt
    · exact hinf hfin
    · omega

/-- **Fujiwara's criterion**: for a positive natural number `n` and rational-cosine pair `(r, s)`,
`n` is `θ`-congruent over `ℚ` if and only if `thetaCongruentCurve r s n` possesses a `ℚ`-rational
point either of infinite order (`¬ IsOfFinAddOrder P`) or of finite order `2 < addOrderOf P`. -/
theorem isThetaCongruentOver_rat_iff_exists_order_gt_two
    {r s : ℤ} {n : ℕ} (hrs : IsRationalCosinePair r s) (hn : 0 < n) :
    IsThetaCongruentOver ℚ r s n ↔
      ∃ P : (thetaCongruentCurve r s n).toAffine.Point,
        ¬ IsOfFinAddOrder P ∨ 2 < addOrderOf P := by
  rw [isThetaCongruentOver_rat_iff_exists_two_nsmul_ne_zero hrs hn]
  exact exists_congr fun P ↦ two_nsmul_ne_zero_iff_order_gt_two P

end FujiwaraCriterion

/-! ### Classification of `(ℚ(√m), θ, n)`-triangles (Theorem 1.2 and Case 2 of Theorem 1.4) -/

section QuadraticTriangleClassification

private noncomputable def sideU {F : Type*} [Field F] (r : ℤ) (n : ℕ) (x y : F) : F :=
  2 * (r : F) * (n : F) * x / y

private noncomputable def sideV {F : Type*} [Field F] (r s : ℤ) (n : ℕ) (x y : F) : F :=
  (x ^ 2 + 2 * (s : F) * (n : F) * x - ((r : F) ^ 2 - (s : F) ^ 2) * (n : F) ^ 2) / y

private noncomputable def sideW {F : Type*} [Field F] (r s : ℤ) (n : ℕ) (x y : F) : F :=
  (x ^ 2 + ((r : F) ^ 2 - (s : F) ^ 2) * (n : F) ^ 2) / y

private lemma exists_positive_lift_via_equiv
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {r s : ℤ} {n : ℕ} {U V W : F} (hrs : IsRationalCosinePair r s)
    (hUV : U ≤ V) (hT : IsThetaTriangle r s n U V W) :
    ∃ x y : F, ((thetaCongruentCurve r s n).baseChange F).toAffine.Nonsingular x y ∧
      ((r : F) - (s : F)) * (n : F) < x ∧ 0 < y ∧
        U = sideU r n x y ∧ V = sideV r s n x y ∧ W = sideW r s n x y := by
  have hn : 0 < n := hT.n_pos
  let T₀ : {T : F × F × F // T.1 ≤ T.2.1 ∧ IsThetaTriangle r s n T.1 T.2.1 T.2.2} :=
    ⟨(U, V, W), hUV, hT⟩
  let Q₀ := thetaTriangleDoublePointEquiv F hrs hn T₀
  obtain ⟨P_raw, h2P_raw⟩ := Q₀.2.1
  have h2P_raw_ne : 2 • P_raw ≠ 0 := by rw [h2P_raw]; exact Q₀.2.2.1
  obtain ⟨_, _, x, y_raw, hns_raw, _, hx_gt, hy_raw_ne, _,
      hUV', hTri', h2Px, h2Py_or⟩ :=
    exists_add_twoTorsion_thetaTriangle hrs hn h2P_raw_ne
  let y : F := |y_raw|
  let T' : {T : F × F × F // T.1 ≤ T.2.1 ∧ IsThetaTriangle r s n T.1 T.2.1 T.2.2} :=
    ⟨(sideU r n x y, sideV r s n x y, sideW r s n x y), hUV', hTri'⟩
  have hQ₀_eq : thetaTriangleDoublePointEquiv F hrs hn T' = Q₀ := by
    apply Subtype.ext
    refine Point.eq_of_coords (thetaTriangleDoublePointEquiv F hrs hn T').2.2.1 Q₀.2.2.1 ?_ ?_
    · rw [xCoord_thetaTriangleDoublePointEquiv_apply, ← h2P_raw, h2Px]; rfl
    · rw [yCoord_thetaTriangleDoublePointEquiv_apply]
      have hy_nonneg : 0 ≤ sideW r s n x y * (sideV r s n x y ^ 2 - sideU r n x y ^ 2) / 8 := by
        have := (thetaTriangleDoublePointEquiv F hrs hn T').2.2.2
        rwa [yCoord_thetaTriangleDoublePointEquiv_apply] at this
      have hQ₀_nonneg : 0 ≤ (2 • P_raw).yCoord := by rw [h2P_raw]; exact Q₀.2.2.2
      change sideW r s n x y * (sideV r s n x y ^ 2 - sideU r n x y ^ 2) / 8 = Q₀.1.yCoord
      rw [← h2P_raw]
      rcases h2Py_or with hy_pos_br | hy_neg_br
      · exact hy_pos_br.symm
      · have hy_neg' : (2 • P_raw).yCoord =
            -(sideW r s n x y * (sideV r s n x y ^ 2 - sideU r n x y ^ 2) / 8) := hy_neg_br
        linarith
  have hT_eq := congrArg Subtype.val ((thetaTriangleDoublePointEquiv F hrs hn).injective hQ₀_eq)
  have hU_eq : U = sideU r n x y := (Prod.ext_iff.mp hT_eq).1.symm
  have hV_eq : V = sideV r s n x y := (Prod.ext_iff.mp (Prod.ext_iff.mp hT_eq).2).1.symm
  have hW_eq : W = sideW r s n x y := (Prod.ext_iff.mp (Prod.ext_iff.mp hT_eq).2).2.symm
  have hns : ((thetaCongruentCurve r s n).baseChange F).toAffine.Nonsingular x y := by
    rcases le_or_gt 0 y_raw with hnn | hneg
    · simpa [y, abs_of_nonneg hnn] using hns_raw
    · have hnegP : -Point.some x y_raw hns_raw ≠ 0 := neg_ne_zero.mpr (Point.some_ne_zero hns_raw)
      have hx_neg : (-Point.some x y_raw hns_raw).xCoord = x := by simp
      have hy_neg : (-Point.some x y_raw hns_raw).yCoord = y := by
        rw [Point.yCoord_neg (Point.some_ne_zero hns_raw), Point.xCoord_some, Point.yCoord_some]
        simp [Affine.negY, a₁_of_isCharNeTwoNF, a₃_of_isCharNeTwoNF, y, abs_of_neg hneg]
      rw [← hx_neg, ← hy_neg]
      exact Point.nonsingular_coords hnegP
  exact ⟨x, y, hns, hx_gt, abs_pos.mpr hy_raw_ne, hU_eq, hV_eq, hW_eq⟩

private lemma mem_range_rat_iff_apply_eq_self {m : ℕ} (hm : 1 < m) (hsq : Squarefree m)
    {σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m}
    (hσ : Subgroup.zpowers σ = ⊤) (z : Real.ratSqrtSubfield m) :
    z ∈ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) ↔ σ z = z := by
  have hd := not_isSquare_of_one_lt_of_squarefree hm hsq
  rw [eq_ratSqrtConjAlgEquiv_of_zpowers_eq_top hd hσ, ratSqrtConjAlgEquiv_eq_self_iff hd]

private lemma mul_ratSqrtGen_mem_range_iff_apply_eq_neg {m : ℕ} (hm : 1 < m) (hsq : Squarefree m)
    {σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m}
    (hσ : Subgroup.zpowers σ = ⊤) (z : Real.ratSqrtSubfield m) :
    z * ratSqrtGen m ∈ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) ↔ σ z = -z := by
  have hd := not_isSquare_of_one_lt_of_squarefree hm hsq
  rw [eq_ratSqrtConjAlgEquiv_of_zpowers_eq_top hd hσ, ratSqrtConjAlgEquiv_eq_neg_iff hd]

private lemma apply_apply_of_zpowers_eq_top {m : ℕ} (hm : 1 < m) (hsq : Squarefree m)
    {σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m}
    (hσ : Subgroup.zpowers σ = ⊤) (z : Real.ratSqrtSubfield m) : σ (σ z) = z := by
  have hd := not_isSquare_of_one_lt_of_squarefree hm hsq
  rw [eq_ratSqrtConjAlgEquiv_of_zpowers_eq_top hd hσ, ratSqrtConjAlgEquiv_apply_apply hd]

private lemma split_add_galois_eq_twoTorsion_coords {m : ℕ} {r s : ℤ} {n : ℕ}
    (σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m)
    {x y : Real.ratSqrtSubfield m}
    (hns : ((thetaCongruentCurve r s n).baseChange
      (Real.ratSqrtSubfield m)).toAffine.Nonsingular x y)
    {T_sp : (splitCubic
      (-((r : Real.ratSqrtSubfield m) + (s : Real.ratSqrtSubfield m)) *
        (n : Real.ratSqrtSubfield m)) 0
      (((r : Real.ratSqrtSubfield m) - (s : Real.ratSqrtSubfield m)) *
        (n : Real.ratSqrtSubfield m))).toAffine.Point}
    (hT2 : T_sp + T_sp = 0)
    (hsum : splitCurvePointAddEquiv r s n
      (Point.some x y hns + galoisPointEquiv (thetaCongruentCurve r s n) σ (Point.some x y hns)) =
      T_sp) :
    ∃ hns_sp,
      splitCurvePointAddEquiv r s n (Point.some x y hns) = Point.some x y hns_sp ∧
        (Point.some x y hns_sp + T_sp).xCoord = σ x ∧
        (Point.some x y hns_sp + T_sp).yCoord = -σ y := by
  set P := Point.some x y hns
  set e := splitCurvePointAddEquiv (F := Real.ratSqrtSubfield m) r s n
  have heP_ne : e P ≠ 0 :=
    fun h0 ↦ Point.some_ne_zero hns (e.injective (h0.trans (map_zero e).symm))
  obtain ⟨_, _, hns_sp, heP_sp⟩ := Point.exists_eq_some_of_ne_zero heP_ne
  have hx_sp : (e P).xCoord = x := by simp [e, xCoord_splitCurvePointAddEquiv, P]
  have hy_sp : (e P).yCoord = y := by simp [e, yCoord_splitCurvePointAddEquiv, P]
  rw [heP_sp, Point.xCoord_some] at hx_sp
  rw [heP_sp, Point.yCoord_some] at hy_sp
  subst hx_sp hy_sp
  have he_trans : e P + T_sp = -e (galoisPointEquiv (thetaCongruentCurve r s n) σ P) := by
    apply eq_neg_of_add_eq_zero_left
    calc e P + T_sp + e (galoisPointEquiv (thetaCongruentCurve r s n) σ P)
      _ = e (P + galoisPointEquiv (thetaCongruentCurve r s n) σ P) + T_sp := by
        rw [map_add]; abel
      _ = T_sp + T_sp := by rw [hsum]
      _ = 0 := hT2
  have hσP_ne0 : e (galoisPointEquiv (thetaCongruentCurve r s n) σ P) ≠ 0 := fun h0 ↦
    Point.some_ne_zero hns
      ((galoisPointEquiv (thetaCongruentCurve r s n) σ).injective
        ((e.injective (h0.trans (map_zero e).symm)).trans (map_zero _).symm))
  refine ⟨hns_sp, heP_sp, ?_, ?_⟩
  · rw [← heP_sp, he_trans, Point.xCoord_neg, xCoord_splitCurvePointAddEquiv,
      xCoord_galoisPointEquiv]
    simp [P]
  · rw [← heP_sp, he_trans, Point.yCoord_neg hσP_ne0, xCoord_splitCurvePointAddEquiv,
      yCoord_splitCurvePointAddEquiv, yCoord_galoisPointEquiv]
    simp [P, Affine.negY, a₁_of_isCharNeTwoNF, a₃_of_isCharNeTwoNF]

private lemma classify_case_type1 {m : ℕ} {r s : ℤ} {n : ℕ}
    {x y : Real.ratSqrtSubfield m} (hm : 1 < m) (hsq : Squarefree m)
    {σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m}
    (hσ : Subgroup.zpowers σ = ⊤) (hσx : σ x = x) (hσy : σ y = -y) :
    IsThetaTriangleType1 m (sideU r n x y) (sideV r s n x y) (sideW r s n x y) := by
  rw [isThetaTriangleType1_iff,
    mul_ratSqrtGen_mem_range_iff_apply_eq_neg hm hsq hσ,
    mul_ratSqrtGen_mem_range_iff_apply_eq_neg hm hsq hσ,
    mul_ratSqrtGen_mem_range_iff_apply_eq_neg hm hsq hσ]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [sideU, sideV, sideW, map_div₀, map_add, map_sub, map_mul, map_pow, map_ofNat,
      map_intCast, map_natCast, hσx, hσy, div_neg]

private lemma classify_case_type2 {m : ℕ} {r s : ℤ} {n : ℕ}
    {x y : Real.ratSqrtSubfield m} (hm : 1 < m) (hsq : Squarefree m)
    {σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m}
    (hσ : Subgroup.zpowers σ = ⊤) (hy_ne : y ≠ 0)
    (hprod : (σ x - 0) * (x - 0) =
      (0 - -((r : Real.ratSqrtSubfield m) + (s : Real.ratSqrtSubfield m)) *
        (n : Real.ratSqrtSubfield m)) *
      (0 - ((r : Real.ratSqrtSubfield m) - (s : Real.ratSqrtSubfield m)) *
        (n : Real.ratSqrtSubfield m)))
    (hord : -σ y * (x - 0) = -y * (σ x - 0)) :
    IsThetaTriangleType2 m (sideU r n x y) (sideV r s n x y) (sideW r s n x y) := by
  have hσ_inv := apply_apply_of_zpowers_eq_top hm hsq hσ
  have hσy_ne : σ y ≠ 0 := fun h0 ↦ hy_ne (σ.injective (h0.trans (map_zero σ).symm))
  have hx_prod : σ x * x = -(((r : Real.ratSqrtSubfield m) ^ 2 -
      (s : Real.ratSqrtSubfield m) ^ 2) * (n : Real.ratSqrtSubfield m) ^ 2) := by
    linear_combination hprod
  have hx_div : σ (x / y) = x / y := by
    rw [map_div₀, div_eq_div_iff hσy_ne hy_ne]; linear_combination hord
  have hU' : sideU r n x y =
      2 * (r : Real.ratSqrtSubfield m) * (n : Real.ratSqrtSubfield m) * (x / y) := by
    rw [sideU]; ring
  have hV' : sideV r s n x y = (x / y) * (x + σ x +
      2 * (s : Real.ratSqrtSubfield m) * (n : Real.ratSqrtSubfield m)) := by
    rw [sideV, div_eq_iff hy_ne, div_mul_mul_cancel hy_ne]; linear_combination -hx_prod
  have hW' : sideW r s n x y = (x / y) * (x - σ x) := by
    rw [sideW, div_eq_iff hy_ne, div_mul_mul_cancel hy_ne]; linear_combination hx_prod
  rw [isThetaTriangleType2_iff, mem_range_rat_iff_apply_eq_self hm hsq hσ,
    mem_range_rat_iff_apply_eq_self hm hsq hσ,
    mul_ratSqrtGen_mem_range_iff_apply_eq_neg hm hsq hσ, hU', hV', hW']
  refine ⟨by simp only [map_mul, map_ofNat, map_intCast, map_natCast, hx_div],
    by rw [map_mul, hx_div]; simp only [map_add, map_mul, map_ofNat, map_intCast, map_natCast,
      hσ_inv]; ring,
    by rw [map_mul, hx_div, map_sub, hσ_inv]; ring⟩

private lemma classify_case_type3 {m : ℕ} {r s : ℤ} {n : ℕ}
    {x y : Real.ratSqrtSubfield m} (hm : 1 < m) (hsq : Squarefree m)
    {σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m}
    (hσ : Subgroup.zpowers σ = ⊤)
    (hx_gt : ((r : Real.ratSqrtSubfield m) - (s : Real.ratSqrtSubfield m)) *
      (n : Real.ratSqrtSubfield m) < x)
    (hy_pos : 0 < y) (hσ_pair_ne : σ x ≠ x ∨ σ y ≠ y)
    (hprod : (σ x - ((r : Real.ratSqrtSubfield m) - (s : Real.ratSqrtSubfield m)) *
        (n : Real.ratSqrtSubfield m)) *
      (x - ((r : Real.ratSqrtSubfield m) - (s : Real.ratSqrtSubfield m)) *
        (n : Real.ratSqrtSubfield m)) =
      (((r : Real.ratSqrtSubfield m) - (s : Real.ratSqrtSubfield m)) *
        (n : Real.ratSqrtSubfield m) -
        -((r : Real.ratSqrtSubfield m) + (s : Real.ratSqrtSubfield m)) *
        (n : Real.ratSqrtSubfield m)) *
      (((r : Real.ratSqrtSubfield m) - (s : Real.ratSqrtSubfield m)) *
        (n : Real.ratSqrtSubfield m) - 0))
    (hord : -σ y * (x - ((r : Real.ratSqrtSubfield m) - (s : Real.ratSqrtSubfield m)) *
        (n : Real.ratSqrtSubfield m)) =
      -y * (σ x - ((r : Real.ratSqrtSubfield m) - (s : Real.ratSqrtSubfield m)) *
        (n : Real.ratSqrtSubfield m))) :
    IsThetaTriangleType3 m σ (sideU r n x y) (sideV r s n x y) (sideW r s n x y) := by
  have hσ_inv := apply_apply_of_zpowers_eq_top hm hsq hσ
  have hy_ne : y ≠ 0 := hy_pos.ne'
  have hσy_ne : σ y ≠ 0 := fun h0 ↦ hy_ne (σ.injective (h0.trans (map_zero σ).symm))
  set z := x - ((r : Real.ratSqrtSubfield m) - (s : Real.ratSqrtSubfield m)) *
    (n : Real.ratSqrtSubfield m)
  have hz_pos : 0 < z := sub_pos.mpr hx_gt
  have hσz_eq : σ z = σ x - ((r : Real.ratSqrtSubfield m) - (s : Real.ratSqrtSubfield m)) *
      (n : Real.ratSqrtSubfield m) := by simp [z, map_sub, map_mul, map_intCast, map_natCast]
  have hz_prod : σ z * z = 2 * (r : Real.ratSqrtSubfield m) *
      ((r : Real.ratSqrtSubfield m) - (s : Real.ratSqrtSubfield m)) *
      (n : Real.ratSqrtSubfield m) ^ 2 := by rw [hσz_eq]; linear_combination hprod
  have hz_div : σ (z / y) = z / y := by
    rw [map_div₀, div_eq_div_iff hσy_ne hy_ne, hσz_eq]; linear_combination hord
  have hx_z : x = z + ((r : Real.ratSqrtSubfield m) - (s : Real.ratSqrtSubfield m)) *
      (n : Real.ratSqrtSubfield m) := by ring
  have hU' : sideU r n x y = (z / y) * (σ z + 2 * (r : Real.ratSqrtSubfield m) *
      (n : Real.ratSqrtSubfield m)) := by
    rw [sideU, div_eq_iff hy_ne, div_mul_mul_cancel hy_ne, hx_z]; linear_combination -hz_prod
  have hV' : sideV r s n x y = (z / y) * (z + 2 * (r : Real.ratSqrtSubfield m) *
      (n : Real.ratSqrtSubfield m)) := by
    rw [sideV, div_eq_iff hy_ne, div_mul_mul_cancel hy_ne, hx_z]; ring
  have hW' : sideW r s n x y = (z / y) * (z + σ z + 2 * ((r : Real.ratSqrtSubfield m) -
      (s : Real.ratSqrtSubfield m)) * (n : Real.ratSqrtSubfield m)) := by
    rw [sideW, div_eq_iff hy_ne, div_mul_mul_cancel hy_ne, hx_z]; linear_combination -hz_prod
  have hσU : σ (sideU r n x y) = sideV r s n x y := by
    rw [hU', hV', map_mul, hz_div]
    simp only [map_add, map_mul, map_ofNat, map_intCast, map_natCast, hσ_inv]
  have hσx_ne : σ x ≠ x := fun hx_eq ↦ by
    have hσy_eq : σ y = y := mul_right_cancel₀ hz_pos.ne' (by rw [hx_eq] at hord; linarith)
    exact hσ_pair_ne.elim (fun h ↦ h hx_eq) (fun h ↦ h hσy_eq)
  have hUV_ne : sideU r n x y ≠ sideV r s n x y := fun hEq ↦ hσx_ne <| by
    rw [hU', hV'] at hEq
    have hz_eq := mul_left_cancel₀ (div_pos hz_pos hy_pos).ne' hEq
    rw [hσz_eq] at hz_eq; dsimp only [z] at hz_eq; linarith
  rw [isThetaTriangleType3_iff, mem_range_rat_iff_apply_eq_self hm hsq hσ,
    mem_range_rat_iff_apply_eq_self hm hsq hσ, mem_range_rat_iff_apply_eq_self hm hsq hσ]
  refine ⟨fun hUf ↦ hUV_ne (hUf.symm.trans hσU), fun hVf ↦ hUV_ne ?_, hσU, ?_⟩
  · have hσV : σ (sideV r s n x y) = sideU r n x y := by rw [← hσU, hσ_inv]
    exact (hVf.symm.trans hσV).symm
  · rw [hW', map_mul, hz_div]
    simp only [map_add, map_sub, map_mul, map_ofNat, map_intCast, map_natCast, hσ_inv]; ring

private lemma classify_case_type4 {m : ℕ} {r s : ℤ} {n : ℕ}
    {x y : Real.ratSqrtSubfield m} (hm : 1 < m) (hsq : Squarefree m)
    {σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m}
    (hσ : Subgroup.zpowers σ = ⊤)
    (hU_pos : 0 < sideU r n x y) (hV_pos : 0 < sideV r s n x y) (hy_ne : y ≠ 0)
    (hprod : (σ x - -((r : Real.ratSqrtSubfield m) + (s : Real.ratSqrtSubfield m)) *
        (n : Real.ratSqrtSubfield m)) *
      (x - -((r : Real.ratSqrtSubfield m) + (s : Real.ratSqrtSubfield m)) *
        (n : Real.ratSqrtSubfield m)) =
      (-((r : Real.ratSqrtSubfield m) + (s : Real.ratSqrtSubfield m)) *
        (n : Real.ratSqrtSubfield m) - 0) *
      (-((r : Real.ratSqrtSubfield m) + (s : Real.ratSqrtSubfield m)) *
        (n : Real.ratSqrtSubfield m) -
        ((r : Real.ratSqrtSubfield m) - (s : Real.ratSqrtSubfield m)) *
        (n : Real.ratSqrtSubfield m)))
    (hord : -σ y * (x - -((r : Real.ratSqrtSubfield m) + (s : Real.ratSqrtSubfield m)) *
        (n : Real.ratSqrtSubfield m)) =
      -y * (σ x - -((r : Real.ratSqrtSubfield m) + (s : Real.ratSqrtSubfield m)) *
        (n : Real.ratSqrtSubfield m))) :
    IsThetaTriangleType4 m σ (sideU r n x y) (sideV r s n x y) (sideW r s n x y) := by
  have hσ_inv := apply_apply_of_zpowers_eq_top hm hsq hσ
  have hσy_ne : σ y ≠ 0 := fun h0 ↦ hy_ne (σ.injective (h0.trans (map_zero σ).symm))
  set w := x + ((r : Real.ratSqrtSubfield m) + (s : Real.ratSqrtSubfield m)) *
    (n : Real.ratSqrtSubfield m)
  have hσw_eq : σ w = σ x + ((r : Real.ratSqrtSubfield m) + (s : Real.ratSqrtSubfield m)) *
      (n : Real.ratSqrtSubfield m) := by simp [w, map_add, map_mul, map_intCast, map_natCast]
  have hw_prod : σ w * w = 2 * (r : Real.ratSqrtSubfield m) *
      ((r : Real.ratSqrtSubfield m) + (s : Real.ratSqrtSubfield m)) *
      (n : Real.ratSqrtSubfield m) ^ 2 := by rw [hσw_eq]; linear_combination hprod
  have hw_div : σ (w / y) = w / y := by
    rw [map_div₀, div_eq_div_iff hσy_ne hy_ne, hσw_eq]; linear_combination hord
  have hx_w : x = w - ((r : Real.ratSqrtSubfield m) + (s : Real.ratSqrtSubfield m)) *
      (n : Real.ratSqrtSubfield m) := by ring
  have hU' : sideU r n x y = (w / y) * (2 * (r : Real.ratSqrtSubfield m) *
      (n : Real.ratSqrtSubfield m) - σ w) := by
    rw [sideU, div_eq_iff hy_ne, div_mul_mul_cancel hy_ne, hx_w]; linear_combination hw_prod
  have hV' : sideV r s n x y = (w / y) * (w - 2 * (r : Real.ratSqrtSubfield m) *
      (n : Real.ratSqrtSubfield m)) := by
    rw [sideV, div_eq_iff hy_ne, div_mul_mul_cancel hy_ne, hx_w]; ring
  have hW' : sideW r s n x y = (w / y) * (w + σ w - 2 * ((r : Real.ratSqrtSubfield m) +
      (s : Real.ratSqrtSubfield m)) * (n : Real.ratSqrtSubfield m)) := by
    rw [sideW, div_eq_iff hy_ne, div_mul_mul_cancel hy_ne, hx_w]; linear_combination -hw_prod
  have hσU : σ (sideU r n x y) = -sideV r s n x y := by
    rw [hU', hV', map_mul, hw_div]
    simp only [map_sub, map_mul, map_ofNat, map_intCast, map_natCast, hσ_inv]; ring
  rw [isThetaTriangleType4_iff, mem_range_rat_iff_apply_eq_self hm hsq hσ,
    mem_range_rat_iff_apply_eq_self hm hsq hσ, mem_range_rat_iff_apply_eq_self hm hsq hσ]
  refine ⟨fun hUf ↦ by linarith [hUf.symm.trans hσU], fun hVf ↦ ?_, hσU, ?_⟩
  · have hσV : σ (sideV r s n x y) = -sideU r n x y := by
      calc σ (sideV r s n x y) = σ (-σ (sideU r n x y)) := by rw [hσU, neg_neg]
        _ = -sideU r n x y := by rw [map_neg, hσ_inv]
    linarith [hVf.symm.trans hσV]
  · rw [hW', map_mul, hw_div]
    simp only [map_sub, map_add, map_mul, map_ofNat, map_intCast, map_natCast, hσ_inv]; ring

/-- **Classification of `(ℚ(√m), θ, n)`-triangles**: for square-free `m > 1`, rational-cosine pair
`(r, s)`, generator `σ` of `Gal(ℚ(√m) / ℚ)`, and `n` not `θ`-congruent over `ℚ`, every
`(ℚ(√m), θ, n)`-triangle `(U, V, W)` with `U ≤ V` belongs to one of Types 1, 2, 3, or 4. -/
theorem isThetaTriangle_type_classification
    {m : ℕ} {r s : ℤ} {n : ℕ} {U V W : Real.ratSqrtSubfield m}
    (hrs : IsRationalCosinePair r s) (hm : 1 < m) (hsq : Squarefree m)
    (hn_not : ¬ IsThetaCongruentOver ℚ r s n)
    {σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m}
    (hσ : Subgroup.zpowers σ = ⊤) (hUV : U ≤ V)
    (hT : IsThetaTriangle r s n U V W) :
    IsThetaTriangleType1 m U V W ∨
      IsThetaTriangleType2 m U V W ∨
      IsThetaTriangleType3 m σ U V W ∨
      IsThetaTriangleType4 m σ U V W := by
  have hn : 0 < n := hT.n_pos
  have hd := not_isSquare_of_one_lt_of_squarefree hm hsq
  have hσ_ne := ne_refl_of_zpowers_eq_top_ratSqrtSubfield hm hsq hσ
  obtain ⟨x, y, hns, hx_gt, hy_pos, hU_eq, hV_eq, hW_eq⟩ :=
    exists_positive_lift_via_equiv hrs hUV hT
  set P := Point.some x y hns
  have hPP_ne : P + P ≠ 0 := by
    have hne : y ≠ ((thetaCongruentCurve r s n).baseChange
        (Real.ratSqrtSubfield m)).toAffine.negY x y := by
      simp only [Affine.negY, a₁_of_isCharNeTwoNF, a₃_of_isCharNeTwoNF, zero_mul, sub_zero]
      linarith
    rw [Point.add_self_of_Y_ne hne]
    exact Point.some_ne_zero _
  have hfix : galoisPointEquiv (thetaCongruentCurve r s n) σ
      (P + galoisPointEquiv (thetaCongruentCurve r s n) σ P) =
      P + galoisPointEquiv (thetaCongruentCurve r s n) σ P := by
    rw [map_add, galoisPointEquiv_apply_apply, add_comm]
  have hmem : P + galoisPointEquiv (thetaCongruentCurve r s n) σ P ∈
      Set.range (ratToQuadPointHom (thetaCongruentCurve r s n) m) := by
    rw [range_ratToQuadPointHom (thetaCongruentCurve r s n) hd hσ_ne]; exact hfix
  obtain ⟨Q_rat, hQ_rat⟩ := hmem
  have h2Q_rat : 2 • Q_rat = 0 := by
    by_contra h2Q_ne
    exact hn_not ((isThetaCongruentOver_rat_iff_exists_two_nsmul_ne_zero hrs hn).mpr
      ⟨Q_rat, h2Q_ne⟩)
  have h2sum : 2 • (P + galoisPointEquiv (thetaCongruentCurve r s n) σ P) = 0 := by
    rw [← hQ_rat, two_nsmul, ← map_add, ← two_nsmul, h2Q_rat, map_zero]
  have hσ_pair_ne : σ x ≠ x ∨ σ y ≠ y := by
    by_contra hboth
    push Not at hboth
    have hσP_eq : galoisPointEquiv (thetaCongruentCurve r s n) σ P = P :=
      Point.eq_of_coords
        (fun h0 ↦ Point.some_ne_zero hns
          ((galoisPointEquiv (thetaCongruentCurve r s n) σ).injective
            (h0.trans (map_zero _).symm)))
        (Point.some_ne_zero hns) (by simp [P, hboth.1]) (by simp [P, hboth.2])
    have hP_mem : P ∈ Set.range (ratToQuadPointHom (thetaCongruentCurve r s n) m) := by
      rw [range_ratToQuadPointHom (thetaCongruentCurve r s n) hd hσ_ne]; exact hσP_eq
    obtain ⟨Q₁, hQ₁⟩ := hP_mem
    have h2Q₁ : 2 • Q₁ = 0 := by
      by_contra hne
      exact hn_not ((isThetaCongruentOver_rat_iff_exists_two_nsmul_ne_zero hrs hn).mpr ⟨Q₁, hne⟩)
    exact hPP_ne (by rw [← hQ₁, ← map_add, ← two_nsmul, h2Q₁, map_zero])
  set e := splitCurvePointAddEquiv (F := Real.ratSqrtSubfield m) r s n
  obtain ⟨h12, h23⟩ := roots_lt_of_isRationalCosinePair (F := Real.ratSqrtSubfield m) hrs hn
  have h13 := h12.trans h23
  have h2esum : 2 • e (P + galoisPointEquiv (thetaCongruentCurve r s n) σ P) = 0 := by
    rw [← map_nsmul, h2sum, map_zero]
  obtain ⟨hU_pos, hV_pos, _, _, _⟩ := isThetaTriangle_iff.mp hT
  rw [hU_eq] at hU_pos ⊢
  rw [hV_eq] at hV_pos ⊢
  rw [hW_eq]
  rcases (two_nsmul_eq_zero_splitCubicCurve_iff (two_ne_zero (α := Real.ratSqrtSubfield m))
      h12.ne h13.ne h23.ne (e (P + galoisPointEquiv (thetaCongruentCurve r s n) σ P))).mp
      h2esum with h0 | hroot₁ | hroot₂ | hroot₃
  · left
    have hsum0 : P + galoisPointEquiv (thetaCongruentCurve r s n) σ P = 0 :=
      e.injective (h0.trans (map_zero e).symm)
    have hσP_neg : galoisPointEquiv (thetaCongruentCurve r s n) σ P = -P :=
      eq_neg_of_add_eq_zero_right hsum0
    have hσx : σ x = x := by simpa [P] using congrArg Point.xCoord hσP_neg
    have hσy : σ y = -y := by
      have hy_c := congrArg Point.yCoord hσP_neg
      rw [yCoord_galoisPointEquiv, Point.yCoord_neg (Point.some_ne_zero hns)] at hy_c
      simpa [P, Affine.negY, a₁_of_isCharNeTwoNF, a₃_of_isCharNeTwoNF] using hy_c
    exact classify_case_type1 hm hsq hσ hσx hσy
  · right; right; right
    obtain ⟨hns_sp, _, hx_tr, hy_tr⟩ :=
      split_add_galois_eq_twoTorsion_coords σ hns (add_self_rootPoint₁ h12.ne h13.ne) hroot₁
    have hprod := xCoord_add_rootPoint₁_sub_mul_sub h12.ne h13.ne hns_sp (h13.trans hx_gt).ne'
    have hord := yCoord_add_rootPoint₁_mul_sub h12.ne h13.ne hns_sp (h13.trans hx_gt).ne'
    rw [hx_tr] at hprod; rw [hx_tr, hy_tr] at hord
    exact classify_case_type4 hm hsq hσ hU_pos hV_pos hy_pos.ne' hprod hord
  · right; left
    obtain ⟨hns_sp, _, hx_tr, hy_tr⟩ :=
      split_add_galois_eq_twoTorsion_coords σ hns (add_self_rootPoint₂ h12.ne h23.ne) hroot₂
    have hprod := xCoord_add_rootPoint₂_sub_mul_sub h12.ne h23.ne hns_sp (h23.trans hx_gt).ne'
    have hord := yCoord_add_rootPoint₂_mul_sub h12.ne h23.ne hns_sp (h23.trans hx_gt).ne'
    rw [hx_tr] at hprod; rw [hx_tr, hy_tr] at hord
    exact classify_case_type2 hm hsq hσ hy_pos.ne' hprod hord
  · right; right; left
    obtain ⟨hns_sp, _, hx_tr, hy_tr⟩ :=
      split_add_galois_eq_twoTorsion_coords σ hns (add_self_rootPoint₃ h13.ne h23.ne) hroot₃
    have hprod := xCoord_add_rootPoint₃_sub_mul_sub h13.ne h23.ne hns_sp hx_gt.ne'
    have hord := yCoord_add_rootPoint₃_mul_sub h13.ne h23.ne hns_sp hx_gt.ne'
    rw [hx_tr] at hprod; rw [hx_tr, hy_tr] at hord
    exact classify_case_type3 hm hsq hσ hx_gt hy_pos hσ_pair_ne hprod hord

/-- Unordered version of `isThetaTriangle_type_classification`: without assuming
`U ≤ V` or `V < W`, any `(ℚ(√m), θ, n)`-triangle `(U, V, W)` when `n` is not `θ`-congruent over
`ℚ` belongs to one of Types 1, 2, 3, or 4. -/
theorem isThetaTriangle_type_classification_of_isThetaTriangle
    {m : ℕ} {r s : ℤ} {n : ℕ} {U V W : Real.ratSqrtSubfield m}
    (hrs : IsRationalCosinePair r s) (hm : 1 < m) (hsq : Squarefree m)
    (hn_not : ¬ IsThetaCongruentOver ℚ r s n)
    {σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m}
    (hσ : Subgroup.zpowers σ = ⊤) (hT : IsThetaTriangle r s n U V W) :
    IsThetaTriangleType1 m U V W ∨
      IsThetaTriangleType2 m U V W ∨
      IsThetaTriangleType3 m σ U V W ∨
      IsThetaTriangleType4 m σ U V W := by
  have hσ_inv := apply_apply_of_zpowers_eq_top hm hsq hσ
  rcases le_total U V with hUV | hVU
  · exact isThetaTriangle_type_classification hrs hm hsq hn_not hσ hUV hT
  · rcases isThetaTriangle_type_classification hrs hm hsq hn_not hσ hVU hT.symm with
      h1 | h2 | h3 | h4
    · left; rw [isThetaTriangleType1_iff] at h1 ⊢; exact ⟨h1.2.1, h1.1, h1.2.2⟩
    · right; left; rw [isThetaTriangleType2_iff] at h2 ⊢; exact ⟨h2.2.1, h2.1, h2.2.2⟩
    · right; right; left
      rw [isThetaTriangleType3_iff] at h3 ⊢
      exact ⟨h3.2.1, h3.1, by rw [← h3.2.2.1, hσ_inv], h3.2.2.2⟩
    · right; right; right
      rw [isThetaTriangleType4_iff] at h4 ⊢
      refine ⟨h4.2.1, h4.1, ?_, h4.2.2.2⟩
      calc σ U = σ (-σ V) := by rw [h4.2.2.1, neg_neg]
        _ = -V := by rw [map_neg, hσ_inv]

/-- Specialization of `isThetaTriangle_type_classification` to the
strict-hypotenuse domain `{T = (U, V, W) | 0 < U ∧ U ≤ V ∧ V < W ∧ IsThetaTriangle r s n U V W}`. -/
theorem setOf_isThetaTriangle_le_lt_subset_types
    {m : ℕ} {r s : ℤ} {n : ℕ}
    (hrs : IsRationalCosinePair r s) (hm : 1 < m) (hsq : Squarefree m)
    (hn_not : ¬ IsThetaCongruentOver ℚ r s n)
    {σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m}
    (hσ : Subgroup.zpowers σ = ⊤) :
    {T : Real.ratSqrtSubfield m × Real.ratSqrtSubfield m × Real.ratSqrtSubfield m |
        0 < T.1 ∧ T.1 ≤ T.2.1 ∧ T.2.1 < T.2.2 ∧ IsThetaTriangle r s n T.1 T.2.1 T.2.2} ⊆
      {T | IsThetaTriangleType1 m T.1 T.2.1 T.2.2 ∨
        IsThetaTriangleType2 m T.1 T.2.1 T.2.2 ∨
        IsThetaTriangleType3 m σ T.1 T.2.1 T.2.2 ∨
        IsThetaTriangleType4 m σ T.1 T.2.1 T.2.2} := by
  rintro ⟨U, V, W⟩ ⟨_, hUV, _, hT⟩
  exact isThetaTriangle_type_classification hrs hm hsq hn_not hσ hUV hT

private lemma mem_range_of_mul_ratSqrtGen_sq_mem_range {m : ℕ} (hm : 1 < m)
    {W : Real.ratSqrtSubfield m}
    (h : W * ratSqrtGen m * ratSqrtGen m ∈
      Set.range (algebraMap ℚ (Real.ratSqrtSubfield m))) :
    W ∈ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) := by
  have hmK_ne : (m : Real.ratSqrtSubfield m) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt hm).ne'
  obtain ⟨q, hq⟩ := h
  refine ⟨q / (m : ℚ), ?_⟩
  have hmul : W * (m : Real.ratSqrtSubfield m) = algebraMap ℚ (Real.ratSqrtSubfield m) q := by
    calc W * (m : Real.ratSqrtSubfield m)
      _ = W * (ratSqrtGen m) ^ 2 := by rw [ratSqrtGen_sq]
      _ = W * ratSqrtGen m * ratSqrtGen m := by ring
      _ = algebraMap ℚ (Real.ratSqrtSubfield m) q := hq.symm
  rw [map_div₀, map_natCast, div_eq_iff hmK_ne]
  exact hmul.symm

/-- If `m * n` is not `θ`-congruent over `ℚ` (for square-free `m > 1` and rational-cosine pair
`(r, s)`), then the hypotenuse `W` of any `(ℚ(√m), θ, n)`-triangle `(U, V, W)` satisfies either
`W ∈ ℚ` or `W * √m ∈ ℚ`. -/
theorem mem_rat_or_mul_ratSqrtGen_mem_rat_of_not_isThetaCongruentOver_mul
    {m : ℕ} {r s : ℤ} {n : ℕ} {U V W : Real.ratSqrtSubfield m}
    (hrs : IsRationalCosinePair r s) (hm : 1 < m) (hsq : Squarefree m)
    (hmn_not : ¬ IsThetaCongruentOver ℚ r s (m * n))
    (hT : IsThetaTriangle r s n U V W) :
    W ∈ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) ∨
      W * ratSqrtGen m ∈ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) := by
  have hd := not_isSquare_of_one_lt_of_squarefree hm hsq
  have hσ := zpowers_ratSqrtConjAlgEquiv_eq_top hd
  have hTm := hT.mul_ratSqrtGen (Nat.zero_lt_of_lt hm)
  rcases isThetaTriangle_type_classification_of_isThetaTriangle hrs hm hsq hmn_not hσ hTm with
    h1 | h2 | h3 | h4
  · exact Or.inl (mem_range_of_mul_ratSqrtGen_sq_mem_range hm (isThetaTriangleType1_iff.mp h1).2.2)
  · exact Or.inl (mem_range_of_mul_ratSqrtGen_sq_mem_range hm (isThetaTriangleType2_iff.mp h2).2.2)
  · exact Or.inr (isThetaTriangleType3_iff.mp h3).2.2.2
  · exact Or.inr (isThetaTriangleType4_iff.mp h4).2.2.2

end QuadraticTriangleClassification

end Papers.arxiv_1412_3258

end
