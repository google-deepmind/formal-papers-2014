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
public import Papers.arxiv_1412_3258.QuadraticTwist
public import Papers.arxiv_1412_3258.TriangleClassification
public import Papers.arxiv_1412_3258.TwoDivisibility

/-!
# Twist Identity, Two-Torsion Subgroup, and Squarefree-Core Arithmetic for `E_{n,θ}`

This module formalizes the `m`-twist identification `E_{n,θ}^m = E_{mn,θ}` and Mordell–Weil rank
splitting over `ℚ(√m)`, the explicit `2`-torsion points and group isomorphism
`E_{n,θ}[2](F) ≃+ ZMod 2 × ZMod 2` over any characteristic-zero field `F`, and the squarefree-core
identities for `2r`, `r - s`, and `2r(r - s)` underlying the quadratic torsion classification in
`arXiv:1412.3258v1`.

## Main declarations

* `shortQuadTwist_thetaCongruentCurve`, `shortQuadTwistThetaPointAddEquiv`,
  `shortQuadTwistThetaTorsionAddEquiv`, `rank_baseChange_thetaCongruentCurve_eq_add`:
  identification `shortQuadTwist (thetaCongruentCurve r s n) m = thetaCongruentCurve r s (m * n)`,
  induced point and torsion group isomorphisms, and Mordell–Weil rank additivity
  `rank E_{n,θ}(ℚ(√m)) = rank E_{n,θ}(ℚ) + rank E_{mn,θ}(ℚ)`.
* `thetaTwoTorsionZero`, `thetaTwoTorsionNeg`, `thetaTwoTorsionPos`,
  `two_nsmul_eq_zero_thetaCongruentCurve_iff`, `twoTorsionThetaCongruentCurveAddEquiv`: the
  `2`-torsion points `(0, 0)`, `(-(r + s)n, 0)`, `((r - s)n, 0)` on `E_{n,θ}(F)` and the
  isomorphism `E_{n,θ}[2](F) ≃+ ZMod 2 × ZMod 2`.
* `sqfreeCore_mul_eq_one_iff`, `sqfreeCore_mul_eq_of_sqfreeCore_eq_one_left`,
  `sqfreeCore_mul_eq_of_sqfreeCore_prod`, `not_both_sqfreeCore_eq_m`: squarefree-core relations
  governing `2r`, `r - s`, and `2r(r - s)`.

## Source correspondence

`main.tex` (`arXiv:1412.3258v1`):

* Section 2, `\label{rem1}` (lines 272–278): `shortQuadTwist_thetaCongruentCurve`,
  `shortQuadTwistThetaPointAddEquiv`, `shortQuadTwistThetaTorsionAddEquiv`,
  `rank_baseChange_thetaCongruentCurve_eq_add`.
* Section 3, proof of `\label{p1}` (lines 306–319): `thetaTwoTorsionZero`, `thetaTwoTorsionNeg`,
  `thetaTwoTorsionPos`, `two_nsmul_eq_zero_thetaCongruentCurve_iff`,
  `twoTorsionThetaCongruentCurveAddEquiv`, `sqfreeCore_mul_eq_of_sqfreeCore_eq_one_left`,
  `sqfreeCore_mul_eq_of_sqfreeCore_prod`, `not_both_sqfreeCore_eq_m`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1412_3258

open PaperLib.Nat

open PaperLib.WeierstrassCurve WeierstrassCurve WeierstrassCurve.Affine

/-! ### Twist identification `E_{n,θ}^m = E_{mn,θ}` and rank additivity -/

section TwistRemark

/-- The `m`-twist `shortQuadTwist (thetaCongruentCurve r s n) m` of `E_{n,θ}` equals
`thetaCongruentCurve r s (m * n)` identically. -/
@[simp]
theorem shortQuadTwist_thetaCongruentCurve (r s : ℤ) (n m : ℕ) :
    shortQuadTwist (thetaCongruentCurve r s n) (m : ℚ) =
      thetaCongruentCurve r s (m * n) := by
  rw [shortQuadTwist_def, thetaCongruentCurve_def, thetaCongruentCurve_def]
  ext <;> simp <;> ring

/-- Additive group isomorphism `E_{n,θ}^m(ℚ) ≃+ E_{mn,θ}(ℚ)` induced by
`shortQuadTwist_thetaCongruentCurve`. -/
def shortQuadTwistThetaPointAddEquiv (r s : ℤ) (n m : ℕ) :
    (shortQuadTwist (thetaCongruentCurve r s n) (m : ℚ)).toAffine.Point ≃+
      (thetaCongruentCurve r s (m * n)).toAffine.Point :=
  AddEquiv.cast (M := fun V : WeierstrassCurve ℚ ↦ V.toAffine.Point)
    (shortQuadTwist_thetaCongruentCurve r s n m)

/-- Torsion subgroup isomorphism `T_{n,θ}^m(ℚ) ≃+ T_{mn,θ}(ℚ)` induced by
`shortQuadTwist_thetaCongruentCurve`. -/
def shortQuadTwistThetaTorsionAddEquiv (r s : ℤ) (n m : ℕ) :
    AddCommGroup.torsion (shortQuadTwist (thetaCongruentCurve r s n) (m : ℚ)).toAffine.Point ≃+
      AddCommGroup.torsion (thetaCongruentCurve r s (m * n)).toAffine.Point :=
  AddEquiv.cast (M := fun V : WeierstrassCurve ℚ ↦ AddCommGroup.torsion V.toAffine.Point)
    (shortQuadTwist_thetaCongruentCurve r s n m)

/-- **Mordell–Weil rank additivity for `E_{n,θ}`**: for a rational-cosine pair `(r, s)`, `0 < n`,
and squarefree `m > 1`,
`rank E_{n,θ}(ℚ(√m)) = rank E_{n,θ}(ℚ) + rank E_{mn,θ}(ℚ)`. -/
theorem rank_baseChange_thetaCongruentCurve_eq_add {r s : ℤ} {n m : ℕ}
    (hrs : IsRationalCosinePair r s) (hn : 0 < n) (hm : 1 < m) (hsq : Squarefree m) :
    Module.finrank ℤ
        ((thetaCongruentCurve r s n).baseChange (Real.ratSqrtSubfield m)).toAffine.Point =
      Module.finrank ℤ (thetaCongruentCurve r s n).toAffine.Point +
        Module.finrank ℤ (thetaCongruentCurve r s (m * n)).toAffine.Point := by
  have : (thetaCongruentCurve r s n).IsElliptic := isElliptic_thetaCongruentCurve hrs hn
  have hrk := rank_baseChange_ratSqrtSubfield_eq_add (thetaCongruentCurve r s n) hm hsq
  rwa [shortQuadTwist_thetaCongruentCurve] at hrk

end TwistRemark

/-! ### Explicit `2`-torsion points on `E_{n,θ}(F)` -/

section ThetaTwoTorsion

variable {F : Type*} [Field F] [CharZero F]

/-- Strict ordering `-(r + s)n < 0 < (r - s)n` of the affine roots of `E_{n,θ}` over any linearly
ordered field `F`. -/
theorem theta_roots_lt [LinearOrder F] [IsStrictOrderedRing F]
    {r s : ℤ} {n : ℕ} (hrs : IsRationalCosinePair r s) (hn : 0 < n) :
    -((r : F) + (s : F)) * (n : F) < 0 ∧ 0 < ((r : F) - (s : F)) * (n : F) := by
  have h1 : (0 : F) < (r : F) + (s : F) := by exact_mod_cast hrs.r_add_s_pos
  have h2 : (0 : F) < (r : F) - (s : F) := by exact_mod_cast hrs.r_sub_s_pos
  have hnF : (0 : F) < (n : F) := Nat.cast_pos.mpr hn
  exact ⟨by nlinarith, mul_pos h2 hnF⟩

/-- Pairwise distinctness of the three `2`-torsion abscissas `-(r + s)n`, `0`, `((r - s)n)` over
any characteristic-zero field `F`. -/
theorem theta_roots_ne {r s : ℤ} {n : ℕ} (hrs : IsRationalCosinePair r s) (hn : 0 < n) :
    -((r : F) + (s : F)) * (n : F) ≠ 0 ∧
      -((r : F) + (s : F)) * (n : F) ≠ ((r : F) - (s : F)) * (n : F) ∧
      (0 : F) ≠ ((r : F) - (s : F)) * (n : F) := by
  have h1 : ((r + s : ℤ) : F) ≠ 0 := Int.cast_ne_zero.mpr hrs.r_add_s_pos.ne'
  have h2 : ((r - s : ℤ) : F) ≠ 0 := Int.cast_ne_zero.mpr hrs.r_sub_s_pos.ne'
  have h2r : ((2 * r : ℤ) : F) ≠ 0 := Int.cast_ne_zero.mpr (by linarith [hrs.r_pos])
  have hnF : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  push_cast at h1 h2 h2r
  refine ⟨mul_ne_zero (neg_ne_zero.mpr h1) hnF, ?_, (mul_ne_zero h2 hnF).symm⟩
  intro heq
  apply mul_ne_zero h2r hnF
  linear_combination -heq

private lemma nonsingular_theta_of_eq {r s : ℤ} {n : ℕ} (hrs : IsRationalCosinePair r s)
    (hn : 0 < n) {x y : F}
    (heq : y ^ 2 = x * (x + ((r : F) + (s : F)) * (n : F)) *
      (x - ((r : F) - (s : F)) * (n : F))) :
    ((thetaCongruentCurve r s n).baseChange F).toAffine.Nonsingular x y := by
  have : ((thetaCongruentCurve r s n).baseChange F).IsElliptic :=
    isElliptic_baseChange_thetaCongruentCurve hrs hn
  rw [← Affine.equation_iff_nonsingular, equation_baseChange_thetaCongruentCurve_iff]
  exact heq

/-- The `2`-torsion point `(0, 0)` on `(thetaCongruentCurve r s n).baseChange F`. -/
def thetaTwoTorsionZero {r s : ℤ} {n : ℕ} (hrs : IsRationalCosinePair r s) (hn : 0 < n) :
    ((thetaCongruentCurve r s n).baseChange F).toAffine.Point :=
  Point.some 0 0 (nonsingular_theta_of_eq hrs hn (by ring))

/-- The `2`-torsion point `(-(r + s) * n, 0)` on `(thetaCongruentCurve r s n).baseChange F`. -/
def thetaTwoTorsionNeg {r s : ℤ} {n : ℕ} (hrs : IsRationalCosinePair r s) (hn : 0 < n) :
    ((thetaCongruentCurve r s n).baseChange F).toAffine.Point :=
  Point.some (-((r : F) + (s : F)) * (n : F)) 0 (nonsingular_theta_of_eq hrs hn (by ring))

/-- The `2`-torsion point `((r - s) * n, 0)` on `(thetaCongruentCurve r s n).baseChange F`. -/
def thetaTwoTorsionPos {r s : ℤ} {n : ℕ} (hrs : IsRationalCosinePair r s) (hn : 0 < n) :
    ((thetaCongruentCurve r s n).baseChange F).toAffine.Point :=
  Point.some (((r : F) - (s : F)) * (n : F)) 0 (nonsingular_theta_of_eq hrs hn (by ring))

/-- `x`-coordinate of `thetaTwoTorsionZero`. -/
@[simp]
theorem xCoord_thetaTwoTorsionZero {r s : ℤ} {n : ℕ} (hrs : IsRationalCosinePair r s)
    (hn : 0 < n) :
    (thetaTwoTorsionZero (F := F) hrs hn).xCoord = 0 :=
  Point.xCoord_some ..

/-- `y`-coordinate of `thetaTwoTorsionZero`. -/
@[simp]
theorem yCoord_thetaTwoTorsionZero {r s : ℤ} {n : ℕ} (hrs : IsRationalCosinePair r s)
    (hn : 0 < n) :
    (thetaTwoTorsionZero (F := F) hrs hn).yCoord = 0 :=
  Point.yCoord_some ..

/-- `x`-coordinate of `thetaTwoTorsionNeg`. -/
@[simp]
theorem xCoord_thetaTwoTorsionNeg {r s : ℤ} {n : ℕ} (hrs : IsRationalCosinePair r s)
    (hn : 0 < n) :
    (thetaTwoTorsionNeg (F := F) hrs hn).xCoord = -((r : F) + (s : F)) * (n : F) :=
  Point.xCoord_some ..

/-- `y`-coordinate of `thetaTwoTorsionNeg`. -/
@[simp]
theorem yCoord_thetaTwoTorsionNeg {r s : ℤ} {n : ℕ} (hrs : IsRationalCosinePair r s)
    (hn : 0 < n) :
    (thetaTwoTorsionNeg (F := F) hrs hn).yCoord = 0 :=
  Point.yCoord_some ..

/-- `x`-coordinate of `thetaTwoTorsionPos`. -/
@[simp]
theorem xCoord_thetaTwoTorsionPos {r s : ℤ} {n : ℕ} (hrs : IsRationalCosinePair r s)
    (hn : 0 < n) :
    (thetaTwoTorsionPos (F := F) hrs hn).xCoord = ((r : F) - (s : F)) * (n : F) :=
  Point.xCoord_some ..

/-- `y`-coordinate of `thetaTwoTorsionPos`. -/
@[simp]
theorem yCoord_thetaTwoTorsionPos {r s : ℤ} {n : ℕ} (hrs : IsRationalCosinePair r s)
    (hn : 0 < n) :
    (thetaTwoTorsionPos (F := F) hrs hn).yCoord = 0 :=
  Point.yCoord_some ..

/-- `thetaTwoTorsionZero` is nonzero. -/
@[simp]
theorem thetaTwoTorsionZero_ne_zero {r s : ℤ} {n : ℕ} (hrs : IsRationalCosinePair r s)
    (hn : 0 < n) :
    thetaTwoTorsionZero (F := F) hrs hn ≠ 0 :=
  Point.some_ne_zero _

/-- `thetaTwoTorsionNeg` is nonzero. -/
@[simp]
theorem thetaTwoTorsionNeg_ne_zero {r s : ℤ} {n : ℕ} (hrs : IsRationalCosinePair r s)
    (hn : 0 < n) :
    thetaTwoTorsionNeg (F := F) hrs hn ≠ 0 :=
  Point.some_ne_zero _

/-- `thetaTwoTorsionPos` is nonzero. -/
@[simp]
theorem thetaTwoTorsionPos_ne_zero {r s : ℤ} {n : ℕ} (hrs : IsRationalCosinePair r s)
    (hn : 0 < n) :
    thetaTwoTorsionPos (F := F) hrs hn ≠ 0 :=
  Point.some_ne_zero _

end ThetaTwoTorsion

section ThetaTwoTorsionDecidable

variable {F : Type*} [Field F] [CharZero F] [DecidableEq F]

/-- Additive group equivalence between `((thetaCongruentCurve r s n).baseChange F).toAffine.Point`
and `(splitCubic (-(r + s)n) 0 ((r - s)n)).toAffine.Point`. -/
noncomputable def splitEquivTheta (r s : ℤ) (n : ℕ) :
    ((thetaCongruentCurve r s n).baseChange F).toAffine.Point ≃+
      (splitCubic (-((r : F) + (s : F)) * (n : F)) 0
        (((r : F) - (s : F)) * (n : F))).toAffine.Point :=
  AddEquiv.cast (M := fun V : WeierstrassCurve F ↦ V.toAffine.Point)
    (baseChange_thetaCongruentCurve_eq_splitCubicCurve r s n)

/-- `splitEquivTheta` preserves `xCoord`. -/
@[simp]
theorem xCoord_splitEquivTheta (r s : ℤ) (n : ℕ)
    (P : ((thetaCongruentCurve r s n).baseChange F).toAffine.Point) :
    (splitEquivTheta r s n P).xCoord = P.xCoord :=
  Point.xCoord_cast (baseChange_thetaCongruentCurve_eq_splitCubicCurve r s n) P

/-- `splitEquivTheta` preserves `yCoord`. -/
@[simp]
theorem yCoord_splitEquivTheta (r s : ℤ) (n : ℕ)
    (P : ((thetaCongruentCurve r s n).baseChange F).toAffine.Point) :
    (splitEquivTheta r s n P).yCoord = P.yCoord :=
  Point.yCoord_cast (baseChange_thetaCongruentCurve_eq_splitCubicCurve r s n) P

/-- `splitEquivTheta` maps `thetaTwoTorsionNeg` to `rootPoint₁`. -/
theorem splitEquivTheta_thetaTwoTorsionNeg {r s : ℤ} {n : ℕ}
    (hrs : IsRationalCosinePair r s) (hn : 0 < n) :
    splitEquivTheta (F := F) r s n (thetaTwoTorsionNeg hrs hn) =
      rootPoint₁ (theta_roots_ne (F := F) hrs hn).1 (theta_roots_ne (F := F) hrs hn).2.1 := by
  obtain ⟨h12, h13, _⟩ := theta_roots_ne (F := F) hrs hn
  have hne : splitEquivTheta (F := F) r s n (thetaTwoTorsionNeg hrs hn) ≠ 0 := fun h ↦
    thetaTwoTorsionNeg_ne_zero hrs hn
      ((splitEquivTheta r s n).injective (h.trans (map_zero _).symm))
  exact Point.eq_of_coords hne (rootPoint₁_ne_zero h12 h13)
    (by rw [xCoord_splitEquivTheta, xCoord_thetaTwoTorsionNeg, xCoord_rootPoint₁])
    (by rw [yCoord_splitEquivTheta, yCoord_thetaTwoTorsionNeg, yCoord_rootPoint₁])

/-- `splitEquivTheta` maps `thetaTwoTorsionZero` to `rootPoint₂`. -/
theorem splitEquivTheta_thetaTwoTorsionZero {r s : ℤ} {n : ℕ}
    (hrs : IsRationalCosinePair r s) (hn : 0 < n) :
    splitEquivTheta (F := F) r s n (thetaTwoTorsionZero hrs hn) =
      rootPoint₂ (theta_roots_ne (F := F) hrs hn).1 (theta_roots_ne (F := F) hrs hn).2.2 := by
  obtain ⟨h12, _, h23⟩ := theta_roots_ne (F := F) hrs hn
  have hne : splitEquivTheta (F := F) r s n (thetaTwoTorsionZero hrs hn) ≠ 0 := fun h ↦
    thetaTwoTorsionZero_ne_zero hrs hn
      ((splitEquivTheta r s n).injective (h.trans (map_zero _).symm))
  exact Point.eq_of_coords hne (rootPoint₂_ne_zero h12 h23)
    (by rw [xCoord_splitEquivTheta, xCoord_thetaTwoTorsionZero, xCoord_rootPoint₂])
    (by rw [yCoord_splitEquivTheta, yCoord_thetaTwoTorsionZero, yCoord_rootPoint₂])

/-- `splitEquivTheta` maps `thetaTwoTorsionPos` to `rootPoint₃`. -/
theorem splitEquivTheta_thetaTwoTorsionPos {r s : ℤ} {n : ℕ}
    (hrs : IsRationalCosinePair r s) (hn : 0 < n) :
    splitEquivTheta (F := F) r s n (thetaTwoTorsionPos hrs hn) =
      rootPoint₃ (theta_roots_ne (F := F) hrs hn).2.1 (theta_roots_ne (F := F) hrs hn).2.2 := by
  obtain ⟨_, h13, h23⟩ := theta_roots_ne (F := F) hrs hn
  have hne : splitEquivTheta (F := F) r s n (thetaTwoTorsionPos hrs hn) ≠ 0 := fun h ↦
    thetaTwoTorsionPos_ne_zero hrs hn
      ((splitEquivTheta r s n).injective (h.trans (map_zero _).symm))
  exact Point.eq_of_coords hne (rootPoint₃_ne_zero h13 h23)
    (by rw [xCoord_splitEquivTheta, xCoord_thetaTwoTorsionPos, xCoord_rootPoint₃])
    (by rw [yCoord_splitEquivTheta, yCoord_thetaTwoTorsionPos, yCoord_rootPoint₃])

/-- The `2`-torsion points of `(thetaCongruentCurve r s n).baseChange F` are precisely
`{0, (0, 0), (-(r + s)n, 0), ((r - s)n, 0)}`. -/
theorem two_nsmul_eq_zero_thetaCongruentCurve_iff {r s : ℤ} {n : ℕ}
    (hrs : IsRationalCosinePair r s) (hn : 0 < n)
    (P : ((thetaCongruentCurve r s n).baseChange F).toAffine.Point) :
    2 • P = 0 ↔
      P = 0 ∨ P = thetaTwoTorsionZero hrs hn ∨ P = thetaTwoTorsionNeg hrs hn ∨
        P = thetaTwoTorsionPos hrs hn := by
  set e := splitEquivTheta (F := F) r s n
  obtain ⟨h12, h13, h23⟩ := theta_roots_ne (F := F) hrs hn
  have hiff := two_nsmul_eq_zero_splitCubicCurve_iff (two_ne_zero (α := F)) h12 h13 h23 (e P)
  have h2 : 2 • P = 0 ↔ 2 • e P = 0 := by
    rw [← map_nsmul]
    exact ⟨fun h ↦ by rw [h, map_zero], fun h ↦ e.injective (h.trans (map_zero e).symm)⟩
  rw [h2, hiff]
  constructor
  · rintro (h | h | h | h)
    · exact Or.inl (e.injective (h.trans (map_zero e).symm))
    · exact Or.inr (Or.inr (Or.inl (e.injective
        (h.trans (splitEquivTheta_thetaTwoTorsionNeg hrs hn).symm))))
    · exact Or.inr (Or.inl (e.injective
        (h.trans (splitEquivTheta_thetaTwoTorsionZero hrs hn).symm)))
    · exact Or.inr (Or.inr (Or.inr (e.injective
        (h.trans (splitEquivTheta_thetaTwoTorsionPos hrs hn).symm))))
  · rintro (rfl | rfl | rfl | rfl)
    · exact Or.inl (map_zero e)
    · exact Or.inr (Or.inr (Or.inl (splitEquivTheta_thetaTwoTorsionZero hrs hn)))
    · exact Or.inr (Or.inl (splitEquivTheta_thetaTwoTorsionNeg hrs hn))
    · exact Or.inr (Or.inr (Or.inr (splitEquivTheta_thetaTwoTorsionPos hrs hn)))

/-- `E_{n,θ}[2](F) ≃+ ZMod 2 × ZMod 2` over any characteristic-zero field `F`. -/
noncomputable def twoTorsionThetaCongruentCurveAddEquiv {r s : ℤ} {n : ℕ}
    (hrs : IsRationalCosinePair r s) (hn : 0 < n) :
    AddSubgroup.torsionBy ((thetaCongruentCurve r s n).baseChange F).toAffine.Point 2 ≃+
      ZMod 2 × ZMod 2 := by
  set e := splitEquivTheta (F := F) r s n
  obtain ⟨h12, h13, h23⟩ := theta_roots_ne (F := F) hrs hn
  let e2 : AddSubgroup.torsionBy ((thetaCongruentCurve r s n).baseChange F).toAffine.Point 2 ≃+
      AddSubgroup.torsionBy
        (splitCubic (-((r : F) + (s : F)) * (n : F)) 0
          (((r : F) - (s : F)) * (n : F))).toAffine.Point 2 :=
    { toFun P := ⟨e P.1, by
        change (2 : ℤ) • e P.1 = 0
        rw [← map_zsmul, show (2 : ℤ) • P.1 = 0 from P.2, map_zero]⟩
      invFun Q := ⟨e.symm Q.1, by
        change (2 : ℤ) • e.symm Q.1 = 0
        rw [← map_zsmul, show (2 : ℤ) • Q.1 = 0 from Q.2, map_zero]⟩
      left_inv P := Subtype.ext (e.symm_apply_apply P.1)
      right_inv Q := Subtype.ext (e.apply_symm_apply Q.1)
      map_add' P Q := Subtype.ext (map_add e P.1 Q.1) }
  exact e2.trans (twoTorsionSplitCubicCurveAddEquiv (two_ne_zero (α := F)) h12 h13 h23)

end ThetaTwoTorsionDecidable

/-! ### Squarefree-core arithmetic for `2r`, `r - s`, and `2r(r - s)` -/

section SquarefreeArithmetic

/-- For positive natural numbers `a, b`, `sqf(a * b) = 1` iff `sqf(a) = sqf(b)`. -/
theorem sqfreeCore_mul_eq_one_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    sqfreeCore (a * b) = 1 ↔ (sqfreeCore a) = (sqfreeCore b) := by
  have ha_sq := squarefree_sqfreeCore a
  have hb_sq := squarefree_sqfreeCore b
  constructor
  · intro h1
    have hmul : (sqfreeRoot (a * b)) ^ 2 = a * b := by
      have := sqfreeRoot_sq_mul_sqfreeCore (a * b)
      rwa [h1, mul_one] at this
    have hpos : 0 < (sqfreeRoot a) * b := Nat.mul_pos (sqfreeRoot_pos ha) hb
    apply sq_mul_squarefree_unique_right ha_sq hb_sq hpos
    calc ((sqfreeRoot a) * b) ^ 2 * (sqfreeCore a)
      _ = ((sqfreeRoot a) ^ 2 * (sqfreeCore a)) * b ^ 2 := by ring
      _ = a * b ^ 2 := by rw [sqfreeRoot_sq_mul_sqfreeCore]
      _ = (a * b) * b := by ring
      _ = (sqfreeRoot (a * b)) ^ 2 * ((sqfreeRoot b) ^ 2 * (sqfreeCore b)) := by
          rw [hmul, sqfreeRoot_sq_mul_sqfreeCore]
      _ = ((sqfreeRoot (a * b)) * (sqfreeRoot b)) ^ 2 * (sqfreeCore b) := by ring
  · intro heq
    have hpos : 0 < (sqfreeRoot a) * (sqfreeRoot b) * (sqfreeCore a) :=
      Nat.mul_pos (Nat.mul_pos (sqfreeRoot_pos ha) (sqfreeRoot_pos hb))
        (sqfreeCore_pos a)
    exact sqfreeCore_eq_of_sq_mul_squarefree squarefree_one hpos <| by
      calc ((sqfreeRoot a) * (sqfreeRoot b) * (sqfreeCore a)) ^ 2 * 1
        _ = ((sqfreeRoot a) ^ 2 * (sqfreeCore a)) * ((sqfreeRoot b) ^ 2 * (sqfreeCore b)) := by
            rw [← heq]; ring
        _ = a * b := by rw [sqfreeRoot_sq_mul_sqfreeCore, sqfreeRoot_sq_mul_sqfreeCore]

/-- If `sqf(A * n) = 1` and `sqf(B * n) = m` for squarefree `m`, then `sqf(A * B) = m`. -/
theorem sqfreeCore_mul_eq_of_sqfreeCore_eq_one_left {A B n m : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hn : 0 < n) (hsq : Squarefree m) (hAn : sqfreeCore (A * n) = 1)
    (hBn : sqfreeCore (B * n) = m) :
    sqfreeCore (A * B) = m := by
  have hpos : 0 < n * (sqfreeRoot (A * B)) :=
    Nat.mul_pos hn (sqfreeRoot_pos (Nat.mul_pos hA hB))
  have hAn_fac := sqfreeRoot_sq_mul_sqfreeCore (A * n)
  rw [hAn, mul_one] at hAn_fac
  have hBn_fac := sqfreeRoot_sq_mul_sqfreeCore (B * n)
  rw [hBn] at hBn_fac
  exact sq_mul_squarefree_unique_right (squarefree_sqfreeCore (A * B)) hsq hpos <| by
    calc (n * (sqfreeRoot (A * B))) ^ 2 * (sqfreeCore (A * B))
      _ = n ^ 2 * ((sqfreeRoot (A * B)) ^ 2 * (sqfreeCore (A * B))) := by ring
      _ = n ^ 2 * (A * B) := by rw [sqfreeRoot_sq_mul_sqfreeCore]
      _ = (A * n) * (B * n) := by ring
      _ = (sqfreeRoot (A * n)) ^ 2 * ((sqfreeRoot (B * n)) ^ 2 * m) :=
          congrArg₂ (· * ·) hAn_fac.symm hBn_fac.symm
      _ = ((sqfreeRoot (A * n)) * (sqfreeRoot (B * n))) ^ 2 * m := by ring

/-- If `m = sqf(A * B)` and `n = sqf(A)` for squarefree `m, n`, then `sqf(A * n) = 1` and
`sqf(B * n) = m`. -/
theorem sqfreeCore_mul_eq_of_sqfreeCore_prod {A B n m : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hn : 0 < n) (hnsq : Squarefree n) (hmsq : Squarefree m)
    (hm_eq : m = sqfreeCore (A * B)) (hn_eq : n = (sqfreeCore A)) :
    sqfreeCore (A * n) = 1 ∧ sqfreeCore (B * n) = m := by
  have hAn : sqfreeCore (A * n) = 1 :=
    (sqfreeCore_mul_eq_one_iff hA hn).mpr
      (hn_eq.symm.trans (sqfreeCore_of_squarefree hnsq).symm)
  refine ⟨hAn, ?_⟩
  have hpos : 0 < A * (sqfreeRoot (B * n)) :=
    Nat.mul_pos hA (sqfreeRoot_pos (Nat.mul_pos hB hn))
  have hAn_fac := sqfreeRoot_sq_mul_sqfreeCore (A * n)
  rw [hAn, mul_one] at hAn_fac
  have hAB_fac := sqfreeRoot_sq_mul_sqfreeCore (A * B)
  rw [← hm_eq] at hAB_fac
  exact sq_mul_squarefree_unique_right (squarefree_sqfreeCore (B * n)) hmsq hpos <| by
    calc (A * (sqfreeRoot (B * n))) ^ 2 * (sqfreeCore (B * n))
      _ = A ^ 2 * ((sqfreeRoot (B * n)) ^ 2 * (sqfreeCore (B * n))) := by ring
      _ = A ^ 2 * (B * n) := by rw [sqfreeRoot_sq_mul_sqfreeCore]
      _ = (A * n) * (A * B) := by ring
      _ = (sqfreeRoot (A * n)) ^ 2 * ((sqfreeRoot (A * B)) ^ 2 * m) :=
          congrArg₂ (· * ·) hAn_fac.symm hAB_fac.symm
      _ = ((sqfreeRoot (A * n)) * (sqfreeRoot (A * B))) ^ 2 * m := by ring

/-- Any squarefree positive natural number dividing both `(2 * r).toNat` and `(r - s).toNat` for a
rational-cosine pair `(r, s)` belongs to `{1, 2}`. -/
theorem mem_one_or_two_of_dvd_two_mul_r_and_r_sub_s {r s : ℤ} {k : ℕ}
    (hrs : IsRationalCosinePair r s) (hk0 : 0 < k) (hksq : Squarefree k)
    (hdA : k ∣ (2 * r).toNat) (hdB : k ∣ (r - s).toNat) :
    k = 1 ∨ k = 2 := by
  have hp_eq_two : ∀ p : ℕ, p.Prime → p ∣ k → p = 2 := by
    intro p hp hpk
    by_contra hp2
    have hcop2 : IsCoprime (p : ℤ) 2 :=
      (Nat.coprime_primes hp Nat.prime_two).mpr hp2 |>.isCoprime
    have hp2r : (p : ℤ) ∣ 2 * r := by
      have h1 : (p : ℤ) ∣ ((2 * r).toNat : ℤ) := Int.natCast_dvd_natCast.mpr (dvd_trans hpk hdA)
      rwa [Int.toNat_of_nonneg (by have := hrs.r_pos; omega)] at h1
    have hprs : (p : ℤ) ∣ r - s := by
      have h1 : (p : ℤ) ∣ ((r - s).toNat : ℤ) := Int.natCast_dvd_natCast.mpr (dvd_trans hpk hdB)
      rwa [Int.toNat_of_nonneg (by have := hrs.r_sub_s_pos; omega)] at h1
    have hpr : (p : ℤ) ∣ r := hcop2.dvd_of_dvd_mul_left hp2r
    have hps : (p : ℤ) ∣ s := by
      rw [show s = r - (r - s) by ring]; exact dvd_sub hpr hprs
    obtain ⟨u, v, huv⟩ := (isRationalCosinePair_iff.mp hrs).2.2
    have hp1 : (p : ℤ) ∣ 1 := by
      rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hpr u) (dvd_mul_of_dvd_right hps v)
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hp1)
  rcases eq_or_ne k 1 with rfl | hk1
  · exact Or.inl rfl
  have hp0 := Nat.minFac_prime hk1
  have hd0 : k.minFac ∣ k := Nat.minFac_dvd k
  have h2dvd : 2 ∣ k := hp_eq_two _ hp0 hd0 ▸ hd0
  obtain ⟨q, hq⟩ := h2dvd
  rcases eq_or_ne q 1 with rfl | hq1
  · exact Or.inr (by omega)
  have hqk := Nat.minFac_prime hq1
  have hq2 : q.minFac = 2 := hp_eq_two _ hqk (dvd_trans (Nat.minFac_dvd q) ⟨2, by linarith⟩)
  obtain ⟨l, hl⟩ := hq2 ▸ Nat.minFac_dvd q
  exact False.elim (absurd (Nat.isUnit_iff.mp (hksq 2 ⟨l, by linarith⟩)) (by decide))

/-- For coprime squarefree `m > 1` and `n > 0` with `m * n ∉ {2, 3, 6}`, `sqf((2r)n)` and
`sqf((r - s)n)` cannot both equal `m`. -/
theorem not_both_sqfreeCore_eq_m {r s : ℤ} {n m : ℕ}
    (hrs : IsRationalCosinePair r s) (hn : 0 < n) (hnsq : Squarefree n)
    (hm : 1 < m) (hmsq : Squarefree m) (hcop : Nat.Coprime m n)
    (hmn : m * n ∉ ({2, 3, 6} : Finset ℕ))
    (hAn : sqfreeCore ((2 * r).toNat * n) = m)
    (hBn : sqfreeCore ((r - s).toNat * n) = m) : False := by
  set A := (2 * r).toNat
  set B := (r - s).toNat
  have hA_pos : 0 < A := by have := hrs.r_pos; omega
  have hB_pos : 0 < B := by have := hrs.r_sub_s_pos; omega
  have hmnsq : Squarefree (m * n) := Nat.squarefree_mul_iff.mpr ⟨hcop, hmsq, hnsq⟩
  have hA_core : (sqfreeCore A) = m * n := by
    have hfac := sqfreeRoot_sq_mul_sqfreeCore (A * n)
    rw [hAn] at hfac
    exact sq_mul_squarefree_unique_right (squarefree_sqfreeCore A) hmnsq
      (Nat.mul_pos hn (sqfreeRoot_pos hA_pos)) <| by
      calc (n * (sqfreeRoot A)) ^ 2 * (sqfreeCore A)
        _ = n ^ 2 * ((sqfreeRoot A) ^ 2 * (sqfreeCore A)) := by ring
        _ = (A * n) * n := by rw [sqfreeRoot_sq_mul_sqfreeCore]; ring
        _ = ((sqfreeRoot (A * n)) ^ 2 * m) * n := congrArg (· * n) hfac.symm
        _ = (sqfreeRoot (A * n)) ^ 2 * (m * n) := by ring
  have hB_core : (sqfreeCore B) = m * n := by
    have hfac := sqfreeRoot_sq_mul_sqfreeCore (B * n)
    rw [hBn] at hfac
    exact sq_mul_squarefree_unique_right (squarefree_sqfreeCore B) hmnsq
      (Nat.mul_pos hn (sqfreeRoot_pos hB_pos)) <| by
      calc (n * (sqfreeRoot B)) ^ 2 * (sqfreeCore B)
        _ = n ^ 2 * ((sqfreeRoot B) ^ 2 * (sqfreeCore B)) := by ring
        _ = (B * n) * n := by rw [sqfreeRoot_sq_mul_sqfreeCore]; ring
        _ = ((sqfreeRoot (B * n)) ^ 2 * m) * n := congrArg (· * n) hfac.symm
        _ = (sqfreeRoot (B * n)) ^ 2 * (m * n) := by ring
  have hdvdA : m * n ∣ A := ⟨(sqfreeRoot A) ^ 2, by
    have := sqfreeRoot_sq_mul_sqfreeCore A; rw [hA_core] at this; linarith⟩
  have hdvdB : m * n ∣ B := ⟨(sqfreeRoot B) ^ 2, by
    have := sqfreeRoot_sq_mul_sqfreeCore B; rw [hB_core] at this; linarith⟩
  rcases mem_one_or_two_of_dvd_two_mul_r_and_r_sub_s hrs
    (Nat.mul_pos (Nat.zero_lt_of_lt hm) hn) hmnsq hdvdA hdvdB with h1 | h2
  · nlinarith
  · exact hmn (by simp [h2])

end SquarefreeArithmetic

end Papers.arxiv_1412_3258
