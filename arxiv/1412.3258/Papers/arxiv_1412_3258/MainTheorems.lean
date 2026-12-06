module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali S. Janfada, Sajad Salami, "On
   $\theta$-congruent numbers on real quadratic number fields", arXiv:1412.3258 (v1),
   https://arxiv.org/abs/1412.3258. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Data.Finset.Basic
public import Papers.arxiv_1412_3258.Defs
public import Papers.arxiv_1412_3258.QuadraticTwist
public import Papers.arxiv_1412_3258.TriangleClassification

import Mathlib.Tactic.IntervalCases
import Papers.arxiv_1412_3258.Examples
import Papers.arxiv_1412_3258.FujiwaraTorsion
import Papers.arxiv_1412_3258.RankCriteria
import Papers.arxiv_1412_3258.ThetaTwoTorsion
import Papers.arxiv_1412_3258.TwoDivisibility

/-!
# Theorem 1.4 (`\label{th3}`): Combined-Triangle Criterion, Explicit Formulas, and Repairs

This module formalizes Theorem 1.4 (`\label{th3}`) of `arXiv:1412.3258v1`, together with the
explicit curve-addition and radical formulas from Case 1 of Section 3 and sharp repairs removing
the false `V < W` and `n ∈ {1, 2}` gaps:

1. `both_isThetaCongruentOver_rat_of_exists_triangle_not_mem_rat` and `th3_forward`: direct
   `(1) → (2)` implication (even without `V < W`, `gcd(m, n) = 1`, or `mn ∉ {2, 3, 6}`).
2. `exists_triangle_add_of_rat_triangles`: explicit curve addition `±(Q₁ + Q₂)` producing a
   `(ℚ(√m), θ, n)`-triangle with `W ∉ ℚ`, `W √m ∉ ℚ`, positive rational part `a`, nonzero `b`,
   and quadratic radical formulas matching lines 465–483 (with the extra `√m` in `b` removed).
3. `exists_triangle_not_mem_rat_iff_galois_two_nsmul_ne_zero`,
   `exists_triangle_not_mem_rat_of_four_nsmul_ne_zero`,
   `exists_lt_triangle_not_mem_rat_of_four_nsmul_ne_zero_of_s_nonpos`,
   `exists_triangle_not_mem_rat_iff_of_not_mem_one_two`, and
   `exists_lt_triangle_not_mem_rat_iff_of_s_nonpos_of_not_mem_one_two`: exact Galois criterion
   and sharp `(1) ↔ (2)` repairs (dropping `V < W` for `n ∉ {1, 2}`, or adding `s ≤ 0` to retain
   `0 < U ≤ V < W`).
4. `nonvacuity_th3_repairs` (`(2, -1, 19, 6)`): standard-Lean-axiom joint inhabitation witness.

## Main declarations

* `both_isThetaCongruentOver_rat_of_exists_triangle_not_mem_rat`, `th3_forward`
* `exists_triangle_add_of_rat_triangles`
* `exists_triangle_not_mem_rat_iff_galois_two_nsmul_ne_zero`
* `exists_triangle_not_mem_rat_of_four_nsmul_ne_zero`
* `exists_lt_triangle_not_mem_rat_of_four_nsmul_ne_zero_of_s_nonpos`
* `exists_triangle_not_mem_rat_iff_of_not_mem_one_two`
* `exists_lt_triangle_not_mem_rat_iff_of_s_nonpos_of_not_mem_one_two`
* `nonvacuity_th3_repairs`

## Source correspondence

`main.tex` (`arXiv:1412.3258v1`):
* Section 1 & Section 3, `\label{th3}` (lines 182–191, 451–527).

## Formalization notes

* **Case 1 formula slips in `\label{th3}` (lines 461–471)**:
  the printed expression for `b` on line 467 carries an extraneous `√m` factor (`b √m` rather
  than `b`), and `b ≠ 0` and `W₂² ≠ m W₁²` require `U₁ < V₁`, `U₂ < V₂`, and distinct abscissas
  (`exists_triangle_add_of_rat_triangles`). (The `V < W` and `n ∈ {1, 2}` counterexamples are
  formalized in `Papers.arxiv_1412_3258.MainCounterexamples`.)
-/

public section

namespace Papers.arxiv_1412_3258

open WeierstrassCurve

open WeierstrassCurve.Affine

/-! ### Theorem 1.4 (`\label{th3}`): forward direction, explicit formulas, and sharp repairs -/

section Theorem1_4

/-- **Theorem 1.4, `(1) → (2)` without `V < W`, `gcd(m, n) = 1`, or `mn ∉ {2, 3, 6}`**: for any
rational-cosine pair `(r, s)`, squarefree `m > 1`, and `n : ℕ`, if there is a
`(ℚ(√m), θ, n)`-triangle `(U, V, W)` with `U ≤ V`, `W ∉ ℚ`, and `W √m ∉ ℚ`, then both `n` and
`m * n` are `θ`-congruent over `ℚ`. -/
theorem both_isThetaCongruentOver_rat_of_exists_triangle_not_mem_rat
    {r s : ℤ} {n m : ℕ} (hrs : IsRationalCosinePair r s) (hm : 1 < m) (hmsq : Squarefree m)
    (h : ∃ U V W : Real.ratSqrtSubfield m,
      U ≤ V ∧ IsThetaTriangle r s n U V W ∧
        W ∉ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) ∧
        W * ratSqrtGen m ∉ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m))) :
    IsThetaCongruentOver ℚ r s n ∧ IsThetaCongruentOver ℚ r s (m * n) := by
  obtain ⟨U, V, W, hUV, hT, hW_rat, hW_surd⟩ := h
  have hd := not_isSquare_of_one_lt_of_squarefree hm hmsq
  have hσ := zpowers_ratSqrtConjAlgEquiv_eq_top hd
  constructor
  · by_contra hn_not
    rcases isThetaTriangle_type_classification hrs hm hmsq hn_not hσ hUV hT with
      h1 | h2 | h3 | h4
    · exact hW_surd (isThetaTriangleType1_iff.mp h1).2.2
    · exact hW_surd (isThetaTriangleType2_iff.mp h2).2.2
    · exact hW_rat (isThetaTriangleType3_iff.mp h3).2.2.2
    · exact hW_rat (isThetaTriangleType4_iff.mp h4).2.2.2
  · by_contra hmn_not
    rcases mem_rat_or_mul_ratSqrtGen_mem_rat_of_not_isThetaCongruentOver_mul hrs hm hmsq hmn_not hT
      with hW1 | hW2
    · exact hW_rat hW1
    · exact hW_surd hW2

/-- **Theorem 1.4, `(1) → (2)` verbatim**: if there is a `(ℚ(√m), θ, n)`-triangle `(U, V, W)` with
`0 < U ≤ V < W`, `W ∉ ℚ`, and `W √m ∉ ℚ`, then `n` and `m * n` are `θ`-congruent over `ℚ`. -/
theorem th3_forward
    {r s : ℤ} {n m : ℕ} (hrs : IsRationalCosinePair r s) (hm : 1 < m) (hmsq : Squarefree m)
    (h : ∃ U V W : Real.ratSqrtSubfield m,
      0 < U ∧ U ≤ V ∧ V < W ∧ IsThetaTriangle r s n U V W ∧
        W ∉ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) ∧
        W * ratSqrtGen m ∉ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m))) :
    IsThetaCongruentOver ℚ r s n ∧ IsThetaCongruentOver ℚ r s (m * n) :=
  let ⟨U, V, W, _, hUV, _, hT, hW1, hW2⟩ := h
  both_isThetaCongruentOver_rat_of_exists_triangle_not_mem_rat hrs hm hmsq
    ⟨U, V, W, hUV, hT, hW1, hW2⟩

lemma exists_rat_decomp_ratSqrtSubfield {m : ℕ} (x : Real.ratSqrtSubfield m) :
    ∃ a b : ℚ, x = (a : Real.ratSqrtSubfield m) + (b : Real.ratSqrtSubfield m) * ratSqrtGen m := by
  obtain ⟨a, b, hx⟩ := Real.isRatSqrt_iff.mp (Real.mem_ratSqrtSubfield.mp x.2)
  exact ⟨a, b, Subtype.ext (by simpa [coe_ratSqrtGen] using hx)⟩

private lemma not_mem_rat_and_mul_ratSqrtGen_of_sq_not_mem_rat
    {m : ℕ} (hm : 1 < m) {W : Real.ratSqrtSubfield m}
    (hW2 : W ^ 2 ∉ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m))) :
    W ∉ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) ∧
      W * ratSqrtGen m ∉ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) := by
  refine ⟨fun ⟨q, hq⟩ ↦ hW2 ⟨q ^ 2, ?_⟩, fun ⟨q, hq⟩ ↦ hW2 ⟨q ^ 2 / (m : ℚ), ?_⟩⟩
  · have hq' : (q : Real.ratSqrtSubfield m) = W := hq
    change ((q ^ 2 : ℚ) : Real.ratSqrtSubfield m) = W ^ 2
    rw [Rat.cast_pow, hq']
  · have hmK_ne : (m : Real.ratSqrtSubfield m) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hq' : (q : Real.ratSqrtSubfield m) = W * ratSqrtGen m := hq
    change ((q ^ 2 / (m : ℚ) : ℚ) : Real.ratSqrtSubfield m) = W ^ 2
    rw [Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, div_eq_iff hmK_ne, hq']
    calc (W * ratSqrtGen m) ^ 2 = W ^ 2 * (ratSqrtGen m) ^ 2 := by ring
      _ = W ^ 2 * (m : Real.ratSqrtSubfield m) := by rw [ratSqrtGen_sq]

lemma two_nsmul_point_eq_of_decidableEq {F : Type*} [Field F] (E : WeierstrassCurve F)
    (d₁ d₂ : DecidableEq F) (P : E.toAffine.Point) :
    @HSMul.hSMul ℕ E.toAffine.Point E.toAffine.Point
      (@instHSMul ℕ E.toAffine.Point (@NSMul.toSMul E.toAffine.Point
        (@AddMonoid.toNSMul E.toAffine.Point (@SubNegMonoid.toAddMonoid E.toAffine.Point
          (@AddGroup.toSubNegMonoid E.toAffine.Point (@AddCommGroup.toAddGroup E.toAffine.Point
            (@WeierstrassCurve.Affine.Point.instAddCommGroup F _ E.toAffine d₁))))))) 2 P =
    @HSMul.hSMul ℕ E.toAffine.Point E.toAffine.Point
      (@instHSMul ℕ E.toAffine.Point (@NSMul.toSMul E.toAffine.Point
        (@AddMonoid.toNSMul E.toAffine.Point (@SubNegMonoid.toAddMonoid E.toAffine.Point
          (@AddGroup.toSubNegMonoid E.toAffine.Point (@AddCommGroup.toAddGroup E.toAffine.Point
            (@WeierstrassCurve.Affine.Point.instAddCommGroup F _ E.toAffine d₂))))))) 2 P := by
  have h : d₁ = d₂ := funext fun a ↦ funext fun b ↦ Subsingleton.elim (d₁ a b) (d₂ a b)
  subst h
  rfl

lemma two_nsmul_thetaTriangleLift_ne_zero_ratSqrt
    {r s : ℤ} {n m : ℕ} (hrs : IsRationalCosinePair r s)
    {U V W : Real.ratSqrtSubfield m} (hT : IsThetaTriangle r s n U V W) :
    2 • thetaTriangleLift hrs hT ≠ 0 := by
  have h := two_nsmul_thetaTriangleLift_ne_zero hrs hT
  rwa [two_nsmul_point_eq_of_decidableEq _
    (fun a b ↦ @LinearOrder.toDecidableEq (Real.ratSqrtSubfield m) inferInstance a b)
    inferInstance] at h

lemma xCoord_two_nsmul_thetaTriangleLift_ratSqrt
    {r s : ℤ} {n m : ℕ} (hrs : IsRationalCosinePair r s)
    {U V W : Real.ratSqrtSubfield m} (hT : IsThetaTriangle r s n U V W) :
    (2 • thetaTriangleLift hrs hT).xCoord = W ^ 2 / 4 := by
  have h := xCoord_two_nsmul_thetaTriangleLift hrs hT
  rwa [two_nsmul_point_eq_of_decidableEq _
    (fun a b ↦ @LinearOrder.toDecidableEq (Real.ratSqrtSubfield m) inferInstance a b)
    inferInstance] at h

private lemma xCoord_two_nsmul_ge_root3
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {r s : ℤ} {n : ℕ} (hrs : IsRationalCosinePair r s) (hn : 0 < n)
    {P : ((thetaCongruentCurve r s n).baseChange F).toAffine.Point} (h2P : 2 • P ≠ 0) :
    ((r : F) - (s : F)) * (n : F) ≤ (2 • P).xCoord := by
  set e := splitEquivTheta (F := F) r s n
  obtain ⟨h12, h13, h23⟩ := theta_roots_ne (F := F) hrs hn
  have he2P_ne : e (2 • P) ≠ 0 :=
    fun h0 ↦ h2P (e.injective (h0.trans (map_zero e).symm))
  have h2eP : 2 • e P =
      Point.some (e (2 • P)).xCoord (e (2 • P)).yCoord (Point.nonsingular_coords he2P_ne) := by
    rw [Point.some_coords he2P_ne, map_nsmul]
  obtain ⟨_, _, c, hc⟩ := (exists_two_nsmul_eq_some_splitCubicCurve_iff (two_ne_zero (α := F))
    h12 h13 h23 (Point.nonsingular_coords he2P_ne)).mp ⟨e P, h2eP⟩
  rw [xCoord_splitEquivTheta] at hc
  linarith [mul_self_nonneg c]

private lemma xCoord_two_nsmul_ge_root3_ratSqrt
    {r s : ℤ} {n m : ℕ} (hrs : IsRationalCosinePair r s) (hn : 0 < n)
    {P : ((thetaCongruentCurve r s n).baseChange (Real.ratSqrtSubfield m)).toAffine.Point}
    (h2P : 2 • P ≠ 0) :
    ((r : Real.ratSqrtSubfield m) - s) * n ≤ (2 • P).xCoord := by
  have heq := two_nsmul_point_eq_of_decidableEq
    ((thetaCongruentCurve r s n).baseChange (Real.ratSqrtSubfield m))
    (fun a b ↦ @LinearOrder.toDecidableEq (Real.ratSqrtSubfield m) inferInstance a b)
    inferInstance P
  rw [← heq] at h2P ⊢
  exact xCoord_two_nsmul_ge_root3 hrs hn h2P

private lemma galoisPointEquiv_two_nsmul {E : WeierstrassCurve ℚ} {m : ℕ}
    (σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m)
    (P : (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point) :
    galoisPointEquiv E σ (2 • P) = 2 • galoisPointEquiv E σ P :=
  map_nsmul (galoisPointEquiv E σ) 2 P

private lemma exists_two_nsmul_linearOrder_of_ratSqrt
    {r s : ℤ} {n m : ℕ}
    {Q : ((thetaCongruentCurve r s n).baseChange (Real.ratSqrtSubfield m)).toAffine.Point}
    (h2Q : ∃ P : ((thetaCongruentCurve r s n).baseChange
      (Real.ratSqrtSubfield m)).toAffine.Point, 2 • P = Q) :
    ∃ P : ((thetaCongruentCurve r s n).baseChange (Real.ratSqrtSubfield m)).toAffine.Point,
      @HSMul.hSMul ℕ _ _ (@instHSMul _ _ (@NSMul.toSMul _ (@AddMonoid.toNSMul _
        (@SubNegMonoid.toAddMonoid _ (@AddGroup.toSubNegMonoid _ (@AddCommGroup.toAddGroup _
          (@WeierstrassCurve.Affine.Point.instAddCommGroup _ _
            ((thetaCongruentCurve r s n).baseChange (Real.ratSqrtSubfield m)).toAffine
            (fun a b ↦ @LinearOrder.toDecidableEq (Real.ratSqrtSubfield m)
              inferInstance a b)))))))) 2 P = Q := by
  obtain ⟨P, hP⟩ := h2Q
  refine ⟨P, ?_⟩
  rw [two_nsmul_point_eq_of_decidableEq _
    (fun a b ↦ @LinearOrder.toDecidableEq (Real.ratSqrtSubfield m) inferInstance a b)
    inferInstance P]
  exact hP

private noncomputable def doublePointRatSqrtToTriangle
    {r s : ℤ} {n m : ℕ} (hrs : IsRationalCosinePair r s) (hn : 0 < n)
    (Q : ((thetaCongruentCurve r s n).baseChange (Real.ratSqrtSubfield m)).toAffine.Point)
    (h2Q : ∃ P : ((thetaCongruentCurve r s n).baseChange
      (Real.ratSqrtSubfield m)).toAffine.Point, 2 • P = Q)
    (hQ0 : Q ≠ 0) (hy : 0 ≤ Q.yCoord) :
    {T : Real.ratSqrtSubfield m × Real.ratSqrtSubfield m × Real.ratSqrtSubfield m //
      T.1 ≤ T.2.1 ∧ IsThetaTriangle r s n T.1 T.2.1 T.2.2} :=
  (thetaTriangleDoublePointEquiv (Real.ratSqrtSubfield m) hrs hn).symm
    ⟨Q, exists_two_nsmul_linearOrder_of_ratSqrt h2Q, hQ0, hy⟩

private lemma xCoord_doublePointRatSqrtToTriangle
    {r s : ℤ} {n m : ℕ} (hrs : IsRationalCosinePair r s) (hn : 0 < n)
    (Q : ((thetaCongruentCurve r s n).baseChange (Real.ratSqrtSubfield m)).toAffine.Point)
    (h2Q : ∃ P : ((thetaCongruentCurve r s n).baseChange
      (Real.ratSqrtSubfield m)).toAffine.Point, 2 • P = Q)
    (hQ0 : Q ≠ 0) (hy : 0 ≤ Q.yCoord) :
    (doublePointRatSqrtToTriangle hrs hn Q h2Q hQ0 hy).1.2.2 ^ 2 = 4 * Q.xCoord := by
  let Q₀ : {Q' : ((thetaCongruentCurve r s n).baseChange
        (Real.ratSqrtSubfield m)).toAffine.Point //
      (∃ P, @HSMul.hSMul ℕ _ _ (@instHSMul _ _ (@NSMul.toSMul _ (@AddMonoid.toNSMul _
        (@SubNegMonoid.toAddMonoid _ (@AddGroup.toSubNegMonoid _ (@AddCommGroup.toAddGroup _
          (@WeierstrassCurve.Affine.Point.instAddCommGroup _ _
            ((thetaCongruentCurve r s n).baseChange (Real.ratSqrtSubfield m)).toAffine
            (fun a b ↦ @LinearOrder.toDecidableEq (Real.ratSqrtSubfield m)
              inferInstance a b)))))))) 2 P = Q') ∧ Q' ≠ 0 ∧ 0 ≤ Q'.yCoord} :=
    ⟨Q, exists_two_nsmul_linearOrder_of_ratSqrt h2Q, hQ0, hy⟩
  have hround := xCoord_thetaTriangleDoublePointEquiv_apply hrs hn
    ((thetaTriangleDoublePointEquiv (Real.ratSqrtSubfield m) hrs hn).symm Q₀)
  rw [Equiv.apply_symm_apply] at hround
  change Q.xCoord = (doublePointRatSqrtToTriangle hrs hn Q h2Q hQ0 hy).1.2.2 ^ 2 / 4 at hround
  linear_combination -4 * hround

private lemma exists_add_twoTorsion_thetaTriangle_ratSqrt
    {r s : ℤ} {n m : ℕ} (hrs : IsRationalCosinePair r s) (hn : 0 < n)
    {P : ((thetaCongruentCurve r s n).baseChange (Real.ratSqrtSubfield m)).toAffine.Point}
    (hP : 2 • P ≠ 0) :
    ∃ U V W : Real.ratSqrtSubfield m,
      U ≤ V ∧ IsThetaTriangle r s n U V W ∧ (2 • P).xCoord = W ^ 2 / 4 := by
  have hP' :
      @HSMul.hSMul ℕ _ _ (@instHSMul _ _ (@NSMul.toSMul _ (@AddMonoid.toNSMul _
        (@SubNegMonoid.toAddMonoid _ (@AddGroup.toSubNegMonoid _ (@AddCommGroup.toAddGroup _
          (@WeierstrassCurve.Affine.Point.instAddCommGroup _ _
            ((thetaCongruentCurve r s n).baseChange (Real.ratSqrtSubfield m)).toAffine
            (fun a b ↦ @LinearOrder.toDecidableEq (Real.ratSqrtSubfield m)
              inferInstance a b)))))))) 2 P ≠ 0 := by
    rw [two_nsmul_point_eq_of_decidableEq _
      (fun a b ↦ @LinearOrder.toDecidableEq (Real.ratSqrtSubfield m) inferInstance a b)
      inferInstance P]
    exact hP
  obtain ⟨_, _, _, _, _, _, _, _, _, hUV_le, hT, h2Px, _⟩ :=
    exists_add_twoTorsion_thetaTriangle hrs hn hP'
  rw [two_nsmul_point_eq_of_decidableEq _
    (fun a b ↦ @LinearOrder.toDecidableEq (Real.ratSqrtSubfield m) inferInstance a b)
    inferInstance P] at h2Px
  exact ⟨_, _, _, hUV_le, hT, h2Px⟩

/-- **Case 1 explicit addition & radical formulas (`main.tex`, lines 452–483)**: given an ordered
`(ℚ, θ, n)`-triangle `(U₁, V₁, W₁)` (`U₁ < V₁`) and an ordered `(ℚ, θ, m * n)`-triangle
`(U₂, V₂, W₂)` (`U₂ < V₂`) with `W₂ ^ 2 ≠ m * W₁ ^ 2`, doubling and adding `±(Q₁ + Q₂)` on
`E_{n,θ}(ℚ(√m))` produces an explicit `(ℚ(√m), θ, n)`-triangle `(U, V, W)` with `0 < U ≤ V`,
`W ∉ ℚ`, `W √m ∉ ℚ`, abscissa `a + b * √m` satisfying `0 < a` and `b ≠ 0` (correcting the extra
`√m` factor in `b` on line 467), and quadratic radical relations matching lines 474–483. -/
theorem exists_triangle_add_of_rat_triangles
    {r s : ℤ} {n m : ℕ} (hrs : IsRationalCosinePair r s) (hm : 1 < m) (hmsq : Squarefree m)
    {U₁ V₁ W₁ U₂ V₂ W₂ : ℚ}
    (hUV₁ : U₁ < V₁) (hT₁ : IsThetaTriangle r s n U₁ V₁ W₁)
    (hUV₂ : U₂ < V₂) (hT₂ : IsThetaTriangle r s (m * n) U₂ V₂ W₂)
    (hW_ne : W₂ ^ 2 ≠ (m : ℚ) * W₁ ^ 2) :
    let K := Real.ratSqrtSubfield m
    let g := ratSqrtGen m
    let den : ℚ := (W₂ ^ 2 - (m : ℚ) * W₁ ^ 2) ^ 2
    let a : ℚ :=
      ((m : ℚ) ^ 3 * W₁ ^ 2 * (V₁ ^ 2 - U₁ ^ 2) ^ 2 + W₂ ^ 2 * (V₂ ^ 2 - U₂ ^ 2) ^ 2) /
          (4 * (m : ℚ) * den) -
        (W₁ ^ 2 / 4 + W₂ ^ 2 / (4 * (m : ℚ)) + 2 * (s : ℚ) * (n : ℚ))
    let b : ℚ :=
      -(W₁ * W₂ * (V₁ ^ 2 - U₁ ^ 2) * (V₂ ^ 2 - U₂ ^ 2)) / (2 * den)
    0 < a ∧ b ≠ 0 ∧
      ∃ U V W : K, 0 < U ∧ U ≤ V ∧ IsThetaTriangle r s n U V W ∧
        W ∉ Set.range (algebraMap ℚ K) ∧ W * g ∉ Set.range (algebraMap ℚ K) ∧
        W ^ 2 = 4 * ((a : K) + (b : K) * g) ∧
        ∃ u₁ u₂ v₁ v₂ w₁ w₂ : ℚ,
          U = (u₁ : K) + (u₂ : K) * g ∧ V = (v₁ : K) + (v₂ : K) * g ∧
          W = (w₁ : K) + (w₂ : K) * g ∧
          w₁ ≠ 0 ∧ w₂ = 2 * b / w₁ ∧
          (w₁ ^ 2 - 2 * a) ^ 2 = 4 * (a ^ 2 - (m : ℚ) * b ^ 2) ∧
          let α₁ := (u₁ + v₁) / 2
          let α₂ := (u₂ + v₂) / 2
          let β₁ := (v₁ - u₁) / 2
          let β₂ := (v₂ - u₂) / 2
          α₁ ≠ 0 ∧ α₂ = b / (2 * α₁) ∧
          (2 * α₁ ^ 2 - (a + ((r : ℚ) + s) * n)) ^ 2 =
            (a + ((r : ℚ) + s) * n) ^ 2 - (m : ℚ) * b ^ 2 ∧
          β₁ ≠ 0 ∧ β₂ = b / (2 * β₁) ∧
          (2 * β₁ ^ 2 - (a - ((r : ℚ) - s) * n)) ^ 2 =
            (a - ((r : ℚ) - s) * n) ^ 2 - (m : ℚ) * b ^ 2 := by
  have hn : 0 < n := hT₁.n_pos
  have hm_pos : 0 < m := Nat.zero_lt_of_lt hm
  have hmQ_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hg_pos : 0 < ratSqrtGen m := ratSqrtGen_pos hm_pos
  have hden_ne : (W₂ ^ 2 - (m : ℚ) * W₁ ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hW_ne)
  let K := Real.ratSqrtSubfield m
  let g := ratSqrtGen m
  have hg_sq : g ^ 2 = (m : K) := ratSqrtGen_sq m
  have hT₁K : IsThetaTriangle r s n (U₁ : K) (V₁ : K) (W₁ : K) := by
    obtain ⟨hU, hV, hW, hUV, hW2⟩ := isThetaTriangle_iff.mp hT₁
    rw [isThetaTriangle_iff]
    exact ⟨by exact_mod_cast hU, by exact_mod_cast hV, by exact_mod_cast hW,
      by exact_mod_cast hUV, by exact_mod_cast hW2⟩
  have hT₂K_sc : IsThetaTriangle r s n ((U₂ : K) / g) ((V₂ : K) / g) ((W₂ : K) / g) := by
    obtain ⟨hU, hV, hW, hUV, hW2⟩ := isThetaTriangle_iff.mp hT₂
    have hUV_K : (U₂ : K) * (V₂ : K) = 2 * (r : K) * ((m * n : ℕ) : K) := by exact_mod_cast hUV
    have hW2_K : (W₂ : K) ^ 2 =
        (U₂ : K) ^ 2 + (V₂ : K) ^ 2 - 2 * (s : K) / (r : K) * ((U₂ : K) * (V₂ : K)) := by
      exact_mod_cast hW2
    rw [isThetaTriangle_iff]
    refine ⟨div_pos (by exact_mod_cast hU) hg_pos, div_pos (by exact_mod_cast hV) hg_pos,
      div_pos (by exact_mod_cast hW) hg_pos, ?_, ?_⟩
    · rw [div_mul_div_comm, ← sq, hg_sq, div_eq_iff (Nat.cast_ne_zero.mpr hm_pos.ne')]
      push_cast at hUV_K ⊢; linear_combination hUV_K
    · have hmK_ne : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      rw [div_pow, div_pow, div_pow, div_mul_div_comm, ← sq, hg_sq, ← add_div,
        mul_div_assoc', ← sub_div, div_left_inj₀ hmK_ne]
      exact hW2_K
  let T₁ : {T : K × K × K // T.1 ≤ T.2.1 ∧ IsThetaTriangle r s n T.1 T.2.1 T.2.2} :=
    ⟨(U₁, V₁, W₁), Rat.cast_le.mpr hUV₁.le, hT₁K⟩
  let T₂ : {T : K × K × K // T.1 ≤ T.2.1 ∧ IsThetaTriangle r s n T.1 T.2.1 T.2.2} :=
    ⟨((U₂ : K) / g, (V₂ : K) / g, (W₂ : K) / g),
      div_le_div_of_nonneg_right (Rat.cast_le.mpr hUV₂.le) hg_pos.le, hT₂K_sc⟩
  let Q₁ := thetaTriangleToDoublePoint K hrs T₁
  let Q₂ := thetaTriangleToDoublePoint K hrs T₂
  have hx₁ : Q₁.1.xCoord = (W₁ : K) ^ 2 / 4 := by
    rw [thetaTriangleToDoublePoint_def, xCoord_two_nsmul_thetaTriangleLift]
  have hy₁ : Q₁.1.yCoord = (W₁ : K) * ((V₁ : K) ^ 2 - (U₁ : K) ^ 2) / 8 := by
    rw [thetaTriangleToDoublePoint_def, yCoord_two_nsmul_thetaTriangleLift]
  have hx₂ : Q₂.1.xCoord = ((W₂ : K) / g) ^ 2 / 4 := by
    rw [thetaTriangleToDoublePoint_def, xCoord_two_nsmul_thetaTriangleLift]
  have hy₂ : Q₂.1.yCoord = ((W₂ : K) / g) * (((V₂ : K) / g) ^ 2 - ((U₂ : K) / g) ^ 2) / 8 := by
    rw [thetaTriangleToDoublePoint_def, yCoord_two_nsmul_thetaTriangleLift]
  have hx_ne : Q₁.1.xCoord ≠ Q₂.1.xCoord := by
    rw [hx₁, hx₂, div_pow, hg_sq]
    intro heq
    apply hW_ne
    have hK : ((W₂ ^ 2 : ℚ) : K) = (((m : ℚ) * W₁ ^ 2 : ℚ) : K) := by
      have h4m : (4 * (m : K)) ≠ 0 := by positivity
      have heq' : (W₁ : K) ^ 2 / 4 = (W₂ : K) ^ 2 / (4 * (m : K)) := by
        linear_combination heq
      push_cast
      rw [div_eq_div_iff (by norm_num) h4m] at heq'
      linear_combination -heq' / 4
    exact_mod_cast hK
  have hQsum_ne : Q₁.1 + Q₂.1 ≠ 0 := by
    rw [← Point.some_coords Q₁.2.2.1, ← Point.some_coords Q₂.2.2.1, Point.add_of_X_ne hx_ne]
    exact Point.some_ne_zero _
  let den : ℚ := (W₂ ^ 2 - (m : ℚ) * W₁ ^ 2) ^ 2
  let a : ℚ :=
    ((m : ℚ) ^ 3 * W₁ ^ 2 * (V₁ ^ 2 - U₁ ^ 2) ^ 2 + W₂ ^ 2 * (V₂ ^ 2 - U₂ ^ 2) ^ 2) /
        (4 * (m : ℚ) * den) -
      (W₁ ^ 2 / 4 + W₂ ^ 2 / (4 * (m : ℚ)) + 2 * (s : ℚ) * (n : ℚ))
  let b : ℚ := -(W₁ * W₂ * (V₁ ^ 2 - U₁ ^ 2) * (V₂ ^ 2 - U₂ ^ 2)) / (2 * den)
  have hx_sum : (Q₁.1 + Q₂.1).xCoord = (a : K) + (b : K) * g := by
    have hadd := Point.add_of_X_ne (h₁ := Point.nonsingular_coords Q₁.2.2.1)
      (h₂ := Point.nonsingular_coords Q₂.2.2.1) hx_ne
    rw [Point.some_coords Q₁.2.2.1, Point.some_coords Q₂.2.2.1] at hadd
    rw [hadd, Point.xCoord_some, Affine.addX, a₁_of_isCharNeTwoNF, zero_mul, add_zero,
      show ((thetaCongruentCurve r s n).baseChange K).toAffine.a₂ =
        2 * (s : K) * (n : K) from by simp [WeierstrassCurve.baseChange, thetaCongruentCurve_a₂],
      Affine.slope_of_X_ne hx_ne, hx₁, hx₂, hy₁, hy₂]
    have hxdiff : (W₁ : K) ^ 2 / 4 - ((W₂ : K) / g) ^ 2 / 4 =
        (((m : K) * (W₁ : K) ^ 2 - (W₂ : K) ^ 2) / (4 * (m : K))) := by
      rw [div_pow, hg_sq]; field_simp
    have hden_sub : ((m : K) * (W₁ : K) ^ 2 - (W₂ : K) ^ 2) ≠ 0 := by
      intro h0; apply hW_ne
      have hK : ((W₂ ^ 2 : ℚ) : K) = (((m : ℚ) * W₁ ^ 2 : ℚ) : K) := by
        push_cast; linear_combination -h0
      exact_mod_cast hK
    have hsub_ne : ((W₂ : K) ^ 2 - (m : K) * (W₁ : K) ^ 2) ≠ 0 :=
      fun h0 ↦ hden_sub (by linear_combination -h0)
    have hdenK : (den : K) = ((W₂ : K) ^ 2 - (m : K) * (W₁ : K) ^ 2) ^ 2 := by
      dsimp [den]; push_cast; ring
    have hg_ne : g ≠ 0 := hg_pos.ne'
    have hmK_ne : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    have hydiff : (W₁ : K) * ((V₁ : K) ^ 2 - (U₁ : K) ^ 2) / 8 -
        (W₂ : K) / g * (((V₂ : K) / g) ^ 2 - ((U₂ : K) / g) ^ 2) / 8 =
        ((m : K) * g * (W₁ : K) * ((V₁ : K) ^ 2 - (U₁ : K) ^ 2) -
          (W₂ : K) * ((V₂ : K) ^ 2 - (U₂ : K) ^ 2)) / (8 * (m : K) * g) := by
      field_simp [hg_ne, hmK_ne]; rw [show g ^ 3 = g * g ^ 2 by ring, hg_sq]; ring
    have hslope : ((W₁ : K) * ((V₁ : K) ^ 2 - (U₁ : K) ^ 2) / 8 -
        (W₂ : K) / g * (((V₂ : K) / g) ^ 2 - ((U₂ : K) / g) ^ 2) / 8) /
        ((W₁ : K) ^ 2 / 4 - ((W₂ : K) / g) ^ 2 / 4) =
        -((m : K) * g * (W₁ : K) * ((V₁ : K) ^ 2 - (U₁ : K) ^ 2) -
          (W₂ : K) * ((V₂ : K) ^ 2 - (U₂ : K) ^ 2)) /
          (2 * g * ((W₂ : K) ^ 2 - (m : K) * (W₁ : K) ^ 2)) := by
      rw [hydiff, hxdiff]; field_simp [hg_ne, hmK_ne, hden_sub, hsub_ne]; ring
    rw [hslope]; dsimp [a, b]; push_cast; rw [hdenK]
    have h4mden : (4 * (m : K) * ((W₂ : K) ^ 2 - (m : K) * (W₁ : K) ^ 2) ^ 2) ≠ 0 := by
      positivity
    have hg3 : g ^ 3 = (m : K) * g := by rw [pow_succ', hg_sq, mul_comm]
    field_simp [hg_ne, hmK_ne, hden_sub, hsub_ne, h4mden]
    ring_nf; simp only [hg3, hg_sq]; ring
  have hd : ¬ IsSquare m := not_isSquare_of_one_lt_of_squarefree hm hmsq
  let σ := ratSqrtConjAlgEquiv hd
  obtain ⟨P₁, hP₁⟩ := Q₁.2.1
  rw [two_nsmul_point_eq_of_decidableEq ((thetaCongruentCurve r s n).baseChange K)
    (fun a b ↦ @LinearOrder.toDecidableEq K inferInstance a b) inferInstance P₁] at hP₁
  obtain ⟨P₂, hP₂⟩ := Q₂.2.1
  rw [two_nsmul_point_eq_of_decidableEq ((thetaCongruentCurve r s n).baseChange K)
    (fun a b ↦ @LinearOrder.toDecidableEq K inferInstance a b) inferInstance P₂] at hP₂
  have hsum_2P : 2 • (P₁ + P₂) = Q₁.1 + Q₂.1 := by rw [smul_add, hP₁, hP₂]
  have hge_pos : ((r : K) - (s : K)) * (n : K) ≤ (Q₁.1 + Q₂.1).xCoord := by
    rw [← hsum_2P]; exact xCoord_two_nsmul_ge_root3_ratSqrt hrs hn (hsum_2P ▸ hQsum_ne)
  have hge_neg : ((r : K) - (s : K)) * (n : K) ≤ (galoisPointEquiv _ σ (Q₁.1 + Q₂.1)).xCoord := by
    have h2σ : 2 • galoisPointEquiv (thetaCongruentCurve r s n) σ (P₁ + P₂) =
        galoisPointEquiv (thetaCongruentCurve r s n) σ (Q₁.1 + Q₂.1) := by
      rw [← galoisPointEquiv_two_nsmul, hsum_2P]
    have hσne : galoisPointEquiv (thetaCongruentCurve r s n) σ (Q₁.1 + Q₂.1) ≠ 0 := fun h0 ↦
      hQsum_ne ((galoisPointEquiv _ σ).injective (h0.trans (map_zero _).symm))
    rw [← h2σ]; exact xCoord_two_nsmul_ge_root3_ratSqrt hrs hn (h2σ ▸ hσne)
  have hx_σ : (galoisPointEquiv (thetaCongruentCurve r s n) σ (Q₁.1 + Q₂.1)).xCoord =
      (a : K) - (b : K) * g := by
    rw [xCoord_galoisPointEquiv, hx_sum, map_add, map_mul, map_ratCast, map_ratCast,
      ratSqrtConjAlgEquiv_ratSqrtGen hd]
    ring
  rw [hx_sum] at hge_pos
  rw [hx_σ] at hge_neg
  have ha_pos : 0 < a := by
    have h2a : 2 * (((r : K) - (s : K)) * (n : K)) ≤ 2 * (a : K) := by
      linarith only [hge_pos, hge_neg]
    have hrs_n : (0 : K) < ((r : K) - (s : K)) * (n : K) :=
      mul_pos (by exact_mod_cast hrs.r_sub_s_pos) (Nat.cast_pos.mpr hn)
    have haK : (0 : K) < (a : K) := by linarith only [h2a, hrs_n]
    exact_mod_cast haK
  have hb_ne : b ≠ 0 := by
    obtain ⟨_, _, hW₁, _, _⟩ := isThetaTriangle_iff.mp hT₁
    obtain ⟨_, _, hW₂, _, _⟩ := isThetaTriangle_iff.mp hT₂
    obtain ⟨hU₁, _, _, _, _⟩ := isThetaTriangle_iff.mp hT₁
    obtain ⟨hU₂, _, _, _, _⟩ := isThetaTriangle_iff.mp hT₂
    have h1 : 0 < V₁ ^ 2 - U₁ ^ 2 := sub_pos.mpr (sq_lt_sq' (by linarith only [hU₁, hUV₁]) hUV₁)
    have h2 : 0 < V₂ ^ 2 - U₂ ^ 2 := sub_pos.mpr (sq_lt_sq' (by linarith only [hU₂, hUV₂]) hUV₂)
    dsimp [b]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero hW₁.ne' hW₂.ne')
      h1.ne') h2.ne')) (mul_ne_zero two_ne_zero hden_ne)
  let Q₀ : ((thetaCongruentCurve r s n).baseChange K).toAffine.Point :=
    if 0 ≤ (Q₁.1 + Q₂.1).yCoord then Q₁.1 + Q₂.1 else -(Q₁.1 + Q₂.1)
  have hQ₀_2 : ∃ P : ((thetaCongruentCurve r s n).baseChange K).toAffine.Point, 2 • P = Q₀ := by
    by_cases hy : 0 ≤ (Q₁.1 + Q₂.1).yCoord
    · exact ⟨P₁ + P₂, by simp only [Q₀, hy, ↓reduceIte, hsum_2P]⟩
    · exact ⟨-(P₁ + P₂), by simp only [Q₀, hy, ↓reduceIte, smul_neg, hsum_2P]⟩
  have hQ₀_ne : Q₀ ≠ 0 := by
    by_cases hy : 0 ≤ (Q₁.1 + Q₂.1).yCoord
    · simp only [Q₀, hy, ↓reduceIte]; exact hQsum_ne
    · simp only [Q₀, hy, ↓reduceIte]; exact neg_ne_zero.mpr hQsum_ne
  have hQ₀_y : 0 ≤ Q₀.yCoord := by
    by_cases hy : 0 ≤ (Q₁.1 + Q₂.1).yCoord
    · simp only [Q₀, hy, ↓reduceIte]
    · simp only [Q₀, hy, ↓reduceIte]
      rw [Point.yCoord_neg hQsum_ne]
      simp only [Affine.negY, a₁_of_isCharNeTwoNF, a₃_of_isCharNeTwoNF, zero_mul, sub_zero]
      linarith only [hy]
  have hQ₀_x : Q₀.xCoord = (a : K) + (b : K) * g := by
    by_cases hy : 0 ≤ (Q₁.1 + Q₂.1).yCoord
    · simp only [Q₀, hy, ↓reduceIte]; exact hx_sum
    · simp only [Q₀, hy, ↓reduceIte, Point.xCoord_neg]; exact hx_sum
  let T := doublePointRatSqrtToTriangle hrs hn Q₀ hQ₀_2 hQ₀_ne hQ₀_y
  let U := T.1.1; let V := T.1.2.1; let W := T.1.2.2
  have hT_ok := T.2.2
  have hU_pos : 0 < U := (isThetaTriangle_iff.mp hT_ok).1
  have hUV_le : U ≤ V := T.2.1
  have hW_pos : 0 < W := (isThetaTriangle_iff.mp hT_ok).2.2.1
  have hW2_eq : W ^ 2 = 4 * ((a : K) + (b : K) * g) := by
    simpa [T, W, hQ₀_x] using xCoord_doublePointRatSqrtToTriangle hrs hn Q₀ hQ₀_2 hQ₀_ne hQ₀_y
  have hg_conj : σ g = -g := ratSqrtConjAlgEquiv_ratSqrtGen hd
  have hW2_not_rat : W ^ 2 ∉ Set.range (algebraMap ℚ K) := by
    rw [hW2_eq]
    rintro ⟨q, hq⟩
    have hσeq := (ratSqrtConjAlgEquiv_eq_self_iff hd _).mpr ⟨q, hq⟩
    change σ (4 * ((a : K) + (b : K) * g)) = 4 * ((a : K) + (b : K) * g) at hσeq
    simp only [map_mul, map_add, map_ofNat, map_ratCast, hg_conj] at hσeq
    have h0 : 8 * (b : K) * g = 0 := by linear_combination -hσeq
    have hbg : (b : K) * g = 0 :=
      mul_left_cancel₀ (by norm_num : (8 : K) ≠ 0) (by linear_combination h0)
    rcases mul_eq_zero.mp hbg with hb0 | hg0
    · exact hb_ne (by exact_mod_cast hb0)
    · exact (ratSqrtGen_ne_zero hm_pos) hg0
  obtain ⟨hW_not, hW_surd⟩ := not_mem_rat_and_mul_ratSqrtGen_of_sq_not_mem_rat hm hW2_not_rat
  obtain ⟨u₁, u₂, hu⟩ := exists_rat_decomp_ratSqrtSubfield U
  obtain ⟨v₁, v₂, hv⟩ := exists_rat_decomp_ratSqrtSubfield V
  obtain ⟨w₁, w₂, hw⟩ := exists_rat_decomp_ratSqrtSubfield W
  have hdecomp_eq : ∀ {c₁ c₂ p q : ℚ},
      (c₁ : K) + (c₂ : K) * g = (p : K) + (q : K) * g → c₁ = p ∧ c₂ = q := by
    intro c₁ c₂ p q h
    have hdiff : (c₁ : K) - (p : K) + ((c₂ : K) - (q : K)) * g = 0 := by
      linear_combination h
    have hc2 : c₂ = q := by
      by_contra hne
      have hc_ne : ((c₂ : K) - (q : K)) ≠ 0 := by
        exact_mod_cast (sub_ne_zero.mpr hne : c₂ - q ≠ 0)
      have hrat : g ∈ Set.range (algebraMap ℚ K) := ⟨-(c₁ - p) / (c₂ - q), by
        rw [map_div₀, map_neg, map_sub, map_sub]
        change -((c₁ : K) - (p : K)) / ((c₂ : K) - (q : K)) = g
        rw [div_eq_iff hc_ne]
        linear_combination -hdiff⟩
      have hfix := (ratSqrtConjAlgEquiv_eq_self_iff hd g).mpr hrat
      rw [ratSqrtConjAlgEquiv_ratSqrtGen hd] at hfix
      linarith only [hg_pos, hfix]
    have hc1 : c₁ = p := by
      have : ((c₁ - p : ℚ) : K) = 0 := by
        push_cast; rw [hc2, sub_self, zero_mul, add_zero] at hdiff; exact hdiff
      exact sub_eq_zero.mp (by exact_mod_cast this)
    exact ⟨hc1, hc2⟩
  have hw_sq_K : W ^ 2 = ((w₁ ^ 2 + (m : ℚ) * w₂ ^ 2 : ℚ) : K) + ((2 * w₁ * w₂ : ℚ) : K) * g := by
    dsimp only [g]; rw [hw]; push_cast
    linear_combination ((w₂ : K) ^ 2) * ratSqrtGen_sq m
  rw [hW2_eq] at hw_sq_K
  obtain ⟨hw_rat, hw_surd⟩ := hdecomp_eq (by rw [← hw_sq_K]; push_cast; ring :
    ((w₁ ^ 2 + (m : ℚ) * w₂ ^ 2 : ℚ) : K) + ((2 * w₁ * w₂ : ℚ) : K) * g =
      ((4 * a : ℚ) : K) + ((4 * b : ℚ) : K) * g)
  have hw₁_ne : w₁ ≠ 0 := fun h0 ↦ hb_ne (by linarith only [h0 ▸ hw_surd])
  have hw₂_eq : w₂ = 2 * b / w₁ := by rw [eq_div_iff hw₁_ne]; linarith only [hw_surd]
  have hw_rad : (w₁ ^ 2 - 2 * a) ^ 2 = 4 * (a ^ 2 - (m : ℚ) * b ^ 2) := by
    have hmul : w₁ ^ 2 * (w₁ ^ 2 - 4 * a) + 4 * (m : ℚ) * b ^ 2 = 0 := by
      have hw₂_sq : w₂ ^ 2 = 4 * b ^ 2 / w₁ ^ 2 := by rw [hw₂_eq]; ring
      have h1 : w₁ ^ 2 + (m : ℚ) * (4 * b ^ 2 / w₁ ^ 2) = 4 * a := by rw [← hw₂_sq]; exact hw_rat
      field_simp [pow_ne_zero 2 hw₁_ne] at h1; linarith only [h1]
    linarith only [hmul]
  obtain ⟨hUV_K, hW2_tri⟩ := (isThetaTriangle_iff.mp hT_ok).2.2.2
  have hUV_val : U * V = 2 * (r : K) * (n : K) := by simpa using hUV_K
  have h2sr : 2 * (s : K) / (r : K) * (U * V) = 4 * (s : K) * (n : K) := by
    have hr_ne : (r : K) ≠ 0 := (Int.cast_pos.mpr hrs.r_pos).ne'
    rw [hUV_val]; field_simp [hr_ne]; ring
  have hα_sq_K : ((U + V) / 2) ^ 2 = (a + ((r : ℚ) + s) * n : K) + (b : K) * g := by
    have hU2V2 : U ^ 2 + V ^ 2 = W ^ 2 + 4 * (s : K) * (n : K) := by
      rw [hW2_tri, h2sr]; ring
    calc ((U + V) / 2) ^ 2 = (U ^ 2 + V ^ 2 + 2 * (U * V)) / 4 := by ring
      _ = (4 * ((a : K) + (b : K) * g) + 4 * (s : K) * (n : K) +
            4 * (r : K) * (n : K)) / 4 := by rw [hU2V2, hW2_eq, hUV_val]; ring
      _ = (a + ((r : ℚ) + s) * n : K) + (b : K) * g := by push_cast; ring
  have hβ_sq_K : ((V - U) / 2) ^ 2 = (a - ((r : ℚ) - s) * n : K) + (b : K) * g := by
    have hU2V2 : U ^ 2 + V ^ 2 = W ^ 2 + 4 * (s : K) * (n : K) := by
      rw [hW2_tri, h2sr]; ring
    calc ((V - U) / 2) ^ 2 = (U ^ 2 + V ^ 2 - 2 * (U * V)) / 4 := by ring
      _ = (4 * ((a : K) + (b : K) * g) + 4 * (s : K) * (n : K) -
            4 * (r : K) * (n : K)) / 4 := by rw [hU2V2, hW2_eq, hUV_val]; ring
      _ = (a - ((r : ℚ) - s) * n : K) + (b : K) * g := by push_cast; ring
  let α₁ := (u₁ + v₁) / 2; let α₂ := (u₂ + v₂) / 2
  let β₁ := (v₁ - u₁) / 2; let β₂ := (v₂ - u₂) / 2
  have hα_K : (U + V) / 2 = (α₁ : K) + (α₂ : K) * g := by
    rw [hu, hv]; dsimp [α₁, α₂]; push_cast; ring
  have hβ_K : (V - U) / 2 = (β₁ : K) + (β₂ : K) * g := by
    rw [hu, hv]; dsimp [β₁, β₂]; push_cast; ring
  have hα_decomp : ((α₁ ^ 2 + (m : ℚ) * α₂ ^ 2 : ℚ) : K) + ((2 * α₁ * α₂ : ℚ) : K) * g =
      ((a + ((r : ℚ) + s) * n : ℚ) : K) + (b : K) * g := by
    have : ((α₁ : K) + (α₂ : K) * g) ^ 2 =
        ((α₁ ^ 2 + (m : ℚ) * α₂ ^ 2 : ℚ) : K) + ((2 * α₁ * α₂ : ℚ) : K) * g := by
      dsimp only [g]; push_cast; linear_combination ((α₂ : K) ^ 2) * ratSqrtGen_sq m
    rw [← this, ← hα_K, hα_sq_K]; push_cast; ring
  have hβ_decomp : ((β₁ ^ 2 + (m : ℚ) * β₂ ^ 2 : ℚ) : K) + ((2 * β₁ * β₂ : ℚ) : K) * g =
      ((a - ((r : ℚ) - s) * n : ℚ) : K) + (b : K) * g := by
    have : ((β₁ : K) + (β₂ : K) * g) ^ 2 =
        ((β₁ ^ 2 + (m : ℚ) * β₂ ^ 2 : ℚ) : K) + ((2 * β₁ * β₂ : ℚ) : K) * g := by
      dsimp only [g]; push_cast; linear_combination ((β₂ : K) ^ 2) * ratSqrtGen_sq m
    rw [← this, ← hβ_K, hβ_sq_K]; push_cast; ring
  obtain ⟨hα_rat, hα_surd⟩ := hdecomp_eq hα_decomp
  obtain ⟨hβ_rat, hβ_surd⟩ := hdecomp_eq hβ_decomp
  have hα₁_ne : α₁ ≠ 0 := fun h0 ↦ hb_ne (by linarith only [h0 ▸ hα_surd])
  have hβ₁_ne : β₁ ≠ 0 := fun h0 ↦ hb_ne (by linarith only [h0 ▸ hβ_surd])
  have hα₂_eq : α₂ = b / (2 * α₁) := by
    rw [eq_div_iff (mul_ne_zero two_ne_zero hα₁_ne)]; linarith only [hα_surd]
  have hβ₂_eq : β₂ = b / (2 * β₁) := by
    rw [eq_div_iff (mul_ne_zero two_ne_zero hβ₁_ne)]; linarith only [hβ_surd]
  have hα_rad : (2 * α₁ ^ 2 - (a + ((r : ℚ) + s) * n)) ^ 2 =
      (a + ((r : ℚ) + s) * n) ^ 2 - (m : ℚ) * b ^ 2 := by
    have hα₂_sq : α₂ ^ 2 = b ^ 2 / (4 * α₁ ^ 2) := by
      rw [hα₂_eq, div_pow, mul_pow]; norm_num
    have h1 : α₁ ^ 2 + (m : ℚ) * (b ^ 2 / (4 * α₁ ^ 2)) = a + ((r : ℚ) + s) * n := by
      rw [← hα₂_sq]; exact hα_rat
    field_simp [pow_ne_zero 2 hα₁_ne] at h1; linarith only [h1]
  have hβ_rad : (2 * β₁ ^ 2 - (a - ((r : ℚ) - s) * n)) ^ 2 =
      (a - ((r : ℚ) - s) * n) ^ 2 - (m : ℚ) * b ^ 2 := by
    have hβ₂_sq : β₂ ^ 2 = b ^ 2 / (4 * β₁ ^ 2) := by
      rw [hβ₂_eq, div_pow, mul_pow]; norm_num
    have h1 : β₁ ^ 2 + (m : ℚ) * (b ^ 2 / (4 * β₁ ^ 2)) = a - ((r : ℚ) - s) * n := by
      rw [← hβ₂_sq]; exact hβ_rat
    field_simp [pow_ne_zero 2 hβ₁_ne] at h1; linarith only [h1]
  exact ⟨ha_pos, hb_ne, U, V, W, hU_pos, hUV_le, hT_ok, hW_not, hW_surd, hW2_eq,
    u₁, u₂, v₁, v₂, w₁, w₂, hu, hv, hw, hw₁_ne, hw₂_eq, hw_rad,
    hα₁_ne, hα₂_eq, hα_rad, hβ₁_ne, hβ₂_eq, hβ_rad⟩

lemma xCoord_not_mem_rat_iff_galois_two_nsmul_ne_zero
    {r s : ℤ} {n m : ℕ}
    (hm : 1 < m) (hmsq : Squarefree m)
    {σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m}
    (hσ : Subgroup.zpowers σ = ⊤)
    (P : ((thetaCongruentCurve r s n).baseChange (Real.ratSqrtSubfield m)).toAffine.Point) :
    (2 • P ≠ 0 ∧ (2 • P).xCoord ∉ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m))) ↔
      2 • (P + galoisPointEquiv (thetaCongruentCurve r s n) σ P) ≠ 0 ∧
        2 • (P - galoisPointEquiv (thetaCongruentCurve r s n) σ P) ≠ 0 := by
  have hd := not_isSquare_of_one_lt_of_squarefree hm hmsq
  have hσ_eq := eq_ratSqrtConjAlgEquiv_of_zpowers_eq_top hd hσ
  let E := thetaCongruentCurve r s n
  let σP := galoisPointEquiv E σ
  have hadd : 2 • (P + σP P) = 2 • P + σP (2 • P) := by
    rw [smul_add, galoisPointEquiv_two_nsmul]
  have hsub : 2 • (P - σP P) = 2 • P - σP (2 • P) := by
    rw [smul_sub, galoisPointEquiv_two_nsmul]
  have hσ_2P_ne0 : 2 • P ≠ 0 → σP (2 • P) ≠ 0 := fun h h0 ↦
    h (σP.injective (h0.trans (map_zero σP).symm))
  constructor
  · rintro ⟨h2P_ne, hx_not⟩
    refine ⟨fun h0 ↦ hx_not ?_, fun h0 ↦ hx_not ?_⟩
    · have hneg : σP (2 • P) = -(2 • P) := eq_neg_of_add_eq_zero_right (hadd.symm.trans h0)
      have hx : σ (2 • P).xCoord = (2 • P).xCoord := by
        rw [← xCoord_galoisPointEquiv, hneg, Point.xCoord_neg]
      rw [hσ_eq, ratSqrtConjAlgEquiv_eq_self_iff hd] at hx
      exact hx
    · have heq : σP (2 • P) = 2 • P := (sub_eq_zero.mp (hsub.symm.trans h0)).symm
      have hx : σ (2 • P).xCoord = (2 • P).xCoord := by
        rw [← xCoord_galoisPointEquiv, heq]
      rw [hσ_eq, ratSqrtConjAlgEquiv_eq_self_iff hd] at hx
      exact hx
  · rintro ⟨hplus, hminus⟩
    have h2P_ne : 2 • P ≠ 0 := fun h0 ↦ hplus (by rw [hadd, h0, map_zero, add_zero])
    refine ⟨h2P_ne, fun hx ↦ ?_⟩
    have hfix : σ (2 • P).xCoord = (2 • P).xCoord := by
      rw [hσ_eq, ratSqrtConjAlgEquiv_eq_self_iff hd]; exact hx
    have hxc : (σP (2 • P)).xCoord = (2 • P).xCoord := by rw [xCoord_galoisPointEquiv, hfix]
    rcases Point.eq_or_eq_neg_of_xCoord_eq (hσ_2P_ne0 h2P_ne) h2P_ne hxc with heq | hneg
    · exact hminus (by rw [hsub, heq, sub_self])
    · exact hplus (by rw [hadd, hneg, add_neg_cancel])

/-- **Universal Galois characterization of Theorem 1.4 (`\label{th3}`)(1) without `V < W`**:
for any rational-cosine pair `(r, s)`, `0 < n`, and squarefree `m > 1` with `σ` generating
`Gal(ℚ(√m)/ℚ)`, there exists a `(ℚ(√m), θ, n)`-triangle `(U, V, W)` with `0 < U ≤ V`,
`W ∉ ℚ`, and `W √m ∉ ℚ` if and only if there exists `P ∈ E_{n,θ}(ℚ(√m))` such that both
`2 • (P + σ(P)) ≠ 0` and `2 • (P - σ(P)) ≠ 0`. -/
theorem exists_triangle_not_mem_rat_iff_galois_two_nsmul_ne_zero
    {r s : ℤ} {n m : ℕ} (hrs : IsRationalCosinePair r s) (hn : 0 < n)
    (hm : 1 < m) (hmsq : Squarefree m)
    {σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m}
    (hσ : Subgroup.zpowers σ = ⊤) :
    (∃ U V W : Real.ratSqrtSubfield m,
      0 < U ∧ U ≤ V ∧ IsThetaTriangle r s n U V W ∧
        W ∉ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) ∧
        W * ratSqrtGen m ∉ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m))) ↔
      ∃ P : ((thetaCongruentCurve r s n).baseChange (Real.ratSqrtSubfield m)).toAffine.Point,
        2 • (P + galoisPointEquiv (thetaCongruentCurve r s n) σ P) ≠ 0 ∧
        2 • (P - galoisPointEquiv (thetaCongruentCurve r s n) σ P) ≠ 0 := by
  constructor
  · rintro ⟨U, V, W, _, hUV, hT, hW_rat, hW_surd⟩
    let P := thetaTriangleLift hrs hT
    refine ⟨P, (xCoord_not_mem_rat_iff_galois_two_nsmul_ne_zero hm hmsq hσ P).mp
      ⟨two_nsmul_thetaTriangleLift_ne_zero_ratSqrt hrs hT, ?_⟩⟩
    rw [xCoord_two_nsmul_thetaTriangleLift_ratSqrt]
    rintro ⟨q, hq⟩
    have hW2 : W ^ 2 ∈ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) := by
      refine ⟨4 * q, ?_⟩
      rw [map_mul, map_ofNat, hq]; ring
    rcases mem_range_or_mul_ratSqrtGen_mem_range_of_sq_mem_range
        (not_isSquare_of_one_lt_of_squarefree hm hmsq) hW2 with hW1 | hW2'
    · exact hW_rat hW1
    · exact hW_surd hW2'
  · rintro ⟨P, hplus, hminus⟩
    obtain ⟨h2P_ne, hx_not⟩ :=
      (xCoord_not_mem_rat_iff_galois_two_nsmul_ne_zero hm hmsq hσ P).mpr ⟨hplus, hminus⟩
    obtain ⟨_, _, W, hUV_le, hT, h2Px⟩ :=
      exists_add_twoTorsion_thetaTriangle_ratSqrt hrs hn h2P_ne
    have hW2_not : W ^ 2 ∉ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) := by
      intro hmem
      apply hx_not
      obtain ⟨q, hq⟩ := hmem
      refine ⟨q / 4, ?_⟩
      rw [map_div₀, map_ofNat, h2Px, hq]
    obtain ⟨hW_rat, hW_surd⟩ := not_mem_rat_and_mul_ratSqrtGen_of_sq_not_mem_rat hm hW2_not
    exact ⟨_, _, W, (isThetaTriangle_iff.mp hT).1, hUV_le, hT, hW_rat, hW_surd⟩

/-- **Sufficient condition for Theorem 1.4 (`\label{th3}`)(1) without `V < W`**: if `E_{n,θ}(ℚ)`
contains a point `P₁` with `4 • P₁ ≠ 0` and `m * n` is `θ`-congruent over `ℚ` (with `gcd(m, n) = 1`
and `m * n ∉ {2, 3, 6}`), then there exists a `(ℚ(√m), θ, n)`-triangle `(U, V, W)` with
`0 < U ≤ V`, `W ∉ ℚ`, and `W √m ∉ ℚ`. -/
theorem exists_triangle_not_mem_rat_of_four_nsmul_ne_zero
    {r s : ℤ} {n m : ℕ} (hrs : IsRationalCosinePair r s) (hn : 0 < n) (hnsq : Squarefree n)
    (hm : 1 < m) (hmsq : Squarefree m) (hcop : Nat.Coprime m n)
    (hmn : m * n ∉ ({2, 3, 6} : Finset ℕ))
    (h4 : ∃ P₁ : (thetaCongruentCurve r s n).toAffine.Point, 4 • P₁ ≠ 0)
    (hmn_cong : IsThetaCongruentOver ℚ r s (m * n)) :
    ∃ U V W : Real.ratSqrtSubfield m,
      0 < U ∧ U ≤ V ∧ IsThetaTriangle r s n U V W ∧
        W ∉ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) ∧
        W * ratSqrtGen m ∉ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) := by
  have hd := not_isSquare_of_one_lt_of_squarefree hm hmsq
  let σ := ratSqrtConjAlgEquiv hd
  have hσ := zpowers_ratSqrtConjAlgEquiv_eq_top hd
  have hσ_ne := ratSqrtConjAlgEquiv_ne_refl hd
  have hmn_pos : 0 < m * n := Nat.mul_pos (Nat.zero_lt_of_lt hm) hn
  have hmn_sq : Squarefree (m * n) := Nat.squarefree_mul_iff.mpr ⟨hcop, hmsq, hnsq⟩
  have hmn_not : m * n ∉ ({1, 2, 3, 6} : Finset ℕ) := by
    have hgt : 1 < m * n := by nlinarith
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmn ⊢
    omega
  have hrk_mn : 0 < Module.finrank ℤ (thetaCongruentCurve r s (m * n)).toAffine.Point :=
    (isThetaCongruentOver_rat_iff_pos_finrank hrs hmn_pos hmn_sq hmn_not).mp hmn_cong
  obtain ⟨P₂_mn, hP₂_inf⟩ := exists_not_isOfFinAddOrder_of_pos_finrank hrk_mn
  let eTwist := shortQuadTwistThetaPointAddEquiv r s n m
  let eAnti := antiFixedPointAddEquiv (thetaCongruentCurve r s n) hm hmsq hσ_ne
  let P₂_anti := eAnti.symm (eTwist.symm P₂_mn)
  let P₂ := P₂_anti.1
  have hσP₂ : galoisPointEquiv (thetaCongruentCurve r s n) σ P₂ = -P₂ := P₂_anti.2
  have hP₂_inf : ¬ IsOfFinAddOrder P₂ := by
    intro htor
    apply hP₂_inf
    obtain ⟨k, hk0, hkP⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp htor
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨k, hk0, ?_⟩
    have hanti : k • P₂_anti = 0 := Subtype.ext hkP
    have h := congrArg (fun x ↦ eTwist (eAnti x)) hanti
    simpa [P₂_anti] using h
  obtain ⟨P₁, h4P₁⟩ := h4
  let P₁K := ratToQuadPointHom (thetaCongruentCurve r s n) m P₁
  have hσP₁K : galoisPointEquiv (thetaCongruentCurve r s n) σ P₁K = P₁K :=
    galoisPointEquiv_ratToQuadPointHom _ _ _
  refine (exists_triangle_not_mem_rat_iff_galois_two_nsmul_ne_zero hrs hn hm hmsq hσ).mpr
    ⟨P₁K + P₂, ?_, ?_⟩
  · have hsum : P₁K + P₂ + galoisPointEquiv (thetaCongruentCurve r s n) σ (P₁K + P₂) =
        2 • P₁K := by
      rw [map_add, hσP₁K, hσP₂, two_nsmul]; abel
    rw [hsum, ← mul_nsmul', show 2 * 2 = 4 by rfl, ← map_nsmul]
    intro h0
    exact h4P₁ (ratToQuadPointHom_injective _ m (h0.trans (map_zero _).symm))
  · have hdiff : P₁K + P₂ - galoisPointEquiv (thetaCongruentCurve r s n) σ (P₁K + P₂) =
        2 • P₂ := by
      rw [map_add, hσP₁K, hσP₂, two_nsmul]; abel
    rw [hdiff, ← mul_nsmul']
    intro h0
    exact hP₂_inf (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨4, by decide, h0⟩)

/-- **Obtuse/right-angle corollary of `exists_triangle_not_mem_rat_of_four_nsmul_ne_zero`**:
when `s ≤ 0` (`θ ≥ π / 2`), the strict inequality `V < W` holds automatically. -/
theorem exists_lt_triangle_not_mem_rat_of_four_nsmul_ne_zero_of_s_nonpos
    {r s : ℤ} {n m : ℕ} (hrs : IsRationalCosinePair r s) (hs : s ≤ 0)
    (hn : 0 < n) (hnsq : Squarefree n) (hm : 1 < m) (hmsq : Squarefree m)
    (hcop : Nat.Coprime m n) (hmn : m * n ∉ ({2, 3, 6} : Finset ℕ))
    (h4 : ∃ P₁ : (thetaCongruentCurve r s n).toAffine.Point, 4 • P₁ ≠ 0)
    (hmn_cong : IsThetaCongruentOver ℚ r s (m * n)) :
    ∃ U V W : Real.ratSqrtSubfield m,
      0 < U ∧ U ≤ V ∧ V < W ∧ IsThetaTriangle r s n U V W ∧
        W ∉ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) ∧
        W * ratSqrtGen m ∉ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) := by
  obtain ⟨U, V, W, hU, hUV, hT, hW1, hW2⟩ :=
    exists_triangle_not_mem_rat_of_four_nsmul_ne_zero hrs hn hnsq hm hmsq hcop hmn h4 hmn_cong
  exact ⟨U, V, W, hU, hUV, hT.lt_of_s_nonpos hrs hs, hT, hW1, hW2⟩

/-- **Theorem 1.4 (`\label{th3}`) repaired for squarefree `n ∉ {1, 2}` (without `V < W`)**:
for any rational-cosine pair `(r, s)`, squarefree `n ∉ {1, 2}`, and squarefree `m > 1` with
`gcd(m, n) = 1` and `m * n ∉ {2, 3, 6}`, there exists a `(ℚ(√m), θ, n)`-triangle `(U, V, W)` with
`0 < U ≤ V`, `W ∉ ℚ`, and `W √m ∉ ℚ` if and only if both `n` and `m * n` are `θ`-congruent
over `ℚ`. -/
theorem exists_triangle_not_mem_rat_iff_of_not_mem_one_two
    {r s : ℤ} {n m : ℕ} (hrs : IsRationalCosinePair r s) (hn : 0 < n) (hnsq : Squarefree n)
    (hn_not : n ∉ ({1, 2} : Finset ℕ)) (hm : 1 < m) (hmsq : Squarefree m)
    (hcop : Nat.Coprime m n) (hmn : m * n ∉ ({2, 3, 6} : Finset ℕ)) :
    (∃ U V W : Real.ratSqrtSubfield m,
      0 < U ∧ U ≤ V ∧ IsThetaTriangle r s n U V W ∧
        W ∉ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) ∧
        W * ratSqrtGen m ∉ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m))) ↔
      IsThetaCongruentOver ℚ r s n ∧ IsThetaCongruentOver ℚ r s (m * n) := by
  constructor
  · rintro ⟨U, V, W, _, hUV, hT, hW1, hW2⟩
    exact both_isThetaCongruentOver_rat_of_exists_triangle_not_mem_rat hrs hm hmsq
      ⟨U, V, W, hUV, hT, hW1, hW2⟩
  · rintro ⟨hn_cong, hmn_cong⟩
    obtain ⟨P₁, h2P₁⟩ := (isThetaCongruentOver_rat_iff_exists_two_nsmul_ne_zero hrs hn).mp hn_cong
    have h4P₁ : 4 • P₁ ≠ 0 := by
      intro h40
      have hord4 : addOrderOf P₁ = 4 := (addOrderOf_eq_iff (by decide)).mpr ⟨h40, fun k hk hk0 ↦ by
        interval_cases k
        · exact fun h1 ↦ h2P₁ (by rw [one_nsmul] at h1; rw [h1, nsmul_zero])
        · exact h2P₁
        · intro h3
          have hP0 : P₁ = 0 := by
            calc P₁ = 3 • P₁ + P₁ := by rw [h3, zero_add]
              _ = 4 • P₁ := by rw [show (4 : ℕ) = 3 + 1 by rfl, add_nsmul, one_nsmul]
              _ = 0 := h40
          exact h2P₁ (by rw [hP0, nsmul_zero])⟩
      rcases (exists_addOrderOf_eq_four_thetaCongruentCurve_iff hrs hn hnsq).mp ⟨P₁, hord4⟩
        with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact hn_not (by decide)
    exact exists_triangle_not_mem_rat_of_four_nsmul_ne_zero hrs hn hnsq hm hmsq hcop hmn
      ⟨P₁, h4P₁⟩ hmn_cong

/-- **Theorem 1.4 (`\label{th3}`) repaired with `0 < U ≤ V < W` for `s ≤ 0` and `n ∉ {1, 2}`**:
for obtuse or right angles (`s ≤ 0`) and squarefree `n ∉ {1, 2}`, the verbatim equivalence holds
with strict `0 < U ≤ V < W`. -/
theorem exists_lt_triangle_not_mem_rat_iff_of_s_nonpos_of_not_mem_one_two
    {r s : ℤ} {n m : ℕ} (hrs : IsRationalCosinePair r s) (hs : s ≤ 0)
    (hn : 0 < n) (hnsq : Squarefree n) (hn_not : n ∉ ({1, 2} : Finset ℕ))
    (hm : 1 < m) (hmsq : Squarefree m) (hcop : Nat.Coprime m n)
    (hmn : m * n ∉ ({2, 3, 6} : Finset ℕ)) :
    (∃ U V W : Real.ratSqrtSubfield m,
      0 < U ∧ U ≤ V ∧ V < W ∧ IsThetaTriangle r s n U V W ∧
        W ∉ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) ∧
        W * ratSqrtGen m ∉ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m))) ↔
      IsThetaCongruentOver ℚ r s n ∧ IsThetaCongruentOver ℚ r s (m * n) := by
  constructor
  · exact th3_forward hrs hm hmsq
  · intro h
    obtain ⟨U, V, W, hU, hUV, hT, hW1, hW2⟩ :=
      (exists_triangle_not_mem_rat_iff_of_not_mem_one_two hrs hn hnsq hn_not hm hmsq hcop hmn).mpr h
    exact ⟨U, V, W, hU, hUV, hT.lt_of_s_nonpos hrs hs, hT, hW1, hW2⟩

/-- Joint intended-domain inhabitation witness for Theorem 1.4 (`\label{th3}`) repairs and explicit
addition formulas at `(r, s, n, m) = (2, -1, 19, 6)` (Example 4.4, proved under standard Lean
axioms). -/
theorem nonvacuity_th3_repairs :
    ∃ (r s : ℤ) (n m : ℕ),
      IsRationalCosinePair r s ∧ s ≤ 0 ∧ 0 < n ∧ Squarefree n ∧ n ∉ ({1, 2} : Finset ℕ) ∧
        1 < m ∧ Squarefree m ∧ Nat.Coprime m n ∧ m * n ∉ ({2, 3, 6} : Finset ℕ) ∧
        IsThetaCongruentOver ℚ r s n ∧ IsThetaCongruentOver ℚ r s (m * n) ∧
        ∃ U V W : Real.ratSqrtSubfield m,
          0 < U ∧ U ≤ V ∧ V < W ∧ IsThetaTriangle r s n U V W ∧
            W ∉ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) ∧
            W * ratSqrtGen m ∉ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) := by
  have hrs := isRationalCosinePair_two_neg_one
  have hsq6 : Squarefree (6 : ℕ) := Nat.squarefree_mul_iff.mpr
    ⟨by decide, Nat.prime_two.squarefree, (by decide : Nat.Prime 3).squarefree⟩
  have hsq19 : Squarefree (19 : ℕ) := (by decide : Nat.Prime 19).squarefree
  have hT := isThetaTriangle_combined_example44
  exact ⟨2, -1, 19, 6, hrs, by decide, by decide, hsq19, by decide, by decide, hsq6,
    by decide, by decide, isThetaTriangle_rat_example44_nineteen.2.2.2.2,
    isThetaTriangle_rat_example44_one_hundred_fourteen.2.2.2.2,
    _, _, _, hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2.1⟩

end Theorem1_4

end Papers.arxiv_1412_3258

end
