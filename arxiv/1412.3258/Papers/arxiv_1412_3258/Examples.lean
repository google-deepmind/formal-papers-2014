module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali S. Janfada and Sajad Salami,
"On $\theta$-congruent numbers on real quadratic number fields", arXiv:1412.3258 (v1),
https://arxiv.org/abs/1412.3258. Original paper copyright (c) 2014 the author(s), licensed
under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import Papers.arxiv_1412_3258.TriangleClassification

import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.BaseChange

/-!
# Concrete Quadratic $\theta$-Triangles and Elliptic Curve Point Computations (`θ = π/3, 2π/3`)

This module formalizes all four concrete quadratic $\theta$-congruent number examples over
`Real.ratSqrtSubfield m` (`m = 13, 5, 6`) for `θ = π / 3` (`(r, s) = (2, 1)`) and `θ = 2π / 3`
(`(r, s) = (2, -1)`) from Section 4 of `arXiv:1412.3258v1`, connecting each example to
`IsRationalCosinePair`, `IsThetaTriangle`,
`IsThetaTriangleType1`–`IsThetaTriangleType4`,
`IsThetaCongruentOver`, `thetaTriangleToDoublePoint`, and
`doublePointToThetaTriangle`:

1. **Case I (`θ = π / 3`, `(r, s) = (2, 1)`)**: `isRationalCosinePair_two_one`,
   `arccos_half_eq_pi_div_three`; nonsingular points `P₁ = (-9, -216)` and `P₂ = (75, -720)` on
   `E_{39,π/3}(ℚ)`, `2 • P₁ = (1849 / 16, -91805 / 64)`, `(13 / 2, 24, 43 / 2)` over `ℚ`, conic
   parametrizations, and Types 1–4 for `(ℚ(√13), π / 3, 3)`; plus rational, `√5`-scaled, and
   `-(Q₁ + Q₂)`-combined `(ℚ(√5), π / 3, 11)`-triangles (`W ∉ ℚ`, `W √5 ∉ ℚ`, universal `W ≤ V`).
2. **Case II (`θ = 2π / 3`, `(r, s) = (2, -1)`)**: `isRationalCosinePair_two_neg_one`,
   `arccos_neg_half_eq_two_pi_div_three`; Types 1–4 for `(ℚ(√13), 2π / 3, 17)` with `0 < U ≤ V < W`;
   plus rational, `√6`-scaled, and `(Q₁ + Q₂)`-combined `(ℚ(√6), 2π / 3, 19)`-triangles with
   `0 < U ≤ V < W`, `W ∉ ℚ`, and `W √6 ∉ ℚ`.

## Main declarations

* `isRationalCosinePair_two_one`, `arccos_half_eq_pi_div_three`,
  `isRationalCosinePair_two_neg_one`,
  `arccos_neg_half_eq_two_pi_div_three`.
* `nonsingular_example41_gen1`, `nonsingular_example41_gen2`, `two_nsmul_example41_gen1`,
  `not_equation_example41_printed_double`, `isThetaTriangle_rat_example41_thirty_nine`,
  `isThetaTriangleType1_example41`, `isThetaTriangleType2_example41`, `example41_type3_conic_param`,
  `isThetaTriangleType3_example41`, `example41_type4_conic_param`, `isThetaTriangleType4_example41`,
  `not_equation_example41_type1_printed_point`, `not_equation_example41_type3_printed_point`,
  `not_equation_example41_type4_printed_point`.
* `isThetaTriangle_rat_example42_eleven`, `isThetaTriangle_rat_example42_fifty_five`,
  `isThetaTriangle_scaled_example42`, `not_isThetaTriangle_example42_printed`,
  `isThetaTriangle_combined_example42`, `le_and_not_lt_of_isThetaTriangle_example42`.
* `isThetaTriangleType1_example43`, `isThetaTriangleType2_example43`,
  `isThetaTriangleType3_example43`, `isThetaTriangleType4_example43`,
  `not_equation_example43_type1_printed_point`, `not_equation_example43_type2_printed_point`.
* `isThetaTriangle_rat_example44_nineteen`, `not_isThetaTriangle_rat_example44_printed_six`,
  `isThetaTriangle_rat_example44_one_hundred_fourteen`, `isThetaTriangle_scaled_example44`,
  `not_isThetaTriangle_example44_printed`, `isThetaTriangle_combined_example44`.

## Source correspondence

`main.tex` (`arXiv:1412.3258v1`, Section 4, lines 529–660):
Case I & `\label{ex1}` (lines 548–599), `\label{ex2}` (lines 601–618), Case II & Example 4.3
(lines 620–641), and Example 4.4 (lines 643–660).

## Formalization notes

* **Curve-point slips (`arXiv:1412.3258v1`, Section 4)**: `2P₁` in `\label{ex1}` Type 1 is
  `(1849 / 16, -91805 / 64)` rather than `(1894 / 16, -91805 / 64)` (giving
  `(1849 / 208, 91805√13 / 10816)` on `n = 3`); `\label{ex1}` Types 3 and 4 map to
  `(1600 / 9, 18040√13 / 27)` and `(24964 / 2601, 1262578√13 / 132651)`; and Example 4.3 Types 1
  and 2 map to `(47089 / 208, 9325575√13 / 10816)` and `(4693 / 4, 87837√13 / 8)`.
* **Combined triangles and `V < W` at `θ = π / 3`**: the printed combined triples in `\label{ex2}`
  (`W < 0`) and Example 4.4 (`V < 0, W < 0`, plus `(ℚ, 2π / 3, 6)` for `n = 19` on line 646) are
  replaced by the exact `ψ`-evaluations of `-(Q₁ + Q₂)` and `Q₁ + Q₂`; moreover, every ordered
  `(ℚ(√5), π / 3, 11)`-triangle satisfies `W ≤ V` (`le_and_not_lt_of_isThetaTriangle_example42`),
  refuting strict `V < W` in `\label{th3}`(1).
-/

public section

namespace Papers.arxiv_1412_3258

open WeierstrassCurve

open WeierstrassCurve.Affine

section ExampleHelpers

private lemma lt_of_sq_lt_sq_nonneg {F : Type*} [CommRing F] [LinearOrder F] [IsStrictOrderedRing F]
    {a b : F} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 < b ^ 2) : a < b := by
  nlinarith

private lemma not_isSquare_thirteen : ¬ IsSquare (13 : ℕ) :=
  not_isSquare_of_one_lt_of_squarefree (by decide) (by decide : Nat.Prime 13).squarefree

private lemma not_isSquare_five : ¬ IsSquare (5 : ℕ) :=
  not_isSquare_of_one_lt_of_squarefree (by decide) (by decide : Nat.Prime 5).squarefree

private lemma not_isSquare_six : ¬ IsSquare (6 : ℕ) :=
  not_isSquare_of_one_lt_of_squarefree (by decide)
    (Nat.squarefree_mul_iff.mpr ⟨by decide, (by decide : Nat.Prime 2).squarefree,
      (by decide : Nat.Prime 3).squarefree⟩)

private lemma ratSqrtGen_cubed (m : ℕ) :
    (ratSqrtGen m) ^ 3 = (m : Real.ratSqrtSubfield m) * ratSqrtGen m := by
  rw [pow_succ', ratSqrtGen_sq, mul_comm]

private lemma mem_range_rat {m : ℕ} (q : ℚ) {x : Real.ratSqrtSubfield m}
    (h : (q : Real.ratSqrtSubfield m) = x) :
    x ∈ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) :=
  ⟨q, by simpa using h⟩

private lemma div_notMem_range_rat {m : ℕ} (hm : 0 < m) (hd : ¬ IsSquare m)
    {a b d : ℚ} (hb : b ≠ 0) (hd_ne : d ≠ 0) :
    (((a : Real.ratSqrtSubfield m) + (b : Real.ratSqrtSubfield m) * ratSqrtGen m) / d) ∉
      Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) := by
  intro h
  have heq := (ratSqrtConjAlgEquiv_eq_self_iff hd _).mpr h
  simp only [map_div₀, map_add, map_mul, map_ratCast, ratSqrtConjAlgEquiv_ratSqrtGen] at heq
  have h0 : 2 * (b : Real.ratSqrtSubfield m) * ratSqrtGen m = 0 := by
    have := (div_left_inj₀ (Rat.cast_ne_zero.mpr hd_ne)).mp heq
    linarith
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Rat.cast_ne_zero.mpr hb))
    (ratSqrtGen_ne_zero hm) h0

private lemma div_mul_ratSqrtGen_notMem_range_rat {m : ℕ} (hd : ¬ IsSquare m)
    {a b d : ℚ} (ha : a ≠ 0) (hd_ne : d ≠ 0) :
    (((a : Real.ratSqrtSubfield m) + (b : Real.ratSqrtSubfield m) * ratSqrtGen m) / d) *
      ratSqrtGen m ∉ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) := by
  intro h
  have heq := (ratSqrtConjAlgEquiv_eq_neg_iff hd _).mpr h
  simp only [map_div₀, map_add, map_mul, map_ratCast, ratSqrtConjAlgEquiv_ratSqrtGen] at heq
  have h0 : 2 * (a : Real.ratSqrtSubfield m) = 0 := by
    have := (div_left_inj₀ (Rat.cast_ne_zero.mpr hd_ne)).mp (heq.trans (neg_div _ _).symm)
    linarith
  exact mul_ne_zero two_ne_zero (Rat.cast_ne_zero.mpr ha) h0

private lemma isThetaTriangleType1_of_rat_mul {m : ℕ} {q₁ q₂ q₃ : ℚ}
    {U V W : Real.ratSqrtSubfield m}
    (hU : (q₁ : Real.ratSqrtSubfield m) = U * ratSqrtGen m)
    (hV : (q₂ : Real.ratSqrtSubfield m) = V * ratSqrtGen m)
    (hW : (q₃ : Real.ratSqrtSubfield m) = W * ratSqrtGen m) :
    IsThetaTriangleType1 m U V W :=
  isThetaTriangleType1_iff.mpr ⟨mem_range_rat q₁ hU, mem_range_rat q₂ hV, mem_range_rat q₃ hW⟩

private lemma isThetaTriangleType3_of_div {m : ℕ} (hm : 0 < m) (hd : ¬ IsSquare m)
    {a b d w : ℚ} (hb : b ≠ 0) (hd_ne : d ≠ 0) :
    IsThetaTriangleType3 m (ratSqrtConjAlgEquiv hd)
      (((a : Real.ratSqrtSubfield m) - (b : Real.ratSqrtSubfield m) * ratSqrtGen m) / d)
      (((a : Real.ratSqrtSubfield m) + (b : Real.ratSqrtSubfield m) * ratSqrtGen m) / d)
      (w : Real.ratSqrtSubfield m) := by
  rw [isThetaTriangleType3_iff]
  refine ⟨by simpa [sub_eq_add_neg] using div_notMem_range_rat hm hd (neg_ne_zero.mpr hb) hd_ne,
    div_notMem_range_rat hm hd hb hd_ne, ?_, mem_range_rat w rfl⟩
  simp only [map_div₀, map_sub, map_mul, map_ratCast, ratSqrtConjAlgEquiv_ratSqrtGen]
  ring

private lemma isThetaTriangleType4_of_div {m : ℕ} (hm : 0 < m) (hd : ¬ IsSquare m)
    {a b d w : ℚ} (hb : b ≠ 0) (hd_ne : d ≠ 0) :
    IsThetaTriangleType4 m (ratSqrtConjAlgEquiv hd)
      ((-(a : Real.ratSqrtSubfield m) + (b : Real.ratSqrtSubfield m) * ratSqrtGen m) / d)
      (((a : Real.ratSqrtSubfield m) + (b : Real.ratSqrtSubfield m) * ratSqrtGen m) / d)
      (w : Real.ratSqrtSubfield m) := by
  rw [isThetaTriangleType4_iff]
  refine ⟨by simpa using div_notMem_range_rat hm hd (a := -a) hb hd_ne,
    div_notMem_range_rat hm hd hb hd_ne, ?_, mem_range_rat w rfl⟩
  simp only [map_div₀, map_add, map_neg, map_mul, map_ratCast, ratSqrtConjAlgEquiv_ratSqrtGen]
  ring

private lemma not_equation_baseChange_of_surd {m : ℕ} {r s : ℤ} {n : ℕ} {x c : ℚ}
    (hne : c ^ 2 * (m : ℚ) ≠ x * (x + (r + s) * n) * (x - (r - s) * n)) :
    ¬ ((thetaCongruentCurve r s n).baseChange (Real.ratSqrtSubfield m)).toAffine.Equation
      (x : Real.ratSqrtSubfield m) ((c : Real.ratSqrtSubfield m) * ratSqrtGen m) := by
  rw [equation_baseChange_thetaCongruentCurve_iff]
  intro h
  have hsq : ((c : Real.ratSqrtSubfield m) * ratSqrtGen m) ^ 2 =
      ((c ^ 2 * (m : ℚ) : ℚ) : Real.ratSqrtSubfield m) := by
    rw [mul_pow, ratSqrtGen_sq]; push_cast; ring
  rw [hsq] at h
  exact hne (by exact_mod_cast h)

private lemma thetaTriangle_doublePoint_roundtrip
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {r s : ℤ} {n : ℕ} {U V W u v : F}
    (hrs : IsRationalCosinePair r s) (hn : 0 < n)
    (hUV : U ≤ V) (hT : IsThetaTriangle r s n U V W)
    (hu : W ^ 2 / 4 = u) (hv : W * (V ^ 2 - U ^ 2) / 8 = v) :
    let Q := thetaTriangleToDoublePoint F hrs ⟨(U, V, W), hUV, hT⟩
    Q.1.xCoord = u ∧ Q.1.yCoord = v ∧
      (doublePointToThetaTriangle F hrs hn Q).1 = (U, V, W) := by
  obtain ⟨hU, hV, hW, hUV_raw, hW2⟩ := isThetaTriangle_iff.mp hT
  have hr_ne : (r : F) ≠ 0 := (Int.cast_pos.mpr hrs.r_pos).ne'
  have hUV_eq : U * V = 2 * (r : F) * (n : F) := by simpa using hUV_raw
  have hW2_eq : W ^ 2 = U ^ 2 + V ^ 2 - 4 * (s : F) * (n : F) := by
    rw [hW2, hUV_eq]; field_simp [hr_ne]; ring
  dsimp only
  set Q := thetaTriangleToDoublePoint F hrs ⟨(U, V, W), hUV, hT⟩
  have hQx : Q.1.xCoord = W ^ 2 / 4 := by
    rw [thetaTriangleToDoublePoint_def, xCoord_two_nsmul_thetaTriangleLift]
  have hQy : Q.1.yCoord = W * (V ^ 2 - U ^ 2) / 8 := by
    rw [thetaTriangleToDoublePoint_def, yCoord_two_nsmul_thetaTriangleLift]
  refine ⟨hQx.trans hu, hQy.trans hv, ?_⟩
  rw [doublePointToThetaTriangle_eq_of_sq hrs hn Q
    (a := (U + V) / 2) (b := (V - U) / 2) (c := W / 2)
    (div_nonneg (add_nonneg hU.le hV.le) zero_le_two)
    (div_nonneg (sub_nonneg.mpr hUV) zero_le_two)
    (div_nonneg hW.le zero_le_two)
    (by rw [hQx]; linear_combination -hW2_eq / 4 + hUV_eq / 2)
    (by rw [hQx]; linear_combination -hW2_eq / 4 - hUV_eq / 2)
    (by rw [hQx]; ring)]
  ext <;> ring

private lemma add_coords_thetaTriangleToDoublePoint
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [DecidableEq F]
    {r s : ℤ} {n : ℕ} (hrs : IsRationalCosinePair r s)
    (T₁ T₂ : {T : F × F × F // T.1 ≤ T.2.1 ∧ IsThetaTriangle r s n T.1 T.2.1 T.2.2})
    (hx : T₁.1.2.2 ^ 2 / 4 ≠ T₂.1.2.2 ^ 2 / 4)
    {ℓ x₃ y₃ : F}
    (hℓ : ℓ * (T₁.1.2.2 ^ 2 / 4 - T₂.1.2.2 ^ 2 / 4) =
      T₁.1.2.2 * (T₁.1.2.1 ^ 2 - T₁.1.1 ^ 2) / 8 - T₂.1.2.2 * (T₂.1.2.1 ^ 2 - T₂.1.1 ^ 2) / 8)
    (hx₃ : ℓ ^ 2 - 2 * (s : F) * (n : F) - T₁.1.2.2 ^ 2 / 4 - T₂.1.2.2 ^ 2 / 4 = x₃)
    (hy₃ : -(ℓ * (x₃ - T₁.1.2.2 ^ 2 / 4) + T₁.1.2.2 * (T₁.1.2.1 ^ 2 - T₁.1.1 ^ 2) / 8) = y₃) :
    let Q₁ := (thetaTriangleToDoublePoint F hrs T₁).1
    let Q₂ := (thetaTriangleToDoublePoint F hrs T₂).1
    Q₁ + Q₂ ≠ 0 ∧ (Q₁ + Q₂).xCoord = x₃ ∧ (Q₁ + Q₂).yCoord = y₃ := by
  dsimp only
  set Q₁ := thetaTriangleToDoublePoint F hrs T₁; set Q₂ := thetaTriangleToDoublePoint F hrs T₂
  have hx₁ : Q₁.1.xCoord = T₁.1.2.2 ^ 2 / 4 := by
    rw [thetaTriangleToDoublePoint_def, xCoord_two_nsmul_thetaTriangleLift]
  have hy₁ : Q₁.1.yCoord = T₁.1.2.2 * (T₁.1.2.1 ^ 2 - T₁.1.1 ^ 2) / 8 := by
    rw [thetaTriangleToDoublePoint_def, yCoord_two_nsmul_thetaTriangleLift]
  have hx₂ : Q₂.1.xCoord = T₂.1.2.2 ^ 2 / 4 := by
    rw [thetaTriangleToDoublePoint_def, xCoord_two_nsmul_thetaTriangleLift]
  have hy₂ : Q₂.1.yCoord = T₂.1.2.2 * (T₂.1.2.1 ^ 2 - T₂.1.1 ^ 2) / 8 := by
    rw [thetaTriangleToDoublePoint_def, yCoord_two_nsmul_thetaTriangleLift]
  have hx_ne : Q₁.1.xCoord ≠ Q₂.1.xCoord := by rwa [hx₁, hx₂]
  have hsl : ((thetaCongruentCurve r s n).baseChange F).toAffine.slope
      Q₁.1.xCoord Q₂.1.xCoord Q₁.1.yCoord Q₂.1.yCoord = ℓ := by
    rw [Affine.slope_of_X_ne hx_ne, div_eq_iff (sub_ne_zero.mpr hx_ne), hx₁, hx₂, hy₁, hy₂]
    exact hℓ.symm
  have hadd := Point.add_of_X_ne (h₁ := Point.nonsingular_coords Q₁.2.2.1)
    (h₂ := Point.nonsingular_coords Q₂.2.2.1) hx_ne
  rw [Point.some_coords Q₁.2.2.1, Point.some_coords Q₂.2.2.1] at hadd
  have ha₂ : ((thetaCongruentCurve r s n).baseChange F).toAffine.a₂ = 2 * (s : F) * (n : F) := by
    simp [WeierstrassCurve.baseChange, thetaCongruentCurve_a₂]
  have hx_eq : ((thetaCongruentCurve r s n).baseChange F).toAffine.addX
      Q₁.1.xCoord Q₂.1.xCoord ℓ = x₃ := by
    rw [Affine.addX, a₁_of_isCharNeTwoNF, zero_mul, add_zero, ha₂, hx₁, hx₂]; exact hx₃
  refine ⟨hadd ▸ Point.some_ne_zero _, by rw [hadd, Point.xCoord_some, hsl, hx_eq], ?_⟩
  rw [hadd, Point.yCoord_some, hsl, Affine.addY, Affine.negY, Affine.negAddY, hx_eq, hx₁, hy₁]
  simp only [a₁_of_isCharNeTwoNF, a₃_of_isCharNeTwoNF, zero_mul, sub_zero]; exact hy₃

end ExampleHelpers

/-! ### Case I: $\theta = \pi / 3$ (`(r, s) = (2, 1)`) -/

/-- The integer pair `(2, 1)` is a rational-cosine pair parameterizing `cos θ = 1 / 2`. -/
theorem isRationalCosinePair_two_one : IsRationalCosinePair 2 1 :=
  isRationalCosinePair_iff.mpr ⟨by decide, by decide, isCoprime_one_right⟩

/-- Evaluation `arccos (1 / 2) = π / 3` corresponding to `(r, s) = (2, 1)`. -/
theorem arccos_half_eq_pi_div_three : Real.arccos ((1 : ℝ) / (2 : ℝ)) = Real.pi / 3 :=
  Real.arccos_eq_of_eq_cos (by positivity) (by linarith [Real.pi_pos]) Real.cos_pi_div_three.symm

/-! #### `(ℚ(√13), π / 3, 3)`-Triangles of Types 1–4 (`n = 3, m = 13`) -/

/-- The affine point `P₁ = (-9, -216)` is nonsingular on `thetaCongruentCurve 2 1 39` over `ℚ`. -/
theorem nonsingular_example41_gen1 :
    (thetaCongruentCurve 2 1 39).toAffine.Nonsingular (-9) (-216) := by
  have := isElliptic_thetaCongruentCurve isRationalCosinePair_two_one (by decide : 0 < 39)
  rw [← Affine.equation_iff_nonsingular, equation_thetaCongruentCurve_iff]; norm_num

/-- The affine point `P₂ = (75, -720)` is nonsingular on `thetaCongruentCurve 2 1 39` over `ℚ`. -/
theorem nonsingular_example41_gen2 :
    (thetaCongruentCurve 2 1 39).toAffine.Nonsingular 75 (-720) := by
  have := isElliptic_thetaCongruentCurve isRationalCosinePair_two_one (by decide : 0 < 39)
  rw [← Affine.equation_iff_nonsingular, equation_thetaCongruentCurve_iff]; norm_num

/-- Doubling `P₁ = (-9, -216)` on `thetaCongruentCurve 2 1 39` yields
`2 • P₁ = (1849 / 16, -91805 / 64)`, and applying `doublePointToThetaTriangle` to `-(2 • P₁)` on
the base-changed curve recovers the rational `(ℚ, π / 3, 39)`-triangle `(13 / 2, 24, 43 / 2)`. -/
theorem two_nsmul_example41_gen1 :
    let P₁ : (thetaCongruentCurve 2 1 39).toAffine.Point :=
      Point.some (-9) (-216) nonsingular_example41_gen1
    2 • P₁ ≠ 0 ∧ (2 • P₁).xCoord = 1849 / 16 ∧ (2 • P₁).yCoord = -91805 / 64 ∧
      ∃ (Q : ((thetaCongruentCurve 2 1 39).baseChange ℚ).toAffine.Point)
        (hQ : (∃ P, 2 • P = Q) ∧ Q ≠ 0 ∧ 0 ≤ Q.yCoord),
        Q.xCoord = 1849 / 16 ∧ Q.yCoord = 91805 / 64 ∧
          (doublePointToThetaTriangle ℚ isRationalCosinePair_two_one (by decide)
            ⟨Q, hQ⟩).1 = (13 / 2, 24, 43 / 2) := by
  dsimp only
  set P₁ : (thetaCongruentCurve 2 1 39).toAffine.Point :=
    Point.some (-9) (-216) nonsingular_example41_gen1
  set e := Point.equivBaseChangeSelf (thetaCongruentCurve 2 1 39).toAffine
  have hy : (-216 : ℚ) ≠ (thetaCongruentCurve 2 1 39).toAffine.negY (-9) (-216) := by
    rw [Affine.negY, a₁_of_isCharNeTwoNF, a₃_of_isCharNeTwoNF]; norm_num
  have h2P₁_ne : 2 • P₁ ≠ 0 := by
    rw [two_nsmul, Point.add_self_of_Y_ne hy]; exact Point.some_ne_zero _
  have hx : (2 • P₁).xCoord = 1849 / 16 := by
    rw [two_nsmul, Point.add_self_of_Y_ne hy, Point.xCoord_some, Affine.slope_of_Y_ne rfl hy]
    simp only [Affine.addX, Affine.negY, a₁_of_isCharNeTwoNF, thetaCongruentCurve_a₂,
      a₃_of_isCharNeTwoNF, thetaCongruentCurve_a₄]; norm_num
  have hy2 : (2 • P₁).yCoord = -91805 / 64 := by
    rw [two_nsmul, Point.add_self_of_Y_ne hy, Point.yCoord_some, Affine.slope_of_Y_ne rfl hy]
    simp only [Affine.addY, Affine.negAddY, Affine.addX, Affine.negY, a₁_of_isCharNeTwoNF,
      thetaCongruentCurve_a₂, a₃_of_isCharNeTwoNF, thetaCongruentCurve_a₄]; norm_num
  have hQx : (e (-(2 • P₁))).xCoord = 1849 / 16 := by
    rw [Point.xCoord_equivBaseChangeSelf, Point.xCoord_neg, hx]
  have hQy : (e (-(2 • P₁))).yCoord = 91805 / 64 := by
    rw [Point.yCoord_equivBaseChangeSelf, Point.yCoord_neg h2P₁_ne, hx, hy2]
    simp only [Affine.negY, a₁_of_isCharNeTwoNF, a₃_of_isCharNeTwoNF]; norm_num
  have hQ : (∃ P, 2 • P = e (-(2 • P₁))) ∧ e (-(2 • P₁)) ≠ 0 ∧ 0 ≤ (e (-(2 • P₁))).yCoord :=
    ⟨⟨e (-P₁), by rw [← map_nsmul, smul_neg]⟩,
      fun h0 ↦ neg_ne_zero.mpr h2P₁_ne (e.injective (h0.trans (map_zero e).symm)),
      by rw [hQy]; norm_num⟩
  exact ⟨h2P₁_ne, hx, hy2, e (-(2 • P₁)), hQ, hQx, hQy,
    (doublePointToThetaTriangle_eq_of_sq isRationalCosinePair_two_one (by decide)
      ⟨e (-(2 • P₁)), hQ⟩ (a := 61 / 4) (b := 35 / 4) (c := 43 / 4) (by norm_num) (by norm_num)
      (by norm_num) (by rw [hQx]; norm_num) (by rw [hQx]; norm_num)
      (by rw [hQx]; norm_num)).trans (by norm_num)⟩

/-- The digit-transposed pair `(1894 / 16, -91805 / 64)` does not satisfy the equation of
`thetaCongruentCurve 2 1 39` over `ℚ`. -/
theorem not_equation_example41_printed_double :
    ¬ (thetaCongruentCurve 2 1 39).toAffine.Equation (1894 / 16) (-91805 / 64) := by
  rw [equation_thetaCongruentCurve_iff]; norm_num

/-- The rational triple `(13 / 2, 24, 43 / 2)` is an ordered `(ℚ, π / 3, 39)`-triangle, witnessing
that `39` is `π / 3`-congruent over `ℚ`. -/
theorem isThetaTriangle_rat_example41_thirty_nine :
    (13 / 2 : ℚ) ≤ 24 ∧ IsThetaTriangle 2 1 39 (13 / 2 : ℚ) 24 (43 / 2) ∧
      IsThetaCongruentOver ℚ 2 1 39 := by
  have hT : IsThetaTriangle 2 1 39 (13 / 2 : ℚ) 24 (43 / 2) := isThetaTriangle_iff.mpr (by norm_num)
  exact ⟨by norm_num, hT, isThetaCongruentOver_iff.mpr ⟨by decide, 13 / 2, 24, 43 / 2, hT⟩⟩

/-- Verification of the Type 1 `(ℚ(√13), π / 3, 3)`-triangle
`(√13 / 2, 24√13 / 13, 43√13 / 26)` and its corresponding doubled point
`(1849 / 208, 91805√13 / 10816)` on `E_{3,π/3}(ℚ(√13))`. -/
theorem isThetaTriangleType1_example41 :
    let g := ratSqrtGen 13; let U := g / 2; let V := 24 * g / 13; let W := 43 * g / 26
    0 < U ∧ U ≤ V ∧ IsThetaTriangle 2 1 3 U V W ∧ IsThetaTriangleType1 13 U V W ∧
      ∃ h : U ≤ V ∧ IsThetaTriangle 2 1 3 U V W,
        let Q := thetaTriangleToDoublePoint (Real.ratSqrtSubfield 13)
          isRationalCosinePair_two_one ⟨(U, V, W), h⟩
        Q.1.xCoord = 1849 / 208 ∧ Q.1.yCoord = 91805 * g / 10816 ∧
          (doublePointToThetaTriangle (Real.ratSqrtSubfield 13)
            isRationalCosinePair_two_one (by decide) Q).1 = (U, V, W) := by
  dsimp only; have hg_pos : 0 < ratSqrtGen 13 := ratSqrtGen_pos (by decide : 0 < 13)
  have hUV : ratSqrtGen 13 / 2 ≤ 24 * ratSqrtGen 13 / 13 := by linarith
  have hT : IsThetaTriangle 2 1 3 (ratSqrtGen 13 / 2)
      (24 * ratSqrtGen 13 / 13) (43 * ratSqrtGen 13 / 26) :=
    isThetaTriangle_iff.mpr ⟨by positivity, by positivity, by positivity,
      by ring_nf; simp_rw [ratSqrtGen_sq]; ring, by ring⟩
  exact ⟨by positivity, hUV, hT,
    isThetaTriangleType1_of_rat_mul (q₁ := 13 / 2) (q₂ := 24) (q₃ := 43 / 2)
      (by ring_nf; simp_rw [ratSqrtGen_sq]; norm_num)
      (by ring_nf; simp_rw [ratSqrtGen_sq]; norm_num)
      (by ring_nf; simp_rw [ratSqrtGen_sq]; norm_num),
    ⟨hUV, hT⟩, thetaTriangle_doublePoint_roundtrip isRationalCosinePair_two_one (by decide) hUV hT
      (by ring_nf; simp_rw [ratSqrtGen_sq]; ring)
      (by ring_nf; simp_rw [ratSqrtGen_cubed]; ring)⟩

/-- The printed point `(1894 / 208, 91805√13 / 416)` does not lie on
`(thetaCongruentCurve 2 1 3).baseChange (Real.ratSqrtSubfield 13)`. -/
theorem not_equation_example41_type1_printed_point :
    ¬ ((thetaCongruentCurve 2 1 3).baseChange (Real.ratSqrtSubfield 13)).toAffine.Equation
      (1894 / 208) (91805 * ratSqrtGen 13 / 416) := by
  simpa [mul_div_right_comm] using not_equation_baseChange_of_surd (m := 13) (r := 2) (s := 1)
    (n := 3) (x := 1894 / 208) (c := 91805 / 416) (by norm_num)

/-- Verification of the Type 2 `(ℚ(√13), π / 3, 3)`-triangle `(3, 4, √13)` (with `√13 < 4`) and its
corresponding doubled point `(13 / 4, 7√13 / 8)` on `E_{3,π/3}(ℚ(√13))`. -/
theorem isThetaTriangleType2_example41 :
    let g := ratSqrtGen 13
    (0 : Real.ratSqrtSubfield 13) < 3 ∧ (3 : Real.ratSqrtSubfield 13) ≤ 4 ∧ g < 4 ∧
      IsThetaTriangle 2 1 3 (3 : Real.ratSqrtSubfield 13) 4 g ∧
      IsThetaTriangleType2 13 3 4 g ∧
      ∃ h : (3 : Real.ratSqrtSubfield 13) ≤ 4 ∧ IsThetaTriangle 2 1 3 3 4 g,
        let Q := thetaTriangleToDoublePoint (Real.ratSqrtSubfield 13)
          isRationalCosinePair_two_one ⟨(3, 4, g), h⟩
        Q.1.xCoord = 13 / 4 ∧ Q.1.yCoord = 7 * g / 8 ∧
          (doublePointToThetaTriangle (Real.ratSqrtSubfield 13)
            isRationalCosinePair_two_one (by decide) Q).1 = (3, 4, g) := by
  dsimp only; have hg_pos : 0 < ratSqrtGen 13 := ratSqrtGen_pos (by decide : 0 < 13)
  have hg_lt_4 : ratSqrtGen 13 < 4 :=
    lt_of_sq_lt_sq_nonneg hg_pos.le (by norm_num) (by rw [ratSqrtGen_sq]; norm_num)
  have hUV : (3 : Real.ratSqrtSubfield 13) ≤ 4 := by norm_num
  have hT : IsThetaTriangle 2 1 3 (3 : Real.ratSqrtSubfield 13) 4 (ratSqrtGen 13) :=
    isThetaTriangle_iff.mpr ⟨by norm_num, by norm_num, hg_pos, by norm_num,
      by rw [ratSqrtGen_sq]; norm_num⟩
  exact ⟨by norm_num, hUV, hg_lt_4, hT,
    isThetaTriangleType2_iff.mpr ⟨mem_range_rat 3 (by norm_num), mem_range_rat 4 (by norm_num),
      mem_range_rat 13 (by ring_nf; simp_rw [ratSqrtGen_sq]; norm_num)⟩,
    ⟨hUV, hT⟩, thetaTriangle_doublePoint_roundtrip isRationalCosinePair_two_one (by decide) hUV hT
      (by rw [ratSqrtGen_sq]; norm_num) (by ring)⟩

/-- Rational conic parametrization `(u(t), v(t))` of `u ^ 2 - 13 * v ^ 2 = 12` from `(5, 1)` and
its evaluation at `t = 13 / 4` yielding `(41 / 3, 11 / 3)` with
`u ^ 2 + 39 * v ^ 2 = (80 / 3) ^ 2`. -/
theorem example41_type3_conic_param :
    ((5 : ℚ) ^ 2 - 13 * (1 : ℚ) ^ 2 = 12) ∧
      (∀ t : ℚ, t ^ 2 ≠ 13 →
        let u := (-5 * t ^ 2 + 26 * t - 65) / (t ^ 2 - 13)
        let v := (t ^ 2 - 10 * t + 13) / (t ^ 2 - 13)
        u ^ 2 - 13 * v ^ 2 = 12) ∧
      (let t : ℚ := 13 / 4; (-5 * t ^ 2 + 26 * t - 65) / (t ^ 2 - 13) = 41 / 3 ∧
        (t ^ 2 - 10 * t + 13) / (t ^ 2 - 13) = 11 / 3 ∧
        (41 / 3 : ℚ) ^ 2 + 39 * (11 / 3 : ℚ) ^ 2 = (80 / 3 : ℚ) ^ 2) := by
  refine ⟨by norm_num, fun t ht ↦ ?_, by norm_num⟩
  dsimp only; field_simp [sub_ne_zero.mpr ht]; ring

/-- Verification of the Type 3 `(ℚ(√13), π / 3, 3)`-triangle
`((41 - 11√13) / 3, (41 + 11√13) / 3, 80 / 3)` and its corresponding doubled point
`(1600 / 9, 18040√13 / 27)` on `E_{3,π/3}(ℚ(√13))`. -/
theorem isThetaTriangleType3_example41 :
    let g := ratSqrtGen 13; let U := (41 - 11 * g) / 3; let V := (41 + 11 * g) / 3
    let W : Real.ratSqrtSubfield 13 := 80 / 3
    let σ := ratSqrtConjAlgEquiv
      (not_isSquare_of_one_lt_of_squarefree (by decide) (by decide : Nat.Prime 13).squarefree)
    0 < U ∧ U ≤ V ∧ IsThetaTriangle 2 1 3 U V W ∧ IsThetaTriangleType3 13 σ U V W ∧
      ∃ h : U ≤ V ∧ IsThetaTriangle 2 1 3 U V W,
        let Q := thetaTriangleToDoublePoint (Real.ratSqrtSubfield 13)
          isRationalCosinePair_two_one ⟨(U, V, W), h⟩
        Q.1.xCoord = 1600 / 9 ∧ Q.1.yCoord = 18040 * g / 27 ∧
          (doublePointToThetaTriangle (Real.ratSqrtSubfield 13)
            isRationalCosinePair_two_one (by decide) Q).1 = (U, V, W) := by
  dsimp only
  have hg_pos : 0 < ratSqrtGen 13 := ratSqrtGen_pos (by decide : 0 < 13)
  have hlt : 11 * ratSqrtGen 13 < 41 :=
    lt_of_sq_lt_sq_nonneg (by positivity) (by norm_num)
      (by rw [mul_pow, ratSqrtGen_sq]; norm_num)
  have hUV : (41 - 11 * ratSqrtGen 13) / 3 ≤ (41 + 11 * ratSqrtGen 13) / 3 := by linarith
  have hT : IsThetaTriangle 2 1 3 ((41 - 11 * ratSqrtGen 13) / 3)
      ((41 + 11 * ratSqrtGen 13) / 3) (80 / 3) :=
    isThetaTriangle_iff.mpr ⟨by linarith, by linarith, by norm_num,
      by ring_nf; simp_rw [ratSqrtGen_sq]; ring,
      by ring_nf; simp_rw [ratSqrtGen_sq]; ring⟩
  exact ⟨by linarith, hUV, hT,
    (by convert isThetaTriangleType3_of_div (by decide : 0 < 13) not_isSquare_thirteen (a := 41)
          (b := 11) (d := 3) (w := 80 / 3) (by norm_num) (by norm_num) using 3 <;>
        (push_cast; ring)),
    ⟨hUV, hT⟩, thetaTriangle_doublePoint_roundtrip isRationalCosinePair_two_one (by decide) hUV hT
      (by norm_num) (by ring)⟩

/-- The printed point `(1600 / 3, 18040√13 / 9)` does not lie on
`(thetaCongruentCurve 2 1 3).baseChange (Real.ratSqrtSubfield 13)`. -/
theorem not_equation_example41_type3_printed_point :
    ¬ ((thetaCongruentCurve 2 1 3).baseChange (Real.ratSqrtSubfield 13)).toAffine.Equation
      (1600 / 3) (18040 * ratSqrtGen 13 / 9) := by
  simpa [mul_div_right_comm] using
    not_equation_baseChange_of_surd (m := 13) (r := 2) (s := 1) (n := 3)
      (x := 1600 / 3) (c := 18040 / 9) (by norm_num)

/-- Rational conic parametrization `(u(t), v(t))` of `13 * v ^ 2 - u ^ 2 = 12` from `(1, 1)` and
its evaluation at `t = 8` yielding `(131 / 51, 61 / 51)` with
`3 * u ^ 2 + 13 * v ^ 2 = (316 / 51) ^ 2`. -/
theorem example41_type4_conic_param :
    (13 * (1 : ℚ) ^ 2 - (1 : ℚ) ^ 2 = 12) ∧
      (∀ t : ℚ, t ^ 2 ≠ 13 →
        let u := (-t ^ 2 + 26 * t - 13) / (t ^ 2 - 13)
        let v := (t ^ 2 - 2 * t + 13) / (t ^ 2 - 13)
        13 * v ^ 2 - u ^ 2 = 12) ∧
      (let t : ℚ := 8
      (-t ^ 2 + 26 * t - 13) / (t ^ 2 - 13) = 131 / 51 ∧
        (t ^ 2 - 2 * t + 13) / (t ^ 2 - 13) = 61 / 51 ∧
        3 * (131 / 51 : ℚ) ^ 2 + 13 * (61 / 51 : ℚ) ^ 2 = (316 / 51 : ℚ) ^ 2) := by
  refine ⟨by norm_num, fun t ht ↦ ?_, by norm_num⟩
  have hsub : t ^ 2 - 13 ≠ 0 := sub_ne_zero.mpr ht
  dsimp only; field_simp [hsub]; ring

/-- Verification of the Type 4 `(ℚ(√13), π / 3, 3)`-triangle
`((-131 + 61√13) / 51, (131 + 61√13) / 51, 316 / 51)` and its corresponding doubled point
`(24964 / 2601, 1262578√13 / 132651)` on `E_{3,π/3}(ℚ(√13))`. -/
theorem isThetaTriangleType4_example41 :
    let g := ratSqrtGen 13; let U := (-131 + 61 * g) / 51; let V := (131 + 61 * g) / 51
    let W : Real.ratSqrtSubfield 13 := 316 / 51
    let σ := ratSqrtConjAlgEquiv
      (not_isSquare_of_one_lt_of_squarefree (by decide) (by decide : Nat.Prime 13).squarefree)
    0 < U ∧ U ≤ V ∧ IsThetaTriangle 2 1 3 U V W ∧ IsThetaTriangleType4 13 σ U V W ∧
      ∃ h : U ≤ V ∧ IsThetaTriangle 2 1 3 U V W,
        let Q := thetaTriangleToDoublePoint (Real.ratSqrtSubfield 13)
          isRationalCosinePair_two_one ⟨(U, V, W), h⟩
        Q.1.xCoord = 24964 / 2601 ∧ Q.1.yCoord = 1262578 * g / 132651 ∧
          (doublePointToThetaTriangle (Real.ratSqrtSubfield 13)
            isRationalCosinePair_two_one (by decide) Q).1 = (U, V, W) := by
  dsimp only
  have hg_pos : 0 < ratSqrtGen 13 := ratSqrtGen_pos (by decide : 0 < 13)
  have hlt : (131 : Real.ratSqrtSubfield 13) < 61 * ratSqrtGen 13 :=
    lt_of_sq_lt_sq_nonneg (by norm_num) (by positivity)
      (by rw [mul_pow, ratSqrtGen_sq]; norm_num)
  have hUV : (-131 + 61 * ratSqrtGen 13) / 51 ≤ (131 + 61 * ratSqrtGen 13) / 51 := by
    linarith
  have hT : IsThetaTriangle 2 1 3 ((-131 + 61 * ratSqrtGen 13) / 51)
      ((131 + 61 * ratSqrtGen 13) / 51) (316 / 51) :=
    isThetaTriangle_iff.mpr ⟨by linarith, by linarith, by norm_num,
      by ring_nf; simp_rw [ratSqrtGen_sq]; ring,
      by ring_nf; simp_rw [ratSqrtGen_sq]; ring⟩
  exact ⟨by linarith, hUV, hT,
    (by convert isThetaTriangleType4_of_div (by decide : 0 < 13) not_isSquare_thirteen (a := 131)
          (b := 61) (d := 51) (w := 316 / 51) (by norm_num) (by norm_num) using 3 <;>
        (push_cast; ring)),
    ⟨hUV, hT⟩, thetaTriangle_doublePoint_roundtrip isRationalCosinePair_two_one (by decide) hUV hT
      (by norm_num) (by ring)⟩

/-- The printed point `(24964 / 51, 1002352√13 / 51)` does not lie on
`(thetaCongruentCurve 2 1 3).baseChange (Real.ratSqrtSubfield 13)`. -/
theorem not_equation_example41_type4_printed_point :
    ¬ ((thetaCongruentCurve 2 1 3).baseChange (Real.ratSqrtSubfield 13)).toAffine.Equation
      (24964 / 51) (1002352 * ratSqrtGen 13 / 51) := by
  simpa [mul_div_right_comm] using not_equation_baseChange_of_surd (m := 13) (r := 2) (s := 1)
    (n := 3) (x := 24964 / 51) (c := 1002352 / 51) (by norm_num)

/-! #### Combined `(ℚ(√5), π / 3, 11)`-Triangle and Opposite-Side Bound (`n = 11, m = 5`) -/

/-- The rational triple `(55 / 12, 48 / 5, 499 / 60)` is an ordered `(ℚ, π / 3, 11)`-triangle,
witnessing `IsThetaCongruentOver ℚ 2 1 11`. -/
theorem isThetaTriangle_rat_example42_eleven :
    (55 / 12 : ℚ) ≤ 48 / 5 ∧ IsThetaTriangle 2 1 11 (55 / 12 : ℚ) (48 / 5) (499 / 60) ∧
      IsThetaCongruentOver ℚ 2 1 11 := by
  have hT : IsThetaTriangle 2 1 11 (55 / 12 : ℚ) (48 / 5) (499 / 60) :=
    isThetaTriangle_iff.mpr (by norm_num)
  exact ⟨by norm_num, hT, isThetaCongruentOver_iff.mpr ⟨by decide, 55 / 12, 48 / 5, 499 / 60, hT⟩⟩

/-- The rational triple `(8, 55 / 2, 49 / 2)` is an ordered `(ℚ, π / 3, 55)`-triangle, witnessing
`IsThetaCongruentOver ℚ 2 1 55`. -/
theorem isThetaTriangle_rat_example42_fifty_five :
    (8 : ℚ) ≤ 55 / 2 ∧ IsThetaTriangle 2 1 55 (8 : ℚ) (55 / 2) (49 / 2) ∧
      IsThetaCongruentOver ℚ 2 1 55 := by
  have hT : IsThetaTriangle 2 1 55 (8 : ℚ) (55 / 2) (49 / 2) :=
    isThetaTriangle_iff.mpr (by norm_num)
  exact ⟨by norm_num, hT, isThetaCongruentOver_iff.mpr ⟨by decide, 8, 55 / 2, 49 / 2, hT⟩⟩

/-- Dividing `(8, 55 / 2, 49 / 2)` by `√5` produces the ordered Type 1 `(ℚ(√5), π / 3, 11)`-triangle
`(8√5 / 5, 11√5 / 2, 49√5 / 10)`. -/
theorem isThetaTriangle_scaled_example42 :
    let g := ratSqrtGen 5
    0 < 8 * g / 5 ∧ 8 * g / 5 ≤ 11 * g / 2 ∧
      IsThetaTriangle 2 1 11 (8 * g / 5) (11 * g / 2) (49 * g / 10) ∧
      IsThetaTriangleType1 5 (8 * g / 5) (11 * g / 2) (49 * g / 10) := by
  dsimp only; have hg_pos : 0 < ratSqrtGen 5 := ratSqrtGen_pos (by decide : 0 < 5)
  exact ⟨by positivity, by linarith,
    isThetaTriangle_iff.mpr ⟨by positivity, by positivity, by positivity,
      by ring_nf; simp_rw [ratSqrtGen_sq]; ring, by ring⟩,
    isThetaTriangleType1_of_rat_mul (q₁ := 8) (q₂ := 55 / 2) (q₃ := 49 / 2)
      (by ring_nf; simp_rw [ratSqrtGen_sq]; norm_num)
      (by ring_nf; simp_rw [ratSqrtGen_sq]; norm_num)
      (by ring_nf; simp_rw [ratSqrtGen_sq]; norm_num)⟩

/-- The printed combined triple
`((1470 + 499√5) / 310, 88 * (1470 - 499√5) / 5909, (4145193 - 12554399√5) / 183179)` is not a
`(ℚ(√5), π / 3, 11)`-triangle because its third coordinate is strictly negative. -/
theorem not_isThetaTriangle_example42_printed :
    let g := ratSqrtGen 5
    (4145193 - 12554399 * g) / 183179 < 0 ∧
      ¬ IsThetaTriangle 2 1 11 ((1470 + 499 * g) / 310) (88 * (1470 - 499 * g) / 5909)
          ((4145193 - 12554399 * g) / 183179) := by
  dsimp only; have hg_pos : 0 < ratSqrtGen 5 := ratSqrtGen_pos (by decide : 0 < 5)
  have hlt : (4145193 : Real.ratSqrtSubfield 5) < 12554399 * ratSqrtGen 5 :=
    lt_of_sq_lt_sq_nonneg (by norm_num) (by positivity)
      (by rw [mul_pow, ratSqrtGen_sq]; norm_num)
  exact ⟨by linarith, fun hT ↦ (by linarith :
    (4145193 - 12554399 * ratSqrtGen 5) / 183179 < 0).not_gt
      (isThetaTriangle_iff.mp hT).2.2.1⟩

/-- The combined `(ℚ(√5), π / 3, 11)`-triangle
`U = (129360 - 43912√5) / 5909`, `V = (1470 + 499√5) / 310`,
`W = (41451930 - 12551399√5) / 1831790` satisfies `0 < U ≤ V`, `W ≤ V`, `W ∉ ℚ`, `W * √5 ∉ ℚ`,
and corresponds under `thetaTriangleToDoublePoint` and `doublePointToThetaTriangle` to `-(Q₁ + Q₂)`
on `E_{11,π/3}(ℚ(√5))`. -/
theorem isThetaTriangle_combined_example42 :
    let g := ratSqrtGen 5; let U := (129360 - 43912 * g) / 5909
    let V := (1470 + 499 * g) / 310; let W := (41451930 - 12551399 * g) / 1831790
    0 < U ∧ U ≤ V ∧ W ≤ V ∧ IsThetaTriangle 2 1 11 U V W ∧
      W ∉ Set.range (algebraMap ℚ (Real.ratSqrtSubfield 5)) ∧
      W * g ∉ Set.range (algebraMap ℚ (Real.ratSqrtSubfield 5)) ∧
      ∃ (h₁ : (55 / 12 : Real.ratSqrtSubfield 5) ≤ 48 / 5 ∧
            IsThetaTriangle 2 1 11 (55 / 12 : Real.ratSqrtSubfield 5) (48 / 5) (499 / 60))
        (h₂ : 8 * g / 5 ≤ 11 * g / 2 ∧
            IsThetaTriangle 2 1 11 (8 * g / 5) (11 * g / 2) (49 * g / 10))
        (h : U ≤ V ∧ IsThetaTriangle 2 1 11 U V W),
        let Q₁ := thetaTriangleToDoublePoint (Real.ratSqrtSubfield 5)
          isRationalCosinePair_two_one ⟨(55 / 12, 48 / 5, 499 / 60), h₁⟩
        let Q₂ := thetaTriangleToDoublePoint (Real.ratSqrtSubfield 5)
          isRationalCosinePair_two_one ⟨(8 * g / 5, 11 * g / 2, 49 * g / 10), h₂⟩
        let Q := thetaTriangleToDoublePoint (Real.ratSqrtSubfield 5)
          isRationalCosinePair_two_one ⟨(U, V, W), h⟩
        Q.1 = -(Q₁.1 + Q₂.1) ∧
          (doublePointToThetaTriangle (Real.ratSqrtSubfield 5)
            isRationalCosinePair_two_one (by decide) Q).1 = (U, V, W) := by
  classical
  dsimp only; set g := ratSqrtGen 5
  have hg_pos : 0 < g := ratSqrtGen_pos (by decide : 0 < 5)
  set U := (129360 - 43912 * g) / 5909; set V := (1470 + 499 * g) / 310
  set W := (41451930 - 12551399 * g) / 1831790
  have hU_sq : 43912 * g < 129360 := lt_of_sq_lt_sq_nonneg (by positivity) (by norm_num)
    (by rw [mul_pow]; simp only [g, ratSqrtGen_sq]; norm_num)
  have hW_sq : 12551399 * g < 41451930 := lt_of_sq_lt_sq_nonneg (by positivity) (by norm_num)
    (by rw [mul_pow]; simp only [g, ratSqrtGen_sq]; norm_num)
  have hUV_sq : (31415370 : Real.ratSqrtSubfield 5) < 16561311 * g := lt_of_sq_lt_sq_nonneg
    (by norm_num) (by positivity) (by rw [mul_pow]; simp only [g, ratSqrtGen_sq]; norm_num)
  have hUV : U ≤ V := by
    have : V - U = (-31415370 + 16561311 * g) / 1831790 := by dsimp [U, V]; ring
    linarith
  have hT : IsThetaTriangle 2 1 11 U V W :=
    isThetaTriangle_iff.mpr ⟨by dsimp [U]; linarith, by dsimp [V]; positivity,
      by dsimp [W]; linarith, by dsimp [U, V, g]; ring_nf; simp_rw [ratSqrtGen_sq]; ring,
      by dsimp [U, V, W, g]; ring_nf; simp_rw [ratSqrtGen_sq]; ring⟩
  have h₁ : (55 / 12 : Real.ratSqrtSubfield 5) ≤ 48 / 5 ∧
      IsThetaTriangle 2 1 11 (55 / 12 : Real.ratSqrtSubfield 5) (48 / 5) (499 / 60) :=
    ⟨by norm_num, by rw [isThetaTriangle_iff]; norm_num⟩
  have h₂ := And.intro isThetaTriangle_scaled_example42.2.1 isThetaTriangle_scaled_example42.2.2.1
  refine ⟨by dsimp [U]; linarith, hUV,
    hT.le_of_r_le_two_mul_s isRationalCosinePair_two_one (by omega) hUV, hT,
    (by convert div_notMem_range_rat (by decide : 0 < 5) not_isSquare_five (a := 41451930)
          (b := -12551399) (d := 1831790) (by norm_num) (by norm_num) using 2
        dsimp [W, g]; push_cast; ring),
    (by convert div_mul_ratSqrtGen_notMem_range_rat not_isSquare_five (a := 41451930)
          (b := -12551399) (d := 1831790) (by norm_num) (by norm_num) using 2
        dsimp [W, g]; push_cast; ring),
    h₁, h₂, ⟨hUV, hT⟩, ?_⟩
  set Q := thetaTriangleToDoublePoint (Real.ratSqrtSubfield 5)
    isRationalCosinePair_two_one ⟨(U, V, W), hUV, hT⟩
  have hx_ne : (499 / 60 : Real.ratSqrtSubfield 5) ^ 2 / 4 ≠ (49 * g / 10) ^ 2 / 4 := by
    intro h; rw [mul_div_right_comm, mul_pow] at h; simp only [g, ratSqrtGen_sq] at h
    norm_num at h
  obtain ⟨hsum_ne, hsum_x, hsum_y⟩ := add_coords_thetaTriangleToDoublePoint
    isRationalCosinePair_two_one ⟨(55 / 12, 48 / 5, 499 / 60), h₁⟩
    ⟨(8 * g / 5, 11 * g / 2, 49 * g / 10), h₂⟩ hx_ne
    (ℓ := -127819349 / 21981480 + 1221129 * g / 183179)
    (x₃ := W ^ 2 / 4) (y₃ := -(W * (V ^ 2 - U ^ 2) / 8))
    (by dsimp [g]; ring_nf; simp_rw [ratSqrtGen_cubed, ratSqrtGen_sq]; ring)
    (by dsimp [W, g]; ring_nf; simp_rw [ratSqrtGen_sq]; ring)
    (by dsimp [U, V, W, g]; ring_nf; simp_rw [ratSqrtGen_cubed, ratSqrtGen_sq]; ring)
  exact ⟨Point.eq_of_coords Q.2.2.1 (neg_ne_zero.mpr hsum_ne)
    (by rw [Point.xCoord_neg, hsum_x, thetaTriangleToDoublePoint_def,
      xCoord_two_nsmul_thetaTriangleLift])
    (by rw [Point.yCoord_neg hsum_ne, hsum_y, thetaTriangleToDoublePoint_def,
        yCoord_two_nsmul_thetaTriangleLift]; simp [Affine.negY, a₁_of_isCharNeTwoNF]),
    (thetaTriangle_doublePoint_roundtrip isRationalCosinePair_two_one (by decide)
      hUV hT rfl rfl).2.2⟩

/-- Although `11` and `5 * 11 = 55` are both `π / 3`-congruent over `ℚ` with square-free coprime
`m = 5` and `n = 11`, every `(ℚ(√5), π / 3, 11)`-triangle `(U, V, W)` with `U ≤ V` satisfies
`W ≤ V`, refuting the strict inequality `V < W` at `θ = π / 3`. -/
theorem le_and_not_lt_of_isThetaTriangle_example42 :
    1 < (5 : ℕ) ∧ Squarefree (5 : ℕ) ∧ Squarefree (11 : ℕ) ∧ Nat.Coprime 5 11 ∧
      (5 * 11 : ℕ) ∉ ({2, 3, 6} : Finset ℕ) ∧
      IsThetaCongruentOver ℚ 2 1 11 ∧ IsThetaCongruentOver ℚ 2 1 (5 * 11) ∧
      (∀ U V W : Real.ratSqrtSubfield 5, U ≤ V → IsThetaTriangle 2 1 11 U V W → W ≤ V) ∧
      ¬ ∃ U V W : Real.ratSqrtSubfield 5,
        0 < U ∧ U ≤ V ∧ V < W ∧ IsThetaTriangle 2 1 11 U V W := by
  refine ⟨by decide, (by decide : Nat.Prime 5).squarefree, (by decide : Nat.Prime 11).squarefree,
    by decide, by decide, isThetaTriangle_rat_example42_eleven.2.2,
    isThetaTriangle_rat_example42_fifty_five.2.2,
    fun U V W hUV hT ↦ hT.le_of_r_le_two_mul_s isRationalCosinePair_two_one (by omega) hUV, ?_⟩
  rintro ⟨U, V, W, _, hUV, hVW, hT⟩
  exact hVW.not_ge (hT.le_of_r_le_two_mul_s isRationalCosinePair_two_one (by omega) hUV)

/-! ### Case II: $\theta = 2\pi / 3$ (`(r, s) = (2, -1)`) -/

/-- The integer pair `(2, -1)` is a rational-cosine pair parameterizing `cos θ = -1 / 2`. -/
theorem isRationalCosinePair_two_neg_one : IsRationalCosinePair 2 (-1) :=
  isRationalCosinePair_iff.mpr ⟨by decide, by decide, isCoprime_one_right.neg_right⟩

/-- Evaluation `arccos (-1 / 2) = 2 * π / 3` corresponding to `(r, s) = (2, -1)`. -/
theorem arccos_neg_half_eq_two_pi_div_three :
    Real.arccos ((-1 : ℝ) / (2 : ℝ)) = 2 * Real.pi / 3 := by
  rw [show ((-1 : ℝ) / (2 : ℝ)) = -((1 : ℝ) / (2 : ℝ)) by ring, Real.arccos_neg,
    arccos_half_eq_pi_div_three]; ring

/-! #### `(ℚ(√13), 2π / 3, 17)`-Triangles of Types 1–4 (`n = 17, m = 13`) -/

/-- Verification of the Type 1 `(ℚ(√13), 2π / 3, 17)`-triangle
`(17√13 / 26, 8√13, 217√13 / 26)` with `0 < U ≤ V < W` and its corresponding doubled point
`(47089 / 208, 9325575√13 / 10816)` on `E_{17,2π/3}(ℚ(√13))`. -/
theorem isThetaTriangleType1_example43 :
    let g := ratSqrtGen 13; let U := 17 * g / 26; let V := 8 * g; let W := 217 * g / 26
    0 < U ∧ U ≤ V ∧ V < W ∧ IsThetaTriangle 2 (-1) 17 U V W ∧ IsThetaTriangleType1 13 U V W ∧
      ∃ h : U ≤ V ∧ IsThetaTriangle 2 (-1) 17 U V W,
        let Q := thetaTriangleToDoublePoint (Real.ratSqrtSubfield 13)
          isRationalCosinePair_two_neg_one ⟨(U, V, W), h⟩
        Q.1.xCoord = 47089 / 208 ∧ Q.1.yCoord = 9325575 * g / 10816 ∧
          (doublePointToThetaTriangle (Real.ratSqrtSubfield 13)
            isRationalCosinePair_two_neg_one (by decide) Q).1 = (U, V, W) := by
  dsimp only
  have hg_pos : 0 < ratSqrtGen 13 := ratSqrtGen_pos (by decide : 0 < 13)
  have hUV : 17 * ratSqrtGen 13 / 26 ≤ 8 * ratSqrtGen 13 := by linarith
  have hT : IsThetaTriangle 2 (-1) 17 (17 * ratSqrtGen 13 / 26)
      (8 * ratSqrtGen 13) (217 * ratSqrtGen 13 / 26) :=
    isThetaTriangle_iff.mpr ⟨by positivity, by positivity, by positivity,
      by ring_nf; simp_rw [ratSqrtGen_sq]; ring, by ring⟩
  exact ⟨by positivity, hUV, by linarith, hT,
    isThetaTriangleType1_of_rat_mul (q₁ := 17 / 2) (q₂ := 104) (q₃ := 217 / 2)
      (by ring_nf; simp_rw [ratSqrtGen_sq]; norm_num)
      (by ring_nf; simp_rw [ratSqrtGen_sq]; norm_num)
      (by ring_nf; simp_rw [ratSqrtGen_sq]; norm_num),
    ⟨hUV, hT⟩, thetaTriangle_doublePoint_roundtrip isRationalCosinePair_two_neg_one (by decide) hUV
      hT (by ring_nf; simp_rw [ratSqrtGen_sq]; ring)
      (by ring_nf; simp_rw [ratSqrtGen_cubed]; ring)⟩

/-- The printed point `(47089 / 16, 9325575√13 / 10816)` does not lie on
`(thetaCongruentCurve 2 (-1) 17).baseChange (Real.ratSqrtSubfield 13)`. -/
theorem not_equation_example43_type1_printed_point :
    ¬ ((thetaCongruentCurve 2 (-1) 17).baseChange (Real.ratSqrtSubfield 13)).toAffine.Equation
      (47089 / 16) (9325575 * ratSqrtGen 13 / 10816) := by
  simpa [mul_div_right_comm] using
    not_equation_baseChange_of_surd (m := 13) (r := 2) (s := -1) (n := 17)
      (x := 47089 / 16) (c := 9325575 / 10816) (by norm_num)

/-- Verification of the Type 2 `(ℚ(√13), 2π / 3, 17)`-triangle `(1, 68, 19√13)` with
`0 < U ≤ V < W` and its corresponding doubled point `(4693 / 4, 87837√13 / 8)` on
`E_{17,2π/3}(ℚ(√13))`. -/
theorem isThetaTriangleType2_example43 :
    let g := ratSqrtGen 13
    (0 : Real.ratSqrtSubfield 13) < 1 ∧ (1 : Real.ratSqrtSubfield 13) ≤ 68 ∧ 68 < 19 * g ∧
      IsThetaTriangle 2 (-1) 17 (1 : Real.ratSqrtSubfield 13) 68 (19 * g) ∧
      IsThetaTriangleType2 13 1 68 (19 * g) ∧
      ∃ h : (1 : Real.ratSqrtSubfield 13) ≤ 68 ∧ IsThetaTriangle 2 (-1) 17 1 68 (19 * g),
        let Q := thetaTriangleToDoublePoint (Real.ratSqrtSubfield 13)
          isRationalCosinePair_two_neg_one ⟨(1, 68, 19 * g), h⟩
        Q.1.xCoord = 4693 / 4 ∧ Q.1.yCoord = 87837 * g / 8 ∧
          (doublePointToThetaTriangle (Real.ratSqrtSubfield 13)
            isRationalCosinePair_two_neg_one (by decide) Q).1 = (1, 68, 19 * g) := by
  dsimp only
  have hg_pos : 0 < ratSqrtGen 13 := ratSqrtGen_pos (by decide : 0 < 13)
  have hVW : (68 : Real.ratSqrtSubfield 13) < 19 * ratSqrtGen 13 :=
    lt_of_sq_lt_sq_nonneg (by norm_num) (by positivity)
      (by rw [mul_pow, ratSqrtGen_sq]; norm_num)
  have hUV : (1 : Real.ratSqrtSubfield 13) ≤ 68 := by norm_num
  have hT : IsThetaTriangle 2 (-1) 17 (1 : Real.ratSqrtSubfield 13) 68
      (19 * ratSqrtGen 13) :=
    isThetaTriangle_iff.mpr ⟨by norm_num, by norm_num, by positivity, by norm_num,
      by ring_nf; simp_rw [ratSqrtGen_sq]; ring⟩
  exact ⟨by norm_num, hUV, hVW, hT,
    isThetaTriangleType2_iff.mpr ⟨mem_range_rat 1 (by norm_num), mem_range_rat 68 (by norm_num),
      mem_range_rat 247 (by ring_nf; simp_rw [ratSqrtGen_sq]; norm_num)⟩,
    ⟨hUV, hT⟩, thetaTriangle_doublePoint_roundtrip isRationalCosinePair_two_neg_one (by decide) hUV
      hT (by ring_nf; simp_rw [ratSqrtGen_sq]; ring) (by ring)⟩

/-- The repeated point `(13 / 4, 7√13 / 8)` does not lie on
`(thetaCongruentCurve 2 (-1) 17).baseChange (Real.ratSqrtSubfield 13)`. -/
theorem not_equation_example43_type2_printed_point :
    ¬ ((thetaCongruentCurve 2 (-1) 17).baseChange (Real.ratSqrtSubfield 13)).toAffine.Equation
      (13 / 4) (7 * ratSqrtGen 13 / 8) := by
  simpa [mul_div_right_comm] using
    not_equation_baseChange_of_surd (m := 13) (r := 2) (s := -1) (n := 17)
      (x := 13 / 4) (c := 7 / 8) (by norm_num)

/-- Verification of the Type 3 `(ℚ(√13), 2π / 3, 17)`-triangle `(9 - √13, 9 + √13, 16)` with
`0 < U ≤ V < W` and its corresponding doubled point `(64, 72√13)` on `E_{17,2π/3}(ℚ(√13))`. -/
theorem isThetaTriangleType3_example43 :
    let g := ratSqrtGen 13; let U := 9 - g; let V := 9 + g
    let W : Real.ratSqrtSubfield 13 := 16
    let σ := ratSqrtConjAlgEquiv
      (not_isSquare_of_one_lt_of_squarefree (by decide) (by decide : Nat.Prime 13).squarefree)
    0 < U ∧ U ≤ V ∧ V < W ∧ IsThetaTriangle 2 (-1) 17 U V W ∧ IsThetaTriangleType3 13 σ U V W ∧
      ∃ h : U ≤ V ∧ IsThetaTriangle 2 (-1) 17 U V W,
        let Q := thetaTriangleToDoublePoint (Real.ratSqrtSubfield 13)
          isRationalCosinePair_two_neg_one ⟨(U, V, W), h⟩
        Q.1.xCoord = 64 ∧ Q.1.yCoord = 72 * g ∧
          (doublePointToThetaTriangle (Real.ratSqrtSubfield 13)
            isRationalCosinePair_two_neg_one (by decide) Q).1 = (U, V, W) := by
  dsimp only
  have hg_pos : 0 < ratSqrtGen 13 := ratSqrtGen_pos (by decide : 0 < 13)
  have hg_lt_7 : ratSqrtGen 13 < 7 :=
    lt_of_sq_lt_sq_nonneg hg_pos.le (by norm_num) (by rw [ratSqrtGen_sq]; norm_num)
  have hUV : 9 - ratSqrtGen 13 ≤ 9 + ratSqrtGen 13 := by linarith
  have hT : IsThetaTriangle 2 (-1) 17 (9 - ratSqrtGen 13) (9 + ratSqrtGen 13) 16 :=
    isThetaTriangle_iff.mpr ⟨by linarith, by linarith, by norm_num,
      by ring_nf; simp_rw [ratSqrtGen_sq]; ring,
      by ring_nf; simp_rw [ratSqrtGen_sq]; ring⟩
  exact ⟨by linarith, hUV, by linarith, hT,
    (by convert isThetaTriangleType3_of_div (by decide : 0 < 13) not_isSquare_thirteen (a := 9)
          (b := 1) (d := 1) (w := 16) (by norm_num) (by norm_num) using 3 <;> (push_cast; ring)),
    ⟨hUV, hT⟩, thetaTriangle_doublePoint_roundtrip isRationalCosinePair_two_neg_one (by decide) hUV
      hT (by norm_num) (by ring)⟩

/-- Verification of the Type 4 `(ℚ(√13), 2π / 3, 17)`-triangle
`((-5 + 7√13) / 3, (5 + 7√13) / 3, 44 / 3)` with `0 < U ≤ V < W` and its corresponding doubled
point `(484 / 9, 770√13 / 27)` on `E_{17,2π/3}(ℚ(√13))`. -/
theorem isThetaTriangleType4_example43 :
    let g := ratSqrtGen 13; let U := (-5 + 7 * g) / 3; let V := (5 + 7 * g) / 3
    let W : Real.ratSqrtSubfield 13 := 44 / 3
    let σ := ratSqrtConjAlgEquiv
      (not_isSquare_of_one_lt_of_squarefree (by decide) (by decide : Nat.Prime 13).squarefree)
    0 < U ∧ U ≤ V ∧ V < W ∧ IsThetaTriangle 2 (-1) 17 U V W ∧ IsThetaTriangleType4 13 σ U V W ∧
      ∃ h : U ≤ V ∧ IsThetaTriangle 2 (-1) 17 U V W,
        let Q := thetaTriangleToDoublePoint (Real.ratSqrtSubfield 13)
          isRationalCosinePair_two_neg_one ⟨(U, V, W), h⟩
        Q.1.xCoord = 484 / 9 ∧ Q.1.yCoord = 770 * g / 27 ∧
          (doublePointToThetaTriangle (Real.ratSqrtSubfield 13)
            isRationalCosinePair_two_neg_one (by decide) Q).1 = (U, V, W) := by
  dsimp only; have hg_pos : 0 < ratSqrtGen 13 := ratSqrtGen_pos (by decide : 0 < 13)
  have h5_lt : (5 : Real.ratSqrtSubfield 13) < 7 * ratSqrtGen 13 := lt_of_sq_lt_sq_nonneg
    (by norm_num) (by positivity) (by rw [mul_pow, ratSqrtGen_sq]; norm_num)
  have h_lt39 : 7 * ratSqrtGen 13 < 39 := lt_of_sq_lt_sq_nonneg (by positivity) (by norm_num)
    (by rw [mul_pow, ratSqrtGen_sq]; norm_num)
  have hUV : (-5 + 7 * ratSqrtGen 13) / 3 ≤ (5 + 7 * ratSqrtGen 13) / 3 := by linarith
  have hT : IsThetaTriangle 2 (-1) 17 ((-5 + 7 * ratSqrtGen 13) / 3)
      ((5 + 7 * ratSqrtGen 13) / 3) (44 / 3) :=
    isThetaTriangle_iff.mpr ⟨by linarith, by linarith, by norm_num,
      by ring_nf; simp_rw [ratSqrtGen_sq]; ring,
      by ring_nf; simp_rw [ratSqrtGen_sq]; ring⟩
  exact ⟨by linarith, hUV, by linarith, hT,
    (by convert isThetaTriangleType4_of_div (by decide : 0 < 13) not_isSquare_thirteen (a := 5)
          (b := 7) (d := 3) (w := 44 / 3) (by norm_num) (by norm_num) using 3 <;>
        (push_cast; ring)),
    ⟨hUV, hT⟩, thetaTriangle_doublePoint_roundtrip isRationalCosinePair_two_neg_one (by decide) hUV
      hT (by norm_num) (by ring)⟩

/-! #### Combined `(ℚ(√6), 2π / 3, 19)`-Triangle (`n = 19, m = 6`) -/

/-- The rational triple `(544 / 105, 1995 / 136, 254659 / 14280)` is an ordered
`(ℚ, 2π / 3, 19)`-triangle with `0 < U ≤ V < W`, witnessing `IsThetaCongruentOver ℚ 2 (-1) 19`. -/
theorem isThetaTriangle_rat_example44_nineteen :
    (0 : ℚ) < 544 / 105 ∧ (544 / 105 : ℚ) ≤ 1995 / 136 ∧ (1995 / 136 : ℚ) < 254659 / 14280 ∧
      IsThetaTriangle 2 (-1) 19 (544 / 105 : ℚ) (1995 / 136) (254659 / 14280) ∧
      IsThetaCongruentOver ℚ 2 (-1) 19 := by
  have hT : IsThetaTriangle 2 (-1) 19 (544 / 105 : ℚ) (1995 / 136) (254659 / 14280) :=
    isThetaTriangle_iff.mpr (by norm_num)
  exact ⟨by norm_num, by norm_num, by norm_num, hT,
    isThetaCongruentOver_iff.mpr ⟨by decide, 544 / 105, 1995 / 136, 254659 / 14280, hT⟩⟩

/-- The triple `(544 / 105, 1995 / 136, 254659 / 14280)` is a `(ℚ, 2π / 3, 19)`-triangle rather than
a `(ℚ, 2π / 3, 6)`-triangle (`(544 / 105) * (1995 / 136) = 76 ≠ 24`). -/
theorem not_isThetaTriangle_rat_example44_printed_six :
    ¬ IsThetaTriangle 2 (-1) 6 (544 / 105 : ℚ) (1995 / 136) (254659 / 14280) := by
  rw [isThetaTriangle_iff]; norm_num

/-- The rational triple `(5, 912 / 10, 469 / 5)` is an ordered `(ℚ, 2π / 3, 114)`-triangle with
`0 < U ≤ V < W`, witnessing `IsThetaCongruentOver ℚ 2 (-1) 114`. -/
theorem isThetaTriangle_rat_example44_one_hundred_fourteen :
    (0 : ℚ) < 5 ∧ (5 : ℚ) ≤ 912 / 10 ∧ (912 / 10 : ℚ) < 469 / 5 ∧
      IsThetaTriangle 2 (-1) 114 (5 : ℚ) (912 / 10) (469 / 5) ∧
      IsThetaCongruentOver ℚ 2 (-1) 114 := by
  have hT : IsThetaTriangle 2 (-1) 114 (5 : ℚ) (912 / 10) (469 / 5) :=
    isThetaTriangle_iff.mpr (by norm_num)
  exact ⟨by norm_num, by norm_num, by norm_num, hT,
    isThetaCongruentOver_iff.mpr ⟨by decide, 5, 912 / 10, 469 / 5, hT⟩⟩

/-- Dividing `(5, 912 / 10, 469 / 5)` by `√6` produces the ordered Type 1
`(ℚ(√6), 2π / 3, 19)`-triangle `(5√6 / 6, 76√6 / 5, 469√6 / 30)` with `0 < U ≤ V < W`. -/
theorem isThetaTriangle_scaled_example44 :
    let g := ratSqrtGen 6
    0 < 5 * g / 6 ∧ 5 * g / 6 ≤ 76 * g / 5 ∧ 76 * g / 5 < 469 * g / 30 ∧
      IsThetaTriangle 2 (-1) 19 (5 * g / 6) (76 * g / 5) (469 * g / 30) ∧
      IsThetaTriangleType1 6 (5 * g / 6) (76 * g / 5) (469 * g / 30) := by
  dsimp only; have hg_pos : 0 < ratSqrtGen 6 := ratSqrtGen_pos (by decide : 0 < 6)
  exact ⟨by positivity, by linarith, by linarith,
    isThetaTriangle_iff.mpr ⟨by positivity, by positivity, by positivity,
      by ring_nf; simp_rw [ratSqrtGen_sq]; ring, by ring⟩,
    isThetaTriangleType1_of_rat_mul (q₁ := 5) (q₂ := 912 / 10) (q₃ := 469 / 5)
      (by ring_nf; simp_rw [ratSqrtGen_sq]; norm_num)
      (by ring_nf; simp_rw [ratSqrtGen_sq]; norm_num)
      (by ring_nf; simp_rw [ratSqrtGen_sq]; norm_num)⟩

/-- Both the second and third coordinates of the printed combined triple for `(n, m) = (19, 6)` are
strictly negative, so the printed triple is not a `(ℚ(√6), 2π / 3, 19)`-triangle. -/
theorem not_isThetaTriangle_example44_printed :
    let g := ratSqrtGen 6; let U := (25449816 + 4838521 * g) / 4683550
    let V := 20 * (4145193 - 12554399 * g) / 28499829
    let W := 7 * (3589965612532 - 2573211605723 * g) / 1170880474675
    V < 0 ∧ W < 0 ∧ ¬ IsThetaTriangle 2 (-1) 19 U V W := by
  dsimp only; have hg_pos : 0 < ratSqrtGen 6 := ratSqrtGen_pos (by decide : 0 < 6)
  have hV_lt : (4145193 : Real.ratSqrtSubfield 6) < 12554399 * ratSqrtGen 6 :=
    lt_of_sq_lt_sq_nonneg (by norm_num) (by positivity)
      (by rw [mul_pow, ratSqrtGen_sq]; norm_num)
  have hW_lt : (3589965612532 : Real.ratSqrtSubfield 6) < 2573211605723 * ratSqrtGen 6 :=
    lt_of_sq_lt_sq_nonneg (by norm_num) (by positivity)
      (by rw [mul_pow, ratSqrtGen_sq]; norm_num)
  exact ⟨by linarith, by linarith, fun hT ↦ (by linarith :
    20 * (4145193 - 12554399 * ratSqrtGen 6) / 28499829 < 0).not_gt
      (isThetaTriangle_iff.mp hT).2.1⟩

/-- The combined `(ℚ(√6), 2π / 3, 19)`-triangle
`U = (25449816 + 4838521√6) / 4683550`, `V = (26789280 - 5093180√6) / 1499991`,
`W = (150778555726344 - 18012481240061√6) / 7025282848050` satisfies `0 < U ≤ V < W`, `W ∉ ℚ`,
`W * √6 ∉ ℚ`, and corresponds under `thetaTriangleToDoublePoint` and `doublePointToThetaTriangle`
to `Q₁ + Q₂` on `E_{19,2π/3}(ℚ(√6))`. -/
theorem isThetaTriangle_combined_example44 :
    let g := ratSqrtGen 6; let U := (25449816 + 4838521 * g) / 4683550
    let V := (26789280 - 5093180 * g) / 1499991
    let W := (150778555726344 - 18012481240061 * g) / 7025282848050
    0 < U ∧ U ≤ V ∧ V < W ∧ IsThetaTriangle 2 (-1) 19 U V W ∧
      W ∉ Set.range (algebraMap ℚ (Real.ratSqrtSubfield 6)) ∧
      W * g ∉ Set.range (algebraMap ℚ (Real.ratSqrtSubfield 6)) ∧
      ∃ (h₁ : (544 / 105 : Real.ratSqrtSubfield 6) ≤ 1995 / 136 ∧
            IsThetaTriangle 2 (-1) 19 (544 / 105 : Real.ratSqrtSubfield 6)
              (1995 / 136) (254659 / 14280))
        (h₂ : 5 * g / 6 ≤ 76 * g / 5 ∧
            IsThetaTriangle 2 (-1) 19 (5 * g / 6) (76 * g / 5) (469 * g / 30))
        (h : U ≤ V ∧ IsThetaTriangle 2 (-1) 19 U V W),
        let Q₁ := thetaTriangleToDoublePoint (Real.ratSqrtSubfield 6)
          isRationalCosinePair_two_neg_one ⟨(544 / 105, 1995 / 136, 254659 / 14280), h₁⟩
        let Q₂ := thetaTriangleToDoublePoint (Real.ratSqrtSubfield 6)
          isRationalCosinePair_two_neg_one ⟨(5 * g / 6, 76 * g / 5, 469 * g / 30), h₂⟩
        let Q := thetaTriangleToDoublePoint (Real.ratSqrtSubfield 6)
          isRationalCosinePair_two_neg_one ⟨(U, V, W), h⟩
        Q.1 = Q₁.1 + Q₂.1 ∧
          (doublePointToThetaTriangle (Real.ratSqrtSubfield 6)
            isRationalCosinePair_two_neg_one (by decide) Q).1 = (U, V, W) := by
  classical
  dsimp only; set g := ratSqrtGen 6
  have hg_pos : 0 < g := ratSqrtGen_pos (by decide : 0 < 6)
  set U := (25449816 + 4838521 * g) / 4683550; set V := (26789280 - 5093180 * g) / 1499991
  set W := (150778555726344 - 18012481240061 * g) / 7025282848050
  have hV_sq : 5093180 * g < 26789280 := lt_of_sq_lt_sq_nonneg (by positivity) (by norm_num)
    (by rw [mul_pow]; simp only [g, ratSqrtGen_sq]; norm_num)
  have hW_sq : 18012481240061 * g < 150778555726344 := lt_of_sq_lt_sq_nonneg (by positivity)
    (by norm_num) (by rw [mul_pow]; simp only [g, ratSqrtGen_sq]; norm_num)
  have hUV_sq : 31111901142311 * g < 87294437392344 := lt_of_sq_lt_sq_nonneg (by positivity)
    (by norm_num) (by rw [mul_pow]; simp only [g, ratSqrtGen_sq]; norm_num)
  have hUV : U ≤ V := by
    have : V - U = (87294437392344 - 31111901142311 * g) / 7025282848050 := by dsimp [U, V]; ring
    linarith
  have hT : IsThetaTriangle 2 (-1) 19 U V W :=
    isThetaTriangle_iff.mpr ⟨by dsimp [U]; positivity, by dsimp [V]; linarith,
      by dsimp [W]; linarith, by dsimp [U, V, g]; ring_nf; simp_rw [ratSqrtGen_sq]; ring,
      by dsimp [U, V, W, g]; ring_nf; simp_rw [ratSqrtGen_sq]; ring⟩
  have h₁ : (544 / 105 : Real.ratSqrtSubfield 6) ≤ 1995 / 136 ∧
      IsThetaTriangle 2 (-1) 19 (544 / 105 : Real.ratSqrtSubfield 6)
        (1995 / 136) (254659 / 14280) := ⟨by norm_num, by rw [isThetaTriangle_iff]; norm_num⟩
  have h₂ := And.intro isThetaTriangle_scaled_example44.2.1 isThetaTriangle_scaled_example44.2.2.2.1
  refine ⟨by dsimp [U]; positivity, hUV,
    hT.lt_of_s_nonpos isRationalCosinePair_two_neg_one (by omega), hT,
    (by convert div_notMem_range_rat (by decide : 0 < 6) not_isSquare_six (a := 150778555726344)
          (b := -18012481240061) (d := 7025282848050) (by norm_num) (by norm_num) using 2
        dsimp [W, g]; push_cast; ring),
    (by convert div_mul_ratSqrtGen_notMem_range_rat not_isSquare_six (a := 150778555726344)
          (b := -18012481240061) (d := 7025282848050) (by norm_num) (by norm_num) using 2
        dsimp [W, g]; push_cast; ring),
    h₁, h₂, ⟨hUV, hT⟩, ?_⟩
  set Q := thetaTriangleToDoublePoint (Real.ratSqrtSubfield 6)
    isRationalCosinePair_two_neg_one ⟨(U, V, W), hUV, hT⟩
  have hx_ne : (254659 / 14280 : Real.ratSqrtSubfield 6) ^ 2 / 4 ≠ (469 * g / 30) ^ 2 / 4 := by
    intro h; rw [mul_div_right_comm, mul_pow] at h; simp only [g, ratSqrtGen_sq] at h
    norm_num at h
  obtain ⟨hsum_ne, hsum_x, hsum_y⟩ := add_coords_thetaTriangleToDoublePoint
    isRationalCosinePair_two_neg_one ⟨(544 / 105, 1995 / 136, 254659 / 14280), h₁⟩
    ⟨(5 * g / 6, 76 * g / 5, 469 * g / 30), h₂⟩ hx_ne
    (ℓ := -9780470064206171 / 6688069271343600 + 11014862978392 * g / 1170880474675)
    (x₃ := W ^ 2 / 4) (y₃ := W * (V ^ 2 - U ^ 2) / 8)
    (by dsimp [g]; ring_nf; simp_rw [ratSqrtGen_cubed, ratSqrtGen_sq]; ring)
    (by dsimp [W, g]; ring_nf; simp_rw [ratSqrtGen_sq]; ring)
    (by dsimp [U, V, W, g]; ring_nf; simp_rw [ratSqrtGen_cubed, ratSqrtGen_sq]; ring)
  exact ⟨Point.eq_of_coords Q.2.2.1 hsum_ne
    (by rw [hsum_x, thetaTriangleToDoublePoint_def, xCoord_two_nsmul_thetaTriangleLift])
    (by rw [hsum_y, thetaTriangleToDoublePoint_def, yCoord_two_nsmul_thetaTriangleLift]),
    (thetaTriangle_doublePoint_roundtrip isRationalCosinePair_two_neg_one (by decide)
      hUV hT rfl rfl).2.2⟩

end Papers.arxiv_1412_3258

end
