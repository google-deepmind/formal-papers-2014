module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali S. Janfada and Sajad Salami,
"On $\theta$-congruent numbers on real quadratic number fields", arXiv:1412.3258 (v1),
https://arxiv.org/abs/1412.3258. Original paper copyright (c) 2014 the author(s), licensed
under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import PaperLib.NumberTheory.Real.QuadraticSubfield
public import PaperLib.NumberTheory.Divisor.SquarefreeCore
public import Mathlib.Algebra.Order.Field.Subfield
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.NumberTheory.NumberField.Basic

/-!
# Real Quadratic Subfield API, $\theta$-Triangles, and $\theta$-Congruent Number Curves

This module develops the foundational algebraic and geometric objects for studying
$\theta$-congruent numbers over real quadratic number fields $\mathbb{K} = \mathbb{Q}(\sqrt{m})$
(`arXiv:1412.3258v1`):

1. **Real quadratic field infrastructure (`Real.ratSqrtSubfield`)**: canonical square-root
   generator `ratSqrtGen`, bundled `ℚ`-algebra Galois conjugation `ratSqrtConjAlgEquiv`,
   exhaustion of `Gal(ℚ(√d)/ℚ)`, fixed and anti-fixed rational-subspace characterizations, explicit
   `Fin 2` `ℚ`-basis `![1, √d]`, `Module.finrank = 2`, `NumberField` and
   `Algebra.IsQuadraticExtension` instances/theorems, and characterization of natural numbers that
   become squares in `ℚ(√m)`.
2. **Rational-cosine angles, $\theta$-triangles, and $\theta$-congruent numbers**: coprime integer
   pairs `(r, s)` parameterizing angles $\theta = \arccos(s / r) \in (0, \pi)$ with rational cosine,
   algebraic $\theta$-triangles `(U, V, W)` over ordered fields with Euclidean Law of Cosines,
   strict triangle inequalities, area formula $\frac{1}{2} U V \sin\theta = n\sqrt{r^2 - s^2}$,
   the predicate `IsThetaCongruentOver`, scaling laws, and the four quadratic
   triangle types (`IsThetaTriangleType1`–`IsThetaTriangleType4`).
3. **The $\theta$-congruent number elliptic curve**: the Weierstrass curve
   `thetaCongruentCurve r s n` over `ℚ` given by
   $y^2 = x(x + (r + s)n)(x - (r - s)n)$, its factored affine equation over `ℚ` and any
   characteristic-zero field extension, its discriminant $64 r^2 (r^2 - s^2)^2 n^6$, and
   nonsingularity (`WeierstrassCurve.IsElliptic`).

## Main declarations

* `not_isSquare_of_one_lt_of_squarefree`, `ratSqrtGen`, `ratSqrtConjAlgEquiv`,
  `algEquiv_ratSqrtSubfield_eq_refl_or_conj`, `zpowers_ratSqrtConjAlgEquiv_eq_top`,
  `eq_ratSqrtConjAlgEquiv_of_zpowers_eq_top`: generator and Galois automorphism API for
  `Real.ratSqrtSubfield`.
* `ratSqrtConjAlgEquiv_eq_self_iff`, `ratSqrtConjAlgEquiv_eq_neg_iff`,
  `mem_range_or_mul_ratSqrtGen_mem_range_of_sq_mem_range`: rational and pure-surd subspace
  criteria under Galois conjugation.
* `ratSqrtBasis`, `finrank_ratSqrtSubfield`, `finiteDimensional_ratSqrtSubfield`,
  `numberField_ratSqrtSubfield`, `isQuadraticExtension_ratSqrtSubfield`,
  `isSquare_natCast_ratSqrtSubfield_iff`, `not_isSquare_of_lt_zero_ratSqrtSubfield`:
  dimension, number-field structure, and square classification in `Real.ratSqrtSubfield`.
* `IsRationalCosinePair`, `IsThetaTriangle`,
  `IsThetaCongruentOver`: rational-cosine pairs, $\theta$-triangles, and
  $\theta$-congruent numbers over ordered fields.
* `IsThetaTriangleType1`, `IsThetaTriangleType2`,
  `IsThetaTriangleType3`, `IsThetaTriangleType4`: the four
  Galois/rationality types of $(\mathbb{Q}(\sqrt{m}), \theta, n)$-triangles.
* `thetaCongruentCurve`, `equation_thetaCongruentCurve_iff`,
  `equation_baseChange_thetaCongruentCurve_iff`,
  `Δ_thetaCongruentCurve`, `isElliptic_thetaCongruentCurve`,
  `isElliptic_baseChange_thetaCongruentCurve`: the $\theta$-congruent number
  elliptic curve $E_{n,\theta}$ and its discriminant and smoothness.

## Source correspondence

`main.tex` (`arXiv:1412.3258v1`):

- Section 1 (`\label{Intro}`, lines 99–121): `ratSqrtGen`, `ratSqrtConjAlgEquiv`,
  `IsRationalCosinePair`, `IsThetaTriangle`,
  `IsThetaCongruentOver`, `thetaCongruentCurve`.
- Section 1 (`\label{th2}`, lines 139–151): `IsThetaTriangleType1`,
  `IsThetaTriangleType2`, `IsThetaTriangleType3`,
  `IsThetaTriangleType4`.
- Section 2 (`\label{rem1}`, lines 272–278): base-change and scaling infrastructure for
  $E_{n,\theta}$ and $(\mathbb{K}, \theta, n)$-triangles.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1412_3258

section RealQuadraticSubfield

open Real

/-- Every square-free natural number strictly greater than `1` is not a square in `ℕ`. -/
theorem not_isSquare_of_one_lt_of_squarefree {m : ℕ} (hm : 1 < m) (hsq : Squarefree m) :
    ¬ IsSquare m := by
  rintro ⟨k, rfl⟩
  have hk : k = 1 := Nat.isUnit_iff.mp (hsq k dvd_rfl)
  subst hk
  omega

/-- The canonical square-root generator `√m` inside `Real.ratSqrtSubfield m`. -/
noncomputable def ratSqrtGen (m : ℕ) : ratSqrtSubfield m :=
  ⟨√(m : ℝ), mem_ratSqrtSubfield.mpr (isRatSqrt_sqrt m)⟩

/-- Definitional unfolding of `ratSqrtGen`. -/
theorem ratSqrtGen_def (m : ℕ) :
    ratSqrtGen m = ⟨√(m : ℝ), mem_ratSqrtSubfield.mpr (isRatSqrt_sqrt m)⟩ := by
  rfl

/-- Coercing `ratSqrtGen m` to `ℝ` yields `√(m : ℝ)`. -/
@[simp]
theorem coe_ratSqrtGen (m : ℕ) : ((ratSqrtGen m : ratSqrtSubfield m) : ℝ) = √(m : ℝ) := by
  rfl

/-- Squaring `ratSqrtGen m` in `Real.ratSqrtSubfield m` gives the natural cast `m`. -/
@[simp]
theorem ratSqrtGen_sq (m : ℕ) : (ratSqrtGen m) ^ 2 = (m : ratSqrtSubfield m) :=
  Subtype.ext <| by
    change (√(m : ℝ)) ^ 2 = (m : ℝ)
    exact Real.sq_sqrt m.cast_nonneg

/-- When `0 < m`, the generator `ratSqrtGen m` is strictly positive in
`Real.ratSqrtSubfield m`. -/
theorem ratSqrtGen_pos {m : ℕ} (hm : 0 < m) : 0 < ratSqrtGen m := by
  change (0 : ℝ) < √(m : ℝ)
  exact Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)

/-- When `0 < m`, the generator `ratSqrtGen m` is nonzero in `Real.ratSqrtSubfield m`. -/
theorem ratSqrtGen_ne_zero {m : ℕ} (hm : 0 < m) : ratSqrtGen m ≠ 0 :=
  (ratSqrtGen_pos hm).ne'

/-- Bundled involutive `ℚ`-algebra Galois conjugation on `Real.ratSqrtSubfield d` when
`¬ IsSquare d`. -/
noncomputable def ratSqrtConjAlgEquiv {d : ℕ} (hd : ¬ IsSquare d) :
    ratSqrtSubfield d ≃ₐ[ℚ] ratSqrtSubfield d :=
  AlgEquiv.ofRingEquiv (f := ratSqrtConjEquiv hd) fun q ↦ by simp

/-- Underlying `RingEquiv` characterization of `ratSqrtConjAlgEquiv`. -/
theorem ratSqrtConjAlgEquiv_def {d : ℕ} (hd : ¬ IsSquare d) :
    (ratSqrtConjAlgEquiv hd : ratSqrtSubfield d ≃+* ratSqrtSubfield d) = ratSqrtConjEquiv hd := by
  rfl

/-- Coercion to `ℝ` of `ratSqrtConjAlgEquiv hd x` equals
`(mem_ratSqrtSubfield.mp x.2).conj`. -/
@[simp]
theorem ratSqrtConjAlgEquiv_apply_coe {d : ℕ} (hd : ¬ IsSquare d) (x : ratSqrtSubfield d) :
    ((ratSqrtConjAlgEquiv hd x : ratSqrtSubfield d) : ℝ) = (mem_ratSqrtSubfield.mp x.2).conj :=
  ratSqrtConjEquiv_apply_coe hd x

/-- Applying `ratSqrtConjAlgEquiv hd` twice is the identity on `Real.ratSqrtSubfield d`. -/
@[simp]
theorem ratSqrtConjAlgEquiv_apply_apply {d : ℕ} (hd : ¬ IsSquare d) (x : ratSqrtSubfield d) :
    ratSqrtConjAlgEquiv hd (ratSqrtConjAlgEquiv hd x) = x :=
  ratSqrtConjEquiv_apply_apply hd x

/-- `ratSqrtConjAlgEquiv hd` is equal to its own inverse. -/
@[simp]
theorem ratSqrtConjAlgEquiv_symm {d : ℕ} (hd : ¬ IsSquare d) :
    (ratSqrtConjAlgEquiv hd).symm = ratSqrtConjAlgEquiv hd :=
  AlgEquiv.ext fun x ↦
    (ratSqrtConjAlgEquiv hd).symm_apply_eq.mpr (ratSqrtConjAlgEquiv_apply_apply hd x).symm

/-- `ratSqrtConjAlgEquiv hd` fixes rational casts in `Real.ratSqrtSubfield d`. -/
theorem ratSqrtConjAlgEquiv_ratCast {d : ℕ} (hd : ¬ IsSquare d) (q : ℚ) :
    ratSqrtConjAlgEquiv hd (q : ratSqrtSubfield d) = (q : ratSqrtSubfield d) :=
  map_ratCast (ratSqrtConjAlgEquiv hd) q

/-- `ratSqrtConjAlgEquiv hd` fixes natural-number casts in `Real.ratSqrtSubfield d`. -/
theorem ratSqrtConjAlgEquiv_natCast {d : ℕ} (hd : ¬ IsSquare d) (n : ℕ) :
    ratSqrtConjAlgEquiv hd (n : ratSqrtSubfield d) = (n : ratSqrtSubfield d) :=
  map_natCast (ratSqrtConjAlgEquiv hd) n

/-- `ratSqrtConjAlgEquiv hd` fixes integer casts in `Real.ratSqrtSubfield d`. -/
theorem ratSqrtConjAlgEquiv_intCast {d : ℕ} (hd : ¬ IsSquare d) (z : ℤ) :
    ratSqrtConjAlgEquiv hd (z : ratSqrtSubfield d) = (z : ratSqrtSubfield d) :=
  map_intCast (ratSqrtConjAlgEquiv hd) z

/-- When `¬ IsSquare d`, `ratSqrtConjAlgEquiv hd` negates `ratSqrtGen d`. -/
@[simp]
theorem ratSqrtConjAlgEquiv_ratSqrtGen {d : ℕ} (hd : ¬ IsSquare d) :
    ratSqrtConjAlgEquiv hd (ratSqrtGen d) = -ratSqrtGen d :=
  ratSqrtConjEquiv_sqrt hd

private lemma ratSqrtSubfield_eq_ratCast_add_mul_ratSqrtGen {d : ℕ} (x : ratSqrtSubfield d) :
    ∃ a b : ℚ, x = (a : ratSqrtSubfield d) + (b : ratSqrtSubfield d) * ratSqrtGen d := by
  obtain ⟨a, b, hx⟩ := isRatSqrt_iff.mp (mem_ratSqrtSubfield.mp x.2)
  exact ⟨a, b, Subtype.ext hx⟩

/-- When `¬ IsSquare d`, Galois conjugation `ratSqrtConjAlgEquiv hd` is distinct from the
identity automorphism `AlgEquiv.refl`. -/
theorem ratSqrtConjAlgEquiv_ne_refl {d : ℕ} (hd : ¬ IsSquare d) :
    ratSqrtConjAlgEquiv hd ≠ AlgEquiv.refl := by
  intro h
  have hgen : ratSqrtConjAlgEquiv hd (ratSqrtGen d) = ratSqrtGen d := by
    rw [h]
    rfl
  rw [ratSqrtConjAlgEquiv_ratSqrtGen hd] at hgen
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ hd (h0 ▸ ⟨0, rfl⟩)
  have hpos : 0 < ratSqrtGen d := ratSqrtGen_pos hd_pos
  linarith

/-- Every `ℚ`-algebra automorphism of `Real.ratSqrtSubfield d` (for `¬ IsSquare d`) is either the
identity `AlgEquiv.refl` or Galois conjugation `ratSqrtConjAlgEquiv hd`. -/
theorem algEquiv_ratSqrtSubfield_eq_refl_or_conj {d : ℕ} (hd : ¬ IsSquare d)
    (τ : ratSqrtSubfield d ≃ₐ[ℚ] ratSqrtSubfield d) :
    τ = AlgEquiv.refl ∨ τ = ratSqrtConjAlgEquiv hd := by
  have hsq : (τ (ratSqrtGen d)) ^ 2 = (ratSqrtGen d) ^ 2 := by
    rw [← map_pow, ratSqrtGen_sq, map_natCast]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · left
    ext x
    obtain ⟨a, b, rfl⟩ := ratSqrtSubfield_eq_ratCast_add_mul_ratSqrtGen x
    simp [hpos]
  · right
    ext x
    obtain ⟨a, b, rfl⟩ := ratSqrtSubfield_eq_ratCast_add_mul_ratSqrtGen x
    simp [hneg]

/-- When `¬ IsSquare d`, the cyclic subgroup generated by `ratSqrtConjAlgEquiv hd` is the full
Galois group `⊤` of `Real.ratSqrtSubfield d` over `ℚ`. -/
theorem zpowers_ratSqrtConjAlgEquiv_eq_top {d : ℕ} (hd : ¬ IsSquare d) :
    Subgroup.zpowers (ratSqrtConjAlgEquiv hd) = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro τ
  rcases algEquiv_ratSqrtSubfield_eq_refl_or_conj hd τ with rfl | rfl
  · exact ⟨0, rfl⟩
  · exact Subgroup.mem_zpowers (ratSqrtConjAlgEquiv hd)

/-- When `¬ IsSquare d`, `ratSqrtConjAlgEquiv hd` is the unique generator of the Galois group
`Real.ratSqrtSubfield d ≃ₐ[ℚ] Real.ratSqrtSubfield d`. -/
theorem eq_ratSqrtConjAlgEquiv_of_zpowers_eq_top {d : ℕ} (hd : ¬ IsSquare d)
    {σ : ratSqrtSubfield d ≃ₐ[ℚ] ratSqrtSubfield d} (hσ : Subgroup.zpowers σ = ⊤) :
    σ = ratSqrtConjAlgEquiv hd := by
  rcases algEquiv_ratSqrtSubfield_eq_refl_or_conj hd σ with rfl | rfl
  · exfalso
    have hmem : ratSqrtConjAlgEquiv hd ∈ Subgroup.zpowers (1 : ratSqrtSubfield d ≃ₐ[ℚ] _) := by
      change ratSqrtConjAlgEquiv hd ∈ Subgroup.zpowers AlgEquiv.refl
      rw [hσ]
      trivial
    rw [Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at hmem
    exact ratSqrtConjAlgEquiv_ne_refl hd hmem
  · rfl

/-- When `¬ IsSquare d`, an element of `Real.ratSqrtSubfield d` is fixed by
`ratSqrtConjAlgEquiv hd` if and only if it belongs to `ℚ`. -/
theorem ratSqrtConjAlgEquiv_eq_self_iff {d : ℕ} (hd : ¬ IsSquare d) (x : ratSqrtSubfield d) :
    ratSqrtConjAlgEquiv hd x = x ↔ x ∈ Set.range (algebraMap ℚ (ratSqrtSubfield d)) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨a, b, rfl⟩ := ratSqrtSubfield_eq_ratCast_add_mul_ratSqrtGen x
    have hcoe : (a : ℝ) + ((-b : ℚ) : ℝ) * √(d : ℝ) = (a : ℝ) + (b : ℝ) * √(d : ℝ) := by
      have h' : ((ratSqrtConjAlgEquiv hd ((a : ratSqrtSubfield d) +
          (b : ratSqrtSubfield d) * ratSqrtGen d) : ratSqrtSubfield d) : ℝ) =
          (((a : ratSqrtSubfield d) + (b : ratSqrtSubfield d) * ratSqrtGen d :
            ratSqrtSubfield d) : ℝ) := congrArg Subtype.val h
      simpa [sub_eq_add_neg] using h'
    have hb : -b = b := ((rat_add_rat_mul_sqrt_natCast_eq_iff hd).mp hcoe).2
    have hb0 : b = 0 := by linarith
    refine ⟨a, ?_⟩
    simp [hb0]
  · rintro ⟨q, rfl⟩
    exact (ratSqrtConjAlgEquiv hd).commutes q

/-- When `¬ IsSquare d`, an element `x` of `Real.ratSqrtSubfield d` satisfies
`ratSqrtConjAlgEquiv hd x = -x` if and only if `x * ratSqrtGen d` belongs to `ℚ`. -/
theorem ratSqrtConjAlgEquiv_eq_neg_iff {d : ℕ} (hd : ¬ IsSquare d) (x : ratSqrtSubfield d) :
    ratSqrtConjAlgEquiv hd x = -x ↔
      x * ratSqrtGen d ∈ Set.range (algebraMap ℚ (ratSqrtSubfield d)) := by
  rw [← ratSqrtConjAlgEquiv_eq_self_iff hd (x * ratSqrtGen d), map_mul,
    ratSqrtConjAlgEquiv_ratSqrtGen hd, mul_neg]
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ hd (h0 ▸ ⟨0, rfl⟩)
  have hne : ratSqrtGen d ≠ 0 := ratSqrtGen_ne_zero hd_pos
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h]
    ring
  · exact eq_neg_of_add_eq_zero_left <| mul_right_cancel₀ hne <| by
      linear_combination -h

/-- Explicit `ℚ`-basis `![1, ratSqrtGen d]` of `Real.ratSqrtSubfield d` when `¬ IsSquare d`. -/
noncomputable def ratSqrtBasis {d : ℕ} (hd : ¬ IsSquare d) :
    Module.Basis (Fin 2) ℚ (ratSqrtSubfield d) :=
  Module.Basis.ofEquivFun
    { toFun := fun x i ↦
        if i = 0 then (mem_ratSqrtSubfield.mp x.2).ratPart
        else (mem_ratSqrtSubfield.mp x.2).sqrtPart
      invFun := fun f ↦ (f 0 : ratSqrtSubfield d) + (f 1 : ratSqrtSubfield d) * ratSqrtGen d
      left_inv := fun x ↦ Subtype.ext <| by
        simpa using (mem_ratSqrtSubfield.mp x.2).ratPart_add_sqrtPart_mul_sqrt
      right_inv := fun f ↦ by
        ext i
        let z : ratSqrtSubfield d :=
          (f 0 : ratSqrtSubfield d) + (f 1 : ratSqrtSubfield d) * ratSqrtGen d
        have hdecomp : (z : ℝ) = (f 0 : ℝ) + (f 1 : ℝ) * √(d : ℝ) := by
          simp [z]
        fin_cases i
        · simpa [z] using (mem_ratSqrtSubfield.mp z.2).ratPart_eq_of_eq hd hdecomp
        · simpa [z] using (mem_ratSqrtSubfield.mp z.2).sqrtPart_eq_of_eq hd hdecomp
      map_add' := fun x y ↦ by
        ext i
        let a₁ := (mem_ratSqrtSubfield.mp x.2).ratPart
        let b₁ := (mem_ratSqrtSubfield.mp x.2).sqrtPart
        let a₂ := (mem_ratSqrtSubfield.mp y.2).ratPart
        let b₂ := (mem_ratSqrtSubfield.mp y.2).sqrtPart
        have hx : (x : ℝ) = (a₁ : ℝ) + (b₁ : ℝ) * √(d : ℝ) :=
          (mem_ratSqrtSubfield.mp x.2).ratPart_add_sqrtPart_mul_sqrt.symm
        have hy : (y : ℝ) = (a₂ : ℝ) + (b₂ : ℝ) * √(d : ℝ) :=
          (mem_ratSqrtSubfield.mp y.2).ratPart_add_sqrtPart_mul_sqrt.symm
        have hxy : ((x + y : ratSqrtSubfield d) : ℝ) =
            ((a₁ + a₂ : ℚ) : ℝ) + ((b₁ + b₂ : ℚ) : ℝ) * √(d : ℝ) := by
          calc ((x + y : ratSqrtSubfield d) : ℝ) = (x : ℝ) + (y : ℝ) := rfl
            _ = ((a₁ : ℝ) + (b₁ : ℝ) * √(d : ℝ)) + ((a₂ : ℝ) + (b₂ : ℝ) * √(d : ℝ)) := by
              rw [hx, hy]
            _ = ((a₁ + a₂ : ℚ) : ℝ) + ((b₁ + b₂ : ℚ) : ℝ) * √(d : ℝ) := by
              push_cast
              ring
        fin_cases i
        · simpa [a₁, a₂] using (mem_ratSqrtSubfield.mp (x + y).2).ratPart_eq_of_eq hd hxy
        · simpa [b₁, b₂] using (mem_ratSqrtSubfield.mp (x + y).2).sqrtPart_eq_of_eq hd hxy
      map_smul' := fun q x ↦ by
        ext i
        let a := (mem_ratSqrtSubfield.mp x.2).ratPart
        let b := (mem_ratSqrtSubfield.mp x.2).sqrtPart
        have hx : (x : ℝ) = (a : ℝ) + (b : ℝ) * √(d : ℝ) :=
          (mem_ratSqrtSubfield.mp x.2).ratPart_add_sqrtPart_mul_sqrt.symm
        have hqx : ((q • x : ratSqrtSubfield d) : ℝ) =
            ((q * a : ℚ) : ℝ) + ((q * b : ℚ) : ℝ) * √(d : ℝ) := by
          calc ((q • x : ratSqrtSubfield d) : ℝ) = (q : ℝ) * (x : ℝ) := rfl
            _ = (q : ℝ) * ((a : ℝ) + (b : ℝ) * √(d : ℝ)) := by rw [hx]
            _ = ((q * a : ℚ) : ℝ) + ((q * b : ℚ) : ℝ) * √(d : ℝ) := by
              push_cast
              ring
        fin_cases i
        · simpa [a] using (mem_ratSqrtSubfield.mp (q • x).2).ratPart_eq_of_eq hd hqx
        · simpa [b] using (mem_ratSqrtSubfield.mp (q • x).2).sqrtPart_eq_of_eq hd hqx }

/-- The zeroth vector of `ratSqrtBasis hd` is `1`. -/
@[simp]
theorem ratSqrtBasis_zero {d : ℕ} (hd : ¬ IsSquare d) : ratSqrtBasis hd 0 = 1 := by
  rw [ratSqrtBasis, Module.Basis.coe_ofEquivFun]
  simp

/-- The first vector of `ratSqrtBasis hd` is `ratSqrtGen d`. -/
@[simp]
theorem ratSqrtBasis_one {d : ℕ} (hd : ¬ IsSquare d) : ratSqrtBasis hd 1 = ratSqrtGen d := by
  rw [ratSqrtBasis, Module.Basis.coe_ofEquivFun]
  simp

/-- When `¬ IsSquare d`, the `ℚ`-vector-space dimension `Module.finrank ℚ (Real.ratSqrtSubfield d)`
equals `2`. -/
theorem finrank_ratSqrtSubfield {d : ℕ} (hd : ¬ IsSquare d) :
    Module.finrank ℚ (ratSqrtSubfield d) = 2 := by
  rw [Module.finrank_eq_card_basis (ratSqrtBasis hd), Fintype.card_fin]

/-- When `¬ IsSquare d`, `Real.ratSqrtSubfield d` is finite-dimensional over `ℚ`. -/
theorem finiteDimensional_ratSqrtSubfield {d : ℕ} (hd : ¬ IsSquare d) :
    FiniteDimensional ℚ (ratSqrtSubfield d) :=
  Module.Finite.of_basis (ratSqrtBasis hd)

/-- When `¬ IsSquare d`, `Real.ratSqrtSubfield d` is an algebraic number field. -/
theorem numberField_ratSqrtSubfield {d : ℕ} (hd : ¬ IsSquare d) :
    NumberField (ratSqrtSubfield d) :=
  { to_charZero := inferInstance
    to_finiteDimensional := finiteDimensional_ratSqrtSubfield hd }

/-- When `¬ IsSquare d`, `Real.ratSqrtSubfield d` is a quadratic algebra extension of `ℚ`. -/
theorem isQuadraticExtension_ratSqrtSubfield {d : ℕ} (hd : ¬ IsSquare d) :
    Algebra.IsQuadraticExtension ℚ (ratSqrtSubfield d) :=
  { finrank_eq_two' := finrank_ratSqrtSubfield hd }

private lemma eq_of_squarefree_of_mul_eq_sq {a b c : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (h : a * b = c ^ 2) : a = b := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact mul_ne_zero ha.ne_zero hb.ne_zero (by simpa using h)
  refine Nat.dvd_antisymm ?_ ?_
  · rw [← Nat.factorization_le_iff_dvd ha.ne_zero hb.ne_zero]
    intro p
    have hp := congrArg (fun n : ℕ ↦ n.factorization p) h
    simp only [Nat.factorization_mul ha.ne_zero hb.ne_zero, Nat.factorization_pow,
      Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hp
    have ha1 := ha.natFactorization_le_one p
    have hb1 := hb.natFactorization_le_one p
    omega
  · rw [← Nat.factorization_le_iff_dvd hb.ne_zero ha.ne_zero]
    intro p
    have hp := congrArg (fun n : ℕ ↦ n.factorization p) h
    simp only [Nat.factorization_mul ha.ne_zero hb.ne_zero, Nat.factorization_pow,
      Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hp
    have ha1 := ha.natFactorization_le_one p
    have hb1 := hb.natFactorization_le_one p
    omega

/-- For a square-free natural number `m > 1` and a positive natural number `N`, the cast `(N : _)`
is a square in `Real.ratSqrtSubfield m` if and only if `PaperLib.Nat.sqfreeCore N` equals `1` or
`m`. -/
theorem isSquare_natCast_ratSqrtSubfield_iff {m N : ℕ} (hm : 1 < m) (hsq : Squarefree m)
    (hN : 0 < N) :
    IsSquare (N : ratSqrtSubfield m) ↔
      PaperLib.Nat.sqfreeCore N = 1 ∨ PaperLib.Nat.sqfreeCore N = m := by
  have hm_nsq : ¬ IsSquare m := not_isSquare_of_one_lt_of_squarefree hm hsq
  have hsqrt_iff : IsSquare (N : ratSqrtSubfield m) ↔ √(N : ℝ) ∈ ratSqrtSubfield m := by
    refine ⟨?_, fun hmem ↦ ⟨⟨√(N : ℝ), hmem⟩, Subtype.ext ?_⟩⟩
    · rintro ⟨x, hx⟩
      have hxR : (x : ℝ) ^ 2 = (N : ℝ) := by
        calc (x : ℝ) ^ 2 = ((x * x : ratSqrtSubfield m) : ℝ) := by simp [sq]
          _ = (N : ℝ) := by rw [← hx]; rfl
      have hsqx : √((x : ℝ) ^ 2) = √(N : ℝ) := congrArg Real.sqrt hxR
      rw [Real.sqrt_sq_eq_abs] at hsqx
      rcases abs_cases (x : ℝ) with ⟨habs, _⟩ | ⟨habs, _⟩
      · rw [← hsqx, habs]
        exact x.2
      · rw [← hsqx, habs]
        exact neg_mem x.2
    · change (N : ℝ) = √(N : ℝ) * √(N : ℝ)
      exact (Real.mul_self_sqrt N.cast_nonneg).symm
  rw [hsqrt_iff, sqrt_natCast_mem_ratSqrtSubfield_iff hm_nsq]
  refine ⟨?_, ?_⟩
  · have hb : 0 < PaperLib.Nat.sqfreeRoot N := PaperLib.Nat.sqfreeRoot_pos hN
    have ha : Squarefree (PaperLib.Nat.sqfreeCore N) := PaperLib.Nat.squarefree_sqfreeCore N
    have hfac : (PaperLib.Nat.sqfreeRoot N) ^ 2 * PaperLib.Nat.sqfreeCore N = N :=
      PaperLib.Nat.sqfreeRoot_sq_mul_sqfreeCore N
    rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · left
      have heq : (PaperLib.Nat.sqfreeRoot N) ^ 2 * PaperLib.Nat.sqfreeCore N = k ^ 2 * 1 := by
        rw [hfac, hk, sq, mul_one]
      exact PaperLib.Nat.sq_mul_squarefree_unique_right ha squarefree_one hb heq
    · right
      have hdvd : (PaperLib.Nat.sqfreeRoot N) ^ 2 ∣ k ^ 2 * 1 := by
        refine ⟨m * PaperLib.Nat.sqfreeCore N, ?_⟩
        calc k ^ 2 * 1 = k * k := by ring
          _ = m * N := hk.symm
          _ = m * ((PaperLib.Nat.sqfreeRoot N) ^ 2 * PaperLib.Nat.sqfreeCore N) := by rw [hfac]
          _ = (PaperLib.Nat.sqfreeRoot N) ^ 2 * (m * PaperLib.Nat.sqfreeCore N) := by ring
      obtain ⟨c, hc⟩ := PaperLib.Nat.dvd_of_sq_dvd_sq_mul_of_squarefree squarefree_one hdvd
      have hmac : m * PaperLib.Nat.sqfreeCore N = c ^ 2 := by
        apply Nat.eq_of_mul_eq_mul_left (pow_pos hb 2)
        calc (PaperLib.Nat.sqfreeRoot N) ^ 2 * (m * PaperLib.Nat.sqfreeCore N)
          _ = m * ((PaperLib.Nat.sqfreeRoot N) ^ 2 * PaperLib.Nat.sqfreeCore N) := by ring
          _ = m * N := by rw [hfac]
          _ = k * k := hk
          _ = (PaperLib.Nat.sqfreeRoot N * c) * (PaperLib.Nat.sqfreeRoot N * c) := by rw [hc]
          _ = (PaperLib.Nat.sqfreeRoot N) ^ 2 * c ^ 2 := by ring
      exact (eq_of_squarefree_of_mul_eq_sq hsq ha hmac).symm
  · rintro (h1 | hm_eq)
    · left
      refine ⟨PaperLib.Nat.sqfreeRoot N, ?_⟩
      calc N = (PaperLib.Nat.sqfreeRoot N) ^ 2 * PaperLib.Nat.sqfreeCore N :=
            (PaperLib.Nat.sqfreeRoot_sq_mul_sqfreeCore N).symm
        _ = PaperLib.Nat.sqfreeRoot N * PaperLib.Nat.sqfreeRoot N := by rw [h1]; ring
    · right
      refine ⟨m * PaperLib.Nat.sqfreeRoot N, ?_⟩
      calc m * N = m * ((PaperLib.Nat.sqfreeRoot N) ^ 2 * PaperLib.Nat.sqfreeCore N) := by
            rw [PaperLib.Nat.sqfreeRoot_sq_mul_sqfreeCore N]
        _ = (m * PaperLib.Nat.sqfreeRoot N) * (m * PaperLib.Nat.sqfreeRoot N) := by rw [hm_eq]; ring

/-- Every strictly negative element of `Real.ratSqrtSubfield d` is not a square in
`Real.ratSqrtSubfield d`. -/
theorem not_isSquare_of_lt_zero_ratSqrtSubfield {d : ℕ} {x : ratSqrtSubfield d} (hx : x < 0) :
    ¬ IsSquare x := by
  rintro ⟨y, rfl⟩
  exact hx.not_ge (mul_self_nonneg y)

/-- When `¬ IsSquare d`, if `x ^ 2` lies in `ℚ` inside `Real.ratSqrtSubfield d`, then either `x`
lies in `ℚ` or `x * ratSqrtGen d` lies in `ℚ`. -/
theorem mem_range_or_mul_ratSqrtGen_mem_range_of_sq_mem_range {d : ℕ} (hd : ¬ IsSquare d)
    {x : ratSqrtSubfield d} (h : x ^ 2 ∈ Set.range (algebraMap ℚ (ratSqrtSubfield d))) :
    x ∈ Set.range (algebraMap ℚ (ratSqrtSubfield d)) ∨
      x * ratSqrtGen d ∈ Set.range (algebraMap ℚ (ratSqrtSubfield d)) := by
  have hsq : (ratSqrtConjAlgEquiv hd x) ^ 2 = x ^ 2 := by
    rw [← map_pow, (ratSqrtConjAlgEquiv_eq_self_iff hd (x ^ 2)).mpr h]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · exact Or.inl ((ratSqrtConjAlgEquiv_eq_self_iff hd x).mp hpos)
  · exact Or.inr ((ratSqrtConjAlgEquiv_eq_neg_iff hd x).mp hneg)

end RealQuadraticSubfield

section ThetaCongruent

open WeierstrassCurve

/-! ### Rational-Cosine Angles -/

/-- Predicate on integer pairs `(r, s)` parameterizing a non-right rational cosine `cos θ = s / r`
with `0 < |s| < r` and `IsCoprime r s`. -/
def IsRationalCosinePair (r s : ℤ) : Prop :=
  0 < |s| ∧ |s| < r ∧ IsCoprime r s

/-- Definitional unfolding of `IsRationalCosinePair`. -/
theorem isRationalCosinePair_def (r s : ℤ) :
    IsRationalCosinePair r s ↔ 0 < |s| ∧ |s| < r ∧ IsCoprime r s := by
  rfl

/-- Characterization of `IsRationalCosinePair`. -/
@[simp, grind =]
theorem isRationalCosinePair_iff {r s : ℤ} :
    IsRationalCosinePair r s ↔ 0 < |s| ∧ |s| < r ∧ IsCoprime r s := by
  rfl

/-- For any rational-cosine pair `(r, s)`, the denominator `r` is strictly positive. -/
theorem IsRationalCosinePair.r_pos {r s : ℤ} (h : IsRationalCosinePair r s) : 0 < r :=
  lt_trans h.1 h.2.1

/-- For any rational-cosine pair `(r, s)`, `r + s` is strictly positive. -/
theorem IsRationalCosinePair.r_add_s_pos {r s : ℤ} (h : IsRationalCosinePair r s) : 0 < r + s := by
  have hs := abs_lt.mp h.2.1
  omega

/-- For any rational-cosine pair `(r, s)`, `r - s` is strictly positive. -/
theorem IsRationalCosinePair.r_sub_s_pos {r s : ℤ} (h : IsRationalCosinePair r s) : 0 < r - s := by
  have hs := abs_lt.mp h.2.1
  omega

/-- For any rational-cosine pair `(r, s)`, the numerator `s` is nonzero. -/
theorem IsRationalCosinePair.s_ne_zero {r s : ℤ} (h : IsRationalCosinePair r s) : s ≠ 0 :=
  abs_pos.mp h.1

/-- For any rational-cosine pair `(r, s)`, `r ^ 2 - s ^ 2` is strictly positive. -/
theorem IsRationalCosinePair.r_sq_sub_s_sq_pos {r s : ℤ} (h : IsRationalCosinePair r s) :
    0 < r ^ 2 - s ^ 2 := by
  have hprod : 0 < (r + s) * (r - s) := mul_pos h.r_add_s_pos h.r_sub_s_pos
  linarith

private lemma IsRationalCosinePair.neg_one_lt_div_and_div_lt_one {r s : ℤ}
    (h : IsRationalCosinePair r s) :
    (-1 : ℝ) < (s : ℝ) / (r : ℝ) ∧ (s : ℝ) / (r : ℝ) < 1 := by
  have hr : (0 : ℝ) < (r : ℝ) := Int.cast_pos.mpr h.r_pos
  obtain ⟨hs1, hs2⟩ := abs_lt.mp h.2.1
  have hs1R : -(r : ℝ) < (s : ℝ) := by exact_mod_cast hs1
  have hs2R : (s : ℝ) < (r : ℝ) := by exact_mod_cast hs2
  exact ⟨(lt_div_iff₀ hr).mpr (by linarith), (div_lt_one hr).mpr hs2R⟩

/-- For any rational-cosine pair `(r, s)`, the angle `arccos (s / r)` lies strictly between `0`
and `π`. -/
theorem IsRationalCosinePair.arccos_div_mem_Ioo {r s : ℤ} (h : IsRationalCosinePair r s) :
    Real.arccos ((s : ℝ) / (r : ℝ)) ∈ Set.Ioo 0 Real.pi := by
  obtain ⟨h1, h2⟩ := h.neg_one_lt_div_and_div_lt_one
  exact ⟨Real.arccos_pos.mpr h2, Real.arccos_lt_pi.mpr h1⟩

/-- For any rational-cosine pair `(r, s)`, `cos (arccos (s / r)) = s / r`. -/
theorem IsRationalCosinePair.cos_arccos_div {r s : ℤ} (h : IsRationalCosinePair r s) :
    Real.cos (Real.arccos ((s : ℝ) / (r : ℝ))) = (s : ℝ) / (r : ℝ) := by
  obtain ⟨h1, h2⟩ := h.neg_one_lt_div_and_div_lt_one
  exact Real.cos_arccos h1.le h2.le

/-- For any rational-cosine pair `(r, s)`, `sin (arccos (s / r)) = √(r ^ 2 - s ^ 2) / r`. -/
theorem IsRationalCosinePair.sin_arccos_div {r s : ℤ} (h : IsRationalCosinePair r s) :
    Real.sin (Real.arccos ((s : ℝ) / (r : ℝ))) = √(((r ^ 2 - s ^ 2 : ℤ) : ℝ)) / (r : ℝ) := by
  have hr : (0 : ℝ) < (r : ℝ) := Int.cast_pos.mpr h.r_pos
  have hsub : (0 : ℝ) ≤ ((r ^ 2 - s ^ 2 : ℤ) : ℝ) := by exact_mod_cast h.r_sq_sub_s_sq_pos.le
  rw [Real.sin_arccos]
  have heq : 1 - ((s : ℝ) / (r : ℝ)) ^ 2 = ((r ^ 2 - s ^ 2 : ℤ) : ℝ) / (r : ℝ) ^ 2 := by
    push_cast
    field_simp
  rw [heq, Real.sqrt_div hsub, Real.sqrt_sq hr.le]

/-! ### $\theta$-Triangles and $\theta$-Congruent Numbers -/

/-- Algebraic `(F, θ, n)`-triangle predicate over a linearly ordered field `F` for a rational
cosine `cos θ = s / r`: positive side lengths `U, V, W` satisfying `U * V = 2 * r * n` and the Law
of Cosines `W ^ 2 = U ^ 2 + V ^ 2 - (2 * s / r) * (U * V)`. -/
def IsThetaTriangle {F : Type*} [Field F] [LinearOrder F]
    (r s : ℤ) (n : ℕ) (U V W : F) : Prop :=
  0 < U ∧ 0 < V ∧ 0 < W ∧ U * V = (2 * r * (n : ℤ) : F) ∧
    W ^ 2 = U ^ 2 + V ^ 2 - (2 * s : F) / (r : F) * (U * V)

/-- Definitional unfolding of `IsThetaTriangle`. -/
theorem isThetaTriangle_def {F : Type*} [Field F] [LinearOrder F]
    (r s : ℤ) (n : ℕ) (U V W : F) :
    IsThetaTriangle r s n U V W ↔
      0 < U ∧ 0 < V ∧ 0 < W ∧ U * V = (2 * r * (n : ℤ) : F) ∧
        W ^ 2 = U ^ 2 + V ^ 2 - (2 * s : F) / (r : F) * (U * V) := by
  rfl

/-- Simp/grind characterization of `IsThetaTriangle`. -/
@[simp, grind =]
theorem isThetaTriangle_iff {F : Type*} [Field F] [LinearOrder F]
    {r s : ℤ} {n : ℕ} {U V W : F} :
    IsThetaTriangle r s n U V W ↔
      0 < U ∧ 0 < V ∧ 0 < W ∧ U * V = (2 * r * (n : ℤ) : F) ∧
        W ^ 2 = U ^ 2 + V ^ 2 - (2 * s : F) / (r : F) * (U * V) := by
  rfl

/-- Swapping the adjacent sides `U` and `V` preserves `IsThetaTriangle`. -/
theorem IsThetaTriangle.symm {F : Type*} [Field F] [LinearOrder F]
    {r s : ℤ} {n : ℕ} {U V W : F} (h : IsThetaTriangle r s n U V W) :
    IsThetaTriangle r s n V U W := by
  rcases h with ⟨hU, hV, hW, hUV, hW2⟩
  refine ⟨hV, hU, hW, ?_, ?_⟩
  · rw [mul_comm, hUV]
  · rw [hW2, mul_comm V U, add_comm (V ^ 2) (U ^ 2)]

/-- Every `θ`-triangle with `IsRationalCosinePair r s` satisfies the strict Euclidean triangle
inequalities `|U - V| < W` and `W < U + V`. -/
theorem IsThetaTriangle.abs_sub_lt_and_lt_add
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {r s : ℤ} {n : ℕ} {U V W : F} (hrs : IsRationalCosinePair r s)
    (h : IsThetaTriangle r s n U V W) :
    |U - V| < W ∧ W < U + V := by
  rcases h with ⟨hU, hV, hW, _, hW2⟩
  have hr : (0 : F) < (r : F) := Int.cast_pos.mpr hrs.r_pos
  have hr_ne : (r : F) ≠ 0 := hr.ne'
  have hrs_sub : (0 : F) < ((r - s : ℤ) : F) := Int.cast_pos.mpr hrs.r_sub_s_pos
  have hrs_add : (0 : F) < ((r + s : ℤ) : F) := Int.cast_pos.mpr hrs.r_add_s_pos
  have hUV_pos : 0 < U * V := mul_pos hU hV
  constructor
  · have hdiff : |U - V| ^ 2 < W ^ 2 := by
      rw [sq_abs, hW2]
      have hid : U ^ 2 + V ^ 2 - (2 * (s : F)) / (r : F) * (U * V) - (U - V) ^ 2 =
          2 * (((r - s : ℤ) : F) / (r : F)) * (U * V) := by
        push_cast
        field_simp
        ring
      have hpos : 0 < 2 * (((r - s : ℤ) : F) / (r : F)) * (U * V) :=
        mul_pos (mul_pos zero_lt_two (div_pos hrs_sub hr)) hUV_pos
      linarith
    nlinarith [abs_nonneg (U - V)]
  · have hsum : W ^ 2 < (U + V) ^ 2 := by
      rw [hW2]
      have hid : (U + V) ^ 2 - (U ^ 2 + V ^ 2 - (2 * (s : F)) / (r : F) * (U * V)) =
          2 * (((r + s : ℤ) : F) / (r : F)) * (U * V) := by
        push_cast
        field_simp
        ring
      have hpos : 0 < 2 * (((r + s : ℤ) : F) / (r : F)) * (U * V) :=
        mul_pos (mul_pos zero_lt_two (div_pos hrs_add hr)) hUV_pos
      linarith
    nlinarith [add_pos hU hV]

/-- Over `ℝ`, any `θ`-triangle with `IsRationalCosinePair r s` satisfies the Euclidean Law of
Cosines for the angle `θ = arccos (s / r)`. -/
theorem IsThetaTriangle.law_of_cosines {r s : ℤ} {n : ℕ} {U V W : ℝ}
    (hrs : IsRationalCosinePair r s) (h : IsThetaTriangle r s n U V W) :
    W ^ 2 = U ^ 2 + V ^ 2 - 2 * U * V * Real.cos (Real.arccos ((s : ℝ) / (r : ℝ))) := by
  rw [hrs.cos_arccos_div, h.2.2.2.2]
  ring

/-- Over `ℝ`, any `(ℝ, θ, n)`-triangle with `IsRationalCosinePair r s` has Euclidean area
`(1 / 2) * U * V * sin (arccos (s / r)) = n * √(r ^ 2 - s ^ 2)`. -/
theorem IsThetaTriangle.area_eq {r s : ℤ} {n : ℕ} {U V W : ℝ}
    (hrs : IsRationalCosinePair r s) (h : IsThetaTriangle r s n U V W) :
    1 / 2 * U * V * Real.sin (Real.arccos ((s : ℝ) / (r : ℝ))) =
      (n : ℝ) * √(((r ^ 2 - s ^ 2 : ℤ) : ℝ)) := by
  have hr : (r : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hrs.r_pos.ne'
  have hUV : U * V = 2 * (r : ℝ) * (n : ℝ) := by simpa using h.2.2.2.1
  rw [hrs.sin_arccos_div, mul_assoc (1 / 2) U V, hUV]
  field_simp

/-- When `s ≤ 0` (right or obtuse angle `θ ≥ π / 2`), the side `W` opposite `θ` strictly exceeds
`V` in any `θ`-triangle. -/
theorem IsThetaTriangle.lt_of_s_nonpos
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {r s : ℤ} {n : ℕ} {U V W : F} (hrs : IsRationalCosinePair r s) (hs : s ≤ 0)
    (h : IsThetaTriangle r s n U V W) :
    V < W := by
  rcases h with ⟨hU, hV, hW, _, hW2⟩
  have hr : (0 : F) < (r : F) := Int.cast_pos.mpr hrs.r_pos
  have hsF : (s : F) ≤ 0 := Int.cast_nonpos.mpr hs
  have hterm : (2 * s : F) / (r : F) * (U * V) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos zero_le_two hsF) hr.le)
      (mul_nonneg hU.le hV.le)
  have hU2 : 0 < U ^ 2 := sq_pos_of_pos hU
  have hVlt : V ^ 2 < W ^ 2 := by linarith
  nlinarith

/-- When `r ≤ 2 * s` (acute angle `θ ≤ π / 3`) and `U ≤ V`, the side `W` opposite `θ` satisfies
`W ≤ V` in any `θ`-triangle. -/
theorem IsThetaTriangle.le_of_r_le_two_mul_s
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {r s : ℤ} {n : ℕ} {U V W : F} (hrs : IsRationalCosinePair r s) (hrs2 : r ≤ 2 * s)
    (hUV : U ≤ V) (h : IsThetaTriangle r s n U V W) :
    W ≤ V := by
  rcases h with ⟨hU, hV, hW, _, hW2⟩
  have hr : (0 : F) < (r : F) := Int.cast_pos.mpr hrs.r_pos
  have hrs2F : (r : F) ≤ 2 * (s : F) := by exact_mod_cast hrs2
  have hone_le : (1 : F) ≤ (2 * s : F) / (r : F) := (one_le_div hr).mpr hrs2F
  have hU2_le : U ^ 2 ≤ U * V := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left hUV hU.le
  have hUV_le : U * V ≤ (2 * s : F) / (r : F) * (U * V) :=
    le_mul_of_one_le_left (mul_nonneg hU.le hV.le) hone_le
  have hWle : W ^ 2 ≤ V ^ 2 := by linarith
  nlinarith

private lemma IsThetaTriangle.scale_pos
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {r s : ℤ} {n m : ℕ} {U V W c : F} (hc : 0 < c)
    (hnm : ((m : ℤ) : F) = ((n : ℤ) : F) * c ^ 2) (h : IsThetaTriangle r s n U V W) :
    IsThetaTriangle r s m (U * c) (V * c) (W * c) := by
  rcases h with ⟨hU, hV, hW, hUV, hW2⟩
  refine ⟨mul_pos hU hc, mul_pos hV hc, mul_pos hW hc, ?_, ?_⟩
  · calc (U * c) * (V * c) = (U * V) * c ^ 2 := by ring
      _ = (2 * r * (n : ℤ) : F) * c ^ 2 := by rw [hUV]
      _ = 2 * (r : F) * (((n : ℤ) : F) * c ^ 2) := by ring
      _ = (2 * r * (m : ℤ) : F) := by rw [← hnm]
  · calc (W * c) ^ 2 = W ^ 2 * c ^ 2 := by ring
      _ = (U ^ 2 + V ^ 2 - (2 * s : F) / (r : F) * (U * V)) * c ^ 2 := by rw [hW2]
      _ = (U * c) ^ 2 + (V * c) ^ 2 - (2 * s : F) / (r : F) * ((U * c) * (V * c)) := by ring

/-- Multiplying all sides of a `(ℚ(√m), θ, n)`-triangle by `ratSqrtGen m` (for `0 < m`)
produces a `(ℚ(√m), θ, m * n)`-triangle. -/
theorem IsThetaTriangle.mul_ratSqrtGen {m : ℕ} {r s : ℤ} {n : ℕ}
    {U V W : Real.ratSqrtSubfield m} (hm : 0 < m) (h : IsThetaTriangle r s n U V W) :
    IsThetaTriangle r s (m * n) (U * ratSqrtGen m) (V * ratSqrtGen m)
      (W * ratSqrtGen m) := by
  refine h.scale_pos (ratSqrtGen_pos hm) ?_
  rw [ratSqrtGen_sq]
  push_cast
  ring

/-- Predicate asserting that a positive natural number `n` is `(F, θ)`-congruent over a linearly
ordered field `F` for a rational cosine `cos θ = s / r`. -/
def IsThetaCongruentOver (F : Type*) [Field F] [LinearOrder F]
    (r s : ℤ) (n : ℕ) : Prop :=
  0 < n ∧ ∃ U V W : F, IsThetaTriangle r s n U V W

/-- Definitional unfolding of `IsThetaCongruentOver`. -/
theorem isThetaCongruentOver_def (F : Type*) [Field F] [LinearOrder F]
    (r s : ℤ) (n : ℕ) :
    IsThetaCongruentOver F r s n ↔ 0 < n ∧ ∃ U V W : F, IsThetaTriangle r s n U V W := by
  rfl

/-- Simp/grind characterization of `IsThetaCongruentOver`. -/
@[simp, grind =]
theorem isThetaCongruentOver_iff {F : Type*} [Field F] [LinearOrder F]
    {r s : ℤ} {n : ℕ} :
    IsThetaCongruentOver F r s n ↔ 0 < n ∧ ∃ U V W : F, IsThetaTriangle r s n U V W := by
  rfl

/-- Ordering the adjacent legs `U ≤ V` does not change `IsThetaCongruentOver`. -/
theorem isThetaCongruentOver_iff_exists_le
    {F : Type*} [Field F] [LinearOrder F] {r s : ℤ} {n : ℕ} :
    IsThetaCongruentOver F r s n ↔
      0 < n ∧ ∃ U V W : F, U ≤ V ∧ IsThetaTriangle r s n U V W := by
  refine ⟨fun ⟨hn, U, V, W, h⟩ ↦ ⟨hn, ?_⟩, fun ⟨hn, U, V, W, _, h⟩ ↦ ⟨hn, U, V, W, h⟩⟩
  rcases le_total U V with hle | hle
  · exact ⟨U, V, W, hle, h⟩
  · exact ⟨V, U, W, hle, h.symm⟩

/-- If `n` is `(F, θ)`-congruent and `0 < t`, then `n * t ^ 2` is `(F, θ)`-congruent. -/
theorem IsThetaCongruentOver.mul_sq {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {r s : ℤ} {n : ℕ} (h : IsThetaCongruentOver F r s n) {t : ℕ} (ht : 0 < t) :
    IsThetaCongruentOver F r s (n * t ^ 2) := by
  rcases h with ⟨hn, U, V, W, hT⟩
  refine ⟨Nat.mul_pos hn (pow_pos ht 2), U * t, V * t, W * t,
    hT.scale_pos (Nat.cast_pos.mpr ht) ?_⟩
  push_cast
  ring

private lemma IsThetaTriangle.of_rat {m : ℕ} {r s : ℤ} {n : ℕ} {U V W : ℚ}
    (h : IsThetaTriangle r s n U V W) :
    IsThetaTriangle r s n (U : Real.ratSqrtSubfield m) (V : Real.ratSqrtSubfield m)
      (W : Real.ratSqrtSubfield m) := by
  rcases h with ⟨hU, hV, hW, hUV, hW2⟩
  refine ⟨by exact_mod_cast hU, by exact_mod_cast hV, by exact_mod_cast hW, ?_, ?_⟩
  · exact_mod_cast hUV
  · exact_mod_cast hW2

/-- Every `θ`-congruent number over `ℚ` is `(ℚ(√m), θ)`-congruent for every `m : ℕ`. -/
theorem IsThetaCongruentOver.of_rat {m : ℕ} {r s : ℤ} {n : ℕ}
    (h : IsThetaCongruentOver ℚ r s n) :
    IsThetaCongruentOver (Real.ratSqrtSubfield m) r s n := by
  rcases h with ⟨hn, U, V, W, hT⟩
  exact ⟨hn, U, V, W, hT.of_rat⟩

/-- If `0 < m` and `m * n` is `θ`-congruent over `ℚ`, then `n` is `(ℚ(√m), θ)`-congruent via
dividing the rational triangle's sides by `ratSqrtGen m`. -/
theorem IsThetaCongruentOver.of_rat_mul {m : ℕ} {r s : ℤ} {n : ℕ} (hm : 0 < m)
    (h : IsThetaCongruentOver ℚ r s (m * n)) :
    IsThetaCongruentOver (Real.ratSqrtSubfield m) r s n := by
  rcases h with ⟨hmn, U, V, W, hT⟩
  have hn : 0 < n := Nat.pos_of_mul_pos_left hmn
  have hgen_pos : 0 < ratSqrtGen m := ratSqrtGen_pos hm
  have hm_ne : (m : Real.ratSqrtSubfield m) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  refine ⟨hn, (U : Real.ratSqrtSubfield m) * (ratSqrtGen m)⁻¹,
    (V : Real.ratSqrtSubfield m) * (ratSqrtGen m)⁻¹,
    (W : Real.ratSqrtSubfield m) * (ratSqrtGen m)⁻¹,
    (hT.of_rat (m := m)).scale_pos (inv_pos.mpr hgen_pos) ?_⟩
  rw [inv_pow, ratSqrtGen_sq]
  push_cast
  field_simp

/-! ### Four Types of $(\mathbb{Q}(\sqrt{m}), \theta, n)$-Triangles -/

/-- Type 1 `(ℚ(√m), θ, n)`-triangle condition: `U * √m`, `V * √m`, and `W * √m` all belong to
`ℚ`. -/
def IsThetaTriangleType1 (m : ℕ) (U V W : Real.ratSqrtSubfield m) : Prop :=
  U * ratSqrtGen m ∈ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) ∧
    V * ratSqrtGen m ∈ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) ∧
    W * ratSqrtGen m ∈ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m))

/-- Definitional unfolding of `IsThetaTriangleType1`. -/
theorem isThetaTriangleType1_def (m : ℕ) (U V W : Real.ratSqrtSubfield m) :
    IsThetaTriangleType1 m U V W ↔
      U * ratSqrtGen m ∈ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) ∧
        V * ratSqrtGen m ∈ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) ∧
        W * ratSqrtGen m ∈ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) := by
  rfl

/-- Simp/grind characterization of `IsThetaTriangleType1`. -/
@[simp, grind =]
theorem isThetaTriangleType1_iff {m : ℕ} {U V W : Real.ratSqrtSubfield m} :
    IsThetaTriangleType1 m U V W ↔
      U * ratSqrtGen m ∈ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) ∧
        V * ratSqrtGen m ∈ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) ∧
        W * ratSqrtGen m ∈ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) := by
  rfl

/-- Type 2 `(ℚ(√m), θ, n)`-triangle condition: `U` and `V` belong to `ℚ` while `W * √m` belongs
to `ℚ`. -/
def IsThetaTriangleType2 (m : ℕ) (U V W : Real.ratSqrtSubfield m) : Prop :=
  U ∈ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) ∧
    V ∈ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) ∧
    W * ratSqrtGen m ∈ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m))

/-- Definitional unfolding of `IsThetaTriangleType2`. -/
theorem isThetaTriangleType2_def (m : ℕ) (U V W : Real.ratSqrtSubfield m) :
    IsThetaTriangleType2 m U V W ↔
      U ∈ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) ∧
        V ∈ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) ∧
        W * ratSqrtGen m ∈ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) := by
  rfl

/-- Simp/grind characterization of `IsThetaTriangleType2`. -/
@[simp, grind =]
theorem isThetaTriangleType2_iff {m : ℕ} {U V W : Real.ratSqrtSubfield m} :
    IsThetaTriangleType2 m U V W ↔
      U ∈ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) ∧
        V ∈ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) ∧
        W * ratSqrtGen m ∈ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) := by
  rfl

/-- Type 3 `(ℚ(√m), θ, n)`-triangle condition with respect to `σ ∈ Gal(ℚ(√m)/ℚ)`: `U ∉ ℚ`,
`V ∉ ℚ`, `σ U = V`, and `W ∈ ℚ`. -/
def IsThetaTriangleType3 (m : ℕ)
    (σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m)
    (U V W : Real.ratSqrtSubfield m) : Prop :=
  U ∉ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) ∧
    V ∉ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) ∧
    σ U = V ∧ W ∈ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m))

/-- Definitional unfolding of `IsThetaTriangleType3`. -/
theorem isThetaTriangleType3_def (m : ℕ)
    (σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m)
    (U V W : Real.ratSqrtSubfield m) :
    IsThetaTriangleType3 m σ U V W ↔
      U ∉ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) ∧
        V ∉ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) ∧
        σ U = V ∧ W ∈ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) := by
  rfl

/-- Simp/grind characterization of `IsThetaTriangleType3`. -/
@[simp, grind =]
theorem isThetaTriangleType3_iff {m : ℕ}
    {σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m}
    {U V W : Real.ratSqrtSubfield m} :
    IsThetaTriangleType3 m σ U V W ↔
      U ∉ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) ∧
        V ∉ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) ∧
        σ U = V ∧ W ∈ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) := by
  rfl

/-- Type 4 `(ℚ(√m), θ, n)`-triangle condition with respect to `σ ∈ Gal(ℚ(√m)/ℚ)`: `U ∉ ℚ`,
`V ∉ ℚ`, `σ U = -V`, and `W ∈ ℚ`. -/
def IsThetaTriangleType4 (m : ℕ)
    (σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m)
    (U V W : Real.ratSqrtSubfield m) : Prop :=
  U ∉ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) ∧
    V ∉ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) ∧
    σ U = -V ∧ W ∈ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m))

/-- Definitional unfolding of `IsThetaTriangleType4`. -/
theorem isThetaTriangleType4_def (m : ℕ)
    (σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m)
    (U V W : Real.ratSqrtSubfield m) :
    IsThetaTriangleType4 m σ U V W ↔
      U ∉ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) ∧
        V ∉ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) ∧
        σ U = -V ∧ W ∈ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) := by
  rfl

/-- Simp/grind characterization of `IsThetaTriangleType4`. -/
@[simp, grind =]
theorem isThetaTriangleType4_iff {m : ℕ}
    {σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m}
    {U V W : Real.ratSqrtSubfield m} :
    IsThetaTriangleType4 m σ U V W ↔
      U ∉ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) ∧
        V ∉ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) ∧
        σ U = -V ∧ W ∈ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) := by
  rfl

/-! ### The $\theta$-Congruent Number Elliptic Curve $E_{n,\theta}$ -/

/-- The `θ`-congruent number Weierstrass curve `E_{n,θ}` over `ℚ` associated to `cos θ = s / r`
and `n : ℕ`, defined by `y ^ 2 = x ^ 3 + 2 * s * n * x ^ 2 - (r ^ 2 - s ^ 2) * n ^ 2 * x`, i.e.,
`y ^ 2 = x * (x + (r + s) * n) * (x - (r - s) * n)`. -/
def thetaCongruentCurve (r s : ℤ) (n : ℕ) : WeierstrassCurve ℚ :=
  ⟨0, 2 * (s : ℚ) * (n : ℚ), 0, -((r : ℚ) ^ 2 - (s : ℚ) ^ 2) * (n : ℚ) ^ 2, 0⟩

/-- Definitional unfolding of `thetaCongruentCurve`. -/
theorem thetaCongruentCurve_def (r s : ℤ) (n : ℕ) :
    thetaCongruentCurve r s n =
      ⟨0, 2 * (s : ℚ) * (n : ℚ), 0, -((r : ℚ) ^ 2 - (s : ℚ) ^ 2) * (n : ℚ) ^ 2, 0⟩ := by
  rfl

/-- `thetaCongruentCurve r s n` has `a₁ = a₃ = 0` (`IsCharNeTwoNF`). -/
scoped instance instIsCharNeTwoNFThetaCongruentCurve (r s : ℤ) (n : ℕ) :
    (thetaCongruentCurve r s n).IsCharNeTwoNF :=
  ⟨by rfl, by rfl⟩

/-- Base-changing `thetaCongruentCurve r s n` to any characteristic-zero field `F`
preserves `IsCharNeTwoNF`. -/
scoped instance instIsCharNeTwoNFBaseChangeThetaCongruentCurve
    {F : Type*} [Field F] [CharZero F] (r s : ℤ) (n : ℕ) :
    ((thetaCongruentCurve r s n).baseChange F).IsCharNeTwoNF :=
  ⟨by simp [baseChange, thetaCongruentCurve], by simp [baseChange, thetaCongruentCurve]⟩

/-- The `a₁` coefficient of `thetaCongruentCurve r s n` vanishes. -/
theorem thetaCongruentCurve_a₁ (r s : ℤ) (n : ℕ) :
    (thetaCongruentCurve r s n).a₁ = 0 := by
  rfl

/-- The `a₂` coefficient of `thetaCongruentCurve r s n` is `2 * s * n`. -/
@[simp]
theorem thetaCongruentCurve_a₂ (r s : ℤ) (n : ℕ) :
    (thetaCongruentCurve r s n).a₂ = 2 * (s : ℚ) * (n : ℚ) := by
  rfl

/-- The `a₃` coefficient of `thetaCongruentCurve r s n` vanishes. -/
theorem thetaCongruentCurve_a₃ (r s : ℤ) (n : ℕ) :
    (thetaCongruentCurve r s n).a₃ = 0 := by
  rfl

/-- The `a₄` coefficient of `thetaCongruentCurve r s n` is
`-(r ^ 2 - s ^ 2) * n ^ 2`. -/
@[simp]
theorem thetaCongruentCurve_a₄ (r s : ℤ) (n : ℕ) :
    (thetaCongruentCurve r s n).a₄ = -((r : ℚ) ^ 2 - (s : ℚ) ^ 2) * (n : ℚ) ^ 2 := by
  rfl

/-- The `a₆` coefficient of `thetaCongruentCurve r s n` vanishes. -/
@[simp]
theorem thetaCongruentCurve_a₆ (r s : ℤ) (n : ℕ) :
    (thetaCongruentCurve r s n).a₆ = 0 := by
  rfl

/-- Factored affine equation `y ^ 2 = x * (x + (r + s) * n) * (x - (r - s) * n)` for
`thetaCongruentCurve r s n` over `ℚ`. -/
theorem equation_thetaCongruentCurve_iff (r s : ℤ) (n : ℕ) (x y : ℚ) :
    (thetaCongruentCurve r s n).toAffine.Equation x y ↔
      y ^ 2 = x * (x + ((r : ℚ) + (s : ℚ)) * (n : ℚ)) * (x - ((r : ℚ) - (s : ℚ)) * (n : ℚ)) := by
  rw [Affine.equation_iff]
  simp only [a₁_of_isCharNeTwoNF, thetaCongruentCurve_a₂, a₃_of_isCharNeTwoNF,
    thetaCongruentCurve_a₄, thetaCongruentCurve_a₆]
  constructor <;> intro h <;> linear_combination h

/-- Factored affine equation `y ^ 2 = x * (x + (r + s) * n) * (x - (r - s) * n)` for the base
change of `thetaCongruentCurve r s n` to any characteristic-zero field `F`. -/
theorem equation_baseChange_thetaCongruentCurve_iff {F : Type*} [Field F] [CharZero F]
    (r s : ℤ) (n : ℕ) (x y : F) :
    ((thetaCongruentCurve r s n).baseChange F).toAffine.Equation x y ↔
      y ^ 2 = x * (x + ((r : F) + (s : F)) * (n : F)) * (x - ((r : F) - (s : F)) * (n : F)) := by
  rw [Affine.equation_iff]
  simp only [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, a₁_of_isCharNeTwoNF,
    thetaCongruentCurve_a₂, a₃_of_isCharNeTwoNF, thetaCongruentCurve_a₄, thetaCongruentCurve_a₆,
    map_zero, map_mul, map_neg, map_sub, map_pow, map_ofNat, map_intCast, map_natCast]
  constructor <;> intro h <;> linear_combination h

/-- The discriminant `Δ` of `thetaCongruentCurve r s n` equals
`64 * r ^ 2 * (r ^ 2 - s ^ 2) ^ 2 * n ^ 6`. -/
theorem Δ_thetaCongruentCurve (r s : ℤ) (n : ℕ) :
    (thetaCongruentCurve r s n).Δ =
      64 * (r : ℚ) ^ 2 * ((r : ℚ) ^ 2 - (s : ℚ) ^ 2) ^ 2 * (n : ℚ) ^ 6 := by
  rw [Δ_of_isCharNeTwoNF]
  simp only [thetaCongruentCurve_a₂, thetaCongruentCurve_a₄, thetaCongruentCurve_a₆]
  ring

/-- For any rational-cosine pair `(r, s)` and `0 < n`, `thetaCongruentCurve r s n`
is a nonsingular elliptic curve over `ℚ`. -/
theorem isElliptic_thetaCongruentCurve {r s : ℤ} {n : ℕ} (hrs : IsRationalCosinePair r s)
    (hn : 0 < n) :
    (thetaCongruentCurve r s n).IsElliptic := by
  rw [isElliptic_iff, isUnit_iff_ne_zero, Δ_thetaCongruentCurve]
  have hr : (r : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hrs.r_pos.ne'
  have hrs_diff : (r : ℚ) ^ 2 - (s : ℚ) ^ 2 ≠ 0 := by
    have hpos : (0 : ℚ) < ((r ^ 2 - s ^ 2 : ℤ) : ℚ) := Int.cast_pos.mpr hrs.r_sq_sub_s_sq_pos
    push_cast at hpos
    exact hpos.ne'
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  positivity

/-- For any rational-cosine pair `(r, s)` and `0 < n`, the base change of
`thetaCongruentCurve r s n` to any characteristic-zero field `F` is elliptic. -/
theorem isElliptic_baseChange_thetaCongruentCurve {F : Type*} [Field F] [CharZero F]
    {r s : ℤ} {n : ℕ} (hrs : IsRationalCosinePair r s) (hn : 0 < n) :
    ((thetaCongruentCurve r s n).baseChange F).IsElliptic := by
  have := isElliptic_thetaCongruentCurve hrs hn
  change ((thetaCongruentCurve r s n).map (algebraMap ℚ F)).IsElliptic
  infer_instance

end ThetaCongruent

end Papers.arxiv_1412_3258

end
