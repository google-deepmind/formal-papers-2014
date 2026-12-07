module

public import PaperLib.Analysis.Complex.HardySpace.ModelSpaceBasis
public import PaperLib.Analysis.Complex.HardySpace.Sarason
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_1412_0027.Defs

import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Sarason Model-Space Realization of Interpolation (`arXiv:1412.0027v3`)

Formalizes Section 3 of Tran Duc-Anh, *Une note sur l'article de S. Takahashi*
(`main.tex`, `arXiv:1412.0027v3`, submitted `2014-11-28`, revised
`2015-09-03`, public domain `CC0 1.0`).

Working on the finite-Blaschke model space `K = TauCeti.modelSpace (TauCeti.poleTuple α n) _`
with generalized Szegő kernel Jordan basis `b = TauCeti.modelSpacePoleBasis hα_ball hα_inj n`,
this module constructs the upper-triangular block Toeplitz coefficient matrix `D`
(`Papers.arxiv_1412_0027.sarasonCoeffMatrix`) and the corresponding model-space operator `T`
(`Papers.arxiv_1412_0027.sarasonModelOp`, using the shifted index `c i ⟨m.1 - k.1, ...⟩` matching
`D` and line 214 of `main.tex`; see `README.md`, `## Formalization Notes`), proves that `T`
commutes with the compressed backward shift `TauCeti.modelBackwardShift`, proves via
`TauCeti.sarason_disk_interpolation` and `TauCeti.exists_hardyMultiplier_of_differentiableOn_ball`
that interpolation solvability is equivalent to `‖T‖ ≤ 1` (equivalently `0 ≤ 1 - T† ∘L T`), and
derives the Gram-matrix positivity criterion `G - Dᵀ G \bar{D} ≥ 0` (Eq. (4),
`Papers.arxiv_1412_0027.sarasonGramDiff`) via the exact quadratic form identity.

## Main declarations

* `Papers.arxiv_1412_0027.sarasonCoeffBlock`, `Papers.arxiv_1412_0027.sarasonCoeffMatrix`:
  upper-triangular block Toeplitz matrix `D = Cᴴ` of conjugated interpolation data.
* `Papers.arxiv_1412_0027.toMatrix_adjoint_toeplitz_modelSpace_eq_sarasonCoeffMatrix`: matrix
  representation of the restricted adjoint Toeplitz operator `(TauCeti.toeplitz a)†|_K` in the
  generalized Szegő basis equals `Papers.arxiv_1412_0027.sarasonCoeffMatrix c`.
* `Papers.arxiv_1412_0027.sarasonModelOp`, `Papers.arxiv_1412_0027.sarasonModelOp_basis`,
  `Papers.arxiv_1412_0027.toMatrix_sarasonModelOp`,
  `Papers.arxiv_1412_0027.sarasonModelOp_commute_modelBackwardShift`: the model-space operator
  `T : K →L[ℂ] K` represented by `D` and its commutation with the compressed backward shift.
* `Papers.arxiv_1412_0027.exists_hasClosedDiskInterpolation_iff_contraction`,
  `Papers.arxiv_1412_0027.norm_le_one_iff_zero_le_one_sub_adjoint_comp`,
  `Papers.arxiv_1412_0027.exists_hasClosedDiskInterpolation_iff_one_sub_adjoint_comp_nonneg`,
  `Papers.arxiv_1412_0027.exists_hasDiskInterpolation_iff_contraction_and_norm_lt_one`: Sarason's
  interpolation characterization in terms of contractivity (`‖T‖ ≤ 1` and `0 ≤ 1 - T† ∘L T`).
* `Papers.arxiv_1412_0027.sarasonGram`, `Papers.arxiv_1412_0027.sarasonGramDiff`,
  `Papers.arxiv_1412_0027.sarasonGram_isHermitian`,
  `Papers.arxiv_1412_0027.sarasonGramDiff_isHermitian`,
  `Papers.arxiv_1412_0027.sarasonGramDiff_quadratic_form`,
  `Papers.arxiv_1412_0027.posSemidef_sarasonGramDiff_iff_contraction`,
  `Papers.arxiv_1412_0027.exists_hasClosedDiskInterpolation_iff_posSemidef_sarasonGramDiff`,
  `Papers.arxiv_1412_0027.exists_hasDiskInterpolation_iff_posSemidef_sarasonGramDiff`: the Gram
  matrix `G`, the Hermitian difference `G - Dᵀ G \bar{D}`, its quadratic form
  `⟪u, u⟫_ℂ - ⟪T u, T u⟫_ℂ`, and the resulting positive semidefiniteness criterion for
  interpolation.

## Source correspondence

* `main.tex`, Section 3 (lines 217–235):
  `Papers.arxiv_1412_0027.sarasonCoeffBlock`, `Papers.arxiv_1412_0027.sarasonCoeffMatrix`,
  `Papers.arxiv_1412_0027.toMatrix_adjoint_toeplitz_modelSpace_eq_sarasonCoeffMatrix`,
  `Papers.arxiv_1412_0027.sarasonModelOp`, `Papers.arxiv_1412_0027.sarasonModelOp_basis`,
  `Papers.arxiv_1412_0027.toMatrix_sarasonModelOp`,
  `Papers.arxiv_1412_0027.sarasonModelOp_commute_modelBackwardShift`.
* `main.tex`, Section 3 (*Condition d'interpolation* and Eq. (4),
  lines 237–264): `Papers.arxiv_1412_0027.exists_hasClosedDiskInterpolation_iff_contraction`,
  `Papers.arxiv_1412_0027.norm_le_one_iff_zero_le_one_sub_adjoint_comp`,
  `Papers.arxiv_1412_0027.exists_hasClosedDiskInterpolation_iff_one_sub_adjoint_comp_nonneg`,
  `Papers.arxiv_1412_0027.exists_hasDiskInterpolation_iff_contraction_and_norm_lt_one`,
  `Papers.arxiv_1412_0027.sarasonGram`, `Papers.arxiv_1412_0027.sarasonGramDiff`,
  `Papers.arxiv_1412_0027.sarasonGram_isHermitian`,
  `Papers.arxiv_1412_0027.sarasonGramDiff_isHermitian`,
  `Papers.arxiv_1412_0027.sarasonGramDiff_quadratic_form`,
  `Papers.arxiv_1412_0027.posSemidef_sarasonGramDiff_iff_contraction`,
  `Papers.arxiv_1412_0027.exists_hasClosedDiskInterpolation_iff_posSemidef_sarasonGramDiff`,
  `Papers.arxiv_1412_0027.exists_hasDiskInterpolation_iff_posSemidef_sarasonGramDiff`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Submodule Topology
open scoped ComplexOrder ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_1412_0027

/-! ### Section 3.1: Upper-Triangular Sarason Matrix `D` and Model-Space Operator `T` -/

section SarasonMatrixAndOperator

/-- Every finite-Blaschke model space `TauCeti.modelSpace σ hσ` is a complete Hilbert subspace of
`TauCeti.HardySpace`. -/
scoped instance instCompleteSpaceModelSpace {q : ℕ} (σ : Fin q → ℂ)
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) :
    CompleteSpace (TauCeti.modelSpace σ hσ) :=
  TauCeti.modelSpace_def σ hσ ▸
    (LinearMap.range (TauCeti.toeplitz
      (TauCeti.blaschkeBoundaryMultiplier σ hσ)).toLinearMap).isClosed_orthogonal.completeSpace_coe

/-- The `m × m` upper-triangular Toeplitz block `D_i = C_iᴴ` associated to `v : Fin m → ℂ`, with
`(r, s)` entry `starRingEnd ℂ (v ⟨s.1 - r.1, ...⟩)` when `r ≤ s` and `0` when `s < r`. -/
def sarasonCoeffBlock (m : ℕ) (v : Fin m → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  (takahashiCoeffBlock m v)ᴴ

/-- Conjugated transpose characterization of `Papers.arxiv_1412_0027.sarasonCoeffBlock`. -/
theorem sarasonCoeffBlock_eq_conjTranspose (m : ℕ) (v : Fin m → ℂ) :
    sarasonCoeffBlock m v = (takahashiCoeffBlock m v)ᴴ := by
  rfl

/-- Entrywise evaluation of `Papers.arxiv_1412_0027.sarasonCoeffBlock`. -/
@[simp, grind =]
theorem sarasonCoeffBlock_apply (m : ℕ) (v : Fin m → ℂ) (r s : Fin m) :
    sarasonCoeffBlock m v r s =
      if r ≤ s then
        starRingEnd ℂ (v ⟨s.1 - r.1, Nat.lt_of_le_of_lt (Nat.sub_le s.1 r.1) s.2⟩)
      else 0 := by
  rw [sarasonCoeffBlock_eq_conjTranspose, Matrix.conjTranspose_apply, takahashiCoeffBlock_apply,
    Complex.star_def]
  split_ifs <;> simp

/-- Definitional matrix representation of `Papers.arxiv_1412_0027.sarasonCoeffBlock`. -/
theorem sarasonCoeffBlock_def (m : ℕ) (v : Fin m → ℂ) :
    sarasonCoeffBlock m v =
      Matrix.of fun r s ↦
        if r ≤ s then
          starRingEnd ℂ (v ⟨s.1 - r.1, Nat.lt_of_le_of_lt (Nat.sub_le s.1 r.1) s.2⟩)
        else 0 := by
  ext r s
  simp [sarasonCoeffBlock_apply]

/-- The block-diagonal coefficient matrix `D = Cᴴ = diag(D_1, …, D_N)` indexed by
`(i : Fin N) × Fin (n i)`. -/
def sarasonCoeffMatrix {N : ℕ} {n : Fin N → ℕ} (c : ∀ i : Fin N, Fin (n i) → ℂ) :
    Matrix ((i : Fin N) × Fin (n i)) ((i : Fin N) × Fin (n i)) ℂ :=
  (takahashiCoeffMatrix c)ᴴ

/-- Conjugated transpose characterization of `Papers.arxiv_1412_0027.sarasonCoeffMatrix`. -/
theorem sarasonCoeffMatrix_eq_conjTranspose {N : ℕ} {n : Fin N → ℕ}
    (c : ∀ i : Fin N, Fin (n i) → ℂ) :
    sarasonCoeffMatrix c = (takahashiCoeffMatrix c)ᴴ := by
  rfl

/-- Block-diagonal characterization `D = blockDiagonal' (fun i ↦ D_i)` of
`Papers.arxiv_1412_0027.sarasonCoeffMatrix`. -/
theorem sarasonCoeffMatrix_eq_blockDiagonal {N : ℕ} {n : Fin N → ℕ}
    (c : ∀ i : Fin N, Fin (n i) → ℂ) :
    sarasonCoeffMatrix c = Matrix.blockDiagonal' fun i ↦ sarasonCoeffBlock (n i) (c i) := by
  rw [sarasonCoeffMatrix_eq_conjTranspose, takahashiCoeffMatrix_def,
    Matrix.blockDiagonal'_conjTranspose]
  rfl

/-- Entrywise evaluation of `Papers.arxiv_1412_0027.sarasonCoeffMatrix`. -/
@[simp, grind =]
theorem sarasonCoeffMatrix_apply {N : ℕ} {n : Fin N → ℕ}
    (c : ∀ i : Fin N, Fin (n i) → ℂ) (p q : (i : Fin N) × Fin (n i)) :
    sarasonCoeffMatrix c p q =
      if p.1 = q.1 then
        if p.2.1 ≤ q.2.1 then
          starRingEnd ℂ
            (c q.1 ⟨q.2.1 - p.2.1, Nat.lt_of_le_of_lt (Nat.sub_le q.2.1 p.2.1) q.2.2⟩)
        else 0
      else 0 := by
  rw [sarasonCoeffMatrix_eq_conjTranspose, Matrix.conjTranspose_apply, takahashiCoeffMatrix_apply,
    Complex.star_def]
  rcases p with ⟨i, r⟩
  rcases q with ⟨j, s⟩
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Fin.val_fin_le]
    split_ifs <;> simp
  · simp [hij, Ne.symm hij]

/-- Definitional matrix representation of `Papers.arxiv_1412_0027.sarasonCoeffMatrix`. -/
theorem sarasonCoeffMatrix_def {N : ℕ} {n : Fin N → ℕ} (c : ∀ i : Fin N, Fin (n i) → ℂ) :
    sarasonCoeffMatrix c =
      Matrix.of fun p q ↦
        if p.1 = q.1 then
          if p.2.1 ≤ q.2.1 then
            starRingEnd ℂ
              (c q.1 ⟨q.2.1 - p.2.1, Nat.lt_of_le_of_lt (Nat.sub_le q.2.1 p.2.1) q.2.2⟩)
          else 0
        else 0 := by
  ext p q
  simp [sarasonCoeffMatrix_apply]

/-- Within-block entry evaluation of `Papers.arxiv_1412_0027.sarasonCoeffMatrix`. -/
theorem sarasonCoeffMatrix_apply_eq {N : ℕ} {n : Fin N → ℕ} (c : ∀ i : Fin N, Fin (n i) → ℂ)
    (i : Fin N) (r s : Fin (n i)) :
    sarasonCoeffMatrix c ⟨i, r⟩ ⟨i, s⟩ = sarasonCoeffBlock (n i) (c i) r s := by
  rw [sarasonCoeffMatrix_eq_blockDiagonal, Matrix.blockDiagonal'_apply_eq]

/-- Off-block entries of `Papers.arxiv_1412_0027.sarasonCoeffMatrix` vanish. -/
theorem sarasonCoeffMatrix_apply_ne {N : ℕ} {n : Fin N → ℕ} (c : ∀ i : Fin N, Fin (n i) → ℂ)
    {p q : (i : Fin N) × Fin (n i)} (h : p.1 ≠ q.1) :
    sarasonCoeffMatrix c p q = 0 := by
  simp [sarasonCoeffMatrix_apply, h]

/-- The model-space operator `T : K →L[ℂ] K` on
`K = TauCeti.modelSpace (TauCeti.poleTuple α n) _` acting on the generalized Szegő basis
`b ⟨i, m⟩ = k_{α_i, m}` by `∑ k ≤ m, starRingEnd ℂ (c i (m - k)) • b ⟨i, k⟩`. -/
def sarasonModelOp {N : ℕ} {α : Fin N → ℂ}
    (hα_ball : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) (hα_inj : Function.Injective α)
    {n : Fin N → ℕ} (c : ∀ i : Fin N, Fin (n i) → ℂ) :
    TauCeti.modelSpace (TauCeti.poleTuple α n) (TauCeti.poleTuple_mem_ball hα_ball n) →L[ℂ]
      TauCeti.modelSpace (TauCeti.poleTuple α n) (TauCeti.poleTuple_mem_ball hα_ball n) :=
  let b := TauCeti.modelSpacePoleBasis hα_ball hα_inj n
  have : FiniteDimensional ℂ
      (TauCeti.modelSpace (TauCeti.poleTuple α n) (TauCeti.poleTuple_mem_ball hα_ball n)) :=
    b.finiteDimensional_of_finite
  (b.constr ℂ fun p ↦ ∑ k : Fin (n p.1),
    if k ≤ p.2 then
      starRingEnd ℂ
          (c p.1 ⟨p.2.1 - k.1, Nat.lt_of_le_of_lt (Nat.sub_le p.2.1 k.1) p.2.2⟩) •
        b ⟨p.1, k⟩
    else 0).toContinuousLinearMap

/-- Definitional unfolding of `Papers.arxiv_1412_0027.sarasonModelOp`. -/
theorem sarasonModelOp_def {N : ℕ} {α : Fin N → ℂ}
    (hα_ball : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) (hα_inj : Function.Injective α)
    {n : Fin N → ℕ} (c : ∀ i : Fin N, Fin (n i) → ℂ) :
    sarasonModelOp hα_ball hα_inj c =
      let b := TauCeti.modelSpacePoleBasis hα_ball hα_inj n
      have : FiniteDimensional ℂ
          (TauCeti.modelSpace (TauCeti.poleTuple α n) (TauCeti.poleTuple_mem_ball hα_ball n)) :=
        b.finiteDimensional_of_finite
      (b.constr ℂ fun p ↦ ∑ k : Fin (n p.1),
        if k ≤ p.2 then
          starRingEnd ℂ
              (c p.1 ⟨p.2.1 - k.1, Nat.lt_of_le_of_lt (Nat.sub_le p.2.1 k.1) p.2.2⟩) •
            b ⟨p.1, k⟩
        else 0).toContinuousLinearMap := by
  rfl

/-- Action of `Papers.arxiv_1412_0027.sarasonModelOp` on each generalized Szegő basis vector
`TauCeti.modelSpacePoleBasis hα_ball hα_inj n ⟨i, m⟩`. -/
theorem sarasonModelOp_basis {N : ℕ} {α : Fin N → ℂ}
    (hα_ball : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) (hα_inj : Function.Injective α)
    {n : Fin N → ℕ} (c : ∀ i : Fin N, Fin (n i) → ℂ) (i : Fin N) (m : Fin (n i)) :
    sarasonModelOp hα_ball hα_inj c (TauCeti.modelSpacePoleBasis hα_ball hα_inj n ⟨i, m⟩) =
      ∑ k ∈ Finset.Iic m,
        starRingEnd ℂ (c i ⟨m.1 - k.1, Nat.lt_of_le_of_lt (Nat.sub_le m.1 k.1) m.2⟩) •
          TauCeti.modelSpacePoleBasis hα_ball hα_inj n ⟨i, k⟩ := by
  let b := TauCeti.modelSpacePoleBasis hα_ball hα_inj n
  have h1 : sarasonModelOp hα_ball hα_inj c (b ⟨i, m⟩) =
      ∑ k : Fin (n i),
        if k ≤ m then
          starRingEnd ℂ (c i ⟨m.1 - k.1, Nat.lt_of_le_of_lt (Nat.sub_le m.1 k.1) m.2⟩) •
            b ⟨i, k⟩
        else 0 := by
    rw [sarasonModelOp_def]
    exact Module.Basis.constr_basis b ℂ _ ⟨i, m⟩
  rw [h1, ← Finset.sum_filter]
  congr 1
  ext k
  simp

private lemma repr_sum_Iic {N : ℕ} {α : Fin N → ℂ}
    (hα_ball : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) (hα_inj : Function.Injective α)
    {n : Fin N → ℕ} {i : Fin N} (j : Fin (n i)) (f : Fin (n i) → ℂ)
    (p : (k : Fin N) × Fin (n k)) :
    (TauCeti.modelSpacePoleBasis hα_ball hα_inj n).repr
        (∑ k ∈ Finset.Iic j, f k • TauCeti.modelSpacePoleBasis hα_ball hα_inj n ⟨i, k⟩) p =
      if p.1 = i then
        if hle : p.2.1 ≤ j.1 then f ⟨p.2.1, Nat.lt_of_le_of_lt hle j.2⟩ else 0
      else 0 := by
  let b := TauCeti.modelSpacePoleBasis hα_ball hα_inj n
  have hsum_apply (s : Finset (Fin (n i)))
      (g : Fin (n i) → ((k : Fin N) × Fin (n k)) →₀ ℂ)
      (q : (k : Fin N) × Fin (n k)) :
      (∑ k ∈ s, g k) q = ∑ k ∈ s, g k q := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha _ => simp [Finset.sum_insert ha]
  change b.repr (∑ k ∈ Finset.Iic j, f k • b ⟨i, k⟩) p = _
  rw [map_sum, hsum_apply]
  simp_rw [map_smul, Finsupp.smul_apply, smul_eq_mul, b.repr_self, Finsupp.single_apply]
  rcases p with ⟨l, r⟩
  by_cases hli : l = i
  · subst hli
    simp only [↓reduceIte]
    by_cases hrj : r.1 ≤ j.1
    · rw [dite_eq_left hrj, Finset.sum_eq_single r]
      · simp
      · intro k _ hkr
        simp [hkr]
      · intro hr_mem
        exact absurd (Finset.mem_Iic.mpr (Fin.le_def.mpr hrj)) hr_mem
    · rw [dite_eq_right hrj]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkr : k ≠ r := fun heq ↦ hrj (heq ▸ Fin.le_def.mp (Finset.mem_Iic.mp hk))
      simp [hkr]
  · rw [ite_eq_right hli]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : (⟨i, k⟩ : (k : Fin N) × Fin (n k)) ≠ ⟨l, r⟩ := fun h ↦
      hli (congrArg Sigma.fst h).symm
    simp [hne]

/-- The representing matrix of `Papers.arxiv_1412_0027.sarasonModelOp` in
`TauCeti.modelSpacePoleBasis` equals `Papers.arxiv_1412_0027.sarasonCoeffMatrix c`. -/
theorem toMatrix_sarasonModelOp {N : ℕ} {α : Fin N → ℂ}
    (hα_ball : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) (hα_inj : Function.Injective α)
    {n : Fin N → ℕ} (c : ∀ i : Fin N, Fin (n i) → ℂ) :
    LinearMap.toMatrix (TauCeti.modelSpacePoleBasis hα_ball hα_inj n)
        (TauCeti.modelSpacePoleBasis hα_ball hα_inj n)
        (sarasonModelOp hα_ball hα_inj c).toLinearMap =
      sarasonCoeffMatrix c := by
  ext ⟨i, r⟩ ⟨j, s⟩
  rw [LinearMap.toMatrix_apply]
  change (TauCeti.modelSpacePoleBasis hα_ball hα_inj n).repr
      (sarasonModelOp hα_ball hα_inj c (TauCeti.modelSpacePoleBasis hα_ball hα_inj n ⟨j, s⟩))
      ⟨i, r⟩ =
    sarasonCoeffMatrix c ⟨i, r⟩ ⟨j, s⟩
  rw [sarasonModelOp_basis, repr_sum_Iic, sarasonCoeffMatrix_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Fin.val_fin_le]
    split_ifs <;> rfl
  · simp [hij]

private lemma sum_Iic_fin_eq_sum_range {m : ℕ} (s : Fin m) {M : Type*} [AddCommMonoid M]
    (g : ℕ → M) :
    (∑ k ∈ Finset.Iic s, g k.1) = ∑ r ∈ Finset.range (s.1 + 1), g r :=
  Finset.sum_bij (fun k _ ↦ k.1)
    (fun _ hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_Iic.mp hk))))
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun r hr ↦ ⟨⟨r, lt_of_lt_of_le (Finset.mem_range.mp hr) s.2⟩,
      Finset.mem_Iic.mpr (Fin.le_def.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))), rfl⟩)
    (fun _ _ ↦ rfl)

private lemma adjoint_toeplitz_genSzegoKernel_eq_sum_Iic {N : ℕ} {α : Fin N → ℂ}
    (hα_ball : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) (hα_inj : Function.Injective α)
    {n : Fin N → ℕ} {a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha : a ∈ TauCeti.hardyMultiplierAlgebra) {φ : ℂ → ℂ}
    (hφ_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (TauCeti.toeplitz a (TauCeti.hardyBasis 0)).diskFunction z = φ z)
    (i : Fin N) (m : Fin (n i)) :
    ContinuousLinearMap.adjoint (TauCeti.toeplitz a)
        (TauCeti.modelSpacePoleBasis hα_ball hα_inj n ⟨i, m⟩ : TauCeti.HardySpace) =
      ((∑ k ∈ Finset.Iic m,
          starRingEnd ℂ (((m.1 - k.1).factorial : ℂ)⁻¹ * iteratedDeriv (m.1 - k.1) φ (α i)) •
            TauCeti.modelSpacePoleBasis hα_ball hα_inj n ⟨i, k⟩ :
          TauCeti.modelSpace (TauCeti.poleTuple α n) (TauCeti.poleTuple_mem_ball hα_ball n)) :
        TauCeti.HardySpace) := by
  have hev : (TauCeti.toeplitz a (TauCeti.hardyBasis 0)).diskFunction =ᶠ[𝓝 (α i)] φ :=
    eventuallyEq_iff_exists_mem.mpr
      ⟨Metric.ball 0 1, Metric.isOpen_ball.mem_nhds (hα_ball i), hφ_eq⟩
  rw [TauCeti.coe_modelSpacePoleBasis, TauCeti.HardySpace.adjoint_toeplitz_genSzegoKernel ha,
    Submodule.coe_sum]
  simp only [SetLike.val_smul, TauCeti.coe_modelSpacePoleBasis]
  symm
  refine (sum_Iic_fin_eq_sum_range m fun r ↦
    starRingEnd ℂ (((m.1 - r).factorial : ℂ)⁻¹ * iteratedDeriv (m.1 - r) φ (α i)) •
      TauCeti.HardySpace.genSzegoKernel ⟨α i, hα_ball i⟩ r).trans ?_
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [hev.iteratedDeriv_eq]

private lemma adjoint_toeplitz_modelSpace_eq_sarasonModelOp {N : ℕ} {α : Fin N → ℂ}
    (hα_ball : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) (hα_inj : Function.Injective α)
    {n : Fin N → ℕ} {c : ∀ i : Fin N, Fin (n i) → ℂ}
    {a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (ha : a ∈ TauCeti.hardyMultiplierAlgebra)
    {φ : ℂ → ℂ}
    (hφ_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (TauCeti.toeplitz a (TauCeti.hardyBasis 0)).diskFunction z = φ z)
    (hφ : HasClosedDiskInterpolation α n c φ) :
    (ContinuousLinearMap.adjoint (TauCeti.toeplitz a)).restrict
        (fun _ hf ↦ TauCeti.HardySpace.adjoint_toeplitz_mem_modelSpace ha hf) =
      sarasonModelOp hα_ball hα_inj c := by
  let b := TauCeti.modelSpacePoleBasis hα_ball hα_inj n
  apply ContinuousLinearMap.coe_inj.mp
  refine b.ext fun ⟨i, m⟩ ↦ Subtype.ext ?_
  change (ContinuousLinearMap.adjoint (TauCeti.toeplitz a)) (b ⟨i, m⟩ : TauCeti.HardySpace) =
    (sarasonModelOp hα_ball hα_inj c (b ⟨i, m⟩) : TauCeti.HardySpace)
  rw [adjoint_toeplitz_genSzegoKernel_eq_sum_Iic hα_ball hα_inj ha hφ_eq i m,
    sarasonModelOp_basis]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hmk : m.1 - k.1 < n i := Nat.lt_of_le_of_lt (Nat.sub_le m.1 k.1) m.2
  have hderiv := ((hasClosedDiskInterpolation_iff_iteratedDeriv hα_ball).mp hφ).2.2 i
    ⟨m.1 - k.1, hmk⟩
  rw [hderiv]

/-- When `a ∈ TauCeti.hardyMultiplierAlgebra` has disk function matching an interpolant `φ` on
`Metric.ball (0 : ℂ) 1`, the matrix in `TauCeti.modelSpacePoleBasis` of the restriction of
`(TauCeti.toeplitz a)†` to `TauCeti.modelSpace (TauCeti.poleTuple α n) _` equals
`Papers.arxiv_1412_0027.sarasonCoeffMatrix c`. -/
theorem toMatrix_adjoint_toeplitz_modelSpace_eq_sarasonCoeffMatrix
    {N : ℕ} {α : Fin N → ℂ} (hα_ball : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1)
    (hα_inj : Function.Injective α) {n : Fin N → ℕ} {c : ∀ i : Fin N, Fin (n i) → ℂ}
    {a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (ha : a ∈ TauCeti.hardyMultiplierAlgebra)
    {φ : ℂ → ℂ}
    (hφ_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (TauCeti.toeplitz a (TauCeti.hardyBasis 0)).diskFunction z = φ z)
    (hφ : HasClosedDiskInterpolation α n c φ) :
    LinearMap.toMatrix (TauCeti.modelSpacePoleBasis hα_ball hα_inj n)
        (TauCeti.modelSpacePoleBasis hα_ball hα_inj n)
        ((ContinuousLinearMap.adjoint (TauCeti.toeplitz a)).restrict
          (fun _ hf ↦ TauCeti.HardySpace.adjoint_toeplitz_mem_modelSpace ha hf)).toLinearMap =
      sarasonCoeffMatrix c := by
  rw [adjoint_toeplitz_modelSpace_eq_sarasonModelOp hα_ball hα_inj ha hφ_eq hφ,
    toMatrix_sarasonModelOp]

/-- The model-space operator `Papers.arxiv_1412_0027.sarasonModelOp` commutes with the compressed
backward shift `TauCeti.modelBackwardShift` on
`TauCeti.modelSpace (TauCeti.poleTuple α n) _`. -/
theorem sarasonModelOp_commute_modelBackwardShift {N : ℕ} {α : Fin N → ℂ}
    (hα_ball : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) (hα_inj : Function.Injective α)
    {n : Fin N → ℕ} (c : ∀ i : Fin N, Fin (n i) → ℂ) :
    sarasonModelOp hα_ball hα_inj c ∘L
        TauCeti.modelBackwardShift (TauCeti.poleTuple α n) (TauCeti.poleTuple_mem_ball hα_ball n) =
      TauCeti.modelBackwardShift (TauCeti.poleTuple α n) (TauCeti.poleTuple_mem_ball hα_ball n) ∘L
        sarasonModelOp hα_ball hα_inj c := by
  let K := TauCeti.modelSpace (TauCeti.poleTuple α n) (TauCeti.poleTuple_mem_ball hα_ball n)
  let b := TauCeti.modelSpacePoleBasis hα_ball hα_inj n
  let S : K →L[ℂ] K :=
    TauCeti.modelBackwardShift (TauCeti.poleTuple α n) (TauCeti.poleTuple_mem_ball hα_ball n)
  let T : K →L[ℂ] K := sarasonModelOp hα_ball hα_inj c
  apply ContinuousLinearMap.coe_inj.mp
  refine b.ext fun ⟨i, ⟨m, hm⟩⟩ ↦ ?_
  change T (S (b ⟨i, ⟨m, hm⟩⟩)) = S (T (b ⟨i, ⟨m, hm⟩⟩))
  let β (k : ℕ) : K := if hk : k < n i then b ⟨i, ⟨k, hk⟩⟩ else 0
  let γ (d : ℕ) : ℂ := if hd : d < n i then starRingEnd ℂ (c i ⟨d, hd⟩) else 0
  have hT_range {r : ℕ} (hr : r < n i) :
      T (b ⟨i, ⟨r, hr⟩⟩) = ∑ k ∈ Finset.range (r + 1), γ (r - k) • β k := by
    rw [show T = sarasonModelOp hα_ball hα_inj c from rfl, sarasonModelOp_basis]
    refine Finset.sum_bij (fun k _ ↦ k.1)
      (fun _ hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_Iic.mp hk))))
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hr⟩,
        Finset.mem_Iic.mpr (Fin.le_def.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))), rfl⟩)
      fun k _ ↦ ?_
    have hrk_lt : r - k.1 < n i := Nat.lt_of_le_of_lt (Nat.sub_le r k.1) hr
    simp [β, γ, k.2, hrk_lt, b]
  have hS0 (h0 : 0 < n i) : S (β 0) = (starRingEnd ℂ (α i)) • β 0 := by
    apply Subtype.ext
    simp only [β, h0, ↓reduceDIte, SetLike.val_smul]
    rw [TauCeti.coe_modelBackwardShift, TauCeti.coe_modelSpacePoleBasis,
      TauCeti.hardyBackwardShift_genSzegoKernel_zero]
  have hS_succ {k : ℕ} (hk : k + 1 < n i) :
      S (β (k + 1)) = β k + (starRingEnd ℂ (α i)) • β (k + 1) := by
    apply Subtype.ext
    have hk' : k < n i := Nat.lt_of_succ_lt hk
    simp only [β, hk, hk', ↓reduceDIte, Submodule.coe_add, SetLike.val_smul]
    rw [TauCeti.coe_modelBackwardShift, TauCeti.coe_modelSpacePoleBasis,
      TauCeti.coe_modelSpacePoleBasis, TauCeti.hardyBackwardShift_genSzegoKernel_succ]
  cases m with
  | zero =>
    have hS_b0 : S (b ⟨i, ⟨0, hm⟩⟩) = (starRingEnd ℂ (α i)) • b ⟨i, ⟨0, hm⟩⟩ := by
      simpa [β, hm] using hS0 hm
    rw [hS_b0, map_smul, hT_range hm, Finset.sum_range_one, Nat.sub_zero, map_smul, hS0 hm,
      smul_comm]
  | succ r =>
    have hr : r < n i := Nat.lt_of_succ_lt hm
    have hS_bs : S (b ⟨i, ⟨r + 1, hm⟩⟩) =
        b ⟨i, ⟨r, hr⟩⟩ + (starRingEnd ℂ (α i)) • b ⟨i, ⟨r + 1, hm⟩⟩ := by
      simpa [β, hm, hr] using hS_succ hm
    have hstep0 : γ (r + 1 - 0) • S (β 0) = (starRingEnd ℂ (α i)) • (γ (r + 1) • β 0) := by
      rw [Nat.sub_zero, hS0 (Nat.zero_lt_of_lt hm), smul_comm]
    have hstep (k : ℕ) (hk : k ∈ Finset.range (r + 1)) :
        γ (r + 1 - (k + 1)) • S (β (k + 1)) =
          γ (r - k) • β k + (starRingEnd ℂ (α i)) • (γ (r - k) • β (k + 1)) := by
      have hk_lt : k + 1 < n i :=
        lt_of_le_of_lt (Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) hm
      rw [Nat.succ_sub_succ_eq_sub, hS_succ hk_lt, smul_add, smul_comm]
    have hlhs_split :
        (∑ k ∈ Finset.range (r + 1 + 1), γ (r + 1 - k) • β k) =
          (∑ k ∈ Finset.range (r + 1), γ (r - k) • β (k + 1)) + γ (r + 1) • β 0 := by
      rw [Finset.sum_range_succ', Nat.sub_zero]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.succ_sub_succ_eq_sub]
    have hrhs_split :
        (∑ k ∈ Finset.range (r + 1 + 1), γ (r + 1 - k) • S (β k)) =
          (∑ k ∈ Finset.range (r + 1), γ (r + 1 - (k + 1)) • S (β (k + 1))) +
            γ (r + 1 - 0) • S (β 0) :=
      Finset.sum_range_succ' _ (r + 1)
    rw [hS_bs, map_add, map_smul, hT_range hr, hT_range hm, map_sum, hlhs_split]
    simp_rw [map_smul]
    rw [hrhs_split, hstep0, Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.smul_sum,
      smul_add, ← add_assoc]

end SarasonMatrixAndOperator

/-! ### Section 3.2: Sarason's Interpolation Condition -/

section SarasonCondition

private def submoduleIsoOfEq {K₁ K₂ : Submodule ℂ TauCeti.HardySpace} (h : K₁ = K₂) :
    K₁ ≃ₗᵢ[ℂ] K₂ where
  toFun x := ⟨x.1, h ▸ x.2⟩
  invFun x := ⟨x.1, h.symm ▸ x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

/-- **Sarason's interpolation characterization on the model space.** A holomorphic interpolant
`φ : B(0, 1) → \overline{B(0, 1)}` exists for distinct nodes `α` in `B(0, 1)` if and only if
`‖Papers.arxiv_1412_0027.sarasonModelOp hα_ball hα_inj c‖ ≤ 1`. -/
theorem exists_hasClosedDiskInterpolation_iff_contraction {N : ℕ} {α : Fin N → ℂ}
    (hα_ball : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) (hα_inj : Function.Injective α)
    {n : Fin N → ℕ} (c : ∀ i : Fin N, Fin (n i) → ℂ) :
    (∃ φ, HasClosedDiskInterpolation α n c φ) ↔
      ‖sarasonModelOp hα_ball hα_inj c‖ ≤ 1 := by
  let b := TauCeti.modelSpacePoleBasis hα_ball hα_inj n
  constructor
  · rintro ⟨φ, hφ⟩
    have hbd : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖φ z‖ ≤ 1 := fun z hz ↦
      mem_closedBall_zero_iff.mp (hφ.2.1 hz)
    obtain ⟨a, ha_alg, ha_norm, ha_disk⟩ :=
      TauCeti.exists_hardyMultiplier_of_differentiableOn_ball hφ.1 zero_le_one hbd
    have hT_eq : (ContinuousLinearMap.adjoint (TauCeti.toeplitz a)).restrict
        (fun _ hf ↦ TauCeti.HardySpace.adjoint_toeplitz_mem_modelSpace ha_alg hf) =
        sarasonModelOp hα_ball hα_inj c :=
      adjoint_toeplitz_modelSpace_eq_sarasonModelOp hα_ball hα_inj ha_alg ha_disk hφ
    rw [← hT_eq]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul, ← Submodule.norm_coe, ContinuousLinearMap.coe_restrict_apply]
    calc
      ‖ContinuousLinearMap.adjoint (TauCeti.toeplitz a) (x : TauCeti.HardySpace)‖
          ≤ ‖ContinuousLinearMap.adjoint (TauCeti.toeplitz a)‖ * ‖(x : TauCeti.HardySpace)‖ :=
            ContinuousLinearMap.le_opNorm _ _
      _ = ‖a‖ * ‖x‖ := by
            rw [LinearIsometryEquiv.norm_map, TauCeti.norm_toeplitz, Submodule.norm_coe]
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right ha_norm (norm_nonneg x)
      _ = ‖x‖ := one_mul ‖x‖
  · intro hTnorm
    let σ := TauCeti.poleTuple α n
    let hσ := TauCeti.poleTuple_mem_ball hα_ball n
    let θ := TauCeti.blaschkeBoundaryMultiplier σ hσ
    have hθ : TauCeti.IsInnerMultiplier θ :=
      TauCeti.isInnerMultiplier_blaschkeBoundaryMultiplier σ hσ
    have hK_eq : TauCeti.modelSpace σ hσ = TauCeti.innerModelSpace θ := by
      rw [TauCeti.modelSpace_def, TauCeti.innerModelSpace_def]
    let e := submoduleIsoOfEq hK_eq
    let T : TauCeti.innerModelSpace θ →L[ℂ] TauCeti.innerModelSpace θ :=
      e.toLinearIsometry.toContinuousLinearMap ∘L sarasonModelOp hα_ball hα_inj c ∘L
        e.symm.toLinearIsometry.toContinuousLinearMap
    have hT_apply (x : TauCeti.innerModelSpace θ) :
        T x = e (sarasonModelOp hα_ball hα_inj c (e.symm x)) :=
      rfl
    have hT_norm' : ‖T‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      rw [one_mul, hT_apply, e.norm_map]
      calc
        ‖sarasonModelOp hα_ball hα_inj c (e.symm x)‖
            ≤ ‖sarasonModelOp hα_ball hα_inj c‖ * ‖e.symm x‖ :=
              ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ‖e.symm x‖ := mul_le_mul_of_nonneg_right hTnorm (norm_nonneg _)
        _ = ‖x‖ := by rw [one_mul, e.symm.norm_map]
    have hTcomm : T ∘L TauCeti.innerBackwardShift θ hθ.mem_hardyMultiplierAlgebra =
        TauCeti.innerBackwardShift θ hθ.mem_hardyMultiplierAlgebra ∘L T := by
      refine ContinuousLinearMap.ext fun x ↦ Subtype.ext ?_
      have hx := DFunLike.congr_fun
        (sarasonModelOp_commute_modelBackwardShift hα_ball hα_inj c) (e.symm x)
      have hx' := congrArg (fun v : TauCeti.modelSpace σ hσ ↦ (v : TauCeti.HardySpace)) hx
      simp only [ContinuousLinearMap.comp_apply, TauCeti.coe_modelBackwardShift] at hx'
      have hshift_comm : e.symm (TauCeti.innerBackwardShift θ hθ.mem_hardyMultiplierAlgebra x) =
          TauCeti.modelBackwardShift σ hσ (e.symm x) := Subtype.ext <| by
        change (TauCeti.innerBackwardShift θ hθ.mem_hardyMultiplierAlgebra x : TauCeti.HardySpace) =
          (TauCeti.modelBackwardShift σ hσ (e.symm x) : TauCeti.HardySpace)
        rw [TauCeti.coe_innerBackwardShift, TauCeti.coe_modelBackwardShift,
          TauCeti.hardyBackwardShift_def]
        rfl
      change (T (TauCeti.innerBackwardShift θ hθ.mem_hardyMultiplierAlgebra x) :
          TauCeti.HardySpace) =
        (TauCeti.innerBackwardShift θ hθ.mem_hardyMultiplierAlgebra (T x) :
          TauCeti.HardySpace)
      rw [hT_apply, hT_apply, hshift_comm]
      change (sarasonModelOp hα_ball hα_inj c (TauCeti.modelBackwardShift σ hσ (e.symm x)) :
          TauCeti.HardySpace) =
        (TauCeti.innerBackwardShift θ hθ.mem_hardyMultiplierAlgebra
          (e (sarasonModelOp hα_ball hα_inj c (e.symm x))) : TauCeti.HardySpace)
      rw [TauCeti.coe_innerBackwardShift, ← TauCeti.hardyBackwardShift_def]
      exact hx'
    obtain ⟨φ, a, ha_alg, hφ_diff, hφ_maps, _, ha_disk, ha_ext⟩ :=
      TauCeti.sarason_disk_interpolation hθ T hT_norm' hTcomm
    refine ⟨φ, (hasClosedDiskInterpolation_iff_iteratedDeriv hα_ball).mpr ⟨hφ_diff, hφ_maps, ?_⟩⟩
    intro i j
    have hext_j :
        (∑ k ∈ Finset.Iic j,
            starRingEnd ℂ (((j.1 - k.1).factorial : ℂ)⁻¹ * iteratedDeriv (j.1 - k.1) φ (α i)) •
              b ⟨i, k⟩) =
          ∑ k ∈ Finset.Iic j,
            starRingEnd ℂ (c i ⟨j.1 - k.1, Nat.lt_of_le_of_lt (Nat.sub_le j.1 k.1) j.2⟩) •
              b ⟨i, k⟩ := by
      apply Subtype.ext
      have hval := ha_ext (e (b ⟨i, j⟩))
      rw [hT_apply, e.symm_apply_apply] at hval
      change ContinuousLinearMap.adjoint (TauCeti.toeplitz a) (b ⟨i, j⟩ : TauCeti.HardySpace) =
        (sarasonModelOp hα_ball hα_inj c (b ⟨i, j⟩) : TauCeti.HardySpace) at hval
      rw [adjoint_toeplitz_genSzegoKernel_eq_sum_Iic hα_ball hα_inj ha_alg ha_disk i j,
        sarasonModelOp_basis] at hval
      exact hval
    have hcoord := congrArg (fun u ↦ b.repr u ⟨i, ⟨0, Nat.zero_lt_of_lt j.2⟩⟩) hext_j
    dsimp only [b] at hcoord
    rw [repr_sum_Iic hα_ball hα_inj j, repr_sum_Iic hα_ball hα_inj j] at hcoord
    simp only [↓reduceIte, Nat.zero_le, ↓reduceDIte, Nat.sub_zero, Fin.eta] at hcoord
    exact (starRingEnd ℂ).injective hcoord

/-- A bounded linear operator `T : E →L[ℂ] E` on a complex Hilbert space is a contraction
(`‖T‖ ≤ 1`) if and only if `0 ≤ 1 - T† ∘L T` in the Loewner operator order. -/
theorem norm_le_one_iff_zero_le_one_sub_adjoint_comp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (T : E →L[ℂ] E) :
    ‖T‖ ≤ 1 ↔ 0 ≤ (1 - ContinuousLinearMap.adjoint T ∘L T) := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  have hSA : IsSelfAdjoint (1 - ContinuousLinearMap.adjoint T ∘L T) :=
    IsSelfAdjoint.sub ContinuousLinearMap.isPositive_one.isSelfAdjoint
      (ContinuousLinearMap.isPositive_adjoint_comp_self T).isSelfAdjoint
  constructor
  · intro hT
    refine ⟨hSA, fun x ↦ ?_⟩
    simp only [ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply, one_apply_eq_self,
      ContinuousLinearMap.comp_apply, inner_sub_left, ContinuousLinearMap.adjoint_inner_left,
      map_sub, inner_self_eq_norm_sq]
    have hTx : ‖T x‖ ≤ ‖x‖ := by simpa using T.le_of_opNorm_le hT x
    nlinarith [norm_nonneg (T x), norm_nonneg x]
  · rintro ⟨_, hpos⟩
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    have hx := hpos x
    simp only [ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply, one_apply_eq_self,
      ContinuousLinearMap.comp_apply, inner_sub_left, ContinuousLinearMap.adjoint_inner_left,
      map_sub, inner_self_eq_norm_sq] at hx
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

/-- Closed-disk interpolation solvability is equivalent to operator positivity
`0 ≤ 1 - T† ∘L T` for `T = Papers.arxiv_1412_0027.sarasonModelOp hα_ball hα_inj c`. -/
theorem exists_hasClosedDiskInterpolation_iff_one_sub_adjoint_comp_nonneg
    {N : ℕ} {α : Fin N → ℂ} (hα_ball : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1)
    (hα_inj : Function.Injective α) {n : Fin N → ℕ} (c : ∀ i : Fin N, Fin (n i) → ℂ) :
    (∃ φ, HasClosedDiskInterpolation α n c φ) ↔
      0 ≤ (1 - ContinuousLinearMap.adjoint (sarasonModelOp hα_ball hα_inj c) ∘L
        sarasonModelOp hα_ball hα_inj c) :=
  (exists_hasClosedDiskInterpolation_iff_contraction hα_ball hα_inj c).trans
    (norm_le_one_iff_zero_le_one_sub_adjoint_comp (sarasonModelOp hα_ball hα_inj c))

/-- Open-disk interpolation solvability is equivalent to
`‖Papers.arxiv_1412_0027.sarasonModelOp ...‖ ≤ 1` together with `‖c i ⟨0, hi⟩‖ < 1` at every node
of positive multiplicity. -/
theorem exists_hasDiskInterpolation_iff_contraction_and_norm_lt_one
    {N : ℕ} {α : Fin N → ℂ} (hα_ball : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1)
    (hα_inj : Function.Injective α) {n : Fin N → ℕ} (c : ∀ i : Fin N, Fin (n i) → ℂ) :
    (∃ φ, HasDiskInterpolation α n c φ) ↔
      ‖sarasonModelOp hα_ball hα_inj c‖ ≤ 1 ∧ ∀ i (hi : 0 < n i), ‖c i ⟨0, hi⟩‖ < 1 :=
  (exists_hasDiskInterpolation_iff_exists_hasClosedDiskInterpolation hα_ball).trans
    (and_congr_left' (exists_hasClosedDiskInterpolation_iff_contraction hα_ball hα_inj c))

end SarasonCondition

/-! ### Section 3.3: Gram Matrix `G` and Sarason Positivity Condition `G - Dᵀ G \bar{D} ≥ 0` -/

section SarasonGram

/-- The Gram matrix `G` of the generalized Szegő kernel family `{k_{α_i, m}}`, with `(⟨i, m⟩,
⟨j, r⟩)` entry `⟪k_{α_j, r}, k_{α_i, m}⟫_ℂ` (matching the first-linear pairing
`⟨k_{α_i, m}, k_{α_j, r}⟩`). -/
def sarasonGram {N : ℕ} {α : Fin N → ℂ} (hα_ball : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1)
    (n : Fin N → ℕ) :
    Matrix ((i : Fin N) × Fin (n i)) ((i : Fin N) × Fin (n i)) ℂ :=
  Matrix.of fun p q ↦
    ⟪TauCeti.HardySpace.genSzegoKernel ⟨α q.1, hα_ball q.1⟩ q.2.1,
      TauCeti.HardySpace.genSzegoKernel ⟨α p.1, hα_ball p.1⟩ p.2.1⟫_ℂ

/-- Definitional equality for `Papers.arxiv_1412_0027.sarasonGram`. -/
theorem sarasonGram_def {N : ℕ} {α : Fin N → ℂ} (hα_ball : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1)
    (n : Fin N → ℕ) :
    sarasonGram hα_ball n =
      Matrix.of fun p q ↦
        ⟪TauCeti.HardySpace.genSzegoKernel ⟨α q.1, hα_ball q.1⟩ q.2.1,
          TauCeti.HardySpace.genSzegoKernel ⟨α p.1, hα_ball p.1⟩ p.2.1⟫_ℂ := by
  rfl

/-- Entrywise evaluation of `Papers.arxiv_1412_0027.sarasonGram`. -/
@[simp, grind =]
theorem sarasonGram_apply {N : ℕ} {α : Fin N → ℂ} (hα_ball : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1)
    (n : Fin N → ℕ) (p q : (i : Fin N) × Fin (n i)) :
    sarasonGram hα_ball n p q =
      ⟪TauCeti.HardySpace.genSzegoKernel ⟨α q.1, hα_ball q.1⟩ q.2.1,
        TauCeti.HardySpace.genSzegoKernel ⟨α p.1, hα_ball p.1⟩ p.2.1⟫_ℂ := by
  rfl

/-- The Gram matrix `Papers.arxiv_1412_0027.sarasonGram hα_ball n` is Hermitian. -/
theorem sarasonGram_isHermitian {N : ℕ} {α : Fin N → ℂ}
    (hα_ball : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) (n : Fin N → ℕ) :
    (sarasonGram hα_ball n).IsHermitian :=
  Matrix.IsHermitian.ext fun p q ↦ by
    simp only [Complex.star_def, sarasonGram_apply, inner_conj_symm]

/-- The Hermitian Sarason matrix `G - Dᵀ * G * D.map (starRingEnd ℂ)` indexed by
`(i : Fin N) × Fin (n i)`. -/
def sarasonGramDiff {N : ℕ} {α : Fin N → ℂ} (hα_ball : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1)
    {n : Fin N → ℕ} (c : ∀ i : Fin N, Fin (n i) → ℂ) :
    Matrix ((i : Fin N) × Fin (n i)) ((i : Fin N) × Fin (n i)) ℂ :=
  sarasonGram hα_ball n -
    (sarasonCoeffMatrix c)ᵀ * sarasonGram hα_ball n * (sarasonCoeffMatrix c).map (starRingEnd ℂ)

/-- Definitional equality for `Papers.arxiv_1412_0027.sarasonGramDiff`. -/
theorem sarasonGramDiff_def {N : ℕ} {α : Fin N → ℂ} (hα_ball : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1)
    {n : Fin N → ℕ} (c : ∀ i : Fin N, Fin (n i) → ℂ) :
    sarasonGramDiff hα_ball c =
      sarasonGram hα_ball n -
        (sarasonCoeffMatrix c)ᵀ * sarasonGram hα_ball n *
          (sarasonCoeffMatrix c).map (starRingEnd ℂ) := by
  rfl

private lemma conjTranspose_transpose_sarasonCoeffMatrix {N : ℕ} {n : Fin N → ℕ}
    (c : ∀ i : Fin N, Fin (n i) → ℂ) :
    ((sarasonCoeffMatrix c)ᵀ)ᴴ = (sarasonCoeffMatrix c).map (starRingEnd ℂ) := by
  ext p q
  simp [Matrix.conjTranspose_apply]

/-- The Sarason difference matrix `Papers.arxiv_1412_0027.sarasonGramDiff hα_ball c` is
Hermitian. -/
theorem sarasonGramDiff_isHermitian {N : ℕ} {α : Fin N → ℂ}
    (hα_ball : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) {n : Fin N → ℕ}
    (c : ∀ i : Fin N, Fin (n i) → ℂ) :
    (sarasonGramDiff hα_ball c).IsHermitian := by
  rw [sarasonGramDiff_def, ← conjTranspose_transpose_sarasonCoeffMatrix]
  exact (sarasonGram_isHermitian hα_ball n).sub
    (Matrix.isHermitian_mul_mul_conjTranspose _ (sarasonGram_isHermitian hα_ball n))

/-- Entrywise evaluation of `Papers.arxiv_1412_0027.sarasonGramDiff` in terms of
`Papers.arxiv_1412_0027.sarasonGram` and `Papers.arxiv_1412_0027.sarasonCoeffBlock`. -/
theorem sarasonGramDiff_apply_eq_sub {N : ℕ} {α : Fin N → ℂ}
    (hα_ball : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) {n : Fin N → ℕ}
    (c : ∀ i : Fin N, Fin (n i) → ℂ) (p q : (i : Fin N) × Fin (n i)) :
    sarasonGramDiff hα_ball c p q =
      sarasonGram hα_ball n p q -
        ∑ a : Fin (n p.1), ∑ b : Fin (n q.1),
          sarasonCoeffBlock (n p.1) (c p.1) a p.2 *
            sarasonGram hα_ball n ⟨p.1, a⟩ ⟨q.1, b⟩ *
            starRingEnd ℂ (sarasonCoeffBlock (n q.1) (c q.1) b q.2) := by
  rw [sarasonGramDiff_def, Matrix.sub_apply, Matrix.mul_apply]
  congr 1
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, sarasonCoeffMatrix_apply]
  rw [Fintype.sum_sigma]
  simp_rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single q.1
    (fun j _ hj ↦ Finset.sum_eq_zero fun b _ ↦ by simp [hj])
    (fun hq ↦ absurd (Finset.mem_univ q.1) hq)]
  have hinner (b : Fin (n q.1)) :
      (∑ i : Fin N, ∑ a : Fin (n i),
        (if i = p.1 then
          if a.1 ≤ p.2.1 then
            starRingEnd ℂ
              (c p.1 ⟨p.2.1 - a.1, Nat.lt_of_le_of_lt (Nat.sub_le p.2.1 a.1) p.2.2⟩)
          else 0
        else 0) *
          sarasonGram hα_ball n ⟨i, a⟩ ⟨q.1, b⟩) =
        ∑ a : Fin (n p.1),
          sarasonCoeffBlock (n p.1) (c p.1) a p.2 *
            sarasonGram hα_ball n ⟨p.1, a⟩ ⟨q.1, b⟩ := by
    rw [Finset.sum_eq_single p.1
      (fun i _ hi ↦ Finset.sum_eq_zero fun a _ ↦ by simp [hi])
      (fun hp ↦ absurd (Finset.mem_univ p.1) hp)]
    simp [sarasonCoeffBlock_apply]
  simp_rw [hinner, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [↓reduceIte, Fin.val_fin_le, sarasonCoeffBlock_apply, mul_assoc]

/-- Entrywise evaluation of `Papers.arxiv_1412_0027.sarasonGramDiff` expanded over
upper-triangular index ranges `Finset.Iic p.2` and `Finset.Iic q.2`. -/
@[simp, grind =]
theorem sarasonGramDiff_apply {N : ℕ} {α : Fin N → ℂ}
    (hα_ball : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) {n : Fin N → ℕ}
    (c : ∀ i : Fin N, Fin (n i) → ℂ) (p q : (i : Fin N) × Fin (n i)) :
    sarasonGramDiff hα_ball c p q =
      ⟪TauCeti.HardySpace.genSzegoKernel ⟨α q.1, hα_ball q.1⟩ q.2.1,
        TauCeti.HardySpace.genSzegoKernel ⟨α p.1, hα_ball p.1⟩ p.2.1⟫_ℂ -
        ∑ a ∈ Finset.Iic p.2, ∑ b ∈ Finset.Iic q.2,
          starRingEnd ℂ
              (c p.1 ⟨p.2.1 - a.1, Nat.lt_of_le_of_lt (Nat.sub_le p.2.1 a.1) p.2.2⟩) *
            ⟪TauCeti.HardySpace.genSzegoKernel ⟨α q.1, hα_ball q.1⟩ b.1,
              TauCeti.HardySpace.genSzegoKernel ⟨α p.1, hα_ball p.1⟩ a.1⟫_ℂ *
            c q.1 ⟨q.2.1 - b.1, Nat.lt_of_le_of_lt (Nat.sub_le q.2.1 b.1) q.2.2⟩ := by
  rw [sarasonGramDiff_apply_eq_sub, sarasonGram_apply]
  congr 1
  have hIic {m : ℕ} (x : Fin m) (f : Fin m → ℂ) :
      (∑ a : Fin m, if a ≤ x then f a else 0) = ∑ a ∈ Finset.Iic x, f a := by
    rw [← Finset.sum_filter]
    congr 1
    ext a
    simp
  have hsub (a : Fin (n p.1)) :
      (∑ b : Fin (n q.1),
        sarasonCoeffBlock (n p.1) (c p.1) a p.2 *
          sarasonGram hα_ball n ⟨p.1, a⟩ ⟨q.1, b⟩ *
          starRingEnd ℂ (sarasonCoeffBlock (n q.1) (c q.1) b q.2)) =
        if a ≤ p.2 then
          ∑ b ∈ Finset.Iic q.2,
            starRingEnd ℂ
                (c p.1 ⟨p.2.1 - a.1, Nat.lt_of_le_of_lt (Nat.sub_le p.2.1 a.1) p.2.2⟩) *
              ⟪TauCeti.HardySpace.genSzegoKernel ⟨α q.1, hα_ball q.1⟩ b.1,
                TauCeti.HardySpace.genSzegoKernel ⟨α p.1, hα_ball p.1⟩ a.1⟫_ℂ *
              c q.1 ⟨q.2.1 - b.1, Nat.lt_of_le_of_lt (Nat.sub_le q.2.1 b.1) q.2.2⟩
        else 0 := by
    by_cases ha : a ≤ p.2
    · rw [ite_eq_left ha, ← hIic q.2]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hb : b ≤ q.2
      · simp [sarasonCoeffBlock_apply, ha, hb]
      · simp [sarasonCoeffBlock_apply, hb]
    · rw [ite_eq_right ha]
      exact Finset.sum_eq_zero fun b _ ↦ by simp [sarasonCoeffBlock_apply, ha]
  simp_rw [hsub]
  exact hIic p.2 _

private lemma inner_sum_conj_basis_eq_dotProduct_sarasonGram {N : ℕ} {α : Fin N → ℂ}
    (hα_ball : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) (hα_inj : Function.Injective α)
    {n : Fin N → ℕ} (z : ((i : Fin N) × Fin (n i)) → ℂ) :
    let b := TauCeti.modelSpacePoleBasis hα_ball hα_inj n
    let w := ∑ p, starRingEnd ℂ (z p) • b p
    ⟪w, w⟫_ℂ = star z ⬝ᵥ (sarasonGram hα_ball n *ᵥ z) := by
  intro b w
  have hinner (p q : (i : Fin N) × Fin (n i)) : ⟪b q, b p⟫_ℂ = sarasonGram hα_ball n p q := by
    rw [sarasonGram_apply, Submodule.coe_inner, TauCeti.coe_modelSpacePoleBasis,
      TauCeti.coe_modelSpacePoleBasis]
  dsimp only [w]
  rw [sum_inner]
  simp_rw [inner_sum, inner_smul_left, inner_smul_right, RingHomCompTriple.comp_apply,
    RingHom.id_apply, hinner, dotProduct, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [Pi.star_apply, Complex.star_def]
  ring

private lemma sarasonModelOp_sum_conj_basis {N : ℕ} {α : Fin N → ℂ}
    (hα_ball : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) (hα_inj : Function.Injective α)
    {n : Fin N → ℕ} (c : ∀ i : Fin N, Fin (n i) → ℂ)
    (x : ((i : Fin N) × Fin (n i)) → ℂ) :
    let b := TauCeti.modelSpacePoleBasis hα_ball hα_inj n
    sarasonModelOp hα_ball hα_inj c (∑ q, starRingEnd ℂ (x q) • b q) =
      ∑ a, starRingEnd ℂ (((sarasonCoeffMatrix c).map (starRingEnd ℂ) *ᵥ x) a) • b a := by
  intro b
  have hcoord (q a : (i : Fin N) × Fin (n i)) :
      b.repr (sarasonModelOp hα_ball hα_inj c (b q)) a = sarasonCoeffMatrix c a q := by
    rw [← toMatrix_sarasonModelOp hα_ball hα_inj c, LinearMap.toMatrix_apply]
    rfl
  have hTb (q : (i : Fin N) × Fin (n i)) :
      sarasonModelOp hα_ball hα_inj c (b q) = ∑ a, sarasonCoeffMatrix c a q • b a := by
    conv_lhs => rw [← b.sum_repr (sarasonModelOp hα_ball hα_inj c (b q))]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hcoord q a]
  rw [map_sum]
  simp_rw [map_smul, hTb, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  simp [Matrix.mulVec, dotProduct, map_sum, mul_comm]

/-- Exact quadratic-form identity relating `Papers.arxiv_1412_0027.sarasonGramDiff` to the
defect of `Papers.arxiv_1412_0027.sarasonModelOp`: for `u = ∑ p, starRingEnd ℂ (x p) • b p`,
`star x ⬝ᵥ (sarasonGramDiff hα_ball c *ᵥ x) = ⟪u, u⟫_ℂ - ⟪T u, T u⟫_ℂ`. -/
theorem sarasonGramDiff_quadratic_form {N : ℕ} {α : Fin N → ℂ}
    (hα_ball : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) (hα_inj : Function.Injective α)
    {n : Fin N → ℕ} (c : ∀ i : Fin N, Fin (n i) → ℂ)
    (x : ((i : Fin N) × Fin (n i)) → ℂ) :
    let b := TauCeti.modelSpacePoleBasis hα_ball hα_inj n
    let u := ∑ p, starRingEnd ℂ (x p) • b p
    star x ⬝ᵥ (sarasonGramDiff hα_ball c *ᵥ x) =
      ⟪u, u⟫_ℂ - ⟪sarasonModelOp hα_ball hα_inj c u, sarasonModelOp hα_ball hα_inj c u⟫_ℂ := by
  intro b u
  let y := (sarasonCoeffMatrix c).map (starRingEnd ℂ) *ᵥ x
  have hu : ⟪u, u⟫_ℂ = star x ⬝ᵥ (sarasonGram hα_ball n *ᵥ x) :=
    inner_sum_conj_basis_eq_dotProduct_sarasonGram hα_ball hα_inj x
  have hTu : ⟪sarasonModelOp hα_ball hα_inj c u, sarasonModelOp hα_ball hα_inj c u⟫_ℂ =
      star y ⬝ᵥ (sarasonGram hα_ball n *ᵥ y) := by
    rw [show sarasonModelOp hα_ball hα_inj c u = ∑ a, starRingEnd ℂ (y a) • b a from
      sarasonModelOp_sum_conj_basis hα_ball hα_inj c x]
    exact inner_sum_conj_basis_eq_dotProduct_sarasonGram hα_ball hα_inj y
  have hy_eq : star y ⬝ᵥ (sarasonGram hα_ball n *ᵥ y) =
      star x ⬝ᵥ (((sarasonCoeffMatrix c)ᵀ * sarasonGram hα_ball n *
        (sarasonCoeffMatrix c).map (starRingEnd ℂ)) *ᵥ x) := by
    calc
      star y ⬝ᵥ (sarasonGram hα_ball n *ᵥ y)
          = ((star x ᵥ* ((sarasonCoeffMatrix c).map (starRingEnd ℂ))ᴴ) ᵥ*
              sarasonGram hα_ball n) ⬝ᵥ
              ((sarasonCoeffMatrix c).map (starRingEnd ℂ) *ᵥ x) := by
            simp only [y, Matrix.star_mulVec, Matrix.dotProduct_mulVec]
      _ = (star x ᵥ* ((sarasonCoeffMatrix c)ᵀ * sarasonGram hα_ball n)) ⬝ᵥ
            ((sarasonCoeffMatrix c).map (starRingEnd ℂ) *ᵥ x) := by
          rw [← conjTranspose_transpose_sarasonCoeffMatrix, Matrix.conjTranspose_conjTranspose,
            Matrix.vecMul_vecMul]
      _ = star x ⬝ᵥ (((sarasonCoeffMatrix c)ᵀ * sarasonGram hα_ball n *
            (sarasonCoeffMatrix c).map (starRingEnd ℂ)) *ᵥ x) := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec]
  rw [hu, hTu, hy_eq, sarasonGramDiff_def, Matrix.sub_mulVec, dotProduct_sub]

/-- Positive semidefiniteness of `Papers.arxiv_1412_0027.sarasonGramDiff hα_ball c` is
equivalent to contractivity `‖Papers.arxiv_1412_0027.sarasonModelOp hα_ball hα_inj c‖ ≤ 1`. -/
theorem posSemidef_sarasonGramDiff_iff_contraction {N : ℕ} {α : Fin N → ℂ}
    (hα_ball : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) (hα_inj : Function.Injective α)
    {n : Fin N → ℕ} (c : ∀ i : Fin N, Fin (n i) → ℂ) :
    (sarasonGramDiff hα_ball c).PosSemidef ↔ ‖sarasonModelOp hα_ball hα_inj c‖ ≤ 1 := by
  let b := TauCeti.modelSpacePoleBasis hα_ball hα_inj n
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hnonneg⟩ ↦ ?_, fun hTnorm ↦ ⟨sarasonGramDiff_isHermitian hα_ball c, fun x ↦ ?_⟩⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
    rw [one_mul]
    let x : ((i : Fin N) × Fin (n i)) → ℂ := fun p ↦ starRingEnd ℂ (b.repr u p)
    have hu_eq : ∑ p, starRingEnd ℂ (x p) • b p = u := by
      simpa only [x, RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.conj_conj] using
        b.sum_repr u
    have hq := sarasonGramDiff_quadratic_form hα_ball hα_inj c x
    dsimp only at hq
    rw [hu_eq] at hq
    have hpos : 0 ≤ ⟪u, u⟫_ℂ -
        ⟪sarasonModelOp hα_ball hα_inj c u, sarasonModelOp hα_ball hα_inj c u⟫_ℂ :=
      hq ▸ hnonneg x
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
      ← RCLike.ofReal_pow, ← RCLike.ofReal_sub, RCLike.ofReal_nonneg] at hpos
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
  · have hq := sarasonGramDiff_quadratic_form hα_ball hα_inj c x
    dsimp only at hq
    rw [hq, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
      ← RCLike.ofReal_pow, ← RCLike.ofReal_sub, RCLike.ofReal_nonneg]
    set u := ∑ p, starRingEnd ℂ (x p) • b p
    have hTu : ‖sarasonModelOp hα_ball hα_inj c u‖ ≤ ‖u‖ := by
      simpa using (sarasonModelOp hα_ball hα_inj c).le_of_opNorm_le hTnorm u
    nlinarith [norm_nonneg (sarasonModelOp hα_ball hα_inj c u), norm_nonneg u]

/-- **Sarason positivity criterion (closed-disk target, Eq. (4), `main.tex:237-264`).**
For distinct nodes `α` in `B(0, 1)`, a closed-disk interpolant exists if and only if
`G - Dᵀ G \bar{D} ≥ 0`. -/
theorem exists_hasClosedDiskInterpolation_iff_posSemidef_sarasonGramDiff
    {N : ℕ} {α : Fin N → ℂ} (hα_ball : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1)
    (hα_inj : Function.Injective α) {n : Fin N → ℕ} (c : ∀ i : Fin N, Fin (n i) → ℂ) :
    (∃ φ, HasClosedDiskInterpolation α n c φ) ↔ (sarasonGramDiff hα_ball c).PosSemidef :=
  (exists_hasClosedDiskInterpolation_iff_contraction hα_ball hα_inj c).trans
    (posSemidef_sarasonGramDiff_iff_contraction hα_ball hα_inj c).symm

/-- **Sarason positivity criterion (open-disk target, Eq. (4), `main.tex:237-264`).**
For distinct nodes `α` in `B(0, 1)`, an open-disk interpolant exists if and only if
`G - Dᵀ G \bar{D} ≥ 0` and `‖c i ⟨0, hi⟩‖ < 1` for every node of positive multiplicity. -/
theorem exists_hasDiskInterpolation_iff_posSemidef_sarasonGramDiff
    {N : ℕ} {α : Fin N → ℂ} (hα_ball : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1)
    (hα_inj : Function.Injective α) {n : Fin N → ℕ} (c : ∀ i : Fin N, Fin (n i) → ℂ) :
    (∃ φ, HasDiskInterpolation α n c φ) ↔
      (sarasonGramDiff hα_ball c).PosSemidef ∧ ∀ i (hi : 0 < n i), ‖c i ⟨0, hi⟩‖ < 1 :=
  (exists_hasDiskInterpolation_iff_contraction_and_norm_lt_one hα_ball hα_inj c).trans
    (and_congr_left' (posSemidef_sarasonGramDiff_iff_contraction hα_ball hα_inj c).symm)

end SarasonGram

end Papers.arxiv_1412_0027

end
