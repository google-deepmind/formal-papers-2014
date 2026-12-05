module

public import PaperLib.Analysis.Complex.HardySpace.ModelSpaceBasis
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_1412_0027.Defs

import Mathlib.Analysis.Complex.Order

/-!
# Counterexamples for Statement Discrepancies in `arXiv:1412.0027v2`

Formal counterexamples on genuine `Complex`, `Matrix`, and `TauCeti.modelSpace` carriers
satisfying every standing hypothesis of Tran Duc-Anh, *Une note sur l'article de S. Takahashi*
(`main.tex`, `arXiv:1412.0027v2`, submitted `2014-11-28`, revised
`2015-09-03`, public domain `CC0 1.0`), documenting three statement discrepancies together with the
corresponding repaired checks (see `Papers/arxiv_1412_0027/README.md`, `## Formalization Notes`).

## Main declarations

* `Papers.arxiv_1412_0027.erratum_probleme_literal_counterexample`: refutes the literal display
  in Eq. (1) (line 121), which omits the prescribed coefficients `c_{ij}`, in both directions: with
  `N = 1`, `α 0 = 0`, `n 0 = 1`, `c 0 0 = 0`, the Takahashi matrix is `1 ≥ 0` yet no holomorphic
  `φ : 𝔻 → 𝔻` satisfies the literal display; conversely with `c₂ 0 0 = 2`, the Takahashi matrix
  fails positive semidefiniteness yet `φ ≡ 1` satisfies the literal display into `closedBall 0 1`.
* `Papers.arxiv_1412_0027.erratum_open_disk_target_counterexample`: refutes the unguarded
  open-disk target `φ : 𝔻 → 𝔻` in Eq. (1), Section 2 (Théorème 3, *Condition de S. Takahashi*,
  lines 146–149), and Section 3 (*Condition d'interpolation* and Eq. (4), lines 237–264): for
  `N = 1`, `α 0 = 0`, `n 0 = 1`, `c 0 0 = 1`, the Takahashi matrix is `0 ≥ 0` and the identity
  operator `T = id` on `K` commutes with `S^*|_K`, is a contraction (`‖T‖ ≤ 1`,
  `0 ≤ 1 - T^* T`), and acts by `T k_{0,0} = \bar{1} • k_{0,0}`, yet no open-disk interpolant
  `HasDiskInterpolation` exists (while `φ ≡ 1` satisfies `HasClosedDiskInterpolation`).
* `Papers.arxiv_1412_0027.erratum_operator_index_counterexample`: refutes the literal operator
  formula `T k_{\alpha_i, m} = \sum_{k=0}^m \bar{c}_{ik} k_{\alpha_i, k}` (lines 229–231): for
  `N = 1`, `α 0 = 0`, `n 0 = 2`, `c 0 = ![0, 1]`, the literal operator `T_lit` on `K` neither
  commutes with `S^*|_K` nor has matrix `D = C^*` in `TauCeti.modelSpacePoleBasis`, whereas the
  repaired operator `T_rep` (`k_{0,0} ↦ 0`, `k_{0,1} ↦ k_{0,0}`) commutes with `S^*|_K`, has matrix
  `C^*`, and the Takahashi matrix for this data is positive semidefinite.

## Source correspondence

* `main.tex`, Section 1 (Eq. (1), line 121):
  `Papers.arxiv_1412_0027.erratum_probleme_literal_counterexample`.
* `main.tex`, Section 1 (Eq. (1), line 120), Section 2 (Théorème 3,
  lines 146–149), and Section 3 (*Condition d'interpolation* and Eq. (4), lines 237–264):
  `Papers.arxiv_1412_0027.erratum_open_disk_target_counterexample`.
* `main.tex`, Section 3 (lines 229–235):
  `Papers.arxiv_1412_0027.erratum_operator_index_counterexample`.
-/

public section

noncomputable section

open Asymptotics Filter Metric Set Topology
open scoped ComplexOrder Matrix

namespace Papers.arxiv_1412_0027

/-! ### Private Helper Lemmas for Low-Order Kernel Computations -/

private lemma takahashiGammaEntry_zero_zero (k l : ℕ) :
    takahashiGammaEntry 0 0 k l = if k = l then 1 else 0 := by
  have h1 : (1 : ℂ) - 0 * starRingEnd ℂ 0 ≠ 0 := by norm_num
  rw [takahashiGammaEntry_eq_sum h1 k l]
  by_cases hkl : k = l
  · subst hkl
    rw [ite_eq_left rfl, min_self, Finset.sum_eq_single k]
    · simp [Nat.factorial_ne_zero]
    · intro m hm hmk
      rw [Finset.mem_range] at hm
      have hpos : k - m ≠ 0 := by omega
      simp [zero_pow hpos]
    · intro hk
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk
  · rw [ite_eq_right hkl]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    rcases lt_or_gt_of_ne hkl with hlt | hgt
    · have hpos : l - m ≠ 0 := by omega
      simp [zero_pow hpos]
    · have hpos : k - m ≠ 0 := by omega
      simp [zero_pow hpos]

private lemma isBigO_sub_one_at_zero_implies_eval_one {φ : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hO : (fun z : ℂ ↦ φ z - ∑ j : Fin 1, (z - 0) ^ (j : ℕ)) =O[𝓝 (0 : ℂ)]
      fun z : ℂ ↦ (z - 0) ^ (1 : ℕ)) :
    φ 0 = 1 := by
  have hAn : AnalyticAt ℂ φ 0 :=
    hdiff.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
  have hO' :
      (fun z : ℂ ↦ φ z - ∑ j : Fin 1, (fun _ : Fin 1 ↦ (1 : ℂ)) j * (z - 0) ^ (j : ℕ)) =O[𝓝 0]
        fun z : ℂ ↦ (z - 0) ^ (1 : ℕ) := by
    simpa only [one_mul] using hO
  have hderiv := (analyticAt_isBigO_sub_sum_pow_iff_iteratedDeriv hAn).mp hO' ⟨0, zero_lt_one⟩
  simpa only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, iteratedDeriv_zero] using hderiv

/-! ### Discrepancy 1: Missing Coefficients `c_{ij}` in Eq. (1) (Line 121) -/

/-- Counterexample to the literal interpolation display in Eq. (1) (line 121 of
`main.tex`), which omits the coefficients `c_{ij}` from the sum
`\sum_{j=0}^{n_i - 1} (z - \alpha_i)^j + O((z - \alpha_i)^{n_i})`:
1. With `N = 1`, `α = fun _ ↦ 0` (injective in `Metric.ball 0 1`), `n = fun _ ↦ 1`, and
   `c = fun _ _ ↦ 0`, the Takahashi matrix equals `1` and is positive semidefinite, yet no
   holomorphic `φ : Metric.ball 0 1 → Metric.ball 0 1` satisfies the literal display (since the
   literal display forces `φ 0 = 1 ∉ Metric.ball 0 1`).
2. Conversely, with `c₂ = fun _ _ ↦ 2`, the Takahashi matrix fails to be positive semidefinite
   (its sole diagonal entry is `-3`), yet `φ = fun _ ↦ 1` is holomorphic on `Metric.ball 0 1`,
   maps `Metric.ball 0 1` into `Metric.closedBall 0 1`, and satisfies the literal display. -/
theorem erratum_probleme_literal_counterexample :
    let α : Fin 1 → ℂ := fun _ ↦ 0
    let n : Fin 1 → ℕ := fun _ ↦ 1
    let c : ∀ i : Fin 1, Fin (n i) → ℂ := fun _ _ ↦ 0
    let c₂ : ∀ i : Fin 1, Fin (n i) → ℂ := fun _ _ ↦ 2
    (∀ i, α i ∈ Metric.ball (0 : ℂ) 1) ∧ Function.Injective α ∧
      takahashiMatrix α c = 1 ∧ (takahashiMatrix α c).PosSemidef ∧
      (¬ ∃ φ : ℂ → ℂ,
        DifferentiableOn ℂ φ (Metric.ball 0 1) ∧
          Set.MapsTo φ (Metric.ball 0 1) (Metric.ball 0 1) ∧
          ∀ i : Fin 1,
            (fun z : ℂ ↦ φ z - ∑ j : Fin (n i), (z - α i) ^ (j : ℕ)) =O[𝓝 (α i)]
              fun z : ℂ ↦ (z - α i) ^ n i) ∧
      ¬ (takahashiMatrix α c₂).PosSemidef ∧
      (DifferentiableOn ℂ (fun _ : ℂ ↦ (1 : ℂ)) (Metric.ball 0 1) ∧
        Set.MapsTo (fun _ : ℂ ↦ (1 : ℂ)) (Metric.ball 0 1) (Metric.closedBall 0 1) ∧
        ∀ i : Fin 1,
          (fun z : ℂ ↦ (1 : ℂ) - ∑ j : Fin (n i), (z - α i) ^ (j : ℕ)) =O[𝓝 (α i)]
            fun z : ℂ ↦ (z - α i) ^ n i) := by
  intro α n c c₂
  have hMat1 : takahashiMatrix α c = 1 := by
    ext p q
    rcases p with ⟨i, r⟩
    rcases q with ⟨j, s⟩
    fin_cases i; fin_cases j; fin_cases r; fin_cases s
    simp [takahashiMatrix_apply, takahashiGammaEntry_zero_zero, α, c]
  have hNotPos₂ : ¬ (takahashiMatrix α c₂).PosSemidef := by
    intro hpos
    have hdiag : (0 : ℂ) ≤ takahashiMatrix α c₂ ⟨0, ⟨0, zero_lt_one⟩⟩ ⟨0, ⟨0, zero_lt_one⟩⟩ :=
      hpos.diag_nonneg
    have hval : takahashiMatrix α c₂ ⟨0, ⟨0, zero_lt_one⟩⟩ ⟨0, ⟨0, zero_lt_one⟩⟩ = -3 := by
      rw [takahashiMatrix_apply_eq_sub, takahashiGamma_apply]
      dsimp only [α, n, c₂]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Fin.zero_eta,
        takahashiCoeffBlock_apply, le_of_subsingleton, ↓reduceIte, takahashiGamma_apply,
        takahashiGammaEntry_zero_zero, Fin.val_eq_zero, Finset.sum_const, Finset.card_singleton,
        one_smul, mul_one, map_ofNat]
      norm_num
    rw [hval] at hdiag
    have hre : (0 : ℝ) ≤ (-3 : ℂ).re := (Complex.le_def.mp hdiag).1
    norm_num at hre
  refine ⟨fun _ ↦ Metric.mem_ball_self zero_lt_one, fun i j _ ↦ Subsingleton.elim i j, hMat1,
    hMat1 ▸ Matrix.PosSemidef.one, ?_, hNotPos₂, differentiableOn_const 1,
    fun _ _ ↦ by simp [Metric.mem_closedBall], fun i ↦ ?_⟩
  · rintro ⟨φ, hdiff, hmaps, hO⟩
    have hφ0 : φ 0 = 1 := isBigO_sub_one_at_zero_implies_eval_one hdiff (hO 0)
    have hmem : φ 0 ∈ Metric.ball (0 : ℂ) 1 := hmaps (Metric.mem_ball_self zero_lt_one)
    rw [hφ0, Metric.mem_ball, dist_zero_right, norm_one] at hmem
    exact lt_irrefl 1 hmem
  · fin_cases i
    have hsub : (fun z : ℂ ↦ (1 : ℂ) - ∑ j : Fin 1, (z - 0) ^ (j : ℕ)) = fun _ ↦ 0 := by
      ext z; simp
    rw [hsub]
    exact Asymptotics.isBigO_zero _ _

/-! ### Discrepancy 2: Open-Disk Target `\mathbb{D}` vs Closed-Disk `\overline{\mathbb{D}}` -/

/-- Counterexample showing that with open-disk target `Metric.ball (0 : ℂ) 1` (Section 1 line 120,
Section 2 lines 146–149, Section 3 lines 237–240 of `main.tex`),
neither `A ≥ 0` nor `1 - T^* T ≥ 0` suffices for solvability without assuming `‖c i 0‖ < 1` or
relaxing the target to `Metric.closedBall (0 : ℂ) 1`:
for `N = 1`, `α = fun _ ↦ 0` (injective in `Metric.ball 0 1`), `n = fun _ ↦ 1`, and
`c = fun _ _ ↦ 1`, the Takahashi matrix equals `0` and is positive semidefinite, and on the model
space `K = TauCeti.modelSpace (TauCeti.poleTuple α n) _`, the identity operator `T = id` commutes
with `S_K`, satisfies `‖T‖ ≤ 1`, `0 ≤ 1 - T^* T`, and `T k_{0,0} = \bar{1} • k_{0,0}`, yet no
open-disk interpolant `HasDiskInterpolation α n c φ` exists (whereas `φ = fun _ ↦ 1` satisfies
`HasClosedDiskInterpolation α n c φ`). -/
theorem erratum_open_disk_target_counterexample :
    let α : Fin 1 → ℂ := fun _ ↦ 0
    let n : Fin 1 → ℕ := fun _ ↦ 1
    let c : ∀ i : Fin 1, Fin (n i) → ℂ := fun _ _ ↦ 1
    let hα : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1 := fun _ ↦ Metric.mem_ball_self zero_lt_one
    let hα_inj : Function.Injective α := fun i j _ ↦ Subsingleton.elim i j
    let K := TauCeti.modelSpace (TauCeti.poleTuple α n) (TauCeti.poleTuple_mem_ball hα n)
    let b := TauCeti.modelSpacePoleBasis hα hα_inj n
    let _ : FiniteDimensional ℂ K := Module.Finite.of_basis b
    let _ : CompleteSpace K := (Submodule.isComplete_of_finiteDimensional K).completeSpace_coe
    let S_K : K →L[ℂ] K :=
      TauCeti.modelBackwardShift (TauCeti.poleTuple α n) (TauCeti.poleTuple_mem_ball hα n)
    let T : K →L[ℂ] K := ContinuousLinearMap.id ℂ K
    (∀ i, α i ∈ Metric.ball (0 : ℂ) 1) ∧ Function.Injective α ∧
      takahashiMatrix α c = 0 ∧ (takahashiMatrix α c).PosSemidef ∧
      T ∘L S_K = S_K ∘L T ∧ ‖T‖ ≤ 1 ∧ 0 ≤ 1 - ContinuousLinearMap.adjoint T ∘L T ∧
      T (b ⟨0, ⟨0, zero_lt_one⟩⟩) = (starRingEnd ℂ (c 0 ⟨0, zero_lt_one⟩)) •
        b ⟨0, ⟨0, zero_lt_one⟩⟩ ∧
      (¬ ∃ φ : ℂ → ℂ, HasDiskInterpolation α n c φ) ∧
      (∃ φ : ℂ → ℂ, HasClosedDiskInterpolation α n c φ) := by
  intro α n c hα hα_inj K b _ _ S_K T
  have hMat0 : takahashiMatrix α c = 0 := by
    ext p q
    rcases p with ⟨i, r⟩
    rcases q with ⟨j, s⟩
    fin_cases i; fin_cases j; fin_cases r; fin_cases s
    simp [takahashiMatrix_apply, takahashiGammaEntry_zero_zero, α, c]
  have hPos0 : (takahashiMatrix α c).PosSemidef := hMat0 ▸ Matrix.PosSemidef.zero
  have hcomm : T ∘L S_K = S_K ∘L T := rfl
  have hnorm : ‖T‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hdefect : (0 : K →L[ℂ] K) ≤ 1 - ContinuousLinearMap.adjoint T ∘L T := by
    have hadj : ContinuousLinearMap.adjoint T = 1 := ContinuousLinearMap.adjoint_id
    rw [hadj]
    have hcomp : (1 : K →L[ℂ] K) ∘L T = 1 := rfl
    rw [hcomp, sub_self]
  have hact : T (b ⟨0, ⟨0, zero_lt_one⟩⟩) =
      (starRingEnd ℂ (c 0 ⟨0, zero_lt_one⟩)) • b ⟨0, ⟨0, zero_lt_one⟩⟩ := by
    simp [T, c]
  have hNoDisk : ¬ ∃ φ : ℂ → ℂ, HasDiskInterpolation α n c φ := by
    rw [exists_hasDiskInterpolation_iff_exists_hasClosedDiskInterpolation hα]
    rintro ⟨_, hlt⟩
    have h1 := hlt 0 zero_lt_one
    simp [c] at h1
  have hClosed : ∃ φ : ℂ → ℂ, HasClosedDiskInterpolation α n c φ := by
    refine ⟨fun _ ↦ 1, ?_⟩
    rw [hasClosedDiskInterpolation_iff_iteratedDeriv hα]
    refine ⟨differentiableOn_const 1, fun _ _ ↦ by simp [Metric.mem_closedBall], fun i j ↦ ?_⟩
    fin_cases i; fin_cases j
    simp [c]
  exact ⟨hα, hα_inj, hMat0, hPos0, hcomm, hnorm, hdefect, hact, hNoDisk, hClosed⟩

/-! ### Discrepancy 3: Index Typo `c_{ik}` vs `c_{i, m - k}` in Section 3 (Lines 229–231) -/

/-- Counterexample to the literal operator formula
`T k_{\alpha_i, m} = \sum_{k=0}^m \bar{c}_{ik} k_{\alpha_i, k}` (lines 229–231 of
`main.tex`), which drops the index reversal `m - k`:
for `N = 1`, `α = fun _ ↦ 0` (injective in `Metric.ball 0 1`), `n = fun _ ↦ 2`, and
`c 0 = ![0, 1]` (so `c 0 0 = 0`, `c 0 1 = 1`):
1. The genuine linear operator `T_lit : K →L[ℂ] K` defined on `TauCeti.modelSpacePoleBasis` by
   the literal formula sends `k_{0,0} ↦ 0` and `k_{0,1} ↦ k_{0,1}`, fails to commute with
   `S_K = TauCeti.modelBackwardShift` (since `T_lit (S_K k_{0,1}) = 0 ≠ k_{0,0} = S_K (T_lit
   k_{0,1})`), and its matrix in `modelSpacePoleBasis` differs from `(takahashiCoeffMatrix c)ᴴ`.
2. The repaired operator `T_rep : K →L[ℂ] K` using `c_{i, m - k}` sends `k_{0,0} ↦ 0` and
   `k_{0,1} ↦ k_{0,0}`, commutes with `S_K`, and has matrix `(takahashiCoeffMatrix c)ᴴ` in
   `modelSpacePoleBasis`.
3. The Takahashi matrix `takahashiMatrix α c` for this data is positive semidefinite. -/
theorem erratum_operator_index_counterexample :
    let α : Fin 1 → ℂ := fun _ ↦ 0
    let n : Fin 1 → ℕ := fun _ ↦ 2
    let c : ∀ i : Fin 1, Fin (n i) → ℂ := fun _ j ↦ if j.1 = 0 then 0 else 1
    let hα : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1 := fun _ ↦ Metric.mem_ball_self zero_lt_one
    let hα_inj : Function.Injective α := fun i j _ ↦ Subsingleton.elim i j
    let K := TauCeti.modelSpace (TauCeti.poleTuple α n) (TauCeti.poleTuple_mem_ball hα n)
    let S_K : K →L[ℂ] K :=
      TauCeti.modelBackwardShift (TauCeti.poleTuple α n) (TauCeti.poleTuple_mem_ball hα n)
    let b := TauCeti.modelSpacePoleBasis hα hα_inj n
    (∀ i, α i ∈ Metric.ball (0 : ℂ) 1) ∧ Function.Injective α ∧
      (∃ T_lit : K →L[ℂ] K,
        (∀ p : (i : Fin 1) × Fin (n i),
          T_lit (b p) = ∑ k ∈ Finset.Iic p.2, (starRingEnd ℂ (c p.1 k)) • b ⟨p.1, k⟩) ∧
        T_lit ∘L S_K ≠ S_K ∘L T_lit ∧
        LinearMap.toMatrix b b T_lit.toLinearMap ≠ (takahashiCoeffMatrix c)ᴴ) ∧
      (∃ T_rep : K →L[ℂ] K,
        (∀ p : (i : Fin 1) × Fin (n i),
          T_rep (b p) = ∑ k ∈ Finset.Iic p.2,
            (starRingEnd ℂ (c p.1 ⟨p.2.1 - k.1,
              Nat.lt_of_le_of_lt (Nat.sub_le p.2.1 k.1) p.2.2⟩)) • b ⟨p.1, k⟩) ∧
        T_rep ∘L S_K = S_K ∘L T_rep ∧
        LinearMap.toMatrix b b T_rep.toLinearMap = (takahashiCoeffMatrix c)ᴴ) ∧
      (takahashiMatrix α c).PosSemidef := by
  intro α n c hα hα_inj K S_K b
  have : FiniteDimensional ℂ K := Module.Finite.of_basis b
  let e0 : (i : Fin 1) × Fin (n i) := ⟨0, ⟨0, by decide⟩⟩
  let e1 : (i : Fin 1) × Fin (n i) := ⟨0, ⟨1, by decide⟩⟩
  have hS0 : S_K (b e0) = 0 := by
    apply Subtype.ext
    rw [TauCeti.coe_modelBackwardShift, TauCeti.coe_modelSpacePoleBasis]
    simpa [α, e0] using TauCeti.hardyBackwardShift_genSzegoKernel_zero ⟨0, hα 0⟩
  have hS1 : S_K (b e1) = b e0 := by
    apply Subtype.ext
    rw [TauCeti.coe_modelBackwardShift, TauCeti.coe_modelSpacePoleBasis,
      TauCeti.coe_modelSpacePoleBasis]
    simpa [α, e0, e1] using TauCeti.hardyBackwardShift_genSzegoKernel_succ ⟨0, hα 0⟩ 0
  let fLit : K →ₗ[ℂ] K :=
    b.constr ℂ fun p ↦ ∑ k ∈ Finset.Iic p.2, (starRingEnd ℂ (c p.1 k)) • b ⟨p.1, k⟩
  let T_lit : K →L[ℂ] K := fLit.toContinuousLinearMap
  have hLit_apply (p : (i : Fin 1) × Fin (n i)) :
      T_lit (b p) = ∑ k ∈ Finset.Iic p.2, (starRingEnd ℂ (c p.1 k)) • b ⟨p.1, k⟩ :=
    b.constr_basis ℂ _ p
  have hLit0 : T_lit (b e0) = 0 := by
    rw [hLit_apply e0]
    have hIic0 : Finset.Iic (⟨0, by decide⟩ : Fin 2) = {⟨0, by decide⟩} := by decide
    change ∑ k ∈ Finset.Iic (⟨0, by decide⟩ : Fin 2), (starRingEnd ℂ (c 0 k)) • b ⟨0, k⟩ = 0
    rw [hIic0]
    simp [c]
  have hLit1 : T_lit (b e1) = b e1 := by
    rw [hLit_apply e1]
    have hIic1 : Finset.Iic (⟨1, by decide⟩ : Fin 2) = {⟨0, by decide⟩, ⟨1, by decide⟩} := by
      decide
    change ∑ k ∈ Finset.Iic (⟨1, by decide⟩ : Fin 2), (starRingEnd ℂ (c 0 k)) • b ⟨0, k⟩ = b e1
    rw [hIic1, Finset.sum_pair (by decide)]
    simp [c, e1]
  have hLit_ne_comm : T_lit ∘L S_K ≠ S_K ∘L T_lit := by
    intro hEq
    have h1 := DFunLike.congr_fun hEq (b e1)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hS1, hLit0, hLit1,
      hS1] at h1
    exact b.ne_zero e0 h1.symm
  have hLit_ne_mat : LinearMap.toMatrix b b T_lit.toLinearMap ≠ (takahashiCoeffMatrix c)ᴴ := by
    intro hEq
    have hent := congrFun (congrFun hEq e1) e1
    rw [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, hLit1, b.repr_self,
      Finsupp.single_eq_same, Matrix.conjTranspose_apply, takahashiCoeffMatrix_apply] at hent
    simp [c, e1] at hent
  let fRep : K →ₗ[ℂ] K :=
    b.constr ℂ fun p ↦ ∑ k ∈ Finset.Iic p.2,
      (starRingEnd ℂ (c p.1 ⟨p.2.1 - k.1,
        Nat.lt_of_le_of_lt (Nat.sub_le p.2.1 k.1) p.2.2⟩)) • b ⟨p.1, k⟩
  let T_rep : K →L[ℂ] K := fRep.toContinuousLinearMap
  have hRep_apply (p : (i : Fin 1) × Fin (n i)) :
      T_rep (b p) = ∑ k ∈ Finset.Iic p.2,
        (starRingEnd ℂ (c p.1 ⟨p.2.1 - k.1,
          Nat.lt_of_le_of_lt (Nat.sub_le p.2.1 k.1) p.2.2⟩)) • b ⟨p.1, k⟩ :=
    b.constr_basis ℂ _ p
  have hRep0 : T_rep (b e0) = 0 := by
    rw [hRep_apply e0]
    have hIic0 : Finset.Iic (⟨0, by decide⟩ : Fin 2) = {⟨0, by decide⟩} := by decide
    change ∑ k ∈ Finset.Iic (⟨0, by decide⟩ : Fin 2),
      (starRingEnd ℂ (c 0 ⟨0 - k.1, _⟩)) • b ⟨0, k⟩ = 0
    rw [hIic0]
    simp [c]
  have hRep1 : T_rep (b e1) = b e0 := by
    rw [hRep_apply e1]
    have hIic1 : Finset.Iic (⟨1, by decide⟩ : Fin 2) = {⟨0, by decide⟩, ⟨1, by decide⟩} := by
      decide
    change ∑ k ∈ Finset.Iic (⟨1, by decide⟩ : Fin 2),
      (starRingEnd ℂ (c 0 ⟨1 - k.1, _⟩)) • b ⟨0, k⟩ = b e0
    rw [hIic1, Finset.sum_pair (by decide)]
    simp [c, e0]
  have hRep_comm : T_rep ∘L S_K = S_K ∘L T_rep := by
    apply ContinuousLinearMap.coe_inj.mp
    apply b.ext
    intro p
    rcases p with ⟨i, r⟩
    fin_cases i; fin_cases r
    · change T_rep (S_K (b e0)) = S_K (T_rep (b e0))
      rw [hS0, hRep0, map_zero, map_zero]
    · change T_rep (S_K (b e1)) = S_K (T_rep (b e1))
      rw [hS1, hRep1, hRep0, hS0]
  have hRep_mat : LinearMap.toMatrix b b T_rep.toLinearMap = (takahashiCoeffMatrix c)ᴴ := by
    ext p q
    rcases p with ⟨i, r⟩
    rcases q with ⟨j, s⟩
    fin_cases i; fin_cases j; fin_cases r <;> fin_cases s
    · rw [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe]
      change b.repr (T_rep (b e0)) e0 = (takahashiCoeffMatrix c)ᴴ e0 e0
      rw [hRep0, map_zero, Finsupp.zero_apply, Matrix.conjTranspose_apply,
        takahashiCoeffMatrix_apply]
      simp [c, e0]
    · rw [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe]
      change b.repr (T_rep (b e1)) e0 = (takahashiCoeffMatrix c)ᴴ e0 e1
      rw [hRep1, b.repr_self, Finsupp.single_eq_same, Matrix.conjTranspose_apply,
        takahashiCoeffMatrix_apply]
      simp [c, e0, e1]
    · rw [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe]
      change b.repr (T_rep (b e0)) e1 = (takahashiCoeffMatrix c)ᴴ e1 e0
      rw [hRep0, map_zero, Finsupp.zero_apply, Matrix.conjTranspose_apply,
        takahashiCoeffMatrix_apply]
      simp [c, e0, e1]
    · rw [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe]
      change b.repr (T_rep (b e1)) e1 = (takahashiCoeffMatrix c)ᴴ e1 e1
      rw [hRep1, b.repr_self, Finsupp.single_eq_of_ne (by decide : e1 ≠ e0),
        Matrix.conjTranspose_apply, takahashiCoeffMatrix_apply]
      simp [c, e1]
  have hMat_diag : takahashiMatrix α c =
      Matrix.diagonal (fun p : (i : Fin 1) × Fin (n i) ↦ if p.2.1 = 0 then (1 : ℂ) else 0) := by
    ext p q
    rcases p with ⟨i, r⟩
    rcases q with ⟨j, s⟩
    fin_cases i; fin_cases j
    rw [takahashiMatrix_apply_eq_sub, takahashiGamma_apply, Matrix.diagonal_apply]
    fin_cases r <;> fin_cases s <;>
    · simp only [takahashiGamma_apply, takahashiGammaEntry_zero_zero,
        takahashiCoeffBlock_apply, α, c]
      dsimp only [n]
      simp [Fin.sum_univ_two]
  have hPos : (takahashiMatrix α c).PosSemidef := by
    rw [hMat_diag, Matrix.posSemidef_diagonal_iff]
    intro p
    rcases p with ⟨i, r⟩
    fin_cases i; fin_cases r <;> simp
  exact ⟨hα, hα_inj, ⟨T_lit, hLit_apply, hLit_ne_comm, hLit_ne_mat⟩,
    ⟨T_rep, hRep_apply, hRep_comm, hRep_mat⟩, hPos⟩

end Papers.arxiv_1412_0027

end
