module

public import Papers.arxiv_1412_0027.SarasonModel

import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Comparison with S. Takahashi's Criterion and Main Interpolation Theorems (`arXiv:1412.0027v2`)

Formalizes Section 4 and Théorème 3 (*Condition de S. Takahashi*, Section 2) of Tran Duc-Anh,
*Une note sur l'article de S. Takahashi* (`main.tex`,
`arXiv:1412.0027v2`, submitted `2014-11-28`, revised `2015-09-03`, public domain `CC0 1.0`).

By proving that conjugation commutes with arbitrary-order complex differentiation of
`conj ∘ f ∘ conj` (`Papers.arxiv_1412_0027.conj_iteratedDeriv_conj_comp_conj`), the Takahashi
kernel entry `a_{mn}(\alpha, \beta)` equals the complex conjugate of the generalized Szegő inner
product `⟪k_{β, n}, k_{α, m}⟫_ℂ`
(`Papers.arxiv_1412_0027.takahashiGammaEntry_eq_conj_inner_genSzegoKernel`), yielding
`G = \bar{\Gamma}` (`Papers.arxiv_1412_0027.sarasonGram_eq_map_conj_takahashiGamma`) and
`G - Dᵀ G \bar{D} = \overline{\Gamma - C \Gamma C^*}`
(`Papers.arxiv_1412_0027.sarasonGramDiff_eq_map_conj_takahashiMatrix`). Since Hermitian matrices
satisfy `\bar{M} = Mᵀ`, positive semidefiniteness of `G - Dᵀ G \bar{D}` is equivalent to that of
`A = \Gamma - C \Gamma C^*`
(`Papers.arxiv_1412_0027.posSemidef_sarasonGramDiff_iff_posSemidef_takahashiMatrix`), yielding
Takahashi's interpolation characterizations for closed-disk (`Metric.closedBall (0 : ℂ) 1`) and
open-disk (`Metric.ball (0 : ℂ) 1`, adding `‖c i ⟨0, hi⟩‖ < 1` whenever `0 < n i`; see
`README.md`, `## Formalization Notes`) targets together with non-degenerate multi-point and
obstruction witnesses.

## Main declarations

* `Papers.arxiv_1412_0027.conj_iteratedDeriv_conj_comp_conj`: commutation of complex conjugation
  with `iteratedDeriv k`.
* `Papers.arxiv_1412_0027.takahashiGammaEntry_eq_conj_inner_genSzegoKernel`: entrywise kernel
  identity `takahashiGammaEntry α β m n = starRingEnd ℂ ⟪k_{β, n}, k_{α, m}⟫_ℂ`.
* `Papers.arxiv_1412_0027.takahashiGamma_eq_map_conj_sarasonGram`,
  `Papers.arxiv_1412_0027.sarasonGram_eq_map_conj_takahashiGamma`: matrix identity
  `\Gamma = \bar{G}` and `G = \bar{\Gamma}`.
* `Papers.arxiv_1412_0027.sarasonGramDiff_eq_map_conj_takahashiMatrix`: comparison identity
  `G - Dᵀ G \bar{D} = \overline{\Gamma - C \Gamma C^*}`.
* `Papers.arxiv_1412_0027.posSemidef_sarasonGramDiff_iff_posSemidef_takahashiMatrix`: equivalence
  of positive semidefiniteness for `Papers.arxiv_1412_0027.sarasonGramDiff` and
  `Papers.arxiv_1412_0027.takahashiMatrix`.
* `Papers.arxiv_1412_0027.takahashi_closedDisk_interpolation_iff`,
  `Papers.arxiv_1412_0027.takahashi_disk_interpolation_iff`: Takahashi's necessary and sufficient
  condition (Théorème 3) for Nevanlinna–Pick–Carathéodory interpolation into
  `Metric.closedBall (0 : ℂ) 1` and `Metric.ball (0 : ℂ) 1`.
* `Papers.arxiv_1412_0027.takahashi_witness_multiPoint`,
  `Papers.arxiv_1412_0027.takahashi_witness_infeasible`,
  `Papers.arxiv_1412_0027.takahashi_witness_boundary_obstruction`: non-degenerate
  mixed-multiplicity Möbius interpolation witness, Schwarz–Pick infeasibility obstruction witness,
  and boundary sharpness witness.

## Source correspondence

* `main.tex`, Section 4 (*Comparaison avec la condition de S.
  Takahashi*): `Papers.arxiv_1412_0027.conj_iteratedDeriv_conj_comp_conj`,
  `Papers.arxiv_1412_0027.takahashiGammaEntry_eq_conj_inner_genSzegoKernel`,
  `Papers.arxiv_1412_0027.takahashiGamma_eq_map_conj_sarasonGram`,
  `Papers.arxiv_1412_0027.sarasonGram_eq_map_conj_takahashiGamma`,
  `Papers.arxiv_1412_0027.sarasonGramDiff_eq_map_conj_takahashiMatrix`,
  `Papers.arxiv_1412_0027.posSemidef_sarasonGramDiff_iff_posSemidef_takahashiMatrix`.
* `main.tex:146-150`, Section 2 (Théorème 3, *Condition de S. Takahashi*,
  Eq. (2)): `Papers.arxiv_1412_0027.takahashi_closedDisk_interpolation_iff`,
  `Papers.arxiv_1412_0027.takahashi_disk_interpolation_iff`,
  `Papers.arxiv_1412_0027.takahashi_witness_multiPoint`,
  `Papers.arxiv_1412_0027.takahashi_witness_infeasible`,
  `Papers.arxiv_1412_0027.takahashi_witness_boundary_obstruction`.
-/

public section

noncomputable section

open Metric Set
open scoped ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_1412_0027

/-! ### Section 4: Conjugate Kernel Identity and Matrix Comparison -/

section Comparison

/-- Complex conjugation commutes with arbitrary-order differentiation on `conj ∘ f ∘ conj`:
`starRingEnd ℂ (iteratedDeriv k (fun z ↦ starRingEnd ℂ (f (starRingEnd ℂ z))) z₀)` equals
`iteratedDeriv k f (starRingEnd ℂ z₀)`. -/
theorem conj_iteratedDeriv_conj_comp_conj (k : ℕ) (f : ℂ → ℂ) (z₀ : ℂ) :
    starRingEnd ℂ (iteratedDeriv k (fun z ↦ starRingEnd ℂ (f (starRingEnd ℂ z))) z₀) =
      iteratedDeriv k f (starRingEnd ℂ z₀) := by
  induction k generalizing z₀ with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun z ↦ starRingEnd ℂ (f (starRingEnd ℂ z))) =
        fun z ↦ starRingEnd ℂ (iteratedDeriv k f (starRingEnd ℂ z)) := by
      ext z
      rw [← ih z, Complex.conj_conj]
    rw [hfun]
    have hderiv : deriv (fun z ↦ starRingEnd ℂ (iteratedDeriv k f (starRingEnd ℂ z))) z₀ =
        starRingEnd ℂ (deriv (iteratedDeriv k f) (starRingEnd ℂ z₀)) := by
      simpa only [Function.comp_def, Complex.star_def] using
        congrFun (deriv_conj_conj (f := iteratedDeriv k f)) z₀
    rw [hderiv, Complex.conj_conj]

/-- Entrywise conjugate kernel identity: for `α, β ∈ Metric.ball (0 : ℂ) 1` and `m, n : ℕ`,
`takahashiGammaEntry α β m n` equals
`starRingEnd ℂ ⟪k_{β, n}, k_{α, m}⟫_ℂ` where `k_{w, r} = TauCeti.HardySpace.genSzegoKernel w r`.
-/
theorem takahashiGammaEntry_eq_conj_inner_genSzegoKernel {α β : ℂ}
    (hα : α ∈ Metric.ball (0 : ℂ) 1) (hβ : β ∈ Metric.ball (0 : ℂ) 1) (m n : ℕ) :
    takahashiGammaEntry α β m n =
      starRingEnd ℂ ⟪TauCeti.HardySpace.genSzegoKernel ⟨β, hβ⟩ n,
        TauCeti.HardySpace.genSzegoKernel ⟨α, hα⟩ m⟫_ℂ := by
  rw [TauCeti.HardySpace.inner_genSzegoKernel_genSzegoKernel hα hβ m n, map_mul, map_inv₀,
    map_natCast, takahashiGammaEntry_def]
  congr 1
  rw [← conj_iteratedDeriv_conj_comp_conj n (fun w : ℂ ↦ w ^ m / (1 - α * w) ^ (m + 1)) β]
  congr 2
  ext z
  simp

/-- Matrix identity `\Gamma = \bar{G}` relating `Papers.arxiv_1412_0027.takahashiGamma` and
`Papers.arxiv_1412_0027.sarasonGram`. -/
theorem takahashiGamma_eq_map_conj_sarasonGram {N : ℕ} {α : Fin N → ℂ}
    (hα_ball : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) (n : Fin N → ℕ) :
    takahashiGamma α n = (sarasonGram hα_ball n).map (starRingEnd ℂ) := by
  ext p q
  rw [takahashiGamma_apply, Matrix.map_apply, sarasonGram_apply]
  exact takahashiGammaEntry_eq_conj_inner_genSzegoKernel (hα_ball p.1) (hα_ball q.1) p.2.1 q.2.1

/-- Matrix identity `G = \bar{\Gamma}` relating `Papers.arxiv_1412_0027.sarasonGram` and
`Papers.arxiv_1412_0027.takahashiGamma`. -/
theorem sarasonGram_eq_map_conj_takahashiGamma {N : ℕ} {α : Fin N → ℂ}
    (hα_ball : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) (n : Fin N → ℕ) :
    sarasonGram hα_ball n = (takahashiGamma α n).map (starRingEnd ℂ) := by
  ext p q
  rw [takahashiGamma_eq_map_conj_sarasonGram hα_ball n, Matrix.map_apply, Matrix.map_apply,
    Complex.conj_conj]

private lemma transpose_sarasonCoeffMatrix_eq_map_conj {N : ℕ} {n : Fin N → ℕ}
    (c : ∀ i : Fin N, Fin (n i) → ℂ) :
    (sarasonCoeffMatrix c)ᵀ = (takahashiCoeffMatrix c).map (starRingEnd ℂ) := by
  ext p q
  rw [Matrix.transpose_apply, sarasonCoeffMatrix_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.map_apply, Complex.star_def]

/-- Matrix comparison identity `G - Dᵀ G \bar{D} = \overline{\Gamma - C \Gamma C^*}` between
`Papers.arxiv_1412_0027.sarasonGramDiff` and `Papers.arxiv_1412_0027.takahashiMatrix`. -/
theorem sarasonGramDiff_eq_map_conj_takahashiMatrix {N : ℕ} {α : Fin N → ℂ}
    (hα_ball : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) {n : Fin N → ℕ}
    (c : ∀ i : Fin N, Fin (n i) → ℂ) :
    sarasonGramDiff hα_ball c = (takahashiMatrix α c).map (starRingEnd ℂ) := by
  rw [takahashiMatrix_def, sarasonGramDiff_def]
  change _ = ((starRingEnd ℂ).mapMatrix)
    (takahashiGamma α n - takahashiCoeffMatrix c * takahashiGamma α n *
      (takahashiCoeffMatrix c)ᴴ)
  rw [map_sub, map_mul, map_mul]
  simp only [RingHom.mapMatrix_apply]
  rw [← sarasonGram_eq_map_conj_takahashiGamma hα_ball n,
    ← transpose_sarasonCoeffMatrix_eq_map_conj c, ← sarasonCoeffMatrix_eq_conjTranspose]

/-- For every Hermitian complex matrix, entrywise conjugation equals transposition, so
`Papers.arxiv_1412_0027.sarasonGramDiff hα_ball c` is positive semidefinite if and only if
`Papers.arxiv_1412_0027.takahashiMatrix α c` is positive semidefinite. -/
theorem posSemidef_sarasonGramDiff_iff_posSemidef_takahashiMatrix {N : ℕ} {α : Fin N → ℂ}
    (hα_ball : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) {n : Fin N → ℕ}
    (c : ∀ i : Fin N, Fin (n i) → ℂ) :
    (sarasonGramDiff hα_ball c).PosSemidef ↔ (takahashiMatrix α c).PosSemidef := by
  have hmap_eq_transpose : (takahashiMatrix α c).map (starRingEnd ℂ) = (takahashiMatrix α c)ᵀ := by
    ext p q
    rw [Matrix.map_apply, Matrix.transpose_apply]
    have hherm := (takahashiMatrix_isHermitian α c).apply q p
    simpa [Complex.star_def] using hherm
  rw [sarasonGramDiff_eq_map_conj_takahashiMatrix hα_ball c, hmap_eq_transpose,
    Matrix.posSemidef_transpose_iff]

end Comparison

/-! ### Section 2: Main Theorems (Condition de S. Takahashi) -/

section MainTheorems

/-- **Théorème 3 (*Condition de S. Takahashi*, `main.tex:146-150`, closed-disk target).**
For distinct nodes `α i ∈ B(0, 1)` with multiplicities `n i`, a holomorphic interpolant
`φ : B(0, 1) → \overline{B(0, 1)}` matching the Taylor coefficients `c i j` exists if and only if
the Hermitian Takahashi matrix `Papers.arxiv_1412_0027.takahashiMatrix α c` is positive
semidefinite. -/
theorem takahashi_closedDisk_interpolation_iff {N : ℕ} {α : Fin N → ℂ}
    (hα_ball : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) (hα_inj : Function.Injective α)
    {n : Fin N → ℕ} (c : ∀ i : Fin N, Fin (n i) → ℂ) :
    (∃ φ, HasClosedDiskInterpolation α n c φ) ↔ (takahashiMatrix α c).PosSemidef :=
  (exists_hasClosedDiskInterpolation_iff_posSemidef_sarasonGramDiff hα_ball hα_inj c).trans
    (posSemidef_sarasonGramDiff_iff_posSemidef_takahashiMatrix hα_ball c)

/-- **Théorème 3 (*Condition de S. Takahashi*, `main.tex:146-150`, open-disk target).**
For distinct nodes `α i ∈ B(0, 1)` with multiplicities `n i`, a holomorphic interpolant
`φ : B(0, 1) → B(0, 1)` matching the Taylor coefficients `c i j` exists if and only if
`Papers.arxiv_1412_0027.takahashiMatrix α c` is positive semidefinite and `‖c i ⟨0, hi⟩‖ < 1` at
every node of positive multiplicity. -/
theorem takahashi_disk_interpolation_iff {N : ℕ} {α : Fin N → ℂ}
    (hα_ball : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) (hα_inj : Function.Injective α)
    {n : Fin N → ℕ} (c : ∀ i : Fin N, Fin (n i) → ℂ) :
    (∃ φ, HasDiskInterpolation α n c φ) ↔
      (takahashiMatrix α c).PosSemidef ∧ ∀ i (hi : 0 < n i), ‖c i ⟨0, hi⟩‖ < 1 :=
  (exists_hasDiskInterpolation_iff_posSemidef_sarasonGramDiff hα_ball hα_inj c).trans
    (and_congr_left' (posSemidef_sarasonGramDiff_iff_posSemidef_takahashiMatrix hα_ball c))

end MainTheorems

/-! ### Non-Degenerate Intended-Domain Witnesses and Obstructions -/

section Witnesses

private lemma mem_ball_zero_and_half :
    ∀ i : Fin 2, (![(0 : ℂ), (1 / 2 : ℂ)]) i ∈ Metric.ball (0 : ℂ) 1 := by
  intro i
  fin_cases i
  · simp [Metric.mem_ball]
  · norm_num [Metric.mem_ball, dist_zero_right]

private lemma injective_zero_and_half :
    Function.Injective ![(0 : ℂ), (1 / 2 : ℂ)] := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · norm_num at hij
  · norm_num at hij
  · rfl

private lemma takahashiGammaEntry_zero_zero (α β : ℂ) :
    takahashiGammaEntry α β 0 0 = (1 - α * starRingEnd ℂ β)⁻¹ := by
  rw [takahashiGammaEntry_def]
  simp

/-- **Positive multi-point mixed-multiplicity witness.** For distinct nodes `α = ![0, 1 / 2]` in
`B(0, 1)` with multiplicities `n = ![2, 1]` and data `c 0 = ![-(1 / 3), 8 / 9]`, `c 1 = ![1 / 5]`
from the non-constant Möbius self-map `φ z = (z - 1 / 3) / (1 - z / 3)`, all hypotheses of the
interpolation theorems hold jointly, `HasDiskInterpolation α n c φ` holds, `takahashiMatrix α c`
and `sarasonGramDiff hα_ball c` are positive semidefinite, `‖sarasonModelOp ...‖ ≤ 1`, and every
degree-`0` datum lies strictly inside the open unit disk. -/
theorem takahashi_witness_multiPoint :
    let α : Fin 2 → ℂ := ![0, (1 / 2 : ℂ)]
    let n : Fin 2 → ℕ := ![2, 1]
    let c : ∀ i : Fin 2, Fin (n i) → ℂ := fun i j ↦
      if i = 0 then (if j.1 = 0 then -(1 / 3 : ℂ) else (8 / 9 : ℂ)) else (1 / 5 : ℂ)
    let φ : ℂ → ℂ := fun z ↦ (z - 1 / 3) / (1 - (1 / 3 : ℂ) * z)
    ∃ (hα_ball : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) (hα_inj : Function.Injective α),
      HasDiskInterpolation α n c φ ∧
        (takahashiMatrix α c).PosSemidef ∧
        (sarasonGramDiff hα_ball c).PosSemidef ∧
        ‖sarasonModelOp hα_ball hα_inj c‖ ≤ 1 ∧
        ∀ i (hi : 0 < n i), ‖c i ⟨0, hi⟩‖ < 1 := by
  intro α n c φ
  have hα_ball : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_and_half
  have hα_inj : Function.Injective α := injective_zero_and_half
  have hden_ne {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : 1 - (1 / 3 : ℂ) * z ≠ 0 := by
    have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    intro h0
    have heq : (1 / 3 : ℂ) * z = 1 := (sub_eq_zero.mp h0).symm
    have hnorm : ‖(1 / 3 : ℂ) * z‖ = 1 := by rw [heq, norm_one]
    rw [norm_mul, show ‖(1 / 3 : ℂ)‖ = (1 / 3 : ℝ) by norm_num] at hnorm
    linarith [norm_nonneg z]
  have hdiff : DifferentiableOn ℂ φ (Metric.ball 0 1) := by
    intro z hz
    have hnum : DifferentiableAt ℂ (fun w : ℂ ↦ w - 1 / 3) z :=
      differentiableAt_id.sub (differentiableAt_const _)
    have hden : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - (1 / 3 : ℂ) * w) z :=
      (differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id)
    exact (hnum.div hden (hden_ne hz)).differentiableWithinAt
  have hmaps : Set.MapsTo φ (Metric.ball 0 1) (Metric.ball 0 1) := by
    intro z hz
    have hz_norm : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    rw [Metric.mem_ball, dist_zero_right]
    have hnsq_z : Complex.normSq z < 1 := by
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg z]
    have hdiff_nsq :
        Complex.normSq (1 - (1 / 3 : ℂ) * z) - Complex.normSq (z - 1 / 3) =
          (8 / 9 : ℝ) * (1 - Complex.normSq z) := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.one_re, Complex.one_im, Complex.div_ofNat_re,
        Complex.div_ofNat_im]
      norm_num
      ring
    have hnsq_lt : Complex.normSq (z - 1 / 3) < Complex.normSq (1 - (1 / 3 : ℂ) * z) := by
      linarith
    have hden_pos : 0 < ‖1 - (1 / 3 : ℂ) * z‖ := norm_pos_iff.mpr (hden_ne hz)
    have hsq_lt : ‖z - 1 / 3‖ ^ 2 < ‖1 - (1 / 3 : ℂ) * z‖ ^ 2 := by
      simpa only [← Complex.normSq_eq_norm_sq] using hnsq_lt
    have hnorm_lt : ‖z - 1 / 3‖ < ‖1 - (1 / 3 : ℂ) * z‖ :=
      (sq_lt_sq₀ (norm_nonneg _) hden_pos.le).mp hsq_lt
    simpa only [φ, norm_div] using (div_lt_one hden_pos).mpr hnorm_lt
  have hderiv0 : deriv φ 0 = (8 / 9 : ℂ) := by
    have hnum : HasDerivAt (fun w : ℂ ↦ w - 1 / 3) 1 0 :=
      (hasDerivAt_id (0 : ℂ)).sub_const (1 / 3 : ℂ)
    have hden : HasDerivAt (fun w : ℂ ↦ 1 - (1 / 3 : ℂ) * w) (-(1 / 3 : ℂ)) 0 :=
      (((hasDerivAt_id (0 : ℂ)).const_mul (1 / 3 : ℂ)).const_sub 1).congr_deriv (by ring)
    have hq := hnum.fun_div hden (by norm_num)
    change deriv (fun w : ℂ ↦ (w - 1 / 3) / (1 - (1 / 3 : ℂ) * w)) 0 = (8 / 9 : ℂ)
    rw [hq.deriv]
    norm_num
  have hφ : HasDiskInterpolation α n c φ := by
    rw [hasDiskInterpolation_iff_iteratedDeriv hα_ball]
    refine ⟨hdiff, hmaps, fun i j ↦ ?_⟩
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · obtain hj0 | hj1 : j.1 = 0 ∨ j.1 = 1 := by
        have hj := j.2
        dsimp [n] at hj
        omega
      · rw [hj0]
        simp [φ, α, c, hj0]
      · rw [hj1]
        simpa [α, c, hj1] using hderiv0
    · have hj0 : j.1 = 0 := by
        have hj := j.2
        dsimp [n] at hj
        omega
      rw [hj0]
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, iteratedDeriv_zero, α, c,
        Matrix.cons_val_one, Matrix.cons_val_zero, one_ne_zero, ↓reduceIte, φ]
      norm_num
  have hpos_takahashi_and_lt :=
    (takahashi_disk_interpolation_iff hα_ball hα_inj c).mp ⟨φ, hφ⟩
  have hpos_gram :=
    (posSemidef_sarasonGramDiff_iff_posSemidef_takahashiMatrix hα_ball c).mpr
      hpos_takahashi_and_lt.1
  have hnorm_op := (posSemidef_sarasonGramDiff_iff_contraction hα_ball hα_inj c).mp hpos_gram
  exact ⟨hα_ball, hα_inj, hφ, hpos_takahashi_and_lt.1, hpos_gram, hnorm_op,
    hpos_takahashi_and_lt.2⟩

/-- **Negative Schwarz–Pick obstruction witness.** For nodes `α = ![0, 1 / 2]` in `B(0, 1)` with
multiplicities `n = ![1, 1]` and data `c 0 = ![0]`, `c 1 = ![3 / 4]`, the Takahashi matrix `A`
fails to be positive semidefinite (evaluating `x^* A x = -5 / 12 < 0` on `x = (1, -1)`), so
neither closed-disk nor open-disk interpolation admits a solution. -/
theorem takahashi_witness_infeasible :
    let α : Fin 2 → ℂ := ![0, (1 / 2 : ℂ)]
    let n : Fin 2 → ℕ := ![1, 1]
    let c : ∀ i : Fin 2, Fin (n i) → ℂ := fun i _ ↦ if i = 0 then 0 else (3 / 4 : ℂ)
    (∀ i, α i ∈ Metric.ball (0 : ℂ) 1) ∧
      Function.Injective α ∧
      ¬ (takahashiMatrix α c).PosSemidef ∧
      (¬ ∃ φ, HasClosedDiskInterpolation α n c φ) ∧
      (¬ ∃ φ, HasDiskInterpolation α n c φ) := by
  intro α n c
  have hα_ball : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_and_half
  have hα_inj : Function.Injective α := injective_zero_and_half
  let q₀ : Fin (n 0) := ⟨0, by simp [n]⟩
  let q₁ : Fin (n 1) := ⟨0, by simp [n]⟩
  have hfin0 (u : Fin (n 0)) : u = q₀ :=
    Fin.ext (by have hu := u.2; dsimp [n, q₀] at hu ⊢; omega)
  have hfin1 (u : Fin (n 1)) : u = q₁ :=
    Fin.ext (by have hu := u.2; dsimp [n, q₁] at hu ⊢; omega)
  have hsum0 (f : Fin (n 0) → ℂ) : ∑ u : Fin (n 0), f u = f q₀ :=
    Fintype.sum_eq_single q₀ fun u hu ↦ absurd (hfin0 u) hu
  have hsum1 (f : Fin (n 1) → ℂ) : ∑ u : Fin (n 1), f u = f q₁ :=
    Fintype.sum_eq_single q₁ fun u hu ↦ absurd (hfin1 u) hu
  have hA00 : takahashiMatrix α c ⟨0, q₀⟩ ⟨0, q₀⟩ = 1 := by
    rw [takahashiMatrix_apply_eq_sub, takahashiGamma_apply, takahashiGammaEntry_zero_zero,
      hsum0, hsum0]
    simp [α, c]
  have hA01 : takahashiMatrix α c ⟨0, q₀⟩ ⟨1, q₁⟩ = 1 := by
    rw [takahashiMatrix_apply_eq_sub, takahashiGamma_apply, takahashiGammaEntry_zero_zero,
      hsum0, hsum1]
    simp [α, c]
  have hA10 : takahashiMatrix α c ⟨1, q₁⟩ ⟨0, q₀⟩ = 1 := by
    rw [takahashiMatrix_apply_eq_sub, takahashiGamma_apply, takahashiGammaEntry_zero_zero,
      hsum1, hsum0]
    simp [α, c]
  have hA11 : takahashiMatrix α c ⟨1, q₁⟩ ⟨1, q₁⟩ = (7 / 12 : ℂ) := by
    rw [takahashiMatrix_apply_eq_sub, takahashiGamma_apply, takahashiGammaEntry_zero_zero,
      hsum1, hsum1, takahashiGamma_apply, takahashiGammaEntry_zero_zero]
    simp only [α, c, Matrix.cons_val_one, Matrix.cons_val_zero, takahashiCoeffBlock_apply,
      le_refl, ↓reduceIte, one_ne_zero, map_div₀, map_one, Complex.conj_ofNat]
    norm_num
  have hnot_psd : ¬ (takahashiMatrix α c).PosSemidef := by
    intro hpsd
    let x : (i : Fin 2) × Fin (n i) → ℂ := fun p ↦ if p.1 = 0 then 1 else -1
    have hquad := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 x
    have hcalc : star x ⬝ᵥ (takahashiMatrix α c *ᵥ x) = -(5 / 12 : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_sigma, Fin.sum_univ_two,
        hsum0, hsum1]
      have hx₀ : x ⟨0, q₀⟩ = 1 := by simp [x]
      have hx₁ : x ⟨1, q₁⟩ = -1 := by simp [x]
      change star (x ⟨0, q₀⟩) * (takahashiMatrix α c ⟨0, q₀⟩ ⟨0, q₀⟩ * x ⟨0, q₀⟩ +
          takahashiMatrix α c ⟨0, q₀⟩ ⟨1, q₁⟩ * x ⟨1, q₁⟩) +
          star (x ⟨1, q₁⟩) * (takahashiMatrix α c ⟨1, q₁⟩ ⟨0, q₀⟩ * x ⟨0, q₀⟩ +
          takahashiMatrix α c ⟨1, q₁⟩ ⟨1, q₁⟩ * x ⟨1, q₁⟩) =
        -(5 / 12 : ℂ)
      rw [hx₀, hx₁, hA00, hA01, hA10, hA11]
      norm_num
    rw [hcalc] at hquad
    rw [show -(5 / 12 : ℂ) = (((-(5 / 12 : ℝ)) : ℝ) : ℂ) by norm_num, Complex.zero_le_real] at hquad
    norm_num at hquad
  have hnot_cl : ¬ ∃ φ, HasClosedDiskInterpolation α n c φ := fun h ↦
    hnot_psd ((takahashi_closedDisk_interpolation_iff hα_ball hα_inj c).mp h)
  have hnot_op : ¬ ∃ φ, HasDiskInterpolation α n c φ := fun ⟨φ, hφ⟩ ↦
    hnot_cl ⟨φ, hφ.hasClosedDiskInterpolation⟩
  exact ⟨hα_ball, hα_inj, hnot_psd, hnot_cl, hnot_op⟩

/-- **Boundary sharpness witness.** For a single node `α = ![0]` with `n = ![1]` and boundary value
`c 0 = ![1]`, `takahashiMatrix α c` is the zero matrix (hence positive semidefinite) and the
constant function `1` solves `HasClosedDiskInterpolation`, while no open-disk interpolant exists,
demonstrating the sharpness of the `‖c i ⟨0, hi⟩‖ < 1` condition in
`Papers.arxiv_1412_0027.takahashi_disk_interpolation_iff`. -/
theorem takahashi_witness_boundary_obstruction :
    let α : Fin 1 → ℂ := ![0]
    let n : Fin 1 → ℕ := ![1]
    let c : ∀ i : Fin 1, Fin (n i) → ℂ := fun _ _ ↦ 1
    (∀ i, α i ∈ Metric.ball (0 : ℂ) 1) ∧
      Function.Injective α ∧
      (takahashiMatrix α c).PosSemidef ∧
      HasClosedDiskInterpolation α n c (fun _ ↦ 1) ∧
      ¬ ∃ φ, HasDiskInterpolation α n c φ := by
  intro α n c
  have hα_ball : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1 := fun i ↦ by
    obtain rfl : i = 0 := by fin_cases i; simp
    simp [α, Metric.mem_ball]
  have hα_inj : Function.Injective α := fun i j _ ↦ by
    obtain rfl : i = 0 := by fin_cases i; simp
    obtain rfl : j = 0 := by fin_cases j; simp
    rfl
  have hφ_cl : HasClosedDiskInterpolation α n c (fun _ ↦ 1) := by
    rw [hasClosedDiskInterpolation_iff_iteratedDeriv hα_ball]
    refine ⟨differentiableOn_const 1, fun _ _ ↦ by simp [Metric.mem_closedBall], fun i j ↦ ?_⟩
    obtain rfl : i = 0 := by fin_cases i; simp
    have hj0 : j.1 = 0 := by
      have hj := j.2
      dsimp [n] at hj
      omega
    rw [hj0]
    simp [c]
  have hpsd : (takahashiMatrix α c).PosSemidef :=
    (takahashi_closedDisk_interpolation_iff hα_ball hα_inj c).mp ⟨fun _ ↦ 1, hφ_cl⟩
  have hnot_op : ¬ ∃ φ, HasDiskInterpolation α n c φ := by
    intro h
    have hlt := ((takahashi_disk_interpolation_iff hα_ball hα_inj c).mp h).2 0 zero_lt_one
    norm_num [c] at hlt
  exact ⟨hα_ball, hα_inj, hpsd, hφ_cl, hnot_op⟩

end Witnesses

end Papers.arxiv_1412_0027

end
