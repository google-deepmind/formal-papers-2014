module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Absos Ali Shaikh, Ryszard Deszcz, Marian
   Hotloś, Jan Jełowicki, Haradhan Kundu, "On pseudosymmetric manifolds", arXiv:1405.2181v1,
   https://arxiv.org/abs/1405.2181, DOI: https://doi.org/10.5486/PMD.2015.7057. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1405_2181.CounterexamplesSec3

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Counterexamples for Section 4 Discrepancies in `arXiv:1405.2181v1`

Formalizes explicit, genuine semi-Riemannian manifold counterexamples under standard Lean axioms
for sign and omitted-hypothesis discrepancies in Section 4 of `arXiv:1405.2181v1`
(`main.tex`):

1. `note450_main3_sign_counterexample` & `note488_cor44_sign_counterexample`
   (`main.tex:450-453, 457-461, 488-493`): the `dα`/`dφ` term enters with a minus sign under
   `R = -R_TC`, verified on Euclidean `ℝ⁴` (Theorem 4.1) and a `4D` Lorentzian Heisenberg
   manifold (Corollary 4.3).
2. `note473_kulkarniNomizu_nonClosed_counterexample` (`main.tex:473-483, 519-530`): non-closed
   `1`-form `φ = (-x₁/2, x₀/2, 0, 0)` yields a generalized curvature tensor `B = J ∧ J` on `ℝ⁴`
   with `Q(J, B) ≠ 0`, refuting Corollaries 4.2 and 4.6 without closedness.
3. `note567_unit_torseForming_counterexample` (`main.tex:566-569, 608-610`): unit spacelike vector
   field `V̂ = ∂₀` (`g(V̂, V̂) = 1`) on hyperbolic `ℝ⁴` satisfies `∇_X V̂ = X - ω̂(X) V̂` (`b = -1`)
   and refutes both `∇_X V̂ = X + ω̂(X) V̂` and `a = 1 → b = 1`.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter LinearMap Manifold Set TopologicalSpace
open VectorField
open LinearMap (BilinForm)
open LinearMap.BilinForm (kulkarniNomizu kulkarniNomizu_apply)
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_1405_2181

/-! ### 1. Note 4(a) (`main.tex:450-453, 457-461`, Theorem 4.1): Euclidean `dα` Sign -/

/-- Note 4(a) (`main.tex:450-453, 457-461`, Theorem 4.1(i)): on `(ceU4, euclMetric4, euclLC4)`
with `T = dx₀ ⊗ dx₀`, `α = x₁ dx₀`, and `π = -(1/2) x₁ dx₀`, `(R · T) = 0`,
`IsWeaklyTSymmetricIIIWith euclLC4 1 T α π` holds, and `-dα ⊗ T + Q(J, T) = 0` whereas the
printed `+dα ⊗ T + Q(J, T) ≠ 0`. -/
theorem note450_main3_sign_counterexample :
    let Tmat : Eucl 4 → Matrix (Fin 4) (Fin 4) ℝ := fun _ i j ↦ ceKd4 i 0 * ceKd4 j 0
    let T : Π x : ceU4, CovForm 𝓘(ℝ, Eucl 4) ceU4 1 x := coordBilin ceU4 Tmat
    let α : SmoothForm 𝓘(ℝ, Eucl 4) ceU4 ℝ 1 :=
      coordOneForm ceU4 (fun z i ↦ z 1 * ceKd4 i 0)
        (fun _ ↦ ((contDiff_ceCoord 1).mul contDiff_const).contDiffOn)
    let piForm : SmoothForm 𝓘(ℝ, Eucl 4) ceU4 ℝ 1 :=
      coordOneForm ceU4 (fun z i ↦ -(1 / 2 : ℝ) * z 1 * ceKd4 i 0)
        (fun _ ↦ ((contDiff_const.mul (contDiff_ceCoord 1)).mul contDiff_const).contDiffOn)
    euclMetric4.IsLeviCivitaConnection euclLC4 ∧
    SmoothCovForm (I := 𝓘(ℝ, Eucl 4)) 1 T ∧
    IsWeaklyTSymmetricIIIWith euclLC4 1 T α piForm ∧
    IsTSemisymmetric euclLC4 (fun x ↦ toMultilinear 𝓘(ℝ, Eucl 4) ceU4 1 (T x)) ∧
    (∀ x : ceU4,
      -twoFormTensorProd (mextDeriv α.1 x) (toMultilinear 𝓘(ℝ, Eucl 4) ceU4 1 (T x)) +
        tachibanaTensor (assocJ euclLC4 piForm x)
          (toMultilinear 𝓘(ℝ, Eucl 4) ceU4 1 (T x)) = 0) ∧
    (∀ x : ceU4,
      twoFormTensorProd (mextDeriv α.1 x) (toMultilinear 𝓘(ℝ, Eucl 4) ceU4 1 (T x)) +
        tachibanaTensor (assocJ euclLC4 piForm x)
          (toMultilinear 𝓘(ℝ, Eucl 4) ceU4 1 (T x)) ≠ 0) := by
  intro Tmat T α piForm
  have hT_cd (a b : Fin 4) : ContDiffOn ℝ ∞ (fun z ↦ Tmat z a b) ceU4.1 := contDiffOn_const
  have hT_sm : SmoothCovForm (I := 𝓘(ℝ, Eucl 4)) 1 T := smoothCovForm_coordBilin ceU4 hT_cd
  have hT_ev (x : ceU4) (u v : Fin 4) :
      evalCov 𝓘(ℝ, Eucl 4) ceU4 1 (T x) ![coordVec ceU4 u x, coordVec ceU4 v x] =
        Tmat x.1 u v :=
    evalCov_coordBilin_coordVec ceU4 Tmat x u v
  have hwk : IsWeaklyTSymmetricIIIWith euclLC4 1 T α piForm := by
    rw [isWeaklyTSymmetricIIIWith_iff]; intro x
    refine isWeaklyTSymmetricIIIAt_of_coordVec euclLC4 T α piForm x fun h i j ↦ ?_
    rw [covDeriv0k_euclBilin Tmat hT_cd, ceCoordDeriv_const, evalOneForm_coordOneForm,
      evalOneForm_coordOneForm, evalOneForm_coordOneForm, hT_ev, hT_ev, hT_ev]
    simp only [Tmat]; ring
  have hsemi : IsTSemisymmetric euclLC4 (fun x ↦ toMultilinear 𝓘(ℝ, Eucl 4) ceU4 1 (T x)) := by
    rw [isTSemisymmetric_iff]; intro x X Y
    rw [paperRiemann_euclLC4, curvatureActML_zero_left]
  refine ⟨isLeviCivitaConnection_euclLC4, hT_sm, hwk, hsemi, fun x ↦ ?_, fun x h0 ↦ ?_⟩
  · exact (weaklyTSymmetricIII_isTSemisymmetric_iff euclMetric4 euclLC4
      isLeviCivitaConnection_euclLC4 hT_sm hwk).mp hsemi x
  · have hev := congrArg (fun M ↦ M (Fin.append
      ![coordVec ceU4 0 x, coordVec ceU4 0 x]
      ![coordVec ceU4 0 x, coordVec ceU4 1 x])) h0
    rcases fin_append_eval ![coordVec ceU4 0 x, coordVec ceU4 0 x]
      (coordVec ceU4 0 x) (coordVec ceU4 1 x) with ⟨hw, hX, hY⟩
    simp only [_root_.add_apply, _root_.zero_apply, twoFormTensorProd_apply,
      tachibanaTensor_apply, hw, hX, hY] at hev
    have hd : mextDeriv α.1 x ![coordVec ceU4 0 x, coordVec ceU4 1 x] = -1 := by
      rw [mextDeriv_coordOneForm]
      rw [ceCoordDeriv_comp_proj (k := 1) (h := fun s ↦ s * ceKd4 1 0) rfl
        ((hasDerivAt_id _).mul_const _) 0,
        ceCoordDeriv_comp_proj (k := 1) (h := fun s ↦ s * ceKd4 0 0) rfl
          ((hasDerivAt_id _).mul_const _) 1]
      simp [ceKd4_def]
    have hJ0 : assocJ euclLC4 piForm x (coordVec ceU4 1 x) (coordVec ceU4 0 x) = 1 / 2 := by
      rw [assocJ_apply, evalOneForm_coordOneForm, evalOneForm_coordOneForm,
        covDeriv0k_euclOneForm _ _]
      rw [ceCoordDeriv_comp_proj (k := 1) (h := fun s ↦ -(1 / 2 : ℝ) * s * ceKd4 0 0) rfl
        (((hasDerivAt_id _).const_mul _).mul_const _) 1]
      simp [ceKd4_def]
    have hT_ml (u v : Fin 4) :
        toMultilinear 𝓘(ℝ, Eucl 4) ceU4 1 (T x) ![coordVec ceU4 u x, coordVec ceU4 v x] =
          ceKd4 u 0 * ceKd4 v 0 :=
      (toMultilinear_apply _ _ _ _ _).trans (hT_ev x u v)
    have hlin0 (a b c : TangentSpace 𝓘(ℝ, Eucl 4) x) (r s : ℝ) :
        toMultilinear 𝓘(ℝ, Eucl 4) ceU4 1 (T x) ![r • a - s • b, c] =
          r * toMultilinear 𝓘(ℝ, Eucl 4) ceU4 1 (T x) ![a, c] -
            s * toMultilinear 𝓘(ℝ, Eucl 4) ceU4 1 (T x) ![b, c] := by
      have hup : ![r • a - s • b, c] = Function.update ![a, c] 0 (r • a - s • b) := by
        ext k; fin_cases k <;> rfl
      have hua : Function.update ![a, c] 0 a = ![a, c] := by ext k; fin_cases k <;> rfl
      have hub : Function.update ![a, c] 0 b = ![b, c] := by ext k; fin_cases k <;> rfl
      rw [hup, sub_eq_add_neg, MultilinearMap.map_update_add, ← neg_one_smul ℝ (s • b),
        MultilinearMap.map_update_smul, MultilinearMap.map_update_smul,
        MultilinearMap.map_update_smul, RingHom.id_apply, RingHom.id_apply, RingHom.id_apply,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, hua, hub]
      ring
    have hlin1 (c a b : TangentSpace 𝓘(ℝ, Eucl 4) x) (r s : ℝ) :
        toMultilinear 𝓘(ℝ, Eucl 4) ceU4 1 (T x) ![c, r • a - s • b] =
          r * toMultilinear 𝓘(ℝ, Eucl 4) ceU4 1 (T x) ![c, a] -
            s * toMultilinear 𝓘(ℝ, Eucl 4) ceU4 1 (T x) ![c, b] := by
      have hup : ![c, r • a - s • b] = Function.update ![c, a] 1 (r • a - s • b) := by
        ext k; fin_cases k <;> rfl
      have hua : Function.update ![c, a] 1 a = ![c, a] := by ext k; fin_cases k <;> rfl
      have hub : Function.update ![c, a] 1 b = ![c, b] := by ext k; fin_cases k <;> rfl
      rw [hup, sub_eq_add_neg, MultilinearMap.map_update_add, ← neg_one_smul ℝ (s • b),
        MultilinearMap.map_update_smul, MultilinearMap.map_update_smul,
        MultilinearMap.map_update_smul, RingHom.id_apply, RingHom.id_apply, RingHom.id_apply,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, hua, hub]
      ring
    have hu0 (c : TangentSpace 𝓘(ℝ, Eucl 4) x) :
        Function.update ![coordVec ceU4 0 x, coordVec ceU4 0 x] 0 c =
          ![c, coordVec ceU4 0 x] := by ext s; fin_cases s <;> rfl
    have hu1 (c : TangentSpace 𝓘(ℝ, Eucl 4) x) :
        Function.update ![coordVec ceU4 0 x, coordVec ceU4 0 x] 1 c =
          ![coordVec ceU4 0 x, c] := by ext s; fin_cases s <;> rfl
    rw [tachibanaML_apply, Fin.sum_univ_two] at hev
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hu0, hu1, hJ0, hd] at hev
    rw [hlin0, hlin1, hT_ml 0 0, hT_ml 1 0, hT_ml 0 1] at hev
    simp only [ceKd4_def, Fin.isValue, Fin.reduceEq, ↓reduceIte] at hev
    norm_num at hev

/-! ### 2. Note 4(b) (`main.tex:488-493`, Corollary 4.3): Lorentzian Heisenberg Metric -/

/-- Coordinate matrix for the 4D Lorentzian Heisenberg metric. -/
def heisG (z : Eucl 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun a b ↦ ceKd4 a 0 * ceKd4 b 0 + ceKd4 a 1 * ceKd4 b 1 +
    z 0 * (ceKd4 a 1 * ceKd4 b 2 + ceKd4 a 2 * ceKd4 b 1) +
    ((z 0) ^ 2 - 1) * ceKd4 a 2 * ceKd4 b 2 + ceKd4 a 3 * ceKd4 b 3

/-- Inverse coordinate matrix for `heisG`. -/
def heisGinv (z : Eucl 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun a b ↦ ceKd4 a 0 * ceKd4 b 0 + (1 - (z 0) ^ 2) * ceKd4 a 1 * ceKd4 b 1 +
    z 0 * (ceKd4 a 1 * ceKd4 b 2 + ceKd4 a 2 * ceKd4 b 1) -
    ceKd4 a 2 * ceKd4 b 2 + ceKd4 a 3 * ceKd4 b 3

theorem contDiffOn_heisG (a b : Fin 4) :
    ContDiffOn ℝ ∞ (fun z ↦ heisG z a b) ceU4.1 := by
  unfold heisG
  exact ((((contDiff_const.add contDiff_const).add
    ((contDiff_ceCoord 0).mul contDiff_const)).add
    ((((contDiff_ceCoord 0).pow 2 |>.sub contDiff_const).mul contDiff_const).mul
      contDiff_const)).add contDiff_const).contDiffOn

theorem isSymm_heisG (z : Eucl 4) : (heisG z).IsSymm := by
  ext a b
  change heisG z b a = heisG z a b
  simp only [heisG]
  rw [ceKd4_symm b 0, ceKd4_symm b 1, ceKd4_symm b 2, ceKd4_symm b 3]
  ring

theorem mul_heisG (z : Eucl 4) : heisG z * heisGinv z = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [heisG, heisGinv, ceKd4_def] <;> ring

private theorem coordChristoffel_heis (z : Eucl 4) (i j k : Fin 4) :
    coordChristoffel heisG heisGinv z i j k =
      -(1 / 2 : ℝ) * (ceKd4 i 1 * ceKd4 j 2 + ceKd4 i 2 * ceKd4 j 1 +
          2 * z 0 * ceKd4 i 2 * ceKd4 j 2) * ceKd4 k 0 +
        (1 / 2 : ℝ) * (z 0 * (ceKd4 i 0 * ceKd4 j 1 + ceKd4 j 0 * ceKd4 i 1) +
          (1 + (z 0) ^ 2) * (ceKd4 i 0 * ceKd4 j 2 + ceKd4 j 0 * ceKd4 i 2)) * ceKd4 k 1 -
        (1 / 2 : ℝ) * (ceKd4 i 0 * ceKd4 j 1 + ceKd4 j 0 * ceKd4 i 1 +
          z 0 * (ceKd4 i 0 * ceKd4 j 2 + ceKd4 j 0 * ceKd4 i 2)) * ceKd4 k 2 := by
  have hd (a b c : Fin 4) :
      coordDeriv (fun y ↦ heisG y a b) c z =
        ((ceKd4 a 1 * ceKd4 b 2 + ceKd4 a 2 * ceKd4 b 1) +
          2 * z 0 * ceKd4 a 2 * ceKd4 b 2) * ceKd4 c 0 := by
    have h1 := ((hasDerivAt_id (z 0)).mul_const
      (ceKd4 a 1 * ceKd4 b 2 + ceKd4 a 2 * ceKd4 b 1)).const_add
      (ceKd4 a 0 * ceKd4 b 0 + ceKd4 a 1 * ceKd4 b 1)
    have h2 := (((((hasDerivAt_id (z 0)).pow 2).sub_const 1).mul_const (ceKd4 a 2)).mul_const
      (ceKd4 b 2))
    have h12 : HasDerivAt
        (fun s ↦ ceKd4 a 0 * ceKd4 b 0 + ceKd4 a 1 * ceKd4 b 1 +
          s * (ceKd4 a 1 * ceKd4 b 2 + ceKd4 a 2 * ceKd4 b 1) +
          (s ^ 2 - 1) * ceKd4 a 2 * ceKd4 b 2 + ceKd4 a 3 * ceKd4 b 3)
        ((ceKd4 a 1 * ceKd4 b 2 + ceKd4 a 2 * ceKd4 b 1) +
          2 * z 0 * ceKd4 a 2 * ceKd4 b 2) (z 0) := by
      refine ((h1.add h2).add_const (ceKd4 a 3 * ceKd4 b 3)).congr_deriv ?_
      simp
    exact ceCoordDeriv_comp_proj (k := 0) rfl h12 c
  rw [coordChristoffel_def, Fin.sum_univ_four]
  simp_rw [hd, heisGinv]
  fin_cases k <;> simp only [ceKd4_def, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> ring

/-- Note 4(b) (`main.tex:488-493`, Corollary 4.3): on `4D` Lorentzian Heisenberg space
`g = dx₀² - dx₂² + (dx₁ + x₀ dx₂)² + dx₃²` (`det G = -1`) with
`Z = (dx₀ + dx₂) ⊗ (dx₀ + dx₂)` and `φ = (0, 1/2, x₀/2, 0)`, `Z` is Chaki
`Z`-pseudosymmetric with `1`-form `φ`, `-2 dφ ⊗ Z + Q(J, Z) = R · Z` holds everywhere, while
the printed `+2 dφ ⊗ Z + Q(J, Z)` fails at `ptCE4 = 0`, `X₀ = ∂₀`, `Y₀ = ∂₂`,
`w₀ = ![∂₀, ∂₀]` (`1/2 ≠ -3/2`). -/
theorem note488_cor44_sign_counterexample :
    let g := coordMetric ceU4 heisG heisGinv contDiffOn_heisG
      (fun z _ ↦ isSymm_heisG z) (fun z _ ↦ mul_heisG z)
    let cov := coordLC ceU4 heisG heisGinv contDiffOn_heisG
      (fun z _ ↦ isSymm_heisG z) (fun z _ ↦ mul_heisG z)
    let Zmat : Eucl 4 → Matrix (Fin 4) (Fin 4) ℝ :=
      fun _ i j ↦ (ceKd4 i 0 + ceKd4 i 2) * (ceKd4 j 0 + ceKd4 j 2)
    let Z : Π x : ceU4, CovForm 𝓘(ℝ, Eucl 4) ceU4 1 x := coordBilin ceU4 Zmat
    let φ : SmoothForm 𝓘(ℝ, Eucl 4) ceU4 ℝ 1 :=
      coordOneForm ceU4 (fun z i ↦ (1 / 2 : ℝ) * (ceKd4 i 1 + z 0 * ceKd4 i 2))
        (fun _ ↦ ((contDiff_const.mul (contDiff_const.add
          ((contDiff_ceCoord 0).mul contDiff_const)))).contDiffOn)
    g.IsLeviCivitaConnection cov ∧
    IsChakiPseudosymmetricWith cov 1 Z φ ∧
    (∀ (x : ceU4) (X Y : TangentSpace 𝓘(ℝ, Eucl 4) x) (w : Fin 2 → TangentSpace 𝓘(ℝ, Eucl 4) x),
      -2 * mextDeriv φ.1 x ![X, Y] * evalCov 𝓘(ℝ, Eucl 4) ceU4 1 (Z x) w +
        tachibanaML (assocJ cov φ x) (toMultilinear 𝓘(ℝ, Eucl 4) ceU4 1 (Z x)) X Y w =
      curvatureActML (paperRiemann cov x) (toMultilinear 𝓘(ℝ, Eucl 4) ceU4 1 (Z x)) X Y w) ∧
    2 * mextDeriv φ.1 ptCE4 ![coordVec ceU4 0 ptCE4, coordVec ceU4 2 ptCE4] *
        evalCov 𝓘(ℝ, Eucl 4) ceU4 1 (Z ptCE4)
          ![coordVec ceU4 0 ptCE4, coordVec ceU4 0 ptCE4] +
      tachibanaML (assocJ cov φ ptCE4) (toMultilinear 𝓘(ℝ, Eucl 4) ceU4 1 (Z ptCE4))
        (coordVec ceU4 0 ptCE4) (coordVec ceU4 2 ptCE4)
        ![coordVec ceU4 0 ptCE4, coordVec ceU4 0 ptCE4] ≠
      curvatureActML (paperRiemann cov ptCE4) (toMultilinear 𝓘(ℝ, Eucl 4) ceU4 1 (Z ptCE4))
        (coordVec ceU4 0 ptCE4) (coordVec ceU4 2 ptCE4)
        ![coordVec ceU4 0 ptCE4, coordVec ceU4 0 ptCE4] := by
  intro g cov Zmat Z φ
  let _ : ContMDiffCovariantDerivative cov ∞ :=
    instContMDiffCovariantDerivativeCoordLC ceU4 heisG heisGinv contDiffOn_heisG
      (fun z _ ↦ isSymm_heisG z) (fun z _ ↦ mul_heisG z)
  have hcov : g.IsLeviCivitaConnection cov :=
    isLeviCivitaConnection_coordLC ceU4 heisG heisGinv contDiffOn_heisG
      (fun z _ ↦ isSymm_heisG z) (fun z _ ↦ mul_heisG z)
  have hZ_cd (a b : Fin 4) : ContDiffOn ℝ ∞ (fun z ↦ Zmat z a b) ceU4.1 := contDiffOn_const
  have hZ_sm : SmoothCovForm (I := 𝓘(ℝ, Eucl 4)) 1 Z := smoothCovForm_coordBilin ceU4 hZ_cd
  have hZ_ev (x : ceU4) (a b : Fin 4) :
      evalCov 𝓘(ℝ, Eucl 4) ceU4 1 (Z x) ![coordVec ceU4 a x, coordVec ceU4 b x] =
        Zmat x.1 a b :=
    evalCov_coordBilin_coordVec ceU4 Zmat x a b
  have hchaki : IsChakiPseudosymmetricWith cov 1 Z φ := by
    rw [isChakiPseudosymmetricWith_iff]; intro x
    rw [isChakiPseudosymmetricAt_iff]
    refine isWeaklyTSymmetricIIIAt_of_coordVec cov Z ((2 : ℝ) • φ) φ x fun h i j ↦ ?_
    have hc := covDeriv0k_coordBilin ceU4 heisG heisGinv contDiffOn_heisG
      (fun y _ ↦ isSymm_heisG y) (fun y _ ↦ mul_heisG y) hZ_cd x h i j
    change covDeriv0k cov 1 Z x _ _ = _ at hc
    rw [hc, ceCoordDeriv_const, evalOneForm_smul, evalOneForm_coordOneForm,
      evalOneForm_coordOneForm, evalOneForm_coordOneForm, hZ_ev, hZ_ev, hZ_ev]
    simp_rw [Fin.sum_univ_four, coordChristoffel_heis, Zmat]
    simp only [ceKd4_def, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    ring
  have hmaster := master_curvatureAct_chakiPseudosymmetric g cov hcov hZ_sm hchaki
  refine ⟨hcov, hchaki, fun x X Y w ↦ (hmaster x X Y w).symm, fun hbad ↦ ?_⟩
  rw [hmaster ptCE4 (coordVec ceU4 0 ptCE4) (coordVec ceU4 2 ptCE4)
    ![coordVec ceU4 0 ptCE4, coordVec ceU4 0 ptCE4]] at hbad
  have hd : mextDeriv φ.1 ptCE4 ![coordVec ceU4 0 ptCE4, coordVec ceU4 2 ptCE4] = 1 / 2 := by
    rw [mextDeriv_coordOneForm]
    rw [ceCoordDeriv_comp_proj (k := 0) (h := fun s ↦ (1 / 2 : ℝ) * (ceKd4 2 1 + s * ceKd4 2 2))
        rfl (((hasDerivAt_id _).mul_const _ |>.const_add _).const_mul _) 0,
      ceCoordDeriv_comp_proj (k := 0) (h := fun s ↦ (1 / 2 : ℝ) * (ceKd4 0 1 + s * ceKd4 0 2))
        rfl (((hasDerivAt_id _).mul_const _ |>.const_add _).const_mul _) 2]
    simp [ceKd4_def]
  have hZ00 : evalCov 𝓘(ℝ, Eucl 4) ceU4 1 (Z ptCE4)
      ![coordVec ceU4 0 ptCE4, coordVec ceU4 0 ptCE4] = 1 := by
    rw [hZ_ev]; simp [Zmat, ceKd4_def]
  rw [hd, hZ00] at hbad
  linarith

private theorem fin4_ne_of_val_ne {a b : Fin 4} (h : a.1 ≠ b.1) : a ≠ b :=
  fun e ↦ h (congrArg Fin.val e)

private theorem fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

private def ce473B (J : Π x : ceU4, BilinForm ℝ (TangentSpace 𝓘(ℝ, Eucl 4) x)) (x : ceU4) :
    TangentSpace 𝓘(ℝ, Eucl 4) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Eucl 4) x →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, Eucl 4) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Eucl 4) x where
  toFun u :=
    { toFun := fun v ↦
        { toFun := fun w ↦ ∑ l : Fin 4,
            kulkarniNomizu (J x) (J x) u v w (coordVec ceU4 l x) • coordVec ceU4 l x
          map_add' := fun w₁ w₂ ↦ by
            simp only [map_add, LinearMap.add_apply, add_smul, Finset.sum_add_distrib]
          map_smul' := fun c w ↦ by
            simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← smul_smul,
              ← Finset.smul_sum, RingHom.id_apply] }
      map_add' := fun v₁ v₂ ↦ by
        ext1 w
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, add_smul,
          Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        ext1 w
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul, smul_eq_mul,
          ← smul_smul, ← Finset.smul_sum, RingHom.id_apply] }
  map_add' u₁ u₂ := by
    ext1 v; ext1 w
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, add_smul,
      Finset.sum_add_distrib]
  map_smul' c u := by
    ext1 v; ext1 w
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul, smul_eq_mul,
      ← smul_smul, ← Finset.smul_sum, RingHom.id_apply]

private theorem ce473B_apply (J : Π x : ceU4, BilinForm ℝ (TangentSpace 𝓘(ℝ, Eucl 4) x))
    (x : ceU4) (u v w : TangentSpace 𝓘(ℝ, Eucl 4) x) :
    ce473B J x u v w = ∑ l : Fin 4,
      kulkarniNomizu (J x) (J x) u v w (coordVec ceU4 l x) • coordVec ceU4 l x := rfl

private theorem euclMetric4_sum_proj (x : ceU4) (u v : TangentSpace 𝓘(ℝ, Eucl 4) x) :
    euclMetric4 x u v = ∑ l : Fin 4, coordProj ceU4 l x u * coordProj ceU4 l x v := by
  conv_lhs =>
    rw [← sum_coordProj_smul_coordVec ceU4 x u, ← sum_coordProj_smul_coordVec ceU4 x v]
  rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply,
    smul_eq_mul, euclMetric4_apply_coordVec, ceKd4_def, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

private theorem coordProj_sum_coordVec (x : ceU4) (c : Fin 4 → ℝ) (l : Fin 4) :
    coordProj ceU4 l x (∑ m : Fin 4, c m • coordVec ceU4 m x) = c l := by
  rw [Fin.sum_univ_four]
  simp only [map_add, map_smul, smul_eq_mul, coordProj_coordVec]
  fin_cases l <;> norm_num

private theorem ce473B_coordProj (J : Π x : ceU4, BilinForm ℝ (TangentSpace 𝓘(ℝ, Eucl 4) x))
    (x : ceU4) (u v w : TangentSpace 𝓘(ℝ, Eucl 4) x) (l : Fin 4) :
    coordProj ceU4 l x (ce473B J x u v w) =
      kulkarniNomizu (J x) (J x) u v w (coordVec ceU4 l x) := by
  rw [ce473B_apply]
  exact coordProj_sum_coordVec x _ l

private theorem ce473B_low (J : Π x : ceU4, BilinForm ℝ (TangentSpace 𝓘(ℝ, Eucl 4) x))
    (x : ceU4) :
    lower13 euclMetric4 (ce473B J) x = quadToML (kulkarniNomizu (J x) (J x)) := by
  ext w
  rw [lower13_apply, quadToML_apply]
  refine (euclMetric4_sum_proj x _ (w 3)).trans
    (Eq.trans (congrArg (Finset.sum Finset.univ) (funext fun l ↦
      congrArg (· * _) (ce473B_coordProj J x (w 0) (w 1) (w 2) l))) ?_)
  refine Eq.trans (Finset.sum_congr rfl fun l _ ↦ (mul_comm _ _).trans
    ((smul_eq_mul _ _).symm.trans
      (map_smul (kulkarniNomizu (J x) (J x) (w 0) (w 1) (w 2)) _ _).symm)) ?_
  exact (map_sum (kulkarniNomizu (J x) (J x) (w 0) (w 1) (w 2)) _ _).symm.trans
    (congrArg _ (sum_coordProj_smul_coordVec ceU4 x (w 3)))

private theorem ce473B_isGenCurv_of_det
    (J : Π x : ceU4, BilinForm ℝ (TangentSpace 𝓘(ℝ, Eucl 4) x))
    (hKN_det : ∀ (x : ceU4) (u v w z : TangentSpace 𝓘(ℝ, Eucl 4) x),
      kulkarniNomizu (J x) (J x) u v w z =
        -(1 / 2 : ℝ) *
          (coordProj ceU4 0 x u * coordProj ceU4 1 x v -
           coordProj ceU4 1 x u * coordProj ceU4 0 x v) *
          (coordProj ceU4 0 x w * coordProj ceU4 1 x z -
           coordProj ceU4 1 x w * coordProj ceU4 0 x z)) :
    IsGenCurvTensor euclMetric4 (ce473B J) := by
  rw [isGenCurvTensor_iff]; intro x u v w z
  have hlow (a b c d : TangentSpace 𝓘(ℝ, Eucl 4) x) :
      euclMetric4 x (ce473B J x a b c) d =
        -(1 / 2 : ℝ) *
          (coordProj ceU4 0 x a * coordProj ceU4 1 x b -
           coordProj ceU4 1 x a * coordProj ceU4 0 x b) *
          (coordProj ceU4 0 x c * coordProj ceU4 1 x d -
           coordProj ceU4 1 x c * coordProj ceU4 0 x d) := by
    have h := DFunLike.congr_fun (ce473B_low J x) ![a, b, c, d]
    have h' : euclMetric4 x (ce473B J x a b c) d = kulkarniNomizu (J x) (J x) a b c d := by
      simpa only [lower13_apply, quadToML_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] using h
    exact h'.trans (hKN_det x a b c d)
  have hB_skew (a b c : TangentSpace 𝓘(ℝ, Eucl 4) x) :
      ce473B J x a b c + ce473B J x b a c = 0 := by
    refine (euclMetric4.nondegenerate x).1 _ fun t ↦ ?_
    change (euclMetric4 x (ce473B J x a b c + ce473B J x b a c)) t = 0
    calc
      (euclMetric4 x (ce473B J x a b c + ce473B J x b a c)) t
          = (euclMetric4 x (ce473B J x a b c)) t + (euclMetric4 x (ce473B J x b a c)) t := by
            rw [map_add, _root_.add_apply]
      _ = _ := congrArg₂ (· + ·) (hlow a b c t) (hlow b a c t)
      _ = 0 := by ring
  have hB_bi : ce473B J x u v w + ce473B J x v w u + ce473B J x w u v = 0 := by
    refine (euclMetric4.nondegenerate x).1 _ fun t ↦ ?_
    change (euclMetric4 x (ce473B J x u v w + ce473B J x v w u + ce473B J x w u v)) t = 0
    calc
      (euclMetric4 x (ce473B J x u v w + ce473B J x v w u + ce473B J x w u v)) t
          = (euclMetric4 x (ce473B J x u v w)) t +
              (euclMetric4 x (ce473B J x v w u)) t +
              (euclMetric4 x (ce473B J x w u v)) t := by
            rw [map_add, map_add, _root_.add_apply, _root_.add_apply]
      _ = _ := congrArg₂ (· + ·) (congrArg₂ (· + ·) (hlow u v w t) (hlow v w u t)) (hlow w u v t)
      _ = 0 := by ring
  have hB_swap :
      euclMetric4 x (ce473B J x u v w) z = euclMetric4 x (ce473B J x w z u) v :=
    (hlow u v w z).trans ((by ring :
      -(1 / 2 : ℝ) *
        (coordProj ceU4 0 x u * coordProj ceU4 1 x v -
         coordProj ceU4 1 x u * coordProj ceU4 0 x v) *
        (coordProj ceU4 0 x w * coordProj ceU4 1 x z -
         coordProj ceU4 1 x w * coordProj ceU4 0 x z) =
      -(1 / 2 : ℝ) *
        (coordProj ceU4 0 x w * coordProj ceU4 1 x z -
         coordProj ceU4 1 x w * coordProj ceU4 0 x z) *
        (coordProj ceU4 0 x u * coordProj ceU4 1 x v -
         coordProj ceU4 1 x u * coordProj ceU4 0 x v)).trans (hlow w z u v).symm)
  exact ⟨hB_bi, hB_skew u v w, hB_swap⟩

private def ce473M₀ :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 ↦ TangentSpace 𝓘(ℝ, Eucl 4) ptCE4) ℝ where
  toFun w := -(1 / 2 : ℝ) *
    (coordProj ceU4 0 ptCE4 (w 0) * coordProj ceU4 1 ptCE4 (w 1) -
     coordProj ceU4 1 ptCE4 (w 0) * coordProj ceU4 0 ptCE4 (w 1)) *
    (coordProj ceU4 0 ptCE4 (w 2) * coordProj ceU4 1 ptCE4 (w 3) -
     coordProj ceU4 1 ptCE4 (w 2) * coordProj ceU4 0 ptCE4 (w 3))
  map_update_add' w i a b := by
    have hs (k : Fin 4) (v : TangentSpace 𝓘(ℝ, Eucl 4) ptCE4) :
        Function.update w k v k = v := Function.update_self k v w
    have hn (k j : Fin 4) (h : k.1 ≠ j.1) (v : TangentSpace 𝓘(ℝ, Eucl 4) ptCE4) :
        Function.update w j v k = w k := Function.update_of_ne (fin4_ne_of_val_ne h) v w
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · simp only [hs 0, hn 1 0 (by omega), hn 2 0 (by omega), hn 3 0 (by omega), map_add]; ring
    · simp only [hn 0 1 (by omega), hs 1, hn 2 1 (by omega), hn 3 1 (by omega), map_add]; ring
    · simp only [hn 0 2 (by omega), hn 1 2 (by omega), hs 2, hn 3 2 (by omega), map_add]; ring
    · simp only [hn 0 3 (by omega), hn 1 3 (by omega), hn 2 3 (by omega), hs 3, map_add]; ring
  map_update_smul' w i c a := by
    have hs (k : Fin 4) (v : TangentSpace 𝓘(ℝ, Eucl 4) ptCE4) :
        Function.update w k v k = v := Function.update_self k v w
    have hn (k j : Fin 4) (h : k.1 ≠ j.1) (v : TangentSpace 𝓘(ℝ, Eucl 4) ptCE4) :
        Function.update w j v k = w k := Function.update_of_ne (fin4_ne_of_val_ne h) v w
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · simp only [hs 0, hn 1 0 (by omega), hn 2 0 (by omega), hn 3 0 (by omega),
        map_smul, RingHom.id_apply, smul_eq_mul]; ring
    · simp only [hn 0 1 (by omega), hs 1, hn 2 1 (by omega), hn 3 1 (by omega),
        map_smul, RingHom.id_apply, smul_eq_mul]; ring
    · simp only [hn 0 2 (by omega), hn 1 2 (by omega), hs 2, hn 3 2 (by omega),
        map_smul, RingHom.id_apply, smul_eq_mul]; ring
    · simp only [hn 0 3 (by omega), hn 1 3 (by omega), hn 2 3 (by omega), hs 3,
        map_smul, RingHom.id_apply, smul_eq_mul]; ring

private theorem ce473M₀_apply (w : Fin 4 → TangentSpace 𝓘(ℝ, Eucl 4) ptCE4) :
    ce473M₀ w = -(1 / 2 : ℝ) *
      (coordProj ceU4 0 ptCE4 (w 0) * coordProj ceU4 1 ptCE4 (w 1) -
       coordProj ceU4 1 ptCE4 (w 0) * coordProj ceU4 0 ptCE4 (w 1)) *
      (coordProj ceU4 0 ptCE4 (w 2) * coordProj ceU4 1 ptCE4 (w 3) -
       coordProj ceU4 1 ptCE4 (w 2) * coordProj ceU4 0 ptCE4 (w 3)) := rfl

private theorem ce473M₀_upd0 (r s : ℝ) :
    ce473M₀ (Function.update
        ![coordVec ceU4 0 ptCE4, coordVec ceU4 1 ptCE4,
          coordVec ceU4 0 ptCE4, coordVec ceU4 1 ptCE4] 0
        (r • coordVec ceU4 0 ptCE4 - s • coordVec ceU4 1 ptCE4)) =
      -(1 / 2 : ℝ) * r := by
  let w : Fin 4 → TangentSpace 𝓘(ℝ, Eucl 4) ptCE4 :=
    ![coordVec ceU4 0 ptCE4, coordVec ceU4 1 ptCE4,
      coordVec ceU4 0 ptCE4, coordVec ceU4 1 ptCE4]
  let v := r • coordVec ceU4 0 ptCE4 - s • coordVec ceU4 1 ptCE4
  have hu0 : Function.update w 0 v 0 = v := Function.update_self 0 v w
  have hu1 : Function.update w 0 v 1 = w 1 :=
    Function.update_of_ne (fin4_ne_of_val_ne (by omega)) v w
  have hu2 : Function.update w 0 v 2 = w 2 :=
    Function.update_of_ne (fin4_ne_of_val_ne (by omega)) v w
  have hu3 : Function.update w 0 v 3 = w 3 :=
    Function.update_of_ne (fin4_ne_of_val_ne (by omega)) v w
  rw [ce473M₀_apply, hu0, hu1, hu2, hu3]
  simp only [w, v, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, map_sub, map_smul, smul_eq_mul, coordProj_coordVec]
  norm_num

private theorem ce473M₀_upd1 (r s : ℝ) :
    ce473M₀ (Function.update
        ![coordVec ceU4 0 ptCE4, coordVec ceU4 1 ptCE4,
          coordVec ceU4 0 ptCE4, coordVec ceU4 1 ptCE4] 1
        (r • coordVec ceU4 0 ptCE4 - s • coordVec ceU4 1 ptCE4)) =
      (1 / 2 : ℝ) * s := by
  let w : Fin 4 → TangentSpace 𝓘(ℝ, Eucl 4) ptCE4 :=
    ![coordVec ceU4 0 ptCE4, coordVec ceU4 1 ptCE4,
      coordVec ceU4 0 ptCE4, coordVec ceU4 1 ptCE4]
  let v := r • coordVec ceU4 0 ptCE4 - s • coordVec ceU4 1 ptCE4
  have hu0 : Function.update w 1 v 0 = w 0 :=
    Function.update_of_ne (fin4_ne_of_val_ne (by omega)) v w
  have hu1 : Function.update w 1 v 1 = v := Function.update_self 1 v w
  have hu2 : Function.update w 1 v 2 = w 2 :=
    Function.update_of_ne (fin4_ne_of_val_ne (by omega)) v w
  have hu3 : Function.update w 1 v 3 = w 3 :=
    Function.update_of_ne (fin4_ne_of_val_ne (by omega)) v w
  rw [ce473M₀_apply, hu0, hu1, hu2, hu3]
  simp only [w, v, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, map_sub, map_smul, smul_eq_mul, coordProj_coordVec]
  norm_num

private theorem ce473M₀_upd2 (r s : ℝ) :
    ce473M₀ (Function.update
        ![coordVec ceU4 0 ptCE4, coordVec ceU4 1 ptCE4,
          coordVec ceU4 0 ptCE4, coordVec ceU4 1 ptCE4] 2
        (r • coordVec ceU4 0 ptCE4 - s • coordVec ceU4 1 ptCE4)) =
      -(1 / 2 : ℝ) * r := by
  let w : Fin 4 → TangentSpace 𝓘(ℝ, Eucl 4) ptCE4 :=
    ![coordVec ceU4 0 ptCE4, coordVec ceU4 1 ptCE4,
      coordVec ceU4 0 ptCE4, coordVec ceU4 1 ptCE4]
  let v := r • coordVec ceU4 0 ptCE4 - s • coordVec ceU4 1 ptCE4
  have hu0 : Function.update w 2 v 0 = w 0 :=
    Function.update_of_ne (fin4_ne_of_val_ne (by omega)) v w
  have hu1 : Function.update w 2 v 1 = w 1 :=
    Function.update_of_ne (fin4_ne_of_val_ne (by omega)) v w
  have hu2 : Function.update w 2 v 2 = v := Function.update_self 2 v w
  have hu3 : Function.update w 2 v 3 = w 3 :=
    Function.update_of_ne (fin4_ne_of_val_ne (by omega)) v w
  rw [ce473M₀_apply, hu0, hu1, hu2, hu3]
  simp only [w, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, map_sub, map_smul, smul_eq_mul, coordProj_coordVec]
  norm_num

private theorem ce473M₀_upd3 (r s : ℝ) :
    ce473M₀ (Function.update
        ![coordVec ceU4 0 ptCE4, coordVec ceU4 1 ptCE4,
          coordVec ceU4 0 ptCE4, coordVec ceU4 1 ptCE4] 3
        (r • coordVec ceU4 0 ptCE4 - s • coordVec ceU4 1 ptCE4)) =
      (1 / 2 : ℝ) * s := by
  let w : Fin 4 → TangentSpace 𝓘(ℝ, Eucl 4) ptCE4 :=
    ![coordVec ceU4 0 ptCE4, coordVec ceU4 1 ptCE4,
      coordVec ceU4 0 ptCE4, coordVec ceU4 1 ptCE4]
  let v := r • coordVec ceU4 0 ptCE4 - s • coordVec ceU4 1 ptCE4
  have hu0 : Function.update w 3 v 0 = w 0 :=
    Function.update_of_ne (fin4_ne_of_val_ne (by omega)) v w
  have hu1 : Function.update w 3 v 1 = w 1 :=
    Function.update_of_ne (fin4_ne_of_val_ne (by omega)) v w
  have hu2 : Function.update w 3 v 2 = w 2 :=
    Function.update_of_ne (fin4_ne_of_val_ne (by omega)) v w
  have hu3 : Function.update w 3 v 3 = v := Function.update_self 3 v w
  rw [ce473M₀_apply, hu0, hu1, hu2, hu3]
  simp only [w, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, map_sub, map_smul, smul_eq_mul, coordProj_coordVec]
  norm_num

/-- Note 5 (`main.tex:473-483, 519-530`, Corollaries 4.2 and 4.6): on `(ceU4, euclMetric4,
euclLC4)` with the non-closed `1`-form `φ = (-x₁/2, x₀/2, 0, 0)`, `B = J ∧ J` defines a genuine
generalized curvature tensor (`IsGenCurvTensor euclMetric4 B`) everywhere on `ℝ⁴` (whose
lowered `(0, 4)` form is `kulkarniNomizu (assocJ euclLC4 φ x) (assocJ euclLC4 φ x)`), while
`Q(assocJ euclLC4 φ ptCE4, B) ≠ 0`, refuting `Q(D, D ∧ D) = 0` when `φ` is not closed. -/
theorem note473_kulkarniNomizu_nonClosed_counterexample :
    let hφ_cd : ∀ i : Fin 4, ContDiffOn ℝ ∞
        (fun z : Eucl 4 ↦ -(1 / 2 : ℝ) * z 1 * ceKd4 i 0 + (1 / 2 : ℝ) * z 0 * ceKd4 i 1)
          ceU4.1 :=
      fun _ ↦ (((contDiff_const.mul (contDiff_ceCoord 1)).mul contDiff_const).add
        ((contDiff_const.mul (contDiff_ceCoord 0)).mul contDiff_const)).contDiffOn
    let φ : SmoothForm 𝓘(ℝ, Eucl 4) ceU4 ℝ 1 := coordOneForm ceU4 _ hφ_cd
    ¬ φ.IsClosed ∧
    ∃ B : (x : ceU4) → TangentSpace 𝓘(ℝ, Eucl 4) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Eucl 4) x →ₗ[ℝ]
        TangentSpace 𝓘(ℝ, Eucl 4) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Eucl 4) x,
      IsGenCurvTensor euclMetric4 B ∧
      (∀ x : ceU4, lower13 euclMetric4 B x =
        quadToML (kulkarniNomizu (assocJ euclLC4 φ x) (assocJ euclLC4 φ x))) ∧
      tachibanaML (assocJ euclLC4 φ ptCE4) (lower13 euclMetric4 B ptCE4)
        (coordVec ceU4 0 ptCE4) (coordVec ceU4 1 ptCE4)
        ![coordVec ceU4 0 ptCE4, coordVec ceU4 1 ptCE4,
          coordVec ceU4 0 ptCE4, coordVec ceU4 1 ptCE4] ≠ 0 := by
  intro hφ_cd φ
  have hmext : mextDeriv φ.1 ptCE4 ![coordVec ceU4 0 ptCE4, coordVec ceU4 1 ptCE4] = 1 := by
    rw [mextDeriv_coordOneForm]
    have hd01 : coordDeriv
        (fun y ↦ -(1 / 2 : ℝ) * y 1 * ceKd4 1 0 + (1 / 2 : ℝ) * y 0 * ceKd4 1 1) 0 ptCE4.1 =
        1 / 2 := by
      have hpeq :
          (fun y : Eucl 4 ↦ -(1 / 2 : ℝ) * y 1 * ceKd4 1 0 + (1 / 2 : ℝ) * y 0 * ceKd4 1 1) =
          fun y ↦ (1 / 2 : ℝ) * y 0 := by funext y; simp [ceKd4_def]
      rw [hpeq, ceCoordDeriv_comp_proj (k := 0) (h := fun s ↦ (1 / 2 : ℝ) * s) rfl
        ((hasDerivAt_id _).const_mul _) 0]
      simp [ceKd4_def]
    have hd10 : coordDeriv
        (fun y ↦ -(1 / 2 : ℝ) * y 1 * ceKd4 0 0 + (1 / 2 : ℝ) * y 0 * ceKd4 0 1) 1 ptCE4.1 =
        -1 / 2 := by
      have hpeq :
          (fun y : Eucl 4 ↦ -(1 / 2 : ℝ) * y 1 * ceKd4 0 0 + (1 / 2 : ℝ) * y 0 * ceKd4 0 1) =
          fun y ↦ -(1 / 2 : ℝ) * y 1 := by funext y; simp [ceKd4_def]
      rw [hpeq, ceCoordDeriv_comp_proj (k := 1) (h := fun s ↦ -(1 / 2 : ℝ) * s) rfl
        ((hasDerivAt_id _).const_mul _) 1]
      simp [ceKd4_def]; norm_num
    rw [hd01, hd10]; ring
  have hlow (x : ceU4) :
      lower13 euclMetric4 (ce473B (assocJ euclLC4 φ)) x =
        quadToML (kulkarniNomizu (assocJ euclLC4 φ x) (assocJ euclLC4 φ x)) :=
    ce473B_low (assocJ euclLC4 φ) x
  have hJ_eval (x : ceU4) (a b : Fin 4) :
      assocJ euclLC4 φ x (coordVec ceU4 a x) (coordVec ceU4 b x) =
        (-(1 / 2 : ℝ) * x.1 1 * ceKd4 a 0 + (1 / 2 : ℝ) * x.1 0 * ceKd4 a 1) *
          (-(1 / 2 : ℝ) * x.1 1 * ceKd4 b 0 + (1 / 2 : ℝ) * x.1 0 * ceKd4 b 1) +
          ((1 / 2 : ℝ) * ceKd4 a 1 * ceKd4 b 0 - (1 / 2 : ℝ) * ceKd4 a 0 * ceKd4 b 1) := by
    rw [assocJ_apply, evalOneForm_coordOneForm, evalOneForm_coordOneForm,
      covDeriv0k_euclOneForm _ _]
    have hdsum :
        coordDeriv
          (fun z : Eucl 4 ↦ -(1 / 2 : ℝ) * z 1 * ceKd4 b 0 + (1 / 2 : ℝ) * z 0 * ceKd4 b 1)
          a x.1 =
        coordDeriv (fun z : Eucl 4 ↦ -(1 / 2 : ℝ) * z 1 * ceKd4 b 0) a x.1 +
          coordDeriv (fun z : Eucl 4 ↦ (1 / 2 : ℝ) * z 0 * ceKd4 b 1) a x.1 := by
      have hsum : (fun z : Eucl 4 ↦ -(1 / 2 : ℝ) * z 1 * ceKd4 b 0 +
          (1 / 2 : ℝ) * z 0 * ceKd4 b 1) =
          (fun z ↦ -(1 / 2 : ℝ) * z 1 * ceKd4 b 0) +
            (fun z ↦ (1 / 2 : ℝ) * z 0 * ceKd4 b 1) := rfl
      have hd1 : DifferentiableAt ℝ (fun z : Eucl 4 ↦ -(1 / 2 : ℝ) * z 1 * ceKd4 b 0) x.1 :=
        ((contDiff_const.mul (contDiff_ceCoord 1)).mul
          contDiff_const).contDiffAt.differentiableAt (by simp)
      have hd2 : DifferentiableAt ℝ (fun z : Eucl 4 ↦ (1 / 2 : ℝ) * z 0 * ceKd4 b 1) x.1 :=
        ((contDiff_const.mul (contDiff_ceCoord 0)).mul
          contDiff_const).contDiffAt.differentiableAt (by simp)
      rw [coordDeriv_def, coordDeriv_def, coordDeriv_def, hsum, fderiv_add hd1 hd2, add_apply]
    rw [hdsum, ceCoordDeriv_comp_proj (k := 1) (h := fun s ↦ -(1 / 2 : ℝ) * s * ceKd4 b 0) rfl
      (((hasDerivAt_id _).const_mul _).mul_const _) a,
      ceCoordDeriv_comp_proj (k := 0) (h := fun s ↦ (1 / 2 : ℝ) * s * ceKd4 b 1) rfl
        (((hasDerivAt_id _).const_mul _).mul_const _) a]
    ring
  have hJ_rank2 (x : ceU4) (u v : TangentSpace 𝓘(ℝ, Eucl 4) x) :
      assocJ euclLC4 φ x u v =
        (-(1 / 2 : ℝ) * x.1 1 * coordProj ceU4 0 x u +
            (1 / 2 : ℝ) * x.1 0 * coordProj ceU4 1 x u) *
          (-(1 / 2 : ℝ) * x.1 1 * coordProj ceU4 0 x v +
            (1 / 2 : ℝ) * x.1 0 * coordProj ceU4 1 x v) -
        (1 / 2 : ℝ) * (coordProj ceU4 0 x u * coordProj ceU4 1 x v -
          coordProj ceU4 1 x u * coordProj ceU4 0 x v) := by
    conv_lhs =>
      rw [← sum_coordProj_smul_coordVec ceU4 x u, ← sum_coordProj_smul_coordVec ceU4 x v]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    simp_rw [Fin.sum_univ_four, hJ_eval, ceKd4_def]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
    ring
  have hKN_det (x : ceU4) (u v w z : TangentSpace 𝓘(ℝ, Eucl 4) x) :
      kulkarniNomizu (assocJ euclLC4 φ x) (assocJ euclLC4 φ x) u v w z =
        -(1 / 2 : ℝ) *
          (coordProj ceU4 0 x u * coordProj ceU4 1 x v -
           coordProj ceU4 1 x u * coordProj ceU4 0 x v) *
          (coordProj ceU4 0 x w * coordProj ceU4 1 x z -
           coordProj ceU4 1 x w * coordProj ceU4 0 x z) := by
    simp only [kulkarniNomizu_apply, hJ_rank2 x]
    ring
  refine ⟨fun hcl ↦ ?_, ce473B (assocJ euclLC4 φ),
      ce473B_isGenCurv_of_det (assocJ euclLC4 φ) hKN_det, hlow, fun h0 ↦ ?_⟩
  · have h0 := (SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero φ).mp hcl ptCE4
    have h1 := congrArg (fun M : ContinuousAlternatingMap ℝ _ ℝ (Fin 2) ↦
      M ![coordVec ceU4 0 ptCE4, coordVec ceU4 1 ptCE4]) h0
    rw [hmext] at h1
    exact one_ne_zero h1
  · have hev := h0
    have hM : lower13 euclMetric4 (ce473B (assocJ euclLC4 φ)) ptCE4 = ce473M₀ := by
      ext w
      rw [hlow, quadToML_apply, hKN_det, ce473M₀_apply]
    have hJ01 :
        assocJ euclLC4 φ ptCE4 (coordVec ceU4 0 ptCE4) (coordVec ceU4 1 ptCE4) =
          -(1 / 2 : ℝ) := by
      have h := hJ_eval ptCE4 0 1
      simp only [ptCE4_coord, ceKd4_def, Fin.isValue, Fin.reduceEq, ↓reduceIte] at h
      linarith
    have hJ10 :
        assocJ euclLC4 φ ptCE4 (coordVec ceU4 1 ptCE4) (coordVec ceU4 0 ptCE4) = 1 / 2 := by
      have h := hJ_eval ptCE4 1 0
      simp only [ptCE4_coord, ceKd4_def, Fin.isValue, Fin.reduceEq, ↓reduceIte] at h
      linarith
    rw [hM, tachibanaML_apply, Fin.sum_univ_four] at hev
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hev
    rw [ce473M₀_upd0, ce473M₀_upd1, ce473M₀_upd2, ce473M₀_upd3] at hev
    rw [hJ10, hJ01] at hev
    norm_num at hev

/-! ### 4. Note 6 (`main.tex:566-569, 608-610`): Unit Torseforming Sign & `a = 1` -/

/-- Coordinate matrix for the 4D hyperbolic metric. -/
def hypG (z : Eucl 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1, Real.exp (2 * z 0), Real.exp (2 * z 0), Real.exp (2 * z 0)]

/-- Inverse coordinate matrix for `hypG`. -/
def hypGinv (z : Eucl 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1, Real.exp (-2 * z 0), Real.exp (-2 * z 0), Real.exp (-2 * z 0)]

private theorem hypG_kd (z : Eucl 4) (a b : Fin 4) :
    hypG z a b = (1 + (Real.exp (2 * z 0) - 1) * (1 - ceKd4 a 0)) * ceKd4 a b := by
  fin_cases a <;> fin_cases b <;> simp [hypG, ceKd4_def]

theorem contDiffOn_hypG (a b : Fin 4) : ContDiffOn ℝ ∞ (fun z ↦ hypG z a b) ceU4.1 := by
  have hfun : (fun z ↦ hypG z a b) =
      fun z : Eucl 4 ↦ (1 + (Real.exp (2 * z 0) - 1) * (1 - ceKd4 a 0)) * ceKd4 a b :=
    funext fun z ↦ hypG_kd z a b
  rw [hfun]
  exact (((contDiff_const.add (((contDiff_ceExpMul 2).sub contDiff_const).mul
    contDiff_const)).mul contDiff_const)).contDiffOn

theorem isSymm_hypG (z : Eucl 4) : (hypG z).IsSymm := by
  ext a b
  change hypG z b a = hypG z a b
  by_cases h : a = b <;> simp [hypG, h, eq_comm]

theorem mul_hypG (z : Eucl 4) : hypG z * hypGinv z = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    simp [hypG, hypGinv, ← Real.exp_add]

private theorem hypGinv_kd (z : Eucl 4) (a b : Fin 4) :
    hypGinv z a b = (1 + (Real.exp (-2 * z 0) - 1) * (1 - ceKd4 a 0)) * ceKd4 a b := by
  fin_cases a <;> fin_cases b <;> simp [hypGinv, ceKd4_def]

private theorem coordChristoffel_hyp_col0 (z : Eucl 4) (i k : Fin 4) :
    coordChristoffel hypG hypGinv z i 0 k = (1 - ceKd4 i 0) * ceKd4 i k := by
  have hd (a b c : Fin 4) :
      coordDeriv (fun y ↦ hypG y a b) c z =
        2 * Real.exp (2 * z 0) * (1 - ceKd4 a 0) * ceKd4 a b * ceKd4 c 0 := by
    have hfun : (fun y ↦ hypG y a b) = fun y : Eucl 4 ↦
        (1 + (Real.exp (2 * y 0) - 1) * (1 - ceKd4 a 0)) * ceKd4 a b :=
      funext fun y ↦ hypG_kd y a b
    have hhd : HasDerivAt
        (fun s ↦ (1 + (Real.exp (2 * s) - 1) * (1 - ceKd4 a 0)) * ceKd4 a b)
        (2 * Real.exp (2 * z 0) * (1 - ceKd4 a 0) * ceKd4 a b) (z 0) :=
      (((((hasDerivAt_ceExpMul 2 (z 0)).sub_const 1).mul_const _).const_add 1).mul_const
        _).congr_deriv (by ring)
    exact (ceCoordDeriv_comp_proj hfun hhd c).trans (by ring)
  rw [coordChristoffel_def, Fin.sum_univ_four]
  simp_rw [hd, hypGinv_kd]
  have hne : Real.exp (2 * z 0) ≠ 0 := (Real.exp_pos (2 * z 0)).ne'
  have hexp_inv : Real.exp (-2 * z 0) = (Real.exp (2 * z 0))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [hexp_inv]
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [ceKd4_def, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;>
    field_simp [hne] <;> ring

/-- Note 6 (`main.tex:566-569, 608-610`): on `4D` hyperbolic space
`g = dx₀² + e^{2x₀}(dx₁² + dx₂² + dx₃²)`, the unit spacelike vector field `V̂ = ∂₀`
(`g(V̂, V̂) = +1`) with closed dual `1`-form `ω̂ = dx₀` satisfies `∇_X V̂ = X - ω̂(X) V̂` (`a = 1`,
`b = -1`) and refutes both `∇_X V̂ = X + ω̂(X) V̂` and the implication `a = 1 → b = 1`. -/
theorem note567_unit_torseForming_counterexample :
    let g := coordMetric ceU4 hypG hypGinv contDiffOn_hypG
      (fun z _ ↦ isSymm_hypG z) (fun z _ ↦ mul_hypG z)
    let cov := coordLC ceU4 hypG hypGinv contDiffOn_hypG
      (fun z _ ↦ isSymm_hypG z) (fun z _ ↦ mul_hypG z)
    let V : Π x : ceU4, TangentSpace 𝓘(ℝ, Eucl 4) x := coordVec ceU4 0
    let om : SmoothForm 𝓘(ℝ, Eucl 4) ceU4 ℝ 1 :=
      coordOneForm ceU4 (fun _ i ↦ ceKd4 i 0) (fun _ ↦ contDiffOn_const)
    g.IsLeviCivitaConnection cov ∧
    (∀ x : ceU4, g x (V x) (V x) = 1) ∧
    (∀ (x : ceU4) (X : TangentSpace 𝓘(ℝ, Eucl 4) x), g x (V x) X = evalOneForm om x X) ∧
    om.IsClosed ∧
    IsTorseForming cov V (fun _ ↦ 1) (-om) ∧
    ¬ IsTorseForming cov V (fun _ ↦ 1) om ∧
    (∀ b : ℝ, (∀ (x : ceU4) (X Y : TangentSpace 𝓘(ℝ, Eucl 4) x),
        covDeriv0k cov 0 (oneFormToCovForm om) x X ![Y] =
          1 * g x X Y + b * evalOneForm om x X * evalOneForm om x Y) → b = -1) := by
  intro g cov V om
  let _ : ContMDiffCovariantDerivative cov ∞ :=
    instContMDiffCovariantDerivativeCoordLC ceU4 hypG hypGinv contDiffOn_hypG
      (fun z _ ↦ isSymm_hypG z) (fun z _ ↦ mul_hypG z)
  have hcov : g.IsLeviCivitaConnection cov :=
    isLeviCivitaConnection_coordLC ceU4 hypG hypGinv contDiffOn_hypG
      (fun z _ ↦ isSymm_hypG z) (fun z _ ↦ mul_hypG z)
  have hnorm : ∀ x : ceU4, g x (V x) (V x) = 1 := fun x ↦ by
    change g x (coordVec ceU4 0 x) (coordVec ceU4 0 x) = 1
    rw [coordMetric_apply_coordVec, hypG_kd]; simp [ceKd4_def]
  have hdual : ∀ (x : ceU4) (X : TangentSpace 𝓘(ℝ, Eucl 4) x),
      g x (V x) X = evalOneForm om x X := fun x X ↦ by
    conv_lhs => rw [← sum_coordProj_smul_coordVec ceU4 x X]
    rw [map_sum, evalOneForm_coordOneForm_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    dsimp only [V]
    rw [coordMetric_apply_coordVec, hypG_kd]
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp [ceKd4_def]
  have hclosed : om.IsClosed := by
    rw [isClosed_coordOneForm_iff]
    intro x _ i j
    rw [ceCoordDeriv_const, ceCoordDeriv_const]
  have hcov_basis (x : ceU4) (i : Fin 4) :
      cov V x (coordVec ceU4 i x) =
        coordVec ceU4 i x + evalOneForm (-om) x (coordVec ceU4 i x) • V x := by
    have hc := coordLC_coordVec ceU4 hypG hypGinv contDiffOn_hypG
      (fun z _ ↦ isSymm_hypG z) (fun z _ ↦ mul_hypG z) x i 0
    change cov V x (coordVec ceU4 i x) = _ at hc
    rw [hc]
    simp_rw [coordChristoffel_hyp_col0]
    rw [evalOneForm_neg, evalOneForm_coordOneForm]
    fin_cases i <;> simp [ceKd4_def, V]
  have htf : IsTorseForming cov V (fun _ ↦ 1) (-om) := by
    rw [isTorseForming_iff]; intro x X
    have hev (v : TangentSpace 𝓘(ℝ, Eucl 4) x) :
        evalOneForm (-om) x v = (oneFormToCovForm (-om) x).toLinearMap v := by
      rw [ContinuousLinearMap.coe_coe, oneFormToCovForm_apply, evalOneForm_def]
    let L₁ : TangentSpace 𝓘(ℝ, Eucl 4) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Eucl 4) x := cov V x
    let L₂ : TangentSpace 𝓘(ℝ, Eucl 4) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Eucl 4) x :=
      { toFun := fun u ↦ (1 : ℝ) • u + evalOneForm (-om) x u • V x
        map_add' := fun u₁ u₂ ↦ by
          rw [one_smul, one_smul, one_smul, hev, hev, hev, map_add, add_smul]; module
        map_smul' := fun c u ↦ by
          rw [RingHom.id_apply, one_smul, one_smul, hev, hev, map_smul, smul_eq_mul, smul_add,
            smul_smul] }
    have hL : L₁ = L₂ := linearMap_ext_coordVec ceU4 fun i ↦ by
      change (cov V x) (coordVec ceU4 i x) = L₂ (coordVec ceU4 i x)
      rw [hcov_basis x i]
      simp only [L₂, LinearMap.coe_mk, AddHom.coe_mk, one_smul]
    exact DFunLike.congr_fun hL X
  refine ⟨hcov, hnorm, hdual, hclosed, htf, fun hbad ↦ ?_, fun b hb ↦ ?_⟩
  · have h0 := (isTorseForming_iff cov V (fun _ ↦ 1) om).mp hbad ptCE4 (coordVec ceU4 0 ptCE4)
    have h1 := hcov_basis ptCE4 0
    rw [evalOneForm_neg, evalOneForm_coordOneForm] at h1
    rw [h1, evalOneForm_coordOneForm] at h0
    have h2 := congrArg (coordProj ceU4 0 ptCE4) h0
    simp only [V, ceKd4_def, ↓reduceIte, one_smul, neg_smul, map_add, coordProj_coordVec,
      add_neg_cancel] at h2
    norm_num at h2
  · have h0 := hb ptCE4 (coordVec ceU4 0 ptCE4) (coordVec ceU4 0 ptCE4)
    have hcov_om := covDeriv0k_metricFlat_eq g cov hcov (contMDiff_coordVec ceU4 0) om hdual
      ptCE4 (coordVec ceU4 0 ptCE4) (coordVec ceU4 0 ptCE4)
    have h1 := hcov_basis ptCE4 0
    rw [evalOneForm_neg, evalOneForm_coordOneForm] at h1
    simp only [V, ceKd4_def, ↓reduceIte, neg_smul, one_smul, add_neg_cancel] at h1
    rw [h1, map_zero, _root_.zero_apply] at hcov_om
    rw [hcov_om, hnorm ptCE4, evalOneForm_coordOneForm] at h0
    simp only [ceKd4_def, ↓reduceIte] at h0
    linarith

/-! ### 5. Non-Vacuity Witness for Corollary 4.7 -/

private theorem h2r2Metric4_pos (x : ceU4) (v : TangentSpace 𝓘(ℝ, Eucl 4) x) (hv : v ≠ 0) :
    0 < h2r2Metric4 x v v := by
  have hval : h2r2Metric4 x v v =
      (coordProj ceU4 0 x v) ^ 2 + Real.exp (2 * x.1 0) * (coordProj ceU4 1 x v) ^ 2 +
        (coordProj ceU4 2 x v) ^ 2 + (coordProj ceU4 3 x v) ^ 2 := by
    conv_lhs => rw [← sum_coordProj_smul_coordVec ceU4 x v]
    rw [Fin.sum_univ_four]
    simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply,
      smul_eq_mul, h2r2Metric4_apply_coordVec]
    norm_num
    ring
  have hnn : 0 ≤ h2r2Metric4 x v v := by
    rw [hval]
    positivity
  refine lt_of_le_of_ne hnn fun h0 ↦ hv ?_
  rw [← h0] at hval
  have he : 0 < Real.exp (2 * x.1 0) := Real.exp_pos _
  have hmul : Real.exp (2 * x.1 0) * (coordProj ceU4 1 x v) ^ 2 = 0 := by
    nlinarith [sq_nonneg (coordProj ceU4 0 x v),
      mul_nonneg he.le (sq_nonneg (coordProj ceU4 1 x v)),
      sq_nonneg (coordProj ceU4 2 x v), sq_nonneg (coordProj ceU4 3 x v)]
  have h00 : coordProj ceU4 0 x v = 0 := by
    nlinarith [sq_nonneg (coordProj ceU4 0 x v), hmul,
      sq_nonneg (coordProj ceU4 2 x v), sq_nonneg (coordProj ceU4 3 x v)]
  have h11 : coordProj ceU4 1 x v = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp hmul).resolve_left he.ne')
  have h22 : coordProj ceU4 2 x v = 0 := by
    nlinarith [sq_nonneg (coordProj ceU4 0 x v), hmul,
      sq_nonneg (coordProj ceU4 2 x v), sq_nonneg (coordProj ceU4 3 x v)]
  have h33 : coordProj ceU4 3 x v = 0 := by
    nlinarith [sq_nonneg (coordProj ceU4 0 x v), hmul,
      sq_nonneg (coordProj ceU4 2 x v), sq_nonneg (coordProj ceU4 3 x v)]
  rw [← sum_coordProj_smul_coordVec ceU4 x v, Fin.sum_univ_four, h00, h11, h22, h33]
  simp

/-- Non-vacuity witness for Corollary 4.7: on the non-flat Riemannian
manifold `(ceU4, h2r2Metric4, h2r2LC4)` (`H² × ℝ²`), `T = e^{x₂} dx₂ ⊗ dx₂` is smooth, nonzero,
has `NonParallelLocus h2r2LC4 1 T = Set.univ`, satisfies `IsTRecurrent h2r2LC4 1 T` (`α = dx₂`),
and is `T`-semisymmetric. -/
theorem nonvacuity_cor48_tRecurrent_h2r2 :
    let Tmat : Eucl 4 → Matrix (Fin 4) (Fin 4) ℝ :=
      fun z i j ↦ Real.exp (z 2) * ceKd4 i 2 * ceKd4 j 2
    let T : Π x : ceU4, CovForm 𝓘(ℝ, Eucl 4) ceU4 1 x := coordBilin ceU4 Tmat
    h2r2Metric4.IsLeviCivitaConnection h2r2LC4 ∧
    (∀ (x : ceU4) (v : TangentSpace 𝓘(ℝ, Eucl 4) x), v ≠ 0 → 0 < h2r2Metric4 x v v) ∧
    (∀ x : ceU4, paperRiemann04CovForm h2r2Metric4 h2r2LC4 x ≠ 0) ∧
    SmoothCovForm (I := 𝓘(ℝ, Eucl 4)) 1 T ∧
    (∀ x : ceU4, T x ≠ 0) ∧
    NonParallelLocus h2r2LC4 1 T = Set.univ ∧
    IsTRecurrent h2r2LC4 1 T ∧
    IsTSemisymmetric h2r2LC4 (fun x ↦ toMultilinear 𝓘(ℝ, Eucl 4) ceU4 1 (T x)) := by
  intro Tmat T
  have hcov : h2r2Metric4.IsLeviCivitaConnection h2r2LC4 :=
    note349_cyclicParallel_printed_counterexample.1
  have hR : ∀ x : ceU4, paperRiemann04CovForm h2r2Metric4 h2r2LC4 x ≠ 0 :=
    sec317_nonunique_beta_ne_gamma_example.1
  have hT_cd (a b : Fin 4) : ContDiffOn ℝ ∞ (fun z ↦ Tmat z a b) ceU4.1 :=
    ((((contDiff_ceCoord 2).exp.mul contDiff_const).mul contDiff_const)).contDiffOn
  have hT_sm : SmoothCovForm (I := 𝓘(ℝ, Eucl 4)) 1 T := smoothCovForm_coordBilin ceU4 hT_cd
  have hT_eval (x : ceU4) (a b : Fin 4) :
      evalCov 𝓘(ℝ, Eucl 4) ceU4 1 (T x) ![coordVec ceU4 a x, coordVec ceU4 b x] =
        Tmat x.1 a b :=
    evalCov_coordBilin_coordVec ceU4 Tmat x a b
  have hcov_T (x : ceU4) (h i j : Fin 4) :
      covDeriv0k h2r2LC4 1 T x (coordVec ceU4 h x) ![coordVec ceU4 i x, coordVec ceU4 j x] =
        ceKd4 h 2 * Tmat x.1 i j := by
    have hc := covDeriv0k_coordBilin ceU4 h2r2G h2r2Ginv contDiffOn_h2r2G
      (fun y _ ↦ isSymm_h2r2G y) (fun y _ ↦ mul_h2r2G y) hT_cd x h i j
    rw [← h2r2LC4_def] at hc
    change covDeriv0k h2r2LC4 1 T x (coordVec ceU4 h x)
      ![coordVec ceU4 i x, coordVec ceU4 j x] = _ at hc
    rw [hc]
    have hd : coordDeriv (fun z ↦ Tmat z i j) h x.1 =
        Real.exp (x.1 2) * ceKd4 i 2 * ceKd4 j 2 * ceKd4 h 2 :=
      (ceCoordDeriv_comp_proj (k := 2) (h := fun s ↦ Real.exp s * ceKd4 i 2 * ceKd4 j 2)
        rfl (((Real.hasDerivAt_exp (x.1 2)).mul_const _).mul_const _) h).trans (by ring)
    rw [hd]; simp_rw [Fin.sum_univ_four, coordChristoffel_h2r2, Tmat]
    simp only [ceKd4_def, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    ring
  let α : SmoothForm 𝓘(ℝ, Eucl 4) ceU4 ℝ 1 :=
    coordOneForm ceU4 (fun _ i ↦ ceKd4 i 2) (fun _ ↦ contDiffOn_const)
  have hrecAt (x : ceU4) : IsTRecurrentAt h2r2LC4 1 T α x := by
    rw [isTRecurrentAt_iff]
    refine isWeaklyTSymmetricIIIAt_of_coordVec h2r2LC4 T α 0 x fun h i j ↦ ?_
    rw [hcov_T, evalOneForm_coordOneForm, evalOneForm_zero, evalOneForm_zero,
      hT_eval, hT_eval, hT_eval]
    ring
  have hrec : IsTRecurrent h2r2LC4 1 T := (isTRecurrent_iff h2r2LC4 1 T).mpr ⟨α, fun x _ ↦ hrecAt x⟩
  have hnp : NonParallelLocus h2r2LC4 1 T = Set.univ := by
    ext x; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    rw [mem_nonParallelLocus_iff]
    refine ⟨coordVec ceU4 2 x, ![coordVec ceU4 2 x, coordVec ceU4 2 x], ?_⟩
    rw [hcov_T]
    simp only [Tmat, ceKd4_def, ↓reduceIte, mul_one, one_mul]
    exact (Real.exp_pos _).ne'
  refine ⟨hcov, h2r2Metric4_pos, hR, hT_sm, fun x h0 ↦ ?_, hnp, hrec,
    isTSemisymmetric_of_isTRecurrent h2r2Metric4 h2r2Metric4_pos h2r2LC4 hcov hT_sm hrec⟩
  have h1 := congrArg (fun M ↦ evalCov 𝓘(ℝ, Eucl 4) ceU4 1 M
    ![coordVec ceU4 2 x, coordVec ceU4 2 x]) h0
  rw [hT_eval, evalCov_zero_tensor] at h1
  simp only [Tmat, ceKd4_def, ↓reduceIte, mul_one] at h1
  exact (Real.exp_pos _).ne' h1

end Papers.arxiv_1405_2181
