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

public import Papers.arxiv_1405_2181.Example55Identities
public import Papers.arxiv_1405_2181.MasterIdentity

/-!
# Example 5.5 Projective/Concircular/Conharmonic Actions & Non-Roter (`arXiv:1405.2181v1`)

Formalizes the remaining properties of Example 5.5 (`main.tex`,
lines 804 and 809–819) under standard Lean axioms:

- `P · S = -(κ/4) Q(g, S)`, `K · R = -(3κ/10) Q(g, R)`, `conh(R) · S = -(κ/12) Q(g, S)`.
- General `5`-parameter curvature identity (`main.tex` lines 813–817).
- `DeszczLocus g R = Set.univ`, `IsDeszczPseudosymmetricWith` (`L_R = -κ/4`), and
  `IsDeszczPseudosymmetric`.
- Linear independence of `P · R` and `conh(R) · R` from `Q(g, R)` everywhere on `U`.
- Failure of both `IsRoterType` and `IsGenRoterType` on nonempty `U`.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter LinearMap Manifold Set TopologicalSpace
open LinearMap (BilinForm)
open LinearMap.BilinForm (kulkarniNomizu kulkarniNomizu_apply wedgeEndo wedgeEndo_apply
  wedgeEndoBilin wedgeEndoBilin_apply)
open TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_1405_2181

/-! ### 1. Algebraic Helpers and `P · S`, `K · R`, `conh(R) · S`, and `5`-Parameter Identity -/

private theorem bilinToML_zero {V : Type*} [AddCommGroup V] [Module ℝ V] :
    bilinToML (0 : BilinForm ℝ V) = 0 := by ext; simp

@[simp] private theorem bilinToML_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (c : ℝ) (B : BilinForm ℝ V) : bilinToML (c • B) = c • bilinToML B := by ext w; simp

private theorem endoActML_bilinToML {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : V →ₗ[ℝ] V) (B : BilinForm ℝ V) :
    endoActML A (bilinToML B) = bilinToML (endoDeriv02 A B) := by
  ext w
  simp only [endoActML_apply, Fin.sum_univ_two, bilinToML_apply, endoDeriv02_apply,
    Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  ring

private theorem tachibanaML_bilinToML_self {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : BilinForm ℝ V} (hB : B.IsSymm) (X Y : V) :
    tachibanaML B (bilinToML B) X Y = 0 := by
  rw [tachibanaML_def, endoActML_bilinToML, ← LinearMap.BilinForm.tachibana02_def,
    LinearMap.BilinForm.tachibana02_self_right hB X Y, bilinToML_zero]

private theorem projective13_eq_sub_wedge (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U) :
    projective13 (lc55 U ρ hρ) x =
      paperRiemann (lc55 U ρ hρ) x - (1 / 4 : ℝ) • (paperRicci (lc55 U ρ hρ) x).wedgeEndoBilin := by
  ext u v w
  simp only [projective13_apply, LinearMap.sub_apply, LinearMap.smul_apply, wedgeEndoBilin_apply]
  norm_num

/-- `P · S = -(κ/4) Q(g, S)` (`main.tex` line 809). -/
theorem curvatureActML_projective_ricci_55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U)
    (X Y : TangentSpace 𝓘(ℝ, Eucl 5) x) :
    curvatureActML (projective13 (lc55 U ρ hρ) x)
        (bilinToML (paperRicci (lc55 U ρ hρ) x)) X Y =
      -(paperScalar (metric55 U ρ hρ) (lc55 U ρ hρ) x / 4) •
        tachibanaML (metric55 U ρ hρ x).toBilinForm
          (bilinToML (paperRicci (lc55 U ρ hρ) x)) X Y := by
  rw [projective13_eq_sub_wedge U hρ x, curvatureActML_sub_left, curvatureActML_smul_left,
    curvatureActML_riemann_ricci_55 U hρ, curvatureActML_def, wedgeEndoBilin_apply,
    ← tachibanaML_def, tachibanaML_bilinToML_self (isSymm_paperRicci (metric55 U ρ hρ)
      (lc55 U ρ hρ) (isLeviCivita_lc55 U ρ hρ) x) X Y, smul_zero, sub_zero]

/-- `K · R = -(3κ/10) Q(g, R)` (`main.tex` line 810). -/
theorem curvatureActML_concircular_riemann_55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U)
    (X Y : TangentSpace 𝓘(ℝ, Eucl 5) x) :
    curvatureActML (concircular13 (metric55 U ρ hρ) (lc55 U ρ hρ) x)
        (paperRiemann04 (metric55 U ρ hρ) (lc55 U ρ hρ) x) X Y =
      -(3 * paperScalar (metric55 U ρ hρ) (lc55 U ρ hρ) x / 10) •
        tachibanaML (metric55 U ρ hρ x).toBilinForm
          (paperRiemann04 (metric55 U ρ hρ) (lc55 U ρ hρ) x) X Y := by
  rw [concircular13_def, finrank_euclideanSpace_fin]; norm_num only
  rw [curvatureActML_sub_left, curvatureActML_smul_left, curvatureActML_riemann_riemann_55 U hρ,
    curvatureActML_def, wedgeEndoBilin_apply, ← tachibanaML_def]
  ext w; simp only [_root_.sub_apply, _root_.smul_apply, smul_eq_mul]; ring

private theorem paperRicci_paperRicciOp_eq (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U)
    (u v : TangentSpace 𝓘(ℝ, Eucl 5) x) :
    paperRicci (lc55 U ρ hρ) x (paperRicciOp (metric55 U ρ hρ) (lc55 U ρ hρ) x u) v =
      -(ρ ^ 2 / 2 : ℝ) * paperRicci (lc55 U ρ hρ) x u v +
        (ρ ^ 4 / 2 : ℝ) * metric55 U ρ hρ x u v := by
  have heq : paperRicciSq (metric55 U ρ hρ) (lc55 U ρ hρ) x =
      -(ρ ^ 2 / 2 : ℝ) • paperRicci (lc55 U ρ hρ) x +
        (ρ ^ 4 / 2 : ℝ) • (metric55 U ρ hρ x).toBilinForm := by
    refine bilinForm_ext_f55 U hρ fun a b ↦ ?_
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      ContinuousLinearMap.toBilinForm_apply, paperRicciSq_f55 U hρ, paperRicci_f55 U hρ,
      ricci55_apply, metric55_apply_f55 U hρ]
    fin_cases a <;> fin_cases b <;> norm_num <;> ring
  have h := congrArg (fun B : BilinForm ℝ _ ↦ B u v) heq
  simpa only [paperRicciSq_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.toBilinForm_apply] using h

private theorem conharmonic13_eq_sub_wedge (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U)
    (X Y : TangentSpace 𝓘(ℝ, Eucl 5) x) :
    conharmonic13 (metric55 U ρ hρ) (lc55 U ρ hρ) x X Y =
      paperRiemann (lc55 U ρ hρ) x X Y -
        (1 / 3 : ℝ) • ((paperRicci (lc55 U ρ hρ) x).wedgeEndo X Y +
          paperRicciOp (metric55 U ρ hρ) (lc55 U ρ hρ) x ∘ₗ
            (metric55 U ρ hρ x).toBilinForm.wedgeEndo X Y) := by
  rw [conharmonic13_def, finrank_euclideanSpace_fin]; norm_num only
  ext z; simp [LinearMap.compr₂_apply, LinearMap.llcomp_apply]

/-- `conh(R) · S = -(κ/12) Q(g, S)` (`main.tex` line 811). -/
theorem curvatureActML_conharmonic_ricci_55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U)
    (X Y : TangentSpace 𝓘(ℝ, Eucl 5) x) :
    curvatureActML (conharmonic13 (metric55 U ρ hρ) (lc55 U ρ hρ) x)
        (bilinToML (paperRicci (lc55 U ρ hρ) x)) X Y =
      -(paperScalar (metric55 U ρ hρ) (lc55 U ρ hρ) x / 12) •
        tachibanaML (metric55 U ρ hρ x).toBilinForm
          (bilinToML (paperRicci (lc55 U ρ hρ) x)) X Y := by
  have hSsym := isSymm_paperRicci (metric55 U ρ hρ) (lc55 U ρ hρ) (isLeviCivita_lc55 U ρ hρ) x
  have hcomp : endoDeriv02 (paperRicciOp (metric55 U ρ hρ) (lc55 U ρ hρ) x ∘ₗ
        (metric55 U ρ hρ x).toBilinForm.wedgeEndo X Y) (paperRicci (lc55 U ρ hρ) x) =
      -(ρ ^ 2 / 2 : ℝ) • (metric55 U ρ hρ x).toBilinForm.tachibana02
        (paperRicci (lc55 U ρ hρ) x) X Y := by
    ext u v
    simp only [endoDeriv02_apply, LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.BilinForm.tachibana02_def]
    rw [hSsym.eq u (paperRicciOp (metric55 U ρ hρ) (lc55 U ρ hρ) x
      ((metric55 U ρ hρ x).toBilinForm.wedgeEndo X Y v))]
    simp only [paperRicci_paperRicciOp_eq U hρ x]
    have hg0 := (⟨fun a b ↦ (metric55 U ρ hρ).apply_comm x a b⟩ :
      (metric55 U ρ hρ x).toBilinForm.IsSymm).wedgeEndo_skew X Y u v
    simp only [ContinuousLinearMap.toBilinForm_apply] at hg0
    rw [(metric55 U ρ hρ).apply_comm x u _] at hg0
    rw [hSsym.eq ((metric55 U ρ hρ x).toBilinForm.wedgeEndo X Y v) u]
    linear_combination -(ρ ^ 4 / 2 : ℝ) * hg0
  rw [curvatureActML_def, conharmonic13_eq_sub_wedge U hρ x X Y, endoActML_sub_left,
    endoActML_smul_left, endoActML_add_left, ← curvatureActML_def,
    curvatureActML_riemann_ricci_55 U hρ x X Y, ← tachibanaML_def,
    tachibanaML_bilinToML_self hSsym X Y, zero_add, endoActML_bilinToML, hcomp, bilinToML_smul,
    LinearMap.BilinForm.tachibana02_def, ← endoActML_bilinToML, ← tachibanaML_def,
    paperScalar_55 U hρ]
  ext w; simp only [_root_.sub_apply, _root_.smul_apply, smul_eq_mul]; ring

/-- General `5`-parameter curvature identity (`main.tex` lines 813–817). -/
theorem curvature_five_param_identity_55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U)
    (α₁ α₂ α₃ α₄ β : ℝ) (X Y : TangentSpace 𝓘(ℝ, Eucl 5) x) :
    let κ := paperScalar (metric55 U ρ hρ) (lc55 U ρ hρ) x
    let gB := (metric55 U ρ hρ x).toBilinForm
    let S := paperRicci (lc55 U ρ hρ) x
    let R := paperRiemann (lc55 U ρ hρ) x
    let R04 := paperRiemann04 (metric55 U ρ hρ) (lc55 U ρ hρ) x
    let C := weyl13 (metric55 U ρ hρ) (lc55 U ρ hρ) x
    let C04 := weyl04 (metric55 U ρ hρ) (lc55 U ρ hρ) x
    (α₂ - 4 * α₁ / κ) • curvatureActML R R04 X Y +
      (3 * α₂ + 4 * α₄ - 4 * α₃ / κ) • curvatureActML R C04 X Y -
      (β + 3 * α₂ + 3 * α₄) • curvatureActML C R04 X Y + β • curvatureActML C C04 X Y =
    α₁ • tachibanaML gB R04 X Y + α₂ • tachibanaML S R04 X Y +
      α₃ • tachibanaML gB C04 X Y + α₄ • tachibanaML S C04 X Y := by
  have h1 := curvatureActML_riemann_riemann_55 U hρ x X Y
  have h2 := curvatureActML_riemann_weyl_55 U hρ x X Y
  have h3 := curvatureActML_weyl_weyl_55 U hρ x X Y
  have h4 := curvatureActML_weyl_riemann_55 U hρ x X Y
  have h5 := curvatureActML_riemann_weyl_sub_55 U hρ x X Y
  have hκ : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ
  ext w
  have e1 := DFunLike.congr_fun h1 w; have e2 := DFunLike.congr_fun h2 w
  have e3 := DFunLike.congr_fun h3 w; have e4 := DFunLike.congr_fun h4 w
  have e5 := DFunLike.congr_fun h5 w
  simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, smul_eq_mul,
    paperScalar_55 U hρ] at e1 e2 e3 e4 e5 ⊢
  rw [e1, e2, e3, e4]
  have eQ : tachibanaML (paperRicci (lc55 U ρ hρ) x) (weyl04 (metric55 U ρ hρ) (lc55 U ρ hρ) x)
        X Y w =
      tachibanaML (paperRicci (lc55 U ρ hρ) x)
        (paperRiemann04 (metric55 U ρ hρ) (lc55 U ρ hρ) x) X Y w + (ρ ^ 2 / 4) *
        (tachibanaML (metric55 U ρ hρ x).toBilinForm
            (paperRiemann04 (metric55 U ρ hρ) (lc55 U ρ hρ) x) X Y w -
          tachibanaML (metric55 U ρ hρ x).toBilinForm
            (weyl04 (metric55 U ρ hρ) (lc55 U ρ hρ) x) X Y w) := by linarith
  rw [eQ]; field_simp [hκ]; ring

/-! ### 2. Deszcz Pseudosymmetry, `P · R` / `conh(R) · R` Independence, and Non-Roter Type -/

private theorem endoActML_wedge_f55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U)
    (E : TangentSpace 𝓘(ℝ, Eucl 5) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Eucl 5) x)
    (p q : Fin 5) (cp cq : ℝ) (hE : ∀ r, E (f55 U ρ r x) =
      (if q = r then cq else 0) • f55 U ρ p x - (if p = r then cp else 0) • f55 U ρ q x)
    (a b c d : Fin 5) :
    endoActML E (paperRiemann04 (metric55 U ρ hρ) (lc55 U ρ hρ) x)
        ![f55 U ρ a x, f55 U ρ b x, f55 U ρ c x, f55 U ρ d x] =
      -((if q = a then cq else 0) * riemann55 ρ p b c d -
        (if p = a then cp else 0) * riemann55 ρ q b c d +
        (if q = b then cq else 0) * riemann55 ρ a p c d -
        (if p = b then cp else 0) * riemann55 ρ a q c d +
        (if q = c then cq else 0) * riemann55 ρ a b p d -
        (if p = c then cp else 0) * riemann55 ρ a b q d +
        (if q = d then cq else 0) * riemann55 ρ a b c p -
        (if p = d then cp else 0) * riemann55 ρ a b c q) := by
  have hu0 (z : TangentSpace 𝓘(ℝ, Eucl 5) x) :
      Function.update ![f55 U ρ a x, f55 U ρ b x, f55 U ρ c x, f55 U ρ d x] 0 z =
        ![z, f55 U ρ b x, f55 U ρ c x, f55 U ρ d x] := by ext t; fin_cases t <;> rfl
  have hu1 (z : TangentSpace 𝓘(ℝ, Eucl 5) x) :
      Function.update ![f55 U ρ a x, f55 U ρ b x, f55 U ρ c x, f55 U ρ d x] 1 z =
        ![f55 U ρ a x, z, f55 U ρ c x, f55 U ρ d x] := by ext t; fin_cases t <;> rfl
  have hu2 (z : TangentSpace 𝓘(ℝ, Eucl 5) x) :
      Function.update ![f55 U ρ a x, f55 U ρ b x, f55 U ρ c x, f55 U ρ d x] 2 z =
        ![f55 U ρ a x, f55 U ρ b x, z, f55 U ρ d x] := by ext t; fin_cases t <;> rfl
  have hu3 (z : TangentSpace 𝓘(ℝ, Eucl 5) x) :
      Function.update ![f55 U ρ a x, f55 U ρ b x, f55 U ρ c x, f55 U ρ d x] 3 z =
        ![f55 U ρ a x, f55 U ρ b x, f55 U ρ c x, z] := by ext t; fin_cases t <;> rfl
  rw [endoActML_apply, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hE,
    MultilinearMap.map_update_sub, MultilinearMap.map_update_smul, RingHom.id_apply, smul_eq_mul]
  simp only [hu0, hu1, hu2, hu3, paperRiemann04_f55 U hρ]
  ring

private theorem eval_w12_vals (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U) :
    tachibanaML (metric55 U ρ hρ x).toBilinForm
        (paperRiemann04 (metric55 U ρ hρ) (lc55 U ρ hρ) x) (f55 U ρ 0 x) (f55 U ρ 1 x)
        ![f55 U ρ 0 x, f55 U ρ 3 x, f55 U ρ 0 x, f55 U ρ 4 x] = 3 * ρ ^ 2 / 4 ∧
    tachibanaML (metric55 U ρ hρ x).toBilinForm
        (paperRiemann04 (metric55 U ρ hρ) (lc55 U ρ hρ) x) (f55 U ρ 0 x) (f55 U ρ 2 x)
        ![f55 U ρ 0 x, f55 U ρ 3 x, f55 U ρ 2 x, f55 U ρ 3 x] = ρ ^ 2 ∧
    tachibanaML (paperRicci (lc55 U ρ hρ) x)
        (paperRiemann04 (metric55 U ρ hρ) (lc55 U ρ hρ) x) (f55 U ρ 0 x) (f55 U ρ 1 x)
        ![f55 U ρ 0 x, f55 U ρ 3 x, f55 U ρ 0 x, f55 U ρ 4 x] = 3 * ρ ^ 4 / 8 ∧
    tachibanaML (paperRicci (lc55 U ρ hρ) x)
        (paperRiemann04 (metric55 U ρ hρ) (lc55 U ρ hρ) x) (f55 U ρ 0 x) (f55 U ρ 2 x)
        ![f55 U ρ 0 x, f55 U ρ 3 x, f55 U ρ 2 x, f55 U ρ 3 x] = -(5 * ρ ^ 4 / 8) ∧
    endoActML (paperRicciOp (metric55 U ρ hρ) (lc55 U ρ hρ) x ∘ₗ
        (metric55 U ρ hρ x).toBilinForm.wedgeEndo (f55 U ρ 0 x) (f55 U ρ 1 x))
        (paperRiemann04 (metric55 U ρ hρ) (lc55 U ρ hρ) x)
        ![f55 U ρ 0 x, f55 U ρ 3 x, f55 U ρ 0 x, f55 U ρ 4 x] = 3 * ρ ^ 4 / 8 ∧
    endoActML (paperRicciOp (metric55 U ρ hρ) (lc55 U ρ hρ) x ∘ₗ
        (metric55 U ρ hρ x).toBilinForm.wedgeEndo (f55 U ρ 0 x) (f55 U ρ 2 x))
        (paperRiemann04 (metric55 U ρ hρ) (lc55 U ρ hρ) x)
        ![f55 U ρ 0 x, f55 U ρ 3 x, f55 U ρ 2 x, f55 U ρ 3 x] = ρ ^ 4 / 8 := by
  have hg (p q r : Fin 5) :
      (metric55 U ρ hρ x).toBilinForm.wedgeEndo (f55 U ρ p x) (f55 U ρ q x) (f55 U ρ r x) =
        (if q = r then (1 : ℝ) else 0) • f55 U ρ p x -
          (if p = r then (1 : ℝ) else 0) • f55 U ρ q x := by
    simp [wedgeEndo_apply, metric55_apply_f55 U hρ]
  have hS (p q r : Fin 5) :
      (paperRicci (lc55 U ρ hρ) x).wedgeEndo (f55 U ρ p x) (f55 U ρ q x) (f55 U ρ r x) =
        (if q = r then (if q = 2 then -(ρ ^ 2) else ρ ^ 2 / 2) else 0) • f55 U ρ p x -
          (if p = r then (if p = 2 then -(ρ ^ 2) else ρ ^ 2 / 2) else 0) • f55 U ρ q x := by
    simp [wedgeEndo_apply, paperRicci_f55 U hρ, ricci55_apply]
  have hSG (p q r : Fin 5) :
      (paperRicciOp (metric55 U ρ hρ) (lc55 U ρ hρ) x ∘ₗ
          (metric55 U ρ hρ x).toBilinForm.wedgeEndo (f55 U ρ p x) (f55 U ρ q x)) (f55 U ρ r x) =
        (if q = r then (if p = 2 then -(ρ ^ 2) else ρ ^ 2 / 2) else 0) • f55 U ρ p x -
          (if p = r then (if q = 2 then -(ρ ^ 2) else ρ ^ 2 / 2) else 0) • f55 U ρ q x := by
    simp only [LinearMap.comp_apply, hg, map_sub, map_smul, paperRicciOp_f55 U hρ, smul_smul]
    split_ifs <;> simp
  have hr1 : riemann55 ρ 1 3 0 4 = ρ ^ 2 / 4 := by
    simp [riemann55_apply, weyl55_apply, ricci55_apply]
  have hr2 : riemann55 ρ 0 3 1 4 = ρ ^ 2 / 2 := by
    simp [riemann55_apply, weyl55_apply, ricci55_apply]; ring
  have hr3 : riemann55 ρ 2 3 2 3 = ρ ^ 2 / 4 := by
    simp [riemann55_apply, weyl55_apply, ricci55_apply]; ring
  have hr4 : riemann55 ρ 0 3 0 3 = -(3 * ρ ^ 2 / 4) := by
    simp [riemann55_apply, weyl55_apply, ricci55_apply]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tachibanaML_def, endoActML_wedge_f55 U hρ x _ 0 1 1 1 (hg 0 1)]
    simp [hr1, hr2]; ring
  · rw [tachibanaML_def, endoActML_wedge_f55 U hρ x _ 0 2 1 1 (hg 0 2)]
    simp [hr3, hr4]; ring
  · rw [tachibanaML_def, endoActML_wedge_f55 U hρ x _ 0 1 (ρ ^ 2 / 2) (ρ ^ 2 / 2) (hS 0 1)]
    simp [hr1, hr2]; ring
  · rw [tachibanaML_def, endoActML_wedge_f55 U hρ x _ 0 2 (ρ ^ 2 / 2) (-(ρ ^ 2)) (hS 0 2)]
    simp [hr3, hr4]; ring
  · rw [endoActML_wedge_f55 U hρ x _ 0 1 (ρ ^ 2 / 2) (ρ ^ 2 / 2) (hSG 0 1)]
    simp [hr1, hr2]; ring
  · rw [endoActML_wedge_f55 U hρ x _ 0 2 (-(ρ ^ 2)) (ρ ^ 2 / 2) (hSG 0 2)]
    simp [hr3, hr4]; ring

/-- On Example 5.5, `DeszczLocus g R = Set.univ`. -/
theorem deszczLocus_55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) :
    DeszczLocus (metric55 U ρ hρ) (paperRiemann04 (metric55 U ρ hρ) (lc55 U ρ hρ)) = Set.univ := by
  ext x; simp only [mem_deszczLocus_iff, Set.mem_univ, iff_true]
  refine ⟨f55 U ρ 0 x, f55 U ρ 2 x, fun hz ↦ ?_⟩
  have hev := DFunLike.congr_fun hz ![f55 U ρ 0 x, f55 U ρ 3 x, f55 U ρ 2 x, f55 U ρ 3 x]
  rw [(eval_w12_vals U hρ x).2.1, _root_.zero_apply] at hev
  exact hρ (sq_eq_zero_iff.mp hev)

/-- Example 5.5 is Deszcz `R`-pseudosymmetric with `L_R = -κ / 4`. -/
theorem isDeszczPseudosymmetricWith_55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) :
    IsDeszczPseudosymmetricWith (metric55 U ρ hρ) (lc55 U ρ hρ)
      (paperRiemann04 (metric55 U ρ hρ) (lc55 U ρ hρ))
      (fun x ↦ -(paperScalar (metric55 U ρ hρ) (lc55 U ρ hρ) x / 4)) :=
  (isDeszczPseudosymmetricWith_iff _ _ _ _).mpr fun x _ X Y ↦
    curvatureActML_riemann_riemann_55 U hρ x X Y

/-- Example 5.5 is Deszcz pseudosymmetric (`main.tex` line 804). -/
theorem isDeszczPseudosymmetric_55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) :
    IsDeszczPseudosymmetric (metric55 U ρ hρ) (lc55 U ρ hρ)
      (paperRiemann04 (metric55 U ρ hρ) (lc55 U ρ hρ)) :=
  (isDeszczPseudosymmetric_iff _ _ _).mpr
    ⟨_, (isDeszczPseudosymmetricWith_iff _ _ _ _).mp (isDeszczPseudosymmetricWith_55 U hρ)⟩

private theorem not_linearlyDependentPair_of_det {V : Type*} [AddCommGroup V] [Module ℝ V]
    {k : ℕ} {A B : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ}
    (w₁ w₂ : Fin k → V) (hdet : A w₁ * B w₂ - A w₂ * B w₁ ≠ 0) : ¬ LinearlyDependentPair A B := by
  rw [linearlyDependentPair_iff]; rintro ⟨c₁, c₂, hne, hlin⟩
  have h1 := congrArg (fun M : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ ↦ M w₁) hlin
  have h2 := congrArg (fun M : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ ↦ M w₂) hlin
  simp only [_root_.add_apply, _root_.smul_apply, _root_.zero_apply, smul_eq_mul] at h1 h2
  have hc1 : c₁ * (A w₁ * B w₂ - A w₂ * B w₁) = 0 := by linear_combination B w₂ * h1 - B w₁ * h2
  have hc2 : c₂ * (A w₁ * B w₂ - A w₂ * B w₁) = 0 := by linear_combination A w₁ * h2 - A w₂ * h1
  rcases hne with h | h
  · exact h ((mul_eq_zero.mp hc1).resolve_right hdet)
  · exact h ((mul_eq_zero.mp hc2).resolve_right hdet)

/-- `P · R` and `Q(g, R)` are linearly independent everywhere (`main.tex` line 809). -/
theorem projective_riemann_linearlyIndependent_55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0)
    (x : U) :
    ¬ LinearlyDependentPair
      (curvatureActTensor (projective13 (lc55 U ρ hρ) x)
        (paperRiemann04 (metric55 U ρ hρ) (lc55 U ρ hρ) x))
      (tachibanaTensor (metric55 U ρ hρ x).toBilinForm
        (paperRiemann04 (metric55 U ρ hρ) (lc55 U ρ hρ) x)) := by
  let w₁ := ![f55 U ρ 0 x, f55 U ρ 3 x, f55 U ρ 0 x, f55 U ρ 4 x]
  let w₂ := ![f55 U ρ 0 x, f55 U ρ 3 x, f55 U ρ 2 x, f55 U ρ 3 x]
  refine not_linearlyDependentPair_of_det
    (Fin.append w₁ ![f55 U ρ 0 x, f55 U ρ 1 x]) (Fin.append w₂ ![f55 U ρ 0 x, f55 U ρ 2 x]) ?_
  have hPact (X Y : TangentSpace 𝓘(ℝ, Eucl 5) x) :
      curvatureActML (projective13 (lc55 U ρ hρ) x)
          (paperRiemann04 (metric55 U ρ hρ) (lc55 U ρ hρ) x) X Y =
        -(ρ ^ 2 / 4 : ℝ) • tachibanaML (metric55 U ρ hρ x).toBilinForm
            (paperRiemann04 (metric55 U ρ hρ) (lc55 U ρ hρ) x) X Y -
          (1 / 4 : ℝ) • tachibanaML (paperRicci (lc55 U ρ hρ) x)
            (paperRiemann04 (metric55 U ρ hρ) (lc55 U ρ hρ) x) X Y := by
    rw [projective13_eq_sub_wedge U hρ x, curvatureActML_sub_left, curvatureActML_smul_left,
      curvatureActML_riemann_riemann_55 U hρ x X Y, paperScalar_55 U hρ,
      curvatureActML_def, wedgeEndoBilin_apply, ← tachibanaML_def]
  rcases fin_append_eval w₁ (f55 U ρ 0 x) (f55 U ρ 1 x) with ⟨e1, e2, e3⟩
  rcases fin_append_eval w₂ (f55 U ρ 0 x) (f55 U ρ 2 x) with ⟨f1, f2, f3⟩
  have hv := eval_w12_vals U hρ x
  simp only [curvatureActTensor_apply, tachibanaTensor_apply, e1, e2, e3, f1, f2, f3, hPact,
    _root_.sub_apply, _root_.smul_apply, smul_eq_mul]
  dsimp only [w₁, w₂]; rw [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1]
  have hval : (-(ρ ^ 2 / 4) * (3 * ρ ^ 2 / 4) - 1 / 4 * (3 * ρ ^ 4 / 8)) * ρ ^ 2 -
      (-(ρ ^ 2 / 4) * ρ ^ 2 - 1 / 4 * -(5 * ρ ^ 4 / 8)) * (3 * ρ ^ 2 / 4) =
      -(27 * ρ ^ 6 / 128) := by ring
  rw [hval]; exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 6 hρ))
    (by norm_num))

/-- `conh(R) · R` and `Q(g, R)` are linearly independent everywhere (`main.tex` line 811). -/
theorem conharmonic_riemann_linearlyIndependent_55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0)
    (x : U) :
    ¬ LinearlyDependentPair
      (curvatureActTensor (conharmonic13 (metric55 U ρ hρ) (lc55 U ρ hρ) x)
        (paperRiemann04 (metric55 U ρ hρ) (lc55 U ρ hρ) x))
      (tachibanaTensor (metric55 U ρ hρ x).toBilinForm
        (paperRiemann04 (metric55 U ρ hρ) (lc55 U ρ hρ) x)) := by
  let w₁ := ![f55 U ρ 0 x, f55 U ρ 3 x, f55 U ρ 0 x, f55 U ρ 4 x]
  let w₂ := ![f55 U ρ 0 x, f55 U ρ 3 x, f55 U ρ 2 x, f55 U ρ 3 x]
  refine not_linearlyDependentPair_of_det
    (Fin.append w₁ ![f55 U ρ 0 x, f55 U ρ 1 x]) (Fin.append w₂ ![f55 U ρ 0 x, f55 U ρ 2 x]) ?_
  have hCact (X Y : TangentSpace 𝓘(ℝ, Eucl 5) x) :
      curvatureActML (conharmonic13 (metric55 U ρ hρ) (lc55 U ρ hρ) x)
          (paperRiemann04 (metric55 U ρ hρ) (lc55 U ρ hρ) x) X Y =
        -(ρ ^ 2 / 4 : ℝ) • tachibanaML (metric55 U ρ hρ x).toBilinForm
            (paperRiemann04 (metric55 U ρ hρ) (lc55 U ρ hρ) x) X Y -
          (1 / 3 : ℝ) •
            (tachibanaML (paperRicci (lc55 U ρ hρ) x)
                (paperRiemann04 (metric55 U ρ hρ) (lc55 U ρ hρ) x) X Y +
              endoActML (paperRicciOp (metric55 U ρ hρ) (lc55 U ρ hρ) x ∘ₗ
                  (metric55 U ρ hρ x).toBilinForm.wedgeEndo X Y)
                (paperRiemann04 (metric55 U ρ hρ) (lc55 U ρ hρ) x)) := by
    rw [curvatureActML_def, conharmonic13_eq_sub_wedge U hρ x X Y, endoActML_sub_left,
      endoActML_smul_left, endoActML_add_left, ← curvatureActML_def,
      curvatureActML_riemann_riemann_55 U hρ x X Y, paperScalar_55 U hρ, ← tachibanaML_def]
  rcases fin_append_eval w₁ (f55 U ρ 0 x) (f55 U ρ 1 x) with ⟨e1, e2, e3⟩
  rcases fin_append_eval w₂ (f55 U ρ 0 x) (f55 U ρ 2 x) with ⟨f1, f2, f3⟩
  have hv := eval_w12_vals U hρ x
  simp only [curvatureActTensor_apply, tachibanaTensor_apply, e1, e2, e3, f1, f2, f3, hCact,
    _root_.sub_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  dsimp only [w₁, w₂]; rw [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2]
  have hval : (-(ρ ^ 2 / 4) * (3 * ρ ^ 2 / 4) - 1 / 3 * (3 * ρ ^ 4 / 8 + 3 * ρ ^ 4 / 8)) * ρ ^ 2 -
      (-(ρ ^ 2 / 4) * ρ ^ 2 - 1 / 3 * (-(5 * ρ ^ 4 / 8) + ρ ^ 4 / 8)) * (3 * ρ ^ 2 / 4) =
      -(3 * ρ ^ 6 / 8) := by ring
  rw [hval]; exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 6 hρ))
    (by norm_num))

private theorem kulkarniNomizu_diag_0314_eq_zero (U : Opens (Eucl 5)) {ρ : ℝ} (x : U)
    (A B : BilinForm ℝ (TangentSpace 𝓘(ℝ, Eucl 5) x))
    (hA : ∀ a b : Fin 5, a ≠ b → A (f55 U ρ a x) (f55 U ρ b x) = 0)
    (hB : ∀ a b : Fin 5, a ≠ b → B (f55 U ρ a x) (f55 U ρ b x) = 0) :
    kulkarniNomizu A B (f55 U ρ 0 x) (f55 U ρ 3 x) (f55 U ρ 1 x) (f55 U ρ 4 x) = 0 := by
  simp only [kulkarniNomizu_apply, hA 0 4 (by decide), hB 3 1 (by decide), hA 3 1 (by decide),
    hB 0 4 (by decide), hA 0 1 (by decide), hB 3 4 (by decide), hA 3 4 (by decide),
    hB 0 1 (by decide)]
  ring

private theorem frame_diag_off (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U)
    (a b : Fin 5) (hab : a ≠ b) :
    (metric55 U ρ hρ x).toBilinForm (f55 U ρ a x) (f55 U ρ b x) = 0 ∧
      paperRicci (lc55 U ρ hρ) x (f55 U ρ a x) (f55 U ρ b x) = 0 ∧
      paperRicciSq (metric55 U ρ hρ) (lc55 U ρ hρ) x (f55 U ρ a x) (f55 U ρ b x) = 0 := by
  simp [metric55_apply_f55 U hρ, paperRicci_f55 U hρ, ricci55_apply, paperRicciSq_f55 U hρ, hab]

/-- When `U` is nonempty, Example 5.5 is not a Roter type manifold (`main.tex` line 819). -/
theorem not_isRoterType_55 (U : Opens (Eucl 5)) (hU : U.1.Nonempty) {ρ : ℝ} (hρ : ρ ≠ 0) :
    ¬ IsRoterType (metric55 U ρ hρ) (lc55 U ρ hρ) := by
  rw [isRoterType_iff]; rintro ⟨N₁, N₂, N₃, -, -, -, hR⟩
  rcases hU with ⟨x₀, hx₀⟩; let x : U := ⟨x₀, hx₀⟩
  have h := hR x ![f55 U ρ 0 x, f55 U ρ 3 x, f55 U ρ 1 x, f55 U ρ 4 x]
  have hg (a b : Fin 5) (hab : a ≠ b) := (frame_diag_off U hρ x a b hab).1
  have hS (a b : Fin 5) (hab : a ≠ b) := (frame_diag_off U hρ x a b hab).2.1
  simp only [paperRiemann04_f55 U hρ, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    kulkarniNomizu_diag_0314_eq_zero U x _ _ hg hg,
    kulkarniNomizu_diag_0314_eq_zero U x _ _ hg hS,
    kulkarniNomizu_diag_0314_eq_zero U x _ _ hS hS, mul_zero, add_zero] at h
  have hr : riemann55 ρ 0 3 1 4 = ρ ^ 2 / 2 := by
    simp [riemann55_apply, weyl55_apply, ricci55_apply]; ring
  rw [hr] at h; exact pow_ne_zero 2 hρ (by linarith)

/-- When `U` is nonempty, Example 5.5 is not a generalized Roter type manifold
(`main.tex` line 819). -/
theorem not_isGenRoterType_55 (U : Opens (Eucl 5)) (hU : U.1.Nonempty) {ρ : ℝ} (hρ : ρ ≠ 0) :
    ¬ IsGenRoterType (metric55 U ρ hρ) (lc55 U ρ hρ) := by
  rw [isGenRoterType_iff]; rintro ⟨L₁, L₂, L₃, L₄, L₅, L₆, -, -, -, -, -, -, hR⟩
  rcases hU with ⟨x₀, hx₀⟩; let x : U := ⟨x₀, hx₀⟩
  have h := hR x ![f55 U ρ 0 x, f55 U ρ 3 x, f55 U ρ 1 x, f55 U ρ 4 x]
  have hg (a b : Fin 5) (hab : a ≠ b) := (frame_diag_off U hρ x a b hab).1
  have hS (a b : Fin 5) (hab : a ≠ b) := (frame_diag_off U hρ x a b hab).2.1
  have hS2 (a b : Fin 5) (hab : a ≠ b) := (frame_diag_off U hρ x a b hab).2.2
  simp only [paperRiemann04_f55 U hρ, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    kulkarniNomizu_diag_0314_eq_zero U x _ _ hS hS,
    kulkarniNomizu_diag_0314_eq_zero U x _ _ hS hS2,
    kulkarniNomizu_diag_0314_eq_zero U x _ _ hg hS,
    kulkarniNomizu_diag_0314_eq_zero U x _ _ hg hS2,
    kulkarniNomizu_diag_0314_eq_zero U x _ _ hg hg,
    kulkarniNomizu_diag_0314_eq_zero U x _ _ hS2 hS2, mul_zero, add_zero] at h
  have hr : riemann55 ρ 0 3 1 4 = ρ ^ 2 / 2 := by
    simp [riemann55_apply, weyl55_apply, ricci55_apply]; ring
  rw [hr] at h; exact pow_ne_zero 2 hρ (by linarith)

end Papers.arxiv_1405_2181
