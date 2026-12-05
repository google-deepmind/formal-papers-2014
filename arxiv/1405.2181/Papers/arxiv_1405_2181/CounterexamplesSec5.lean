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
public import Papers.arxiv_1405_2181.Example52
public import Papers.arxiv_1405_2181.Example54Bianchi
public import Papers.arxiv_1405_2181.Example55Identities

import Papers.arxiv_1405_2181.WeakSymmetry

/-!
# Counterexamples for Section 2 and Examples 5.2 / 5.4 / 5.5 Discrepancies (`arXiv:1405.2181v1`)

Formalizes genuine manifold counterexamples under standard Lean axioms for printed coefficient
and sign discrepancies in Section 2 and Section 5 of `arXiv:1405.2181v1`
(`main.tex`):

1. `note148_projective_printed_counterexample` (`main.tex:148`): printed projective factor
   `1/(n-2)` fails Ricci-trace-freeness and `(B3)` on `(U52, metric52 U52 hU52_pos)`, unlike
   `1/(n-1)`.
2. `note785_example54_roter_counterexample` & `note787_example54_condB3_counterexample`
   (`main.tex:785-787`): printed `N₁, N₂` and `-alpha54PK` fail on `metric54`.
3. `note821_example55_kulkarni_counterexample` (`main.tex:821-826`): printed Kulkarni–Nomizu
   identities in Example 5.5 fail on `(U₅₅, metric55 U₅₅ 1)`.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter LinearMap Manifold Set TopologicalSpace
open VectorField
open LinearMap (BilinForm)
open LinearMap.BilinForm (kulkarniNomizu kulkarniNomizu_apply wedgeEndoBilin_apply
  wedgeEndo_apply)
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_1405_2181

/-! ### 1. Note 1 (`main.tex:148`): Printed Projective Factor `1/(n-2)` -/

/-- Printed `(1, 3)` projective-like tensor using the erroneous factor `1 / (n - 2)` from
`main.tex` line 148 instead of the trace-free factor `1 / (n - 1)`. -/
def projective13_printed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  paperRiemann cov x - ((Module.finrank ℝ E : ℝ) - 2)⁻¹ • (paperRicci cov x).wedgeEndoBilin

/-- Lowered `(0, 4)` form of `projective13_printed`. -/
def projective04_printed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] (x : M) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 ↦ TangentSpace I x) ℝ :=
  lower13 g (projective13_printed cov) x

private theorem fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

private theorem metric52_coordVec_apply (x : U52) (i j : Fin 4) :
    metric52 U52 hU52_pos x (coordVec U52 i x) (coordVec U52 j x) =
      if i = j then x.1 0 else 0 := by
  have hx0 : x.1 0 ≠ 0 := ne_of_gt (hU52_pos x.1 x.2)
  have hG : metric52 U52 hU52_pos x (coordVec U52 i x) (coordVec U52 j x) = G52 x.1 i j := by
    rw [metric52_def, coordMetric_apply_coordVec]
  rw [hG]
  have hrel (a b c d : Fin 4) :
      ∑ m : Fin 4, coordRiemann13 G52 G52inv x.1 a b c m * G52 x.1 m d =
        coordRiemann04 G52 G52inv x.1 a b c d :=
    (coordRiemann04_def G52 G52inv x.1 a b c d).symm
  rcases fin4_cases i with rfl | rfl | rfl | rfl
  · have h := hrel 0 1 1 j
    simp only [coordRiemann13_52 U52 hU52_pos x.2, coordRiemann04_52 U52 hU52_pos x.2,
      Fin.sum_univ_four] at h
    norm_num at h
    field_simp [hx0] at h
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;> norm_num at h ⊢ <;> linarith
  · have h := hrel 1 2 2 j
    simp only [coordRiemann13_52 U52 hU52_pos x.2, coordRiemann04_52 U52 hU52_pos x.2,
      Fin.sum_univ_four] at h
    norm_num at h
    field_simp [hx0] at h
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;> norm_num at h ⊢ <;>
      first | exact h | (rw [h]; field_simp [hx0])
  · have h := hrel 2 3 3 j
    simp only [coordRiemann13_52 U52 hU52_pos x.2, coordRiemann04_52 U52 hU52_pos x.2,
      Fin.sum_univ_four] at h
    norm_num at h
    field_simp [hx0] at h
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;> norm_num at h ⊢ <;>
      first | exact h | (rw [h]; field_simp [hx0])
  · have h := hrel 3 2 2 j
    simp only [coordRiemann13_52 U52 hU52_pos x.2, coordRiemann04_52 U52 hU52_pos x.2,
      Fin.sum_univ_four] at h
    norm_num at h
    field_simp [hx0] at h
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;> norm_num at h ⊢ <;>
      first | exact h | (rw [h]; field_simp [hx0])

/-- Note 1 (`main.tex:148`): on `(U52, metric52 U52 hU52_pos, lc52 U52 hU52_pos)` at `pt52`,
`projective13_printed` differs from `projective13`, fails to be Ricci-trace-free (unlike
`projective13`), and fails condition `(B3)` with `alpha52 U52 hU52_pos (-1)` (which holds for
`projective04CovForm` via `condB3_projective_52`). -/
theorem note148_projective_printed_counterexample :
    projective13_printed (lc52 U52 hU52_pos) pt52 ≠ projective13 (lc52 U52 hU52_pos) pt52 ∧
    (∑ i : Fin 4, coordProj U52 i pt52
        (projective13 (lc52 U52 hU52_pos) pt52 (coordVec U52 i pt52) (coordVec U52 0 pt52)
          (coordVec U52 0 pt52)) = 0) ∧
    (∑ i : Fin 4, coordProj U52 i pt52
        (projective13_printed (lc52 U52 hU52_pos) pt52 (coordVec U52 i pt52)
          (coordVec U52 0 pt52) (coordVec U52 0 pt52)) ≠ 0) ∧
    CondB3 (lc52 U52 hU52_pos)
      (projective04CovForm (metric52 U52 hU52_pos) (lc52 U52 hU52_pos))
      (alpha52 U52 hU52_pos (-1)) ∧
    ¬ CondB3 (lc52 U52 hU52_pos)
      (fun x ↦ mlToCovForm 3 (projective04_printed (metric52 U52 hU52_pos) (lc52 U52 hU52_pos) x))
      (alpha52 U52 hU52_pos (-1)) := by
  have hproj (v : TangentSpace 𝓘(ℝ, Eucl 4) pt52) (i : Fin 4) :
      coordProj U52 i pt52 v = metric52 U52 hU52_pos pt52 v (coordVec U52 i pt52) := by
    have hv := (sum_coordProj_smul_coordVec U52 pt52 v).symm
    conv_rhs => rw [hv, Fin.sum_univ_four]
    simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply,
      smul_eq_mul, metric52_coordVec_apply, pt52_coord 0]
    fin_cases i <;> norm_num
  have hpp (x : U52) (w : Fin 4 → TangentSpace 𝓘(ℝ, Eucl 4) x) :
      projective04_printed (metric52 U52 hU52_pos) (lc52 U52 hU52_pos) x w =
        paperRiemann04 (metric52 U52 hU52_pos) (lc52 U52 hU52_pos) x w -
          ((4 : ℝ) - 2)⁻¹ *
            (paperRicci (lc52 U52 hU52_pos) x (w 1) (w 2) *
                metric52 U52 hU52_pos x (w 0) (w 3) -
             paperRicci (lc52 U52 hU52_pos) x (w 0) (w 2) *
                metric52 U52 hU52_pos x (w 1) (w 3)) := by
    simp [projective04_printed, projective13_printed, lower13_apply, paperRiemann04_apply,
      wedgeEndoBilin_apply, wedgeEndo_apply]
    ring
  have htr0 :
      ∑ i : Fin 4, coordProj U52 i pt52
          (projective13 (lc52 U52 hU52_pos) pt52 (coordVec U52 i pt52) (coordVec U52 0 pt52)
            (coordVec U52 0 pt52)) = 0 := by
    simp_rw [hproj]
    have hlow (i : Fin 4) :
        metric52 U52 hU52_pos pt52
            (projective13 (lc52 U52 hU52_pos) pt52 (coordVec U52 i pt52) (coordVec U52 0 pt52)
              (coordVec U52 0 pt52)) (coordVec U52 i pt52) =
          projective04 (metric52 U52 hU52_pos) (lc52 U52 hU52_pos) pt52
            ![coordVec U52 i pt52, coordVec U52 0 pt52,
              coordVec U52 0 pt52, coordVec U52 i pt52] := by
      simp [projective04_def, lower13_apply]
    simp only [hlow, projective04_apply, finrank_euclideanSpace_fin, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, paperRiemann04_52_coordVec, paperRicci_52_coordVec,
      metric52_coordVec_apply, pt52_coord 0, Fin.sum_univ_four]
    norm_num
  have htr1 :
      ∑ i : Fin 4, coordProj U52 i pt52
          (projective13_printed (lc52 U52 hU52_pos) pt52 (coordVec U52 i pt52)
            (coordVec U52 0 pt52) (coordVec U52 0 pt52)) = 3 / 4 := by
    simp_rw [hproj]
    have hlow (i : Fin 4) :
        metric52 U52 hU52_pos pt52
            (projective13_printed (lc52 U52 hU52_pos) pt52 (coordVec U52 i pt52)
              (coordVec U52 0 pt52) (coordVec U52 0 pt52)) (coordVec U52 i pt52) =
          projective04_printed (metric52 U52 hU52_pos) (lc52 U52 hU52_pos) pt52
            ![coordVec U52 i pt52, coordVec U52 0 pt52,
              coordVec U52 0 pt52, coordVec U52 i pt52] := by
      simp [projective04_printed, lower13_apply]
    simp only [hlow, hpp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, paperRiemann04_52_coordVec,
      paperRicci_52_coordVec, metric52_coordVec_apply, pt52_coord 0, Fin.sum_univ_four]
    norm_num
  refine ⟨fun heq ↦ ?_, htr0, by rw [htr1]; norm_num, condB3_projective_52 U52 hU52_pos, ?_⟩
  · have hsum := congrArg (fun M ↦ ∑ i : Fin 4, coordProj U52 i pt52
      (M (coordVec U52 i pt52) (coordVec U52 0 pt52) (coordVec U52 0 pt52))) heq
    rw [htr1, htr0] at hsum; norm_num at hsum
  · intro hB3
    let Pcomp (z : Eucl 4) (a b c d : Fin 4) : ℝ :=
      (1 / (4 * z 0)) *
        ((if b = c then (1 : ℝ) else 0) * (if a = d then 1 else 0) -
         (if a = c then (1 : ℝ) else 0) * (if b = d then (1 : ℝ) else 0) -
         3 * ((if a = d then (1 : ℝ) else 0) * (if b = 0 then (1 : ℝ) else 0) *
              (if c = 0 then (1 : ℝ) else 0) +
              (if b = c then (1 : ℝ) else 0) * (if a = 0 then (1 : ℝ) else 0) *
              (if d = 0 then (1 : ℝ) else 0) -
              (if a = c then (1 : ℝ) else 0) * (if b = 0 then (1 : ℝ) else 0) *
              (if d = 0 then (1 : ℝ) else 0) -
              (if b = d then (1 : ℝ) else 0) * (if a = 0 then (1 : ℝ) else 0) *
              (if c = 0 then (1 : ℝ) else 0))) -
      (1 / 2 : ℝ) *
        ((if b = 0 ∧ c = 0 then -(3 / (2 * (z 0) ^ 2)) else 0) * (if a = d then z 0 else 0) -
         (if a = 0 ∧ c = 0 then -(3 / (2 * (z 0) ^ 2)) else 0) * (if b = d then z 0 else 0))
    have hP_cd (a b c d : Fin 4) : ContDiffOn ℝ ∞ (fun z ↦ Pcomp z a b c d) U52.1 := by
      have hz0 : ∀ z ∈ U52.1, z 0 ≠ 0 := fun z hz ↦ ne_of_gt ((mem_U52_iff z).mp hz)
      have hc0 : ContDiff ℝ ∞ (fun z : Eucl 4 ↦ z 0) := contDiff_ceCoord 0
      have h1 : ContDiffOn ℝ ∞ (fun z : Eucl 4 ↦ 1 / (4 * z 0)) U52.1 :=
        contDiffOn_const.div (contDiffOn_const.mul hc0.contDiffOn)
          fun z hz ↦ mul_ne_zero (by norm_num) (hz0 z hz)
      have h2 : ContDiffOn ℝ ∞ (fun z : Eucl 4 ↦ -(3 / (2 * (z 0) ^ 2))) U52.1 :=
        (contDiffOn_const.div (contDiffOn_const.mul (hc0.contDiffOn.pow 2))
          fun z hz ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (hz0 z hz))).neg
      have hs (p q : Fin 4) : ContDiffOn ℝ ∞
          (fun z : Eucl 4 ↦ if p = 0 ∧ q = 0 then -(3 / (2 * (z 0) ^ 2)) else 0) U52.1 := by
        split_ifs <;> [exact h2; exact contDiffOn_const]
      have hg (p q : Fin 4) : ContDiffOn ℝ ∞ (fun z : Eucl 4 ↦ if p = q then z 0 else 0) U52.1 :=
        by split_ifs <;> [exact hc0.contDiffOn; exact contDiffOn_const]
      exact (h1.mul contDiffOn_const).sub
        (contDiffOn_const.mul (((hs b c).mul (hg a d)).sub ((hs a c).mul (hg b d))))
    have hP_eq :
        (fun x ↦ mlToCovForm 3
            (projective04_printed (metric52 U52 hU52_pos) (lc52 U52 hU52_pos) x)) =
          coordTensor04 U52 Pcomp := by
      funext x; refine covForm_ext_coordVec U52 3 fun idx ↦ ?_
      have hvec : (fun s : Fin 4 ↦ coordVec U52 (idx s) x) =
          ![coordVec U52 (idx 0) x, coordVec U52 (idx 1) x,
            coordVec U52 (idx 2) x, coordVec U52 (idx 3) x] := by ext s; fin_cases s <;> rfl
      rw [hvec, evalCov_mlToCovForm, hpp]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, paperRiemann04_52_coordVec,
        paperRicci_52_coordVec, metric52_coordVec_apply, evalCov_coordTensor04_coordVec]
      simp only [Pcomp]; norm_num
    rw [hP_eq] at hB3
    have h0 := (condB3_iff_coordVec U52 (lc52 U52 hU52_pos) _ (alpha52 U52 hU52_pos (-1))).mp
      hB3 pt52 0 1 2 1 2
    have hcov52 (h i j k l : Fin 4) :
        covDeriv0k (lc52 U52 hU52_pos) 3 (coordTensor04 U52 Pcomp) pt52 (coordVec U52 h pt52)
            ![coordVec U52 i pt52, coordVec U52 j pt52,
              coordVec U52 k pt52, coordVec U52 l pt52] =
          coordDeriv (fun z ↦ Pcomp z i j k l) h pt52.1 -
            ∑ m : Fin 4,
              (coordChristoffel G52 G52inv pt52.1 h i m * Pcomp pt52.1 m j k l +
               coordChristoffel G52 G52inv pt52.1 h j m * Pcomp pt52.1 i m k l +
               coordChristoffel G52 G52inv pt52.1 h k m * Pcomp pt52.1 i j m l +
               coordChristoffel G52 G52inv pt52.1 h l m * Pcomp pt52.1 i j k m) := by
      simpa only [lc52_def] using
        covDeriv0k_coordTensor04 U52 G52 G52inv (hG52 U52) (fun y _ ↦ hSymm52 y)
          (fun _ hy ↦ hInv52 U52 hU52_pos hy) hP_cd pt52 h i j k l
    rw [hcov52 0 1 2 1 2, hcov52 1 2 0 1 2, hcov52 2 0 1 1 2,
      evalCov_coordTensor04_coordVec, evalCov_coordTensor04_coordVec,
      evalCov_coordTensor04_coordVec, evalOneForm_alpha52, evalOneForm_alpha52,
      evalOneForm_alpha52] at h0
    have hd_off (c : Fin 4) (hc : c ≠ 0) (a b d e : Fin 4) :
        coordDeriv (fun z ↦ Pcomp z a b d e) c pt52.1 = 0 := by
      let φ : ℝ → ℝ := fun s ↦
        (1 / (4 * s)) *
          ((if b = d then (1 : ℝ) else 0) * (if a = e then 1 else 0) -
           (if a = d then (1 : ℝ) else 0) * (if b = e then (1 : ℝ) else 0) -
           3 * ((if a = e then (1 : ℝ) else 0) * (if b = 0 then (1 : ℝ) else 0) *
                (if d = 0 then (1 : ℝ) else 0) +
                (if b = d then (1 : ℝ) else 0) * (if a = 0 then (1 : ℝ) else 0) *
                (if e = 0 then (1 : ℝ) else 0) -
                (if a = d then (1 : ℝ) else 0) * (if b = 0 then (1 : ℝ) else 0) *
                (if e = 0 then (1 : ℝ) else 0) -
                (if b = e then (1 : ℝ) else 0) * (if a = 0 then (1 : ℝ) else 0) *
                (if d = 0 then (1 : ℝ) else 0))) -
        (1 / 2 : ℝ) *
          ((if b = 0 ∧ d = 0 then -(3 / (2 * s ^ 2)) else 0) * (if a = e then s else 0) -
           (if a = 0 ∧ d = 0 then -(3 / (2 * s ^ 2)) else 0) * (if b = e then s else 0))
      have hpeq : (fun z ↦ Pcomp z a b d e) = fun z : Eucl 4 ↦ φ (z 0) := by
        funext z; simp [Pcomp, φ]
      have hdiff : DifferentiableAt ℝ φ (pt52.1.1 0) := by
        have hnz : pt52.1.1 0 ≠ 0 := by rw [pt52_coord 0]; norm_num
        have hden : DifferentiableAt ℝ (fun s : ℝ ↦ 2 * s ^ 2) (pt52.1.1 0) :=
          (differentiableAt_id.pow 2).const_mul (2 : ℝ)
        have hfrac : DifferentiableAt ℝ (fun s : ℝ ↦ -(3 / (2 * s ^ 2))) (pt52.1.1 0) :=
          ((differentiableAt_const (3 : ℝ)).div hden
            (mul_ne_zero two_ne_zero (pow_ne_zero 2 hnz))).neg
        refine DifferentiableAt.sub ?_ ?_
        · exact ((differentiableAt_const (1 : ℝ)).div
            ((differentiableAt_id : DifferentiableAt ℝ _root_.id _).const_mul (4 : ℝ))
            (mul_ne_zero (by norm_num) hnz)).mul_const _
        · refine (DifferentiableAt.sub ?_ ?_).const_mul _
          · split_ifs
            · exact hfrac.mul differentiableAt_id
            all_goals (simp only [mul_zero, zero_mul]; exact differentiableAt_const (0 : ℝ))
          · split_ifs
            · exact hfrac.mul differentiableAt_id
            all_goals (simp only [mul_zero, zero_mul]; exact differentiableAt_const (0 : ℝ))
      rw [hpeq, ceCoordDeriv_comp_proj (k := 0) rfl hdiff.hasDerivAt c]
      simp [ceKd4_def, hc]
    have hd_0 : coordDeriv (fun z ↦ Pcomp z 1 2 1 2) 0 pt52.1 = 1 / 4 := by
      let φ : ℝ → ℝ := fun s ↦ -(1 / (4 * s))
      have hpeq : (fun z ↦ Pcomp z 1 2 1 2) = fun z : Eucl 4 ↦ φ (z 0) := by
        funext z; simp [Pcomp, φ]
      have hhd : HasDerivAt φ (1 / 4 : ℝ) (pt52.1.1 0) := by
        rw [pt52_coord 0]
        refine (((hasDerivAt_const (1 : ℝ) (1 : ℝ)).div
          ((hasDerivAt_id 1).const_mul 4) (by norm_num)).neg).congr_deriv ?_
        norm_num
      rw [hpeq, ceCoordDeriv_comp_proj (k := 0) rfl hhd 0]; simp [ceKd4_def]
    rw [hd_0, hd_off 1 (by decide), hd_off 2 (by decide)] at h0
    simp_rw [Fin.sum_univ_four, coordChristoffel_52] at h0
    simp only [pt52_coord 0, Pcomp] at h0
    norm_num at h0

/-! ### 2. Note 7 (`main.tex:785-787`): Example 5.4 Printed `N₁, N₂` and `(B3)` Signs -/

/-- Printed `N₁` formula from `main.tex:785` (factor `4` in denominator instead of `8`). -/
def N1_54_printed (U : TopologicalSpace.Opens (Eucl 4)) (N₃ : U → ℝ) (x : U) : ℝ :=
  -(2 + Real.exp (x.1 0)) / (4 * (1 + Real.exp (x.1 0)) ^ 2) +
    (3 + 2 * Real.exp (x.1 0)) ^ 2 / (16 * (1 + Real.exp (x.1 0)) ^ 4) * N₃ x

/-- Printed `N₂` formula from `main.tex:786` (`+` sign instead of `-`). -/
def N2_54_printed (U : TopologicalSpace.Opens (Eucl 4)) (N₃ : U → ℝ) (x : U) : ℝ :=
  1 / 2 + (3 + 2 * Real.exp (x.1 0)) / (4 * (1 + Real.exp (x.1 0)) ^ 2) * N₃ x

private theorem metric54_ptCE4_coordVec (a b : Fin 4) :
    metric54 ceU4 ptCE4 (coordVec ceU4 a ptCE4) (coordVec ceU4 b ptCE4) =
      if a = b then (if a = 0 then 2 else 1) else 0 := by
  rw [metric54_def, coordMetric_apply_coordVec, G54_apply, ptCE4_coord 0, Real.exp_zero]
  norm_num

/-- Note 7(a) (`main.tex:785-786`): on `(ceU4, metric54 ceU4, lc54 ceU4)` at `ptCE4 = 0`,
both the printed `N₁_54_printed, N₂_54_printed` (at `N₃ = 0` and `N₃ = 1`) and the printed
`N₂_54_printed` paired with the true `N₁_54` (at `N₃ = 1`) fail the Roter equation. -/
theorem note785_example54_roter_counterexample :
    let w : Fin 4 → TangentSpace 𝓘(ℝ, Eucl 4) ptCE4 :=
      ![coordVec ceU4 0 ptCE4, coordVec ceU4 1 ptCE4,
        coordVec ceU4 0 ptCE4, coordVec ceU4 1 ptCE4]
    let gg := kulkarniNomizu (metric54 ceU4 ptCE4).toBilinForm
      (metric54 ceU4 ptCE4).toBilinForm (w 0) (w 1) (w 2) (w 3)
    let gS := kulkarniNomizu (metric54 ceU4 ptCE4).toBilinForm
      (paperRicci (lc54 ceU4) ptCE4) (w 0) (w 1) (w 2) (w 3)
    let SS := kulkarniNomizu (paperRicci (lc54 ceU4) ptCE4)
      (paperRicci (lc54 ceU4) ptCE4) (w 0) (w 1) (w 2) (w 3)
    paperRiemann04 (metric54 ceU4) (lc54 ceU4) ptCE4 w ≠
      N1_54_printed ceU4 0 ptCE4 * gg + N2_54_printed ceU4 0 ptCE4 * gS + 0 * SS ∧
    paperRiemann04 (metric54 ceU4) (lc54 ceU4) ptCE4 w ≠
      N1_54_printed ceU4 1 ptCE4 * gg + N2_54_printed ceU4 1 ptCE4 * gS + 1 * SS ∧
    paperRiemann04 (metric54 ceU4) (lc54 ceU4) ptCE4 w ≠
      N1_54 ceU4 1 ptCE4 * gg + N2_54_printed ceU4 1 ptCE4 * gS + 1 * SS := by
  intro w gg gS SS
  have hw0 : w 0 = coordVec ceU4 0 ptCE4 := rfl
  have hw1 : w 1 = coordVec ceU4 1 ptCE4 := rfl
  have hw2 : w 2 = coordVec ceU4 0 ptCE4 := rfl
  have hw3 : w 3 = coordVec ceU4 1 ptCE4 := rfl
  have hm (a b : Fin 4) :
      (metric54 ceU4 ptCE4).toBilinForm (coordVec ceU4 a ptCE4) (coordVec ceU4 b ptCE4) =
        if a = b then (if a = 0 then 2 else 1) else 0 := by
    rw [ContinuousLinearMap.toBilinForm_apply]
    exact metric54_ptCE4_coordVec a b
  have hs (a b : Fin 4) :
      paperRicci (lc54 ceU4) ptCE4 (coordVec ceU4 a ptCE4) (coordVec ceU4 b ptCE4) =
        if a = b then (if a = 0 then 3 / 8 else 5 / 16) else 0 := by
    rw [paperRicci_54_coordVec, ptCE4_coord 0, Real.exp_zero]
    norm_num
  have hR04 : paperRiemann04 (metric54 ceU4) (lc54 ceU4) ptCE4 w = -1 / 8 := by
    change paperRiemann04 (metric54 ceU4) (lc54 ceU4) ptCE4
      ![coordVec ceU4 0 ptCE4, coordVec ceU4 1 ptCE4,
        coordVec ceU4 0 ptCE4, coordVec ceU4 1 ptCE4] = -1 / 8
    rw [paperRiemann04_54_coordVec, ptCE4_coord 0, Real.exp_zero]
    norm_num
  have hgg : gg = -4 := by
    change kulkarniNomizu (metric54 ceU4 ptCE4).toBilinForm
      (metric54 ceU4 ptCE4).toBilinForm (w 0) (w 1) (w 2) (w 3) = -4
    rw [kulkarniNomizu_apply, hw0, hw1, hw2, hw3, hm, hm, hm, hm]
    norm_num
  have hgS : gS = -1 := by
    change kulkarniNomizu (metric54 ceU4 ptCE4).toBilinForm
      (paperRicci (lc54 ceU4) ptCE4) (w 0) (w 1) (w 2) (w 3) = -1
    rw [kulkarniNomizu_apply, hw0, hw1, hw2, hw3, hm, hm, hm, hm, hs, hs, hs, hs]
    norm_num
  have hSS : SS = -15 / 64 := by
    change kulkarniNomizu (paperRicci (lc54 ceU4) ptCE4)
      (paperRicci (lc54 ceU4) ptCE4) (w 0) (w 1) (w 2) (w 3) = -15 / 64
    rw [kulkarniNomizu_apply, hw0, hw1, hw2, hw3, hs, hs, hs, hs]
    norm_num
  rw [hR04, hgg, hgS, hSS]
  simp only [N1_54_printed, N2_54_printed, N1_54_def, ptCE4_coord 0, Real.exp_zero]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- Note 7(b) (`main.tex:787`): on `(ceU4, metric54 ceU4, lc54 ceU4)`, condition `(B3)`
holds for `P` and `K` with `alpha54PK ceU4` and fails for both with the printed negated
`-alpha54PK ceU4`. -/
theorem note787_example54_condB3_counterexample :
    CondB3 (lc54 ceU4) (projective04CovForm (metric54 ceU4) (lc54 ceU4)) (alpha54PK ceU4) ∧
    ¬ CondB3 (lc54 ceU4) (projective04CovForm (metric54 ceU4) (lc54 ceU4))
      (-alpha54PK ceU4) ∧
    CondB3 (lc54 ceU4) (concircular04CovForm (metric54 ceU4) (lc54 ceU4)) (alpha54PK ceU4) ∧
    ¬ CondB3 (lc54 ceU4) (concircular04CovForm (metric54 ceU4) (lc54 ceU4))
      (-alpha54PK ceU4) := by
  have hP := condB3_projective_54 ceU4
  have hK := condB3_concircular_54 ceU4
  refine ⟨hP, fun hbad ↦ ?_, hK, fun hbad ↦ ?_⟩
  · have h1 := (condB3_iff_coordVec ceU4 (lc54 ceU4) _ _).mp hP ptCE4 0 1 2 1 2
    have h2 := (condB3_iff_coordVec ceU4 (lc54 ceU4) _ _).mp hbad ptCE4 0 1 2 1 2
    simp only [evalOneForm_neg, evalOneForm_alpha54PK, Fin.isValue, ↓reduceIte, Fin.reduceEq,
      zero_mul, add_zero, evalCov_projective04CovForm, projective04_apply,
      finrank_euclideanSpace_fin, Nat.cast_ofNat, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      paperRiemann04_54_coordVec, paperRicci_54_coordVec, metric54_ptCE4_coordVec,
      ptCE4_coord 0, Real.exp_zero] at h1 h2
    norm_num at h1 h2
    linarith
  · have h1 := (condB3_iff_coordVec ceU4 (lc54 ceU4) _ _).mp hK ptCE4 0 1 2 1 2
    have h2 := (condB3_iff_coordVec ceU4 (lc54 ceU4) _ _).mp hbad ptCE4 0 1 2 1 2
    simp only [evalOneForm_neg, evalOneForm_alpha54PK, Fin.isValue, ↓reduceIte, Fin.reduceEq,
      zero_mul, add_zero, evalCov_concircular04CovForm, concircular04_apply,
      finrank_euclideanSpace_fin, Nat.cast_ofNat, kulkarniNomizu_apply,
      ContinuousLinearMap.toBilinForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      paperScalar_54, paperRiemann04_54_coordVec, metric54_ptCE4_coordVec,
      ptCE4_coord 0, Real.exp_zero] at h1 h2
    norm_num at h1 h2
    linarith

/-! ### 3. Note 8 (`main.tex:821-826`): Example 5.5 Kulkarni–Nomizu Dependencies -/

/-- Note 8 (`main.tex:821-826`): `U₅₅` is nonempty, and at every `pt55 : U₅₅` on
`(U₅₅, metric55 U₅₅ 1, lc55 U₅₅ 1)`, evaluated on `w := (f₀, f₁, f₀, f₁)`:
1. The corrected `S ∧ S - κ g ∧ S + (κ²/4) g ∧ g = 0` holds, while the printed
   `S ∧ S - (κ/2) g ∧ S + (κ²/4) g ∧ g` (`main.tex:821`) evaluates to `-1/2 ≠ 0`.
2. The corrected generalized-Roter dependency (`kulkarniNomizu_genRoter_dependency_55`) holds for
   all `L₁, L₂, L₃, L₄`, whereas the printed relation (`main.tex:824-826`) evaluates to nonzero
   values at `(L₁, L₂, L₃, L₄) = (0, 1, 0, 0)`, `(0, 0, 1, 0)`, and `(0, 0, 0, 1)`. -/
theorem note821_example55_kulkarni_counterexample :
    U₅₅.1.Nonempty ∧ ∀ pt55 : U₅₅,
    let g55 := metric55 U₅₅ 1 one_ne_zero
    let cov55 := lc55 U₅₅ 1 one_ne_zero
    let κ := paperScalar g55 cov55 pt55
    let gB := (g55 pt55).toBilinForm
    let S := paperRicci cov55 pt55
    let S2 := paperRicciSq g55 cov55 pt55
    let f0 := f55 U₅₅ 1 0 pt55
    let f1 := f55 U₅₅ 1 1 pt55
    let printedDep (L₁ L₂ L₃ L₄ : ℝ) :=
      L₁ • kulkarniNomizu S S + L₂ • kulkarniNomizu S S2 +
      L₃ • kulkarniNomizu gB S + L₄ • kulkarniNomizu gB S2 -
      (3 / 2 * L₃ * κ + 1 / 2 * L₁ * κ ^ 2 + 1 / 4 * L₄ * κ ^ 2 +
        1 / 4 * L₂ * κ ^ 3) • kulkarniNomizu gB gB +
      (8 / κ ^ 2 * L₃ + 4 / κ ^ 2 * L₁ - 4 / κ ^ 2 * L₄) • kulkarniNomizu S2 S2
    g55.IsLeviCivitaConnection cov55 ∧
    (kulkarniNomizu S S - κ • kulkarniNomizu gB S + (κ ^ 2 / 4) • kulkarniNomizu gB gB = 0) ∧
    (kulkarniNomizu S S - (κ / 2) • kulkarniNomizu gB S +
      (κ ^ 2 / 4) • kulkarniNomizu gB gB) f0 f1 f0 f1 ≠ 0 ∧
    (∀ L₁ L₂ L₃ L₄ : ℝ,
      L₁ • kulkarniNomizu S S + L₂ • kulkarniNomizu S S2 +
      L₃ • kulkarniNomizu gB S + L₄ • kulkarniNomizu gB S2 -
      (3 / 4 * L₃ * κ + 1 / 2 * L₁ * κ ^ 2 + 1 / 8 * L₄ * κ ^ 2 +
        1 / 8 * L₂ * κ ^ 3) • kulkarniNomizu gB gB +
      (4 / κ ^ 3 * L₃ + 4 / κ ^ 2 * L₁ - 2 / κ ^ 2 * L₄) • kulkarniNomizu S2 S2 = 0) ∧
    printedDep 0 1 0 0 f0 f1 f0 f1 ≠ 0 ∧
    printedDep 0 0 1 0 f0 f1 f0 f1 ≠ 0 ∧
    printedDep 0 0 0 1 f0 f1 f0 f1 ≠ 0 := by
  refine ⟨nonempty_U₅₅, fun pt55 ↦ ?_⟩
  intro g55 cov55 κ gB S S2 f0 f1 printedDep
  have hκ : κ = 1 := by simp [κ, g55, cov55, paperScalar_55]
  have hg (a b : Fin 5) : gB (f55 U₅₅ 1 a pt55) (f55 U₅₅ 1 b pt55) = if a = b then 1 else 0 := by
    simp [gB, g55, metric55_apply_f55]
  have hS (a b : Fin 5) : S (f55 U₅₅ 1 a pt55) (f55 U₅₅ 1 b pt55) =
      if a = b then (if a = 2 then -1 else 1 / 2) else 0 := by
    simp only [S, cov55, paperRicci_f55, ricci55_apply]; norm_num
  have hS2 (a b : Fin 5) : S2 (f55 U₅₅ 1 a pt55) (f55 U₅₅ 1 b pt55) =
      if a = b then (if a = 2 then 1 else 1 / 4) else 0 := by
    simp only [S2, g55, cov55, paperRicciSq_f55]; norm_num
  have hgg : kulkarniNomizu gB gB f0 f1 f0 f1 = -2 := by
    simp [f0, f1, kulkarniNomizu_apply, hg]; norm_num
  have hgS : kulkarniNomizu gB S f0 f1 f0 f1 = -1 := by
    simp [f0, f1, kulkarniNomizu_apply, hg, hS]; norm_num
  have hSS : kulkarniNomizu S S f0 f1 f0 f1 = -1 / 2 := by
    simp [f0, f1, kulkarniNomizu_apply, hS]; norm_num
  have hSS2 : kulkarniNomizu S S2 f0 f1 f0 f1 = -1 / 4 := by
    simp [f0, f1, kulkarniNomizu_apply, hS, hS2]; norm_num
  have hgS2 : kulkarniNomizu gB S2 f0 f1 f0 f1 = -1 / 2 := by
    simp [f0, f1, kulkarniNomizu_apply, hg, hS2]; norm_num
  have hS2S2 : kulkarniNomizu S2 S2 f0 f1 f0 f1 = -1 / 8 := by
    simp [f0, f1, kulkarniNomizu_apply, hS2]; norm_num
  refine ⟨isLeviCivita_lc55 U₅₅ 1 one_ne_zero,
    kulkarniNomizu_ricci_ricci_55 U₅₅ one_ne_zero pt55, ?_,
    fun L₁ L₂ L₃ L₄ ↦ kulkarniNomizu_genRoter_dependency_55 U₅₅ one_ne_zero pt55 L₁ L₂ L₃ L₄,
    ?_, ?_, ?_⟩
  · simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hκ, hSS, hgS, hgg]
    norm_num
  · simp only [printedDep, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, hκ, hSS, hSS2, hgS, hgS2, hgg, hS2S2]
    norm_num
  · simp only [printedDep, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, hκ, hSS, hSS2, hgS, hgS2, hgg, hS2S2]
    norm_num
  · simp only [printedDep, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, hκ, hSS, hSS2, hgS, hgS2, hgg, hS2S2]
    norm_num

/-! ### 4. Non-Vacuity Witness for Generalized Walker Identity (Equation (4.2)) -/

private theorem tachibanaML_cyclic_eq_zero_of_isGenCurvTensor
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {B : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (hB : IsGenCurvTensor g B) (x : M)
    (A : BilinForm ℝ (TangentSpace I x)) (hA : A.IsSymm)
    (X₁ X₂ X₃ X₄ X₅ X₆ : TangentSpace I x) :
    tachibanaML A (lower13 g B x) X₁ X₂ ![X₃, X₄, X₅, X₆] +
      tachibanaML A (lower13 g B x) X₃ X₄ ![X₅, X₆, X₁, X₂] +
      tachibanaML A (lower13 g B x) X₅ X₆ ![X₁, X₂, X₃, X₄] = 0 := by
  have hB' := (isGenCurvTensor_iff g B).mp hB
  have hskew01 (a b c d : TangentSpace I x) :
      lower13 g B x ![b, a, c, d] = -lower13 g B x ![a, b, c, d] := by
    simp only [lower13_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
    rw [eq_neg_of_add_eq_zero_left (hB' x b a c d).2.1, map_neg, _root_.neg_apply]
  have hpair (a b c d : TangentSpace I x) :
      lower13 g B x ![c, d, a, b] = lower13 g B x ![a, b, c, d] := by
    simp only [lower13_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
    exact (hB' x c d a b).2.2
  have hskew23 (a b c d : TangentSpace I x) :
      lower13 g B x ![a, b, d, c] = -lower13 g B x ![a, b, c, d] := by
    rw [hpair d c a b, hskew01 c d a b, hpair a b c d]
  have hexp (u v a b c d : TangentSpace I x) :
      tachibanaML A (lower13 g B x) u v ![a, b, c, d] =
        -(A v a * lower13 g B x ![u, b, c, d] - A u a * lower13 g B x ![v, b, c, d] +
          (A v b * lower13 g B x ![a, u, c, d] - A u b * lower13 g B x ![a, v, c, d]) +
          (A v c * lower13 g B x ![a, b, u, d] - A u c * lower13 g B x ![a, b, v, d]) +
          (A v d * lower13 g B x ![a, b, c, u] - A u d * lower13 g B x ![a, b, c, v])) := by
    have e0 : ![a, b, c, d] 0 = a := rfl
    have e1 : ![a, b, c, d] 1 = b := rfl
    have e2 : ![a, b, c, d] 2 = c := rfl
    have e3 : ![a, b, c, d] 3 = d := rfl
    have h0 (z : TangentSpace I x) :
        Function.update ![a, b, c, d] 0 z = ![z, b, c, d] := by ext s; fin_cases s <;> rfl
    have h1 (z : TangentSpace I x) :
        Function.update ![a, b, c, d] 1 z = ![a, z, c, d] := by ext s; fin_cases s <;> rfl
    have h2 (z : TangentSpace I x) :
        Function.update ![a, b, c, d] 2 z = ![a, b, z, d] := by ext s; fin_cases s <;> rfl
    have h3 (z : TangentSpace I x) :
        Function.update ![a, b, c, d] 3 z = ![a, b, c, z] := by ext s; fin_cases s <;> rfl
    have t0 : lower13 g B x (Function.update ![a, b, c, d] 0
        (A v (![a, b, c, d] 0) • u - A u (![a, b, c, d] 0) • v)) =
        A v a * lower13 g B x ![u, b, c, d] - A u a * lower13 g B x ![v, b, c, d] := by
      rw [e0, (lower13 g B x).map_update_sub,
        (lower13 g B x).map_update_smul, (lower13 g B x).map_update_smul,
        RingHom.id_apply, RingHom.id_apply, smul_eq_mul, smul_eq_mul, h0 u, h0 v]
    have t1 : lower13 g B x (Function.update ![a, b, c, d] 1
        (A v (![a, b, c, d] 1) • u - A u (![a, b, c, d] 1) • v)) =
        A v b * lower13 g B x ![a, u, c, d] - A u b * lower13 g B x ![a, v, c, d] := by
      rw [e1, (lower13 g B x).map_update_sub,
        (lower13 g B x).map_update_smul, (lower13 g B x).map_update_smul,
        RingHom.id_apply, RingHom.id_apply, smul_eq_mul, smul_eq_mul, h1 u, h1 v]
    have t2 : lower13 g B x (Function.update ![a, b, c, d] 2
        (A v (![a, b, c, d] 2) • u - A u (![a, b, c, d] 2) • v)) =
        A v c * lower13 g B x ![a, b, u, d] - A u c * lower13 g B x ![a, b, v, d] := by
      rw [e2, (lower13 g B x).map_update_sub,
        (lower13 g B x).map_update_smul, (lower13 g B x).map_update_smul,
        RingHom.id_apply, RingHom.id_apply, smul_eq_mul, smul_eq_mul, h2 u, h2 v]
    have t3 : lower13 g B x (Function.update ![a, b, c, d] 3
        (A v (![a, b, c, d] 3) • u - A u (![a, b, c, d] 3) • v)) =
        A v d * lower13 g B x ![a, b, c, u] - A u d * lower13 g B x ![a, b, c, v] := by
      rw [e3, (lower13 g B x).map_update_sub,
        (lower13 g B x).map_update_smul, (lower13 g B x).map_update_smul,
        RingHom.id_apply, RingHom.id_apply, smul_eq_mul, smul_eq_mul, h3 u, h3 v]
    rw [tachibanaML_apply, Fin.sum_univ_four, t0, t1, t2, t3]
  have k1 : lower13 g B x ![X₃, X₁, X₅, X₆] = -lower13 g B x ![X₁, X₃, X₅, X₆] :=
    hskew01 X₁ X₃ X₅ X₆
  have k2 : lower13 g B x ![X₃, X₂, X₅, X₆] = -lower13 g B x ![X₂, X₃, X₅, X₆] :=
    hskew01 X₂ X₃ X₅ X₆
  have k3 : lower13 g B x ![X₃, X₄, X₁, X₆] = lower13 g B x ![X₁, X₆, X₃, X₄] :=
    hpair X₁ X₆ X₃ X₄
  have k4 : lower13 g B x ![X₃, X₄, X₂, X₆] = lower13 g B x ![X₂, X₆, X₃, X₄] :=
    hpair X₂ X₆ X₃ X₄
  have k5 : lower13 g B x ![X₃, X₄, X₅, X₁] = -lower13 g B x ![X₁, X₅, X₃, X₄] := by
    rw [hpair X₅ X₁ X₃ X₄, hskew01 X₁ X₅ X₃ X₄]
  have k6 : lower13 g B x ![X₃, X₄, X₅, X₂] = -lower13 g B x ![X₂, X₅, X₃, X₄] := by
    rw [hpair X₅ X₂ X₃ X₄, hskew01 X₂ X₅ X₃ X₄]
  have k7 : lower13 g B x ![X₅, X₆, X₃, X₂] = -lower13 g B x ![X₂, X₃, X₅, X₆] := by
    rw [hpair X₃ X₂ X₅ X₆, hskew01 X₂ X₃ X₅ X₆]
  have k8 : lower13 g B x ![X₅, X₆, X₄, X₂] = -lower13 g B x ![X₂, X₄, X₅, X₆] := by
    rw [hpair X₄ X₂ X₅ X₆, hskew01 X₂ X₄ X₅ X₆]
  have k9 : lower13 g B x ![X₅, X₆, X₁, X₃] = lower13 g B x ![X₁, X₃, X₅, X₆] :=
    hpair X₁ X₃ X₅ X₆
  have k10 : lower13 g B x ![X₅, X₆, X₁, X₄] = lower13 g B x ![X₁, X₄, X₅, X₆] :=
    hpair X₁ X₄ X₅ X₆
  have k11 : lower13 g B x ![X₅, X₂, X₃, X₄] = -lower13 g B x ![X₂, X₅, X₃, X₄] :=
    hskew01 X₂ X₅ X₃ X₄
  have k12 : lower13 g B x ![X₆, X₂, X₃, X₄] = -lower13 g B x ![X₂, X₆, X₃, X₄] :=
    hskew01 X₂ X₆ X₃ X₄
  have k13 : lower13 g B x ![X₁, X₂, X₅, X₄] = lower13 g B x ![X₅, X₄, X₁, X₂] :=
    hpair X₅ X₄ X₁ X₂
  have k14 : lower13 g B x ![X₁, X₂, X₆, X₄] = -lower13 g B x ![X₄, X₆, X₁, X₂] := by
    rw [hpair X₆ X₄ X₁ X₂, hskew01 X₄ X₆ X₁ X₂]
  have k15 : lower13 g B x ![X₁, X₂, X₃, X₅] = -lower13 g B x ![X₅, X₃, X₁, X₂] := by
    rw [hpair X₃ X₅ X₁ X₂, hskew01 X₅ X₃ X₁ X₂]
  have k16 : lower13 g B x ![X₁, X₂, X₃, X₆] = lower13 g B x ![X₃, X₆, X₁, X₂] :=
    hpair X₃ X₆ X₁ X₂
  rw [hexp X₁ X₂ X₃ X₄ X₅ X₆, hexp X₃ X₄ X₅ X₆ X₁ X₂, hexp X₅ X₆ X₁ X₂ X₃ X₄]
  simp only [hA.eq X₄ X₁, hA.eq X₃ X₁, hA.eq X₄ X₂, hA.eq X₃ X₂, hA.eq X₅ X₁, hA.eq X₆ X₁,
    hA.eq X₅ X₂, hA.eq X₆ X₂, hA.eq X₅ X₃, hA.eq X₆ X₃, hA.eq X₅ X₄, hA.eq X₆ X₄]
  rw [k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16]
  ring

/-- Non-vacuity witness for the generalized Walker identity (Equation (4.2)): on Example 5.4
`(U₅₄, metric54 U₅₄, lc54 U₅₄)`, the Riemann tensor `paperRiemann (lc54 U₅₄)` is a proper
generalized curvature tensor, is Chaki pseudosymmetric with closed `phi54 U₅₄`, satisfies
`IsWalkerCurvTensor`, and is non-flat (`¬ IsTSemisymmetric`). -/
theorem nonvacuity_walker_example54 :
    (metric54 U₅₄).IsLeviCivitaConnection (lc54 U₅₄) ∧
    IsProperGenCurvTensor (lc54 U₅₄) (metric54 U₅₄) (paperRiemann (lc54 U₅₄)) ∧
    IsChakiPseudosymmetricWith (lc54 U₅₄) 3
      (paperRiemann04CovForm (metric54 U₅₄) (lc54 U₅₄)) (phi54 U₅₄) ∧
    (phi54 U₅₄).IsClosed ∧
    IsWalkerCurvTensor (metric54 U₅₄) (lc54 U₅₄) (paperRiemann (lc54 U₅₄)) ∧
    ¬ IsTSemisymmetric (lc54 U₅₄) (paperRiemann04 (metric54 U₅₄) (lc54 U₅₄)) := by
  have hcov := isLeviCivitaConnection_lc54 U₅₄
  have hB := isGenCurvTensor_paperRiemann (metric54 U₅₄) (lc54 U₅₄) hcov
  have hwalk : IsWalkerCurvTensor (metric54 U₅₄) (lc54 U₅₄) (paperRiemann (lc54 U₅₄)) := by
    rw [isWalkerCurvTensor_iff]
    intro x X₁ X₂ X₃ X₄ X₅ X₆
    have hlow : lower13 (metric54 U₅₄) (paperRiemann (lc54 U₅₄)) x =
        paperRiemann04 (metric54 U₅₄) (lc54 U₅₄) x := by
      ext w; simp only [lower13_apply, paperRiemann04_apply]
    have h1 := DFunLike.congr_fun
      (congrArg (fun f ↦ f X₂) (congrFun (curvatureActML_eq_tachibanaML_54 U₅₄ x) X₁))
      ![X₃, X₄, X₅, X₆]
    have h2 := DFunLike.congr_fun
      (congrArg (fun f ↦ f X₄) (congrFun (curvatureActML_eq_tachibanaML_54 U₅₄ x) X₃))
      ![X₅, X₆, X₁, X₂]
    have h3 := DFunLike.congr_fun
      (congrArg (fun f ↦ f X₆) (congrFun (curvatureActML_eq_tachibanaML_54 U₅₄ x) X₅))
      ![X₁, X₂, X₃, X₄]
    have hsmul (c : ℝ) (L : TangentSpace 𝓘(ℝ, Eucl 4) x →
        TangentSpace 𝓘(ℝ, Eucl 4) x →
        (Fin 4 → TangentSpace 𝓘(ℝ, Eucl 4) x) →ₘₗ[ℝ] ℝ)
        (u v : TangentSpace 𝓘(ℝ, Eucl 4) x) (m : Fin 4 → TangentSpace 𝓘(ℝ, Eucl 4) x) :
        (c • L) u v m = c * L u v m := rfl
    rw [hlow, h1, h2, h3, hsmul, hsmul, hsmul, ← hlow]
    have hsymm : (metric54 U₅₄ x).toBilinForm.IsSymm :=
      ⟨fun u v ↦ (metric54 U₅₄).apply_comm x u v⟩
    have hcyc := tachibanaML_cyclic_eq_zero_of_isGenCurvTensor (metric54 U₅₄) hB x
      (metric54 U₅₄ x).toBilinForm hsymm X₁ X₂ X₃ X₄ X₅ X₆
    linear_combination (1 / (4 * (1 + Real.exp (x.1 0)) ^ 2)) * hcyc
  exact ⟨hcov, isProperGenCurvTensor_paperRiemann (metric54 U₅₄) (lc54 U₅₄) hcov,
    isChakiPseudosymmetricWith_54 U₅₄, isClosed_phi54 U₅₄, hwalk,
    not_isTSemisymmetric_54 U₅₄ nonempty_U₅₄⟩

end Papers.arxiv_1405_2181
