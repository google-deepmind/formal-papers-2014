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

public import Papers.arxiv_1405_2181.CounterexamplesSec4
public import Papers.arxiv_1405_2181.CounterexamplesSec5

import all Papers.arxiv_1405_2181.CounterexamplesSec4
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Papers.arxiv_1405_2181.WeakSymmetry

/-!
# Joint Non-Vacuity Witnesses for Sections 3 and 4 (`arXiv:1405.2181v1`)

Unconditional, standard-Lean-axiom joint non-vacuity witnesses for Sections 3 and 4 predicates.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter LinearMap Manifold Set TopologicalSpace
open VectorField TauCeti TauCeti.Manifold
open LinearMap (BilinForm)
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_1405_2181

/-! ### 1. Shared Flat-Metric, Calculus, and Rank Helpers -/

private theorem euclG4_apply (z : Eucl 4) (i j : Fin 4) : euclG4 z i j = ceKd4 i j := by
  let x : ceU4 := ⟨z, ceU4_def.symm ▸ Set.mem_univ z⟩
  rw [← euclMetric4_apply_coordVec x i j, euclMetric4_def, coordMetric_apply_coordVec]

private theorem contDiffOn_euclG4_U52 (i j : Fin 4) : ContDiffOn ℝ ∞ (fun x ↦ euclG4 x i j) U52.1 :=
  (contDiffOn_euclG4 i j).mono (by rw [ceU4_def]; exact Set.subset_univ _)

private def euclLC52 :
    CovariantDerivative 𝓘(ℝ, Eucl 4) (Eucl 4) (TangentSpace 𝓘(ℝ, Eucl 4) : U52 → Type _) :=
  coordLC U52 euclG4 euclG4 contDiffOn_euclG4_U52 (fun x _ ↦ isSymm_euclG4 x)
    (fun x _ ↦ mul_euclG4 x)

private theorem coordChristoffel_eucl52 (z : Eucl 4) (i j k : Fin 4) :
    coordChristoffel euclG4 euclG4 z i j k = 0 := by
  have heq (a b : Fin 4) : (fun y ↦ euclG4 y a b) = fun _ : Eucl 4 ↦ ceKd4 a b :=
    funext fun y ↦ euclG4_apply y a b
  simp [coordChristoffel_def, heq, ceCoordDeriv_const]

private theorem covDeriv0k_eucl52Bilin (Z : Eucl 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (hZ : ∀ a b : Fin 4, ContDiffOn ℝ ∞ (fun z ↦ Z z a b) U52.1) (x : U52) (i j k : Fin 4) :
    covDeriv0k euclLC52 1 (coordBilin U52 Z) x (coordVec U52 i x)
        ![coordVec U52 j x, coordVec U52 k x] = coordDeriv (fun z ↦ Z z j k) i x.1 := by
  have h1 := covDeriv0k_coordBilin U52 euclG4 euclG4 contDiffOn_euclG4_U52
    (fun y _ ↦ isSymm_euclG4 y) (fun y _ ↦ mul_euclG4 y) hZ x i j k
  change covDeriv0k euclLC52 1 (coordBilin U52 Z) x (coordVec U52 i x)
    ![coordVec U52 j x, coordVec U52 k x] = _ at h1
  simp [h1, coordChristoffel_eucl52]

private theorem rank_gt_one_of_diag_12 {U : TopologicalSpace.Opens (Eucl 4)} {x : U}
    {Z : CovForm 𝓘(ℝ, Eucl 4) U 1 x}
    (h11 : evalCov 𝓘(ℝ, Eucl 4) U 1 Z ![coordVec U 1 x, coordVec U 1 x] = 1)
    (h12 : evalCov 𝓘(ℝ, Eucl 4) U 1 Z ![coordVec U 1 x, coordVec U 2 x] = 0)
    (h21 : evalCov 𝓘(ℝ, Eucl 4) U 1 Z ![coordVec U 2 x, coordVec U 1 x] = 0)
    (h22 : evalCov 𝓘(ℝ, Eucl 4) U 1 Z ![coordVec U 2 x, coordVec U 2 x] = 1) :
    1 < Module.finrank ℝ (LinearMap.range (mlToBilin (toMultilinear 𝓘(ℝ, Eucl 4) U 1 Z))) := by
  let B := mlToBilin (toMultilinear 𝓘(ℝ, Eucl 4) U 1 Z)
  let v : Fin 2 → LinearMap.range B :=
    ![⟨B (coordVec U 1 x), ⟨coordVec U 1 x, rfl⟩⟩, ⟨B (coordVec U 2 x), ⟨coordVec U 2 x, rfl⟩⟩]
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    have hev (j : Fin 4) := congrArg (fun u : LinearMap.range B ↦ u.1 (coordVec U j x)) hg
    simp only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.zero_apply, ZeroMemClass.coe_zero, smul_eq_mul, v,
      Matrix.cons_val_zero, Matrix.cons_val_one, B, mlToBilin_apply, toMultilinear_apply] at hev
    have h1 := hev 1; have h2 := hev 2
    rw [h11, h21, mul_one, mul_zero, add_zero] at h1
    rw [h12, h22, mul_one, mul_zero, zero_add] at h2
    fin_cases i <;> assumption
  have hle : 2 ≤ Module.finrank ℝ (LinearMap.range B) := by simpa using hli.fintype_card_le_finrank
  dsimp only [B] at hle; omega

private theorem hasDerivAt_coordRay (z : Eucl 4) (h : Fin 4) :
    HasDerivAt (fun t : ℝ ↦ z + t • EuclideanSpace.single h (1 : ℝ))
      (EuclideanSpace.single h (1 : ℝ)) 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single h (1 : ℝ))).const_add z

private theorem coordDeriv_eq_of_hasDerivAt {f : Eucl 4 → ℝ} {z : Eucl 4} {h : Fin 4} {d : ℝ}
    (hf : DifferentiableAt ℝ f z)
    (hd : HasDerivAt (fun t : ℝ ↦ f (z + t • EuclideanSpace.single h (1 : ℝ))) d 0) :
    coordDeriv f h z = d := by
  have hf' : HasFDerivAt f (fderiv ℝ f z) (z + (0 : ℝ) • EuclideanSpace.single h (1 : ℝ)) := by
    simpa using hf.hasFDerivAt
  rw [coordDeriv_def]; exact (hf'.comp_hasDerivAt 0 (hasDerivAt_coordRay z h)).unique hd

private theorem hasDerivAt_coord_line (z : Eucl 4) (h m : Fin 4) :
    HasDerivAt (fun t : ℝ ↦ (z + t • EuclideanSpace.single h (1 : ℝ)) m) (ceKd4 h m) 0 := by
  have heq : (fun t : ℝ ↦ (z + t • EuclideanSpace.single h (1 : ℝ)) m) =
      fun t ↦ z m + t * ceKd4 h m := funext fun t ↦ by simp [ceKd4_def, eq_comm]
  rw [heq]; simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (ceKd4 h m)).const_add (z m)

private theorem hasDerivAt_coord_line_pow (z : Eucl 4) (h m : Fin 4) (k : ℕ) :
    HasDerivAt (fun t : ℝ ↦ (z + t • EuclideanSpace.single h (1 : ℝ)) m ^ k)
      ((k : ℝ) * z m ^ (k - 1) * ceKd4 h m) 0 := by
  have hc := (hasDerivAt_pow k ((z + (0 : ℝ) • EuclideanSpace.single h (1 : ℝ)) m)).comp 0
    (hasDerivAt_coord_line z h m)
  simpa [Function.comp_def, mul_assoc] using hc

private theorem hasDerivAt_coord_line_of_diff {f : Eucl 4 → ℝ} {x : U52}
    (hf : ContDiffOn ℝ ∞ f U52.1) (h : Fin 4) :
    HasDerivAt (fun t : ℝ ↦ f (x.1 +
      t • EuclideanSpace.single h (1 : ℝ))) (coordDeriv f h x.1) 0 := by
  have hdf : HasFDerivAt f (fderiv ℝ f x.1) (x.1 + (0 : ℝ) • EuclideanSpace.single h (1 : ℝ)) := by
    simpa using (diffAt_opens U52 hf x).hasFDerivAt
  rw [coordDeriv_def]; exact hdf.comp_hasDerivAt 0 (hasDerivAt_coordRay x.1 h)

private theorem flip_coordBilin {U : TopologicalSpace.Opens (Eucl 4)}
    {Z : Eucl 4 → Matrix (Fin 4) (Fin 4) ℝ} {c : ℝ} (hZ : ∀ z j k, Z z j k = c * Z z k j)
    (x : U) (u v : TangentSpace 𝓘(ℝ, Eucl 4) x) :
    evalCov 𝓘(ℝ, Eucl 4) U 1 (coordBilin U Z x) ![u, v] =
      c * evalCov 𝓘(ℝ, Eucl 4) U 1 (coordBilin U Z x) ![v, u] := by
  let B := mlToBilin (toMultilinear 𝓘(ℝ, Eucl 4) U 1 (coordBilin U Z x))
  have hB : B = c • B.flip := bilinForm_ext_coordVec U fun i j ↦ by
    change B (coordVec U i x) (coordVec U j x) = c * B (coordVec U j x) (coordVec U i x)
    simp only [B, mlToBilin_apply, toMultilinear_apply,
      evalCov_coordBilin_coordVec]; exact hZ x.1 i j
  have hev := DFunLike.congr_fun (DFunLike.congr_fun hB u) v
  change B u v = c * B v u at hev
  simpa only [B, mlToBilin_apply, toMultilinear_apply] using hev

private theorem evalCov_smul_left {U : TopologicalSpace.Opens (Eucl 4)} {x : U}
    (Z : CovForm 𝓘(ℝ, Eucl 4) U 1 x) (c : ℝ) (u v : TangentSpace 𝓘(ℝ, Eucl 4) x) :
    evalCov 𝓘(ℝ, Eucl 4) U 1 Z ![c • u, v] = c * evalCov 𝓘(ℝ, Eucl 4) U 1 Z ![u, v] := by
  rw [← toMultilinear_apply, ← mlToBilin_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    mlToBilin_apply, toMultilinear_apply]

private theorem evalCov_smul_right {U : TopologicalSpace.Opens (Eucl 4)} {x : U}
    (Z : CovForm 𝓘(ℝ, Eucl 4) U 1 x) (c : ℝ) (u v : TangentSpace 𝓘(ℝ, Eucl 4) x) :
    evalCov 𝓘(ℝ, Eucl 4) U 1 Z ![u, c • v] = c * evalCov 𝓘(ℝ, Eucl 4) U 1 Z ![u, v] := by
  rw [← toMultilinear_apply, ← mlToBilin_apply, map_smul, smul_eq_mul,
    mlToBilin_apply, toMultilinear_apply]

/-! ### 2. Symmetric Codazzi and Chaki Pseudo `Z`-Symmetric Witnesses on `U52` -/

private def Z31mat (z : Eucl 4) (j k : Fin 4) : ℝ :=
  ((z 1 ^ 2 + z 2 ^ 2 + 1) / z 0 ^ 3) * ceKd4 j 0 * ceKd4 k 0 -
  (z 1 / z 0 ^ 2) * (ceKd4 j 0 * ceKd4 k 1 + ceKd4 j 1 * ceKd4 k 0) -
  (z 2 / z 0 ^ 2) * (ceKd4 j 0 * ceKd4 k 2 + ceKd4 j 2 * ceKd4 k 0) +
  (1 / z 0) * (ceKd4 j 1 * ceKd4 k 1 + ceKd4 j 2 * ceKd4 k 2)

private theorem contDiffOn_Z31mat (a b : Fin 4) : ContDiffOn ℝ ∞ (fun z ↦ Z31mat z a b) U52.1 := by
  have hz (n : ℕ) : ∀ z ∈ U52.1, z 0 ^ n ≠ 0 :=
    fun z hz ↦ pow_ne_zero n (ne_of_gt ((mem_U52_iff z).mp hz))
  have h12 : ContDiffOn ℝ ∞ (fun z : Eucl 4 ↦ z 1 ^ 2 + z 2 ^ 2 + 1) U52.1 :=
    ((((contDiff_ceCoord 1).pow 2).add ((contDiff_ceCoord 2).pow 2)).add contDiff_const).contDiffOn
  have h00 := h12.div ((contDiff_ceCoord 0).contDiffOn.pow 3) (hz 3)
  have h0m (m : Fin 4) :=
    (contDiff_ceCoord m).contDiffOn.div ((contDiff_ceCoord 0).contDiffOn.pow 2) (hz 2)
  have h11 : ContDiffOn ℝ ∞ (fun z : Eucl 4 ↦ (1 : ℝ) / z 0) U52.1 :=
    contDiffOn_const.div (contDiff_ceCoord 0).contDiffOn fun z h ↦ ne_of_gt ((mem_U52_iff z).mp h)
  exact ((((h00.mul contDiffOn_const).mul contDiffOn_const).sub ((h0m 1).mul contDiffOn_const)).sub
    ((h0m 2).mul contDiffOn_const)).add (h11.mul contDiffOn_const)

private theorem coordDeriv_Z31mat {x : U52} (h j k : Fin 4) :
    coordDeriv (fun y ↦ Z31mat y j k) h x.1 =
      -(1 / x.1 0) * (ceKd4 h 0 * Z31mat x.1 j k + ceKd4 j 0 * Z31mat x.1 h k +
        ceKd4 k 0 * Z31mat x.1 j h) := by
  have hx0 : x.1 0 ≠ 0 := ne_of_gt ((mem_U52_iff x.1).mp x.2)
  have hz0 : (x.1 + (0 : ℝ) • EuclideanSpace.single h (1 : ℝ)) 0 ≠ 0 := by simpa using hx0
  have hl (m : Fin 4) := hasDerivAt_coord_line x.1 h m
  have hp (m : Fin 4) (n : ℕ) := hasDerivAt_coord_line_pow x.1 h m n
  have h00 := (((((hp 1 2).add (hp 2 2)).add_const 1).div (hp 0 3) (pow_ne_zero 3 hz0)).mul_const
    (ceKd4 j 0)).mul_const (ceKd4 k 0)
  have h01 := ((hl 1).div (hp 0 2) (pow_ne_zero 2 hz0)).mul_const
    (ceKd4 j 0 * ceKd4 k 1 + ceKd4 j 1 * ceKd4 k 0)
  have h02 := ((hl 2).div (hp 0 2) (pow_ne_zero 2 hz0)).mul_const
    (ceKd4 j 0 * ceKd4 k 2 + ceKd4 j 2 * ceKd4 k 0)
  have h11 := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).div (hl 0) hz0).mul_const
    (ceKd4 j 1 * ceKd4 k 1 + ceKd4 j 2 * ceKd4 k 2)
  rw [coordDeriv_eq_of_hasDerivAt (diffAt_opens U52 (contDiffOn_Z31mat j k) x)
    (((h00.sub h01).sub h02).add h11)]
  simp only [Pi.add_apply, zero_smul, add_zero, zero_mul, Z31mat]; field_simp [hx0]; ring

/-- Non-vacuity witness for Theorem 3.1 (Codazzi symmetric `(0, 2)` tensor of rank `> 1`) on the
flat open half-space `(U52, coordMetric U52 euclG4 euclG4 ...)`. -/
theorem nonvacuity_thm31_codazzi_rank_gt_one :
    let g := coordMetric U52 euclG4 euclG4
      (fun i j ↦ (contDiffOn_euclG4 i j).mono (by rw [ceU4_def]; exact Set.subset_univ _))
      (fun x _ ↦ isSymm_euclG4 x) (fun x _ ↦ mul_euclG4 x)
    let cov := coordLC U52 euclG4 euclG4
      (fun i j ↦ (contDiffOn_euclG4 i j).mono (by rw [ceU4_def]; exact Set.subset_univ _))
      (fun x _ ↦ isSymm_euclG4 x) (fun x _ ↦ mul_euclG4 x)
    let Z : Π x : U52, CovForm 𝓘(ℝ, Eucl 4) U52 1 x := coordBilin U52 fun z j k ↦
      ((z 1 ^ 2 + z 2 ^ 2 + 1) / z 0 ^ 3) * ceKd4 j 0 * ceKd4 k 0 -
      (z 1 / z 0 ^ 2) * (ceKd4 j 0 * ceKd4 k 1 + ceKd4 j 1 * ceKd4 k 0) -
      (z 2 / z 0 ^ 2) * (ceKd4 j 0 * ceKd4 k 2 + ceKd4 j 2 * ceKd4 k 0) +
      (1 / z 0) * (ceKd4 j 1 * ceKd4 k 1 + ceKd4 j 2 * ceKd4 k 2)
    let η : SmoothForm 𝓘(ℝ, Eucl 4) U52 ℝ 1 :=
      coordOneForm U52 (fun z i ↦ -(1 / z 0) * ceKd4 i 0) fun _ ↦
        ((contDiffOn_const.div (contDiff_ceCoord 0).contDiffOn
          fun z hz ↦ ne_of_gt ((mem_U52_iff z).mp hz)).neg).mul contDiffOn_const
    g.IsLeviCivitaConnection cov ∧ SmoothCovForm (I := 𝓘(ℝ, Eucl 4)) 1 Z ∧
    (∀ (x : U52) (u v : TangentSpace 𝓘(ℝ, Eucl 4) x),
      evalCov 𝓘(ℝ, Eucl 4) U52 1 (Z x) ![u, v] = evalCov 𝓘(ℝ, Eucl 4) U52 1 (Z x) ![v, u]) ∧
    IsCodazzi02 cov Z ∧ pt52 ∈ WeakSymLocus cov 1 Z ∧ IsWeaklyZSymmetric cov Z ∧
    (∀ x : U52, IsWeaklyZSymmetricAt cov Z η η η x) ∧
    1 < Module.finrank ℝ
      (LinearMap.range (mlToBilin (toMultilinear 𝓘(ℝ, Eucl 4) U52 1 (Z pt52)))) := by
  intro g cov Z η
  have hcov_eq : cov = euclLC52 := rfl
  have hZeq : Z = coordBilin U52 Z31mat := rfl
  have hZsym : ∀ z j k, Z31mat z j k = 1 * Z31mat z k j := fun z j k ↦ by simp only [Z31mat]; ring
  have hZ_ev (x : U52) (a b : Fin 4) :
      evalCov 𝓘(ℝ, Eucl 4) U52 1 (Z x) ![coordVec U52 a x, coordVec U52 b x] = Z31mat x.1 a b :=
    evalCov_coordBilin_coordVec U52 Z31mat x a b
  have hws : ∀ x : U52, IsWeaklyZSymmetricAt cov Z η η η x := fun x ↦ by
    refine isWeaklyZSymmetricAt_of_coordVec cov Z η η η x fun h i j ↦ ?_
    rw [hcov_eq, hZeq, covDeriv0k_eucl52Bilin _ contDiffOn_Z31mat, coordDeriv_Z31mat,
      ← hZeq, hZ_ev, hZ_ev, hZ_ev]
    simp only [η, evalOneForm_coordOneForm]; ring
  have hcod : IsCodazzi02 cov Z := by
    rw [isCodazzi02_iff]; intro x X Y W
    have hXY := flip_coordBilin hZsym x X Y; rw [one_mul] at hXY
    rw [(isWeaklyZSymmetricAt_iff cov Z η η η x).mp (hws x) X Y W,
      (isWeaklyZSymmetricAt_iff cov Z η η η x).mp (hws x) Y X W, hZeq, hXY]; ring
  have hws_loc : pt52 ∈ WeakSymLocus cov 1 Z := by
    rw [mem_weakSymLocus_iff]; intro ξ
    refine ⟨coordVec U52 1 pt52, ![coordVec U52 0 pt52, coordVec U52 1 pt52], fun hev ↦ ?_⟩
    rw [(isWeaklyZSymmetricAt_iff cov Z η η η pt52).mp (hws pt52) _ _ _, hZ_ev, hZ_ev] at hev
    simp only [η, evalOneForm_coordOneForm, pt52_coord, Z31mat, ceKd4_def, Fin.isValue,
      Fin.reduceEq, ↓reduceIte] at hev; norm_num at hev
  have hrank : 1 < Module.finrank ℝ
      (LinearMap.range (mlToBilin (toMultilinear 𝓘(ℝ, Eucl 4) U52 1 (Z pt52)))) := by
    refine rank_gt_one_of_diag_12 ?_ ?_ ?_ ?_
    all_goals rw [hZ_ev]; simp [Z31mat, ceKd4_def]
  exact ⟨isLeviCivitaConnection_coordLC U52 euclG4 euclG4 _ _ _,
    hZeq ▸ smoothCovForm_coordBilin U52 contDiffOn_Z31mat,
    fun x u v ↦ by rw [hZeq]; simpa only [one_mul] using flip_coordBilin hZsym x u v,
    hcod, hws_loc, (isWeaklyZSymmetric_iff cov Z).mpr ⟨η, η, η, fun x _ ↦ hws x⟩, hws, hrank⟩

/-- Non-vacuity witness for Chaki pseudo `Z`-symmetry with symmetric `Z_C = x₀⁻¹ Z` of rank `> 1`
on `(U52, coordMetric U52 euclG4 euclG4 ...)`. -/
theorem nonvacuity_chakiPseudoZSymmetric_rank_gt_one :
    let cov := coordLC U52 euclG4 euclG4
      (fun i j ↦ (contDiffOn_euclG4 i j).mono (by rw [ceU4_def]; exact Set.subset_univ _))
      (fun x _ ↦ isSymm_euclG4 x) (fun x _ ↦ mul_euclG4 x)
    let Z_C : Π x : U52, CovForm 𝓘(ℝ, Eucl 4) U52 1 x :=
      coordBilin U52 (fun z j k ↦ (z 0)⁻¹ * (
        ((z 1 ^ 2 + z 2 ^ 2 + 1) / z 0 ^ 3) * ceKd4 j 0 * ceKd4 k 0 -
        (z 1 / z 0 ^ 2) * (ceKd4 j 0 * ceKd4 k 1 + ceKd4 j 1 * ceKd4 k 0) -
        (z 2 / z 0 ^ 2) * (ceKd4 j 0 * ceKd4 k 2 + ceKd4 j 2 * ceKd4 k 0) +
        (1 / z 0) * (ceKd4 j 1 * ceKd4 k 1 + ceKd4 j 2 * ceKd4 k 2)))
    let ψ : SmoothForm 𝓘(ℝ, Eucl 4) U52 ℝ 1 :=
      coordOneForm U52 (fun z i ↦ -(1 / z 0) * ceKd4 i 0) fun _ ↦
        ((contDiffOn_const.div (contDiff_ceCoord 0).contDiffOn
          fun z hz ↦ ne_of_gt ((mem_U52_iff z).mp hz)).neg).mul contDiffOn_const
    SmoothCovForm (I := 𝓘(ℝ, Eucl 4)) 1 Z_C ∧ pt52 ∈ NonParallelLocus cov 1 Z_C ∧
    pt52 ∈ WeakSymLocus cov 1 Z_C ∧ (∀ x : U52, IsChakiPseudoZSymmetricAt cov Z_C ψ x) ∧
    IsChakiPseudoZSymmetric cov Z_C ∧ IsWeaklyZSymmetric cov Z_C ∧
    1 < Module.finrank ℝ
      (LinearMap.range (mlToBilin (toMultilinear 𝓘(ℝ, Eucl 4) U52 1 (Z_C pt52)))) := by
  intro cov Z_C ψ
  have hcov_eq : cov = euclLC52 := rfl
  have hZeq : Z_C = coordBilin U52 (fun z j k ↦ (z 0)⁻¹ * Z31mat z j k) := rfl
  have hcd (a b : Fin 4) : ContDiffOn ℝ ∞ (fun z : Eucl 4 ↦ (z 0)⁻¹ * Z31mat z a b) U52.1 :=
    ((contDiff_ceCoord 0).contDiffOn.inv fun z hz ↦ ne_of_gt ((mem_U52_iff z).mp hz)).mul
      (contDiffOn_Z31mat a b)
  have hZ_ev (x : U52) (a b : Fin 4) :
      evalCov 𝓘(ℝ, Eucl 4) U52 1 (Z_C x) ![coordVec U52 a x, coordVec U52 b x] =
        (x.1 0)⁻¹ * Z31mat x.1 a b :=
    evalCov_coordBilin_coordVec U52 (fun z j k ↦ (z 0)⁻¹ * Z31mat z j k) x a b
  have hch : ∀ x : U52, IsChakiPseudoZSymmetricAt cov Z_C ψ x := fun x ↦ by
    rw [isChakiPseudoZSymmetricAt_iff]
    refine isWeaklyZSymmetricAt_of_coordVec cov Z_C ((2 : ℝ) • ψ) ψ ψ x fun h i j ↦ ?_
    have hx0 : x.1 0 ≠ 0 := ne_of_gt ((mem_U52_iff x.1).mp x.2)
    have hinv_line := (hasDerivAt_coord_line x.1 h 0).inv (by simpa using hx0)
    have hderiv := coordDeriv_eq_of_hasDerivAt (diffAt_opens U52 (hcd i j) x)
      (hinv_line.mul (hasDerivAt_coord_line_of_diff (contDiffOn_Z31mat i j) h))
    rw [hcov_eq, hZeq, covDeriv0k_eucl52Bilin _ hcd, hderiv, coordDeriv_Z31mat,
      ← hZeq, hZ_ev, hZ_ev, hZ_ev]
    simp only [zero_smul, add_zero, Pi.inv_apply, ψ, evalOneForm_smul, evalOneForm_coordOneForm]
    field_simp [hx0]; ring
  have hnp : pt52 ∈ NonParallelLocus cov 1 Z_C := by
    rw [mem_nonParallelLocus_iff]
    refine ⟨coordVec U52 0 pt52, ![coordVec U52 0 pt52, coordVec U52 0 pt52], ?_⟩
    rw [(isWeaklyZSymmetricAt_iff cov Z_C ((2 : ℝ) • ψ) ψ ψ pt52).mp
      ((isChakiPseudoZSymmetricAt_iff cov Z_C ψ pt52).mp (hch pt52)) _ _ _, hZ_ev]
    simp only [ψ, evalOneForm_smul, evalOneForm_coordOneForm, pt52_coord, Z31mat, ceKd4_def,
      Fin.isValue, ↓reduceIte]; norm_num
  have hwk : pt52 ∈ WeakSymLocus cov 1 Z_C := by
    rw [mem_weakSymLocus_iff]; intro ξ
    refine ⟨coordVec U52 1 pt52, ![coordVec U52 0 pt52, coordVec U52 1 pt52], fun hev ↦ ?_⟩
    rw [(isWeaklyZSymmetricAt_iff cov Z_C ((2 : ℝ) • ψ) ψ ψ pt52).mp
      ((isChakiPseudoZSymmetricAt_iff cov Z_C ψ pt52).mp (hch pt52)) _ _ _, hZ_ev, hZ_ev] at hev
    simp only [ψ, evalOneForm_smul, evalOneForm_coordOneForm, pt52_coord, Z31mat, ceKd4_def,
      Fin.isValue, Fin.reduceEq, ↓reduceIte] at hev; norm_num at hev
  have hrank : 1 < Module.finrank ℝ
      (LinearMap.range (mlToBilin (toMultilinear 𝓘(ℝ, Eucl 4) U52 1 (Z_C pt52)))) := by
    refine rank_gt_one_of_diag_12 ?_ ?_ ?_ ?_
    all_goals rw [hZ_ev]; simp [Z31mat, ceKd4_def]
  exact ⟨hZeq ▸ smoothCovForm_coordBilin U52 hcd, hnp, hwk, hch,
    (isChakiPseudoZSymmetric_iff cov Z_C).mpr ⟨ψ, fun x _ ↦ hch x⟩,
    (isWeaklyZSymmetric_iff cov Z_C).mpr
      ⟨(2 : ℝ) • ψ, ψ, ψ, fun x _ ↦ (isChakiPseudoZSymmetricAt_iff cov Z_C ψ x).mp (hch x)⟩,
    hrank⟩

/-! ### 3. Skew-Symmetric Weakly `Z`-Symmetric Witness on `U52` -/

private def ZskewMat (z : Eucl 4) (j k : Fin 4) : ℝ :=
  z 0 ^ 2 * (ceKd4 j 1 * ceKd4 k 2 - ceKd4 j 2 * ceKd4 k 1) +
  z 1 * z 0 * (ceKd4 j 2 * ceKd4 k 0 - ceKd4 j 0 * ceKd4 k 2) +
  z 2 * z 0 * (ceKd4 j 0 * ceKd4 k 1 - ceKd4 j 1 * ceKd4 k 0)

private theorem contDiffOn_ZskewMat (a b : Fin 4) : ContDiffOn ℝ ∞ (fun z ↦ ZskewMat z a b) U52.1 :=
  ((((((contDiff_ceCoord 0).pow 2).mul contDiff_const).add
    (((contDiff_ceCoord 1).mul (contDiff_ceCoord 0)).mul contDiff_const)).add
    (((contDiff_ceCoord 2).mul (contDiff_ceCoord 0)).mul contDiff_const))).contDiffOn

private theorem coordDeriv_ZskewMat (x : U52) (h j k : Fin 4) :
    coordDeriv (fun y ↦ ZskewMat y j k) h x.1 = (2 / x.1 0) * ceKd4 h 0 * ZskewMat x.1 j k +
      -(1 / x.1 0) * ceKd4 j 0 * ZskewMat x.1 h k +
        -(1 / x.1 0) * ceKd4 k 0 * ZskewMat x.1 j h := by
  have hx0 : x.1 0 ≠ 0 := ne_of_gt ((mem_U52_iff x.1).mp x.2)
  have hl (m : Fin 4) := hasDerivAt_coord_line x.1 h m
  have htot := ((((hasDerivAt_coord_line_pow x.1 h 0 2).mul_const
      (ceKd4 j 1 * ceKd4 k 2 - ceKd4 j 2 * ceKd4 k 1)).add
    (((hl 1).mul (hl 0)).mul_const (ceKd4 j 2 * ceKd4 k 0 - ceKd4 j 0 * ceKd4 k 2))).add
    (((hl 2).mul (hl 0)).mul_const (ceKd4 j 0 * ceKd4 k 1 - ceKd4 j 1 * ceKd4 k 0)))
  rw [coordDeriv_eq_of_hasDerivAt (diffAt_opens U52 (contDiffOn_ZskewMat j k) x) htot]
  simp only [zero_smul, add_zero, ZskewMat]; field_simp [hx0]; ring

/-- Non-vacuity witness for Theorem 3.1 (nonzero skew-symmetric `(0, 2)` tensor) on the flat
open half-space `(U52, coordMetric U52 euclG4 euclG4 ...)`. -/
theorem nonvacuity_thm31_skew_weaklyZSymmetric :
    let cov := coordLC U52 euclG4 euclG4
      (fun i j ↦ (contDiffOn_euclG4 i j).mono (by rw [ceU4_def]; exact Set.subset_univ _))
      (fun x _ ↦ isSymm_euclG4 x) (fun x _ ↦ mul_euclG4 x)
    let Z_skew : Π x : U52, CovForm 𝓘(ℝ, Eucl 4) U52 1 x := coordBilin U52 fun z j k ↦
      z 0 ^ 2 * (ceKd4 j 1 * ceKd4 k 2 - ceKd4 j 2 * ceKd4 k 1) +
      z 1 * z 0 * (ceKd4 j 2 * ceKd4 k 0 - ceKd4 j 0 * ceKd4 k 2) +
      z 2 * z 0 * (ceKd4 j 0 * ceKd4 k 1 - ceKd4 j 1 * ceKd4 k 0)
    let δ : SmoothForm 𝓘(ℝ, Eucl 4) U52 ℝ 1 :=
      coordOneForm U52 (fun z i ↦ (2 / z 0) * ceKd4 i 0) fun _ ↦
        (contDiffOn_const.div (contDiff_ceCoord 0).contDiffOn
          fun z hz ↦ ne_of_gt ((mem_U52_iff z).mp hz)).mul contDiffOn_const
    let η : SmoothForm 𝓘(ℝ, Eucl 4) U52 ℝ 1 :=
      coordOneForm U52 (fun z i ↦ -(1 / z 0) * ceKd4 i 0) fun _ ↦
        ((contDiffOn_const.div (contDiff_ceCoord 0).contDiffOn
          fun z hz ↦ ne_of_gt ((mem_U52_iff z).mp hz)).neg).mul contDiffOn_const
    SmoothCovForm (I := 𝓘(ℝ, Eucl 4)) 1 Z_skew ∧
    (∀ (x : U52) (u v : TangentSpace 𝓘(ℝ, Eucl 4) x),
      evalCov 𝓘(ℝ, Eucl 4) U52 1 (Z_skew x) ![u, v] =
        -evalCov 𝓘(ℝ, Eucl 4) U52 1 (Z_skew x) ![v, u]) ∧
    Z_skew pt52 ≠ 0 ∧ pt52 ∈ WeakSymLocus cov 1 Z_skew ∧
    (∀ x : U52, IsWeaklyZSymmetricAt cov Z_skew δ η η x) ∧ IsWeaklyZSymmetric cov Z_skew := by
  intro cov Z_skew δ η
  have hcov_eq : cov = euclLC52 := rfl
  have hZeq : Z_skew = coordBilin U52 ZskewMat := rfl
  have hZskew : ∀ z j k, ZskewMat z j k = -1 * ZskewMat z k j := fun z j k ↦ by
    simp only [ZskewMat]; ring
  have hZ_ev (x : U52) (a b : Fin 4) :
      evalCov 𝓘(ℝ, Eucl 4) U52 1 (Z_skew x) ![coordVec U52 a x, coordVec U52 b x] =
        ZskewMat x.1 a b := evalCov_coordBilin_coordVec U52 ZskewMat x a b
  have hws : ∀ x : U52, IsWeaklyZSymmetricAt cov Z_skew δ η η x := fun x ↦ by
    refine isWeaklyZSymmetricAt_of_coordVec cov Z_skew δ η η x fun h i j ↦ ?_
    rw [hcov_eq, hZeq, covDeriv0k_eucl52Bilin _ contDiffOn_ZskewMat, coordDeriv_ZskewMat,
      ← hZeq, hZ_ev, hZ_ev, hZ_ev]
    simp only [δ, η, evalOneForm_coordOneForm]
  have hnz : Z_skew pt52 ≠ 0 := fun h0 ↦ by
    have hev := congrArg (fun M ↦ evalCov 𝓘(ℝ, Eucl 4) U52 1 M
      ![coordVec U52 1 pt52, coordVec U52 2 pt52]) h0
    rw [hZ_ev, evalCov_zero_tensor] at hev; simp [ZskewMat, ceKd4_def] at hev
  have hwk : pt52 ∈ WeakSymLocus cov 1 Z_skew := by
    rw [mem_weakSymLocus_iff]; intro ξ
    refine ⟨coordVec U52 1 pt52, ![coordVec U52 0 pt52, coordVec U52 2 pt52], fun hev ↦ ?_⟩
    rw [(isWeaklyZSymmetricAt_iff cov Z_skew δ η η pt52).mp (hws pt52) _ _ _, hZ_ev, hZ_ev] at hev
    simp only [δ, η, evalOneForm_coordOneForm, pt52_coord, ZskewMat, ceKd4_def, Fin.isValue,
      Fin.reduceEq, ↓reduceIte] at hev; norm_num at hev
  exact ⟨hZeq ▸ smoothCovForm_coordBilin U52 contDiffOn_ZskewMat,
    fun x u v ↦ by rw [hZeq]; simpa only [neg_one_mul] using flip_coordBilin hZskew x u v,
    hnz, hwk, hws, (isWeaklyZSymmetric_iff cov Z_skew).mpr ⟨δ, η, η, fun x _ ↦ hws x⟩⟩

/-! ### 4. Unit Torseforming, Example 5.4, Recurrent, and Convergent Witnesses -/

private theorem coordChristoffel_hyp (z : Eucl 4) (i j k : Fin 4) :
    coordChristoffel hypG hypGinv z i j k =
      (1 - ceKd4 i 0) * ceKd4 j 0 * ceKd4 i k + (1 - ceKd4 j 0) * ceKd4 i 0 * ceKd4 j k -
      Real.exp (2 * z 0) * (1 - ceKd4 i 0) * ceKd4 i j * ceKd4 k 0 := by
  have hd (a b c : Fin 4) : coordDeriv (fun y ↦ hypG y a b) c z =
      2 * Real.exp (2 * z 0) * (1 - ceKd4 a 0) * ceKd4 a b * ceKd4 c 0 := by
    have hfun : (fun y ↦ hypG y a b) = fun y : Eucl 4 ↦
        (1 + (Real.exp (2 * y 0) - 1) * (1 - ceKd4 a 0)) * ceKd4 a b := funext fun y ↦ hypG_kd y a b
    have hhd : HasDerivAt (fun s ↦ (1 + (Real.exp (2 * s) - 1) * (1 - ceKd4 a 0)) * ceKd4 a b)
        (2 * Real.exp (2 * z 0) * (1 - ceKd4 a 0) * ceKd4 a b) (z 0) :=
      (((((hasDerivAt_ceExpMul 2 (z 0)).sub_const 1).mul_const _).const_add 1).mul_const
        _).congr_deriv (by ring)
    exact (ceCoordDeriv_comp_proj hfun hhd c).trans (by ring)
  have hterm (l : Fin 4) (hl : l ≠ k) : hypGinv z k l * (coordDeriv (fun y ↦ hypG y j l) i z +
      coordDeriv (fun y ↦ hypG y i l) j z - coordDeriv (fun y ↦ hypG y i j) l z) = 0 := by
    rw [hypGinv_kd, show ceKd4 k l = 0 from by simp [ceKd4_def, hl.symm], mul_zero, zero_mul]
  rw [coordChristoffel_def, Finset.sum_eq_single k (fun l _ hl ↦ hterm l hl) (by simp),
    hd, hd, hd, hypGinv_kd, show ceKd4 k k = 1 from by simp [ceKd4_def], mul_one]
  have h0c (a : Fin 4) : (1 - ceKd4 a 0) * ceKd4 a 0 = 0 := by fin_cases a <;> simp [ceKd4_def]
  by_cases hk0 : k = 0
  · subst hk0; rw [show ceKd4 (0 : Fin 4) 0 = 1 from by simp [ceKd4_def]]
    linear_combination (Real.exp (2 * z 0) - 1) * ceKd4 i 0 * h0c j +
      (Real.exp (2 * z 0) - 1) * ceKd4 j 0 * h0c i
  · have hne : Real.exp (2 * z 0) ≠ 0 := (Real.exp_pos (2 * z 0)).ne'
    have h0k : ceKd4 k 0 = 0 := by simp [ceKd4_def, hk0]
    have hexp : Real.exp (-2 * z 0) = (Real.exp (2 * z 0))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [h0k, hexp, ceKd4_symm j k, ceKd4_symm i k]; field_simp [hne]; ring

/-- Non-vacuity witness for Corollaries 4.8–4.9 and unit torseforming (`b = 1` from `a = -1`)
on 4D hyperbolic space `(ceU4, hypG, hypGinv)` with `T = dx₁ ⊗ dx₁` and `φ = -dx₀`. -/
theorem nonvacuity_cor49_cor410_unit_torseForming_hyp4 :
    let g := coordMetric ceU4 hypG hypGinv contDiffOn_hypG
      (fun z _ ↦ isSymm_hypG z) (fun z _ ↦ mul_hypG z)
    let cov := coordLC ceU4 hypG hypGinv contDiffOn_hypG
      (fun z _ ↦ isSymm_hypG z) (fun z _ ↦ mul_hypG z)
    let Tmat : Eucl 4 → Matrix (Fin 4) (Fin 4) ℝ := fun _ i j ↦ ceKd4 i 1 * ceKd4 j 1
    let T : Π x : ceU4, CovForm 𝓘(ℝ, Eucl 4) ceU4 1 x := coordBilin ceU4 Tmat
    let φ : SmoothForm 𝓘(ℝ, Eucl 4) ceU4 ℝ 1 :=
      coordOneForm ceU4 (fun _ i ↦ -ceKd4 i 0) (fun _ ↦ contDiffOn_const)
    g.IsLeviCivitaConnection cov ∧ SmoothCovForm (I := 𝓘(ℝ, Eucl 4)) 1 T ∧
    IsChakiPseudosymmetricWith cov 1 T φ ∧ IsWeaklyTSymmetricIIIWith cov 1 T ((2 : ℝ) • φ) φ ∧
    φ.IsClosed ∧ (∀ x : ceU4, g x (formSharpVec g φ x) (formSharpVec g φ x) = 1) ∧
    IsTorseForming cov (formSharpVec g φ) (fun _ ↦ -1) φ ∧ NonParallelLocus cov 1 T = Set.univ ∧
    DeszczLocus g (fun x ↦ toMultilinear 𝓘(ℝ, Eucl 4) ceU4 1 (T x)) = Set.univ ∧
    IsDeszczPseudosymmetric g cov (fun x ↦ toMultilinear 𝓘(ℝ, Eucl 4) ceU4 1 (T x)) := by
  intro g cov Tmat T φ
  have hcov := isLeviCivitaConnection_coordLC ceU4 hypG hypGinv contDiffOn_hypG
    (fun z _ ↦ isSymm_hypG z) (fun z _ ↦ mul_hypG z)
  have hT_cd (a b : Fin 4) : ContDiffOn ℝ ∞ (fun z ↦ Tmat z a b) ceU4.1 := contDiffOn_const
  have hT_sm : SmoothCovForm (I := 𝓘(ℝ, Eucl 4)) 1 T := smoothCovForm_coordBilin ceU4 hT_cd
  have hT_ev (x : ceU4) (a b : Fin 4) :
      evalCov 𝓘(ℝ, Eucl 4) ceU4 1 (T x) ![coordVec ceU4 a x, coordVec ceU4 b x] =
        ceKd4 a 1 * ceKd4 b 1 := evalCov_coordBilin_coordVec ceU4 Tmat x a b
  have hg_ev (x : ceU4) (a b : Fin 4) : g x (coordVec ceU4 a x) (coordVec ceU4 b x) =
    hypG x.1 a b :=
    coordMetric_apply_coordVec ceU4 hypG hypGinv contDiffOn_hypG
      (fun z _ ↦ isSymm_hypG z) (fun z _ ↦ mul_hypG z) x a b
  have hcov_T (x : ceU4) (h i j : Fin 4) :
      covDeriv0k cov 1 T x (coordVec ceU4 h x) ![coordVec ceU4 i x, coordVec ceU4 j x] =
        -2 * ceKd4 h 0 * ceKd4 i 1 * ceKd4 j 1 - ceKd4 i 0 * ceKd4 h 1 * ceKd4 j 1 -
          ceKd4 j 0 * ceKd4 i 1 * ceKd4 h 1 := by
    rw [covDeriv0k_coordBilin ceU4 hypG hypGinv contDiffOn_hypG
      (fun y _ ↦ isSymm_hypG y) (fun y _ ↦ mul_hypG y) hT_cd x h i j, ceCoordDeriv_const]
    simp_rw [Fin.sum_univ_four, coordChristoffel_hyp, Tmat]
    simp only [Fin.isValue, ceKd4_def, Fin.reduceEq, ↓reduceIte]
    have h01 (a : Fin 4) : (if a = 0 then (1 : ℝ) else 0) * (if a = 1 then (1 : ℝ) else 0) = 0 := by
      fin_cases a <;> simp
    linear_combination ((if i = 0 then (1 : ℝ) else 0) * (if j = 1 then (1 : ℝ) else 0) +
        (if j = 0 then (1 : ℝ) else 0) * (if i = 1 then (1 : ℝ) else 0)) * h01 h +
      (if h = 0 then (1 : ℝ) else 0) * (if j = 1 then (1 : ℝ) else 0) * h01 i +
      (if h = 0 then (1 : ℝ) else 0) * (if i = 1 then (1 : ℝ) else 0) * h01 j
  have hch : IsChakiPseudosymmetricWith cov 1 T φ := by
    rw [isChakiPseudosymmetricWith_iff]; intro x; rw [isChakiPseudosymmetricAt_iff]
    refine isWeaklyTSymmetricIIIAt_of_coordVec cov T ((2 : ℝ) • φ) φ x fun h i j ↦ ?_
    rw [hcov_T, hT_ev, hT_ev, hT_ev]; simp only [φ, evalOneForm_smul,
      evalOneForm_coordOneForm]; ring
  have hsharp (x : ceU4) : formSharpVec g φ x = -coordVec ceU4 0 x := by
    refine sub_eq_zero.mp ((g.nondegenerate x).1 _ fun Y ↦ ?_)
    change g x (formSharpVec g φ x - -coordVec ceU4 0 x) Y = 0
    rw [map_sub, _root_.sub_apply, apply_formSharpVec, map_neg, _root_.neg_apply, sub_neg_eq_add,
      evalOneForm_coordOneForm_apply, show g x (coordVec ceU4 0 x) Y = g x (coordVec ceU4 0 x)
        (∑ i : Fin 4, coordProj ceU4 i x Y • coordVec ceU4 i x) from
        congrArg (g x (coordVec ceU4 0 x)) (sum_coordProj_smul_coordVec ceU4 x Y).symm,
      map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, hg_ev, hypG_kd]; fin_cases i <;> simp [ceKd4_def]
  have htf : IsTorseForming cov (formSharpVec g φ) (fun _ ↦ -1) φ := by
    have hV := isTorseForming_const_smul cov (-1) (contMDiff_coordVec ceU4 0)
      note567_unit_torseForming_counterexample.2.2.2.2.1
    rw [isTorseForming_iff] at hV ⊢; intro x X; have hx := hV x X
    rw [show (fun y ↦ (-1 : ℝ) • coordVec ceU4 0 y) = formSharpVec g φ from
      funext fun y ↦ by rw [neg_one_smul, hsharp y], neg_one_smul, ← hsharp x] at hx
    have hφ_eq :
        evalOneForm (-coordOneForm ceU4 (fun _ i ↦ ceKd4 i 0) (fun _ ↦ contDiffOn_const)) x X =
          evalOneForm φ x X := by
      simp [evalOneForm_neg, evalOneForm_coordOneForm_apply, φ, ← Finset.sum_neg_distrib]
    rw [hx, hφ_eq, show (-1 : ℝ) * 1 = -1 by norm_num]
  have hnorm (x : ceU4) : g x (formSharpVec g φ x) (formSharpVec g φ x) = 1 := by
    simp only [hsharp, map_neg, _root_.neg_apply, neg_neg, hg_ev, hypG_kd, ceKd4_def,
      ↓reduceIte]; ring
  have hnp : NonParallelLocus cov 1 T = Set.univ := by
    ext x; refine ⟨fun _ ↦ trivial, fun _ ↦ (mem_nonParallelLocus_iff cov 1 T x).mpr ?_⟩
    refine ⟨coordVec ceU4 0 x, ![coordVec ceU4 1 x, coordVec ceU4 1 x], ?_⟩
    rw [hcov_T]; simp [ceKd4_def]
  have hdeszcz_loc : DeszczLocus g (fun x ↦ toMultilinear 𝓘(ℝ, Eucl 4) ceU4 1 (T x)) =
    Set.univ := by
    ext x; refine ⟨fun _ ↦ trivial, fun _ ↦ (mem_deszczLocus_iff _ _ x).mpr ?_⟩
    refine ⟨coordVec ceU4 0 x, coordVec ceU4 1 x, fun h0 ↦ ?_⟩
    have hev := DFunLike.congr_fun h0 ![coordVec ceU4 0 x, coordVec ceU4 1 x]
    rw [tachibanaML_apply, Fin.sum_univ_two, _root_.zero_apply] at hev
    have hgb (a b : Fin 4) : (g x).toBilinForm (coordVec ceU4 a x) (coordVec ceU4 b x) =
        hypG x.1 a b := hg_ev x a b
    have hu0 : Function.update ![coordVec ceU4 0 x, coordVec ceU4 1 x] 0
        ((g x).toBilinForm (coordVec ceU4 1 x) (coordVec ceU4 0 x) • coordVec ceU4 0 x -
          (g x).toBilinForm (coordVec ceU4 0 x) (coordVec ceU4 0 x) • coordVec ceU4 1 x) =
        ![(-1 : ℝ) • coordVec ceU4 1 x, coordVec ceU4 1 x] := by
      ext s; fin_cases s <;> simp [hgb, hypG_kd, ceKd4_def]
    have hu1 : Function.update ![coordVec ceU4 0 x, coordVec ceU4 1 x] 1
        ((g x).toBilinForm (coordVec ceU4 1 x) (coordVec ceU4 1 x) • coordVec ceU4 0 x -
          (g x).toBilinForm (coordVec ceU4 0 x) (coordVec ceU4 1 x) • coordVec ceU4 1 x) =
        ![coordVec ceU4 0 x, Real.exp (2 * x.1 0) • coordVec ceU4 0 x] := by
      ext s; fin_cases s <;> simp [hgb, hypG_kd, ceKd4_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hu0, hu1, toMultilinear_apply,
      evalCov_smul_left, evalCov_smul_right, hT_ev] at hev; simp [ceKd4_def] at hev
  exact ⟨hcov, hT_sm, hch, (isWeaklyTSymmetricIIIWith_iff cov 1 T ((2 : ℝ) • φ) φ).mpr
      fun x ↦ (isChakiPseudosymmetricAt_iff cov 1 T φ x).mp
        ((isChakiPseudosymmetricWith_iff cov 1 T φ).mp hch x),
    (isClosed_coordOneForm_iff _ _ _).mpr fun _ _ _ _ ↦ by rw [ceCoordDeriv_const,
      ceCoordDeriv_const], hnorm, htf, hnp, hdeszcz_loc,
    (isDeszczPseudosymmetric_of_unit_torseForming g cov hcov hT_sm htf one_ne_zero hnorm
      (fun _ ↦ rfl)).2 hch⟩

/-- Joint non-vacuity witness on Example 5.4 `(U₅₄, metric54 U₅₄, lc54 U₅₄)` for
`IsProperGenCurvTensor`, trivial `(B2)` kernel, and all weak-symmetry hierarchy predicates. -/
theorem nonvacuity_uniqueness_and_weakSym_hierarchy_ex54 :
    let R := paperRiemann04CovForm (metric54 U₅₄) (lc54 U₅₄)
    IsProperGenCurvTensor (lc54 U₅₄) (metric54 U₅₄) (paperRiemann (lc54 U₅₄)) ∧
    (∀ ξ : SmoothForm 𝓘(ℝ, Eucl 4) U₅₄ ℝ 1, CondB2 R ξ → ξ = 0) ∧
    IsWeaklyTSymmetric04 (lc54 U₅₄) R ∧ IsWeaklyTSymmetricIII (lc54 U₅₄) 3 R ∧
    (∃ α piForms, IsWeaklyTSymmetricIIWith (lc54 U₅₄) 3 R α piForms) ∧
    (∃ αI, IsWeaklyTSymmetricIWith (lc54 U₅₄) 3 R αI) ∧
    (∃ α β bβ γ bγ, ∀ x : U₅₄, IsWeaklyTSymmetric04At (lc54 U₅₄) R α β bβ γ bγ x) := by
  intro R
  have hch := (isChakiPseudosymmetricWith_iff (lc54 U₅₄) 3 R (phi54 U₅₄)).mp
    (isChakiPseudosymmetricWith_54 U₅₄)
  have hIII : ∀ x : U₅₄, IsWeaklyTSymmetricIIIAt (lc54 U₅₄) 3 R ((2 : ℝ) • phi54 U₅₄)
      (phi54 U₅₄) x :=
        fun x ↦ (isChakiPseudosymmetricAt_iff (lc54 U₅₄) 3 R (phi54 U₅₄) x).mp (hch x)
  have hII : IsWeaklyTSymmetricIIWith (lc54 U₅₄) 3 R ((2 : ℝ) • phi54 U₅₄) (fun _ ↦ phi54 U₅₄) :=
    (isWeaklyTSymmetricIIWith_iff (lc54 U₅₄) 3 R _ _).mpr fun x ↦
      (isWeaklyTSymmetricIIIAt_iff_typeII (lc54 U₅₄) 3 R _ _ x).mp (hIII x)
  have h04 : ∀ x : U₅₄, IsWeaklyTSymmetric04At (lc54 U₅₄) R ((2 : ℝ) • phi54 U₅₄)
      (phi54 U₅₄) (phi54 U₅₄) (phi54 U₅₄) (phi54 U₅₄) x :=
    fun x ↦ (isChakiPseudosymmetricAt_three_iff (lc54 U₅₄) R (phi54 U₅₄) x).mp (hch x)
  exact ⟨isProperGenCurvTensor_paperRiemann (metric54 U₅₄) (lc54 U₅₄)
    (isLeviCivitaConnection_lc54 U₅₄),
    fun ξ hξ ↦ eq_zero_of_condB2_riemann_54 U₅₄ hξ,
    (isWeaklyTSymmetric04_iff (lc54 U₅₄) R).mpr
      ⟨(2 : ℝ) • phi54 U₅₄, phi54 U₅₄, phi54 U₅₄, phi54 U₅₄, phi54 U₅₄, fun x _ ↦ h04 x⟩,
    (isWeaklyTSymmetricIII_iff (lc54 U₅₄) 3 R).mpr ⟨(2 : ℝ) • phi54 U₅₄, phi54 U₅₄,
      fun x _ ↦ hIII x⟩,
    ⟨(2 : ℝ) • phi54 U₅₄, fun _ ↦ phi54 U₅₄, hII⟩,
    exists_isWeaklyTSymmetricIWith_of_typeII (lc54 U₅₄) 3 R hII,
    ⟨(2 : ℝ) • phi54 U₅₄, phi54 U₅₄, phi54 U₅₄, phi54 U₅₄, phi54 U₅₄, h04⟩⟩

/-- Non-vacuity witness on Euclidean `(ceU4, euclMetric4, euclLC4)` for `IsZRecurrent` (with
`NonParallelLocus = Set.univ`) and `IsConvergentVec`. -/
theorem nonvacuity_zRecurrent_and_convergentVec :
    let Z := coordBilin ceU4 (fun z i j ↦ Real.exp (z 0) * ceKd4 i 0 * ceKd4 j 0)
    NonParallelLocus euclLC4 1 Z = Set.univ ∧ IsZRecurrent euclLC4 Z ∧
    IsConvergentVec euclLC4 (fun x ↦ ∑ i : Fin 4, x.1 i • coordVec ceU4 i x)
      (fun _ ↦ 1) (fun _ ↦ 0) 1 0 := by
  intro Z
  let Zmat : Eucl 4 → Matrix (Fin 4) (Fin 4) ℝ := fun z i j ↦ Real.exp (z 0) * ceKd4 i 0 * ceKd4 j 0
  have hZeq : Z = coordBilin ceU4 Zmat := rfl
  let α := coordOneForm ceU4 (fun _ i ↦ ceKd4 i 0) (fun _ ↦ contDiffOn_const)
  have hrec := note415_tRecurrent_printed_counterexample.2.2.2.1
  have hnp : NonParallelLocus euclLC4 1 Z = Set.univ := by
    ext x; refine ⟨fun _ ↦ trivial, fun _ ↦ (mem_nonParallelLocus_iff euclLC4 1 Z x).mpr ?_⟩
    refine ⟨coordVec ceU4 0 x, ![coordVec ceU4 0 x, coordVec ceU4 0 x], ?_⟩
    rw [(isTRecurrentAt_iff_covDeriv0k euclLC4 1 Z α x).mp (hrec x) _ _, evalOneForm_coordOneForm,
      hZeq, evalCov_coordBilin_coordVec]
    simp [Zmat, ceKd4_def, Real.exp_ne_zero]
  have hz : IsZRecurrent euclLC4 Z := by
    rw [isZRecurrent_iff]; refine ⟨α, fun x _ ↦ ?_⟩
    rw [isZRecurrentAt_iff, ← isWeaklyTSymmetricIIAt_one_iff]
    have hpi : (fun _ : Fin 2 ↦ (0 : SmoothForm 𝓘(ℝ, Eucl 4) ceU4 ℝ 1)) = ![0, 0] := by
      ext s; fin_cases s <;> rfl
    rw [← hpi, ← isWeaklyTSymmetricIIIAt_iff_typeII]
    exact (isTRecurrentAt_iff euclLC4 1 Z α x).mp (hrec x)
  rw [isConvergentVec_iff, isConcircularVec_iff]
  refine ⟨hnp, hz, ⟨⟨contMDiff_const, ?_, fun x X ↦ by
      rw [evalOneForm_zero, mvfderiv_apply_eq_mfderiv_apply, mfderiv_const]; rfl⟩, fun _ ↦ by simp⟩⟩
  let V : Π x : ceU4, TangentSpace 𝓘(ℝ, Eucl 4) x := fun x ↦ ∑ i : Fin 4, x.1 i • coordVec ceU4 i x
  let f : Fin 4 → ceU4 → ℝ := fun i y ↦ y.1 i
  have hf (i : Fin 4) : ContMDiff 𝓘(ℝ, Eucl 4) 𝓘(ℝ) ∞ (f i) :=
    contMDiff_restrict_opens ceU4 (contDiff_ceCoord i).contDiffOn
  have hcoord0 (i j : Fin 4) (x : ceU4) : euclLC4 (coordVec ceU4 i) x (coordVec ceU4 j x) = 0 := by
    rw [euclLC4_def, coordLC_coordVec ceU4 euclG4 euclG4 contDiffOn_euclG4
      (fun y _ ↦ isSymm_euclG4 y) (fun y _ ↦ mul_euclG4 y) x j i]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [coordChristoffel_eucl52, zero_smul]
  have hterm (i j : Fin 4) (x : ceU4) :
      euclLC4 (f i • coordVec ceU4 i) x (coordVec ceU4 j x) = ceKd4 j i • coordVec ceU4 i x := by
    have hl := DFunLike.congr_fun (euclLC4.isCovariantDerivativeOnUniv.leibniz
      ((contMDiff_coordVec ceU4 i x).mdifferentiableAt (by simp))
      ((hf i x).mdifferentiableAt (by simp)) (by simp)) (coordVec ceU4 j x)
    rw [hl, add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply, hcoord0, smul_zero,
      zero_add,
      mvfderiv_restrict_coordVec ceU4 ((contDiff_ceCoord i).differentiable (by simp) x.1) j,
      show coordDeriv (fun y : Eucl 4 ↦ y i) j x.1 = ceKd4 j i from by
        simpa using ceCoordDeriv_comp_proj (k := i) rfl (hasDerivAt_id (x.1 i)) j, ceKd4_symm]
  have hmd (i : Fin 4) (x : ceU4) :
      MDifferentiableAt 𝓘(ℝ, Eucl 4) (𝓘(ℝ, Eucl 4)).tangent (T% (f i • coordVec ceU4 i)) x :=
    ((hf i x).mdifferentiableAt (by simp)).smul_section
      ((contMDiff_coordVec ceU4 i x).mdifferentiableAt (by simp))
  have hV_eq : V = (f 0 • coordVec ceU4 0) + ((f 1 • coordVec ceU4 1) +
      ((f 2 • coordVec ceU4 2) + (f 3 • coordVec ceU4 3))) :=
    funext fun y ↦ by simp only [V, Fin.sum_univ_four, Pi.add_apply, add_assoc]; rfl
  rw [isTorseForming_iff]; intro x X
  have hL : (euclLC4 V x).toLinearMap = LinearMap.id := linearMap_ext_coordVec ceU4 fun j ↦ by
    change euclLC4 V x (coordVec ceU4 j x) = coordVec ceU4 j x; rw [hV_eq]
    have hs (k : Fin 4) := (hf k).smul_section (contMDiff_coordVec ceU4 k)
    have ha1 := DFunLike.congr_fun (euclLC4.isCovariantDerivativeOnUniv.add (hmd 0 x)
      (((hs 1).add_section ((hs 2).add_section (hs 3)) x).mdifferentiableAt (by simp)) (by simp))
      (coordVec ceU4 j x)
    have ha2 := DFunLike.congr_fun (euclLC4.isCovariantDerivativeOnUniv.add (hmd 1 x)
      (((hs 2).add_section (hs 3) x).mdifferentiableAt (by simp)) (by simp)) (coordVec ceU4 j x)
    have ha3 := DFunLike.congr_fun
      (euclLC4.isCovariantDerivativeOnUniv.add (hmd 2 x) (hmd 3 x) (by simp)) (coordVec ceU4 j x)
    rw [ha1, add_apply, ha2, add_apply, ha3, add_apply, hterm, hterm, hterm, hterm]
    fin_cases j <;> simp [ceKd4_def]
  have hev := DFunLike.congr_fun hL X; change euclLC4 V x X = X at hev
  rw [hev, one_smul, evalOneForm_zero, zero_smul, add_zero]

end Papers.arxiv_1405_2181
