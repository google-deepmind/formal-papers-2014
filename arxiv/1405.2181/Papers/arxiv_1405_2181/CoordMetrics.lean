module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Absos Ali Shaikh, Ryszard Deszcz, Marian
   Hotloś, Jan Jełowicki, Haradhan Kundu, "On pseudosymmetric manifolds", arXiv:1405.2181v2,
   https://arxiv.org/abs/1405.2181, DOI: https://doi.org/10.5486/PMD.2015.7057. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1405_2181.CoordFrames

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity

/-!
# Coordinate Curvature Formulas and Condition Bridges (`arXiv:1405.2181v2`)

Re-exports `Papers.«arxiv-1405.2181».CoordFrames` and proves explicit coordinate component
formulas for the Levi-Civita connection (`coordChristoffel`), Riemann tensors `(1, 3)` and
`(0, 4)`, Ricci tensor, scalar curvature, squared Ricci tensor, covariant derivatives `covDeriv0k`,
algebraic derivation actions, and basis characterizations of `(B1)–(B4)` on
`U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))` under standard Lean axioms.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter LinearMap Manifold Set TopologicalSpace
open VectorField
open LinearMap.BilinForm (kulkarniNomizu kulkarniNomizu_apply)
open LinearMap (BilinForm)
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_1405_2181

/-! ### 1. Coordinate Formulas for Connection, Curvature, Ricci, Scalar, and `covDeriv0k` -/

section CoordFormulas

variable {n : ℕ}

/-- Coordinate Christoffel symbols of the second kind
`Γ^k_{ij} = (1/2) ∑_l Ginv_{kl} (∂_i G_{jl} + ∂_j G_{il} - ∂_l G_{ij})`. -/
def coordChristoffel (G Ginv : Eucl n → Matrix (Fin n) (Fin n) ℝ) (x : Eucl n)
    (i j k : Fin n) : ℝ :=
  (1 / 2 : ℝ) * ∑ l : Fin n, Ginv x k l *
    (coordDeriv (fun y ↦ G y j l) i x + coordDeriv (fun y ↦ G y i l) j x -
      coordDeriv (fun y ↦ G y i j) l x)

/-- Definitional formula for `coordChristoffel`. -/
theorem coordChristoffel_def (G Ginv : Eucl n → Matrix (Fin n) (Fin n) ℝ) (x : Eucl n)
    (i j k : Fin n) :
    coordChristoffel G Ginv x i j k =
      (1 / 2 : ℝ) * ∑ l : Fin n, Ginv x k l *
        (coordDeriv (fun y ↦ G y j l) i x + coordDeriv (fun y ↦ G y i l) j x -
          coordDeriv (fun y ↦ G y i j) l x) := by rfl

/-- Symmetry `Γ^k_{ij} = Γ^k_{ji}` when `G` is symmetric. -/
theorem coordChristoffel_symm {G Ginv : Eucl n → Matrix (Fin n) (Fin n) ℝ} {x : Eucl n}
    (hGx : ∀ y, (G y).IsSymm) (i j k : Fin n) :
    coordChristoffel G Ginv x i j k = coordChristoffel G Ginv x j i k := by
  simp only [coordChristoffel_def]; congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [show (fun y ↦ G y j i) = fun y ↦ G y i j from
    funext fun y ↦ congrFun (congrFun (hGx y).eq i) j]; ring

/-- Coordinate `(1, 3)` Riemann curvature components under the paper's sign convention. -/
def coordRiemann13 (G Ginv : Eucl n → Matrix (Fin n) (Fin n) ℝ) (x : Eucl n)
    (i j k l : Fin n) : ℝ :=
  -(coordDeriv (fun y ↦ coordChristoffel G Ginv y j k l) i x -
    coordDeriv (fun y ↦ coordChristoffel G Ginv y i k l) j x +
    ∑ m : Fin n,
      (coordChristoffel G Ginv x j k m * coordChristoffel G Ginv x i m l -
        coordChristoffel G Ginv x i k m * coordChristoffel G Ginv x j m l))

/-- Definitional formula for `coordRiemann13`. -/
theorem coordRiemann13_def (G Ginv : Eucl n → Matrix (Fin n) (Fin n) ℝ) (x : Eucl n)
    (i j k l : Fin n) :
    coordRiemann13 G Ginv x i j k l =
      -(coordDeriv (fun y ↦ coordChristoffel G Ginv y j k l) i x -
        coordDeriv (fun y ↦ coordChristoffel G Ginv y i k l) j x +
        ∑ m : Fin n,
          (coordChristoffel G Ginv x j k m * coordChristoffel G Ginv x i m l -
            coordChristoffel G Ginv x i k m * coordChristoffel G Ginv x j m l)) := by rfl

/-- Coordinate `(0, 4)` Riemann curvature components `R_{ijkl} = ∑_m R^m_{ijk} G_{ml}`. -/
def coordRiemann04 (G Ginv : Eucl n → Matrix (Fin n) (Fin n) ℝ) (x : Eucl n)
    (i j k l : Fin n) : ℝ :=
  ∑ m : Fin n, coordRiemann13 G Ginv x i j k m * G x m l

/-- Definitional formula for `coordRiemann04`. -/
theorem coordRiemann04_def (G Ginv : Eucl n → Matrix (Fin n) (Fin n) ℝ) (x : Eucl n)
    (i j k l : Fin n) :
    coordRiemann04 G Ginv x i j k l =
      ∑ m : Fin n, coordRiemann13 G Ginv x i j k m * G x m l := by rfl

/-- Coordinate `(0, 2)` Ricci tensor components `S_{jk} = ∑_i R^i_{ijk}`. -/
def coordRicci (G Ginv : Eucl n → Matrix (Fin n) (Fin n) ℝ) (x : Eucl n) (j k : Fin n) : ℝ :=
  ∑ i : Fin n, coordRiemann13 G Ginv x i j k i

/-- Definitional formula for `coordRicci`. -/
theorem coordRicci_def (G Ginv : Eucl n → Matrix (Fin n) (Fin n) ℝ) (x : Eucl n) (j k : Fin n) :
    coordRicci G Ginv x j k = ∑ i : Fin n, coordRiemann13 G Ginv x i j k i := by rfl

/-- Coordinate scalar curvature `κ = ∑_{j,k} Ginv_{jk} S_{jk}`. -/
def coordScalar (G Ginv : Eucl n → Matrix (Fin n) (Fin n) ℝ) (x : Eucl n) : ℝ :=
  ∑ j : Fin n, ∑ k : Fin n, Ginv x j k * coordRicci G Ginv x j k

/-- Definitional formula for `coordScalar`. -/
theorem coordScalar_def (G Ginv : Eucl n → Matrix (Fin n) (Fin n) ℝ) (x : Eucl n) :
    coordScalar G Ginv x = ∑ j : Fin n, ∑ k : Fin n, Ginv x j k * coordRicci G Ginv x j k := by rfl

/-- Coordinate squared-Ricci components `S²_{ij} = ∑_{a,b} S_{ia} Ginv_{ab} S_{bj}`. -/
def coordRicciSq (G Ginv : Eucl n → Matrix (Fin n) (Fin n) ℝ) (x : Eucl n) (i j : Fin n) : ℝ :=
  ∑ a : Fin n, ∑ b : Fin n, coordRicci G Ginv x i a * Ginv x a b * coordRicci G Ginv x b j

/-- Definitional formula for `coordRicciSq`. -/
theorem coordRicciSq_def (G Ginv : Eucl n → Matrix (Fin n) (Fin n) ℝ) (x : Eucl n) (i j : Fin n) :
    coordRicciSq G Ginv x i j =
      ∑ a : Fin n, ∑ b : Fin n,
        coordRicci G Ginv x i a * Ginv x a b * coordRicci G Ginv x b j := by rfl

section WithMetric

variable (U : TopologicalSpace.Opens (Eucl n))
  (G Ginv : Eucl n → Matrix (Fin n) (Fin n) ℝ)
  (hG : ∀ i j : Fin n, ContDiffOn ℝ ∞ (fun x ↦ G x i j) U.1)
  (hSymm : ∀ x ∈ U.1, (G x).IsSymm)
  (hInv : ∀ x ∈ U.1, G x * Ginv x = 1)

/-- Koszul coordinate formula for `∇_{∂_i} ∂_j = ∑_k Γ^k_{ij} ∂_k`. -/
theorem coordLC_coordVec (x : U) (i j : Fin n) :
    coordLC U G Ginv hG hSymm hInv (coordVec U j) x (coordVec U i x) =
      ∑ k : Fin n, coordChristoffel G Ginv x.1 i j k • coordVec U k x := by
  let g := coordMetric U G Ginv hG hSymm hInv
  let w := coordLC U G Ginv hG hSymm hInv (coordVec U j) x (coordVec U i x)
  suffices hrepr : ∀ k : Fin n, coordProj U k x w = coordChristoffel G Ginv x.1 i j k by
    conv_lhs => change w; rw [← sum_coordProj_smul_coordVec U x w]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hrepr k]
  intro k
  have hkos : ∀ l : Fin n, 2 * g x w (coordVec U l x) =
      coordDeriv (fun y ↦ G y j l) i x.1 + coordDeriv (fun y ↦ G y i l) j x.1 -
        coordDeriv (fun y ↦ G y i j) l x.1 := by
    intro l
    have hk := g.two_apply_leviCivitaConnection_eq_koszul
      ((contMDiff_coordVec U i x).mdifferentiableAt (by simp))
      ((contMDiff_coordVec U j x).mdifferentiableAt (by simp))
      ((contMDiff_coordVec U l x).mdifferentiableAt (by simp))
    rw [← coordLC_def U G Ginv hG hSymm hInv] at hk
    change 2 * g x w (coordVec U l x) = g.koszul (coordVec U i) (coordVec U j) (coordVec U l) x
      at hk
    rw [hk, ContMDiffNondegenerateMetric.koszul_apply]
    simp only [mlieBracket_coordVec, map_zero, zero_apply]
    have hg_pair (a b : Fin n) :
        (fun y : U ↦ g y (coordVec U a y) (coordVec U b y)) = fun y : U ↦ G y.1 a b :=
      funext fun y ↦ coordMetric_apply_coordVec U G Ginv hG hSymm hInv y a b
    have hli : (fun y : U ↦ G y.1 l i) = fun y : U ↦ G y.1 i l :=
      funext fun y ↦ congrFun (congrFun (hSymm y.1 y.2).eq i) l
    rw [hg_pair j l, hg_pair l i, hli, hg_pair i j,
      mvfderiv_restrict_coordVec U (diffAt_opens U (hG j l) x) i,
      mvfderiv_restrict_coordVec U (diffAt_opens U (hG i l) x) j,
      mvfderiv_restrict_coordVec U (diffAt_opens U (hG i j) x) l]
    ring
  have hgw (l : Fin n) : g x w (coordVec U l x) = ∑ m : Fin n, coordProj U m x w * G x.1 l m := by
    conv_lhs => rw [← sum_coordProj_smul_coordVec U x w]
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [coordMetric_apply_coordVec,
      show G x.1 m l = G x.1 l m from congrFun (congrFun (hSymm x.1 x.2).eq l) m]
  have hBA : Ginv x.1 * G x.1 = 1 := mul_eq_one_comm.mp (hInv x.1 x.2)
  calc coordProj U k x w
      = ∑ m : Fin n, coordProj U m x w * (Ginv x.1 * G x.1) k m := by
          rw [hBA]; simp [Matrix.one_apply]
    _ = ∑ l : Fin n, Ginv x.1 k l * g x w (coordVec U l x) := by
          simp_rw [Matrix.mul_apply, hgw, Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = coordChristoffel G Ginv x.1 i j k := by
          rw [coordChristoffel_def, Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ ↦ by
            linear_combination (1 / 2 : ℝ) * Ginv x.1 k l * hkos l

include hG hSymm hInv in
/-- The Christoffel symbols `y : U ↦ coordChristoffel G Ginv y.1 i j k` are smooth on `U`. -/
theorem contMDiff_coordChristoffel (i j k : Fin n) :
    ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) ∞ (fun y : U ↦ coordChristoffel G Ginv y.1 i j k) := by
  let cov := coordLC U G Ginv hG hSymm hInv
  have hsec := cov.contMDiff_apply (contMDiff_coordVec U i) (contMDiff_coordVec U j)
  have hp := (smoothCovForm_iff 0 (coordProj U k)).mp (smoothCovForm_coordProj U k)
    (fun _ y ↦ cov (coordVec U j) y (coordVec U i y)) (fun _ ↦ hsec)
  have hfun : (fun y : U ↦ coordChristoffel G Ginv y.1 i j k) =
      fun y : U ↦ evalCov 𝓘(ℝ, Eucl n) U 0 (coordProj U k y)
        (fun _ ↦ cov (coordVec U j) y (coordVec U i y)) := by
    funext y; rw [evalCov_zero]
    change coordChristoffel G Ginv y.1 i j k =
      coordProj U k y (cov (coordVec U j) y (coordVec U i y))
    rw [show cov (coordVec U j) y (coordVec U i y) =
      ∑ m : Fin n, coordChristoffel G Ginv y.1 i j m • coordVec U m y from
      coordLC_coordVec U G Ginv hG hSymm hInv y i j, map_sum]
    simp [map_smul, smul_eq_mul, coordProj_coordVec]
  rwa [hfun]

include hG hSymm hInv in
private theorem mvfderiv_coordChristoffel_coordVec (x : U) (m i j k : Fin n) :
    mvfderiv 𝓘(ℝ, Eucl n) (fun y : U ↦ coordChristoffel G Ginv y.1 i j k) x (coordVec U m x) =
      coordDeriv (fun z ↦ coordChristoffel G Ginv z i j k) m x.1 := by
  have hsm := contMDiff_coordChristoffel U G Ginv hG hSymm hInv i j k x
  have hcd := contMDiffAt_iff_contDiffAt.mp
    ((contMDiffAt_subtype_iff (f := fun z ↦ coordChristoffel G Ginv z i j k)).mp hsm)
  exact mvfderiv_restrict_coordVec U (hcd.differentiableAt (by simp)) m

private theorem cov_sum_smul_coordVec (cov : CovariantDerivative 𝓘(ℝ, Eucl n) (Eucl n)
    (TangentSpace 𝓘(ℝ, Eucl n) : U → Type _))
    {f : Fin n → U → ℝ} (hf : ∀ m, ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) ∞ (f m))
    (x : U) (v : TangentSpace 𝓘(ℝ, Eucl n) x) :
    cov (fun y ↦ ∑ m : Fin n, f m y • coordVec U m y) x v =
      ∑ m : Fin n, (mvfderiv 𝓘(ℝ, Eucl n) (f m) x v • coordVec U m x +
        f m x • cov (coordVec U m) x v) := by
  have hsum : ∀ s : Finset (Fin n),
      cov (fun y ↦ ∑ m ∈ s, f m y • coordVec U m y) x v =
        ∑ m ∈ s, (mvfderiv 𝓘(ℝ, Eucl n) (f m) x v • coordVec U m x +
          f m x • cov (coordVec U m) x v) := by
    intro s; induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        exact DFunLike.congr_fun (cov.isCovariantDerivativeOnUniv.zero (x := x) (by simp)) v
    | insert a s ha ih =>
        have ha_md : MDifferentiableAt 𝓘(ℝ, Eucl n) (𝓘(ℝ, Eucl n)).tangent
            (T% (f a • coordVec U a)) x :=
          ((hf a x).mdifferentiableAt (by simp)).smul_section
            ((contMDiff_coordVec U a x).mdifferentiableAt (by simp))
        have hs_sm : ContMDiff 𝓘(ℝ, Eucl n) (𝓘(ℝ, Eucl n)).tangent ∞
            (T% (fun y ↦ ∑ m ∈ s, f m y • coordVec U m y)) := by
          clear ih ha; induction s using Finset.induction_on with
          | empty =>
              exact (0 : ContMDiffSection 𝓘(ℝ, Eucl n) (Eucl n) ∞
                (TangentSpace 𝓘(ℝ, Eucl n) : U → Type _)).contMDiff
          | insert b t hb iht =>
              have htfun : (T% (fun y : U ↦ ∑ m ∈ insert b t, f m y • coordVec U m y)) =
                  (T% ((f b • coordVec U b) + fun y ↦ ∑ m ∈ t, f m y • coordVec U m y)) := by
                ext y <;> simp [Finset.sum_insert hb]
              rw [htfun]; exact ((hf b).smul_section (contMDiff_coordVec U b)).add_section iht
        have hadd := cov.isCovariantDerivativeOnUniv.add ha_md
          ((hs_sm x).mdifferentiableAt (by simp)) (by simp)
        have hleib := cov.isCovariantDerivativeOnUniv.leibniz
          ((contMDiff_coordVec U a x).mdifferentiableAt (by simp))
          ((hf a x).mdifferentiableAt (by simp)) (by simp)
        have hfun : (fun y : U ↦ ∑ m ∈ insert a s, f m y • coordVec U m y) =
            (f a • coordVec U a) + fun y ↦ ∑ m ∈ s, f m y • coordVec U m y := by
          funext y; simp [Finset.sum_insert ha]
        rw [hfun, DFunLike.congr_fun hadd v, add_apply, DFunLike.congr_fun hleib v, add_apply,
          _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
          Finset.sum_insert ha, ih, add_comm (f a x • _)]
  exact hsum Finset.univ

/-- Coordinate formula for `paperRiemann` on basis vectors `(∂_i, ∂_j, ∂_k)`. -/
theorem paperRiemann_coordLC_coordVec (x : U) (i j k : Fin n) :
    paperRiemann (coordLC U G Ginv hG hSymm hInv) x
        (coordVec U i x) (coordVec U j x) (coordVec U k x) =
      ∑ l : Fin n, coordRiemann13 G Ginv x.1 i j k l • coordVec U l x := by
  let cov := coordLC U G Ginv hG hSymm hInv
  rw [paperRiemann_apply,
    curvatureTensor_apply cov x (contMDiff_coordVec U i) (contMDiff_coordVec U j)
      (contMDiff_coordVec U k),
    curvatureOperator_apply, mlieBracket_coordVec, map_zero, sub_zero]
  have hcov_vec (a b : Fin n) :
      (fun y : U ↦ cov (coordVec U b) y (coordVec U a y)) =
        fun y : U ↦ ∑ m : Fin n, coordChristoffel G Ginv y.1 a b m • coordVec U m y :=
    funext fun y ↦ coordLC_coordVec U G Ginv hG hSymm hInv y a b
  have hstep (a b c : Fin n) :
      cov (fun y : U ↦ cov (coordVec U c) y (coordVec U b y)) x (coordVec U a x) =
        ∑ l : Fin n, (coordDeriv (fun z ↦ coordChristoffel G Ginv z b c l) a x.1 +
          ∑ m : Fin n, coordChristoffel G Ginv x.1 b c m *
            coordChristoffel G Ginv x.1 a m l) • coordVec U l x := by
    rw [hcov_vec b c,
      cov_sum_smul_coordVec U cov
        (fun m ↦ contMDiff_coordChristoffel U G Ginv hG hSymm hInv b c m) x (coordVec U a x)]
    simp_rw [mvfderiv_coordChristoffel_coordVec U G Ginv hG hSymm hInv x a b c,
      show ∀ m, cov (coordVec U m) x (coordVec U a x) =
        ∑ l : Fin n, coordChristoffel G Ginv x.1 a m l • coordVec U l x from
        fun m ↦ coordLC_coordVec U G Ginv hG hSymm hInv x a m,
      Finset.smul_sum, smul_smul, Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [add_smul, Finset.sum_smul]
  rw [hstep i j k, hstep j i k, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← sub_smul, ← neg_smul, coordRiemann13_def]; congr 1
  have hring (a b S₁ S₂ : ℝ) : -(a + S₁ - (b + S₂)) = -(a - b + (S₁ - S₂)) := by ring
  rw [hring, ← Finset.sum_sub_distrib]

/-- Coordinate formula for `paperRiemann04` on `![∂_i, ∂_j, ∂_k, ∂_l]`. -/
theorem paperRiemann04_coordLC_coordVec (x : U) (i j k l : Fin n) :
    paperRiemann04 (coordMetric U G Ginv hG hSymm hInv) (coordLC U G Ginv hG hSymm hInv) x
        ![coordVec U i x, coordVec U j x, coordVec U k x, coordVec U l x] =
      coordRiemann04 G Ginv x.1 i j k l := by
  rw [paperRiemann04_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  change coordMetric U G Ginv hG hSymm hInv x
      (paperRiemann (coordLC U G Ginv hG hSymm hInv) x
        (coordVec U i x) (coordVec U j x) (coordVec U k x)) (coordVec U l x) = _
  rw [paperRiemann_coordLC_coordVec, map_sum]
  simp only [FunLike.coe_sum, Finset.sum_apply, map_smul, _root_.smul_apply, smul_eq_mul,
    coordMetric_apply_coordVec, coordRiemann04_def]

/-- Coordinate formula for `paperRicci` on `(∂_j, ∂_k)`. -/
theorem paperRicci_coordLC_coordVec (x : U) (j k : Fin n) :
    paperRicci (coordLC U G Ginv hG hSymm hInv) x (coordVec U j x) (coordVec U k x) =
      coordRicci G Ginv x.1 j k := by
  rw [paperRicci_apply,
    (coordLC U G Ginv hG hSymm hInv).ricciTensor_eq_sum x (coordBasis U x),
    ← Finset.sum_neg_distrib, coordRicci_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coordBasis_apply, coordBasis_repr_apply, ← map_neg (coordProj U i x),
    ← paperRiemann_apply, paperRiemann_coordLC_coordVec, map_sum]
  simp [coordProj_coordVec]

/-- Coordinate formula for `paperRicciOp` on `∂_j`:
`𝓢(∂_j) = ∑_k (∑_l S_{jl} Ginv_{lk}) ∂_k`. -/
theorem paperRicciOp_coordLC_coordVec (x : U) (j : Fin n) :
    paperRicciOp (coordMetric U G Ginv hG hSymm hInv) (coordLC U G Ginv hG hSymm hInv) x
        (coordVec U j x) =
      ∑ k : Fin n, (∑ l : Fin n, coordRicci G Ginv x.1 j l * Ginv x.1 l k) • coordVec U k x := by
  let g := coordMetric U G Ginv hG hSymm hInv
  let cov := coordLC U G Ginv hG hSymm hInv
  have hBA : Ginv x.1 * G x.1 = 1 := mul_eq_one_comm.mp (hInv x.1 x.2)
  refine sub_eq_zero.mp ((g.nondegenerate x).1 _ fun v ↦ ?_)
  have hbasis (m : Fin n) :
      g x (paperRicciOp g cov x (coordVec U j x) -
        ∑ k : Fin n, (∑ l : Fin n, coordRicci G Ginv x.1 j l * Ginv x.1 l k) • coordVec U k x)
        (coordVec U m x) = 0 := by
    rw [map_sub, sub_apply, apply_paperRicciOp_apply,
      show paperRicci cov x (coordVec U j x) (coordVec U m x) = coordRicci G Ginv x.1 j m from
        paperRicci_coordLC_coordVec U G Ginv hG hSymm hInv x j m,
      map_sum, FunLike.coe_sum, Finset.sum_apply]
    have hsum : ∑ k : Fin n,
          (g x ((∑ l : Fin n, coordRicci G Ginv x.1 j l * Ginv x.1 l k) • coordVec U k x))
            (coordVec U m x) = coordRicci G Ginv x.1 j m := by
      simp_rw [map_smul, _root_.smul_apply, smul_eq_mul,
        show ∀ k, g x (coordVec U k x) (coordVec U m x) = G x.1 k m from
          fun k ↦ coordMetric_apply_coordVec U G Ginv hG hSymm hInv x k m,
        Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      have h1 : ∑ l : Fin n, coordRicci G Ginv x.1 j l * (Ginv x.1 * G x.1) l m =
          coordRicci G Ginv x.1 j m := by rw [hBA]; simp [Matrix.one_apply]
      simpa only [Matrix.mul_apply, Finset.mul_sum] using h1
    rw [hsum, sub_self]
  rw [← sum_coordProj_smul_coordVec U x v, map_sum]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [map_smul, smul_eq_mul, ContinuousLinearMap.toBilinForm_apply]
  change coordProj U m x v * g x _ (coordVec U m x) = 0
  rw [hbasis m, mul_zero]

/-- Coordinate formula for `paperScalar` at `x`: `κ(x) = ∑_{j,k} Ginv_{jk} S_{jk}`. -/
theorem paperScalar_coordLC (x : U) :
    paperScalar (coordMetric U G Ginv hG hSymm hInv) (coordLC U G Ginv hG hSymm hInv) x =
      coordScalar G Ginv x.1 := by
  let g := coordMetric U G Ginv hG hSymm hInv
  let cov := coordLC U G Ginv hG hSymm hInv
  have hGinv_symm := isSymm_of_isSymm_mul_eq_one (hSymm x.1 x.2) (hInv x.1 x.2)
  rw [paperScalar_def, g.scalarCurvature_eq_trace_ricciOp cov x]
  have hneg : -(LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Eucl n) x) (g.ricciOp cov x)) =
      LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Eucl n) x) (paperRicciOp g cov x) := by
    rw [paperRicciOp_def, map_neg]
  rw [hneg, LinearMap.trace_eq_matrix_trace ℝ (coordBasis U x), coordScalar_def]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coordBasis_repr_apply, coordBasis_apply, paperRicciOp_coordLC_coordVec, map_sum]
  simp only [map_smul, smul_eq_mul, coordProj_coordVec, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show Ginv x.1 k j = Ginv x.1 j k from congrFun (congrFun hGinv_symm.eq j) k, mul_comm]

/-- Coordinate formula for `paperRicciSq` on `(∂_i, ∂_j)`:
`S²_{ij} = ∑_{a,b} S_{ia} Ginv_{ab} S_{bj}`. -/
theorem paperRicciSq_coordLC_coordVec (x : U) (i j : Fin n) :
    paperRicciSq (coordMetric U G Ginv hG hSymm hInv) (coordLC U G Ginv hG hSymm hInv) x
        (coordVec U i x) (coordVec U j x) =
      coordRicciSq G Ginv x.1 i j := by
  rw [paperRicciSq_apply, paperRicciOp_coordLC_coordVec, map_sum]
  simp only [LinearMap.coe_sum, Finset.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    paperRicci_coordLC_coordVec, Finset.sum_mul, coordRicciSq_def]
  rw [Finset.sum_comm]

/-- Master coordinate formula for `covDeriv0k` of any smooth `(0, p + 1)` tensor `T` on
basis vectors `∂_i` and `(∂_{idx 0}, ..., ∂_{idx p})`. -/
theorem covDeriv0k_coordLC_coordVec (p : ℕ) {T : Π y : U, CovForm 𝓘(ℝ, Eucl n) U p y}
    (hT : SmoothCovForm (I := 𝓘(ℝ, Eucl n)) p T) {x : U}
    {Tcomp : Eucl n → (Fin (p + 1) → Fin n) → ℝ}
    (hTcomp_diff : ∀ idx, DifferentiableAt ℝ (fun z ↦ Tcomp z idx) x.1)
    (hTcomp_eq : ∀ (y : U) (idx : Fin (p + 1) → Fin n),
      evalCov 𝓘(ℝ, Eucl n) U p (T y) (fun s ↦ coordVec U (idx s) y) = Tcomp y.1 idx)
    (i : Fin n) (idx : Fin (p + 1) → Fin n) :
    covDeriv0k (coordLC U G Ginv hG hSymm hInv) p T x (coordVec U i x)
        (fun s ↦ coordVec U (idx s) x) =
      coordDeriv (fun z ↦ Tcomp z idx) i x.1 -
        ∑ s : Fin (p + 1), ∑ m : Fin n,
          coordChristoffel G Ginv x.1 i (idx s) m * Tcomp x.1 (Function.update idx s m) := by
  rw [covDeriv0k_def,
    evalCov_covFormConnOfCov 𝓘(ℝ, Eucl n) U (coordLC U G Ginv hG hSymm hInv) p
      (((smoothCovForm_def p T).mp hT x).mdifferentiableAt (by simp))
      (fun s ↦ (contMDiff_coordVec U (idx s) x).mdifferentiableAt (by simp)) (coordVec U i x)]
  have hfun : (fun y : U ↦ evalCov 𝓘(ℝ, Eucl n) U p (T y) (fun s ↦ coordVec U (idx s) y)) =
      fun y : U ↦ Tcomp y.1 idx := funext fun y ↦ hTcomp_eq y idx
  rw [hfun, mvfderiv_restrict_coordVec U (hTcomp_diff idx) i]; congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [coordLC_coordVec U G Ginv hG hSymm hInv x i (idx s), ← toMultilinear_apply,
    MultilinearMap.map_update_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [MultilinearMap.map_update_smul, RingHom.id_apply, smul_eq_mul, toMultilinear_apply]
  have hupd : Function.update (fun r ↦ coordVec U (idx r) x) s (coordVec U m x) =
      fun r ↦ coordVec U (Function.update idx s m r) x := by
    ext r; by_cases hr : r = s <;> simp [hr]
  rw [hupd, hTcomp_eq x (Function.update idx s m)]

/-- Coordinate formula for `covDeriv0k` (`p = 0`) of `coordOneForm U om hom`. -/
theorem covDeriv0k_coordOneForm (om : Eucl n → Fin n → ℝ)
    (hom : ∀ i : Fin n, ContDiffOn ℝ ∞ (fun x ↦ om x i) U.1) (x : U) (i j : Fin n) :
    covDeriv0k (coordLC U G Ginv hG hSymm hInv) 0 (oneFormToCovForm (coordOneForm U om hom)) x
        (coordVec U i x) ![coordVec U j x] =
      coordDeriv (fun z ↦ om z j) i x.1 -
        ∑ m : Fin n, coordChristoffel G Ginv x.1 i j m * om x.1 m := by
  rw [show ![coordVec U j x] = fun s : Fin 1 ↦ coordVec U ((fun _ ↦ j) s) x by
        ext s; fin_cases s; rfl,
    covDeriv0k_coordLC_coordVec U G Ginv hG hSymm hInv 0
      (smoothCovForm_oneFormToCovForm (coordOneForm U om hom))
      (Tcomp := fun z idx ↦ om z (idx 0)) (fun idx ↦ diffAt_opens U (hom (idx 0)) x)
      (fun y idx ↦ by
        rw [evalCov_zero, oneFormToCovForm_apply, ← evalOneForm_def, evalOneForm_coordOneForm])
      i (fun _ ↦ j)]
  simp

/-- Coordinate formula for `covDeriv0k` (`p = 1`) of a smooth `(0, 2)` tensor `Z`. -/
theorem covDeriv0k_p1_coordVec {Z : Π y : U, CovForm 𝓘(ℝ, Eucl n) U 1 y}
    (hZ : SmoothCovForm (I := 𝓘(ℝ, Eucl n)) 1 Z) {x : U}
    {Zcomp : Eucl n → Matrix (Fin n) (Fin n) ℝ}
    (hZcomp : ∀ a b : Fin n, DifferentiableAt ℝ (fun z ↦ Zcomp z a b) x.1)
    (hZeq : ∀ (y : U) (a b : Fin n),
      evalCov 𝓘(ℝ, Eucl n) U 1 (Z y) ![coordVec U a y, coordVec U b y] = Zcomp y.1 a b)
    (i j k : Fin n) :
    covDeriv0k (coordLC U G Ginv hG hSymm hInv) 1 Z x (coordVec U i x)
        ![coordVec U j x, coordVec U k x] =
      coordDeriv (fun z ↦ Zcomp z j k) i x.1 -
        ∑ m : Fin n,
          (coordChristoffel G Ginv x.1 i j m * Zcomp x.1 m k +
            coordChristoffel G Ginv x.1 i k m * Zcomp x.1 j m) := by
  have htuple (y : U) (idx : Fin 2 → Fin n) :
      (fun s : Fin 2 ↦ coordVec U (idx s) y) = ![coordVec U (idx 0) y, coordVec U (idx 1) y] := by
    ext s; fin_cases s <;> rfl
  rw [show ![coordVec U j x, coordVec U k x] = fun s ↦ coordVec U (![j, k] s) x by
        ext s; fin_cases s <;> rfl,
    covDeriv0k_coordLC_coordVec U G Ginv hG hSymm hInv 1 hZ
      (Tcomp := fun z idx ↦ Zcomp z (idx 0) (idx 1))
      (fun idx ↦ hZcomp (idx 0) (idx 1)) (fun y idx ↦ by rw [htuple, hZeq]) i ![j, k]]
  congr 1; rw [Fin.sum_univ_two, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hu0 : Function.update ![j, k] 0 m = ![m, k] := by ext s; fin_cases s <;> rfl
  have hu1 : Function.update ![j, k] 1 m = ![j, m] := by ext s; fin_cases s <;> rfl
  rw [hu0, hu1]; rfl

/-- Coordinate formula for `covDeriv0k` (`p = 1`) of `coordBilin U Z`. -/
theorem covDeriv0k_coordBilin {Z : Eucl n → Matrix (Fin n) (Fin n) ℝ}
    (hZ : ∀ a b : Fin n, ContDiffOn ℝ ∞ (fun z ↦ Z z a b) U.1) (x : U) (i j k : Fin n) :
    covDeriv0k (coordLC U G Ginv hG hSymm hInv) 1 (coordBilin U Z) x (coordVec U i x)
        ![coordVec U j x, coordVec U k x] =
      coordDeriv (fun z ↦ Z z j k) i x.1 -
        ∑ m : Fin n,
          (coordChristoffel G Ginv x.1 i j m * Z x.1 m k +
            coordChristoffel G Ginv x.1 i k m * Z x.1 j m) :=
  covDeriv0k_p1_coordVec U G Ginv hG hSymm hInv (smoothCovForm_coordBilin U hZ)
    (fun a b ↦ diffAt_opens U (hZ a b) x) (fun y a b ↦ evalCov_coordBilin_coordVec U Z y a b)
    i j k

/-- Coordinate formula for `covDeriv0k` (`p = 3`) of any smooth `(0, 4)` tensor `T`. -/
theorem covDeriv0k_p3_coordVec {T : Π y : U, CovForm 𝓘(ℝ, Eucl n) U 3 y}
    (hT : SmoothCovForm (I := 𝓘(ℝ, Eucl n)) 3 T) {x : U}
    {Tcomp : Eucl n → Fin n → Fin n → Fin n → Fin n → ℝ}
    (hTcomp : ∀ a b c d : Fin n, DifferentiableAt ℝ (fun z ↦ Tcomp z a b c d) x.1)
    (hTeq : ∀ (y : U) (a b c d : Fin n),
      evalCov 𝓘(ℝ, Eucl n) U 3 (T y)
        ![coordVec U a y, coordVec U b y, coordVec U c y, coordVec U d y] = Tcomp y.1 a b c d)
    (h i j k l : Fin n) :
    covDeriv0k (coordLC U G Ginv hG hSymm hInv) 3 T x (coordVec U h x)
        ![coordVec U i x, coordVec U j x, coordVec U k x, coordVec U l x] =
      coordDeriv (fun z ↦ Tcomp z i j k l) h x.1 -
        ∑ m : Fin n,
          (coordChristoffel G Ginv x.1 h i m * Tcomp x.1 m j k l +
            coordChristoffel G Ginv x.1 h j m * Tcomp x.1 i m k l +
            coordChristoffel G Ginv x.1 h k m * Tcomp x.1 i j m l +
            coordChristoffel G Ginv x.1 h l m * Tcomp x.1 i j k m) := by
  have htuple (y : U) (idx : Fin 4 → Fin n) :
      (fun s : Fin 4 ↦ coordVec U (idx s) y) =
        ![coordVec U (idx 0) y, coordVec U (idx 1) y,
          coordVec U (idx 2) y, coordVec U (idx 3) y] := by ext s; fin_cases s <;> rfl
  rw [show ![coordVec U i x, coordVec U j x, coordVec U k x, coordVec U l x] =
        fun s ↦ coordVec U (![i, j, k, l] s) x by ext s; fin_cases s <;> rfl,
    covDeriv0k_coordLC_coordVec U G Ginv hG hSymm hInv 3 hT
      (Tcomp := fun z idx ↦ Tcomp z (idx 0) (idx 1) (idx 2) (idx 3))
      (fun idx ↦ hTcomp (idx 0) (idx 1) (idx 2) (idx 3))
      (fun y idx ↦ by rw [htuple, hTeq]) h ![i, j, k, l]]
  congr 1; rw [Fin.sum_univ_four]; simp only [Finset.sum_add_distrib]
  have hu0 (m : Fin n) : Function.update ![i, j, k, l] 0 m = ![m, j, k, l] := by
    ext s; fin_cases s <;> rfl
  have hu1 (m : Fin n) : Function.update ![i, j, k, l] 1 m = ![i, m, k, l] := by
    ext s; fin_cases s <;> rfl
  have hu2 (m : Fin n) : Function.update ![i, j, k, l] 2 m = ![i, j, m, l] := by
    ext s; fin_cases s <;> rfl
  have hu3 (m : Fin n) : Function.update ![i, j, k, l] 3 m = ![i, j, k, m] := by
    ext s; fin_cases s <;> rfl
  simp_rw [hu0, hu1, hu2, hu3]; rfl

/-- Coordinate formula for `covDeriv0k` (`p = 3`) of `coordTensor04 U T`. -/
theorem covDeriv0k_coordTensor04 {T : Eucl n → Fin n → Fin n → Fin n → Fin n → ℝ}
    (hT : ∀ a b c d : Fin n, ContDiffOn ℝ ∞ (fun z ↦ T z a b c d) U.1)
    (x : U) (h i j k l : Fin n) :
    covDeriv0k (coordLC U G Ginv hG hSymm hInv) 3 (coordTensor04 U T) x (coordVec U h x)
        ![coordVec U i x, coordVec U j x, coordVec U k x, coordVec U l x] =
      coordDeriv (fun z ↦ T z i j k l) h x.1 -
        ∑ m : Fin n,
          (coordChristoffel G Ginv x.1 h i m * T x.1 m j k l +
            coordChristoffel G Ginv x.1 h j m * T x.1 i m k l +
            coordChristoffel G Ginv x.1 h k m * T x.1 i j m l +
            coordChristoffel G Ginv x.1 h l m * T x.1 i j k m) :=
  covDeriv0k_p3_coordVec U G Ginv hG hSymm hInv (smoothCovForm_coordTensor04 U hT)
    (fun a b c d ↦ diffAt_opens U (hT a b c d) x)
    (fun y a b c d ↦ evalCov_coordTensor04_coordVec U T y a b c d) h i j k l

end WithMetric

/-! ### 2. Coordinate Characterizations of Algebraic Actions and Conditions `(B1)-(B4)` -/

section AlgebraicAndConditions

variable (U : TopologicalSpace.Opens (Eucl n))

/-- Coordinate formula for `curvatureActML` on basis tuples `fun s ↦ coordVec U (idx s) x`. -/
theorem curvatureActML_coordVec {k : ℕ} {x : U}
    (B : TangentSpace 𝓘(ℝ, Eucl n) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Eucl n) x →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, Eucl n) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Eucl n) x)
    (Bcomp : Fin n → Fin n → Fin n → Fin n → ℝ)
    (hB : ∀ a b c : Fin n, B (coordVec U a x) (coordVec U b x) (coordVec U c x) =
      ∑ m : Fin n, Bcomp a b c m • coordVec U m x)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ TangentSpace 𝓘(ℝ, Eucl n) x) ℝ)
    (a b : Fin n) (idx : Fin k → Fin n) :
    curvatureActML B T (coordVec U a x) (coordVec U b x) (fun s ↦ coordVec U (idx s) x) =
      -∑ s : Fin k, ∑ m : Fin n, Bcomp a b (idx s) m *
        T (fun r ↦ coordVec U (Function.update idx s m r) x) := by
  rw [curvatureActML_apply]; congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [hB a b (idx s), MultilinearMap.map_update_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [MultilinearMap.map_update_smul, RingHom.id_apply, smul_eq_mul]; congr 2
  ext r; by_cases hr : r = s <;> simp [hr]

/-- Coordinate formula for `tachibanaML` on basis tuples `fun s ↦ coordVec U (idx s) x`. -/
theorem tachibanaML_coordVec {k : ℕ} {x : U}
    (A : BilinForm ℝ (TangentSpace 𝓘(ℝ, Eucl n) x))
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ TangentSpace 𝓘(ℝ, Eucl n) x) ℝ)
    (a b : Fin n) (idx : Fin k → Fin n) :
    tachibanaML A T (coordVec U a x) (coordVec U b x) (fun s ↦ coordVec U (idx s) x) =
      -∑ s : Fin k,
        (A (coordVec U b x) (coordVec U (idx s) x) *
          T (fun r ↦ coordVec U (Function.update idx s a r) x) -
        A (coordVec U a x) (coordVec U (idx s) x) *
          T (fun r ↦ coordVec U (Function.update idx s b r) x)) := by
  rw [tachibanaML_apply]; congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [MultilinearMap.map_update_sub, MultilinearMap.map_update_smul,
    MultilinearMap.map_update_smul, RingHom.id_apply, RingHom.id_apply, smul_eq_mul, smul_eq_mul]
  have hupd (c : Fin n) :
      Function.update (fun r ↦ coordVec U (idx r) x) s (coordVec U c x) =
        fun r ↦ coordVec U (Function.update idx s c r) x := by
    ext r; by_cases hr : r = s <;> simp [hr]
  rw [hupd a, hupd b]

/-- Coordinate evaluation of `kulkarniNomizu` on `(∂_i, ∂_j, ∂_k, ∂_l)`. -/
theorem kulkarniNomizu_coordVec {x : U}
    (A B : BilinForm ℝ (TangentSpace 𝓘(ℝ, Eucl n) x)) (i j k l : Fin n) :
    kulkarniNomizu A B (coordVec U i x) (coordVec U j x) (coordVec U k x) (coordVec U l x) =
      A (coordVec U i x) (coordVec U l x) * B (coordVec U j x) (coordVec U k x) +
      A (coordVec U j x) (coordVec U k x) * B (coordVec U i x) (coordVec U l x) -
      A (coordVec U i x) (coordVec U k x) * B (coordVec U j x) (coordVec U l x) -
      A (coordVec U j x) (coordVec U l x) * B (coordVec U i x) (coordVec U k x) :=
  kulkarniNomizu_apply A B _ _ _ _

private def covDeriv0kML
    (cov : CovariantDerivative 𝓘(ℝ, Eucl n) (Eucl n) (TangentSpace 𝓘(ℝ, Eucl n) : U → Type _))
    (p : ℕ) (T : Π y : U, CovForm 𝓘(ℝ, Eucl n) U p y) (x : U) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin (p + 2) ↦ TangentSpace 𝓘(ℝ, Eucl n) x) ℝ :=
  toMultilinear 𝓘(ℝ, Eucl n) U (p + 1) (covFormConnOfCov 𝓘(ℝ, Eucl n) U cov p T x)

private theorem covDeriv0kML_apply
    (cov : CovariantDerivative 𝓘(ℝ, Eucl n) (Eucl n) (TangentSpace 𝓘(ℝ, Eucl n) : U → Type _))
    (p : ℕ) (T : Π y : U, CovForm 𝓘(ℝ, Eucl n) U p y) (x : U)
    (v : Fin (p + 2) → TangentSpace 𝓘(ℝ, Eucl n) x) :
    covDeriv0kML U cov p T x v = covDeriv0k cov p T x (v 0) (Fin.tail v) := by
  rw [covDeriv0kML, toMultilinear_apply, evalCov_succ, covDeriv0k_def]

private def oneFormTimesCovML (p : ℕ) (α : SmoothForm 𝓘(ℝ, Eucl n) U ℝ 1) {x : U}
    (T : CovForm 𝓘(ℝ, Eucl n) U p x) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin (p + 2) ↦ TangentSpace 𝓘(ℝ, Eucl n) x) ℝ :=
  (multilinearCurryLeftEquiv (RingHom.id ℝ)
      (fun _ : Fin (p + 2) ↦ TangentSpace 𝓘(ℝ, Eucl n) x) ℝ).symm
    ((oneFormToCovForm α x).toLinearMap.smulRight (toMultilinear 𝓘(ℝ, Eucl n) U p T))

private theorem oneFormTimesCovML_apply (p : ℕ) (α : SmoothForm 𝓘(ℝ, Eucl n) U ℝ 1) {x : U}
    (T : CovForm 𝓘(ℝ, Eucl n) U p x) (v : Fin (p + 2) → TangentSpace 𝓘(ℝ, Eucl n) x) :
    oneFormTimesCovML U p α T v =
      evalOneForm α x (v 0) * evalCov 𝓘(ℝ, Eucl n) U p T (Fin.tail v) := by
  rw [oneFormTimesCovML, multilinearCurryLeftEquiv_symm_apply]
  change (((oneFormToCovForm α x).toLinearMap (v 0)) •
    toMultilinear 𝓘(ℝ, Eucl n) U p T) (Fin.tail v) = _
  rw [_root_.smul_apply, smul_eq_mul, ContinuousLinearMap.coe_coe,
    oneFormToCovForm_apply, evalOneForm_def, toMultilinear_apply]

private def cycSumFin5 {V : Type*} [AddCommGroup V] [Module ℝ V]
    (M : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 5 ↦ V) ℝ) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin 5 ↦ V) ℝ :=
  M + M.domDomCongr (Equiv.swap 0 2 * Equiv.swap 0 1) +
    M.domDomCongr (Equiv.swap 0 1 * Equiv.swap 0 2)

private theorem cycSumFin5_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (M : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 5 ↦ V) ℝ) (v : Fin 5 → V) :
    cycSumFin5 M v =
      M v + M ![v 1, v 2, v 0, v 3, v 4] + M ![v 2, v 0, v 1, v 3, v 4] := by
  let σ₁ : Equiv.Perm (Fin 5) := Equiv.swap 0 2 * Equiv.swap 0 1
  let σ₂ : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 0 2
  have h1 : v ∘ σ₁ = ![v 1, v 2, v 0, v 3, v 4] := by
    ext s; fin_cases s <;> exact congrArg v (by decide)
  have h2 : v ∘ σ₂ = ![v 2, v 0, v 1, v 3, v 4] := by
    ext s; fin_cases s <;> exact congrArg v (by decide)
  simp only [cycSumFin5, _root_.add_apply, MultilinearMap.domDomCongr_apply]
  change M v + M (v ∘ σ₁) + M (v ∘ σ₂) = _; rw [h1, h2]

private theorem tail_vec5 {α : Type*} (a b c d e : α) :
    Fin.tail ![a, b, c, d, e] = ![b, c, d, e] := by ext s; fin_cases s <;> rfl

private theorem fin5_coordVec (x : U) (idx : Fin 5 → Fin n) :
    (fun s : Fin 5 ↦ coordVec U (idx s) x) =
      ![coordVec U (idx 0) x, coordVec U (idx 1) x, coordVec U (idx 2) x,
        coordVec U (idx 3) x, coordVec U (idx 4) x] := by ext s; fin_cases s <;> rfl

/-- Basis characterization of `CondB1` on `U : Opens (Eucl n)`. -/
theorem condB1_iff_coordVec
    (cov : CovariantDerivative 𝓘(ℝ, Eucl n) (Eucl n) (TangentSpace 𝓘(ℝ, Eucl n) : U → Type _))
    (T : Π y : U, CovForm 𝓘(ℝ, Eucl n) U 3 y) :
    CondB1 cov T ↔
      ∀ (x : U) (h i j k l : Fin n),
        covDeriv0k cov 3 T x (coordVec U h x)
          ![coordVec U i x, coordVec U j x, coordVec U k x, coordVec U l x] +
        covDeriv0k cov 3 T x (coordVec U i x)
          ![coordVec U j x, coordVec U h x, coordVec U k x, coordVec U l x] +
        covDeriv0k cov 3 T x (coordVec U j x)
          ![coordVec U h x, coordVec U i x, coordVec U k x, coordVec U l x] = 0 := by
  rw [condB1_iff]
  refine ⟨fun H x h i j k l ↦ H x _ _ _ _ _, fun H x vh vi vj vk vl ↦ ?_⟩
  have hM : cycSumFin5 (covDeriv0kML U cov 3 T x) = 0 := by
    rw [multilinearMap_eq_zero_iff_coordVec U]; intro idx
    rw [cycSumFin5_apply, fin5_coordVec]
    simp only [covDeriv0kML_apply, Matrix.cons_val_zero, tail_vec5]
    exact H x (idx 0) (idx 1) (idx 2) (idx 3) (idx 4)
  have hv := DFunLike.congr_fun hM ![vh, vi, vj, vk, vl]
  rw [cycSumFin5_apply, _root_.zero_apply] at hv
  simpa only [covDeriv0kML_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, tail_vec5]
    using hv

/-- Basis characterization of `CondB2` on `U : Opens (Eucl n)`. -/
theorem condB2_iff_coordVec (T : Π y : U, CovForm 𝓘(ℝ, Eucl n) U 3 y)
    (α : SmoothForm 𝓘(ℝ, Eucl n) U ℝ 1) :
    CondB2 T α ↔
      ∀ (x : U) (h i j k l : Fin n),
        evalOneForm α x (coordVec U h x) *
          evalCov 𝓘(ℝ, Eucl n) U 3 (T x)
            ![coordVec U i x, coordVec U j x, coordVec U k x, coordVec U l x] +
        evalOneForm α x (coordVec U i x) *
          evalCov 𝓘(ℝ, Eucl n) U 3 (T x)
            ![coordVec U j x, coordVec U h x, coordVec U k x, coordVec U l x] +
        evalOneForm α x (coordVec U j x) *
          evalCov 𝓘(ℝ, Eucl n) U 3 (T x)
            ![coordVec U h x, coordVec U i x, coordVec U k x, coordVec U l x] = 0 := by
  rw [condB2_iff]
  refine ⟨fun H x h i j k l ↦ H x _ _ _ _ _, fun H x vh vi vj vk vl ↦ ?_⟩
  have hM : cycSumFin5 (oneFormTimesCovML U 3 α (T x)) = 0 := by
    rw [multilinearMap_eq_zero_iff_coordVec U]; intro idx
    rw [cycSumFin5_apply, fin5_coordVec]
    simp only [oneFormTimesCovML_apply, Matrix.cons_val_zero, tail_vec5]
    exact H x (idx 0) (idx 1) (idx 2) (idx 3) (idx 4)
  have hv := DFunLike.congr_fun hM ![vh, vi, vj, vk, vl]
  rw [cycSumFin5_apply, _root_.zero_apply] at hv
  simpa only [oneFormTimesCovML_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons, tail_vec5] using hv

/-- Basis characterization of `CondB3` on `U : Opens (Eucl n)`. -/
theorem condB3_iff_coordVec
    (cov : CovariantDerivative 𝓘(ℝ, Eucl n) (Eucl n) (TangentSpace 𝓘(ℝ, Eucl n) : U → Type _))
    (T : Π y : U, CovForm 𝓘(ℝ, Eucl n) U 3 y) (α : SmoothForm 𝓘(ℝ, Eucl n) U ℝ 1) :
    CondB3 cov T α ↔
      ∀ (x : U) (h i j k l : Fin n),
        covDeriv0k cov 3 T x (coordVec U h x)
          ![coordVec U i x, coordVec U j x, coordVec U k x, coordVec U l x] +
        covDeriv0k cov 3 T x (coordVec U i x)
          ![coordVec U j x, coordVec U h x, coordVec U k x, coordVec U l x] +
        covDeriv0k cov 3 T x (coordVec U j x)
          ![coordVec U h x, coordVec U i x, coordVec U k x, coordVec U l x] =
        evalOneForm α x (coordVec U h x) *
          evalCov 𝓘(ℝ, Eucl n) U 3 (T x)
            ![coordVec U i x, coordVec U j x, coordVec U k x, coordVec U l x] +
        evalOneForm α x (coordVec U i x) *
          evalCov 𝓘(ℝ, Eucl n) U 3 (T x)
            ![coordVec U j x, coordVec U h x, coordVec U k x, coordVec U l x] +
        evalOneForm α x (coordVec U j x) *
          evalCov 𝓘(ℝ, Eucl n) U 3 (T x)
            ![coordVec U h x, coordVec U i x, coordVec U k x, coordVec U l x] := by
  rw [condB3_iff]
  refine ⟨fun H x h i j k l ↦ H x _ _ _ _ _, fun H x vh vi vj vk vl ↦ ?_⟩
  have hLR : cycSumFin5 (covDeriv0kML U cov 3 T x) =
      cycSumFin5 (oneFormTimesCovML U 3 α (T x)) :=
    multilinearMap_ext_coordVec U fun idx ↦ by
      rw [cycSumFin5_apply, cycSumFin5_apply, fin5_coordVec]
      simp only [covDeriv0kML_apply, oneFormTimesCovML_apply, Matrix.cons_val_zero, tail_vec5]
      exact H x (idx 0) (idx 1) (idx 2) (idx 3) (idx 4)
  have hv := DFunLike.congr_fun hLR ![vh, vi, vj, vk, vl]
  rw [cycSumFin5_apply, cycSumFin5_apply] at hv
  simpa only [covDeriv0kML_apply, oneFormTimesCovML_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons, tail_vec5] using hv

private def altDiffFin3 {V : Type*} [AddCommGroup V] [Module ℝ V]
    (M : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 3 ↦ V) ℝ) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin 3 ↦ V) ℝ :=
  M - M.domDomCongr (Equiv.swap 0 1)

private theorem altDiffFin3_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (M : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 3 ↦ V) ℝ) (v : Fin 3 → V) :
    altDiffFin3 M v = M v - M ![v 1, v 0, v 2] := by
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have h1 : v ∘ τ = ![v 1, v 0, v 2] := by
    ext s; fin_cases s <;> exact congrArg v (by decide)
  simp only [altDiffFin3, _root_.sub_apply, MultilinearMap.domDomCongr_apply]
  change M v - M (v ∘ τ) = _; rw [h1]

private theorem tail_vec3 {α : Type*} (a b c : α) :
    Fin.tail ![a, b, c] = ![b, c] := by ext s; fin_cases s <;> rfl

/-- Basis characterization of `CondB4` on `U : Opens (Eucl n)`. -/
theorem condB4_iff_coordVec
    (cov : CovariantDerivative 𝓘(ℝ, Eucl n) (Eucl n) (TangentSpace 𝓘(ℝ, Eucl n) : U → Type _))
    (Z : Π y : U, CovForm 𝓘(ℝ, Eucl n) U 1 y) (α : SmoothForm 𝓘(ℝ, Eucl n) U ℝ 1) :
    CondB4 cov Z α ↔
      ∀ (x : U) (i k l : Fin n),
        covDeriv0k cov 1 Z x (coordVec U i x) ![coordVec U k x, coordVec U l x] -
        covDeriv0k cov 1 Z x (coordVec U k x) ![coordVec U i x, coordVec U l x] =
        evalOneForm α x (coordVec U i x) *
          evalCov 𝓘(ℝ, Eucl n) U 1 (Z x) ![coordVec U k x, coordVec U l x] -
        evalOneForm α x (coordVec U k x) *
          evalCov 𝓘(ℝ, Eucl n) U 1 (Z x) ![coordVec U i x, coordVec U l x] := by
  rw [condB4_iff]
  refine ⟨fun H x i k l ↦ H x _ _ _, fun H x vi vk vl ↦ ?_⟩
  have hLR : altDiffFin3 (covDeriv0kML U cov 1 Z x) =
      altDiffFin3 (oneFormTimesCovML U 1 α (Z x)) :=
    multilinearMap_ext_coordVec U fun idx ↦ by
      rw [altDiffFin3_apply, altDiffFin3_apply,
        show (fun s : Fin 3 ↦ coordVec U (idx s) x) =
          ![coordVec U (idx 0) x, coordVec U (idx 1) x, coordVec U (idx 2) x] by
          ext s; fin_cases s <;> rfl]
      simp only [covDeriv0kML_apply, oneFormTimesCovML_apply, Matrix.cons_val_zero, tail_vec3]
      exact H x (idx 0) (idx 1) (idx 2)
  have hv := DFunLike.congr_fun hLR ![vi, vk, vl]
  rw [altDiffFin3_apply, altDiffFin3_apply] at hv
  simpa only [covDeriv0kML_apply, oneFormTimesCovML_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, tail_vec3]
    using hv

end AlgebraicAndConditions

end CoordFormulas

end Papers.arxiv_1405_2181
