module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Ali Al-Radhawi, David Angeli, "New
   Approach to the Stability of Chemical Reaction Networks: Piecewise Linear in Rates Lyapunov
   Functions", arXiv:1407.0662 (v2), https://arxiv.org/abs/1407.0662, DOI:
   https://doi.org/10.1109/TAC.2015.2427691. Original paper copyright (c) 2014 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1407_0662.PartitionCones
public import Papers.arxiv_1407_0662.ConvexCheckingAndAlg
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Optimization.IntegerProgramming.Basic
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl
import TauCeti.Geometry.Convex.Cone.Slice
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Section III.E: Tangent Cones and Convexification of Continuous PWLR Lyapunov Functions

Formalizes Section III.E of M. A. Al-Radhawi and D. Angeli (`arXiv:1407.0662v2`):

- The polyhedral PWL tangent cone `pwlTangentCone` and its identification with
  `VariationalAnalysis.clarkeTangentCone` at unit-level boundary points of $G = \{r \mid
  \tilde{V}(r) \le 1\}$ (`clarkeTangentCone_eq_pwlTangentCone`).
- **Lemma 3 (`lem.tan`, `lemma3_tan`, `lemma3_tan_admissible`)**: equivalence of **C4** with
  tangent-cone inclusion $\frac{\partial R}{\partial x}(x) \Gamma R(x) \in T_{R(x)} G$ for
  admissible Jacobians and all admissible kinetics $R \in \mathscr{K}_\Gamma$.
- **Lemma 4 (`lem.cone_addition`, `lemma4_cone_addition_open`, `lemma4_cone_addition_convex`)**:
  convex-combination tangent-cone inclusion for arbitrary sets $G$ in Euclidean space, together
  with the endpoint counterexample `lemma4_endpoint_counterexample` showing that at $\alpha = 1$
  the unscaled sum $T_{r_1} G + T_{r_2} G$ need not lie in $T_r \mathrm{co}(G)$ (whereas
  $\alpha T_{r_1} G + (1 - \alpha) T_{r_2} G$ and open-interval combinations $\alpha \in (0, 1)$
  hold unconditionally).
- **Theorem 6 (`cont.vs.cvx`, `theorem6_cont_vs_cvx_of_unrestricted_partition`,
  `theorem6_cont_vs_cvx`)**: existence of a convex PWLR Lyapunov function $\|C' R(x)\|_\infty$ for
  $\mathscr{N}_\Gamma$ whenever a continuous PWLR Lyapunov function exists (including Remark L476
  without kernel restrictions on $H$).
-/

public section

namespace Papers.arxiv_1407_0662

open Filter Matrix Set Topology
open scoped Pointwise

/-! ## 1. EuclideanSpace Bridges and `pwlTangentCone` = `clarkeTangentCone` -/

private noncomputable def toEuc {R : Type*} : (R → ℝ) → EuclideanSpace ℝ R := WithLp.toLp 2
private noncomputable def ofEuc {R : Type*} : EuclideanSpace ℝ R → (R → ℝ) := WithLp.ofLp

@[simp] private lemma ofEuc_toEuc {R : Type*} (x : R → ℝ) : ofEuc (toEuc x) = x := rfl
@[simp] private lemma toEuc_ofEuc {R : Type*} (x : EuclideanSpace ℝ R) : toEuc (ofEuc x) = x := rfl
@[simp] private lemma ofEuc_add {R : Type*} (x y : EuclideanSpace ℝ R) :
    ofEuc (x + y) = ofEuc x + ofEuc y := rfl
@[simp] private lemma ofEuc_sub {R : Type*} (x y : EuclideanSpace ℝ R) :
    ofEuc (x - y) = ofEuc x - ofEuc y := rfl
@[simp] private lemma ofEuc_neg {R : Type*} (x : EuclideanSpace ℝ R) : ofEuc (-x) = -ofEuc x := rfl
@[simp] private lemma ofEuc_smul {R : Type*} (c : ℝ) (x : EuclideanSpace ℝ R) :
    ofEuc (c • x) = c • ofEuc x := rfl
@[simp] private lemma toEuc_smul {R : Type*} (c : ℝ) (x : R → ℝ) :
    toEuc (c • x) = c • toEuc x := rfl
@[simp] private lemma ofEuc_sum {R ι : Type*} (s : Finset ι) (f : ι → EuclideanSpace ℝ R) :
    ofEuc (∑ i ∈ s, f i) = ∑ i ∈ s, ofEuc (f i) := map_sum (WithLp.addEquiv 2 (R → ℝ)) f s
@[simp] private lemma toEuc_sum {R ι : Type*} (s : Finset ι) (f : ι → R → ℝ) :
    toEuc (∑ i ∈ s, f i) = ∑ i ∈ s, toEuc (f i) :=
  map_sum (WithLp.addEquiv 2 (R → ℝ)).symm f s

private lemma inner_toEuc_eq {R : Type*} [Fintype R] (c : R → ℝ) (x : EuclideanSpace ℝ R) :
    @inner ℝ (EuclideanSpace ℝ R) _ (toEuc c) x = c ⬝ᵥ ofEuc x := by
  rw [dotProduct_comm]; simpa [toEuc, ofEuc] using EuclideanSpace.inner_toLp_toLp c (ofEuc x)

private lemma ofEuc_norm_le {R : Type*} [Fintype R] (x : EuclideanSpace ℝ R) : ‖ofEuc x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i ↦ PiLp.norm_apply_le x i

private lemma toEuc_norm_le {R : Type*} [Fintype R] (x : R → ℝ) :
    ‖toEuc x‖ ≤ √(Fintype.card R : ℝ) * ‖x‖ := by
  have hsq : ∑ i : R, ‖x i‖ ^ 2 ≤ (Fintype.card R : ℝ) * ‖x‖ ^ 2 :=
    (Finset.sum_le_sum fun i _ ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg x)).mpr
      (norm_le_pi_norm x i)).trans_eq (by simp)
  calc ‖toEuc x‖ = √(∑ i : R, ‖x i‖ ^ 2) := EuclideanSpace.norm_eq (toEuc x)
    _ ≤ √((Fintype.card R : ℝ) * ‖x‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = √(Fintype.card R : ℝ) * ‖x‖ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)]

private lemma realSign_mul_abs'' (a : ℝ) : realSign a * |a| = a := by
  rcases lt_trichotomy 0 a with h | rfl | h
  · rw [realSign_of_pos h, abs_of_pos h, one_mul]
  · simp
  · rw [realSign_of_neg h, abs_of_neg h]; ring

private lemma shift_mem_posOrthant'' {R : Type*} [Finite R]
    (r : R → ℝ) {v : R → ℝ} (hv : v ∈ posOrthant R) :
    ∃ t : ℝ, 0 < t ∧ r + t • v ∈ posOrthant R := by
  let _ := Fintype.ofFinite R
  let f : R → ℝ := fun j ↦ max (-r j / v j) 0
  have hsum : 0 ≤ ∑ j : R, f j := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  refine ⟨1 + ∑ j : R, f j, by linarith, fun j ↦ ?_⟩
  have hle := Finset.single_le_sum (f := f) (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ j)
  have hmul : -r j < (1 + ∑ j' : R, f j') * v j :=
    (div_lt_iff₀ (hv j)).mp (by linarith [le_max_left (-r j / v j) 0])
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith

private lemma realize_posOrthant_point' {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R]
    (N : ReactionNetwork S R) {r : R → ℝ} (hr : r ∈ posOrthant R) :
    ∃ (R_rate : (S → ℝ) → (R → ℝ)) (x : S → ℝ),
      IsAdmissibleKinetics N R_rate ∧ x ∈ posOrthant S ∧ R_rate x = r := by
  let D₀ : Matrix R S ℝ := Matrix.of fun j i ↦ if 0 < N.alpha i j then 1 else 0
  obtain ⟨R_rate, x, hAdm, hx, hRx, -⟩ := exists_admissibleKinetics_with_rate_and_jacobian N hr
    (D := D₀) (fun i j h ↦ by simp [D₀, h]) (fun i j h ↦ by simp [D₀, h])
  exact ⟨R_rate, x, hAdm, hx, hRx⟩

/-- Polyhedral PWL tangent cone $T_r G = \bigcap_{q : r \in \mathcal{W}_q} \{z \mid c_q^T z \le 0\}$
(Section III.E, L1045). -/
@[expose] def pwlTangentCone {P R K : Type*} [Fintype R] (Part : OrderedConicPartition P R K)
    (C : Matrix K R ℝ) (r : R → ℝ) : Set (R → ℝ) :=
  {z : R → ℝ | ∀ q : K ⊕ K, r ∈ Part.cone q → fullCoeff C q ⬝ᵥ z ≤ 0}

lemma pwlTangentCone_def {P R K : Type*} [Fintype R] (Part : OrderedConicPartition P R K)
    (C : Matrix K R ℝ) (r : R → ℝ) :
    pwlTangentCone Part C r =
      {z : R → ℝ | ∀ q : K ⊕ K, r ∈ Part.cone q → fullCoeff C q ⬝ᵥ z ≤ 0} := rfl

@[simp, grind =]
lemma mem_pwlTangentCone_iff {P R K : Type*} [Fintype R] {Part : OrderedConicPartition P R K}
    {C : Matrix K R ℝ} {r z : R → ℝ} :
    z ∈ pwlTangentCone Part C r ↔ ∀ q : K ⊕ K, r ∈ Part.cone q → fullCoeff C q ⬝ᵥ z ≤ 0 := Iff.rfl

private lemma isContinuousPWL_smul_nonneg {P R K : Type*} [Finite P] [Fintype R]
    {Part : OrderedConicPartition P R K} {C : Matrix K R ℝ} {Vtilde : (R → ℝ) → ℝ}
    (hV : IsContinuousPWL Part C Vtilde) {t : ℝ} (ht : 0 ≤ t) (r : R → ℝ) :
    Vtilde (t • r) = t * Vtilde r := by
  obtain ⟨q, hq⟩ := Part.exists_mem_cone r
  have htr : t • r ∈ Part.cone q := Part.mem_cone_iff.mpr fun i ↦ by
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]
    exact mul_nonneg ht (Part.mem_cone_iff.mp hq i)
  rw [((isContinuousPWL_def Part C Vtilde).mp hV).2 q (t • r) htr,
    ((isContinuousPWL_def Part C Vtilde).mp hV).2 q r hq, dotProduct_smul, smul_eq_mul]

/-- Every vector in `pwlTangentCone` lies in `VariationalAnalysis.clarkeTangentCone` of the
Euclidean sublevel set `G_euc = toLp 2 '' {u | Vtilde u ≤ 1}` at any `r` with `Vtilde r ≤ 1`. -/
theorem pwlTangentCone_subset_clarkeTangentCone {P R K : Type*} [Finite P] [Fintype R] [Finite K]
    {Part : OrderedConicPartition P R K} {C : Matrix K R ℝ} {Vtilde : (R → ℝ) → ℝ}
    (hV : IsContinuousPWL Part C Vtilde) {r z : R → ℝ} (hr : Vtilde r ≤ 1)
    (hz : z ∈ pwlTangentCone Part C r) :
    WithLp.toLp 2 z ∈
      VariationalAnalysis.clarkeTangentCone (WithLp.toLp 2 '' {u | Vtilde u ≤ 1})
        (WithLp.toLp 2 r) := by
  classical
  cases nonempty_fintype K
  have hVcont := ((isContinuousPWL_def Part C Vtilde).mp hV).1
  have hVcone := ((isContinuousPWL_def Part C Vtilde).mp hV).2
  refine ⟨⟨r, hr, rfl⟩, fun ε hε ↦ ?_⟩
  let W : Set (R → ℝ) := ⋂ q ∈ Finset.univ.filter (fun q ↦ r ∉ Part.cone q), (Part.cone q)ᶜ
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_biInter_finset fun q _ ↦ (Part.isClosed_cone q).isOpen_compl).mem_nhds
      (mem_iInter₂.mpr fun _ hq ↦ (Finset.mem_filter.mp hq).2))
  let G_euc : Set (EuclideanSpace ℝ R) := WithLp.toLp 2 '' {u | Vtilde u ≤ 1}
  have hnear : G_euc ∩ Metric.ball (WithLp.toLp 2 r) (δ / 2) ∈ 𝓝[G_euc] (WithLp.toLp 2 r) :=
    Filter.inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Metric.ball_mem_nhds _ (half_pos hδ)))
  filter_upwards [prod_mem_prod hnear (Ioo_mem_nhdsGT (div_pos hδ (by positivity :
    0 < 2 * (‖z‖ + 1))))] with p ⟨⟨⟨y, hyG, hy_eq⟩, hp_ball⟩, ht0, ht1⟩
  refine ⟨WithLp.toLp 2 z, by simpa using hε, ?_⟩
  have hy_ball : y ∈ Metric.ball r (δ / 2) := by
    rw [Metric.mem_ball, dist_eq_norm] at hp_ball ⊢; rw [← hy_eq] at hp_ball
    exact (ofEuc_norm_le (WithLp.toLp 2 y - WithLp.toLp 2 r)).trans_lt hp_ball
  have hseg_W : ∀ s ∈ Icc (0 : ℝ) p.2, y + s • z ∈ W := fun s hs ↦ hball (by
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 : ‖y + s • z - r‖ ≤ ‖y - r‖ + s * ‖z‖ := by
      rw [show y + s • z - r = (y - r) + s • z by abel]
      exact (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_of_nonneg hs.1])
    have hmul : s * (‖z‖ + 1) < δ / 2 :=
      ((mul_lt_mul_of_pos_right (hs.2.trans_lt ht1) (by positivity)).trans_eq (by field_simp))
    linarith [Metric.mem_ball.mp hy_ball, dist_eq_norm y r,
      show s * ‖z‖ < δ / 2 by nlinarith [hs.1]])
  let A : Set ℝ := {s ∈ Icc (0 : ℝ) p.2 | Vtilde (y + s • z) ≤ Vtilde y}
  have hA_closed : IsClosed A := isClosed_Icc.inter
    (isClosed_le (hVcont.comp (continuous_const.add (continuous_id.smul continuous_const)))
      continuous_const)
  have hA_bdd : BddAbove A := ⟨p.2, fun _ hs ↦ hs.1.2⟩
  let sStar : ℝ := sSup A
  have hsStar_mem : sStar ∈ A := hA_closed.csSup_mem ⟨0, ⟨le_rfl, ht0.le⟩, by simp⟩ hA_bdd
  have hp2_mem : p.2 ∈ A := by
    by_contra hnot
    have hsStar_lt : sStar < p.2 := lt_of_le_of_ne hsStar_mem.1.2 fun h ↦ hnot (h ▸ hsStar_mem)
    let xStar : R → ℝ := y + sStar • z
    let O : Set (R → ℝ) := ⋂ q ∈ Finset.univ.filter (fun q ↦ xStar ∉ Part.cone q), (Part.cone q)ᶜ
    obtain ⟨η, hη, hOball⟩ := Metric.mem_nhds_iff.mp
      ((isOpen_biInter_finset fun q _ ↦ (Part.isClosed_cone q).isOpen_compl).mem_nhds
        (mem_iInter₂.mpr fun _ hq ↦ (Finset.mem_filter.mp hq).2))
    let h : ℝ := min ((p.2 - sStar) / 2) (η / (2 * (‖z‖ + 1)))
    have hh_pos : 0 < h := lt_min (half_pos (sub_pos.mpr hsStar_lt)) (div_pos hη (by positivity))
    have hsh_Icc : sStar + h ∈ Icc (0 : ℝ) p.2 :=
      ⟨by linarith [hsStar_mem.1.1],
        by linarith [show h ≤ (p.2 - sStar) / 2 from min_le_left _ _]⟩
    have hx_h_O : xStar + h • z ∈ O := hOball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hh_pos.le]
      have hmul : h * (‖z‖ + 1) ≤ η / 2 :=
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq (by field_simp)
      nlinarith [norm_nonneg z])
    obtain ⟨q, hq_next⟩ := Part.exists_mem_cone (xStar + h • z)
    have hq_xStar : xStar ∈ Part.cone q := by
      by_contra hnot_q
      exact (mem_iInter₂.mp hx_h_O q (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hnot_q⟩)) hq_next
    have hq_r : r ∈ Part.cone q := by
      by_contra hnot_r
      exact (mem_iInter₂.mp (hseg_W sStar hsStar_mem.1) q
        (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hnot_r⟩)) hq_xStar
    have hV_next : Vtilde (y + (sStar + h) • z) ≤ Vtilde y := by
      rw [show y + (sStar + h) • z = xStar + h • z by dsimp [xStar]; rw [add_smul, add_assoc],
        hVcone q _ hq_next, dotProduct_add, dotProduct_smul, smul_eq_mul]
      have hdz : fullCoeff C q ⬝ᵥ z ≤ 0 := hz q hq_r
      have hsStar_le : Vtilde xStar ≤ Vtilde y := hsStar_mem.2
      rw [hVcone q xStar hq_xStar] at hsStar_le; nlinarith
    linarith [le_csSup hA_bdd ⟨hsh_Icc, hV_next⟩]
  refine ⟨y + p.2 • z, hp2_mem.2.trans hyG, ?_⟩
  rw [← hy_eq]; rfl

/-- At every unit-level point `r` with `Vtilde r = 1` of a continuous PWL function `Vtilde`, the
Clarke tangent cone of `WithLp.toLp 2 '' {u | Vtilde u ≤ 1}` equals
`WithLp.toLp 2 '' pwlTangentCone`. -/
theorem clarkeTangentCone_eq_pwlTangentCone {P R K : Type*} [Finite P] [Fintype R] [Finite K]
    {Part : OrderedConicPartition P R K} {C : Matrix K R ℝ} {Vtilde : (R → ℝ) → ℝ}
    (hV : IsContinuousPWL Part C Vtilde) (hVnn : ∀ u, 0 ≤ Vtilde u) {r : R → ℝ}
    (hr1 : Vtilde r = 1) :
    VariationalAnalysis.clarkeTangentCone (WithLp.toLp 2 '' {u | Vtilde u ≤ 1}) (WithLp.toLp 2 r) =
      WithLp.toLp 2 '' pwlTangentCone Part C r := by
  cases nonempty_fintype P
  have hVcont := ((isContinuousPWL_def Part C Vtilde).mp hV).1
  have hVcone := ((isContinuousPWL_def Part C Vtilde).mp hV).2
  apply Subset.antisymm
  · intro z_euc hz
    refine ⟨ofEuc z_euc, ?_, WithLp.toLp_ofLp 2 z_euc⟩
    rw [mem_pwlTangentCone_iff]; intro q hq
    by_contra hpos; push Not at hpos
    let cz : ℝ := fullCoeff C q ⬝ᵥ ofEuc z_euc
    obtain ⟨r₀, hr₀_int⟩ := Part.interior_cone_nonempty q
    have hcomb_int : ∀ δ ∈ Ioo (0 : ℝ) 1, (1 - δ) • r + δ • r₀ ∈ interior (Part.cone q) :=
      fun δ ⟨h0, h1⟩ ↦ Part.mem_interior_cone_iff.mpr fun i ↦ by
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [show Part.signOf q i * ((1 - δ) * (Part.H *ᵥ r) i + δ * (Part.H *ᵥ r₀) i) =
          (1 - δ) * (Part.signOf q i * (Part.H *ᵥ r) i) +
            δ * (Part.signOf q i * (Part.H *ᵥ r₀) i) by ring]
        exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (Part.mem_cone_iff.mp hq i))
          (mul_pos h0 (Part.mem_interior_cone_iff.mp hr₀_int i))
    have hrc_pos : ∀ δ ∈ Ioo (0 : ℝ) 1, 0 < Vtilde ((1 - δ) • r + δ • r₀) := fun δ hδ ↦ by
      by_contra hle; replace hle : Vtilde ((1 - δ) • r + δ • r₀) = 0 :=
        le_antisymm (not_lt.mp hle) (hVnn _)
      have hcq_dot : fullCoeff C q ⬝ᵥ ((1 - δ) • r + δ • r₀) = 0 :=
        (hVcone q _ (interior_subset (hcomb_int δ hδ))).symm.trans hle
      obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds (hcomb_int δ hδ))
      let α : ℝ := η / (2 * (‖fullCoeff C q‖ + 1))
      have hα_pos : 0 < α := div_pos hη (by positivity)
      have hbd : α * ‖fullCoeff C q‖ < η := by
        have : α * (‖fullCoeff C q‖ + 1) = η / 2 := by dsimp [α]; field_simp
        nlinarith [norm_nonneg (fullCoeff C q)]
      have hmem_pm : ∀ s : ℝ, |s| = 1 →
          ((1 - δ) • r + δ • r₀) + (s * α) • fullCoeff C q ∈ Part.cone q := fun s hs ↦
        interior_subset (hball (by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_mul, hs, one_mul, abs_of_pos hα_pos]; exact hbd))
      have hp1 := hVnn (((1 - δ) • r + δ • r₀) + (1 * α) • fullCoeff C q)
      have hm1 := hVnn (((1 - δ) • r + δ • r₀) + ((-1) * α) • fullCoeff C q)
      rw [hVcone q _ (hmem_pm 1 (by norm_num)), dotProduct_add, dotProduct_smul, smul_eq_mul,
        hcq_dot, zero_add, one_mul] at hp1
      rw [hVcone q _ (hmem_pm (-1) (by norm_num)), dotProduct_add, dotProduct_smul, smul_eq_mul,
        hcq_dot, zero_add] at hm1
      have hdot0 : fullCoeff C q ⬝ᵥ fullCoeff C q = 0 := (mul_eq_zero.mp (by
        linarith : α * (fullCoeff C q ⬝ᵥ fullCoeff C q) = 0)).resolve_left hα_pos.ne'
      have hq0 : fullCoeff C q = 0 := funext fun j₀ ↦ by
        by_contra hj₀
        have : 0 < fullCoeff C q ⬝ᵥ fullCoeff C q := (mul_self_pos.mpr hj₀).trans_le
          (Finset.single_le_sum (fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ j₀))
        linarith
      have hV1 := hVcone q r hq; rw [hq0, zero_dotProduct, hr1] at hV1; norm_num at hV1
    let ε : ℝ := cz / (2 * (‖fullCoeff C q‖ * √(Fintype.card R : ℝ) + 1))
    obtain ⟨U, hU, V, hV_nhds, hUV⟩ := Filter.eventually_prod_iff.mp
      (hz.2 ε (div_pos hpos (by positivity)))
    obtain ⟨ρ₁, hρ₁, hballU⟩ := Metric.mem_nhdsWithin_iff.mp hU
    obtain ⟨ρ₂, hρ₂, hballV⟩ := Metric.mem_nhdsWithin_iff.mp hV_nhds
    have htend : Tendsto (fun δ : ℝ ↦ (1 - δ) • r + δ • r₀) (𝓝 (0 : ℝ)) (𝓝 r) :=
      Continuous.tendsto' (by fun_prop) 0 r (by simp)
    have htend_V : Tendsto (fun δ : ℝ ↦ Vtilde ((1 - δ) • r + δ • r₀)) (𝓝 (0 : ℝ)) (𝓝 1) := by
      have h1 := hVcont.continuousAt.tendsto.comp htend; rwa [hr1] at h1
    have htend_y : Tendsto (fun δ : ℝ ↦
        toEuc ((Vtilde ((1 - δ) • r + δ • r₀))⁻¹ • ((1 - δ) • r + δ • r₀))) (𝓝 (0 : ℝ))
        (𝓝 (toEuc r)) :=
      (PiLp.continuous_toLp 2 (fun _ : R ↦ ℝ)).continuousAt.tendsto.comp
        (((htend_V.inv₀ one_ne_zero).smul htend).trans_eq (by simp))
    obtain ⟨δ, hδ_Ioo, hδ_ball⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT zero_lt_one)
      ((Metric.tendsto_nhds.mp htend_y ρ₁ hρ₁).filter_mono nhdsWithin_le_nhds)).exists
    let xδ : R → ℝ := (1 - δ) • r + δ • r₀; have hVx_pos : 0 < Vtilde xδ := hrc_pos δ hδ_Ioo
    let yδ : R → ℝ := (Vtilde xδ)⁻¹ • xδ
    have hyδ_int : yδ ∈ interior (Part.cone q) := Part.mem_interior_cone_iff.mpr fun i ↦ by
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]
      exact mul_pos (inv_pos.mpr hVx_pos) (Part.mem_interior_cone_iff.mp (hcomb_int δ hδ_Ioo) i)
    have hVyδ : Vtilde yδ = 1 := by
      rw [isContinuousPWL_smul_nonneg hV (inv_pos.mpr hVx_pos).le, inv_mul_cancel₀ hVx_pos.ne']
    obtain ⟨η, hη, hη_ball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hyδ_int)
    let t : ℝ := min (ρ₂ / 2) (η / (2 * (‖ofEuc z_euc‖ + ε + 1)))
    have ht_pos : 0 < t := lt_min (half_pos hρ₂) (div_pos hη (by positivity))
    obtain ⟨w, hw_norm, u, huG, hu_eq⟩ := hUV (hballU ⟨hδ_ball, ⟨yδ, hVyδ.le, rfl⟩⟩)
      (hballV ⟨by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hρ₂), ht_pos⟩)
    have hnorm_w : ‖ofEuc w‖ ≤ ‖ofEuc z_euc‖ + ε := by
      rw [show ofEuc w = ofEuc z_euc + ofEuc (w - z_euc) by rw [ofEuc_sub]; abel]
      exact (norm_add_le _ _).trans (by linarith [(ofEuc_norm_le _).trans_lt hw_norm])
    have hnext_cone : yδ + t • ofEuc w ∈ Part.cone q := interior_subset (hη_ball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht_pos.le]
      have hpos_den : 0 < ‖ofEuc z_euc‖ + ε + 1 := by positivity
      have hmul : t * (‖ofEuc z_euc‖ + ε + 1) ≤ η / 2 :=
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hpos_den.le).trans_eq (by field_simp)
      nlinarith [norm_nonneg (ofEuc w)]))
    have hVyδ_dot : fullCoeff C q ⬝ᵥ yδ = 1 :=
      (hVcone q yδ (interior_subset hyδ_int)).symm.trans hVyδ
    have hu_eq' : u = yδ + t • ofEuc w := by
      have h := congrArg ofEuc hu_eq; change u = yδ + t • ofEuc w at h; exact h
    have hu_le : Vtilde (yδ + t • ofEuc w) ≤ 1 := hu_eq' ▸ huG
    rw [hVcone q _ hnext_cone, dotProduct_add, hVyδ_dot, dotProduct_smul, smul_eq_mul] at hu_le
    have hcw_nonpos : fullCoeff C q ⬝ᵥ ofEuc w ≤ 0 :=
      nonpos_of_mul_nonpos_right (by linarith) ht_pos
    have hdiff_le : |fullCoeff C q ⬝ᵥ (ofEuc w - ofEuc z_euc)| ≤
        ‖fullCoeff C q‖ * √(Fintype.card R : ℝ) * ε := by
      rw [← ofEuc_sub, ← inner_toEuc_eq]
      calc |@inner ℝ (EuclideanSpace ℝ R) _ (toEuc (fullCoeff C q)) (w - z_euc)|
          ≤ ‖toEuc (fullCoeff C q)‖ * ‖w - z_euc‖ :=
            abs_real_inner_le_norm (toEuc (fullCoeff C q)) (w - z_euc)
        _ ≤ (√(Fintype.card R : ℝ) * ‖fullCoeff C q‖) * ε :=
            mul_le_mul (toEuc_norm_le _) hw_norm.le (norm_nonneg _) (by positivity)
        _ = ‖fullCoeff C q‖ * √(Fintype.card R : ℝ) * ε := by ring
    have h_abs := (abs_le.mp hdiff_le).1; rw [dotProduct_sub] at h_abs
    have hbd_ε : (‖fullCoeff C q‖ * √(Fintype.card R : ℝ) + 1) * ε = cz / 2 := by
      dsimp [ε]; field_simp
    have hbd_lt : ‖fullCoeff C q‖ * √(Fintype.card R : ℝ) * ε ≤ cz / 2 := by
      nlinarith [(div_pos hpos (by positivity) : 0 < ε).le]
    have hcz' : fullCoeff C q ⬝ᵥ ofEuc z_euc = cz := rfl
    linarith
  · rintro _ ⟨z, hz, rfl⟩; exact pwlTangentCone_subset_clarkeTangentCone hV hr1.le hz

/-! ## 2. Lemma 3 (`lem.tan`) -/

private lemma lemma3_tan_of_common_pos_ker {S P R K : Type*} [Fintype S] [DecidableEq S]
    [Fintype P] [DecidableEq P] [Fintype R] [Finite K]
    {N : ReactionNetwork S R} (hAG1 : N.NoAutocatalysis)
    {Part : OrderedConicPartition P R K}
    (hker : ∃ μ ∈ posOrthant R, Part.H *ᵥ μ = 0 ∧ N.stoichMatrix *ᵥ μ = 0)
    (C : Matrix K R ℝ) :
    (SatisfiesC4 N Part C ↔
      ∀ D : Matrix R S ℝ, (∀ i j, 0 < N.alpha i j → 0 ≤ D j i) →
        (∀ i j, N.alpha i j = 0 → D j i = 0) →
        ∀ r ∈ nonnegOrthant R, D *ᵥ (N.stoichMatrix *ᵥ r) ∈ pwlTangentCone Part C r) ∧
    (SatisfiesC4 N Part C ↔
      ∀ R_rate : (S → ℝ) → (R → ℝ), IsAdmissibleKinetics N R_rate →
        ∀ x ∈ nonnegOrthant S, rateTimeDeriv N R_rate x ∈ pwlTangentCone Part C (R_rate x)) := by
  classical
  cases nonempty_fintype K
  obtain ⟨μ, hμ_pos, hHμ, hΓμ⟩ := hker
  have hAG1' := N.noAutocatalysis_def.mp hAG1
  have hcons_neg : ∀ {c : R → ℝ},
      HasConsistentReactantSigns N c → HasConsistentReactantSigns N (-c) := fun h ↦ by
    rw [hasConsistentReactantSigns_def] at h ⊢; intro i hi j₁ hj₁ j₂ hj₂
    simp only [mem_activeReactantSpecies_iff, mem_activeReactantReactions_iff, Pi.neg_apply,
      neg_ne_zero] at hi hj₁ hj₂
    simpa [Pi.neg_apply, realSign_neg] using h i (mem_activeReactantSpecies_iff.mpr hi)
      j₁ (mem_activeReactantReactions_iff.mpr hj₁) j₂ (mem_activeReactantReactions_iff.mpr hj₂)
  have hA_to_B : SatisfiesC4 N Part C →
      ∀ D : Matrix R S ℝ, (∀ i j, 0 < N.alpha i j → 0 ≤ D j i) →
        (∀ i j, N.alpha i j = 0 → D j i = 0) →
        ∀ r ∈ nonnegOrthant R, D *ᵥ (N.stoichMatrix *ᵥ r) ∈ pwlTangentCone Part C r := by
    intro hC4 D hD_nn hD_zero r _ q hq
    rw [satisfiesC4_iff_unrestricted] at hC4
    have hcons_q : HasConsistentReactantSigns N (fullCoeff C q) := by
      cases q with | inl k => exact hC4.1 k | inr k => exact hcons_neg (hC4.1 k)
    rw [show fullCoeff C q ⬝ᵥ (D *ᵥ (N.stoichMatrix *ᵥ r)) =
        ∑ i : S, (∑ j : R, fullCoeff C q j * D j i) * (N.stoichMatrix *ᵥ r) i by
      calc fullCoeff C q ⬝ᵥ (D *ᵥ (N.stoichMatrix *ᵥ r))
          = ∑ j : R, ∑ i : S, fullCoeff C q j * (D j i * (N.stoichMatrix *ᵥ r) i) := by
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        _ = ∑ i : S, ∑ j : R, (fullCoeff C q j * D j i) * (N.stoichMatrix *ᵥ r) i := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl
              fun _ _ ↦ (mul_assoc _ _ _).symm
        _ = ∑ i : S, (∑ j : R, fullCoeff C q j * D j i) * (N.stoichMatrix *ᵥ r) i :=
            Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    have hterm : ∀ j : R, fullCoeff C q j * D j i =
        commonReactantSign N (fullCoeff C q) i * (|fullCoeff C q j| * D j i) ∧
        0 ≤ |fullCoeff C q j| * D j i := fun j ↦ by
      by_cases hal : 0 < N.alpha i j
      · refine ⟨?_, mul_nonneg (abs_nonneg _) (hD_nn i j hal)⟩
        by_cases hcj : fullCoeff C q j = 0
        · simp [hcj]
        · rw [commonReactantSign_eq_realSign hcons_q (mem_activeReactantReactions_iff.mpr
              ⟨hcj, hal⟩), ← mul_assoc, realSign_mul_abs'']
      · rw [hD_zero i j (Nat.eq_zero_of_not_pos hal)]; simp
    simp_rw [fun j ↦ (hterm j).1, ← Finset.mul_sum, mul_comm (commonReactantSign N _ i), mul_assoc]
    refine mul_nonpos_of_nonneg_of_nonpos (Finset.sum_nonneg fun j _ ↦ (hterm j).2) ?_
    by_cases hi : i ∈ activeReactantSpecies N (fullCoeff C q)
    · obtain ⟨lam, hlam_nn, heq⟩ := hC4.2 q i hi
      have hnn : 0 ≤ (-commonReactantSign N (fullCoeff C q) i • N.stoichMatrix i) ⬝ᵥ r := by
        rw [heq, sum_dotProduct]; refine Finset.sum_nonneg fun p _ ↦ ?_
        rw [smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        exact mul_nonneg (hlam_nn p) (Part.mem_cone_iff.mp hq p)
      rw [smul_dotProduct, smul_eq_mul, neg_mul] at hnn
      change commonReactantSign N (fullCoeff C q) i * (N.stoichMatrix *ᵥ r) i ≤ 0
      change 0 ≤ -(commonReactantSign N (fullCoeff C q) i * (N.stoichMatrix *ᵥ r) i) at hnn
      linarith
    · rw [commonReactantSign_of_not_mem hi, zero_mul]
  have hB_to_C : (∀ D : Matrix R S ℝ, (∀ i j, 0 < N.alpha i j → 0 ≤ D j i) →
        (∀ i j, N.alpha i j = 0 → D j i = 0) →
        ∀ r ∈ nonnegOrthant R, D *ᵥ (N.stoichMatrix *ᵥ r) ∈ pwlTangentCone Part C r) →
      ∀ R_rate : (S → ℝ) → (R → ℝ), IsAdmissibleKinetics N R_rate →
        ∀ x ∈ nonnegOrthant S, rateTimeDeriv N R_rate x ∈ pwlTangentCone Part C (R_rate x) :=
    fun hB R_rate hR x hx ↦ rateTimeDeriv_def N R_rate x ▸ ReactionNetwork.drift_def N R_rate x ▸
      hB (rateJacobian R_rate x) (fun i j h ↦ (hR.monotone_reactants x hx i j).1 h)
        (fun i j h ↦ (hR.monotone_reactants x hx i j).2 h) (R_rate x) (hR.mapsTo_nonneg x hx)
  have hC_to_B : (∀ R_rate : (S → ℝ) → (R → ℝ), IsAdmissibleKinetics N R_rate →
        ∀ x ∈ nonnegOrthant S, rateTimeDeriv N R_rate x ∈ pwlTangentCone Part C (R_rate x)) →
      ∀ D : Matrix R S ℝ, (∀ i j, 0 < N.alpha i j → 0 ≤ D j i) →
        (∀ i j, N.alpha i j = 0 → D j i = 0) →
        ∀ r ∈ nonnegOrthant R, D *ᵥ (N.stoichMatrix *ᵥ r) ∈ pwlTangentCone Part C r := by
    intro hC D hD_nn hD_zero r hr_nn q hq
    let Dε : ℝ → Matrix R S ℝ := fun ε ↦ Matrix.of fun j i ↦
      if 0 < N.alpha i j then D j i + ε else 0
    have hpos_tan : ∀ ε > 0, ∀ r' ∈ posOrthant R, r' ∈ Part.cone q →
        fullCoeff C q ⬝ᵥ (Dε ε *ᵥ (N.stoichMatrix *ᵥ r')) ≤ 0 := fun ε hε r' hr'_pos hr'_c ↦ by
      obtain ⟨R_rate, xStar, hAdm, hxStar, hRx, hJac⟩ :=
        exists_admissibleKinetics_with_rate_and_jacobian N hr'_pos (D := Dε ε)
          (fun i j h ↦ by simp only [Dε, Matrix.of_apply, h, ↓reduceIte]; linarith [hD_nn i j h])
          (fun i j h ↦ by simp [Dε, h])
      have htan := hC R_rate hAdm xStar (posOrthant_subset_nonnegOrthant S hxStar) q
        (hRx ▸ hr'_c)
      rwa [rateTimeDeriv_def, ReactionNetwork.drift_def, hRx, hJac] at htan
    obtain ⟨r₀, hr₀_int, hr₀_pos⟩ := Part.interior_cone_inter_posOrthant_nonempty q
    have hlim_pos : ∀ r' ∈ posOrthant R, r' ∈ Part.cone q →
        fullCoeff C q ⬝ᵥ (D *ᵥ (N.stoichMatrix *ᵥ r')) ≤ 0 := fun r' hr'_pos hr'_c ↦ by
      have hcont_mat : Tendsto Dε (𝓝[>] (0 : ℝ)) (𝓝 D) := tendsto_pi_nhds.2 fun j ↦
        tendsto_pi_nhds.2 fun i ↦ by
          by_cases hal : 0 < N.alpha i j
          · simp only [Dε, Matrix.of_apply, hal, ↓reduceIte]
            exact (tendsto_const_nhds.add (continuousAt_id.tendsto : Tendsto (fun ε : ℝ ↦ ε)
              (𝓝 (0 : ℝ)) (𝓝 0))).mono_left inf_le_left |>.trans_eq (by simp)
          · have h0 : N.alpha i j = 0 := Nat.eq_zero_of_not_pos hal; simp [Dε, h0, hD_zero i j h0]
      have htend : Tendsto (fun ε : ℝ ↦ fullCoeff C q ⬝ᵥ (Dε ε *ᵥ (N.stoichMatrix *ᵥ r')))
          (𝓝[>] 0) (𝓝 (fullCoeff C q ⬝ᵥ (D *ᵥ (N.stoichMatrix *ᵥ r')))) :=
        ((continuous_const.dotProduct (by fun_prop) : Continuous (fun M : Matrix R S ℝ ↦
          fullCoeff C q ⬝ᵥ (M *ᵥ (N.stoichMatrix *ᵥ r')))).tendsto D).comp hcont_mat
      exact le_of_tendsto htend (eventually_nhdsWithin_of_forall fun ε hε ↦
        hpos_tan ε hε r' hr'_pos hr'_c)
    have hlin_t : ∀ t : ℝ, 0 < t → fullCoeff C q ⬝ᵥ (D *ᵥ (N.stoichMatrix *ᵥ r)) +
        t * (fullCoeff C q ⬝ᵥ (D *ᵥ (N.stoichMatrix *ᵥ r₀))) ≤ 0 := fun t ht ↦ by
      have hr'_cone : r + t • r₀ ∈ Part.cone q := Part.mem_cone_iff.mpr fun i ↦ by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mul_add, ← mul_assoc, mul_comm _ t, mul_assoc]
        exact add_nonneg (Part.mem_cone_iff.mp hq i)
          (mul_nonneg ht.le (Part.mem_cone_iff.mp (interior_subset hr₀_int) i))
      have h1 := hlim_pos (r + t • r₀) (fun j ↦ add_pos_of_nonneg_of_pos (hr_nn j)
        (mul_pos ht (hr₀_pos j))) hr'_cone
      rwa [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
        dotProduct_add, dotProduct_smul, smul_eq_mul] at h1
    by_contra hgt; push Not at hgt
    let t : ℝ := (fullCoeff C q ⬝ᵥ (D *ᵥ (N.stoichMatrix *ᵥ r))) /
      (2 * (|fullCoeff C q ⬝ᵥ (D *ᵥ (N.stoichMatrix *ᵥ r₀))| + 1))
    have ht_pos : 0 < t := div_pos hgt (by positivity)
    have h1 := hlin_t t ht_pos
    have hbd : -((fullCoeff C q ⬝ᵥ (D *ᵥ (N.stoichMatrix *ᵥ r))) / 2) ≤
        t * (fullCoeff C q ⬝ᵥ (D *ᵥ (N.stoichMatrix *ᵥ r₀))) := by
      let m0 : ℝ := fullCoeff C q ⬝ᵥ (D *ᵥ (N.stoichMatrix *ᵥ r₀))
      have hmul := mul_le_mul_of_nonneg_left
        (by linarith [neg_le_abs m0] : -(|m0| + 1) ≤ m0) ht_pos.le
      have hsimp : t * -(|m0| + 1) =
          -((fullCoeff C q ⬝ᵥ (D *ᵥ (N.stoichMatrix *ᵥ r))) / 2) := by dsimp [t, m0]; field_simp
      linarith
    linarith
  have hB_to_A : (∀ D : Matrix R S ℝ, (∀ i j, 0 < N.alpha i j → 0 ≤ D j i) →
        (∀ i j, N.alpha i j = 0 → D j i = 0) →
        ∀ r ∈ nonnegOrthant R, D *ᵥ (N.stoichMatrix *ᵥ r) ∈ pwlTangentCone Part C r) →
      SatisfiesC4 N Part C := by
    intro hB
    have hterm_nn : ∀ (q : K ⊕ K) {r : R → ℝ}, r ∈ Part.cone q → r ∈ nonnegOrthant R →
        ∀ {i₀ : S} {j₀ : R}, 0 < N.alpha i₀ j₀ →
          fullCoeff C q j₀ * (N.stoichMatrix *ᵥ r) i₀ ≤ 0 := fun q r hr_c hr_nn i₀ j₀ hal ↦ by
      let D : Matrix R S ℝ := Matrix.single j₀ i₀ 1
      have htan := hB D
        (fun i j _ ↦ by dsimp [D]; simp only [Matrix.single_apply]; split_ifs <;> norm_num)
        (fun i j h0 ↦ by
          dsimp [D]; simp only [Matrix.single_apply]; split_ifs with h
          · rw [← h.1, ← h.2] at h0; exact absurd h0 hal.ne'
          · rfl) r hr_nn q hr_c
      have hdot : fullCoeff C q ⬝ᵥ (D *ᵥ (N.stoichMatrix *ᵥ r)) =
          fullCoeff C q j₀ * (N.stoichMatrix *ᵥ r) i₀ := by
        dsimp [D]; rw [dotProduct, Finset.sum_eq_single j₀]
        · rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i₀]
          · simp
          · intro i _ hi; simp [hi.symm]
          · intro h; exact absurd (Finset.mem_univ i₀) h
        · intro j _ hj; simp [Matrix.mulVec, dotProduct, hj.symm]
        · intro h; exact absurd (Finset.mem_univ j₀) h
      rwa [hdot] at htan
    have hcons : ∀ k : K, HasConsistentReactantSigns N (C k) := by
      intro k; rw [hasConsistentReactantSigns_def]; intro i _ j₁ hj₁ j₂ hj₂
      rw [mem_activeReactantReactions_iff] at hj₁ hj₂
      by_contra hneg; replace hneg : realSign (C k j₁) * realSign (C k j₂) < 0 := not_le.mp hneg
      have hprod_neg : C k j₁ * C k j₂ < 0 := by
        rw [← realSign_mul_abs'' (C k j₁), ← realSign_mul_abs'' (C k j₂), mul_mul_mul_comm]
        exact mul_neg_of_neg_of_pos hneg (mul_pos (abs_pos.mpr hj₁.1) (abs_pos.mpr hj₂.1))
      obtain ⟨r₀, hr₀_int, hr₀_pos⟩ := Part.interior_cone_inter_posOrthant_nonempty (Sum.inl k)
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
        ((isOpen_interior.inter (isOpen_posOrthant R)).mem_nhds ⟨hr₀_int, hr₀_pos⟩)
      have hr₁_mem : r₀ + (ε / 2 : ℝ) • Pi.single j₁ (1 : ℝ) ∈
          Part.cone (Sum.inl k) ∩ posOrthant R := by
        have hm := hball (by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left,
            norm_smul (ε / 2 : ℝ) (Pi.single j₁ (1 : ℝ)), Real.norm_of_nonneg (by positivity)]
          have hle1 : ‖(Pi.single j₁ (1 : ℝ) : R → ℝ)‖ ≤ 1 :=
            (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by by_cases hj : j = j₁ <;> simp [hj]
          nlinarith [half_lt_self hε])
        exact ⟨interior_subset hm.1, hm.2⟩
      have hvanish : ∀ r ∈ Part.cone (Sum.inl k) ∩ posOrthant R,
          (N.stoichMatrix *ᵥ r) i = 0 := fun r ⟨hr1, hr2⟩ ↦ by
        by_contra hd_ne
        have ht1 : C k j₁ * (N.stoichMatrix *ᵥ r) i ≤ 0 := by
          simpa [fullCoeff_inl] using hterm_nn (Sum.inl k) hr1
            (posOrthant_subset_nonnegOrthant R hr2) hj₁.2
        have ht2 : C k j₂ * (N.stoichMatrix *ᵥ r) i ≤ 0 := by
          simpa [fullCoeff_inl] using hterm_nn (Sum.inl k) hr1
            (posOrthant_subset_nonnegOrthant R hr2) hj₂.2
        have hpos_prod := mul_nonneg_of_nonpos_of_nonpos ht1 ht2
        have hneg_prod :
            C k j₁ * (N.stoichMatrix *ᵥ r) i * (C k j₂ * (N.stoichMatrix *ᵥ r) i) < 0 := by
          rw [show C k j₁ * (N.stoichMatrix *ᵥ r) i * (C k j₂ * (N.stoichMatrix *ᵥ r) i) =
            (C k j₁ * C k j₂) * ((N.stoichMatrix *ᵥ r) i * (N.stoichMatrix *ᵥ r) i) by ring]
          exact mul_neg_of_neg_of_pos hprod_neg (mul_self_pos.mpr hd_ne)
        linarith
      have h0 := hvanish r₀ ⟨interior_subset hr₀_int, hr₀_pos⟩
      have h1 := hvanish _ hr₁_mem
      have hexp : (N.stoichMatrix *ᵥ (r₀ + (ε / 2 : ℝ) • Pi.single j₁ (1 : ℝ))) i =
          (N.stoichMatrix *ᵥ r₀) i + (ε / 2) * N.stoichMatrix i j₁ := by simp [Matrix.mulVec]
      have hst0 : N.stoichMatrix i j₁ = 0 := (mul_eq_zero.mp (by linarith :
        (ε / 2) * N.stoichMatrix i j₁ = 0)).resolve_left (by linarith)
      have hb0 : N.beta i j₁ = 0 := (Nat.mul_eq_zero.mp (hAG1' i j₁)).resolve_left hj₁.2.ne'
      rw [ReactionNetwork.stoichMatrix_apply, hb0, Nat.cast_zero, zero_sub] at hst0
      have hnat_pos : (0 : ℝ) < N.alpha i j₁ := Nat.cast_pos.mpr hj₁.2; linarith
    have hcons_q : ∀ q : K ⊕ K, HasConsistentReactantSigns N (fullCoeff C q) := fun q ↦ by
      cases q with | inl k => exact hcons k | inr k => exact hcons_neg (hcons k)
    rw [satisfiesC4_iff_unrestricted]; refine ⟨hcons, fun q i hi ↦ ?_⟩
    obtain ⟨j, hj_ne, hj_pos⟩ := mem_activeReactantSpecies_iff.mp hi
    have hsign_nn : ∀ r ∈ Part.cone q, r ∈ nonnegOrthant R →
        0 ≤ (-commonReactantSign N (fullCoeff C q) i • N.stoichMatrix i) ⬝ᵥ r :=
      fun r hr hr_nn ↦ by
        have ht := hterm_nn q hr hr_nn hj_pos
        rw [show fullCoeff C q j = |fullCoeff C q j| * commonReactantSign N (fullCoeff C q) i by
          rw [commonReactantSign_eq_realSign (hcons_q q)
            (mem_activeReactantReactions_iff.mpr ⟨hj_ne, hj_pos⟩), mul_comm, realSign_mul_abs''],
          mul_assoc] at ht
        have hs := nonpos_of_mul_nonpos_right ht (abs_pos.mpr hj_ne)
        rw [neg_smul, neg_dotProduct, smul_dotProduct, smul_eq_mul]
        change 0 ≤ -(commonReactantSign N (fullCoeff C q) i * (N.stoichMatrix *ᵥ r) i); linarith
    let A : Matrix (P ⊕ R) R ℝ := Matrix.of fun idx ↦ match idx with
      | Sum.inl p => -(Part.signOf q p • Part.H p) | Sum.inr j' => -(Pi.single j' (1 : ℝ))
    let c : R → ℝ := (-commonReactantSign N (fullCoeff C q) i) • N.stoichMatrix i
    have himp : ∀ r : R → ℝ, A *ᵥ r ≤ 0 → (-c) ⬝ᵥ r ≤ 0 := fun r hAr ↦ by
      have hr_cone : r ∈ Part.cone q := Part.mem_cone_iff.mpr fun p ↦ by
        have hp : (-(Part.signOf q p • Part.H p)) ⬝ᵥ r ≤ 0 := hAr (Sum.inl p)
        rw [neg_dotProduct, smul_dotProduct, smul_eq_mul] at hp
        change 0 ≤ Part.signOf q p * (Part.H p ⬝ᵥ r); linarith
      have hr_nn : r ∈ nonnegOrthant R := fun j' ↦ by
        have hj' : (-(Pi.single j' (1 : ℝ))) ⬝ᵥ r ≤ 0 := hAr (Sum.inr j')
        rw [neg_dotProduct, single_dotProduct, one_mul] at hj'; linarith
      rw [neg_dotProduct]; linarith [hsign_nn r hr_cone hr_nn]
    obtain ⟨u, hu_nn, hAu⟩ := (A.farkas_homogeneous (-c)).mpr himp
    let lam : P → ℝ := fun p ↦ u (Sum.inl p); let e : R → ℝ := fun j' ↦ u (Sum.inr j')
    have heq : c = (∑ p : P, lam p • (Part.signOf q p • Part.H p)) + e := by
      funext j'; have hj' := congrFun hAu j'
      simp only [A, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        Fintype.sum_sum_type, Pi.neg_apply, neg_mul, Pi.smul_apply, smul_eq_mul,
        Finset.sum_apply, Pi.add_apply] at hj' ⊢
      have he_sum : ∑ k : R, -((Pi.single k (1 : ℝ) : R → ℝ) j' * u (Sum.inr k)) = -e j' := by
        rw [Finset.sum_eq_single j']
        · simp [e]
        · intro k _ hk; simp [Pi.single_eq_of_ne hk.symm]
        · intro h; exact absurd (Finset.mem_univ j') h
      have hp_sum : ∑ p : P, -(Part.signOf q p * Part.H p j' * u (Sum.inl p)) =
          -(∑ p : P, lam p * (Part.signOf q p * Part.H p j')) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun p _ ↦ by dsimp [lam]; ring
      rw [hp_sum, he_sum] at hj'; linarith
    have hev : e ⬝ᵥ μ = 0 := by
      have hcv : c ⬝ᵥ μ = 0 := by
        dsimp [c]; rw [smul_dotProduct, smul_eq_mul]
        change _ * (N.stoichMatrix *ᵥ μ) i = 0; simp [hΓμ]
      have hdot := congrArg (· ⬝ᵥ μ) heq; rw [add_dotProduct, sum_dotProduct, hcv] at hdot
      have hH : ∑ p : P, (lam p • (Part.signOf q p • Part.H p)) ⬝ᵥ μ = 0 :=
        Finset.sum_eq_zero fun p _ ↦ by
          rw [smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
          change lam p * (Part.signOf q p * (Part.H *ᵥ μ) p) = 0; rw [hHμ]; simp
      linarith
    have he_zero : e = 0 := funext fun j' ↦ (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      fun k _ ↦ mul_nonneg (hu_nn (Sum.inr k)) (hμ_pos k).le).mp hev j'
        (Finset.mem_univ j'))).resolve_right (hμ_pos j').ne'
    exact ⟨lam, fun p ↦ hu_nn (Sum.inl p), by change c = _; rw [heq, he_zero, add_zero]⟩
  exact ⟨⟨hA_to_B, hB_to_A⟩, ⟨fun h ↦ hB_to_C (hA_to_B h), fun h ↦ hB_to_A (hC_to_B h)⟩⟩

/-- **Lemma 3 (`lem.tan`, Jacobian form, L1046--1050)**: under **AG1--AG2** and kernel
compatibility $\ker H = \ker \Gamma$, **C4** holds iff $D \Gamma r \in T_r G$ for every
nonnegative reactant-supported Jacobian matrix $D$ and every $r \in \bar{\mathbb{R}}_+^R$. -/
theorem lemma3_tan {S P R K : Type*} [Fintype S] [Fintype P] [DecidableEq P]
    [Fintype R] [Finite K]
    {N : ReactionNetwork S R} (hN : N.IsWellPosedNetwork)
    {Part : OrderedConicPartition P R K} (hComp : Part.IsCompatibleWith N) (C : Matrix K R ℝ) :
    SatisfiesC4 N Part C ↔
      ∀ D : Matrix R S ℝ, (∀ i j, 0 < N.alpha i j → 0 ≤ D j i) →
        (∀ i j, N.alpha i j = 0 → D j i = 0) →
        ∀ r ∈ nonnegOrthant R, D *ᵥ (N.stoichMatrix *ᵥ r) ∈ pwlTangentCone Part C r := by
  classical
  obtain ⟨hAG1, hFlux⟩ := N.isWellPosedNetwork_def.mp hN
  obtain ⟨μ, hμ_pos, hΓμ⟩ := N.hasPositiveFluxInKer_def.mp hFlux
  have hHμ := ((Part.isCompatibleWith_def N).mp hComp μ).mpr hΓμ
  exact (lemma3_tan_of_common_pos_ker hAG1 ⟨μ, hμ_pos, hHμ, hΓμ⟩ C).1

/-- **Lemma 3 (`lem.tan`, Kinetics form, L1046--1050)**: under **AG1--AG2** and $\ker H = \ker
\Gamma$, **C4** holds iff $\frac{\partial R}{\partial x}(x) \Gamma R(x) \in T_{R(x)} G$ for all
admissible kinetics $R \in \mathscr{K}_\Gamma$ and $x \in \bar{\mathbb{R}}_+^S$ (equivalently in
`VariationalAnalysis.clarkeTangentCone` at every unit-level $R(x)$ with $\tilde{V}(R(x)) = 1$). -/
theorem lemma3_tan_admissible {S P R K : Type*} [Fintype S] [DecidableEq S]
    [Fintype P] [DecidableEq P] [Fintype R] [Finite K]
    {N : ReactionNetwork S R} (hN : N.IsWellPosedNetwork)
    {Part : OrderedConicPartition P R K} (hComp : Part.IsCompatibleWith N) (C : Matrix K R ℝ) :
    SatisfiesC4 N Part C ↔
      ∀ R_rate : (S → ℝ) → (R → ℝ), IsAdmissibleKinetics N R_rate →
        ∀ x ∈ nonnegOrthant S, rateTimeDeriv N R_rate x ∈ pwlTangentCone Part C (R_rate x) := by
  obtain ⟨hAG1, hFlux⟩ := N.isWellPosedNetwork_def.mp hN
  obtain ⟨μ, hμ_pos, hΓμ⟩ := N.hasPositiveFluxInKer_def.mp hFlux
  have hHμ := ((Part.isCompatibleWith_def N).mp hComp μ).mpr hΓμ
  exact (lemma3_tan_of_common_pos_ker hAG1 ⟨μ, hμ_pos, hHμ, hΓμ⟩ C).2

/-! ## 3. Lemma 4 (`lem.cone_addition`) and Endpoint Counterexample -/

/-- Nonnegative scalar invariance of `VariationalAnalysis.clarkeTangentCone`. -/
theorem smul_mem_clarkeTangentCone {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {G : Set H} {r z : H} {c : ℝ} (hc : 0 ≤ c)
    (hz : z ∈ VariationalAnalysis.clarkeTangentCone G r) :
    c • z ∈ VariationalAnalysis.clarkeTangentCone G r := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · rw [zero_smul, VariationalAnalysis.zero_mem_clarkeTangentCone_iff]; exact hz.1
  · refine ⟨hz.1, fun ε hε ↦ ?_⟩
    obtain ⟨U, hU, V, hV, hUV⟩ := Filter.eventually_prod_iff.mp (hz.2 (ε / c) (div_pos hε hc_pos))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hV
    filter_upwards [prod_mem_prod hU (Ioo_mem_nhdsGT (div_pos hδ hc_pos))] with
      p ⟨hpU, hp_gt, hp_lt⟩
    have hcp_pos : 0 < c * p.2 := mul_pos hc_pos hp_gt
    have hcp_mem : V (c * p.2) := hball ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hcp_pos]
      exact (lt_div_iff₀' hc_pos).mp hp_lt, hcp_pos⟩
    obtain ⟨w, hw, hmem⟩ := hUV hpU hcp_mem
    refine ⟨c • w, ?_, by rwa [smul_smul, mul_comm p.2 c]⟩
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc_pos.le]
    exact (mul_lt_mul_of_pos_left hw hc_pos).trans_eq (mul_div_cancel₀ _ hc_pos.ne')

/-- Finite convex combination tangent-cone inclusion for any set $G$ in a Hilbert space: if $r_i \in
G$, $z_i \in T_{r_i} G$, and $w_i \ge 0$ with $\sum_{i \in s} w_i = 1$, then $\sum_{i \in s} w_i
z_i \in T_{\sum w_i r_i} \mathrm{co}(G)$. -/
theorem lemma4_cone_addition_finset {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {G : Set H} {ι : Type*} (s : Finset ι) {r z : ι → H} {w : ι → ℝ}
    (hr : ∀ i ∈ s, r i ∈ G) (hz : ∀ i ∈ s, z i ∈ VariationalAnalysis.clarkeTangentCone G (r i))
    (hw_nn : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1) :
    (∑ i ∈ s, w i • z i) ∈
      VariationalAnalysis.clarkeTangentCone (convexHull ℝ G) (∑ i ∈ s, w i • r i) := by
  classical
  let K : Set H := convexHull ℝ G; have hK_conv : Convex ℝ K := convex_convexHull ℝ G
  let rBar : H := ∑ i ∈ s, w i • r i; let zBar : H := ∑ i ∈ s, w i • z i
  refine ⟨hK_conv.sum_mem hw_nn hw_sum fun i hi ↦ subset_convexHull ℝ G (hr i hi), fun ε hε ↦ ?_⟩
  let C_norm : ℝ := ∑ i ∈ s, w i + 1; have hC_pos : 0 < C_norm := by
    have h0 : 0 ≤ ∑ i ∈ s, w i := Finset.sum_nonneg hw_nn; linarith
  let ε₁ : ℝ := ε / (2 * C_norm); have hε₁_pos : 0 < ε₁ := div_pos hε (by positivity)
  have hz_ev : ∀ i ∈ s, ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      ∃ u : H, ‖u - z i‖ < ε₁ ∧ r i + t • u ∈ G := fun i hi ↦ by
    obtain ⟨U, hU, V, hV, hUV⟩ := Filter.eventually_prod_iff.mp ((hz i hi).2 ε₁ hε₁_pos)
    exact Eventually.mono hV fun t ht ↦ hUV (mem_of_mem_nhdsWithin (hr i hi) hU) ht
  obtain ⟨t₀, ht₀_pos, ht₀_prop⟩ :=
    ((eventually_nhdsWithin_of_forall fun _ h ↦ h : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t).and
      ((Filter.eventually_all_finset s).mpr hz_ev)).exists
  choose u hu_norm hu_mem using fun (i : s) ↦ ht₀_prop i.1 i.2
  let y₀ : H := ∑ i : s, w i.1 • (r i.1 + t₀ • u i)
  have hy₀_mem : y₀ ∈ K := hK_conv.sum_mem (fun i _ ↦ hw_nn i.1 i.2)
    ((Finset.sum_coe_sort s w).trans hw_sum) (fun i _ ↦ subset_convexHull ℝ G (hu_mem i))
  have hdiff_norm : ‖∑ i : s, w i.1 • (u i - z i.1)‖ < ε / 2 := calc
    ‖∑ i : s, w i.1 • (u i - z i.1)‖ ≤ ∑ i : s, ‖w i.1 • (u i - z i.1)‖ := norm_sum_le _ _
    _ = ∑ i : s, w i.1 * ‖u i - z i.1‖ := Finset.sum_congr rfl fun i _ ↦ by
          rw [norm_smul, Real.norm_of_nonneg (hw_nn i.1 i.2)]
    _ ≤ ∑ i : s, w i.1 * ε₁ :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hu_norm i).le (hw_nn i.1 i.2)
    _ = (∑ i ∈ s, w i) * ε₁ := by rw [← Finset.sum_mul, Finset.sum_coe_sort s w]
    _ < C_norm * ε₁ := mul_lt_mul_of_pos_right (by dsimp [C_norm]; linarith) hε₁_pos
    _ = ε / 2 := by dsimp [ε₁]; field_simp
  have hnear : K ∩ Metric.ball rBar (t₀ * (ε / 2)) ∈ 𝓝[K] rBar := Filter.inter_mem
    self_mem_nhdsWithin (nhdsWithin_le_nhds (Metric.ball_mem_nhds _ (mul_pos ht₀_pos
      (half_pos hε))))
  filter_upwards [prod_mem_prod hnear (Ioo_mem_nhdsGT ht₀_pos)] with p ⟨⟨hpK, hp_ball⟩, hp0, hp1⟩
  let dir : H := t₀⁻¹ • (y₀ - p.1)
  have hy₀_eq : y₀ = rBar + t₀ • (zBar + ∑ i : s, w i.1 • (u i - z i.1)) := by
    have hr_coe : (∑ i : s, w i.1 • r i.1) = rBar := Finset.sum_coe_sort s fun i ↦ w i • r i
    have hz_coe : (∑ i : s, w i.1 • z i.1) = zBar := Finset.sum_coe_sort s fun i ↦ w i • z i
    calc y₀ = ∑ i : s, (w i.1 • r i.1 + (t₀ * w i.1) • u i) := Finset.sum_congr rfl fun i _ ↦ by
            rw [smul_add, smul_smul, mul_comm (w i.1) t₀]
      _ = rBar + ∑ i : s, t₀ • (w i.1 • z i.1 + w i.1 • (u i - z i.1)) := by
            rw [Finset.sum_add_distrib, hr_coe]; congr 1
            exact Finset.sum_congr rfl fun i _ ↦ by rw [← smul_add, smul_smul, add_sub_cancel]
      _ = rBar + t₀ • (zBar + ∑ i : s, w i.1 • (u i - z i.1)) := by
            rw [← Finset.smul_sum, Finset.sum_add_distrib, hz_coe]
  refine ⟨dir, ?_, ?_⟩
  · have h1 : dir - zBar = t₀⁻¹ • (rBar - p.1) + ∑ i : s, w i.1 • (u i - z i.1) := by
      dsimp [dir]
      rw [hy₀_eq, show rBar + t₀ • (zBar + ∑ i : s, w i.1 • (u i - z i.1)) - p.1 =
        (rBar - p.1) + t₀ • (zBar + ∑ i : s, w i.1 • (u i - z i.1)) by abel,
        smul_add, inv_smul_smul₀ ht₀_pos.ne']; abel
    have h2 : ‖t₀⁻¹ • (rBar - p.1)‖ < ε / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr ht₀_pos).le, inv_mul_lt_iff₀ ht₀_pos]
      simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev, mul_comm] using hp_ball
    rw [h1]; exact (norm_add_le _ _).trans_lt (by linarith)
  · have heq : p.1 + p.2 • dir = (1 - p.2 / t₀) • p.1 + (p.2 / t₀) • y₀ := by
      dsimp [dir]; rw [smul_smul, show p.2 * t₀⁻¹ = p.2 / t₀ from (div_eq_mul_inv p.2 t₀).symm,
        sub_smul, one_smul, smul_sub]; abel
    rw [heq]; exact hK_conv hpK hy₀_mem (by linarith [(div_le_one ht₀_pos).mpr hp1.le])
      (div_nonneg hp0.le ht₀_pos.le) (by ring)

/-- **Lemma 4 (`lem.cone_addition`, convex-combination form, L1053--1056)**: for any $r_1, r_2 \in
G$ and $\alpha \in [0, 1]$, $\alpha T_{r_1} G + (1 - \alpha) T_{r_2} G \subseteq T_{\alpha r_1 +
(1 - \alpha) r_2} \mathrm{co}(G)$. -/
theorem lemma4_cone_addition_convex {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {G : Set H} {r₁ r₂ z₁ z₂ : H} {α : ℝ} (hr₁ : r₁ ∈ G) (hr₂ : r₂ ∈ G) (hα : α ∈ Icc (0 : ℝ) 1)
    (hz₁ : z₁ ∈ VariationalAnalysis.clarkeTangentCone G r₁)
    (hz₂ : z₂ ∈ VariationalAnalysis.clarkeTangentCone G r₂) :
    α • z₁ + (1 - α) • z₂ ∈
      VariationalAnalysis.clarkeTangentCone (convexHull ℝ G) (α • r₁ + (1 - α) • r₂) := by
  simpa using lemma4_cone_addition_finset (G := G) (Finset.univ : Finset Bool)
    (r := fun b ↦ bif b then r₁ else r₂) (z := fun b ↦ bif b then z₁ else z₂)
    (w := fun b ↦ bif b then α else 1 - α)
    (fun b _ ↦ by cases b <;> [exact hr₂; exact hr₁])
    (fun b _ ↦ by cases b <;> [exact hz₂; exact hz₁])
    (fun b _ ↦ by cases b <;> [exact sub_nonneg.mpr hα.2; exact hα.1]) (by simp)

/-- **Lemma 4 (`lem.cone_addition`, open-interior conic addition form, L1053--1056)**: for any
$r_1, r_2 \in G$, $\alpha \in (0, 1)$, and $c_1, c_2 \ge 0$,
$c_1 T_{r_1} G + c_2 T_{r_2} G \subseteq T_{\alpha r_1 + (1 - \alpha) r_2} \mathrm{co}(G)$ (in
particular $T_{r_1} G + T_{r_2} G \subseteq T_{\alpha r_1 + (1 - \alpha) r_2} \mathrm{co}(G)$
when $\alpha \in (0, 1)$). -/
theorem lemma4_cone_addition_open {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {G : Set H} {r₁ r₂ z₁ z₂ : H} {α c₁ c₂ : ℝ} (hr₁ : r₁ ∈ G) (hr₂ : r₂ ∈ G)
    (hα : α ∈ Ioo (0 : ℝ) 1) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hz₁ : z₁ ∈ VariationalAnalysis.clarkeTangentCone G r₁)
    (hz₂ : z₂ ∈ VariationalAnalysis.clarkeTangentCone G r₂) :
    c₁ • z₁ + c₂ • z₂ ∈
      VariationalAnalysis.clarkeTangentCone (convexHull ℝ G) (α • r₁ + (1 - α) • r₂) := by
  have hc := lemma4_cone_addition_convex hr₁ hr₂ ⟨hα.1.le, hα.2.le⟩
    (smul_mem_clarkeTangentCone (div_nonneg hc₁ hα.1.le) hz₁)
    (smul_mem_clarkeTangentCone (div_nonneg hc₂ (sub_nonneg.mpr hα.2.le)) hz₂)
  rwa [smul_smul, mul_div_cancel₀ _ hα.1.ne', smul_smul,
    mul_div_cancel₀ _ (sub_ne_zero.mpr hα.2.ne')] at hc

/-- Counterexample matrix $C = \begin{bmatrix} 1 & 0 \\ 1/2 & 1 \\ 1/2 & -1 \end{bmatrix}$ for the
endpoint case $\alpha = 1$ of Lemma 4 (`lem.cone_addition`). -/
noncomputable def erratumLemma4C : Matrix (Fin 3) (Fin 2) ℝ :=
  !![1, 0; (1 / 2 : ℝ), 1; (1 / 2 : ℝ), -1]

/-- Symmetric convex sublevel set $G = \{r \in \mathbb{R}^2 \mid \|C r\|_\infty \le 1\}$ for the
Lemma 4 endpoint counterexample. -/
noncomputable def erratumLemma4G : Set (EuclideanSpace ℝ (Fin 2)) :=
  WithLp.toLp 2 '' {r : Fin 2 → ℝ | cvxPWL erratumLemma4C r ≤ 1}

/-- **Lemma 4 Endpoint Counterexample**: at $\alpha = 1$, $T_{r_1} G + T_{r_2} G \not\subseteq
T_{\alpha r_1 + (1 - \alpha) r_2} \mathrm{co}(G)$ in general (unlike $\alpha \in (0, 1)$ in
`lemma4_cone_addition_open` or $\alpha T_{r_1} G + (1 - \alpha) T_{r_2} G$ in
`lemma4_cone_addition_convex`), witnessed by $r_1 = (1, 0), r_2 = (0, 1) \in G$, $z_1 = (0, 0) \in
T_{r_1} G$, $z_2 = (1, -2) \in T_{r_2} G$, and $z_1 + z_2 \notin T_{r_1} \mathrm{co}(G)$. -/
theorem lemma4_endpoint_counterexample :
    let r₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let r₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let z₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
    let z₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -2]
    r₁ ∈ erratumLemma4G ∧ r₂ ∈ erratumLemma4G ∧
      z₁ ∈ VariationalAnalysis.clarkeTangentCone erratumLemma4G r₁ ∧
      z₂ ∈ VariationalAnalysis.clarkeTangentCone erratumLemma4G r₂ ∧
      z₁ + z₂ ∉ VariationalAnalysis.clarkeTangentCone (convexHull ℝ erratumLemma4G)
        ((1 : ℝ) • r₁ + (1 - (1 : ℝ)) • r₂) := by
  intro r₁ r₂ z₁ z₂
  have hC_cvx : Convex ℝ {r : Fin 2 → ℝ | cvxPWL erratumLemma4C r ≤ 1} :=
    fun u hu v hv a b ha hb hab ↦ by
      rw [Set.mem_ofPred_eq, cvxPWL_def] at hu hv ⊢
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      calc ‖a • (erratumLemma4C *ᵥ u) + b • (erratumLemma4C *ᵥ v)‖
          ≤ ‖a • (erratumLemma4C *ᵥ u)‖ + ‖b • (erratumLemma4C *ᵥ v)‖ := norm_add_le _ _
        _ = a * ‖erratumLemma4C *ᵥ u‖ + b * ‖erratumLemma4C *ᵥ v‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ ≤ a * 1 + b * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
        _ = 1 := by linarith
  have hG_conv : Convex ℝ erratumLemma4G :=
    hC_cvx.linear_image (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap
  have hmem_G : ∀ r : Fin 2 → ℝ,
      (∀ k : Fin 3, |(erratumLemma4C *ᵥ r) k| ≤ 1) → WithLp.toLp 2 r ∈ erratumLemma4G :=
    fun r h ↦ ⟨r, by
      rw [Set.mem_ofPred_eq, cvxPWL_def, pi_norm_le_iff_of_nonneg zero_le_one]
      intro k; simpa [Real.norm_eq_abs] using h k, rfl⟩
  have hr₁G : r₁ ∈ erratumLemma4G := hmem_G ![1, 0] fun k ↦ by
    fin_cases k <;> simp [erratumLemma4C, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hr₂G : r₂ ∈ erratumLemma4G := hmem_G ![0, 1] fun k ↦ by
    fin_cases k <;> simp [erratumLemma4C, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hz₁ : z₁ ∈ VariationalAnalysis.clarkeTangentCone erratumLemma4G r₁ := by
    rw [show z₁ = 0 from by ext i; fin_cases i <;> rfl,
      VariationalAnalysis.zero_mem_clarkeTangentCone_iff]; exact hr₁G
  have hz₂ : z₂ ∈ VariationalAnalysis.clarkeTangentCone erratumLemma4G r₂ := by
    have htarG : WithLp.toLp 2 ![1 / 2, 0] ∈ erratumLemma4G := hmem_G ![1 / 2, 0] fun k ↦ by
      fin_cases k <;> simp [erratumLemma4C, Matrix.mulVec, dotProduct] <;> norm_num
    have hsmul := smul_mem_clarkeTangentCone (by norm_num : (0 : ℝ) ≤ 2)
      (VariationalAnalysis.sub_mem_clarkeTangentCone_of_convex hG_conv hr₂G htarG)
    rwa [show (2 : ℝ) • (WithLp.toLp 2 ![1 / 2, 0] - r₂) = z₂ from by
      ext i; fin_cases i <;> norm_num [r₂, z₂]] at hsmul
  refine ⟨hr₁G, hr₂G, hz₁, hz₂, fun hmem ↦ ?_⟩
  rw [one_smul, sub_self, zero_smul, add_zero, hG_conv.convexHull_eq] at hmem
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.eventually_prod_iff.mp (hmem.2 (1 / 2) (by norm_num))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hV
  let t : ℝ := min (δ / 2) (1 / 2); have ht_pos : 0 < t := lt_min (half_pos hδ) (by norm_num)
  obtain ⟨w, hw_norm, u, huG, hu_eq⟩ := hUV (mem_of_mem_nhdsWithin hr₁G hU) (hball ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ), ht_pos⟩)
  have hw0_pos : 0 < w.ofLp 0 := by
    have hle : |w.ofLp 0 - (z₁ + z₂).ofLp 0| ≤ ‖w - (z₁ + z₂)‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (w - (z₁ + z₂)) 0
    have hlo := (abs_le.mp (hle.trans_lt hw_norm).le).1
    rw [show (z₁ + z₂).ofLp 0 = 1 by simp [z₁, z₂]] at hlo; linarith
  have hle1 : (erratumLemma4C *ᵥ u) 0 ≤ 1 := by
    rw [Set.mem_ofPred_eq, cvxPWL_def, pi_norm_le_iff_of_nonneg zero_le_one] at huG
    exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using huG 0)
  have hu0 : u 0 = 1 + t * w.ofLp 0 := by
    simpa [ofEuc, r₁] using congrFun (congrArg ofEuc hu_eq) 0
  have h0_eq : (erratumLemma4C *ᵥ u) 0 = u 0 := by
    simp [erratumLemma4C, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [h0_eq, hu0] at hle1; linarith [mul_pos ht_pos hw0_pos]

/-! ## 4. Theorem 6 (`cont.vs.cvx`) and Unrestricted-Partition Convexification -/

private lemma continuousPWL_ker_and_level_props {S P R K : Type*} [Fintype S] [DecidableEq S]
    [Finite P] [Fintype R]
    {N : ReactionNetwork S R} {Part : OrderedConicPartition P R K} {C : Matrix K R ℝ}
    {Vtilde : (R → ℝ) → ℝ} (hCont : IsContinuousPWL Part C Vtilde)
    (hnonneg : ∀ R_rate, IsAdmissibleKinetics N R_rate →
      ∀ x ∈ nonnegOrthant S, 0 ≤ Vtilde (R_rate x))
    (hposDef : ∀ R_rate, IsAdmissibleKinetics N R_rate → ∀ x ∈ nonnegOrthant S,
      Vtilde (R_rate x) = 0 ↔ N.stoichMatrix *ᵥ R_rate x = 0) :
    (∀ μ ∈ posOrthant R, Part.H *ᵥ μ = 0 → N.stoichMatrix *ᵥ μ = 0) ∧
    (∀ r : R → ℝ, 0 ≤ Vtilde r) ∧
    (∀ r : R → ℝ, Vtilde r = 0 ↔ N.stoichMatrix *ᵥ r = 0) := by
  classical
  have hVcone := ((isContinuousPWL_def Part C Vtilde).mp hCont).2
  obtain ⟨μ, hμ_pos, hHμ⟩ := ((isValidPartitionMatrix_def Part.H).mp Part.valid_H).2.2
  have hV_add_kerH : ∀ (r u : R → ℝ), Part.H *ᵥ u = 0 → Vtilde (r + u) = Vtilde r := fun r u hu ↦ by
    obtain ⟨q, hq⟩ := Part.exists_mem_cone r
    have hru : r + u ∈ Part.cone q := Part.mem_cone_iff.mpr fun i ↦ by
      rw [Matrix.mulVec_add, Pi.add_apply, hu, Pi.zero_apply, add_zero]
      exact Part.mem_cone_iff.mp hq i
    have h1 := hVcone q u (Part.mem_cone_iff.mpr fun i ↦ by simp [hu])
    have h2 := hVcone (Sum.swap q) u (Part.mem_cone_iff.mpr fun i ↦ by simp [hu])
    rw [fullCoeff_swap, neg_dotProduct] at h2
    rw [hVcone q (r + u) hru, hVcone q r hq, dotProduct_add, show fullCoeff C q ⬝ᵥ u = 0 by
      linarith, add_zero]
  have hV_pd_pos : ∀ r ∈ posOrthant R, Vtilde r = 0 ↔ N.stoichMatrix *ᵥ r = 0 := fun r hr ↦ by
    obtain ⟨R_rate, x, hAdm, hx, hRx⟩ := realize_posOrthant_point' N hr
    exact hRx ▸ hposDef R_rate hAdm x (posOrthant_subset_nonnegOrthant S hx)
  have hV_kerH_pos : ∀ μ' ∈ posOrthant R, Part.H *ᵥ μ' = 0 → N.stoichMatrix *ᵥ μ' = 0 := by
    intro μ' hμ'_pos hHμ'
    have h0 : Vtilde 0 = 0 := by
      obtain ⟨q, hq⟩ := Part.exists_mem_cone (0 : R → ℝ); rw [hVcone q 0 hq, dotProduct_zero]
    exact (hV_pd_pos μ' hμ'_pos).mp (by simpa [zero_add, h0] using hV_add_kerH 0 μ' hHμ')
  have hΓμ : N.stoichMatrix *ᵥ μ = 0 := hV_kerH_pos μ hμ_pos hHμ
  refine ⟨hV_kerH_pos, fun r ↦ ?_, fun r ↦ ?_⟩
  · obtain ⟨t, _, hrt⟩ := shift_mem_posOrthant'' r hμ_pos
    obtain ⟨R_rate, x, hAdm, hx, hRx⟩ := realize_posOrthant_point' N hrt
    rw [← hV_add_kerH r (t • μ) (by rw [Matrix.mulVec_smul, hHμ, smul_zero]), ← hRx]
    exact hnonneg R_rate hAdm x (posOrthant_subset_nonnegOrthant S hx)
  · obtain ⟨t, _, hrt⟩ := shift_mem_posOrthant'' r hμ_pos
    rw [← hV_add_kerH r (t • μ) (by rw [Matrix.mulVec_smul, hHμ, smul_zero]),
      ← show N.stoichMatrix *ᵥ (r + t • μ) = N.stoichMatrix *ᵥ r by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, hΓμ, smul_zero, add_zero]]
    exact hV_pd_pos (r + t • μ) hrt

private lemma chamber_polyhedron_decomposition {P R K : Type*} [Finite P] [Fintype R]
    (Part : OrderedConicPartition P R K) (C : Matrix K R ℝ) {Vtilde : (R → ℝ) → ℝ}
    (hCont : IsContinuousPWL Part C Vtilde) (hVnn : ∀ r : R → ℝ, 0 ≤ Vtilde r)
    (W_lin : Submodule ℝ (EuclideanSpace ℝ R))
    (hV_eq_zero : ∀ r : R → ℝ, Vtilde r = 0 ↔ toEuc r ∈ W_lin) (q : K ⊕ K) :
    ∃ s : Finset (EuclideanSpace ℝ R),
      (∀ x ∈ s, Vtilde (ofEuc x) ≤ 1) ∧
      (toEuc '' (Part.cone q ∩ {r : R → ℝ | fullCoeff C q ⬝ᵥ r ≤ 1})) ⊆
        convexHull ℝ (s : Set (EuclideanSpace ℝ R)) + (W_lin : Set (EuclideanSpace ℝ R)) := by
  classical
  cases nonempty_fintype P
  have hVcone := ((isContinuousPWL_def Part C Vtilde).mp hCont).2
  let φP : P → EuclideanSpace ℝ R × ℝ →ₗ[ℝ] ℝ := fun p ↦
    { toFun := fun ⟨x, _⟩ ↦ Part.signOf q p * (Part.H p ⬝ᵥ ofEuc x)
      map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ by simp only [ofEuc_add, dotProduct_add, mul_add]
      map_smul' := fun _ ⟨_, _⟩ ↦ by
        simp only [Prod.smul_fst, ofEuc_smul, dotProduct_smul, smul_eq_mul, RingHom.id_apply]
        ring }
  let φ1 : EuclideanSpace ℝ R × ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun ⟨x, t⟩ ↦ t - (fullCoeff C q ⬝ᵥ ofEuc x)
      map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ by simp only [ofEuc_add, dotProduct_add]; ring
      map_smul' := fun _ ⟨_, _⟩ ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, ofEuc_smul, dotProduct_smul,
          smul_eq_mul, RingHom.id_apply]; ring }
  let φh : EuclideanSpace ℝ R × ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun ⟨_, t⟩ ↦ t, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let S_dual : Finset (Module.Dual ℝ (EuclideanSpace ℝ R × ℝ)) :=
    insert φ1 (insert φh (Finset.univ.image φP))
  let K_cone : PointedCone ℝ (EuclideanSpace ℝ R × ℝ) :=
    PointedCone.dual (LinearMap.id : Module.Dual ℝ _ →ₗ[ℝ] Module.Dual ℝ _) (S_dual : Set _)
  obtain ⟨gen, hgen⟩ := PointedCone.DualFG.fg (C := K_cone) ⟨S_dual, rfl⟩
  have hK_mem : ∀ z : EuclideanSpace ℝ R × ℝ, z ∈ K_cone ↔
      ofEuc z.1 ∈ Part.cone q ∧ fullCoeff C q ⬝ᵥ ofEuc z.1 ≤ z.2 ∧ 0 ≤ z.2 := fun ⟨x, t⟩ ↦ by
    rw [PointedCone.mem_dual]; constructor
    · intro hz
      have hcone : ofEuc x ∈ Part.cone q := Part.mem_cone_iff.mpr fun p ↦ by
        simpa [φP, Matrix.mulVec] using hz (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem φP (Finset.mem_univ p)))))
      have h1 := hz (Finset.mem_coe.mpr (Finset.mem_insert_self φ1 _))
      have h2 := hz (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self φh _)))
      simp only [LinearMap.id_apply, φ1, φh, LinearMap.coe_mk, AddHom.coe_mk] at h1 h2
      exact ⟨hcone, by linarith, h2⟩
    · rintro ⟨hcone, hle, ht⟩ f hf
      simp only [S_dual, Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.mem_insert_iff, Set.mem_range] at hf
      rcases hf with rfl | rfl | ⟨p, rfl⟩
      · change 0 ≤ t - fullCoeff C q ⬝ᵥ ofEuc x; linarith
      · exact ht
      · exact Part.mem_cone_iff.mp hcone p
  have hgen_sub : ∀ z ∈ gen, z ∈ K_cone := fun z hz ↦
    hgen ▸ (Submodule.subset_span hz : z ∈ PointedCone.hull ℝ (gen : Set _))
  have hzero_le_W : PointedCone.hull ℝ (Finset.zeroSliceGenerators gen : Set _) ≤
      PointedCone.ofSubmodule W_lin := Submodule.span_le.mpr fun x hx ↦ by
    obtain ⟨z, hz, hz0, rfl⟩ := Finset.mem_zeroSliceGenerators.mp hx
    obtain ⟨hcone, hle, _⟩ := (hK_mem z).mp (hgen_sub z hz)
    have hV0 : Vtilde (ofEuc z.1) = 0 :=
      le_antisymm (by rw [hVcone q _ hcone]; rwa [hz0] at hle) (hVnn (ofEuc z.1))
    change z.1 ∈ W_lin; simpa using (hV_eq_zero (ofEuc z.1)).mp hV0
  let s : Finset (EuclideanSpace ℝ R) := insert 0 (Finset.positiveSliceGenerators gen)
  refine ⟨s, fun x hx ↦ ?_, ?_⟩
  · rcases Finset.mem_insert.mp hx with rfl | hpos
    · obtain ⟨q₀, hq₀⟩ := Part.exists_mem_cone (0 : R → ℝ)
      change Vtilde 0 ≤ 1; rw [hVcone q₀ 0 hq₀, dotProduct_zero]; exact zero_le_one
    · obtain ⟨hcone, hle, _⟩ := (hK_mem (x, 1)).mp
        (hgen ▸ Finset.mem_hull_one_of_mem_positiveSliceGenerators hpos)
      rw [hVcone q _ hcone]; exact hle
  · rintro x ⟨r, ⟨hr_c, hr_le⟩, rfl⟩
    have hslice := Finset.setOf_prod_one_mem_hull_eq_convexHull_add gen
      (fun z hz ↦ ((hK_mem z).mp (hgen_sub z hz)).2.2)
    have hx1 : toEuc r ∈ {y | (y, (1 : ℝ)) ∈ PointedCone.hull ℝ (gen : Set _)} := by
      change (toEuc r, (1 : ℝ)) ∈ Submodule.span (Nonneg ℝ) (gen : Set _)
      rw [hgen]; exact (hK_mem (toEuc r, 1)).mpr ⟨hr_c, hr_le, zero_le_one⟩
    rw [hslice] at hx1; obtain ⟨u, hu, w, hw, heq⟩ := Set.mem_add.mp hx1
    exact Set.mem_add.mpr ⟨u, convexHull_mono (by simp [s]) hu, w, hzero_le_W hw, heq⟩

private lemma polyhedron_gauge_matrix_of_sublevel {R : Type*} [Fintype R]
    (W_lin : Submodule ℝ (EuclideanSpace ℝ R)) (P_sym : Finset (EuclideanSpace ℝ R))
    (h0_P_sym : (0 : EuclideanSpace ℝ R) ∈ P_sym) (hP_sym_neg : ∀ x ∈ P_sym, -x ∈ P_sym)
    (hK_nhds : convexHull ℝ (P_sym : Set (EuclideanSpace ℝ R)) + (W_lin : Set _) ∈
      𝓝 (0 : EuclideanSpace ℝ R)) :
    ∃ (halfM' : ℕ) (_ : 0 < halfM') (C' : Matrix (Fin halfM') R ℝ),
      let K_bar : Set (EuclideanSpace ℝ R) :=
        convexHull ℝ (P_sym : Set (EuclideanSpace ℝ R)) + (W_lin : Set _)
      (∀ x ∈ K_bar, cvxPWL C' (ofEuc x) ≤ 1) ∧
      (∀ x : EuclideanSpace ℝ R, cvxPWL C' (ofEuc x) ≤ 1 → x ∈ K_bar) ∧
      (∀ r : R → ℝ, cvxPWL C' r = gauge K_bar (toEuc r)) ∧
      (∀ x : EuclideanSpace ℝ R, gauge K_bar x = 0 ↔ x ∈ W_lin) := by
  classical
  let K_bar : Set (EuclideanSpace ℝ R) :=
    convexHull ℝ (P_sym : Set (EuclideanSpace ℝ R)) + (W_lin : Set _)
  have hK_conv : Convex ℝ K_bar := (convex_convexHull ℝ _).add W_lin.convex
  have h0_K : (0 : EuclideanSpace ℝ R) ∈ K_bar :=
    Set.mem_add.mpr ⟨0, subset_convexHull ℝ _ h0_P_sym, 0, W_lin.zero_mem, add_zero 0⟩
  have hK_neg : ∀ x ∈ K_bar, -x ∈ K_bar := by
    rintro _ ⟨u, hu, w, hw, rfl⟩
    have hneg_hull : -convexHull ℝ (P_sym : Set (EuclideanSpace ℝ R)) =
        convexHull ℝ (P_sym : Set (EuclideanSpace ℝ R)) := by
      rw [← convexHull_neg]; congr 1; ext y; simp only [Set.mem_neg, Finset.mem_coe]
      exact ⟨fun h ↦ by simpa using hP_sym_neg _ h, fun h ↦ hP_sym_neg _ h⟩
    exact Set.mem_add.mpr ⟨-u, hneg_hull ▸ Set.neg_mem_neg.mpr hu, -w, W_lin.neg_mem hw,
      (neg_add u w).symm⟩
  have hK_closed : IsClosed K_bar := by
    rw [show K_bar = (W_lin : Set _) + convexHull ℝ (P_sym : Set _) from add_comm _ _]
    have hW_closed : IsClosed (W_lin : Set (EuclideanSpace ℝ R)) :=
      Submodule.isClosed_of_finiteDimensional (𝕜 := ℝ) (E := EuclideanSpace ℝ R) W_lin
    exact hW_closed.add_right_of_isCompact
      (IsCompact.convexHull (𝕜 := ℝ) (E := EuclideanSpace ℝ R) P_sym.finite_toSet.isCompact)
  have hK_abs : Absorbent ℝ K_bar := absorbent_nhds_zero hK_nhds
  have hK_orth_bdd : Bornology.IsBounded (K_bar ∩ (W_linᗮ : Set _)) := by
    have hproj_cont : Continuous fun x : EuclideanSpace ℝ R ↦ W_linᗮ.starProjection x :=
      W_linᗮ.starProjection.continuous
    refine ((IsCompact.convexHull (𝕜 := ℝ) (E := EuclideanSpace ℝ R)
      P_sym.finite_toSet.isCompact).image hproj_cont).isBounded.subset ?_
    rintro x ⟨⟨u, hu, w, hw, rfl⟩, hx_orth⟩
    have heq : u + w = W_linᗮ.starProjection u :=
      (Submodule.starProjection_eq_self_iff.mpr hx_orth).symm.trans
        (by rw [map_add, Submodule.starProjection_orthogonal_apply_eq_zero hw, add_zero])
    exact ⟨u, hu, heq.symm⟩
  have hgauge_zero : ∀ x : EuclideanSpace ℝ R, gauge K_bar x = 0 ↔ x ∈ W_lin := fun x ↦ by
    refine ⟨fun hx0 ↦ ?_, fun hxW ↦ le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (gauge_nonneg x)⟩
    · have hmem_all : ∀ n : ℕ, ((n : ℝ) + 1) • x ∈ K_bar := fun n ↦
        hK_closed.closure_eq ▸ (gauge_le_one_iff_mem_closure hK_conv hK_nhds).mp
          (by rw [gauge_smul_of_nonneg (by positivity), hx0, smul_zero]; exact zero_le_one)
      obtain ⟨B, hB⟩ := hK_orth_bdd.subset_closedBall (0 : EuclideanSpace ℝ R)
      have hnorm0 : ‖W_linᗮ.starProjection x‖ = 0 := by
        by_contra hne; have hpos : 0 < ‖W_linᗮ.starProjection x‖ := (norm_nonneg _).lt_of_ne' hne
        obtain ⟨n, hn⟩ := exists_nat_gt (B / ‖W_linᗮ.starProjection x‖)
        obtain ⟨u, hu, w, hw, heq⟩ := Set.mem_add.mp (hmem_all n)
        have hmem_orth : ((n : ℝ) + 1) • W_linᗮ.starProjection x ∈ K_bar ∩ (W_linᗮ : Set _) :=
          ⟨by rw [Submodule.starProjection_orthogonal_val, smul_sub, sub_eq_add_neg, ← heq,
                add_assoc]
              exact Set.mem_add.mpr ⟨u, hu, _, W_lin.add_mem hw
                (W_lin.neg_mem (W_lin.smul_mem _ (W_lin.starProjection_apply_mem x))), rfl⟩,
            W_linᗮ.smul_mem _ (W_linᗮ.starProjection_apply_mem x)⟩
        have hle := mem_closedBall_zero_iff.mp (hB hmem_orth)
        rw [norm_smul, Real.norm_of_nonneg (by positivity)] at hle
        linarith [(div_lt_iff₀ hpos).mp (lt_trans hn (lt_add_one (n : ℝ)))]
      rw [← W_lin.starProjection_add_starProjection_orthogonal x, norm_eq_zero.mp hnorm0, add_zero]
      exact W_lin.starProjection_apply_mem x
    · rw [zero_add]; exact gauge_le_of_mem hε.le ⟨ε⁻¹ • x, Set.mem_add.mpr
        ⟨0, subset_convexHull ℝ _ h0_P_sym, ε⁻¹ • x, W_lin.smul_mem _ hxW, zero_add _⟩,
        by simp [smul_smul, hε.ne']⟩
  let bW := Module.finBasis ℝ W_lin
  let B_pos : Finset (EuclideanSpace ℝ R) := Finset.univ.image fun j ↦ (bW j : EuclideanSpace ℝ R)
  let B_sym : Finset (EuclideanSpace ℝ R) := B_pos ∪ B_pos.image (-·)
  let gen_lift : Finset (EuclideanSpace ℝ R × ℝ) :=
    P_sym.image (fun x ↦ (x, (1 : ℝ))) ∪ B_sym.image (fun w ↦ (w, (0 : ℝ)))
  let K_lift : PointedCone ℝ (EuclideanSpace ℝ R × ℝ) := PointedCone.hull ℝ (gen_lift : Set _)
  obtain ⟨S_out, hS_out⟩ := Submodule.FG.cone_dualFG (C := K_lift)
    (Submodule.fg_span (gen_lift : Set (EuclideanSpace ℝ R × ℝ)).toFinite)
  have hK_lift_slice : ∀ x : EuclideanSpace ℝ R, (x, (1 : ℝ)) ∈ K_lift ↔ x ∈ K_bar := by
    have hgen_nn : ∀ z ∈ gen_lift, 0 ≤ z.2 := fun z hz ↦ by
      rcases Finset.mem_union.mp hz with hzP | hzB <;>
        [obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp hzP;
         obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp hzB] <;> norm_num
    have hpos_gen : Finset.positiveSliceGenerators gen_lift = P_sym := by
      ext x; rw [Finset.mem_positiveSliceGenerators]
      refine ⟨?_, fun hx ↦ ⟨(x, 1), Finset.mem_union_left _
        (Finset.mem_image_of_mem _ hx), zero_lt_one, by simp⟩⟩
      rintro ⟨z, hz, hp, rfl⟩; rcases Finset.mem_union.mp hz with hzP | hzB
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hzP; simpa using hy
      · obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp hzB; exact absurd hp (lt_irrefl 0)
    have hzero_gen : PointedCone.hull ℝ (Finset.zeroSliceGenerators gen_lift : Set _) =
        PointedCone.ofSubmodule W_lin := by
      have hself_neg : IsSelfNeg (B_sym : Set (EuclideanSpace ℝ R)) := by
        rw [isSelfNeg_iff]; ext w; simp only [Set.mem_neg, Finset.mem_coe, B_sym,
          Finset.mem_union, Finset.mem_image]
        exact ⟨by rintro (hw | ⟨u, hu, heq⟩)
                  · exact Or.inr ⟨-w, by simpa, by simp⟩
                  · exact Or.inl (by rwa [show w = u from neg_inj.mp heq.symm]),
               by rintro (hw | ⟨u, hu, rfl⟩)
                  · exact Or.inr ⟨w, hw, rfl⟩
                  · rw [neg_neg]; exact Or.inl hu⟩
      have hz_eq : (Finset.zeroSliceGenerators gen_lift : Set (EuclideanSpace ℝ R)) =
          (B_sym : Set (EuclideanSpace ℝ R)) := by
        ext w; simp only [Finset.mem_coe, Finset.mem_zeroSliceGenerators]; constructor
        · rintro ⟨z, hz, hz0, rfl⟩; rcases Finset.mem_union.mp hz with hzP | hzB
          · obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp hzP; exact absurd hz0 one_ne_zero
          · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hzB; exact hu
        · exact fun hw ↦ ⟨(w, 0), Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw), rfl, rfl⟩
      rw [hz_eq, PointedCone.hull_eq_span_of_neg_eq ℝ hself_neg]
      apply SetLike.ext; intro w; simp only [PointedCone.mem_ofSubmodule_iff]; constructor
      · refine fun hw ↦ (Submodule.span_le (M := EuclideanSpace ℝ R) (p := W_lin)).mpr
          (fun u hu ↦ ?_) hw
        rcases Finset.mem_union.mp hu with huP | huN
        · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp huP; exact (bW j).2
        · obtain ⟨v, hvP, rfl⟩ := Finset.mem_image.mp huN
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hvP; exact W_lin.neg_mem (bW j).2
      · intro hw
        have hrepr : w = ∑ j, bW.repr ⟨w, hw⟩ j • (bW j : EuclideanSpace ℝ R) := by
          simpa only [Submodule.coe_sum, Submodule.coe_smul] using
            (congrArg Subtype.val (bW.sum_repr ⟨w, hw⟩)).symm
        rw [hrepr]; exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
          (Submodule.subset_span (Finset.mem_union_left _
            (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
    have hslice := Finset.setOf_prod_one_mem_hull_eq_convexHull_add gen_lift hgen_nn
    rw [hpos_gen, hzero_gen] at hslice
    intro x; change x ∈ {y | (y, (1 : ℝ)) ∈ PointedCone.hull ℝ (gen_lift : Set _)} ↔ x ∈ K_bar
    rw [hslice]; rfl
  let a_f : (EuclideanSpace ℝ R × ℝ →ₗ[ℝ] ℝ) → ℝ := fun f ↦ f (0, 1)
  let negL : (EuclideanSpace ℝ R × ℝ →ₗ[ℝ] ℝ) → (EuclideanSpace ℝ R →ₗ[ℝ] ℝ) := fun f ↦
    { toFun := fun x ↦ -f (x, 0)
      map_add' := fun x y ↦ by rw [show (x + y, (0 : ℝ)) = (x, 0) + (y, 0) by simp, map_add,
        neg_add]
      map_smul' := fun r x ↦ by rw [show (r • x, (0 : ℝ)) = r • (x, (0 : ℝ)) by simp, map_smul,
        RingHom.id_apply, smul_neg] }
  let c_f : (EuclideanSpace ℝ R × ℝ →ₗ[ℝ] ℝ) → (R → ℝ) := fun f ↦
    ofEuc ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ R)).symm (negL f).toContinuousLinearMap)
  have hf_repr : ∀ (f : EuclideanSpace ℝ R × ℝ →ₗ[ℝ] ℝ) (x : EuclideanSpace ℝ R) (t : ℝ),
      f (x, t) = a_f f * t - (c_f f ⬝ᵥ ofEuc x) := fun f x t ↦ by
    rw [show (x, t) = (x, 0) + t • ((0 : EuclideanSpace ℝ R), (1 : ℝ)) by ext <;> simp,
      map_add, map_smul, smul_eq_mul]
    have hdot : c_f f ⬝ᵥ ofEuc x = -f (x, 0) := by
      rw [← inner_toEuc_eq, toEuc_ofEuc]
      change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ R))
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ R)).symm _) x = -f (x, 0); simp [negL]
    rw [hdot]; dsimp [a_f]; ring
  have hmem_dual : ∀ {x : EuclideanSpace ℝ R}, x ∈ K_bar → (x, (1 : ℝ)) ∈
      PointedCone.dual LinearMap.id (S_out : Set (Module.Dual ℝ (EuclideanSpace ℝ R × ℝ))) :=
    fun {x} hx ↦ hS_out.symm ▸ (hK_lift_slice x).mpr hx
  have ha_nn : ∀ f ∈ S_out, 0 ≤ a_f f := fun f hf ↦ PointedCone.mem_dual.mp (hmem_dual h0_K) hf
  have hc_zero : ∀ f ∈ S_out, a_f f = 0 → c_f f = 0 := fun f hf ha0 ↦ by
    have hboth : ∀ x ∈ K_bar, c_f f ⬝ᵥ ofEuc x = 0 := fun x hx ↦ by
      have h1 := PointedCone.mem_dual.mp (hmem_dual hx) hf
      have h2 := PointedCone.mem_dual.mp (hmem_dual (hK_neg x hx)) hf
      rw [LinearMap.id_apply, hf_repr f x 1, ha0, zero_mul, zero_sub] at h1
      rw [LinearMap.id_apply, hf_repr f (-x) 1, ha0, zero_mul, zero_sub, ofEuc_neg,
        dotProduct_neg, neg_neg] at h2; linarith
    funext j; obtain ⟨r, hr, hr_mem⟩ := (hK_abs (toEuc (Pi.single j (1 : ℝ)))).exists_pos
    have h0 := hboth (r⁻¹ • toEuc (Pi.single j (1 : ℝ))) ((Set.mem_smul_set_iff_inv_smul_mem₀
      hr.ne' _ _).mp ((hr_mem r (le_of_eq (Real.norm_of_nonneg hr.le).symm)) rfl))
    rw [ofEuc_smul, ofEuc_toEuc, dotProduct_smul, smul_eq_mul, dotProduct_single, mul_one,
      mul_eq_zero, inv_eq_zero] at h0; exact h0.resolve_left hr.ne'
  let rowList : List (R → ℝ) := (0 : R → ℝ) ::
    ((S_out.filter (fun f ↦ 0 < a_f f)).toList.map fun f ↦ (a_f f)⁻¹ • c_f f)
  let halfM' : ℕ := rowList.length
  let C' : Matrix (Fin halfM') R ℝ := Matrix.of fun k ↦ rowList.get k
  have hC'_le : ∀ x ∈ K_bar, cvxPWL C' (ofEuc x) ≤ 1 := fun x hx ↦ by
    rw [cvxPWL_def, pi_norm_le_iff_of_nonneg zero_le_one]; intro k; rw [Real.norm_eq_abs, abs_le]
    have hmem_k : ∀ y ∈ K_bar, C' k ⬝ᵥ ofEuc y ≤ 1 := fun y hy ↦ by
      have hk_mem := List.get_mem rowList k
      simp only [rowList, List.mem_cons, List.mem_map, Finset.mem_toList] at hk_mem
      rcases hk_mem with h0 | ⟨f, hf, hfeq⟩
      · change rowList.get k ⬝ᵥ ofEuc y ≤ 1; rw [h0, zero_dotProduct]; exact zero_le_one
      · have hf_ge := PointedCone.mem_dual.mp (hmem_dual hy) (Finset.mem_filter.mp hf).1
        rw [LinearMap.id_apply, hf_repr f y 1, mul_one] at hf_ge
        change rowList.get k ⬝ᵥ ofEuc y ≤ 1; rw [← hfeq, smul_dotProduct, smul_eq_mul]
        exact (inv_mul_le_one₀ (Finset.mem_filter.mp hf).2).mpr (by linarith)
    have hneg := hmem_k (-x) (hK_neg x hx); rw [ofEuc_neg, dotProduct_neg] at hneg
    exact ⟨by change -1 ≤ C' k ⬝ᵥ ofEuc x; linarith, hmem_k x hx⟩
  have hK_of_le : ∀ x : EuclideanSpace ℝ R, cvxPWL C' (ofEuc x) ≤ 1 → x ∈ K_bar := fun x hx ↦ by
    rw [← hK_lift_slice, ← hS_out, PointedCone.mem_dual]; intro f hf
    rw [LinearMap.id_apply, hf_repr f x 1, mul_one]
    rcases eq_or_lt_of_le (ha_nn f hf) with ha0 | ha_pos
    · rw [hc_zero f hf ha0.symm, zero_dotProduct, sub_zero, ← ha0]
    · have hf_mem : (a_f f)⁻¹ • c_f f ∈ rowList := List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨f, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hf, ha_pos⟩), rfl⟩)
      obtain ⟨k, hk⟩ := List.exists_mem_iff_get.mp ⟨_, hf_mem, rfl⟩
      rw [cvxPWL_def, pi_norm_le_iff_of_nonneg zero_le_one] at hx
      have hk_dot : ((a_f f)⁻¹ • c_f f) ⬝ᵥ ofEuc x ≤ 1 := by
        have h1 : C' k ⬝ᵥ ofEuc x ≤ 1 :=
          (abs_le.mp (by simpa [Real.norm_eq_abs, Matrix.mulVec] using hx k)).2
        change rowList.get k ⬝ᵥ ofEuc x ≤ 1 at h1; rwa [← hk] at h1
      rw [smul_dotProduct, smul_eq_mul, inv_mul_le_one₀ ha_pos] at hk_dot; linarith
  have hgauge : ∀ r : R → ℝ, cvxPWL C' r = gauge K_bar (toEuc r) := fun r ↦ by
    have hsm : ∀ (c : ℝ), 0 ≤ c → cvxPWL C' (c • r) = c * cvxPWL C' r := fun c hc ↦ by
      rw [cvxPWL_def, cvxPWL_def, Matrix.mulVec_smul, norm_smul, Real.norm_of_nonneg hc]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) ?_
    · obtain ⟨b, hb0, hb_lt, hb_mem⟩ := exists_lt_of_gauge_lt hK_abs
        (lt_add_of_pos_right (gauge K_bar (toEuc r)) hε)
      have hinv : cvxPWL C' (b⁻¹ • r) ≤ 1 :=
        hC'_le _ ((Set.mem_smul_set_iff_inv_smul_mem₀ hb0.ne' _ _).mp hb_mem)
      rw [hsm _ (inv_pos.mpr hb0).le, inv_mul_le_one₀ hb0] at hinv; exact hinv.trans hb_lt.le
    · by_cases h0 : cvxPWL C' r = 0
      · refine le_of_forall_pos_le_add fun ε hε ↦ ?_; rw [h0, zero_add]
        exact gauge_le_of_mem hε.le ((Set.mem_smul_set_iff_inv_smul_mem₀ hε.ne' _ _).mpr
          (hK_of_le (ε⁻¹ • toEuc r) (by
            simp [ofEuc_smul, ofEuc_toEuc, hsm _ (inv_pos.mpr hε).le, h0])))
      · have hpos : 0 < cvxPWL C' r := (cvxPWL_nonneg C' r).lt_of_ne' h0
        exact gauge_le_of_mem hpos.le ((Set.mem_smul_set_iff_inv_smul_mem₀ hpos.ne' _ _).mpr
          (hK_of_le ((cvxPWL C' r)⁻¹ • toEuc r) (by
            simp [ofEuc_smul, ofEuc_toEuc, hsm _ (inv_pos.mpr hpos).le,
              inv_mul_cancel₀ hpos.ne'])))
  exact ⟨halfM', Nat.succ_pos _, C', hC'_le, hK_of_le, hgauge, hgauge_zero⟩

private lemma clarkeTangentCone_convexHull_dot_le_zero {R : Type*} [Fintype R]
    {G K_bar : Set (EuclideanSpace ℝ R)} (hG : G ⊆ K_bar) (hK : Convex ℝ K_bar)
    {c : R → ℝ} (hc : ∀ y ∈ K_bar, c ⬝ᵥ ofEuc y ≤ 1)
    {x z : EuclideanSpace ℝ R} (hx : c ⬝ᵥ ofEuc x = 1)
    (hz : z ∈ VariationalAnalysis.clarkeTangentCone (convexHull ℝ G) x) :
    c ⬝ᵥ ofEuc z ≤ 0 := by
  rw [← inner_toEuc_eq]; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let norm_c : ℝ := ‖toEuc c‖ + 1; have hnc_pos : 0 < norm_c := by positivity
  obtain ⟨U, hU, V, hV_nhds, hUV⟩ :=
    Filter.eventually_prod_iff.mp (hz.2 (ε / norm_c) (div_pos hε hnc_pos))
  obtain ⟨t, ht_pos, htV⟩ := ((eventually_nhdsWithin_of_forall fun _ h ↦ h :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t).and hV_nhds).exists
  obtain ⟨w, hw_norm, hmem⟩ := hUV (mem_of_mem_nhdsWithin hz.1 hU) htV
  have hle1 : @inner ℝ (EuclideanSpace ℝ R) _ (toEuc c) (x + t • w) ≤ 1 := by
    rw [inner_toEuc_eq]; exact hc _ (convexHull_min hG hK hmem)
  rw [inner_add_right, inner_smul_right, inner_toEuc_eq, hx] at hle1
  have hw0 : @inner ℝ (EuclideanSpace ℝ R) _ (toEuc c) w ≤ 0 :=
    nonpos_of_mul_nonpos_right (by linarith) ht_pos
  have hcs := real_inner_le_norm (toEuc c) (z - w)
  have hbd : ‖toEuc c‖ * ‖z - w‖ ≤ ε := (mul_le_mul (by linarith : ‖toEuc c‖ ≤ norm_c)
    (by rwa [norm_sub_rev] : ‖z - w‖ < ε / norm_c).le (norm_nonneg _) hnc_pos.le).trans_eq
    (mul_div_cancel₀ _ hnc_pos.ne')
  rw [inner_sub_right] at hcs; linarith

private theorem theorem6_core {S P R K : Type*} [Fintype S] [DecidableEq S]
    [Finite P] [Fintype R] [Fintype K]
    {N : ReactionNetwork S R} (hN : N.IsWellPosedNetwork)
    {Part : OrderedConicPartition P R K} {C : Matrix K R ℝ} {Vtilde : (R → ℝ) → ℝ}
    (hCont : IsContinuousPWL Part C Vtilde)
    (hnonneg : ∀ R_rate, IsAdmissibleKinetics N R_rate →
      ∀ x ∈ nonnegOrthant S, 0 ≤ Vtilde (R_rate x))
    (hposDef : ∀ R_rate, IsAdmissibleKinetics N R_rate → ∀ x ∈ nonnegOrthant S,
      Vtilde (R_rate x) = 0 ↔ N.stoichMatrix *ᵥ R_rate x = 0)
    (hnoninc : ∀ R_rate, IsAdmissibleKinetics N R_rate → ∀ x ∈ nonnegOrthant S,
      pwlrDot Part C N R_rate x ≤ 0) :
    ∃ (halfM' : ℕ) (_ : 0 < halfM') (C' : Matrix (Fin halfM') R ℝ),
      IsCvxPWLRLyapunovForFamily N C' := by
  classical
  cases nonempty_fintype P
  have hVcont := ((isContinuousPWL_def Part C Vtilde).mp hCont).1
  have hVcone := ((isContinuousPWL_def Part C Vtilde).mp hCont).2
  obtain ⟨hV_kerH_pos, hV_nn, hV_pd⟩ := continuousPWL_ker_and_level_props hCont hnonneg hposDef
  obtain ⟨μ, hμ_pos, hHμ⟩ := ((isValidPartitionMatrix_def Part.H).mp Part.valid_H).2.2
  have hΓμ : N.stoichMatrix *ᵥ μ = 0 := hV_kerH_pos μ hμ_pos hHμ
  have hAG1 := (N.isWellPosedNetwork_def.mp hN).1
  let W_lin : Submodule ℝ (EuclideanSpace ℝ R) := LinearMap.ker
    (N.stoichMatrix.mulVecLin ∘ₗ (WithLp.linearEquiv 2 ℝ (R → ℝ)).toLinearMap)
  have hmem_W : ∀ x : EuclideanSpace ℝ R, x ∈ W_lin ↔ N.stoichMatrix *ᵥ ofEuc x = 0 :=
    fun _ ↦ Iff.rfl
  have hV_eq_zero : ∀ r : R → ℝ, Vtilde r = 0 ↔ toEuc r ∈ W_lin := fun r ↦ by
    rw [hV_pd r, hmem_W]; rfl
  choose s_q hs_q_le hs_q_sub using fun q : K ⊕ K ↦
    chamber_polyhedron_decomposition Part C hCont hV_nn W_lin hV_eq_zero q
  let P_pts : Finset (EuclideanSpace ℝ R) := insert 0 (Finset.univ.biUnion s_q)
  let P_sym : Finset (EuclideanSpace ℝ R) := P_pts ∪ P_pts.image (-·)
  have h0_P_sym : (0 : EuclideanSpace ℝ R) ∈ P_sym :=
    Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  have hP_sym_neg : ∀ x ∈ P_sym, -x ∈ P_sym := fun x hx ↦ by
    rcases Finset.mem_union.mp hx with hxP | hxN
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hxP)
    · obtain ⟨y, hyP, rfl⟩ := Finset.mem_image.mp hxN; rw [neg_neg]
      exact Finset.mem_union_left _ hyP
  have hV_sym : ∀ r : R → ℝ, Vtilde (-r) = Vtilde r := fun r ↦ by
    obtain ⟨q, hq⟩ := Part.exists_mem_cone r
    have hnr : -r ∈ Part.cone (Sum.swap q) := (Part.cone_swap q).symm ▸ by simpa using hq
    rw [hVcone (Sum.swap q) (-r) hnr, hVcone q r hq, fullCoeff_swap, neg_dotProduct,
      dotProduct_neg, neg_neg]
  have hV0_zero : Vtilde 0 = 0 := by
    obtain ⟨q₀, hq₀⟩ := Part.exists_mem_cone (0 : R → ℝ); rw [hVcone q₀ 0 hq₀, dotProduct_zero]
  let G_euc : Set (EuclideanSpace ℝ R) := toEuc '' {r : R → ℝ | Vtilde r ≤ 1}
  have hP_sym_sub_G : (P_sym : Set (EuclideanSpace ℝ R)) ⊆ G_euc := fun x hx ↦ by
    have hpt : ∀ y ∈ P_pts, Vtilde (ofEuc y) ≤ 1 := fun y hy ↦
      (Finset.mem_insert.mp hy).elim (fun h ↦ h ▸ by change Vtilde 0 ≤ 1; linarith [hV0_zero])
        fun hyU ↦ let ⟨q, _, hyq⟩ := Finset.mem_biUnion.mp hyU; hs_q_le q y hyq
    refine ⟨ofEuc x, (Finset.mem_union.mp hx).elim (hpt x) fun hxN ↦ ?_, toEuc_ofEuc x⟩
    obtain ⟨y, hyP, rfl⟩ := Finset.mem_image.mp hxN
    change Vtilde (ofEuc (-y)) ≤ 1; rw [ofEuc_neg, hV_sym]; exact hpt y hyP
  let K_bar : Set (EuclideanSpace ℝ R) := convexHull ℝ (P_sym : Set _) + (W_lin : Set _)
  have hG_sub_K_bar : G_euc ⊆ K_bar := by
    rintro x ⟨r, hr, rfl⟩; obtain ⟨q, hqc⟩ := Part.exists_mem_cone r
    obtain ⟨u, hu, w, hw, heq⟩ := Set.mem_add.mp (hs_q_sub q ⟨r, ⟨hqc, by
      change fullCoeff C q ⬝ᵥ r ≤ 1; rw [← hVcone q r hqc]; exact hr⟩, rfl⟩)
    exact Set.mem_add.mpr ⟨u, convexHull_mono (fun y hy ↦ Finset.mem_union_left _
      (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q, hy⟩))) hu,
      w, hw, heq⟩
  have hK_bar_conv : Convex ℝ K_bar := (convex_convexHull ℝ _).add W_lin.convex
  have hK_bar_nhds : K_bar ∈ 𝓝 (0 : EuclideanSpace ℝ R) := Filter.mem_of_superset
    ((isOpen_lt (hVcont.comp (PiLp.continuous_ofLp 2 (fun _ : R ↦ ℝ))) continuous_const).mem_nhds
      (show Vtilde (ofEuc (0 : EuclideanSpace ℝ R)) < 1 by
        change Vtilde 0 < 1; linarith [hV0_zero]))
    fun x (hx : Vtilde (ofEuc x) < 1) ↦ hG_sub_K_bar ⟨ofEuc x, hx.le, toEuc_ofEuc x⟩
  obtain ⟨halfM', hhalfM', C', hC'_le, hK_of_le, hgauge, hgauge0⟩ :=
    polyhedron_gauge_matrix_of_sublevel W_lin P_sym h0_P_sym hP_sym_neg hK_bar_nhds
  have hC2' : SatisfiesC2 N C' := (satisfiesC2_def N C').mpr fun r ↦ by
    rw [← norm_eq_zero, ← cvxPWL_def, hgauge r, hgauge0 (toEuc r), hmem_W]; rfl
  obtain ⟨v_pos, hv_pos, hΓv⟩ := N.hasPositiveFluxInKer_def.mp (N.isWellPosedNetwork_def.mp hN).2
  have hCv_pos : C' *ᵥ v_pos = 0 := ((satisfiesC2_def N C').mp hC2' v_pos).mpr hΓv
  have hne_fin : Nonempty (Fin halfM') := ⟨⟨0, hhalfM'⟩⟩
  have htan_ad := lemma3_tan_of_common_pos_ker hAG1 ⟨μ, hμ_pos, hHμ, hΓμ⟩ C
  have hC4 : SatisfiesC4 N Part C := htan_ad.2.mpr fun R_rate hAdm x hx q hq ↦
    (pwlrDot_le_iff_of_exists_mem Part C N R_rate x ⟨q, hq⟩ 0).mp (hnoninc R_rate hAdm x hx) q hq
  have htan_G : ∀ r ∈ posOrthant R, Vtilde r = 1 →
      ∀ D : Matrix R S ℝ, (∀ i j, 0 < N.alpha i j → 0 ≤ D j i) →
        (∀ i j, N.alpha i j = 0 → D j i = 0) →
        toEuc (D *ᵥ (N.stoichMatrix *ᵥ r)) ∈
          VariationalAnalysis.clarkeTangentCone G_euc (toEuc r) := fun r hrp hr1 D hD1 hD2 ↦
    pwlTangentCone_subset_clarkeTangentCone hCont hr1.le
      (htan_ad.1.mp hC4 D hD1 hD2 r fun j ↦ (hrp j).le)
  have hnoninc_all : ∀ R_rate, IsAdmissibleKinetics N R_rate → ∀ x ∈ nonnegOrthant S,
      cvxPwlrDot C' N R_rate x ≤ 0 := by
    intro R_rate hAdm x hx; rw [cvxPwlrDot_le_iff]; intro q hq
    set r := R_rate x; set D := rateJacobian R_rate x
    have hD_nn : ∀ i j, 0 < N.alpha i j → 0 ≤ D j i := fun i j hp ↦
      (hAdm.monotone_reactants x hx i j).1 hp
    have hD_zero : ∀ i j, N.alpha i j = 0 → D j i = 0 := fun i j h0 ↦
      (hAdm.monotone_reactants x hx i j).2 h0
    by_cases hV0 : cvxPWL C' r = 0
    · have hΓr0 : N.stoichMatrix *ᵥ r = 0 :=
        ((satisfiesC2_def N C').mp hC2' r).mp (by rwa [cvxPWL_def, norm_eq_zero] at hV0)
      rw [rateTimeDeriv_def, ReactionNetwork.drift_def]
      change fullCoeff C' q ⬝ᵥ (D *ᵥ (N.stoichMatrix *ᵥ r)) ≤ 0
      rw [hΓr0, Matrix.mulVec_zero, dotProduct_zero]
    · have hV_pos : 0 < cvxPWL C' r := (cvxPWL_nonneg C' r).lt_of_ne' hV0
      let r1 : R → ℝ := (cvxPWL C' r)⁻¹ • r
      have hr1_cvx : cvxPWL C' r1 = 1 := by
        rw [cvxPWL_def, Matrix.mulVec_smul, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hV_pos).le,
          ← cvxPWL_def, inv_mul_cancel₀ hV_pos.ne']
      have hq1 : fullCoeff C' q ⬝ᵥ r1 = 1 := by
        dsimp [r1]; rw [dotProduct_smul, smul_eq_mul, hq, inv_mul_cancel₀ hV_pos.ne']
      obtain ⟨u, hu, w, hw, heq_uw⟩ := Set.mem_add.mp (hK_of_le (toEuc r1) hr1_cvx.le)
      obtain ⟨lam, hlam_nn, hlam_sum, hsum_u⟩ := Finset.mem_convexHull'.mp hu
      have hcw0 : fullCoeff C' q ⬝ᵥ ofEuc w = 0 := by
        have hpos_dir : ∀ w' ∈ W_lin, fullCoeff C' q ⬝ᵥ ofEuc w' ≤ 0 := fun w' hw' ↦ by
          by_contra hgt; push Not at hgt
          obtain ⟨n, hn⟩ := exists_nat_gt (1 / (fullCoeff C' q ⬝ᵥ ofEuc w'))
          have hle1 := (fullCoeff_dotProduct_le_cvxPWL C' q (ofEuc ((n : ℝ) • w'))).trans
            (hC'_le _ (Set.mem_add.mpr ⟨0, subset_convexHull ℝ _ h0_P_sym, (n : ℝ) • w',
              W_lin.smul_mem _ hw', zero_add _⟩))
          rw [ofEuc_smul, dotProduct_smul, smul_eq_mul] at hle1; linarith [(div_lt_iff₀ hgt).mp hn]
        have hneg := hpos_dir (-w) (W_lin.neg_mem hw)
        rw [ofEuc_neg, dotProduct_neg] at hneg; linarith [hpos_dir w hw]
      have hr1_eq : r1 = ofEuc u + ofEuc w := by simpa using congrArg ofEuc heq_uw.symm
      have hcu1 : fullCoeff C' q ⬝ᵥ ofEuc u = 1 := by
        rw [hr1_eq, dotProduct_add, hcw0, add_zero] at hq1; exact hq1
      have hterm_le1 : ∀ p ∈ P_sym, fullCoeff C' q ⬝ᵥ ofEuc p ≤ 1 := fun p hp ↦
        (fullCoeff_dotProduct_le_cvxPWL C' q (ofEuc p)).trans (hC'_le p
          (Set.mem_add.mpr ⟨p, subset_convexHull ℝ _ hp, 0, W_lin.zero_mem, add_zero p⟩))
      have hact_eq1 : ∀ p ∈ P_sym, 0 < lam p → fullCoeff C' q ⬝ᵥ ofEuc p = 1 := by
        intro p hp hlp; by_contra hne
        have hsum_lt := Finset.sum_lt_sum
          (fun y hy ↦ mul_le_mul_of_nonneg_left (hterm_le1 y hy) (hlam_nn y hy))
          ⟨p, hp, mul_lt_mul_of_pos_left ((hterm_le1 p hp).lt_of_ne hne) hlp⟩
        have hsum_eq : ∑ y ∈ P_sym, lam y * (fullCoeff C' q ⬝ᵥ ofEuc y) = 1 := by
          have hu_eq : ofEuc u = ∑ y ∈ P_sym, lam y • ofEuc y := by
            rw [← hsum_u, ofEuc_sum]; exact Finset.sum_congr rfl fun _ _ ↦ rfl
          rw [← hcu1, hu_eq, dotProduct_sum]
          exact Finset.sum_congr rfl fun y _ ↦ by rw [dotProduct_smul, smul_eq_mul, mul_comm]
        rw [← Finset.sum_mul, hlam_sum, one_mul] at hsum_lt; linarith
      let S_act : Finset (EuclideanSpace ℝ R) := P_sym.filter (fun p ↦ 0 < lam p)
      have hlam0 : ∀ p ∈ P_sym.filter (fun p ↦ ¬ 0 < lam p), lam p = 0 := fun p hp ↦
        le_antisymm (not_lt.mp (Finset.mem_filter.mp hp).2) (hlam_nn p (Finset.mem_filter.mp hp).1)
      have hS_act_sum : ∑ p ∈ S_act, lam p = 1 := by
        rw [← hlam_sum, ← Finset.sum_filter_add_sum_filter_not P_sym (fun p ↦ 0 < lam p) lam,
          Finset.sum_eq_zero hlam0, add_zero]
      have hS_act_u : ∑ p ∈ S_act, lam p • p = u := by
        have hzero : ∑ p ∈ P_sym.filter (fun p ↦ ¬ 0 < lam p), lam p • p = 0 :=
          Finset.sum_eq_zero fun p hp ↦ by rw [hlam0 p hp, zero_smul]
        rw [← hsum_u, ← Finset.sum_filter_add_sum_filter_not P_sym (fun p ↦ 0 < lam p)
          (fun p ↦ lam p • p), hzero, add_zero]
      have hshift_exists : ∀ p ∈ S_act, ∃ r_p : R → ℝ, r_p ∈ posOrthant R ∧ Vtilde r_p = 1 ∧
          N.stoichMatrix *ᵥ r_p = N.stoichMatrix *ᵥ ofEuc p ∧ fullCoeff C' q ⬝ᵥ r_p = 1 := by
        intro p hp; obtain ⟨hp_sym, hp_pos⟩ := Finset.mem_filter.mp hp
        have hVp_eq1 : Vtilde (ofEuc p) = 1 := by
          by_contra hne; obtain ⟨r₀, hr₀, hr₀_eq⟩ := hP_sym_sub_G hp_sym
          have hp_le : Vtilde (ofEuc p) ≤ 1 := by rwa [← hr₀_eq]
          by_cases hVp0 : Vtilde (ofEuc p) = 0
          · have hC0 := ((satisfiesC2_def N C').mp hC2' (ofEuc p)).mpr
              ((hmem_W p).mp ((hV_eq_zero _).mp hVp0))
            have hcp0 : fullCoeff C' q ⬝ᵥ ofEuc p = 0 := by
              cases q with
              | inl k => exact congrFun hC0 k
              | inr k => rw [fullCoeff_inr, neg_dotProduct, neg_eq_zero]; exact congrFun hC0 k
            linarith [hact_eq1 p hp_sym hp_pos]
          · have hVp_pos : 0 < Vtilde (ofEuc p) := (hV_nn (ofEuc p)).lt_of_ne' hVp0
            have hV_sc : Vtilde ((Vtilde (ofEuc p))⁻¹ • ofEuc p) = 1 := by
              rw [isContinuousPWL_smul_nonneg hCont (inv_pos.mpr hVp_pos).le,
                inv_mul_cancel₀ hVp_pos.ne']
            have hle1 := (fullCoeff_dotProduct_le_cvxPWL C' q _).trans
              (hC'_le _ (hG_sub_K_bar ⟨(Vtilde (ofEuc p))⁻¹ • ofEuc p, hV_sc.le, rfl⟩))
            rw [ofEuc_toEuc, dotProduct_smul, smul_eq_mul, hact_eq1 p hp_sym hp_pos, mul_one]
              at hle1; linarith [(one_lt_inv₀ hVp_pos).mpr (hp_le.lt_of_ne hne)]
        obtain ⟨t, _, htp⟩ := shift_mem_posOrthant'' (ofEuc p) hμ_pos
        have hV_shift : Vtilde (ofEuc p + t • μ) = 1 := by
          obtain ⟨q₀, hq₀⟩ := Part.exists_mem_cone (ofEuc p)
          have hcone_sh : ofEuc p + t • μ ∈ Part.cone q₀ := Part.mem_cone_iff.mpr fun i ↦ by
            rw [Matrix.mulVec_add, Matrix.mulVec_smul, hHμ, smul_zero, add_zero]
            exact Part.mem_cone_iff.mp hq₀ i
          have hcq_μ : fullCoeff C q₀ ⬝ᵥ μ = 0 := by
            have h1 := hVcone q₀ μ (Part.mem_cone_iff.mpr fun i ↦ by simp [hHμ])
            have h2 := hVcone (Sum.swap q₀) μ (Part.mem_cone_iff.mpr fun i ↦ by simp [hHμ])
            rw [fullCoeff_swap, neg_dotProduct] at h2
            have : Vtilde μ = 0 := (hV_pd μ).mpr hΓμ; linarith
          rw [hVcone q₀ _ hcone_sh, dotProduct_add, dotProduct_smul, hcq_μ, smul_zero, add_zero,
            ← hVcone q₀ _ hq₀, hVp_eq1]
        have hcq'_μ : fullCoeff C' q ⬝ᵥ μ = 0 := by
          have hCμ := ((satisfiesC2_def N C').mp hC2' μ).mpr hΓμ
          cases q with
          | inl k => exact congrFun hCμ k
          | inr k => rw [fullCoeff_inr, neg_dotProduct, neg_eq_zero]; exact congrFun hCμ k
        exact ⟨ofEuc p + t • μ, htp, hV_shift,
          by rw [Matrix.mulVec_add, Matrix.mulVec_smul, hΓμ, smul_zero, add_zero],
          by rw [dotProduct_add, dotProduct_smul, hcq'_μ, smul_zero, add_zero,
            hact_eq1 p hp_sym hp_pos]⟩
      choose r_shift hr_shift_pos hr_shift_V hr_shift_Γ hr_shift_cq using
        fun p : S_act ↦ hshift_exists p.1 p.2
      have hsum_lam_act : ∑ p : S_act, lam p.1 = 1 :=
        (Finset.sum_coe_sort S_act lam).trans hS_act_sum
      have htan_comb := lemma4_cone_addition_finset (G := G_euc) (Finset.univ : Finset S_act)
        (r := fun p ↦ toEuc (r_shift p))
        (z := fun p ↦ toEuc (D *ᵥ (N.stoichMatrix *ᵥ r_shift p))) (w := fun p ↦ lam p.1)
        (fun p _ ↦ ⟨r_shift p, (hr_shift_V p).le, rfl⟩)
        (fun p _ ↦ htan_G _ (hr_shift_pos p) (hr_shift_V p) D hD_nn hD_zero)
        (fun p _ ↦ hlam_nn p.1 (Finset.mem_filter.mp p.2).1) hsum_lam_act
      have hΓ_r1 : N.stoichMatrix *ᵥ r1 =
          ∑ p : S_act, lam p.1 • (N.stoichMatrix *ᵥ r_shift p) := by
        have hr1_eq_sum : r1 = (∑ p : S_act, lam p.1 • ofEuc p.1) + ofEuc w := by
          rw [hr1_eq, ← hS_act_u, ofEuc_sum,
            ← Finset.sum_coe_sort S_act fun p ↦ ofEuc (lam p • p)]; rfl
        rw [hr1_eq_sum, Matrix.mulVec_add, (hmem_W w).mp hw, add_zero, Matrix.mulVec_sum]
        exact Finset.sum_congr rfl fun p _ ↦ by rw [Matrix.mulVec_smul, hr_shift_Γ p]
      have hz_eq : ∑ p : S_act, lam p.1 • toEuc (D *ᵥ (N.stoichMatrix *ᵥ r_shift p)) =
          toEuc (D *ᵥ (N.stoichMatrix *ᵥ r1)) := by
        rw [hΓ_r1, Matrix.mulVec_sum, toEuc_sum]
        exact Finset.sum_congr rfl fun p _ ↦ by rw [Matrix.mulVec_smul, toEuc_smul]
      have hxStar_dot :
          fullCoeff C' q ⬝ᵥ ofEuc (∑ p : S_act, lam p.1 • toEuc (r_shift p)) = 1 := by
        rw [ofEuc_sum, dotProduct_sum]
        exact (Finset.sum_congr rfl fun p _ ↦ by
          rw [ofEuc_smul, ofEuc_toEuc, dotProduct_smul, smul_eq_mul, hr_shift_cq p, mul_one]).trans
          hsum_lam_act
      have hdot_le0 : fullCoeff C' q ⬝ᵥ (D *ᵥ (N.stoichMatrix *ᵥ r1)) ≤ 0 := by
        have hle := clarkeTangentCone_convexHull_dot_le_zero hG_sub_K_bar hK_bar_conv
          (fun y hy ↦ (fullCoeff_dotProduct_le_cvxPWL C' q (ofEuc y)).trans (hC'_le y hy))
          hxStar_dot htan_comb
        rw [hz_eq, ofEuc_toEuc] at hle; exact hle
      rw [rateTimeDeriv_def, ReactionNetwork.drift_def]
      change fullCoeff C' q ⬝ᵥ (D *ᵥ (N.stoichMatrix *ᵥ r)) ≤ 0
      rw [show r = cvxPWL C' r • r1 by
          dsimp [r1]; rw [smul_smul, mul_inv_cancel₀ hV_pos.ne', one_smul],
        Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos hV_pos.le hdot_le0
  refine ⟨halfM', hhalfM', C', (isCvxPWLRLyapunovForFamily_def N C').mpr
    ⟨hne_fin, ⟨v_pos, hv_pos, hCv_pos⟩, fun R_rate hAdm ↦
      ⟨hne_fin, ⟨v_pos, hv_pos, hCv_pos⟩, fun x _ ↦ ?_, hnoninc_all R_rate hAdm⟩⟩⟩
  rw [cvxPWL_def, norm_eq_zero]; exact (satisfiesC2_def N C').mp hC2' (R_rate x)

/-- **Theorem 6 (Unrestricted-Partition Convexification, Remark L476)**: under **AG1--AG2**,
even without assuming $\ker H = \ker \Gamma$ on the partition matrix $H$, the existence of a
continuous PWLR Lyapunov function $\tilde{V}$ for the CRN family $\mathscr{N}_\Gamma$ implies the
existence of a convex PWLR Lyapunov function $V'(x) = \|C' R(x)\|_\infty$ for $\mathscr{N}_\Gamma$.
-/
theorem theorem6_cont_vs_cvx_of_unrestricted_partition {S P R K : Type*} [Fintype S] [DecidableEq S]
    [Finite P] [Fintype R] [Fintype K]
    {N : ReactionNetwork S R} (hN : N.IsWellPosedNetwork)
    {Part : OrderedConicPartition P R K} {C : Matrix K R ℝ} {Vtilde : (R → ℝ) → ℝ}
    (hCont : IsContinuousPWL Part C Vtilde)
    (hnonneg : ∀ R_rate, IsAdmissibleKinetics N R_rate →
      ∀ x ∈ nonnegOrthant S, 0 ≤ Vtilde (R_rate x))
    (hposDef : ∀ R_rate, IsAdmissibleKinetics N R_rate → ∀ x ∈ nonnegOrthant S,
      Vtilde (R_rate x) = 0 ↔ N.stoichMatrix *ᵥ R_rate x = 0)
    (hnoninc : ∀ R_rate, IsAdmissibleKinetics N R_rate → ∀ x ∈ nonnegOrthant S,
      pwlrDot Part C N R_rate x ≤ 0) :
    ∃ (halfM' : ℕ) (_ : 0 < halfM') (C' : Matrix (Fin halfM') R ℝ),
      IsCvxPWLRLyapunovForFamily N C' :=
  theorem6_core hN hCont hnonneg hposDef hnoninc

/-- **Theorem 6 (`cont.vs.cvx`, L474--475)**: under **AG1--AG2**, if there exists a continuous
PWLR Lyapunov function for $\mathscr{N}_\Gamma$ (`InPWLRClass N`), then there exists a convex PWLR
Lyapunov function $V'(x) = \|C' R(x)\|_\infty$ for $\mathscr{N}_\Gamma$. -/
theorem theorem6_cont_vs_cvx {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R]
    {N : ReactionNetwork S R} (hN : N.IsWellPosedNetwork) (hIn : InPWLRClass N) :
    ∃ (halfM' : ℕ) (_ : 0 < halfM') (C' : Matrix (Fin halfM') R ℝ),
      IsCvxPWLRLyapunovForFamily N C' := by
  obtain ⟨p, halfM, Part, C, Vtilde, hLyap⟩ := (inPWLRClass_def N).mp hIn
  obtain ⟨-, hCont, hFam⟩ := (isPWLRLyapunovForFamily_def N Part C Vtilde).mp hLyap
  exact theorem6_core hN hCont (fun R_rate hR ↦ (hFam R_rate hR).nonneg)
    (fun R_rate hR ↦ (hFam R_rate hR).posDef) (fun R_rate hR ↦ (hFam R_rate hR).nonincreasing)

end Papers.arxiv_1407_0662
