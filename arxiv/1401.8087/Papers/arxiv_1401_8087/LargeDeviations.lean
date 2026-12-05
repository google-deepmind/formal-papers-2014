module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joris Bierkens,
   "Non-reversible Metropolis-Hastings", arXiv:1401.8087 (arXiv:1401.8087v3),
   https://arxiv.org/abs/1401.8087 (Stat. Comput. 26, 1213-1228, 2016,
   DOI: 10.1007/s11222-015-9598-x). Original paper copyright (c) 2014 Joris Bierkens,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_1401_8087.AsymptoticVariance

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Large Deviations Rate Function and Vorticity Comparison for Finite Continuous-Time Chains

This module formalizes Section 3.2 of Joris Bierkens, *Non-reversible Metropolis–Hastings*
(`arXiv:1401.8087v3`), under standard Lean axioms:

1. **Generator transformation**: `ctmcGenerator` ($G = \lambda(P - I)$), `IsGeneratorInvariant`,
   `IsGeneratorDetailedBalance`, and `IsIrreducibleGenerator`.
2. **Rate function $I_G(\mu)$**: `posOrthant`, `dvTrialFunctional`, `dvRateFunction`, `sSup`
   guard `bddAbove_dvTrialFunctional_image`, nonnegativity, convexity on $\mathcal{P}(S)$, `Fin 3`
   non-strict-convexity witness, and $I_G(\mu) = 0 \iff \mu = \pi$.
3. **Vorticity comparison**: `uStar`, reversible Dirichlet identity, derivative $\Gamma u^\star$,
   global bound $I_G(\mu) \ge I_K(\mu)$, strict bound $I_G(\mu) > I_K(\mu)$ when
   $\Gamma u^\star \neq 0$ on $\mathrm{supp}(\mu)$, and `Fin 3` boundary/interior witnesses.

## Main declarations

* Section 3.2 and Proposition 3.2 (`arXiv:1401.8087v3`):
  `Papers.«arxiv-1401.8087».ctmcGenerator`, `Papers.«arxiv-1401.8087».dvRateFunction`,
  `Papers.«arxiv-1401.8087».dvRateFunction_nonneg`,
  `Papers.«arxiv-1401.8087».convexOn_isProbDist_dvRateFunction`,
  `Papers.«arxiv-1401.8087».dvRateFunction_eq_zero_iff_eq`,
  `Papers.«arxiv-1401.8087».hasDerivAt_dvTrialFunctional_uStar`,
  `Papers.«arxiv-1401.8087».dvRateFunction_ge_of_vorticity_decomp`,
  `Papers.«arxiv-1401.8087».dvRateFunction_gt_of_restricted_vorticity_ne_zero`.

## Formalization Notes

* In Section 3.2 (`arXiv:1401.8087v3`), $I_G$ is convex on $\mathcal{P}(S)$ but not strictly
  convex on boundary segments (`not_strictConvexOn_isProbDist_finThreeCyclicGenerator`); in
  Proposition 3.2, $\Gamma u^\star \neq 0$ fails on boundary measures when $\Gamma u^\star = 0$
  on $\mathrm{supp}(\mu)$ (`exists_boundary_counterexample_vorticity_strict`), whereas
  $(\Gamma u^\star)(x) \neq 0$ for some $\mu(x) > 0$ suffices
  (`dvRateFunction_gt_of_restricted_vorticity_ne_zero`).
-/

public section

namespace Papers.arxiv_1401_8087

open Filter Finset ProbabilityTheory
open scoped BigOperators Matrix Topology

/-! ### 1. Continuous-time generator transformation, invariance, and irreducibility -/

section ContinuousTimeGenerator
variable {S : Type*} [Fintype S]
/-- Continuous-time Markov generator associated with matrix $P$ and waiting rate $\lambda$. -/
noncomputable def ctmcGenerator [DecidableEq S] (lam : ℝ) (P : Matrix S S ℝ) : Matrix S S ℝ :=
  Matrix.of fun x y ↦ if x = y then -lam * ∑ z ∈ univ.erase x, P x z else lam * P x y
lemma ctmcGenerator_def [DecidableEq S] (lam : ℝ) (P : Matrix S S ℝ) : ctmcGenerator lam P =
    Matrix.of fun x y ↦ if x = y then -lam * ∑ z ∈ univ.erase x, P x z else lam * P x y := by rfl
@[simp, grind =] lemma ctmcGenerator_diag [DecidableEq S] (lam : ℝ) (P : Matrix S S ℝ) (x : S) :
    ctmcGenerator lam P x x = -lam * ∑ z ∈ univ.erase x, P x z := by simp [ctmcGenerator_def]
@[simp, grind =] lemma ctmcGenerator_of_ne [DecidableEq S] (lam : ℝ) (P : Matrix S S ℝ) {x y : S}
    (hxy : x ≠ y) : ctmcGenerator lam P x y = lam * P x y := by simp [ctmcGenerator_def, hxy]
/-- Every row of `ctmcGenerator lam P` sums to zero. -/
lemma ctmcGenerator_row_sum [DecidableEq S] (lam : ℝ) (P : Matrix S S ℝ) (x : S) :
    ∑ y, ctmcGenerator lam P x y = 0 := by
  rw [← add_sum_erase _ _ (mem_univ x), ctmcGenerator_diag,
    sum_congr rfl fun y hy ↦ ctmcGenerator_of_ne lam P (ne_of_mem_erase hy).symm, ← mul_sum]; ring
/-- When $P$ is row-stochastic, `ctmcGenerator lam P` equals $\lambda (P - I)$. -/
theorem ctmcGenerator_eq_smul_sub_one [DecidableEq S] {lam : ℝ} {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) : ctmcGenerator lam P = lam • (P - 1) := by
  ext x y; by_cases hxy : x = y
  · subst hxy; have hrow : P x x + ∑ z ∈ univ.erase x, P x z = 1 := by
      rw [add_sum_erase _ _ (mem_univ x)]; exact hP.row_sum x
    simp only [ctmcGenerator_diag, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq,
      smul_eq_mul]; linear_combination -lam * hrow
  · simp [hxy]
/-- `ctmcGenerator lam P` is a Markov generator when $\lambda \ge 0$ and $P$ is Metzler. -/
theorem isMarkovGenerator_ctmcGenerator [DecidableEq S] {lam : ℝ} {P : Matrix S S ℝ}
    (hlam : 0 ≤ lam) (hP : ∀ x y, x ≠ y → 0 ≤ P x y) : (ctmcGenerator lam P).IsMarkovGenerator :=
  Matrix.isMarkovGenerator_iff.mpr ⟨Matrix.isMetzler_iff.mpr fun x y hxy ↦ by
    rw [ctmcGenerator_of_ne lam P hxy]; exact mul_nonneg hlam (hP x y hxy),
    ctmcGenerator_row_sum lam P⟩
/-- Stationarity (invariance) $\pi^\top G = 0$ of $\pi$ for a continuous-time generator $G$. -/
def IsGeneratorInvariant (G : Matrix S S ℝ) (π : S → ℝ) : Prop := π ᵥ* G = 0
lemma isGeneratorInvariant_def (G : Matrix S S ℝ) (π : S → ℝ) :
    IsGeneratorInvariant G π ↔ π ᵥ* G = 0 := Iff.rfl
@[simp, grind =] lemma isGeneratorInvariant_iff {G : Matrix S S ℝ} {π : S → ℝ} :
    IsGeneratorInvariant G π ↔ π ᵥ* G = 0 := Iff.rfl
/-- Coordinate characterization of generator invariance: $\sum_x \pi(x) G(x, y) = 0$ for all $y$.
-/
lemma isGeneratorInvariant_iff_forall {G : Matrix S S ℝ} {π : S → ℝ} :
    IsGeneratorInvariant G π ↔ ∀ y, ∑ x, π x * G x y = 0 :=
  ⟨fun h y ↦ by simpa [Matrix.vecMul, dotProduct] using congrFun h y,
    fun h ↦ funext fun y ↦ by simpa [Matrix.vecMul, dotProduct] using h y⟩
/-- For stochastic $P$ and $\lambda \neq 0$, generator invariance matches stationarity for $P$. -/
theorem isGeneratorInvariant_ctmcGenerator_iff [DecidableEq S] {lam : ℝ} {P : Matrix S S ℝ}
    {π : S → ℝ} (hP : IsStochasticMatrix P) (hlam : lam ≠ 0) :
    IsGeneratorInvariant (ctmcGenerator lam P) π ↔ IsStationaryMeasure P π := by
  rw [isGeneratorInvariant_iff, ctmcGenerator_eq_smul_sub_one hP, Matrix.vecMul_smul,
    Matrix.vecMul_sub, Matrix.vecMul_one, smul_eq_zero, or_iff_right hlam, sub_eq_zero,
    isStationaryMeasure_iff]
/-- Off-diagonal detailed balance $\pi(x) G(x, y) = \pi(y) G(y, x)$ ($x \neq y$). -/
def IsGeneratorDetailedBalance {α : Type*} (G : Matrix α α ℝ) (π : α → ℝ) : Prop :=
  ∀ x y, x ≠ y → π x * G x y = π y * G y x
lemma isGeneratorDetailedBalance_def {α : Type*} (G : Matrix α α ℝ) (π : α → ℝ) :
    IsGeneratorDetailedBalance G π ↔ ∀ x y, x ≠ y → π x * G x y = π y * G y x := Iff.rfl
@[simp, grind =] lemma isGeneratorDetailedBalance_iff {α : Type*} {G : Matrix α α ℝ} {π : α → ℝ} :
    IsGeneratorDetailedBalance G π ↔ ∀ x y, x ≠ y → π x * G x y = π y * G y x := Iff.rfl
/-- All-pairs form of generator detailed balance. -/
lemma isGeneratorDetailedBalance_iff_forall {α : Type*} {G : Matrix α α ℝ} {π : α → ℝ} :
    IsGeneratorDetailedBalance G π ↔ ∀ x y, π x * G x y = π y * G y x := by
  classical exact ⟨fun h x y ↦ if hxy : x = y then hxy ▸ rfl else h x y hxy, fun h x y _ ↦ h x y⟩
/-- Detailed balance together with zero row sums implies generator invariance. -/
theorem IsGeneratorDetailedBalance.isGeneratorInvariant {G : Matrix S S ℝ} {π : S → ℝ}
    (hdb : IsGeneratorDetailedBalance G π) (hrow : ∀ x, ∑ y, G x y = 0) :
    IsGeneratorInvariant G π := isGeneratorInvariant_iff_forall.mpr fun y ↦ by
  rw [sum_congr rfl fun x _ ↦ isGeneratorDetailedBalance_iff_forall.mp hdb x y, ← mul_sum,
    hrow y, mul_zero]
/-- For $\lambda \neq 0$, generator detailed balance matches reversibility of $P$. -/
theorem isGeneratorDetailedBalance_ctmcGenerator_iff [DecidableEq S] {lam : ℝ} {P : Matrix S S ℝ}
    {π : S → ℝ} (hlam : lam ≠ 0) :
    IsGeneratorDetailedBalance (ctmcGenerator lam P) π ↔ IsReversibleMeasure P π := by
  rw [isGeneratorDetailedBalance_iff, isReversibleMeasure_iff]
  refine ⟨fun h x y ↦ if hxy : x = y then hxy ▸ rfl else ?_, fun h x y hxy ↦ ?_⟩
  · have h1 := h x y hxy
    rw [ctmcGenerator_of_ne lam P hxy, ctmcGenerator_of_ne lam P (Ne.symm hxy)] at h1
    exact mul_left_cancel₀ hlam (by linarith)
  · rw [ctmcGenerator_of_ne lam P hxy, ctmcGenerator_of_ne lam P (Ne.symm hxy)]
    linear_combination lam * h x y
/-- A Markov generator $G$ is irreducible if all states communicate via positive jump chains. -/
def IsIrreducibleGenerator (G : Matrix S S ℝ) : Prop :=
  G.IsMarkovGenerator ∧ ∀ x y, Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ 0 < G a b) x y
lemma isIrreducibleGenerator_def (G : Matrix S S ℝ) : IsIrreducibleGenerator G ↔
    G.IsMarkovGenerator ∧ ∀ x y, Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ 0 < G a b) x y :=
  Iff.rfl
@[simp, grind =] lemma isIrreducibleGenerator_iff {G : Matrix S S ℝ} : IsIrreducibleGenerator G ↔
    G.IsMarkovGenerator ∧ ∀ x y, Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ 0 < G a b) x y :=
  Iff.rfl
private lemma reflTransGen_imp {α : Type*} {r p : α → α → Prop} (h : ∀ a b, r a b → p a b)
    {x y : α} (hr : Relation.ReflTransGen r x y) : Relation.ReflTransGen p x y := by
  induction hr with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.tail (h _ _ hbc)
private lemma reflTransGen_offDiag_of_pow_pos [DecidableEq S] {A : Matrix S S ℝ}
    (hA : ∀ i j, 0 ≤ A i j) : ∀ (m : ℕ) (x y : S), 0 < (A ^ m) x y →
      Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ 0 < A a b) x y
  | 0, x, y, hm => if hxy : x = y then hxy ▸ .refl else by simp [hxy] at hm
  | m + 1, x, y, hm => by
    rw [pow_succ, Matrix.mul_apply] at hm
    obtain ⟨z, _, hz⟩ := (sum_pos_iff_of_nonneg fun z _ ↦
      mul_nonneg (Matrix.pow_apply_nonneg hA m x z) (hA z y)).mp hm
    have ih := reflTransGen_offDiag_of_pow_pos hA m x z (pos_of_mul_pos_left hz (hA z y))
    exact if hzy : z = y then hzy ▸ ih
      else ih.tail ⟨hzy, pos_of_mul_pos_right hz (Matrix.pow_apply_nonneg hA m x z)⟩
private lemma hasAccess_of_reflTransGen_ne [DecidableEq S] {A : Matrix S S ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {x y : S}
    (h : Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ 0 < A a b) x y) (hne : x ≠ y) :
    Matrix.HasAccess A x y := by
  induction h with
  | refl => exact False.elim (hne rfl)
  | @tail b c _ hbc ih => exact if hxb : x = b then hxb ▸ Matrix.hasAccess_of_pos hbc.2
      else Matrix.HasAccess.trans hA (ih hxb) (Matrix.hasAccess_of_pos hbc.2)
/-- For row-stochastic $P$ and $\lambda > 0$, `ctmcGenerator lam P` is an irreducible Markov
generator if and only if $P$ is irreducible. -/
theorem isIrreducibleGenerator_ctmcGenerator_iff [DecidableEq S] {lam : ℝ} {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (hlam : 0 < lam) :
    IsIrreducibleGenerator (ctmcGenerator lam P) ↔ P.IsIrreducible := by
  rw [isIrreducibleGenerator_iff, and_iff_right
    (isMarkovGenerator_ctmcGenerator hlam.le fun x y _ ↦ hP.nonneg x y),
    Matrix.isIrreducible_iff_forall_hasAccess hP.nonneg]
  refine ⟨fun hconn x y ↦ ?_, fun hacc x y ↦ ?_⟩
  · have hPconn : ∀ a b, Relation.ReflTransGen (fun u v ↦ u ≠ v ∧ 0 < P u v) a b :=
      fun a b ↦ reflTransGen_imp (fun u v huv ↦ ⟨huv.1, pos_of_mul_pos_right
        (by simpa [ctmcGenerator_of_ne lam P huv.1] using huv.2) hlam.le⟩) (hconn a b)
    by_cases hxy : x = y
    · subst hxy; by_cases hnt : Nontrivial S
      · obtain ⟨z, hxz⟩ := exists_ne x
        exact Matrix.HasAccess.trans hP.nonneg
          (hasAccess_of_reflTransGen_ne hP.nonneg (hPconn x z) (Ne.symm hxz))
          (hasAccess_of_reflTransGen_ne hP.nonneg (hPconn z x) hxz)
      · rw [not_nontrivial_iff_subsingleton] at hnt; have hsum := hP.row_sum x
        have huniv : (univ : Finset S) = {x} := by ext z; simp [Subsingleton.elim z x]
        rw [huniv, sum_singleton] at hsum; exact Matrix.hasAccess_of_pos (by linarith)
    · exact hasAccess_of_reflTransGen_ne hP.nonneg (hPconn x y) hxy
  · obtain ⟨m, _, hm⟩ := hacc x y
    exact reflTransGen_imp (fun a b hab ↦
      ⟨hab.1, by rw [ctmcGenerator_of_ne lam P hab.1]; exact mul_pos hlam hab.2⟩)
      (reflTransGen_offDiag_of_pow_pos hP.nonneg m x y hm)
/-- For any Markov generator $G$ and clock rate $\Lambda > 0$ dominating all departure rates,
`IsIrreducibleGenerator G` is equivalent to irreducibility of $I + \Lambda^{-1} G$. -/
theorem isIrreducibleGenerator_iff_isIrreducible_uniformizedChain [DecidableEq S]
    {G : Matrix S S ℝ} (hG : G.IsMarkovGenerator) {Λ : ℝ} (hΛ : 0 < Λ)
    (hbound : ∀ i, Matrix.departureRate G i < Λ) :
    IsIrreducibleGenerator G ↔ (Matrix.uniformizedChain G Λ).IsIrreducible := by
  have hst := Matrix.isStochasticMatrix_uniformizedChain hG hΛ fun i ↦ (hbound i).le
  have hrec : ctmcGenerator Λ (Matrix.uniformizedChain G Λ) = G := by
    rw [ctmcGenerator_eq_smul_sub_one hst]; ext x y; by_cases hxy : x = y
    · subst hxy; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq,
        smul_eq_mul, Matrix.uniformizedChain_diag]; field_simp [hΛ.ne']; ring
    · simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_ne hxy, sub_zero,
        smul_eq_mul, Matrix.uniformizedChain_of_ne G Λ hxy]; field_simp [hΛ.ne']
  conv_lhs => rw [← hrec]
  exact isIrreducibleGenerator_ctmcGenerator_iff hst hΛ
private lemma exists_irreducible_uniformized [DecidableEq S] [Nonempty S] {G : Matrix S S ℝ}
    (hirr : IsIrreducibleGenerator G) : ∃ Λ : ℝ, Λ ≠ 0 ∧
      IsStochasticMatrix (Matrix.uniformizedChain G Λ) ∧
      (Matrix.uniformizedChain G Λ).IsIrreducible := by
  obtain ⟨x₀⟩ := ‹Nonempty S›; let Λ : ℝ := 1 + ∑ i, Matrix.departureRate G i
  have hnn := Matrix.departureRate_nonneg hirr.1.isMetzler
  have hbd : ∀ i, Matrix.departureRate G i < Λ := fun i ↦ by
    linarith [single_le_sum (fun j _ ↦ hnn j) (mem_univ i)]
  have hΛ : 0 < Λ := lt_of_le_of_lt (hnn x₀) (hbd x₀)
  exact ⟨Λ, hΛ.ne', Matrix.isStochasticMatrix_uniformizedChain hirr.1 hΛ fun i ↦ (hbd i).le,
    (isIrreducibleGenerator_iff_isIrreducible_uniformizedChain hirr.1 hΛ hbd).mp hirr⟩
/-- Every invariant probability distribution of an irreducible Markov generator is strictly
positive everywhere. -/
theorem pos_of_isGeneratorInvariant_of_isIrreducibleGenerator {G : Matrix S S ℝ} {π : S → ℝ}
    (hirr : IsIrreducibleGenerator G) (hπ : IsProbDist π) (hinv : IsGeneratorInvariant G π)
    (x : S) : 0 < π x := by
  classical
  have : Nonempty S := ⟨x⟩; obtain ⟨Λ, hΛ, hst, hirr_u⟩ := exists_irreducible_uniformized hirr
  exact pos_of_isStationaryMeasure_of_isIrreducible hst hirr_u hπ
    ((Matrix.isStationaryMeasure_uniformizedChain_iff G hΛ π).mpr hinv) x
/-- Uniqueness of the invariant probability distribution for an irreducible Markov generator. -/
theorem eq_of_isGeneratorInvariant_of_isIrreducibleGenerator {G : Matrix S S ℝ} {π₁ π₂ : S → ℝ}
    (hirr : IsIrreducibleGenerator G) (hπ₁ : IsProbDist π₁) (hinv₁ : IsGeneratorInvariant G π₁)
    (hπ₂ : IsProbDist π₂) (hinv₂ : IsGeneratorInvariant G π₂) : π₁ = π₂ := by
  classical
  have : Nonempty S := hπ₁.nonempty
  obtain ⟨Λ, hΛ, hst, hirr_u⟩ := exists_irreducible_uniformized hirr
  exact eq_of_isStationaryMeasure_of_isIrreducible hst hirr_u hπ₁
    ((Matrix.isStationaryMeasure_uniformizedChain_iff G hΛ π₁).mpr hinv₁) hπ₂
    ((Matrix.isStationaryMeasure_uniformizedChain_iff G hΛ π₂).mpr hinv₂)
end ContinuousTimeGenerator

/-! ### 2. Donsker–Varadhan rate function and structural properties -/

section DonskerVaradhan
/-- Strictly positive orthant $\{u : S \to \mathbb{R} \mid \forall x,\, u(x) > 0\}$. -/
def posOrthant (S : Type*) : Set (S → ℝ) := {u | ∀ x, 0 < u x}
lemma posOrthant_def (S : Type*) : posOrthant S = {u | ∀ x, 0 < u x} := by rfl
@[simp, grind =] lemma mem_posOrthant_iff {S : Type*} {u : S → ℝ} :
    u ∈ posOrthant S ↔ ∀ x, 0 < u x := Iff.rfl
variable {S : Type*} [Fintype S]
/-- Trial functional $\Phi_G(\mu, u) = -\sum_{x \in S} \mu(x)\frac{(G u)(x)}{u(x)}$. -/
noncomputable def dvTrialFunctional (G : Matrix S S ℝ) (μ u : S → ℝ) : ℝ :=
  -∑ x, μ x * ((G *ᵥ u) x / u x)
lemma dvTrialFunctional_def (G : Matrix S S ℝ) (μ u : S → ℝ) :
    dvTrialFunctional G μ u = -∑ x, μ x * ((G *ᵥ u) x / u x) := by rfl
@[simp, grind =] lemma dvTrialFunctional_apply (G : Matrix S S ℝ) (μ u : S → ℝ) :
    dvTrialFunctional G μ u = -∑ x, μ x * ((G *ᵥ u) x / u x) := by rfl
/-- Evaluation of `dvTrialFunctional` at the constant vector $1$ vanishes. -/
lemma dvTrialFunctional_const_one {G : Matrix S S ℝ} (hG : G.IsMarkovGenerator) (μ : S → ℝ) :
    dvTrialFunctional G μ (fun _ ↦ 1) = 0 := by simp [dvTrialFunctional_apply, hG.mulVec_const 1]
/-- Occupation rate function $I_G(\mu) = \sup_{u \in \mathrm{posOrthant}(S)} \Phi_G(\mu, u)$. -/
noncomputable def dvRateFunction (G : Matrix S S ℝ) (μ : S → ℝ) : ℝ :=
  sSup (dvTrialFunctional G μ '' posOrthant S)
lemma dvRateFunction_def (G : Matrix S S ℝ) (μ : S → ℝ) :
    dvRateFunction G μ = sSup (dvTrialFunctional G μ '' posOrthant S) := by rfl
/-- Nonemptiness guard for `sSup`: the trial-functional image over `posOrthant S` is nonempty. -/
lemma dvTrialFunctional_image_nonempty (G : Matrix S S ℝ) (μ : S → ℝ) :
    (dvTrialFunctional G μ '' posOrthant S).Nonempty :=
  ⟨dvTrialFunctional G μ (fun _ ↦ 1), ⟨fun _ ↦ 1, fun _ ↦ one_pos, rfl⟩⟩
/-- Upper bound $\Phi_G(\mu, u) \le -\sum_x \mu(x) G(x, x)$ for Metzler $G$ and $\mu \ge 0$. -/
theorem dvTrialFunctional_le_neg_sum_diag {G : Matrix S S ℝ} {μ u : S → ℝ} (hG : G.IsMetzler)
    (hμ : ∀ x, 0 ≤ μ x) (hu : u ∈ posOrthant S) :
    dvTrialFunctional G μ u ≤ -∑ x, μ x * G x x := by
  classical
  rw [dvTrialFunctional_apply, neg_le_neg_iff]
  refine sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ (hμ x)
  have hsplit : (G *ᵥ u) x = G x x * u x + ∑ y ∈ univ.erase x, G x y * u y := by
    simp only [Matrix.mulVec, dotProduct]; exact (add_sum_erase _ _ (mem_univ x)).symm
  rw [hsplit, add_div, mul_div_cancel_right₀ _ (hu x).ne']
  exact le_add_of_nonneg_right (div_nonneg (sum_nonneg fun y hy ↦
    mul_nonneg (hG.offDiag (ne_of_mem_erase hy).symm) (hu y).le) (hu x).le)
/-- `sSup` boundedness guard: `dvTrialFunctional G μ '' posOrthant S` is bounded above. -/
theorem bddAbove_dvTrialFunctional_image {G : Matrix S S ℝ} {μ : S → ℝ} (hG : G.IsMetzler)
    (hμ : ∀ x, 0 ≤ μ x) : BddAbove (dvTrialFunctional G μ '' posOrthant S) :=
  ⟨-∑ x, μ x * G x x, by rintro _ ⟨u, hu, rfl⟩; exact dvTrialFunctional_le_neg_sum_diag hG hμ hu⟩
/-- Every trial vector $u \in \mathrm{posOrthant}(S)$ gives a lower bound on $I_G(\mu)$. -/
theorem le_dvRateFunction_of_mem_posOrthant {G : Matrix S S ℝ} {μ u : S → ℝ} (hG : G.IsMetzler)
    (hμ : ∀ x, 0 ≤ μ x) (hu : u ∈ posOrthant S) : dvTrialFunctional G μ u ≤ dvRateFunction G μ :=
  le_csSup (bddAbove_dvTrialFunctional_image hG hμ) ⟨u, hu, rfl⟩
/-- Characterization of upper bounds on `dvRateFunction` over the positive orthant. -/
theorem dvRateFunction_le_iff {G : Matrix S S ℝ} {μ : S → ℝ} {c : ℝ} (hG : G.IsMetzler)
    (hμ : ∀ x, 0 ≤ μ x) :
    dvRateFunction G μ ≤ c ↔ ∀ u ∈ posOrthant S, dvTrialFunctional G μ u ≤ c := by
  rw [dvRateFunction_def, csSup_le_iff (bddAbove_dvTrialFunctional_image hG hμ)
    (dvTrialFunctional_image_nonempty G μ), Set.forall_mem_image]
/-- Global upper bound $I_G(\mu) \le -\sum_x \mu(x) G(x, x)$ for Metzler $G$ and $\mu \ge 0$. -/
theorem dvRateFunction_le_neg_sum_diag {G : Matrix S S ℝ} {μ : S → ℝ} (hG : G.IsMetzler)
    (hμ : ∀ x, 0 ≤ μ x) : dvRateFunction G μ ≤ -∑ x, μ x * G x x :=
  (dvRateFunction_le_iff hG hμ).mpr fun _ hu ↦ dvTrialFunctional_le_neg_sum_diag hG hμ hu
/-- Nonnegativity $I_G(\mu) \ge 0$ for any Markov generator $G$ and $\mu \ge 0$. -/
theorem dvRateFunction_nonneg {G : Matrix S S ℝ} {μ : S → ℝ} (hG : G.IsMarkovGenerator)
    (hμ : ∀ x, 0 ≤ μ x) : 0 ≤ dvRateFunction G μ := dvTrialFunctional_const_one hG μ ▸
  le_dvRateFunction_of_mem_posOrthant hG.isMetzler hμ fun _ ↦ one_pos
/-- Convexity of $\mu \mapsto I_G(\mu)$ on the nonnegative cone for any Metzler matrix $G$. -/
theorem convexOn_nonneg_dvRateFunction {G : Matrix S S ℝ} (hG : G.IsMetzler) :
    ConvexOn ℝ {μ : S → ℝ | ∀ x, 0 ≤ μ x} (dvRateFunction G) := by
  refine ⟨fun _ h₁ _ h₂ _ _ ha hb _ x ↦ add_nonneg (mul_nonneg ha (h₁ x)) (mul_nonneg hb (h₂ x)),
    fun μ₁ h₁ μ₂ h₂ a b ha hb _ ↦ (dvRateFunction_le_iff (μ := a • μ₁ + b • μ₂) hG
      fun x ↦ add_nonneg (mul_nonneg ha (h₁ x)) (mul_nonneg hb (h₂ x))).mpr fun u hu ↦ ?_⟩
  have hlin : dvTrialFunctional G (a • μ₁ + b • μ₂) u =
      a * dvTrialFunctional G μ₁ u + b * dvTrialFunctional G μ₂ u := by
    simp only [dvTrialFunctional_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
      mul_assoc, sum_add_distrib, ← mul_sum]; ring
  rw [hlin]; simp only [smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_dvRateFunction_of_mem_posOrthant hG h₁ hu) ha)
    (mul_le_mul_of_nonneg_left (le_dvRateFunction_of_mem_posOrthant hG h₂ hu) hb)
/-- Convexity of $\mu \mapsto I_G(\mu)$ on $\mathcal{P}(S)$ for any Metzler matrix $G$. -/
theorem convexOn_isProbDist_dvRateFunction {G : Matrix S S ℝ} (hG : G.IsMetzler) :
    ConvexOn ℝ {μ : S → ℝ | IsProbDist μ} (dvRateFunction G) :=
  (convexOn_nonneg_dvRateFunction hG).subset (fun _ h ↦ h.nonneg) fun _ hμ₁ _ hμ₂ a b ha hb hab ↦
    isProbDist_iff.mpr ⟨fun x ↦ add_nonneg (mul_nonneg ha (hμ₁.nonneg x))
      (mul_nonneg hb (hμ₂.nonneg x)), by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        sum_add_distrib, ← mul_sum, hμ₁.sum_eq_one, hμ₂.sum_eq_one, mul_one, hab]⟩
/-- At any nonnegative invariant measure $\pi$ of a Markov generator $G$, $I_G(\pi) = 0$. -/
theorem dvRateFunction_eq_zero_of_isGeneratorInvariant {G : Matrix S S ℝ} {π : S → ℝ}
    (hG : G.IsMarkovGenerator) (hπ : ∀ x, 0 ≤ π x) (hinv : IsGeneratorInvariant G π) :
    dvRateFunction G π = 0 := by
  refine le_antisymm ((dvRateFunction_le_iff hG.isMetzler hπ).mpr fun u hu ↦ ?_)
    (dvRateFunction_nonneg hG hπ)
  rw [dvTrialFunctional_apply, neg_nonpos]; let w : S → ℝ := fun x ↦ Real.log (u x)
  have hlog_orth : ∑ x, π x * (G *ᵥ w) x = 0 := by
    change π ⬝ᵥ (G *ᵥ w) = 0; rw [Matrix.dotProduct_mulVec, hinv, zero_dotProduct]
  have hident : ∀ x, ∑ y, π x * G x y * (u y / u x - 1 - (w y - w x)) =
      π x * ((G *ᵥ u) x / u x) - π x * (G *ᵥ w) x := fun x ↦ by
    have hexp : ∀ y, π x * G x y * (u y / u x - 1 - (w y - w x)) = π x * ((G x y * u y) / u x) -
        π x * G x y - π x * (G x y * w y) + (π x * w x) * G x y := fun _ ↦ by ring
    simp_rw [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_div, hG.row_sum x]
    simp only [Matrix.mulVec, dotProduct]; ring
  suffices hnn : 0 ≤ ∑ x, (π x * ((G *ᵥ u) x / u x) - π x * (G *ᵥ w) x) by
    rwa [sum_sub_distrib, hlog_orth, sub_zero] at hnn
  simp_rw [← hident]; refine sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦ ?_
  by_cases hxy : x = y
  · subst hxy; simp [(hu x).ne']
  · have hlog := Real.log_le_sub_one_of_pos (div_pos (hu y) (hu x))
    rw [Real.log_div (hu y).ne' (hu x).ne'] at hlog
    exact mul_nonneg (mul_nonneg (hπ x) (hG.offDiag hxy)) (by linarith)
/-- Any nonnegative measure $\mu$ with $I_G(\mu) = 0$ for a Markov generator $G$ is invariant. -/
theorem isGeneratorInvariant_of_dvRateFunction_eq_zero {G : Matrix S S ℝ} {μ : S → ℝ}
    (hG : G.IsMarkovGenerator) (hμ : ∀ x, 0 ≤ μ x) (hrate : dvRateFunction G μ = 0) :
    IsGeneratorInvariant G μ := by
  rw [isGeneratorInvariant_iff]; have horth : ∀ v : S → ℝ, (μ ᵥ* G) ⬝ᵥ v = 0 := fun v ↦ by
    let φ : ℝ → ℝ := fun t ↦ ∑ x, ∑ y, μ x * G x y * Real.exp (t * (v y - v x))
    have hφ0 : φ 0 = 0 := by simp only [φ, zero_mul, Real.exp_zero, mul_one, ← mul_sum,
      hG.row_sum, mul_zero, sum_const_zero]
    have hmin : IsLocalMin φ 0 := Filter.Eventually.of_forall fun t ↦ by
      have hle : dvTrialFunctional G μ (fun z ↦ Real.exp (t * v z)) ≤ dvRateFunction G μ :=
        le_dvRateFunction_of_mem_posOrthant hG.isMetzler hμ fun z ↦ Real.exp_pos (t * v z)
      rw [hrate, dvTrialFunctional_apply, neg_le, neg_zero] at hle
      rw [hφ0]; refine le_trans hle (le_of_eq (sum_congr rfl fun x _ ↦ ?_))
      simp only [Matrix.mulVec, dotProduct, sum_div, mul_sum]; refine sum_congr rfl fun y _ ↦ ?_
      rw [show t * (v y - v x) = t * v y - t * v x by ring, Real.exp_sub]; ring
    have hfn : φ = ∑ x, ∑ y, fun t : ℝ ↦ μ x * G x y * Real.exp (t * (v y - v x)) := by
      ext t; simp [φ]
    have hd : HasDerivAt φ (∑ x, ∑ y, μ x * G x y * (v y - v x)) 0 := by
      rw [hfn]; refine HasDerivAt.sum fun x _ ↦ HasDerivAt.sum fun y _ ↦ ?_
      have hlin : HasDerivAt (fun t : ℝ ↦ t * (v y - v x)) (v y - v x) 0 := by
        simpa using (hasDerivAt_id (𝕜 := ℝ) (0 : ℝ)).mul_const (v y - v x)
      simpa [mul_assoc] using (show HasDerivAt (fun t ↦ Real.exp (t * (v y - v x)))
        (v y - v x) 0 by simpa using hlin.exp).const_mul (μ x * G x y)
    refine hmin.hasDerivAt_eq_zero (hd.congr_deriv ?_)
    have hsub : ∀ x y, μ x * G x y * (v y - v x) =
        μ x * G x y * v y - μ x * v x * G x y := fun _ _ ↦ by ring
    have h2 : ∑ x, ∑ y, μ x * v x * G x y = 0 :=
      sum_eq_zero fun x _ ↦ by rw [← mul_sum, hG.row_sum x, mul_zero]
    simp_rw [hsub, sum_sub_distrib, h2, sub_zero]; rw [sum_comm]
    simp only [dotProduct, Matrix.vecMul, sum_mul]
  have hself := horth (μ ᵥ* G); simp only [dotProduct] at hself; ext y
  exact mul_self_eq_zero.mp ((sum_eq_zero_iff_of_nonneg fun z _ ↦
    mul_self_nonneg ((μ ᵥ* G) z)).mp hself y (mem_univ y))
/-- For an irreducible Markov generator $G$ with invariant probability distribution $\pi$ and any
$\mu \in \mathcal{P}(S)$, $I_G(\mu) = 0$ if and only if $\mu = \pi$. -/
theorem dvRateFunction_eq_zero_iff_eq {G : Matrix S S ℝ} {π μ : S → ℝ}
    (hirr : IsIrreducibleGenerator G) (hπ : IsProbDist π) (hinv : IsGeneratorInvariant G π)
    (hμ : IsProbDist μ) : dvRateFunction G μ = 0 ↔ μ = π :=
  ⟨fun hz ↦ eq_of_isGeneratorInvariant_of_isIrreducibleGenerator hirr hμ
    (isGeneratorInvariant_of_dvRateFunction_eq_zero hirr.1 hμ.nonneg hz) hπ hinv,
    fun h ↦ h ▸ dvRateFunction_eq_zero_of_isGeneratorInvariant hirr.1 hπ.nonneg hinv⟩
end DonskerVaradhan

/-! ### 3. Reversible Dirichlet-form identity and vorticity comparison -/

section VorticityComparison
/-- Square-root density ratio $u^\star(x) = \sqrt{\mu(x) / \pi(x)}$. -/
noncomputable def uStar {S : Type*} (π μ : S → ℝ) (x : S) : ℝ := Real.sqrt (μ x / π x)
lemma uStar_def {S : Type*} (π μ : S → ℝ) : uStar π μ = fun x ↦ Real.sqrt (μ x / π x) := by rfl
@[simp, grind =] lemma uStar_apply {S : Type*} (π μ : S → ℝ) (x : S) :
    uStar π μ x = Real.sqrt (μ x / π x) := by rfl
/-- Strict positivity of `uStar π μ x` when $\pi(x) > 0$ and $\mu(x) > 0$. -/
lemma uStar_pos {S : Type*} {π μ : S → ℝ} {x : S} (hπ : 0 < π x) (hμ : 0 < μ x) :
    0 < uStar π μ x := Real.sqrt_pos.mpr (div_pos hμ hπ)
/-- Density reconstruction identity $\pi(x) (u^\star(x))^2 = \mu(x)$ for $\pi(x) > 0$ and
$\mu(x) \ge 0$. -/
lemma pi_mul_sq_uStar {S : Type*} {π μ : S → ℝ} {x : S} (hπ : 0 < π x) (hμ : 0 ≤ μ x) :
    π x * (uStar π μ x) ^ 2 = μ x := by
  rw [uStar_apply, Real.sq_sqrt (div_nonneg hμ hπ.le), mul_div_cancel₀ _ hπ.ne']
/-- Vanishing of `uStar π μ x` outside the support ($\mu(x) \le 0$) when $\pi(x) > 0$. -/
lemma uStar_eq_zero_of_nonpos {S : Type*} {π μ : S → ℝ} {x : S} (hπ : 0 < π x) (hμ : μ x ≤ 0) :
    uStar π μ x = 0 := by
  rw [uStar_apply, Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hμ hπ.le)]
private lemma pi_mul_decomp_eq {S : Type*} {G K Γ : Matrix S S ℝ} {π : S → ℝ}
    (hπ : ∀ x, 0 < π x) (hdecomp : ∀ x y, G x y = K x y + (1 / (2 * π x)) * Γ x y) (x y : S) :
    π x * G x y = π x * K x y + (1 / 2 : ℝ) * Γ x y := by
  rw [hdecomp x y]; have hπx : π x ≠ 0 := (hπ x).ne'; field_simp [hπx]
variable {S : Type*} [Fintype S]
/-- For $\pi > 0$, $(\Gamma u^\star)(x)$ equals the sum restricted to $\{y \mid \mu(y) > 0\}$. -/
lemma mulVec_uStar_eq_sum_pos {Γ : Matrix S S ℝ} {π μ : S → ℝ} (hπ : ∀ x, 0 < π x) (x : S) :
    (Γ *ᵥ uStar π μ) x = ∑ y ∈ univ.filter (fun y ↦ 0 < μ y), Γ x y * uStar π μ y := by
  simp only [Matrix.mulVec, dotProduct, sum_filter]; refine sum_congr rfl fun y _ ↦ ?_
  split_ifs with hy
  · rfl
  · rw [uStar_eq_zero_of_nonpos (hπ y) (not_lt.mp hy), mul_zero]
private lemma sum_skewSymm_quad_eq_zero {Γ : Matrix S S ℝ} (hΓ : ∀ x y, Γ x y = -Γ y x)
    (u : S → ℝ) : ∑ x, ∑ y, u x * ((1 / 2 : ℝ) * Γ x y) * u y = 0 := by
  have hswap : ∑ x, ∑ y, u x * ((1 / 2 : ℝ) * Γ x y) * u y =
      -∑ x, ∑ y, u x * ((1 / 2 : ℝ) * Γ x y) * u y :=
    calc ∑ x, ∑ y, u x * ((1 / 2 : ℝ) * Γ x y) * u y
        = ∑ x, ∑ y, u y * ((1 / 2 : ℝ) * Γ y x) * u x := sum_comm
      _ = ∑ x, ∑ y, -(u x * ((1 / 2 : ℝ) * Γ x y) * u y) :=
          sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by rw [hΓ y x]; ring
      _ = -∑ x, ∑ y, u x * ((1 / 2 : ℝ) * Γ x y) * u y := by simp only [sum_neg_distrib]
  linarith
private lemma quadForm_decomp_eq {G K Γ : Matrix S S ℝ} {π : S → ℝ} (hπ : ∀ x, 0 < π x)
    (hΓ : ∀ x y, Γ x y = -Γ y x) (hdecomp : ∀ x y, G x y = K x y + (1 / (2 * π x)) * Γ x y)
    (u : S → ℝ) : ∑ x, ∑ y, u x * (π x * G x y) * u y = ∑ x, ∑ y, u x * (π x * K x y) * u y := by
  have hpiG : ∀ x y, u x * (π x * G x y) * u y =
      u x * (π x * K x y) * u y + u x * ((1 / 2 : ℝ) * Γ x y) * u y := fun x y ↦ by
    rw [pi_mul_decomp_eq hπ hdecomp x y]; ring
  simp_rw [hpiG, sum_add_distrib, sum_skewSymm_quad_eq_zero hΓ u, add_zero]
private lemma le_dvRateFunction_of_pos_on_support {G : Matrix S S ℝ} {μ w : S → ℝ}
    (hG : G.IsMetzler) (hμ : ∀ x, 0 ≤ μ x) (hw_pos : ∀ x, 0 < μ x → 0 < w x)
    (hw_zero : ∀ x, ¬ 0 < μ x → w x = 0) :
    -∑ x ∈ univ.filter (fun x ↦ 0 < μ x), μ x * ((G *ᵥ w) x / w x) ≤ dvRateFunction G μ := by
  let ind : S → ℝ := fun y ↦ if 0 < μ y then 0 else 1
  set f₀ : ℝ := -∑ x ∈ univ.filter (fun x ↦ 0 < μ x), μ x * ((G *ᵥ w) x / w x)
  set c₁ : ℝ := -∑ x ∈ univ.filter (fun x ↦ 0 < μ x), μ x * ((G *ᵥ ind) x / w x)
  have haffine : ∀ ε : ℝ, 0 < ε → f₀ + ε * c₁ ≤ dvRateFunction G μ := fun ε hε ↦ by
    have huε : w + ε • ind ∈ posOrthant S := fun x ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ind]; split_ifs with hx
      · simpa using hw_pos x hx
      · simpa [hw_zero x hx] using hε
    have hval : dvTrialFunctional G μ (w + ε • ind) = f₀ + ε * c₁ := by
      simp only [dvTrialFunctional_apply, f₀, c₁, sum_filter, Matrix.mulVec_add,
        Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hterm : ∀ x, μ x * (((G *ᵥ w) x + ε * (G *ᵥ ind) x) / (w x + ε * ind x)) =
          (if 0 < μ x then μ x * ((G *ᵥ w) x / w x) else 0) +
            ε * (if 0 < μ x then μ x * ((G *ᵥ ind) x / w x) else 0) := fun x ↦
        if hx : 0 < μ x then by simp only [ind, hx, ↓reduceIte, mul_zero, add_zero]; ring
        else by simp [le_antisymm (not_lt.mp hx) (hμ x)]
      simp_rw [hterm, sum_add_distrib, ← mul_sum]; ring
    exact hval ▸ le_dvRateFunction_of_mem_posOrthant hG hμ huε
  have htend : Tendsto (fun ε : ℝ ↦ f₀ + ε * c₁) (𝓝[>] 0) (𝓝 (f₀ + 0 * c₁)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto (by fun_prop) 0)
  simpa using le_of_tendsto htend
    (Filter.mem_of_superset self_mem_nhdsWithin fun ε hε ↦ haffine ε hε)
private lemma sum_filter_uStar_eq_quadForm {G : Matrix S S ℝ} {π μ : S → ℝ}
    (hπ : ∀ x, 0 < π x) (hμ : ∀ x, 0 ≤ μ x) :
    ∑ x ∈ univ.filter (fun x ↦ 0 < μ x), μ x * ((G *ᵥ uStar π μ) x / uStar π μ x) =
      ∑ x, ∑ y, uStar π μ x * (π x * G x y) * uStar π μ y := by
  rw [sum_filter]; refine sum_congr rfl fun x _ ↦ ?_; split_ifs with hx
  · have hupos : uStar π μ x ≠ 0 := (uStar_pos (hπ x) hx).ne'
    have hquot : μ x * ((G *ᵥ uStar π μ) x / uStar π μ x) =
        π x * uStar π μ x * (G *ᵥ uStar π μ) x := by
      rw [← pi_mul_sq_uStar (hπ x) (hμ x)]; field_simp [hupos]
    rw [hquot]; simp only [Matrix.mulVec, dotProduct, mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring
  · rw [uStar_eq_zero_of_nonpos (hπ x) (not_lt.mp hx)]; simp
private lemma neg_quadForm_le_dvRateFunction {G : Matrix S S ℝ} {π μ : S → ℝ} (hG : G.IsMetzler)
    (hπ : ∀ x, 0 < π x) (hμ : ∀ x, 0 ≤ μ x) :
    -∑ x, ∑ y, uStar π μ x * (π x * G x y) * uStar π μ y ≤ dvRateFunction G μ := by
  rw [← sum_filter_uStar_eq_quadForm hπ hμ]
  exact le_dvRateFunction_of_pos_on_support hG hμ (fun x hx ↦ uStar_pos (hπ x) hx)
    fun x hx ↦ uStar_eq_zero_of_nonpos (hπ x) (not_lt.mp hx)
/-- Quadratic-form formula $I_K(\mu) = -\sum_{x, y} u^\star(x)\, \pi(x) K(x, y)\, u^\star(y)$ for
a reversible Markov generator $K$. -/
theorem dvRateFunction_eq_neg_quadForm_of_detailedBalance {K : Matrix S S ℝ} {π μ : S → ℝ}
    (hK : K.IsMarkovGenerator) (hπ : ∀ x, 0 < π x) (hdb : IsGeneratorDetailedBalance K π)
    (hμ : ∀ x, 0 ≤ μ x) :
    dvRateFunction K μ = -∑ x, ∑ y, uStar π μ x * (π x * K x y) * uStar π μ y := by
  refine le_antisymm ((dvRateFunction_le_iff hK.isMetzler hμ).mpr fun u hu ↦ ?_)
    (neg_quadForm_le_dvRateFunction hK.isMetzler hπ hμ)
  rw [dvTrialFunctional_apply, neg_le_neg_iff]
  have hsym := isGeneratorDetailedBalance_iff_forall.mp hdb
  have hrhs : ∑ x, μ x * ((K *ᵥ u) x / u x) =
      ∑ x, ∑ y, (π x * K x y) * ((uStar π μ x) ^ 2 * (u y / u x)) := sum_congr rfl fun x _ ↦ by
    rw [← pi_mul_sq_uStar (hπ x) (hμ x)]; simp only [Matrix.mulVec, dotProduct, sum_div, mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring
  have hswap : ∑ x, ∑ y, (π x * K x y) * ((uStar π μ x) ^ 2 * (u y / u x)) =
      ∑ x, ∑ y, (π x * K x y) * ((uStar π μ y) ^ 2 * (u x / u y)) := by
    rw [sum_comm]; exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by rw [hsym y x]
  have hpoint : ∀ x y, 2 * (uStar π μ x * (π x * K x y) * uStar π μ y) ≤
      (π x * K x y) * ((uStar π μ x) ^ 2 * (u y / u x)) +
        (π x * K x y) * ((uStar π μ y) ^ 2 * (u x / u y)) := fun x y ↦ by
    by_cases hxy : x = y
    · subst hxy; rw [div_self (hu x).ne']; ring_nf; rfl
    · have halg : (uStar π μ x) ^ 2 * (u y / u x) + (uStar π μ y) ^ 2 * (u x / u y) -
          2 * (uStar π μ x * uStar π μ y) =
          (uStar π μ x * u y - uStar π μ y * u x) ^ 2 / (u x * u y) := by
        have hux := (hu x).ne'; have huy := (hu y).ne'; field_simp [hux, huy]; ring
      have hdiff := mul_nonneg (mul_nonneg (hπ x).le (hK.offDiag hxy)) (div_nonneg
        (sq_nonneg (uStar π μ x * u y - uStar π μ y * u x)) (mul_pos (hu x) (hu y)).le)
      rw [← halg] at hdiff; linarith
  have hsum := sum_le_sum fun x (_ : x ∈ univ) ↦ sum_le_sum fun y (_ : y ∈ univ) ↦ hpoint x y
  simp_rw [← mul_sum, sum_add_distrib] at hsum; linarith
/-- Dirichlet-form identity $I_K(\mu) = \frac{1}{2} \sum_{x, y} \pi(x) K(x, y)
(u^\star(x) - u^\star(y))^2$ for a reversible Markov generator $K$. -/
theorem dvRateFunction_eq_half_sum_sq_of_detailedBalance {K : Matrix S S ℝ} {π μ : S → ℝ}
    (hK : K.IsMarkovGenerator) (hπ : ∀ x, 0 < π x) (hdb : IsGeneratorDetailedBalance K π)
    (hμ : ∀ x, 0 ≤ μ x) : dvRateFunction K μ =
      (1 / 2 : ℝ) * ∑ x, ∑ y, π x * K x y * (uStar π μ x - uStar π μ y) ^ 2 := by
  rw [dvRateFunction_eq_neg_quadForm_of_detailedBalance hK hπ hdb hμ]
  have hinv := isGeneratorInvariant_iff_forall.mp (hdb.isGeneratorInvariant hK.row_sum)
  have h1 : ∑ x, ∑ y, π x * K x y * (uStar π μ x) ^ 2 = 0 := sum_eq_zero fun x _ ↦ by
    rw [show ∑ y, π x * K x y * (uStar π μ x) ^ 2 = (π x * (uStar π μ x) ^ 2) * ∑ y, K x y
      by rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring, hK.row_sum x, mul_zero]
  have h2 : ∑ x, ∑ y, π x * K x y * (uStar π μ y) ^ 2 = 0 := by
    rw [sum_comm]; exact sum_eq_zero fun y _ ↦ by rw [← sum_mul, hinv y, zero_mul]
  have hexp : ∀ x y, π x * K x y * (uStar π μ x - uStar π μ y) ^ 2 =
      π x * K x y * (uStar π μ x) ^ 2 + π x * K x y * (uStar π μ y) ^ 2 -
        2 * (uStar π μ x * (π x * K x y) * uStar π μ y) := fun _ _ ↦ by ring
  simp_rw [hexp, sum_sub_distrib, sum_add_distrib, h1, h2, ← mul_sum]; ring
/-- If Markov generators $G$ and $K$ satisfy $G = K + \frac{1}{2}\mathrm{diag}(\pi)^{-1}\Gamma$
with $\pi > 0$ and $\Gamma$ skew-symmetric, then $\Gamma$ is a finite vorticity matrix. -/
theorem isFiniteVorticityMatrix_of_generator_decomp {G K Γ : Matrix S S ℝ} {π : S → ℝ}
    (hG : G.IsMarkovGenerator) (hK : K.IsMarkovGenerator) (hπ : ∀ x, 0 < π x)
    (hΓ : ∀ x y, Γ x y = -Γ y x) (hdecomp : ∀ x y, G x y = K x y + (1 / (2 * π x)) * Γ x y) :
    IsFiniteVorticityMatrix Γ := by
  rw [isFiniteVorticityMatrix_iff]; refine ⟨hΓ, funext fun x ↦ ?_⟩; have hrowG := hG.row_sum x
  simp_rw [hdecomp x, sum_add_distrib, hK.row_sum x, zero_add, ← mul_sum] at hrowG
  have hc : (1 / (2 * π x) : ℝ) ≠ 0 := one_div_ne_zero (mul_pos two_pos (hπ x)).ne'
  simpa [Matrix.mulVec, dotProduct] using (mul_eq_zero.mp hrowG).resolve_left hc
private lemma hasDerivAt_restricted_dvTrial {G K Γ : Matrix S S ℝ} {π μ w : S → ℝ}
    (hπ : ∀ x, 0 < π x) (hμ : ∀ x, 0 ≤ μ x) (hdb : IsGeneratorDetailedBalance K π)
    (hΓ : ∀ x y, Γ x y = -Γ y x) (hdecomp : ∀ x y, G x y = K x y + (1 / (2 * π x)) * Γ x y)
    (hw : ∀ x, ¬ 0 < μ x → w x = 0) :
    HasDerivAt (fun t : ℝ ↦ -∑ x ∈ univ.filter (fun x ↦ 0 < μ x),
      μ x * ((G *ᵥ (uStar π μ + t • w)) x / (uStar π μ x + t * w x)))
      ((Γ *ᵥ uStar π μ) ⬝ᵥ w) 0 := by
  set s : Finset S := univ.filter (fun x ↦ 0 < μ x)
  have hfn : (fun t : ℝ ↦ -∑ x ∈ s, μ x * ((G *ᵥ (uStar π μ + t • w)) x /
      (uStar π μ x + t * w x))) = -∑ x ∈ s, fun t : ℝ ↦ μ x *
        (((G *ᵥ uStar π μ) x + t * (G *ᵥ w) x) / (uStar π μ x + t * w x)) := by
    ext t; simp [Matrix.mulVec_add, Matrix.mulVec_smul]
  have hd : HasDerivAt (fun t : ℝ ↦ -∑ x ∈ s, μ x * ((G *ᵥ (uStar π μ + t • w)) x /
      (uStar π μ x + t * w x)))
      (-∑ x ∈ s, π x * ((G *ᵥ w) x * uStar π μ x - (G *ᵥ uStar π μ) x * w x)) 0 := by
    rw [hfn]; refine (HasDerivAt.sum fun x hx ↦ ?_).neg
    have hu0 : uStar π μ x ≠ 0 := (uStar_pos (hπ x) (mem_filter.mp hx).2).ne'
    have hnum : HasDerivAt (fun t : ℝ ↦ (G *ᵥ uStar π μ) x + t * (G *ᵥ w) x) ((G *ᵥ w) x) 0 := by
      simpa using ((hasDerivAt_id (𝕜 := ℝ) (0 : ℝ)).mul_const ((G *ᵥ w) x)).const_add
        ((G *ᵥ uStar π μ) x)
    have hden : HasDerivAt (fun t : ℝ ↦ uStar π μ x + t * w x) (w x) 0 := by
      simpa using ((hasDerivAt_id (𝕜 := ℝ) (0 : ℝ)).mul_const (w x)).const_add (uStar π μ x)
    refine ((hnum.div hden (by simpa using hu0)).const_mul (μ x)).congr_deriv ?_
    rw [← pi_mul_sq_uStar (hπ x) (hμ x)]; simp only [zero_mul, add_zero]; field_simp [hu0]
  refine hd.congr_deriv ?_
  have hstep1 : -∑ x ∈ s, π x * ((G *ᵥ w) x * uStar π μ x - (G *ᵥ uStar π μ) x * w x) =
      ∑ x, ∑ y, (π x * G x y) * (uStar π μ y * w x - w y * uStar π μ x) := by
    rw [← sum_neg_distrib]; simp only [s, sum_filter]; refine sum_congr rfl fun x _ ↦ ?_
    split_ifs with hx
    · simp only [Matrix.mulVec, dotProduct, sum_mul, mul_sum, mul_sub, ← sum_sub_distrib,
        ← sum_neg_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
    · rw [uStar_eq_zero_of_nonpos (hπ x) (not_lt.mp hx), hw x hx]; simp
  have hsym := isGeneratorDetailedBalance_iff_forall.mp hdb
  have hKzero : ∑ x, ∑ y, (π x * K x y) * (uStar π μ y * w x - w y * uStar π μ x) = 0 := by
    simp_rw [mul_sub, sum_sub_distrib]; rw [sum_comm]
    exact sub_eq_zero.mpr (sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by rw [hsym y x]; ring)
  have hΓswap : ∑ x, ∑ y, (1 / 2 : ℝ) * Γ x y * (w y * uStar π μ x) =
      -∑ x, ∑ y, (1 / 2 : ℝ) * Γ x y * (uStar π μ y * w x) :=
    calc ∑ x, ∑ y, (1 / 2 : ℝ) * Γ x y * (w y * uStar π μ x)
        = ∑ x, ∑ y, (1 / 2 : ℝ) * Γ y x * (w x * uStar π μ y) := sum_comm
      _ = ∑ x, ∑ y, -((1 / 2 : ℝ) * Γ x y * (uStar π μ y * w x)) :=
          sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by rw [hΓ y x]; ring
      _ = -∑ x, ∑ y, (1 / 2 : ℝ) * Γ x y * (uStar π μ y * w x) := by simp only [sum_neg_distrib]
  rw [hstep1]; simp_rw [pi_mul_decomp_eq hπ hdecomp, add_mul, sum_add_distrib, hKzero, zero_add,
    mul_sub, sum_sub_distrib, hΓswap, sub_neg_eq_add, ← sum_add_distrib]
  simp only [dotProduct, Matrix.mulVec, sum_mul]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
/-- Directional derivative identity at $u^\star$: for $\pi > 0$, $\mu > 0$, $K$ reversible with
respect to $\pi$, $\Gamma$ skew-symmetric, and $G = K + \frac{1}{2}\mathrm{diag}(\pi)^{-1}\Gamma$,
the directional derivative of $\Phi_G(\mu, \cdot)$ at $u^\star$ along $v$ is
$\langle \Gamma u^\star, v \rangle$. -/
theorem hasDerivAt_dvTrialFunctional_uStar {G K Γ : Matrix S S ℝ} {π μ : S → ℝ}
    (hπ : ∀ x, 0 < π x) (hμ : ∀ x, 0 < μ x) (hdb : IsGeneratorDetailedBalance K π)
    (hΓ : ∀ x y, Γ x y = -Γ y x) (hdecomp : ∀ x y, G x y = K x y + (1 / (2 * π x)) * Γ x y)
    (v : S → ℝ) : HasDerivAt (fun t : ℝ ↦ dvTrialFunctional G μ (uStar π μ + t • v))
      ((Γ *ᵥ uStar π μ) ⬝ᵥ v) 0 := by
  have hd := hasDerivAt_restricted_dvTrial (w := v) hπ (fun x ↦ (hμ x).le) hdb hΓ hdecomp
    fun x hx ↦ False.elim (hx (hμ x))
  have hfun : (fun t : ℝ ↦ -∑ x ∈ univ.filter (fun x ↦ 0 < μ x),
      μ x * ((G *ᵥ (uStar π μ + t • v)) x / (uStar π μ x + t * v x))) =
      fun t : ℝ ↦ dvTrialFunctional G μ (uStar π μ + t • v) := by
    ext t; rw [filter_true_of_mem fun x _ ↦ hμ x, dvTrialFunctional_apply]; rfl
  rwa [hfun] at hd
/-- Global large-deviation comparison: whenever $G = K + \frac{1}{2}\mathrm{diag}(\pi)^{-1}\Gamma$
with $G$ Metzler, $K$ a Markov generator reversible with respect to $\pi > 0$, and $\Gamma$
skew-symmetric, $I_K(\mu) \le I_G(\mu)$ for every nonnegative measure $\mu$. -/
theorem dvRateFunction_ge_of_vorticity_decomp {G K Γ : Matrix S S ℝ} {π μ : S → ℝ}
    (hG : G.IsMetzler) (hK : K.IsMarkovGenerator) (hπ : ∀ x, 0 < π x)
    (hdb : IsGeneratorDetailedBalance K π) (hΓ : ∀ x y, Γ x y = -Γ y x)
    (hdecomp : ∀ x y, G x y = K x y + (1 / (2 * π x)) * Γ x y) (hμ : ∀ x, 0 ≤ μ x) :
    dvRateFunction K μ ≤ dvRateFunction G μ := by
  rw [dvRateFunction_eq_neg_quadForm_of_detailedBalance hK hπ hdb hμ,
    ← quadForm_decomp_eq hπ hΓ hdecomp (uStar π μ)]
  exact neg_quadForm_le_dvRateFunction hG hπ hμ
/-- Strict large-deviation improvement (valid on both interior and boundary measures $\mu \ge 0$):
if $(\Gamma u^\star)(x) \neq 0$ for some $x$ with $\mu(x) > 0$, then $I_K(\mu) < I_G(\mu)$. -/
theorem dvRateFunction_gt_of_restricted_vorticity_ne_zero {G K Γ : Matrix S S ℝ} {π μ : S → ℝ}
    (hG : G.IsMetzler) (hK : K.IsMarkovGenerator) (hπ : ∀ x, 0 < π x)
    (hdb : IsGeneratorDetailedBalance K π) (hΓ : ∀ x y, Γ x y = -Γ y x)
    (hdecomp : ∀ x y, G x y = K x y + (1 / (2 * π x)) * Γ x y) (hμ : ∀ x, 0 ≤ μ x)
    (hne : ∃ x, 0 < μ x ∧ (Γ *ᵥ uStar π μ) x ≠ 0) :
    dvRateFunction K μ < dvRateFunction G μ := by
  let w : S → ℝ := fun x ↦ if 0 < μ x then (Γ *ᵥ uStar π μ) x else 0
  let F : ℝ → ℝ := fun t ↦ -∑ x ∈ univ.filter (fun x ↦ 0 < μ x),
    μ x * ((G *ᵥ (uStar π μ + t • w)) x / (uStar π μ x + t * w x))
  have hF0 : F 0 = dvRateFunction K μ := by
    dsimp only [F]; simp only [zero_smul, zero_mul, add_zero]
    rw [sum_filter_uStar_eq_quadForm hπ hμ,
      dvRateFunction_eq_neg_quadForm_of_detailedBalance hK hπ hdb hμ,
      quadForm_decomp_eq hπ hΓ hdecomp (uStar π μ)]
  have hderiv : HasDerivAt F ((Γ *ᵥ uStar π μ) ⬝ᵥ w) 0 :=
    hasDerivAt_restricted_dvTrial hπ hμ hdb hΓ hdecomp fun x hx ↦ by simp [w, hx]
  obtain ⟨x₀, hx₀, hΓx₀⟩ := hne
  have hd_pos : 0 < (Γ *ᵥ uStar π μ) ⬝ᵥ w := by
    have hsq : (Γ *ᵥ uStar π μ) ⬝ᵥ w =
        ∑ x ∈ univ.filter (fun x ↦ 0 < μ x), ((Γ *ᵥ uStar π μ) x) ^ 2 := by
      simp only [dotProduct, w, sum_filter]; exact sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    rw [hsq]; exact lt_of_lt_of_le (sq_pos_of_ne_zero hΓx₀)
      (single_le_sum (fun _ _ ↦ sq_nonneg _) (mem_filter.mpr ⟨mem_univ x₀, hx₀⟩))
  have hev_pos : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x, 0 < μ x → 0 < uStar π μ x + t * w x :=
    eventually_all.mpr fun x ↦ if hx : 0 < μ x then
      ((tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto (by fun_prop) 0)).eventually
        (eventually_gt_nhds (by simpa using uStar_pos (hπ x) hx))).mono fun _ ht _ ↦ ht
    else Filter.Eventually.of_forall fun _ h ↦ False.elim (hx h)
  have hev_inc : ∀ᶠ t : ℝ in 𝓝[>] 0, F 0 < F t := by
    filter_upwards [hderiv.tendsto_slope_zero_right.eventually (eventually_gt_nhds hd_pos),
      self_mem_nhdsWithin] with t ht ht_pos
    have ht' : 0 < t := ht_pos
    rw [zero_add, smul_eq_mul, inv_mul_eq_div, lt_div_iff₀ ht'] at ht
    linarith [mul_pos hd_pos ht']
  obtain ⟨t, ht_orth, ht_lt⟩ := (hev_pos.and hev_inc).exists
  refine lt_of_lt_of_le (hF0 ▸ ht_lt) (le_dvRateFunction_of_pos_on_support hG hμ ht_orth ?_)
  intro x hx; simp only [uStar_eq_zero_of_nonpos (hπ x) (not_lt.mp hx), w, hx, ↓reduceIte,
    mul_zero, add_zero]
/-- Strict large-deviation improvement on strictly positive measures: if $\mu(x) > 0$ for all
$x \in S$ and $\Gamma u^\star \neq 0$, then $I_K(\mu) < I_G(\mu)$. -/
theorem dvRateFunction_gt_of_pos_of_mulVec_uStar_ne_zero {G K Γ : Matrix S S ℝ} {π μ : S → ℝ}
    (hG : G.IsMetzler) (hK : K.IsMarkovGenerator) (hπ : ∀ x, 0 < π x)
    (hdb : IsGeneratorDetailedBalance K π) (hΓ : ∀ x y, Γ x y = -Γ y x)
    (hdecomp : ∀ x y, G x y = K x y + (1 / (2 * π x)) * Γ x y) (hμ : ∀ x, 0 < μ x)
    (hne : Γ *ᵥ uStar π μ ≠ 0) : dvRateFunction K μ < dvRateFunction G μ :=
  dvRateFunction_gt_of_restricted_vorticity_ne_zero hG hK hπ hdb hΓ hdecomp
    (fun x ↦ (hμ x).le) (by by_contra! hall; exact hne (funext fun x ↦ hall x (hμ x)))
end VorticityComparison

/-! ### 4. Three-state boundary counterexamples and interior strict-improvement witness -/

section FinThreeWitnesses
private lemma isIrreducibleGenerator_of_offDiag_pos {S : Type*} [Fintype S] {G : Matrix S S ℝ}
    (hoff : ∀ i j, i ≠ j → 0 < G i j) (hrow : ∀ i, ∑ j, G i j = 0) :
    IsIrreducibleGenerator G := by
  classical exact isIrreducibleGenerator_iff.mpr ⟨Matrix.isMarkovGenerator_iff.mpr
    ⟨Matrix.isMetzler_iff.mpr fun i j h ↦ (hoff i j h).le, hrow⟩,
    fun i j ↦ if hij : i = j then hij ▸ .refl else .tail .refl ⟨hij, hoff i j hij⟩⟩
private def finThreeDelta (k : Fin 3) : Fin 3 → ℝ := fun i ↦ if i = k then 1 else 0
private lemma isProbDist_finThreeDelta (k : Fin 3) : IsProbDist (finThreeDelta k) :=
  isProbDist_iff.mpr ⟨fun i ↦ by fin_cases i <;> fin_cases k <;> norm_num [finThreeDelta],
    by fin_cases k <;> norm_num [finThreeDelta, Fin.sum_univ_three]⟩
/-- Irreducible cyclic continuous-time Markov generator on `Fin 3` ($0 \to 1 \to 2 \to 0$). -/
noncomputable def finThreeCyclicGenerator : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if j = i + 1 then 1 else if i = j then -1 else 0
lemma finThreeCyclicGenerator_def : finThreeCyclicGenerator =
    Matrix.of fun i j ↦ if j = i + 1 then 1 else if i = j then -1 else 0 := by rfl
@[simp, grind =] lemma finThreeCyclicGenerator_apply (i j : Fin 3) :
    finThreeCyclicGenerator i j = if j = i + 1 then 1 else if i = j then -1 else 0 := by rfl
/-- The three-state cyclic generator `finThreeCyclicGenerator` is irreducible. -/
lemma isIrreducibleGenerator_finThreeCyclicGenerator :
    IsIrreducibleGenerator finThreeCyclicGenerator := by
  rw [isIrreducibleGenerator_iff, Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  refine ⟨⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
    fun i ↦ by fin_cases i <;> norm_num [Fin.sum_univ_three]⟩, fun i j ↦ ?_⟩
  have hstep : ∀ a : Fin 3, a ≠ a + 1 ∧ 0 < finThreeCyclicGenerator a (a + 1) :=
    fun a ↦ ⟨by fin_cases a <;> decide, by fin_cases a <;> norm_num⟩
  have htrich : j = i ∨ j = i + 1 ∨ j = (i + 1) + 1 := by fin_cases i <;> fin_cases j <;> decide
  rcases htrich with rfl | rfl | rfl
  exacts [.refl, .tail .refl (hstep i), .tail (.tail .refl (hstep i)) (hstep (i + 1))]
private noncomputable def ldDist : Fin 3 → ℝ := fun _ ↦ 1 / 3
private noncomputable def ldSymmGen : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = j then -(2 / 3 : ℝ) else 1 / 3
private noncomputable def ldVorticity : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if j = i + 1 then 1 / 9 else if i = j + 1 then -(1 / 9) else 0
private noncomputable def ldNonrevGen : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ ldSymmGen i j + (1 / (2 * ldDist i)) * ldVorticity i j
/-- Boundary non-strict-convexity witness: for `finThreeCyclicGenerator`, `dvRateFunction` equals
$1$ on $[\delta_0, \delta_1]$, hence is not strictly convex on $\mathcal{P}(\mathrm{Fin}\,3)$. -/
theorem not_strictConvexOn_isProbDist_finThreeCyclicGenerator :
    IsProbDist (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) ∧
    IsGeneratorInvariant finThreeCyclicGenerator (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) ∧
    ¬ StrictConvexOn ℝ {μ | IsProbDist μ} (dvRateFunction finThreeCyclicGenerator) := by
  refine ⟨isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_three]⟩,
    isGeneratorInvariant_iff_forall.mpr fun y ↦ by fin_cases y <;> norm_num [Fin.sum_univ_three],
    ?_⟩
  have hG := isIrreducibleGenerator_finThreeCyclicGenerator.1
  let μ₁ := finThreeDelta 0; let μ₂ := finThreeDelta 1
  let m : Fin 3 → ℝ := (1 / 2 : ℝ) • μ₁ + (1 / 2 : ℝ) • μ₂
  have hm_nn : ∀ i, 0 ≤ m i := fun i ↦ by fin_cases i <;> norm_num [m, μ₁, μ₂, finThreeDelta]
  have hr : ∀ k, dvRateFunction finThreeCyclicGenerator (finThreeDelta k) ≤ 1 := fun k ↦
    (dvRateFunction_le_neg_sum_diag hG.isMetzler (isProbDist_finThreeDelta k).nonneg).trans
      (by fin_cases k <;> norm_num [finThreeDelta, Fin.sum_univ_three])
  have hrm : 1 ≤ dvRateFunction finThreeCyclicGenerator m :=
    le_of_forall_pos_le_add fun ε hε ↦ by
      let u : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else if i = 1 then ε else ε ^ 2
      have hu : u ∈ posOrthant (Fin 3) := fun i ↦ by
        fin_cases i <;> simp [u, hε, sq_pos_of_pos hε]
      have hval : dvTrialFunctional finThreeCyclicGenerator m u = 1 - ε := by
        have hε_ne : ε ≠ 0 := hε.ne'
        simp only [dvTrialFunctional_apply, Fin.sum_univ_three, Matrix.mulVec, dotProduct,
          finThreeCyclicGenerator_apply, m, μ₁, μ₂, finThreeDelta, u, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul]; norm_num; field_simp [hε_ne]; ring
      linarith [le_dvRateFunction_of_mem_posOrthant hG.isMetzler hm_nn hu]
  intro hstrict
  have hne : μ₁ ≠ μ₂ := fun h ↦ by have h0 := congrFun h 0; norm_num [μ₁, μ₂, finThreeDelta] at h0
  have hlt := hstrict.2 (isProbDist_finThreeDelta 0) (isProbDist_finThreeDelta 1) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  change dvRateFunction finThreeCyclicGenerator m < _ at hlt; simp only [smul_eq_mul] at hlt
  linarith [hr 0, hr 1]
private lemma ldFinThree_props :
    IsProbDist ldDist ∧ (∀ x, 0 < ldDist x) ∧ IsIrreducibleGenerator ldSymmGen ∧
    IsIrreducibleGenerator ldNonrevGen ∧ IsGeneratorDetailedBalance ldSymmGen ldDist ∧
    IsFiniteVorticityMatrix ldVorticity ∧
    ∀ x y, ldNonrevGen x y = ldSymmGen x y + (1 / (2 * ldDist x)) * ldVorticity x y :=
  ⟨isProbDist_iff.mpr ⟨fun _ ↦ by norm_num [ldDist], by norm_num [ldDist, Fin.sum_univ_three]⟩,
    fun _ ↦ by norm_num [ldDist],
    isIrreducibleGenerator_of_offDiag_pos (fun i j hij ↦ by simp [ldSymmGen, hij])
      (fun i ↦ by fin_cases i <;> norm_num [ldSymmGen, Fin.sum_univ_three]),
    isIrreducibleGenerator_of_offDiag_pos (fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all [ldNonrevGen, ldSymmGen, ldDist, ldVorticity] <;>
          norm_num)
      (fun i ↦ by fin_cases i <;>
        norm_num [ldNonrevGen, ldSymmGen, ldDist, ldVorticity, Fin.sum_univ_three]),
    isGeneratorDetailedBalance_iff.mpr fun x y hxy ↦ by
      simp [ldSymmGen, ldDist, hxy, Ne.symm hxy],
    isFiniteVorticityMatrix_iff.mpr
      ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [ldVorticity], by
        ext i; fin_cases i <;>
          norm_num [ldVorticity, Matrix.mulVec, dotProduct, Fin.sum_univ_three]⟩,
    fun _ _ ↦ rfl⟩
/-- Boundary counterexample on `Fin 3`: for $\mu = (1, 0, 0) \in \mathcal{P}(\mathrm{Fin}\,3)$,
$\Gamma u^\star \neq 0$, yet $I_G(\mu) = I_K(\mu) = 2 / 3$ since $(\Gamma u^\star)(0) = 0$. -/
theorem exists_boundary_counterexample_vorticity_strict :
    ∃ (G K Γ : Matrix (Fin 3) (Fin 3) ℝ) (π μ : Fin 3 → ℝ), IsProbDist π ∧ (∀ x, 0 < π x) ∧
      IsIrreducibleGenerator K ∧ IsIrreducibleGenerator G ∧ IsGeneratorDetailedBalance K π ∧
      IsFiniteVorticityMatrix Γ ∧ (∀ x y, G x y = K x y + (1 / (2 * π x)) * Γ x y) ∧
      IsProbDist μ ∧ Γ *ᵥ uStar π μ ≠ 0 ∧ dvRateFunction G μ = 2 / 3 ∧
      dvRateFunction K μ = 2 / 3 := by
  obtain ⟨hπ, hπ_pos, hK, hG, hdb, hΓ, hdec⟩ := ldFinThree_props
  have hμ := isProbDist_finThreeDelta 0
  have hne : ldVorticity *ᵥ uStar ldDist (finThreeDelta 0) ≠ 0 := fun h ↦ by
    have h1 := congrFun h 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, ldVorticity, uStar_apply, ldDist,
      finThreeDelta, Pi.zero_apply, Matrix.of_apply] at h1; norm_num at h1
  have hK_rate : dvRateFunction ldSymmGen (finThreeDelta 0) = 2 / 3 := by
    rw [dvRateFunction_eq_neg_quadForm_of_detailedBalance hK.1 hπ_pos hdb hμ.nonneg]
    simp only [Fin.sum_univ_three, uStar_apply, ldDist, ldSymmGen, finThreeDelta, Matrix.of_apply]
    norm_num; linear_combination (2 / 9 : ℝ) * (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3))
  have hG_le : dvRateFunction ldNonrevGen (finThreeDelta 0) ≤ 2 / 3 :=
    (dvRateFunction_le_neg_sum_diag hG.1.isMetzler hμ.nonneg).trans (by
      norm_num [ldNonrevGen, ldSymmGen, ldDist, ldVorticity, finThreeDelta, Fin.sum_univ_three])
  exact ⟨ldNonrevGen, ldSymmGen, ldVorticity, ldDist, finThreeDelta 0, hπ, hπ_pos, hK, hG, hdb,
    hΓ, hdec, hμ, hne, le_antisymm hG_le (hK_rate ▸ dvRateFunction_ge_of_vorticity_decomp
      hG.1.isMetzler hK.1 hπ_pos hdb hΓ.skew_symm hdec hμ.nonneg), hK_rate⟩
/-- Strictly positive three-state witness on `Fin 3`: all vorticity-decomposition hypotheses hold
with $\mu > 0$ everywhere and $I_K(\mu) < I_G(\mu)$. -/
theorem exists_interior_strict_vorticity_fin_three :
    ∃ (G K Γ : Matrix (Fin 3) (Fin 3) ℝ) (π μ : Fin 3 → ℝ), IsProbDist π ∧ (∀ x, 0 < π x) ∧
      IsIrreducibleGenerator K ∧ IsIrreducibleGenerator G ∧ IsGeneratorDetailedBalance K π ∧
      IsFiniteVorticityMatrix Γ ∧ (∀ x y, G x y = K x y + (1 / (2 * π x)) * Γ x y) ∧
      IsProbDist μ ∧ (∀ x, 0 < μ x) ∧ dvRateFunction K μ < dvRateFunction G μ := by
  obtain ⟨hπ, hπ_pos, hK, hG, hdb, hΓ, hdec⟩ := ldFinThree_props
  let μ : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 / 2 else if i = 1 then 1 / 3 else 1 / 6
  have hμ_pos : ∀ x, 0 < μ x := fun i ↦ by fin_cases i <;> norm_num [μ]
  have hμ : IsProbDist μ :=
    isProbDist_iff.mpr ⟨fun x ↦ (hμ_pos x).le, by norm_num [μ, Fin.sum_univ_three]⟩
  have hne : ldVorticity *ᵥ uStar ldDist μ ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, ldVorticity, uStar_apply, ldDist, μ,
      Pi.zero_apply, Matrix.of_apply] at h0; norm_num at h0
    linarith [inv_lt_one_of_one_lt₀ (Real.sqrt_one ▸
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (1 : ℝ) < 2))]
  exact ⟨ldNonrevGen, ldSymmGen, ldVorticity, ldDist, μ, hπ, hπ_pos, hK, hG, hdb, hΓ, hdec, hμ,
    hμ_pos, dvRateFunction_gt_of_pos_of_mulVec_uStar_ne_zero hG.1.isMetzler hK.1 hπ_pos hdb
      hΓ.skew_symm hdec hμ_pos hne⟩
end FinThreeWitnesses

end Papers.arxiv_1401_8087
