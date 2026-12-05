module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alp Arslan Kirac, "On the Riesz Basisness
   of Systems Composed of Root Functions of Periodic Boundary Value Problems", arXiv:1407.0216,
   https://arxiv.org/abs/1407.0216. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1407_0216.RieszBasis
public import Papers.arxiv_1407_0216.Spectral
public import TauCeti.LinearAlgebra.LinearPMap.DomainPow

import Mathlib.Algebra.DirectSum.Module
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.Analysis.Fredholm.Adjoint
import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
import TauCeti.LinearAlgebra.End.JordanChain.Basic

/-!
# Nonself-Adjoint Periodic and Antiperiodic Sturm–Liouville Operators: Normal Root Systems

Bari's theorem for $\ell^2$-perturbations of Hilbert bases, root functions, Jordan chains, and
normal systems of root functions (`SturmLiouville.IsNormalRootSystem`) for periodic and
antiperiodic Sturm–Liouville (Hill) operators on $L^2([0, 1]; \mathbb{C})$, together with
unconditional existence of normal root systems for all $q \in L^1([0, 1])$ and basic spectral
invariance properties for Alp Arslan Kıraç, *On the Riesz Basisness of Systems Composed of Root
Functions of Periodic Boundary Value Problems* (`arXiv:1407.0216v1`,
https://arxiv.org/abs/1407.0216).

## Main declarations

* `SturmLiouville.exists_isRieszBasis_of_summable_norm_sub_sq`: Bari's theorem in an arbitrary
  complete Hilbert space showing that a spanning family quadratically close to a `HilbertBasis` is
  automatically minimal and forms a Riesz basis.
* `SturmLiouville.IsRootFunction`, `SturmLiouville.isRootFunction_of_eigenpair`,
  `SturmLiouville.isRootFunction_of_associated`: genuine unbounded-operator root-function predicate
  $(L - \lambda I)^k \Psi = 0$ via `LinearPMap.domainPow` and `LinearPMap.subScalar`, together with
  eigenfunction ($k = 1$) and Jordan-chain associated-function ($k = 2$) constructors.
* `SturmLiouville.HasJordanChainAt`, `SturmLiouville.HasFiniteJordanChains`,
  `SturmLiouville.IsSimplePairAt`: two-dimensional high-frequency pair Jordan-chain and
  eigenvalue-simplicity predicates on `pairOperator ν q m`.
* `SturmLiouville.IsPairNormalBasis`, `SturmLiouville.IsNormalRootSystem`,
  `SturmLiouville.exists_isNormalRootSystem`: canonical definition of a normal system of root
  functions of $L_{q, (-1)^\nu}$ (`arXiv:1407.0216v1`, lines 159–162) and unconditional existence
  for every $q \in L^1([0, 1])$.

## Source correspondence

* Normal systems of root functions and Jordan chains (lines 159–162, 210–222):
  `SturmLiouville.IsRootFunction`, `SturmLiouville.HasJordanChainAt`,
  `SturmLiouville.HasFiniteJordanChains`, `SturmLiouville.IsSimplePairAt`,
  `SturmLiouville.IsPairNormalBasis`, `SturmLiouville.IsNormalRootSystem`,
  `SturmLiouville.exists_isNormalRootSystem`,
  `SturmLiouville.exists_isRieszBasis_of_summable_norm_sub_sq`.
-/

public section

noncomputable section

namespace Papers.arxiv_1407_0216.SturmLiouville

open Complex Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Real Topology lp

/-! ### Bari's $\ell^2$-perturbation theorem for Hilbert bases -/

/-- **Bari's theorem** for Hilbert spaces: if `b : HilbertBasis ι ℂ H` is an orthonormal Hilbert
basis of a complete Hilbert space `H` and `w : ι → H` has dense `ℂ`-linear span and satisfies
`∑' i, ‖w i - b i‖ ^ 2 < ∞`, then `1 + K : b i ↦ w i` is a Fredholm operator of index `0` with
dense (hence surjective) closed range, therefore invertible, and `w` is a Riesz basis of `H`. -/
theorem exists_isRieszBasis_of_summable_norm_sub_sq {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis ι ℂ H) {w : ι → H}
    (hdense : Dense (Submodule.span ℂ (Set.range w) : Set H))
    (hsum : Summable (fun i : ι ↦ ‖w i - b i‖ ^ 2)) :
    ∃ A B : ℝ, IsRieszBasis ℂ w A B := by
  have hmem : Memℓp (fun i : ι ↦ w i - b i) 2 := by
    refine memℓp_gen ?_
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hsum
  let d : ℓ²(ι, H) := ⟨fun i ↦ w i - b i, hmem⟩
  let K : H →L[ℂ] H := b.columnOperator d
  have hK_self : ∀ i : ι, K (b i) = w i - b i := fun i ↦ b.columnOperator_apply_self d i
  have hK_compact : IsCompactOperator K := b.isCompactOperator_columnOperator d
  let T : H →L[ℂ] H := 1 + K
  have hT_apply : ∀ i : ι, T (b i) = w i := fun i ↦ by
    change b i + K (b i) = w i
    rw [hK_self i, add_sub_cancel]
  have hT_fred : ContinuousLinearMap.IsFredholm T := TauCeti.isFredholm_one_add hK_compact
  have hT_idx : ContinuousLinearMap.index T = 0 :=
    ContinuousLinearMap.index_one_add_eq_zero hK_compact
  have hT_range : LinearMap.range (T : H →ₗ[ℂ] H) = ⊤ := by
    have hclosed : _root_.IsClosed (LinearMap.range (T : H →ₗ[ℂ] H) : Set H) :=
      hT_fred.isClosed_range
    have hle : Submodule.span ℂ (Set.range w) ≤ LinearMap.range (T : H →ₗ[ℂ] H) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨b i, hT_apply i⟩
    have htop : (Submodule.span ℂ (Set.range w)).topologicalClosure = ⊤ :=
      Submodule.dense_iff_topologicalClosure_eq_top.mp hdense
    exact top_unique
      (htop ▸ Submodule.topologicalClosure_minimal (Submodule.span ℂ (Set.range w)) hle hclosed)
  have hker_adj : LinearMap.ker (ContinuousLinearMap.adjoint T : H →ₗ[ℂ] H) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro y hy
    have horth : ∀ x : H, ⟪T x, y⟫_ℂ = 0 := fun x ↦ by
      rw [← ContinuousLinearMap.adjoint_inner_right]
      have hy' : ContinuousLinearMap.adjoint T y = 0 := hy
      rw [hy', inner_zero_right]
    obtain ⟨x, hx⟩ : y ∈ LinearMap.range (T : H →ₗ[ℂ] H) := hT_range ▸ Submodule.mem_top
    exact inner_self_eq_zero.mp (hx ▸ horth x)
  have hT_inv : T.IsInvertible :=
    hT_fred.isInvertible_of_index_eq_zero hT_idx (Or.inr hker_adj)
  obtain ⟨e, he⟩ := hT_inv
  have he_apply : ∀ i : ι, e (b i) = w i := fun i ↦ by
    have h1 := DFunLike.congr_fun he (b i)
    dsimp only [ContinuousLinearEquiv.coe_coe] at h1
    rw [h1, hT_apply]
  obtain ⟨A, B, hb_riesz⟩ := IsRieszBasis.of_hilbertBasis_cle b e
  have hfun : (fun i : ι ↦ e (b i)) = w := funext he_apply
  rw [hfun] at hb_riesz
  exact ⟨A, B, hb_riesz⟩

/-! ### Operator-theoretic root functions and Jordan chains -/

/-- Iterated application of a partial linear map `B : E →ₗ.[ℂ] E` on `B.domainPow k`. -/
def applyIter {E : Type*} [AddCommGroup E] [Module ℂ E] (B : E →ₗ.[ℂ] E) :
    ∀ (k : ℕ) (x : E), x ∈ B.domainPow k → E
  | 0, x, _ => x
  | k + 1, x, hx =>
    applyIter B k (B ⟨x, B.domainPow_succ_le_domain k hx⟩) (B.apply_mem_domainPow hx)

@[simp, grind =]
theorem applyIter_zero {E : Type*} [AddCommGroup E] [Module ℂ E] (B : E →ₗ.[ℂ] E) (x : E)
    (hx : x ∈ B.domainPow 0) : applyIter B 0 x hx = x := by
  rw [applyIter]

@[simp, grind =]
theorem applyIter_succ {E : Type*} [AddCommGroup E] [Module ℂ E] (B : E →ₗ.[ℂ] E) (k : ℕ)
    (x : E) (hx : x ∈ B.domainPow (k + 1)) :
    applyIter B (k + 1) x hx =
      applyIter B k (B ⟨x, B.domainPow_succ_le_domain k hx⟩) (B.apply_mem_domainPow hx) := by
  rw [applyIter]

private lemma applyIter_eq_of_invariant {E : Type*} [AddCommGroup E] [Module ℂ E]
    (B : E →ₗ.[ℂ] E) {M : Submodule ℂ E} (hdom : M ≤ B.domain)
    (T : M →ₗ[ℂ] M) (hT : ∀ v : M, (T v : E) = B ⟨(v : E), hdom v.2⟩) :
    ∀ (k : ℕ) (v : M), ∃ hv : (v : E) ∈ B.domainPow k,
      applyIter B k (v : E) hv = (((T ^ k) v : M) : E)
  | 0, v => ⟨by rw [LinearPMap.domainPow_zero]; exact Submodule.mem_top, applyIter_zero _ _ _⟩
  | k + 1, v => by
    obtain ⟨hTv, hrec⟩ := applyIter_eq_of_invariant B hdom T hT k (T v)
    have hv_dom : (v : E) ∈ B.domain := hdom v.2
    have hBv : B ⟨(v : E), hv_dom⟩ = (T v : E) := (hT v).symm
    have hv_pow : (v : E) ∈ B.domainPow (k + 1) := by
      rw [LinearPMap.mem_domainPow_succ]
      exact ⟨hv_dom, hBv ▸ hTv⟩
    refine ⟨hv_pow, ?_⟩
    rw [applyIter_succ]
    have hsub : B ⟨(v : E), B.domainPow_succ_le_domain k hv_pow⟩ = (T v : E) := hBv
    have hcongr : ∀ (y₁ y₂ : E) (h : y₁ = y₂) (h₁ : y₁ ∈ B.domainPow k)
        (h₂ : y₂ ∈ B.domainPow k), applyIter B k y₁ h₁ = applyIter B k y₂ h₂ := by
      rintro y _ rfl _ _; rfl
    rw [hcongr _ (T v : E) hsub _ hTv, hrec]
    change (((T ^ k) (T v) : M) : E) = (((T ^ (k + 1)) v : M) : E)
    rw [pow_add, pow_one, mul_apply_eq_comp]

/-- A vector $f \in L^2([0, 1]; \mathbb{C})$ is a **root function** (eigenfunction or associated
function) of `hillOperator q ε` if $f \ne 0$ and $(L_{q,\varepsilon} - \lambda I)^k f = 0$ for some
$\lambda \in \mathbb{C}$ and integer $k \ge 1$. -/
def IsRootFunction (q : ℝ → ℂ) (ε : ℂ) (f : HillSpace) : Prop :=
  f ≠ 0 ∧ ∃ (lam : ℂ) (k : ℕ), 1 ≤ k ∧
    ∃ hf : f ∈ (LinearPMap.subScalar (hillOperator q ε) lam).domainPow k,
      applyIter (LinearPMap.subScalar (hillOperator q ε) lam) k f hf = 0

theorem isRootFunction_def (q : ℝ → ℂ) (ε : ℂ) (f : HillSpace) :
    IsRootFunction q ε f =
      (f ≠ 0 ∧ ∃ (lam : ℂ) (k : ℕ), 1 ≤ k ∧
        ∃ hf : f ∈ (LinearPMap.subScalar (hillOperator q ε) lam).domainPow k,
          applyIter (LinearPMap.subScalar (hillOperator q ε) lam) k f hf = 0) := by rfl

@[simp, grind =]
theorem isRootFunction_iff {q : ℝ → ℂ} {ε : ℂ} {f : HillSpace} :
    IsRootFunction q ε f ↔
      f ≠ 0 ∧ ∃ (lam : ℂ) (k : ℕ), 1 ≤ k ∧
        ∃ hf : f ∈ (LinearPMap.subScalar (hillOperator q ε) lam).domainPow k,
          applyIter (LinearPMap.subScalar (hillOperator q ε) lam) k f hf = 0 := by rfl

/-- Every nonzero eigenfunction of `hillOperator q ε` is a root function ($k = 1$). -/
theorem isRootFunction_of_eigenpair {q : ℝ → ℂ} {ε lam : ℂ}
    (Ψ : (hillOperator q ε).domain) (hΨ_ne : (Ψ : HillSpace) ≠ 0)
    (hΨ : hillOperator q ε Ψ = lam • (Ψ : HillSpace)) :
    IsRootFunction q ε (Ψ : HillSpace) := by
  refine ⟨hΨ_ne, lam, 1, le_rfl, ?_⟩
  have hmem : (Ψ : HillSpace) ∈ (LinearPMap.subScalar (hillOperator q ε) lam).domainPow 1 := by
    rw [LinearPMap.domainPow_one, LinearPMap.subScalar_domain]
    exact Ψ.2
  refine ⟨hmem, ?_⟩
  rw [applyIter_succ, applyIter_zero, LinearPMap.subScalar_apply]
  have heq : (⟨(Ψ : HillSpace), _⟩ : (hillOperator q ε).domain) = Ψ := Subtype.ext rfl
  rw [heq, hΨ, sub_self]

/-- Every nonzero associated function $(L_{q,\varepsilon} - \lambda I) \Phi = \Psi$ above an
eigenfunction $(L_{q,\varepsilon} - \lambda I) \Psi = 0$ is a root function ($k = 2$). -/
theorem isRootFunction_of_associated {q : ℝ → ℂ} {ε lam : ℂ}
    (Ψ Φ : (hillOperator q ε).domain) (hΦ_ne : (Φ : HillSpace) ≠ 0)
    (hΨ : hillOperator q ε Ψ = lam • (Ψ : HillSpace))
    (hΦ : hillOperator q ε Φ - lam • (Φ : HillSpace) = (Ψ : HillSpace)) :
    IsRootFunction q ε (Φ : HillSpace) := by
  refine ⟨hΦ_ne, lam, 2, by omega, ?_⟩
  let B : HillSpace →ₗ.[ℂ] HillSpace := LinearPMap.subScalar (hillOperator q ε) lam
  have hΨ_B : B ⟨(Ψ : HillSpace), by rw [LinearPMap.subScalar_domain]; exact Ψ.2⟩ = 0 := by
    rw [LinearPMap.subScalar_apply]
    have heq : (⟨(Ψ : HillSpace), Ψ.2⟩ : (hillOperator q ε).domain) = Ψ := Subtype.ext rfl
    rw [heq, hΨ, sub_self]
  have hΦ_B : B ⟨(Φ : HillSpace), by rw [LinearPMap.subScalar_domain]; exact Φ.2⟩ =
      (Ψ : HillSpace) := by
    rw [LinearPMap.subScalar_apply]
    have heq : (⟨(Φ : HillSpace), Φ.2⟩ : (hillOperator q ε).domain) = Φ := Subtype.ext rfl
    rw [heq, hΦ]
  have hΨ_pow1 : (Ψ : HillSpace) ∈ B.domainPow 1 := by
    rw [LinearPMap.domainPow_one, LinearPMap.subScalar_domain]; exact Ψ.2
  have hΦ_pow2 : (Φ : HillSpace) ∈ B.domainPow 2 := by
    rw [LinearPMap.mem_domainPow_succ]
    exact ⟨by rw [LinearPMap.subScalar_domain]; exact Φ.2, hΦ_B ▸ hΨ_pow1⟩
  refine ⟨hΦ_pow2, ?_⟩
  rw [applyIter_succ, applyIter_succ, applyIter_zero]
  have h1 : B ⟨(Φ : HillSpace), B.domainPow_succ_le_domain 1 hΦ_pow2⟩ = (Ψ : HillSpace) := hΦ_B
  have h2 : (⟨B ⟨(Φ : HillSpace), B.domainPow_succ_le_domain 1 hΦ_pow2⟩,
      B.domainPow_succ_le_domain 0 (B.apply_mem_domainPow hΦ_pow2)⟩ : B.domain) =
      ⟨(Ψ : HillSpace), by rw [LinearPMap.subScalar_domain]; exact Ψ.2⟩ := Subtype.ext h1
  rw [h2, hΨ_B]

/-- Every nonzero generalized eigenvector of a spectral restriction
`spectralPartOnRange hC` is a root function of `hillOperator q ε`. -/
theorem isRootFunction_of_mem_maxGenEigenspace_spectralPartOnRange {q : ℝ → ℂ} {ε : ℂ}
    {W : Set ℂ} {C : TauCeti.Contour.Cycle}
    (hC : IsSpectralCycle (hillOperator q ε) W C) {lam : ℂ}
    {v : LinearMap.range (rieszProjection (hillOperator q ε) C).toLinearMap}
    (hv_ne : (v : HillSpace) ≠ 0)
    (hv : v ∈ Module.End.maxGenEigenspace (spectralPartOnRange hC).toLinearMap lam) :
    IsRootFunction q ε (v : HillSpace) := by
  rw [Module.End.mem_maxGenEigenspace] at hv
  obtain ⟨k, hk⟩ := hv
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp only [pow_zero, one_apply_eq_self] at hk
    exact absurd (congrArg Subtype.val hk) hv_ne
  let M := LinearMap.range (rieszProjection (hillOperator q ε) C).toLinearMap
  let B := LinearPMap.subScalar (hillOperator q ε) lam
  have hdom : M ≤ B.domain := by
    rw [LinearPMap.subScalar_domain]
    exact range_rieszProjection_le_domain hC
  let T : M →ₗ[ℂ] M := (spectralPartOnRange hC).toLinearMap - lam • 1
  have hT : ∀ w : M, (T w : HillSpace) = B ⟨(w : HillSpace), hdom w.2⟩ := fun w ↦ by
    change ((spectralPartOnRange hC w : HillSpace) - lam • (w : HillSpace)) = _
    rw [coe_spectralPartOnRange_apply hC w, LinearPMap.subScalar_apply]
  obtain ⟨hv_pow, hiter⟩ := applyIter_eq_of_invariant B hdom T hT k v
  refine ⟨hv_ne, lam, k, hk_pos, hv_pow, ?_⟩
  rw [hiter, hk, ZeroMemClass.coe_zero]

/-! ### High-frequency pair structure: simple pairs, Jordan chains, and normal pair bases -/

/-- The $m$-th spectral pair of $L_{q, (-1)^\nu}$ has a **Jordan chain** (i.e. `pairOperator ν q m`
is not diagonalizable: it has a single eigenvalue whose eigenspace is strictly smaller than the
two-dimensional pair subspace, equivalently has dimension $1$). -/
def HasJordanChainAt (ν : ℕ) (q : ℝ → ℂ) (m : ℕ) : Prop :=
  ∃ lam : ℂ, ∃ (u v : LinearMap.range
      (rieszProjection (hillOperator q ((-1 : ℂ) ^ ν)) (pairCycle ν q m)).toLinearMap),
    (v : HillSpace) ≠ 0 ∧
    pairOperator ν q m v = lam • v ∧
    (pairOperator ν q m - lam • 1) u = v

theorem hasJordanChainAt_def (ν : ℕ) (q : ℝ → ℂ) (m : ℕ) :
    HasJordanChainAt ν q m =
      (∃ lam : ℂ, ∃ (u v : LinearMap.range
          (rieszProjection (hillOperator q ((-1 : ℂ) ^ ν)) (pairCycle ν q m)).toLinearMap),
        (v : HillSpace) ≠ 0 ∧
        pairOperator ν q m v = lam • v ∧
        (pairOperator ν q m - lam • 1) u = v) := by rfl

/-- The operator $L_{q, (-1)^\nu}$ has **finitely many Jordan chains** at high frequency (`main.tex`
Theorem 2 ii–iii). -/
def HasFiniteJordanChains (ν : ℕ) (q : ℝ → ℂ) : Prop :=
  Set.Finite {m : ℕ | spectralThreshold ν q ≤ m ∧ HasJordanChainAt ν q m}

theorem hasFiniteJordanChains_def (ν : ℕ) (q : ℝ → ℂ) :
    HasFiniteJordanChains ν q =
      Set.Finite {m : ℕ | spectralThreshold ν q ≤ m ∧ HasJordanChainAt ν q m} := by rfl

@[simp, grind =]
theorem hasFiniteJordanChains_iff {ν : ℕ} {q : ℝ → ℂ} :
    HasFiniteJordanChains ν q ↔
      Set.Finite {m : ℕ | spectralThreshold ν q ≤ m ∧ HasJordanChainAt ν q m} := by rfl

/-- Eventual absence of Jordan chains is equivalent to `HasFiniteJordanChains`. -/
theorem hasFiniteJordanChains_iff_eventually {ν : ℕ} {q : ℝ → ℂ} :
    HasFiniteJordanChains ν q ↔ ∀ᶠ m in Filter.atTop, ¬ HasJordanChainAt ν q m := by
  rw [hasFiniteJordanChains_iff]
  constructor
  · intro hfin
    obtain ⟨N, hN⟩ := hfin.bddAbove
    filter_upwards [Filter.eventually_ge_atTop (max (spectralThreshold ν q) (N + 1))] with m hm hJ
    have hm_le : m ≤ N := hN ⟨(le_max_left _ _).trans hm, hJ⟩
    have hm_gt : N + 1 ≤ m := (le_max_right _ _).trans hm
    omega
  · intro hev
    rw [Filter.Eventually, Filter.mem_atTop_sets] at hev
    obtain ⟨N, hN⟩ := hev
    refine (Set.finite_lt_nat N).subset fun m ⟨_, hJ⟩ ↦ ?_
    change m < N
    by_contra hge
    exact hN m (not_lt.mp hge) hJ

/-- The $m$-th spectral pair of $L_{q, (-1)^\nu}$ consists of **two distinct simple eigenvalues**
(`main.tex` Theorem 2 ii). -/
def IsSimplePairAt (ν : ℕ) (q : ℝ → ℂ) (m : ℕ) : Prop :=
  ∃ lam₁ lam₂ : ℂ, lam₁ ≠ lam₂ ∧
    Module.End.HasEigenvalue (pairOperator ν q m).toLinearMap lam₁ ∧
    Module.End.HasEigenvalue (pairOperator ν q m).toLinearMap lam₂

theorem isSimplePairAt_def (ν : ℕ) (q : ℝ → ℂ) (m : ℕ) :
    IsSimplePairAt ν q m =
      (∃ lam₁ lam₂ : ℂ, lam₁ ≠ lam₂ ∧
        Module.End.HasEigenvalue (pairOperator ν q m).toLinearMap lam₁ ∧
        Module.End.HasEigenvalue (pairOperator ν q m).toLinearMap lam₂) := by rfl

@[simp, grind =]
theorem isSimplePairAt_iff {ν : ℕ} {q : ℝ → ℂ} {m : ℕ} :
    IsSimplePairAt ν q m ↔
      ∃ lam₁ lam₂ : ℂ, lam₁ ≠ lam₂ ∧
        Module.End.HasEigenvalue (pairOperator ν q m).toLinearMap lam₁ ∧
        Module.End.HasEigenvalue (pairOperator ν q m).toLinearMap lam₂ := by rfl

/-- Canonical **normal pair basis** $(\Psi_{m, 0}, \Psi_{m, 1})$ of the two-dimensional spectral
subspace `range (pairProjection ν q m)` (`arXiv:1407.0216v1`, lines 159–162):
1. Either $(\Psi_{m, 0}, \Psi_{m, 1})$ are two unit eigenfunctions of $L_{q, (-1)^\nu}$ spanning
   `range (pairProjection ν q m)` with distinct eigenvalues $\lambda_{m,0} \ne \lambda_{m,1}$,
2. Or $\lambda_{m,0} = \lambda_{m,1}$ has geometric multiplicity $2$ and $(\Psi_{m,0}, \Psi_{m,1})$
   are two mutually orthogonal unit eigenfunctions spanning `range (pairProjection ν q m)`,
3. Or $\lambda_{m,0} = \lambda_{m,1}$ has geometric multiplicity $1$, $\Psi_{m,0}$ is a unit
   eigenfunction, and $\Psi_{m,1} \in \mathrm{range}(P_m)$ is the associated function satisfying
   $(L - \lambda_{m,0}) \Psi_{m,1} = \Psi_{m,0}$ and $\langle \Psi_{m,0}, \Psi_{m,1} \rangle = 0$.
-/
def IsPairNormalBasis (ν : ℕ) (q : ℝ → ℂ) (m : ℕ) (Ψ₀ Ψ₁ : HillSpace) : Prop :=
  LinearIndependent ℂ ![Ψ₀, Ψ₁] ∧
  Submodule.span ℂ ({Ψ₀, Ψ₁} : Set HillSpace) =
    LinearMap.range (pairProjection ν q m).toLinearMap ∧
  ((∃ (lam₀ lam₁ : ℂ) (h₀ : Ψ₀ ∈ (hillOperator q ((-1 : ℂ) ^ ν)).domain)
        (h₁ : Ψ₁ ∈ (hillOperator q ((-1 : ℂ) ^ ν)).domain),
      lam₀ ≠ lam₁ ∧ ‖Ψ₀‖ = 1 ∧ ‖Ψ₁‖ = 1 ∧
      hillOperator q ((-1 : ℂ) ^ ν) ⟨Ψ₀, h₀⟩ = lam₀ • Ψ₀ ∧
      hillOperator q ((-1 : ℂ) ^ ν) ⟨Ψ₁, h₁⟩ = lam₁ • Ψ₁) ∨
    (∃ (lam : ℂ) (h₀ : Ψ₀ ∈ (hillOperator q ((-1 : ℂ) ^ ν)).domain)
        (h₁ : Ψ₁ ∈ (hillOperator q ((-1 : ℂ) ^ ν)).domain),
      ‖Ψ₀‖ = 1 ∧ ‖Ψ₁‖ = 1 ∧ ⟪Ψ₀, Ψ₁⟫_ℂ = 0 ∧
      hillOperator q ((-1 : ℂ) ^ ν) ⟨Ψ₀, h₀⟩ = lam • Ψ₀ ∧
      hillOperator q ((-1 : ℂ) ^ ν) ⟨Ψ₁, h₁⟩ = lam • Ψ₁) ∨
    (∃ (lam : ℂ) (h₀ : Ψ₀ ∈ (hillOperator q ((-1 : ℂ) ^ ν)).domain)
        (h₁ : Ψ₁ ∈ (hillOperator q ((-1 : ℂ) ^ ν)).domain),
      ‖Ψ₀‖ = 1 ∧ ⟪Ψ₀, Ψ₁⟫_ℂ = 0 ∧
      hillOperator q ((-1 : ℂ) ^ ν) ⟨Ψ₀, h₀⟩ = lam • Ψ₀ ∧
      hillOperator q ((-1 : ℂ) ^ ν) ⟨Ψ₁, h₁⟩ - lam • Ψ₁ = Ψ₀))

theorem isPairNormalBasis_def (ν : ℕ) (q : ℝ → ℂ) (m : ℕ) (Ψ₀ Ψ₁ : HillSpace) :
    IsPairNormalBasis ν q m Ψ₀ Ψ₁ =
      (LinearIndependent ℂ ![Ψ₀, Ψ₁] ∧
      Submodule.span ℂ ({Ψ₀, Ψ₁} : Set HillSpace) =
        LinearMap.range (pairProjection ν q m).toLinearMap ∧
      ((∃ (lam₀ lam₁ : ℂ) (h₀ : Ψ₀ ∈ (hillOperator q ((-1 : ℂ) ^ ν)).domain)
            (h₁ : Ψ₁ ∈ (hillOperator q ((-1 : ℂ) ^ ν)).domain),
          lam₀ ≠ lam₁ ∧ ‖Ψ₀‖ = 1 ∧ ‖Ψ₁‖ = 1 ∧
          hillOperator q ((-1 : ℂ) ^ ν) ⟨Ψ₀, h₀⟩ = lam₀ • Ψ₀ ∧
          hillOperator q ((-1 : ℂ) ^ ν) ⟨Ψ₁, h₁⟩ = lam₁ • Ψ₁) ∨
        (∃ (lam : ℂ) (h₀ : Ψ₀ ∈ (hillOperator q ((-1 : ℂ) ^ ν)).domain)
            (h₁ : Ψ₁ ∈ (hillOperator q ((-1 : ℂ) ^ ν)).domain),
          ‖Ψ₀‖ = 1 ∧ ‖Ψ₁‖ = 1 ∧ ⟪Ψ₀, Ψ₁⟫_ℂ = 0 ∧
          hillOperator q ((-1 : ℂ) ^ ν) ⟨Ψ₀, h₀⟩ = lam • Ψ₀ ∧
          hillOperator q ((-1 : ℂ) ^ ν) ⟨Ψ₁, h₁⟩ = lam • Ψ₁) ∨
        (∃ (lam : ℂ) (h₀ : Ψ₀ ∈ (hillOperator q ((-1 : ℂ) ^ ν)).domain)
            (h₁ : Ψ₁ ∈ (hillOperator q ((-1 : ℂ) ^ ν)).domain),
          ‖Ψ₀‖ = 1 ∧ ⟪Ψ₀, Ψ₁⟫_ℂ = 0 ∧
          hillOperator q ((-1 : ℂ) ^ ν) ⟨Ψ₀, h₀⟩ = lam • Ψ₀ ∧
          hillOperator q ((-1 : ℂ) ^ ν) ⟨Ψ₁, h₁⟩ - lam • Ψ₁ = Ψ₀))) := by rfl

/-- Canonical **normal system of root functions** (`arXiv:1407.0216v1`, lines 159–162) of
`hillOperator q ((-1) ^ ν)`: an indexed family of root functions partitioned into a basis of a
low-frequency cumulative spectral subspace `range (cumulativeProjection ν q N₀)` for some
$N_0 \ge \mathrm{spectralThreshold}\,\nu\,q$ and normal pair bases `(Ψ_{m, 0}, Ψ_{m, 1})` of
`range (pairProjection ν q m)` for all $m > N_0$. -/
structure IsNormalRootSystem (ν : ℕ) (q : ℝ → ℂ) {ι : Type*} (Φ : ι → HillSpace) : Prop where
  /-- Every vector in the system is a genuine root function of $L_{q, (-1)^\nu}$. -/
  isRoot : ∀ i : ι, IsRootFunction q ((-1 : ℂ) ^ ν) (Φ i)
  /-- Cutoff threshold $N_0$, together with an equivalence partitioning `ι` into
  `Fin (2 * N₀ + 1 + ν)` (low frequencies) and `{m : ℕ // N₀ < m} × Fin 2` (high-frequency pairs),
  forming a basis on `range (cumulativeProjection ν q N₀)` and `IsPairNormalBasis` on each pair
  $m > N_0$. -/
  decomp : ∃ (N₀ : ℕ) (σ : Fin (2 * N₀ + 1 + ν) ⊕ ({m : ℕ // N₀ < m} × Fin 2) ≃ ι),
    spectralThreshold ν q ≤ N₀ ∧
    LinearIndependent ℂ (fun j : Fin (2 * N₀ + 1 + ν) ↦ Φ (σ (Sum.inl j))) ∧
    Submodule.span ℂ (Set.range fun j : Fin (2 * N₀ + 1 + ν) ↦ Φ (σ (Sum.inl j))) =
      LinearMap.range (cumulativeProjection ν q N₀).toLinearMap ∧
    ∀ m : {m : ℕ // N₀ < m},
      IsPairNormalBasis ν q m.1 (Φ (σ (Sum.inr (m, 0)))) (Φ (σ (Sum.inr (m, 1))))

/-! ### Structural properties of `IsPairNormalBasis` and `IsNormalRootSystem` -/

private lemma span_pair_eq_range_fin2 {E : Type*} [AddCommGroup E] [Module ℂ E] (u v : E) :
    Submodule.span ℂ ({u, v} : Set E) = Submodule.span ℂ (Set.range ![u, v]) := by
  congr 1
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  tauto

/-- Both vectors in an `IsPairNormalBasis` are root functions of `hillOperator q ((-1) ^ ν)`. -/
theorem IsPairNormalBasis.isRootFunction {ν m : ℕ} {q : ℝ → ℂ} {Ψ₀ Ψ₁ : HillSpace}
    (h : IsPairNormalBasis ν q m Ψ₀ Ψ₁) :
    IsRootFunction q ((-1 : ℂ) ^ ν) Ψ₀ ∧ IsRootFunction q ((-1 : ℂ) ^ ν) Ψ₁ := by
  have h0_ne : Ψ₀ ≠ 0 := by
    have hli := h.1.ne_zero (0 : Fin 2)
    simpa using hli
  have h1_ne : Ψ₁ ≠ 0 := by
    have hli := h.1.ne_zero (1 : Fin 2)
    simpa using hli
  rcases h.2.2 with ⟨lam₀, lam₁, hd₀, hd₁, _, _, _, he₀, he₁⟩ |
      ⟨lam, hd₀, hd₁, _, _, _, he₀, he₁⟩ |
      ⟨lam, hd₀, hd₁, _, _, he₀, he₁⟩
  · exact ⟨isRootFunction_of_eigenpair ⟨Ψ₀, hd₀⟩ h0_ne he₀,
      isRootFunction_of_eigenpair ⟨Ψ₁, hd₁⟩ h1_ne he₁⟩
  · exact ⟨isRootFunction_of_eigenpair ⟨Ψ₀, hd₀⟩ h0_ne he₀,
      isRootFunction_of_eigenpair ⟨Ψ₁, hd₁⟩ h1_ne he₁⟩
  · exact ⟨isRootFunction_of_eigenpair ⟨Ψ₀, hd₀⟩ h0_ne he₀,
      isRootFunction_of_associated ⟨Ψ₀, hd₀⟩ ⟨Ψ₁, hd₁⟩ h1_ne he₀ he₁⟩

/-- Classification of the branches of `IsPairNormalBasis`:
1. Branch 1 holds iff `IsSimplePairAt ν q m` (and `¬ HasJordanChainAt ν q m`),
2. Branch 3 holds iff `HasJordanChainAt ν q m` (and `¬ IsSimplePairAt ν q m`),
3. In Branch 1 or Branch 2, `¬ HasJordanChainAt ν q m`. -/
theorem IsPairNormalBasis.hasJordanChainAt_iff_branch3 {ν : ℕ} (hν : ν = 0 ∨ ν = 1)
    {q : ℝ → ℂ} (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) {m : ℕ}
    (hm : spectralThreshold ν q ≤ m) {Ψ₀ Ψ₁ : HillSpace}
    (h : IsPairNormalBasis ν q m Ψ₀ Ψ₁) :
    (HasJordanChainAt ν q m ↔
      ∃ (lam : ℂ) (h₀ : Ψ₀ ∈ (hillOperator q ((-1 : ℂ) ^ ν)).domain)
          (h₁ : Ψ₁ ∈ (hillOperator q ((-1 : ℂ) ^ ν)).domain),
        ‖Ψ₀‖ = 1 ∧ ⟪Ψ₀, Ψ₁⟫_ℂ = 0 ∧
        hillOperator q ((-1 : ℂ) ^ ν) ⟨Ψ₀, h₀⟩ = lam • Ψ₀ ∧
        hillOperator q ((-1 : ℂ) ^ ν) ⟨Ψ₁, h₁⟩ - lam • Ψ₁ = Ψ₀) ∧
    (IsSimplePairAt ν q m ↔
      ∃ (lam₀ lam₁ : ℂ) (h₀ : Ψ₀ ∈ (hillOperator q ((-1 : ℂ) ^ ν)).domain)
          (h₁ : Ψ₁ ∈ (hillOperator q ((-1 : ℂ) ^ ν)).domain),
        lam₀ ≠ lam₁ ∧ ‖Ψ₀‖ = 1 ∧ ‖Ψ₁‖ = 1 ∧
        hillOperator q ((-1 : ℂ) ^ ν) ⟨Ψ₀, h₀⟩ = lam₀ • Ψ₀ ∧
        hillOperator q ((-1 : ℂ) ^ ν) ⟨Ψ₁, h₁⟩ = lam₁ • Ψ₁) := by
  let V := LinearMap.range
    (rieszProjection (hillOperator q ((-1 : ℂ) ^ ν)) (pairCycle ν q m)).toLinearMap
  have hV_eq : LinearMap.range (pairProjection ν q m).toLinearMap = V := by rw [pairProjection_def]
  have hΨ₀_mem : Ψ₀ ∈ V := hV_eq ▸ h.2.1 ▸ Submodule.subset_span (Set.mem_insert Ψ₀ _)
  have hΨ₁_mem : Ψ₁ ∈ V :=
    hV_eq ▸ h.2.1 ▸ Submodule.subset_span (Set.mem_insert_of_mem Ψ₀ (Set.mem_singleton Ψ₁))
  let v₀ : V := ⟨Ψ₀, hΨ₀_mem⟩
  let v₁ : V := ⟨Ψ₁, hΨ₁_mem⟩
  have hspan_V : ∀ w : V, ∃ c₀ c₁ : ℂ, w = c₀ • v₀ + c₁ • v₁ := fun w ↦ by
    have hw : (w : HillSpace) ∈ Submodule.span ℂ ({Ψ₀, Ψ₁} : Set HillSpace) := by
      rw [h.2.1, hV_eq]; exact w.2
    rw [Submodule.mem_span_pair] at hw
    obtain ⟨c₀, c₁, hcw⟩ := hw
    exact ⟨c₀, c₁, Subtype.ext hcw.symm⟩
  have hnoJ_of_eigen : ∀ (lam₀ lam₁ : ℂ)
      (h₀ : Ψ₀ ∈ (hillOperator q ((-1 : ℂ) ^ ν)).domain)
      (h₁ : Ψ₁ ∈ (hillOperator q ((-1 : ℂ) ^ ν)).domain),
      hillOperator q ((-1 : ℂ) ^ ν) ⟨Ψ₀, h₀⟩ = lam₀ • Ψ₀ →
      hillOperator q ((-1 : ℂ) ^ ν) ⟨Ψ₁, h₁⟩ = lam₁ • Ψ₁ →
      ¬ HasJordanChainAt ν q m := fun lam₀ lam₁ h₀ h₁ he₀ he₁ ⟨μ, u, v, hv_ne, hv_eq, hu_eq⟩ ↦ by
    have hv₀_op : pairOperator ν q m v₀ = lam₀ • v₀ :=
      (pairOperator_apply_eq_smul_iff hν hq hm v₀ lam₀).mpr he₀
    have hv₁_op : pairOperator ν q m v₁ = lam₁ • v₁ :=
      (pairOperator_apply_eq_smul_iff hν hq hm v₁ lam₁).mpr he₁
    obtain ⟨a₀, a₁, rfl⟩ := hspan_V u
    obtain ⟨b₀, b₁, hvb⟩ := hspan_V v
    have hu_calc : (pairOperator ν q m - μ • 1) (a₀ • v₀ + a₁ • v₁) =
        (a₀ * (lam₀ - μ)) • v₀ + (a₁ * (lam₁ - μ)) • v₁ := by
      simp only [map_add, map_smul, sub_apply, smul_apply, one_apply_eq_self, hv₀_op, hv₁_op]
      module
    have hv_calc : pairOperator ν q m v - μ • v =
        (b₀ * (lam₀ - μ)) • v₀ + (b₁ * (lam₁ - μ)) • v₁ := by
      rw [hvb]
      simp only [map_add, map_smul, hv₀_op, hv₁_op]
      module
    have hv_zero : pairOperator ν q m v - μ • v = 0 := sub_eq_zero.mpr hv_eq
    rw [hv_zero] at hv_calc
    have hli_V : LinearIndependent ℂ ![v₀, v₁] := by
      have hcomp : ((V.subtype : V →ₗ[ℂ] HillSpace) ∘ ![v₀, v₁]) = ![Ψ₀, Ψ₁] := by
        ext i; fin_cases i <;> rfl
      exact LinearIndependent.of_comp V.subtype (hcomp ▸ h.1)
    have hcoeff_eq : ∀ x₀ x₁ y₀ y₁ : ℂ, x₀ • v₀ + x₁ • v₁ = y₀ • v₀ + y₁ • v₁ →
        x₀ = y₀ ∧ x₁ = y₁ := fun x₀ x₁ y₀ y₁ heq ↦ by
      have hlin : (x₀ - y₀) • ![v₀, v₁] 0 + (x₁ - y₁) • ![v₀, v₁] 1 = 0 := by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_smul]
        rw [← add_sub_add_comm, heq, sub_self]
      have hsum : ∑ i : Fin 2, (![x₀ - y₀, x₁ - y₁] i) • (![v₀, v₁] i) = 0 := by
        simpa [Fin.sum_univ_two] using hlin
      have h0 := Fintype.linearIndependent_iff.mp hli_V ![x₀ - y₀, x₁ - y₁] hsum
      exact ⟨sub_eq_zero.mp (by simpa using h0 0), sub_eq_zero.mp (by simpa using h0 1)⟩
    obtain ⟨hb₀_eq, hb₁_eq⟩ := hcoeff_eq (a₀ * (lam₀ - μ)) (a₁ * (lam₁ - μ)) b₀ b₁
      (hu_eq.symm.trans hu_calc |>.symm.trans hvb)
    obtain ⟨hz₀, hz₁⟩ := hcoeff_eq (b₀ * (lam₀ - μ)) (b₁ * (lam₁ - μ)) (0 : ℂ) (0 : ℂ)
      (hv_calc.symm.trans (by rw [zero_smul, zero_smul, add_zero]))
    have hb₀_zero : b₀ = 0 := by
      rcases mul_eq_zero.mp hz₀ with h0 | h0
      · exact h0
      · rw [← hb₀_eq, h0, mul_zero]
    have hb₁_zero : b₁ = 0 := by
      rcases mul_eq_zero.mp hz₁ with h0 | h0
      · exact h0
      · rw [← hb₁_eq, h0, mul_zero]
    apply hv_ne
    rw [hvb, hb₀_zero, hb₁_zero, zero_smul, zero_smul, add_zero, ZeroMemClass.coe_zero]
  have hnoS_of_eq : ∀ (lam : ℂ)
      (h₀ : Ψ₀ ∈ (hillOperator q ((-1 : ℂ) ^ ν)).domain)
      (h₁ : Ψ₁ ∈ (hillOperator q ((-1 : ℂ) ^ ν)).domain),
      hillOperator q ((-1 : ℂ) ^ ν) ⟨Ψ₀, h₀⟩ = lam • Ψ₀ →
      (hillOperator q ((-1 : ℂ) ^ ν) ⟨Ψ₁, h₁⟩ = lam • Ψ₁ ∨
        hillOperator q ((-1 : ℂ) ^ ν) ⟨Ψ₁, h₁⟩ - lam • Ψ₁ = Ψ₀) →
      ¬ IsSimplePairAt ν q m := fun lam h₀ h₁ he₀ he₁ ⟨μ₁, μ₂, hne, hμ₁, hμ₂⟩ ↦ by
    let N : Module.End ℂ V := (pairOperator ν q m).toLinearMap - lam • 1
    have hv₀_op : N v₀ = 0 := by
      change pairOperator ν q m v₀ - lam • v₀ = 0
      rw [(pairOperator_apply_eq_smul_iff hν hq hm v₀ lam).mpr he₀, sub_self]
    have hv₁_sq : (N ^ 2) v₁ = 0 := by
      rw [sq, mul_apply_eq_comp]
      rcases he₁ with he₁_eig | he₁_ass
      · have hv₁_0 : N v₁ = 0 := by
          change pairOperator ν q m v₁ - lam • v₁ = 0
          rw [(pairOperator_apply_eq_smul_iff hν hq hm v₁ lam).mpr he₁_eig, sub_self]
        rw [hv₁_0, map_zero]
      · have hv₁_1 : N v₁ = v₀ := by
          change (pairOperator ν q m - lam • 1) v₁ = v₀
          exact (pairOperator_sub_smul_apply_eq_iff hν hq hm v₁ v₀ lam).mpr he₁_ass
        rw [hv₁_1, hv₀_op]
    have hnil : ∀ w : V, (N ^ 2) w = 0 := fun w ↦ by
      obtain ⟨c₀, c₁, rfl⟩ := hspan_V w
      rw [map_add, map_smul, map_smul, hv₁_sq, sq, mul_apply_eq_comp, hv₀_op,
        map_zero, smul_zero, smul_zero, add_zero]
    have heig_eq : ∀ μ : ℂ, Module.End.HasEigenvalue (pairOperator ν q m).toLinearMap μ →
        μ = lam := fun μ hμ ↦ by
      obtain ⟨w, hw_mem, hw_ne⟩ := hμ.exists_hasEigenvector
      rw [Module.End.mem_eigenspace_iff] at hw_mem
      have h1 : N w = (μ - lam) • w := by
        change (pairOperator ν q m).toLinearMap w - lam • w = (μ - lam) • w
        rw [hw_mem, sub_smul]
      have h2 : (N ^ 2) w = ((μ - lam) ^ 2) • w := by
        rw [sq, mul_apply_eq_comp, h1, map_smul, h1, smul_smul, sq]
      rw [hnil w] at h2
      have h0 : (μ - lam) ^ 2 = 0 := (smul_eq_zero.mp h2.symm).resolve_right hw_ne
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)
    exact hne ((heig_eq μ₁ hμ₁).trans (heig_eq μ₂ hμ₂).symm)
  refine ⟨⟨fun hJ ↦ ?_, ?_⟩, ⟨fun hS ↦ ?_, ?_⟩⟩
  · rcases h.2.2 with ⟨lam₀, lam₁, h₀, h₁, _, _, _, he₀, he₁⟩ |
        ⟨lam, h₀, h₁, _, _, _, he₀, he₁⟩ | h3
    · exact absurd hJ (hnoJ_of_eigen lam₀ lam₁ h₀ h₁ he₀ he₁)
    · exact absurd hJ (hnoJ_of_eigen lam lam h₀ h₁ he₀ he₁)
    · exact h3
  · rintro ⟨lam, h₀, h₁, hnorm₀, _, he₀, he₁⟩
    refine ⟨lam, v₁, v₀, ?_, (pairOperator_apply_eq_smul_iff hν hq hm v₀ lam).mpr he₀,
      (pairOperator_sub_smul_apply_eq_iff hν hq hm v₁ v₀ lam).mpr he₁⟩
    exact norm_ne_zero_iff.mp (by change ‖Ψ₀‖ ≠ 0; rw [hnorm₀]; exact one_ne_zero)
  · rcases h.2.2 with h1 | ⟨lam, h₀, h₁, _, _, _, he₀, he₁⟩ | ⟨lam, h₀, h₁, _, _, he₀, he₁⟩
    · exact h1
    · exact absurd hS (hnoS_of_eq lam h₀ h₁ he₀ (Or.inl he₁))
    · exact absurd hS (hnoS_of_eq lam h₀ h₁ he₀ (Or.inr he₁))
  · rintro ⟨lam₀, lam₁, h₀, h₁, hne, hnorm₀, hnorm₁, he₀, he₁⟩
    refine ⟨lam₀, lam₁, hne, ?_, ?_⟩
    · refine Module.End.hasEigenvalue_of_hasEigenvector (x := v₀) ⟨?_, ?_⟩
      · rw [Module.End.mem_eigenspace_iff]
        exact (pairOperator_apply_eq_smul_iff hν hq hm v₀ lam₀).mpr he₀
      · intro hv0
        have : Ψ₀ = 0 := congrArg Subtype.val hv0
        rw [this, norm_zero] at hnorm₀
        exact zero_ne_one hnorm₀
    · refine Module.End.hasEigenvalue_of_hasEigenvector (x := v₁) ⟨?_, ?_⟩
      · rw [Module.End.mem_eigenspace_iff]
        exact (pairOperator_apply_eq_smul_iff hν hq hm v₁ lam₁).mpr he₁
      · intro hv1
        have : Ψ₁ = 0 := congrArg Subtype.val hv1
        rw [this, norm_zero] at hnorm₁
        exact zero_ne_one hnorm₁

/-! ### Unconditional existence of normal systems of root functions -/

private lemma exists_root_basis_of_spectralCycle {q : ℝ → ℂ} {ε : ℂ} {W : Set ℂ}
    {C : TauCeti.Contour.Cycle} (hC : IsSpectralCycle (hillOperator q ε) W C) {d : ℕ}
    (hfin : Module.Finite ℂ
      (LinearMap.range (rieszProjection (hillOperator q ε) C).toLinearMap))
    (hrank : Module.finrank ℂ
      (LinearMap.range (rieszProjection (hillOperator q ε) C).toLinearMap) = d) :
    ∃ b : Fin d → HillSpace,
      (∀ j : Fin d, IsRootFunction q ε (b j)) ∧
      LinearIndependent ℂ b ∧
      Submodule.span ℂ (Set.range b) =
        LinearMap.range (rieszProjection (hillOperator q ε) C).toLinearMap := by
  classical
  let M := LinearMap.range (rieszProjection (hillOperator q ε) C).toLinearMap
  have : Module.Finite ℂ M := hfin
  let f : Module.End ℂ M := (spectralPartOnRange hC).toLinearMap
  have htop : ⨆ μ : ℂ, f.maxGenEigenspace μ = ⊤ := Module.End.iSup_maxGenEigenspace_eq_top f
  -- Extract a finite spanning set of generalized eigenvectors and thin to a basis!
  let B₀ := Module.finBasisOfFinrankEq ℂ M hrank
  have hmem_iSup : ∀ j : Fin d, B₀ j ∈ ⨆ μ : ℂ, f.maxGenEigenspace μ := fun j ↦
    htop ▸ Submodule.mem_top
  have hex_finset : ∃ S : Finset ℂ, (⨆ μ ∈ S, f.maxGenEigenspace μ) = ⊤ := by
    choose g hg_mem hg_sum using fun j : Fin d ↦
      (Submodule.mem_iSup_iff_exists_finsupp _ _).mp (hmem_iSup j)
    let S : Finset ℂ := Finset.univ.biUnion fun j ↦ (g j).support
    refine ⟨S, ?_⟩
    rw [← top_le_iff, ← B₀.span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [← hg_sum j, Finsupp.sum]
    refine Submodule.sum_mem _ fun μ hμ ↦ ?_
    have hμS : μ ∈ S := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hμ⟩
    exact le_iSup₂ (f := fun c (_ : c ∈ S) ↦ f.maxGenEigenspace c) μ hμS (hg_mem j μ)
  obtain ⟨S, hS_top⟩ := hex_finset
  -- Take a basis of each `f.maxGenEigenspace μ` for `μ ∈ S` and combine via `DirectSum.IsInternal`!
  let S' := S.filter fun μ ↦ f.maxGenEigenspace μ ≠ ⊥
  have hS'_top : (⨆ μ ∈ S', f.maxGenEigenspace μ) = ⊤ := by
    rw [← hS_top]
    refine le_antisymm (iSup₂_mono' fun μ hμ ↦ ⟨μ, (Finset.mem_filter.mp hμ).1, le_rfl⟩) ?_
    refine iSup₂_le fun μ hμ ↦ ?_
    by_cases hbot : f.maxGenEigenspace μ = ⊥
    · rw [hbot]; exact bot_le
    · exact le_iSup₂ (f := fun c (_ : c ∈ S') ↦ f.maxGenEigenspace c) μ
        (Finset.mem_filter.mpr ⟨hμ, hbot⟩)
  have hindep : iSupIndep (fun μ : S' ↦ f.maxGenEigenspace μ.1) :=
    (f.independent_maxGenEigenspace).comp Subtype.val_injective
  have hspan_S' : (⨆ μ : S', f.maxGenEigenspace μ.1) = ⊤ := by
    rw [← hS'_top, iSup_subtype]
  have hint : DirectSum.IsInternal (fun μ : S' ↦ f.maxGenEigenspace μ.1) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hindep hspan_S'
  let b_part : ∀ μ : S', Module.Basis (Fin (Module.finrank ℂ (f.maxGenEigenspace μ.1))) ℂ
      (f.maxGenEigenspace μ.1) :=
    fun μ ↦ Module.finBasis ℂ (f.maxGenEigenspace μ.1)
  let B_all : Module.Basis (Σ μ : S', Fin (Module.finrank ℂ (f.maxGenEigenspace μ.1))) ℂ M :=
    hint.collectedBasis b_part
  have hcard : Fintype.card (Σ μ : S', Fin (Module.finrank ℂ (f.maxGenEigenspace μ.1))) = d := by
    rw [← hrank, Module.finrank_eq_card_basis B_all]
  let eqv := Fintype.equivFinOfCardEq hcard
  let B_fin : Module.Basis (Fin d) ℂ M := B_all.reindex eqv
  refine ⟨fun j ↦ (B_fin j : HillSpace), fun j ↦ ?_, ?_, ?_⟩
  · let p := eqv.symm j
    have hval : B_fin j = (b_part p.1 p.2 : M) := by
      simp only [B_fin, Module.Basis.reindex_apply, B_all, p,
        DirectSum.IsInternal.collectedBasis_coe]
    have hne : (B_fin j : HillSpace) ≠ 0 := by
      intro h0
      exact B_fin.ne_zero j (Subtype.ext h0)
    have hmem_gen : B_fin j ∈ f.maxGenEigenspace p.1.1 := by
      rw [hval]; exact (b_part p.1 p.2).2
    exact isRootFunction_of_mem_maxGenEigenspace_spectralPartOnRange hC hne hmem_gen
  · have hcomp : ((M.subtype : M →ₗ[ℂ] HillSpace) ∘ ⇑B_fin) = fun j ↦ (B_fin j : HillSpace) := rfl
    rw [← hcomp]
    exact B_fin.linearIndependent.map' M.subtype M.ker_subtype
  · calc
      Submodule.span ℂ (Set.range fun j : Fin d ↦ (B_fin j : HillSpace))
          = Submodule.map M.subtype (Submodule.span ℂ (Set.range ⇑B_fin)) := by
            rw [Submodule.map_span, ← Set.range_comp]; rfl
      _ = Submodule.map M.subtype ⊤ := by rw [B_fin.span_eq]
      _ = M := M.map_subtype_top

private lemma exists_isPairNormalBasis {ν : ℕ} (hν : ν = 0 ∨ ν = 1) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) {m : ℕ} (hm : spectralThreshold ν q ≤ m) :
    ∃ Ψ₀ Ψ₁ : HillSpace, IsPairNormalBasis ν q m Ψ₀ Ψ₁ := by
  classical
  let V := LinearMap.range
    (rieszProjection (hillOperator q ((-1 : ℂ) ^ ν)) (pairCycle ν q m)).toLinearMap
  have hfin : Module.Finite ℂ V := by
    have h0 := moduleFinite_range_pairProjection hν hq hm
    rwa [pairProjection_def] at h0
  have hrank : Module.finrank ℂ V = 2 := by
    have h0 := finrank_range_pairProjection hν hq hm
    rwa [pairProjection_def] at h0
  have : Module.Finite ℂ V := hfin
  have : Nontrivial V := Module.finrank_pos_iff.mp (by rw [hrank]; omega)
  let T : Module.End ℂ V := (pairOperator ν q m).toLinearMap
  have hdom : ∀ w : V, (w : HillSpace) ∈ (hillOperator q ((-1 : ℂ) ^ ν)).domain := fun w ↦
    range_rieszProjection_le_domain (isSpectralCycle_pairCycle hν hq hm) w.2
  -- Check whether `T` has two distinct eigenvalues or a single eigenvalue!
  by_cases hdist : ∃ lam₀ lam₁ : ℂ, lam₀ ≠ lam₁ ∧ T.HasEigenvalue lam₀ ∧ T.HasEigenvalue lam₁
  · obtain ⟨lam₀, lam₁, hne, hlam₀, hlam₁⟩ := hdist
    obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ := hlam₀.exists_hasEigenvector
    obtain ⟨u₁, hu₁_mem, hu₁_ne⟩ := hlam₁.exists_hasEigenvector
    have hu₀_norm : ‖(u₀ : HillSpace)‖ ≠ 0 := norm_ne_zero_iff.mpr fun h ↦ hu₀_ne (Subtype.ext h)
    have hu₁_norm : ‖(u₁ : HillSpace)‖ ≠ 0 := norm_ne_zero_iff.mpr fun h ↦ hu₁_ne (Subtype.ext h)
    let w₀ : V := ((‖(u₀ : HillSpace)‖ : ℂ)⁻¹) • u₀
    let w₁ : V := ((‖(u₁ : HillSpace)‖ : ℂ)⁻¹) • u₁
    have hw₀_eig : w₀ ∈ T.eigenspace lam₀ := Submodule.smul_mem _ _ hu₀_mem
    have hw₁_eig : w₁ ∈ T.eigenspace lam₁ := Submodule.smul_mem _ _ hu₁_mem
    have hw₀_norm : ‖(w₀ : HillSpace)‖ = 1 := by
      simp only [w₀, SetLike.val_smul, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hu₀_norm]
    have hw₁_norm : ‖(w₁ : HillSpace)‖ = 1 := by
      simp only [w₁, SetLike.val_smul, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hu₁_norm]
    have hw₀_ne : w₀ ≠ 0 := fun h ↦ by
      have := congrArg (fun x : V ↦ ‖(x : HillSpace)‖) h
      simp [hw₀_norm] at this
    have hw₁_ne : w₁ ≠ 0 := fun h ↦ by
      have := congrArg (fun x : V ↦ ‖(x : HillSpace)‖) h
      simp [hw₁_norm] at this
    have hli_V : LinearIndependent ℂ ![w₀, w₁] := by
      have hind := (Module.End.eigenspaces_iSupIndep T).comp (f := ![lam₀, lam₁]) (by
        intro i j hij; fin_cases i <;> fin_cases j
        · rfl
        · exact absurd hij hne
        · exact absurd hij hne.symm
        · rfl)
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h0 : c 0 • w₀ ∈ T.eigenspace (![lam₀, lam₁] 0) := Submodule.smul_mem _ _ hw₀_eig
      have h1 : c 1 • w₁ ∈ T.eigenspace (![lam₀, lam₁] 1) := Submodule.smul_mem _ _ hw₁_eig
      have hdisj : Disjoint (T.eigenspace (![lam₀, lam₁] 0)) (T.eigenspace (![lam₀, lam₁] 1)) :=
        hind.pairwiseDisjoint (by decide : (0 : Fin 2) ≠ 1)
      have h_eq : c 0 • w₀ = -(c 1 • w₁) :=
        eq_neg_of_add_eq_zero_left (by simpa [Fin.sum_univ_two] using hc)
      have hmem0 : c 0 • w₀ ∈ T.eigenspace (![lam₀, lam₁] 0) ⊓
          T.eigenspace (![lam₀, lam₁] 1) := ⟨h0, h_eq ▸ Submodule.neg_mem _ h1⟩
      rw [hdisj.eq_bot, Submodule.mem_bot] at hmem0
      have hc0 : c 0 = 0 := (smul_eq_zero.mp hmem0).resolve_right hw₀_ne
      have hc1 : c 1 = 0 := by
        rw [hc0, zero_smul ℂ w₀, zero_eq_neg] at h_eq
        exact (smul_eq_zero.mp h_eq).resolve_right hw₁_ne
      intro i; fin_cases i <;> assumption
    have hli_H : LinearIndependent ℂ ![(w₀ : HillSpace), (w₁ : HillSpace)] := by
      have hcomp : ((V.subtype : V →ₗ[ℂ] HillSpace) ∘ ![w₀, w₁]) =
          ![(w₀ : HillSpace), (w₁ : HillSpace)] := by ext i; fin_cases i <;> rfl
      rw [← hcomp]
      exact hli_V.map' V.subtype V.ker_subtype
    have hspan_V : Submodule.span ℂ (Set.range ![w₀, w₁]) = ⊤ :=
      Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hli_V).trans (by rw [hrank]; simp))
    have hspan_H : Submodule.span ℂ ({(w₀ : HillSpace), (w₁ : HillSpace)} : Set HillSpace) =
        LinearMap.range (pairProjection ν q m).toLinearMap := by
      rw [pairProjection_def, span_pair_eq_range_fin2]
      calc
        Submodule.span ℂ (Set.range ![(w₀ : HillSpace), (w₁ : HillSpace)])
            = Submodule.map V.subtype (Submodule.span ℂ (Set.range ![w₀, w₁])) := by
              rw [Submodule.map_span, ← Set.range_comp]
              congr 1; ext x
              simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
                Matrix.cons_val_one, Function.comp_apply, Submodule.coe_subtype]
        _ = Submodule.map V.subtype ⊤ := by rw [hspan_V]
        _ = V := V.map_subtype_top
    refine ⟨(w₀ : HillSpace), (w₁ : HillSpace), hli_H, hspan_H, Or.inl
      ⟨lam₀, lam₁, hdom w₀, hdom w₁, hne, hw₀_norm, hw₁_norm,
        (pairOperator_apply_eq_smul_iff hν hq hm w₀ lam₀).mp
          (Module.End.mem_eigenspace_iff.mp hw₀_eig),
        (pairOperator_apply_eq_smul_iff hν hq hm w₁ lam₁).mp
          (Module.End.mem_eigenspace_iff.mp hw₁_eig)⟩⟩
  · -- Only a single eigenvalue `lam` of `T` on `V`!
    obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue T
    have huniq : ∀ μ : ℂ, T.HasEigenvalue μ → μ = lam := fun μ hμ ↦ by
      by_contra hne
      exact hdist ⟨μ, lam, hne, hμ, hlam⟩
    have hmax : T.maxGenEigenspace lam = ⊤ := by
      have htop := Module.End.iSup_maxGenEigenspace_eq_top T
      rw [← top_le_iff, ← htop]
      refine iSup_le fun μ ↦ ?_
      by_cases hbot : T.maxGenEigenspace μ = ⊥
      · rw [hbot]; exact bot_le
      · have hμ_eig : T.HasEigenvalue μ := by
          rw [Module.End.HasEigenvalue, Module.End.HasUnifEigenvalue,
            Module.End.genEigenspace_one]
          intro hker0
          apply hbot
          rw [eq_bot_iff]
          intro x hx
          rw [Module.End.mem_maxGenEigenspace] at hx
          obtain ⟨k, hk⟩ := hx
          induction k with
          | zero => simpa using hk
          | succ k ih =>
            apply ih
            rw [pow_succ', mul_apply_eq_comp] at hk
            have hmem : ((T - μ • 1) ^ k) x ∈ LinearMap.ker (T - μ • 1) := hk
            rwa [hker0, Submodule.mem_bot] at hmem
        rw [huniq μ hμ_eig]
    have hnil : ∀ x : V, (((T - lam • (1 : Module.End ℂ V)) ^ 2)) x = 0 := fun x ↦ by
      have hx : x ∈ T.maxGenEigenspace lam := hmax ▸ Submodule.mem_top
      rw [T.maxGenEigenspace_eq_genEigenspace_finrank, hrank,
        Module.End.mem_genEigenspace_nat] at hx
      change ((T - lam • (1 : Module.End ℂ V)) ^ 2) x = 0 at hx
      exact hx
    -- Now check whether `T - lam • 1 = 0` (geometric multiplicity 2) or `≠ 0` (Jordan chain)!
    by_cases hzero : T - lam • 1 = 0
    · -- Geometric multiplicity 2: pick an `OrthonormalBasis (Fin 2) ℂ V`!
      let onb : OrthonormalBasis (Fin 2) ℂ V := stdOrthonormalBasis ℂ V |>.reindex
        (Fintype.equivFinOfCardEq (by simp [hrank]))
      let w₀ : V := onb 0
      let w₁ : V := onb 1
      have hw₀_eig : T w₀ = lam • w₀ := sub_eq_zero.mp (LinearMap.congr_fun hzero w₀)
      have hw₁_eig : T w₁ = lam • w₁ := sub_eq_zero.mp (LinearMap.congr_fun hzero w₁)
      have hli_V : LinearIndependent ℂ ![w₀, w₁] := by
        have heq : (![w₀, w₁] : Fin 2 → V) = ⇑onb := by ext i; fin_cases i <;> rfl
        rw [heq]; exact onb.toBasis.linearIndependent
      have hli_H : LinearIndependent ℂ ![(w₀ : HillSpace), (w₁ : HillSpace)] := by
        have hcomp : ((V.subtype : V →ₗ[ℂ] HillSpace) ∘ ![w₀, w₁]) =
            ![(w₀ : HillSpace), (w₁ : HillSpace)] := by ext i; fin_cases i <;> rfl
        rw [← hcomp]; exact hli_V.map' V.subtype V.ker_subtype
      have hspan_V : Submodule.span ℂ (Set.range ![w₀, w₁]) = ⊤ :=
        Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hli_V).trans (by rw [hrank]; simp))
      have hspan_H : Submodule.span ℂ ({(w₀ : HillSpace), (w₁ : HillSpace)} : Set HillSpace) =
          LinearMap.range (pairProjection ν q m).toLinearMap := by
        rw [pairProjection_def, span_pair_eq_range_fin2]
        calc
          Submodule.span ℂ (Set.range ![(w₀ : HillSpace), (w₁ : HillSpace)])
              = Submodule.map V.subtype (Submodule.span ℂ (Set.range ![w₀, w₁])) := by
                rw [Submodule.map_span, ← Set.range_comp]
                congr 1; ext x
                simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
                  Matrix.cons_val_one, Function.comp_apply, Submodule.coe_subtype]
          _ = Submodule.map V.subtype ⊤ := by rw [hspan_V]
          _ = V := V.map_subtype_top
      have horth : ⟪(w₀ : HillSpace), (w₁ : HillSpace)⟫_ℂ = 0 := by
        change ⟪w₀, w₁⟫_ℂ = 0
        exact onb.orthonormal.2 (by decide)
      refine ⟨(w₀ : HillSpace), (w₁ : HillSpace), hli_H, hspan_H, Or.inr (Or.inl
        ⟨lam, hdom w₀, hdom w₁, onb.orthonormal.1 0, onb.orthonormal.1 1, horth,
          (pairOperator_apply_eq_smul_iff hν hq hm w₀ lam).mp hw₀_eig,
          (pairOperator_apply_eq_smul_iff hν hq hm w₁ lam).mp hw₁_eig⟩)⟩
    · -- Jordan chain case: `N = T - lam • 1 ≠ 0` and `N ^ 2 = 0`!
      obtain ⟨u, hu_ne⟩ : ∃ u : V, (T - lam • 1) u ≠ 0 := by
        by_contra! hall
        exact hzero (LinearMap.ext hall)
      let v_raw : V := (T - lam • 1) u
      have hv_norm : ‖(v_raw : HillSpace)‖ ≠ 0 :=
        norm_ne_zero_iff.mpr fun h ↦ hu_ne (Subtype.ext h)
      let c : ℂ := (‖(v_raw : HillSpace)‖ : ℂ)⁻¹
      let w₀ : V := c • v_raw
      let u_sc : V := c • u
      let w₁ : V := u_sc - ⟪(w₀ : HillSpace), (u_sc : HillSpace)⟫_ℂ • w₀
      have hw₀_norm : ‖(w₀ : HillSpace)‖ = 1 := by
        simp only [w₀, c, SetLike.val_smul, norm_smul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hv_norm]
      have hw₀_ker : (T - lam • 1) w₀ = 0 := by
        simp only [w₀, v_raw, map_smul]
        have hsq := hnil u
        rw [sq, mul_apply_eq_comp] at hsq
        rw [hsq, smul_zero]
      have hw₀_eig : T w₀ = lam • w₀ := sub_eq_zero.mp hw₀_ker
      have hw₁_chain : (T - lam • 1) w₁ = w₀ := by
        simp only [w₁, u_sc, map_sub, map_smul, hw₀_ker, smul_zero, sub_zero]
        rfl
      have horth : ⟪(w₀ : HillSpace), (w₁ : HillSpace)⟫_ℂ = 0 := by
        simp only [w₁, Submodule.coe_sub, SetLike.val_smul, inner_sub_right, inner_smul_right]
        have hself : ⟪(w₀ : HillSpace), (w₀ : HillSpace)⟫_ℂ = 1 := by
          rw [inner_self_eq_norm_sq_to_K, hw₀_norm]
          norm_num
        rw [hself, mul_one, sub_self]
      have hw₀_ne : w₀ ≠ 0 := fun h ↦ by
        have := congrArg (fun x : V ↦ ‖(x : HillSpace)‖) h
        simp [hw₀_norm] at this
      have hli_V : LinearIndependent ℂ ![w₀, w₁] := by
        rw [Fintype.linearIndependent_iff]
        intro a ha
        have ha' : a 0 • w₀ + a 1 • w₁ = 0 := by simpa [Fin.sum_univ_two] using ha
        let N_op : Module.End ℂ V := T - lam • 1
        have hN0 : N_op w₀ = 0 := hw₀_ker
        have hN1 : N_op (a 1 • w₁) = a 1 • w₀ := by
          rw [N_op.map_smul]
          exact congrArg (a 1 • ·) hw₁_chain
        have hN : N_op (a 0 • w₀ + a 1 • w₁) = 0 := (congrArg (⇑N_op) ha').trans (map_zero N_op)
        rw [N_op.map_add, N_op.map_smul, hN0, hN1, smul_zero, zero_add] at hN
        have ha1 : a 1 = (0 : ℂ) := (smul_eq_zero.mp hN).resolve_right hw₀_ne
        rw [ha1, zero_smul ℂ w₁, add_zero] at ha'
        have ha0 : a 0 = (0 : ℂ) := (smul_eq_zero.mp ha').resolve_right hw₀_ne
        intro i; fin_cases i <;> assumption
      have hli_H : LinearIndependent ℂ ![(w₀ : HillSpace), (w₁ : HillSpace)] := by
        have hcomp : ((V.subtype : V →ₗ[ℂ] HillSpace) ∘ ![w₀, w₁]) =
            ![(w₀ : HillSpace), (w₁ : HillSpace)] := by ext i; fin_cases i <;> rfl
        rw [← hcomp]; exact hli_V.map' V.subtype V.ker_subtype
      have hspan_V : Submodule.span ℂ (Set.range ![w₀, w₁]) = ⊤ :=
        Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hli_V).trans (by rw [hrank]; simp))
      have hspan_H : Submodule.span ℂ ({(w₀ : HillSpace), (w₁ : HillSpace)} : Set HillSpace) =
          LinearMap.range (pairProjection ν q m).toLinearMap := by
        rw [pairProjection_def, span_pair_eq_range_fin2]
        calc
          Submodule.span ℂ (Set.range ![(w₀ : HillSpace), (w₁ : HillSpace)])
              = Submodule.map V.subtype (Submodule.span ℂ (Set.range ![w₀, w₁])) := by
                rw [Submodule.map_span, ← Set.range_comp]
                congr 1; ext x
                simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
                  Matrix.cons_val_one, Function.comp_apply, Submodule.coe_subtype]
          _ = Submodule.map V.subtype ⊤ := by rw [hspan_V]
          _ = V := V.map_subtype_top
      refine ⟨(w₀ : HillSpace), (w₁ : HillSpace), hli_H, hspan_H, Or.inr (Or.inr
        ⟨lam, hdom w₀, hdom w₁, hw₀_norm, horth,
          (pairOperator_apply_eq_smul_iff hν hq hm w₀ lam).mp hw₀_eig,
          (pairOperator_sub_smul_apply_eq_iff hν hq hm w₁ w₀ lam).mp hw₁_chain⟩)⟩

/-- **Unconditional existence of a normal system of root functions**: for every
$q \in L^1([0, 1]; \mathbb{C})$ and $\nu \in \{0, 1\}$, `hillOperator q ((-1) ^ ν)` admits a
countable normal system of root functions indexed by $\mathbb{Z}$. -/
theorem exists_isNormalRootSystem {ν : ℕ} (hν : ν = 0 ∨ ν = 1) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) :
    ∃ Φ : ℤ → HillSpace, IsNormalRootSystem ν q Φ := by
  let N₀ : ℕ := spectralThreshold ν q
  have hN₀ : spectralThreshold ν q ≤ N₀ := le_rfl
  have hfin_low : Module.Finite ℂ
      (LinearMap.range
        (rieszProjection (hillOperator q ((-1 : ℂ) ^ ν)) (cumulativeCycle ν N₀)).toLinearMap) := by
    have h0 := moduleFinite_range_cumulativeProjection hν hq hN₀
    rwa [cumulativeProjection_def] at h0
  have hrank_low : Module.finrank ℂ
      (LinearMap.range
        (rieszProjection (hillOperator q ((-1 : ℂ) ^ ν)) (cumulativeCycle ν N₀)).toLinearMap) =
      2 * N₀ + 1 + ν := by
    have h0 := finrank_range_cumulativeProjection hν hq hN₀
    rwa [cumulativeProjection_def] at h0
  obtain ⟨b_low, hlow_root, hlow_li, hlow_span⟩ :=
    exists_root_basis_of_spectralCycle (isSpectralCycle_cumulativeCycle hν hq hN₀)
      hfin_low hrank_low
  have hpair_ex : ∀ m : {m : ℕ // N₀ < m}, ∃ p : HillSpace × HillSpace,
      IsPairNormalBasis ν q m.1 p.1 p.2 := fun m ↦ by
    obtain ⟨Ψ₀, Ψ₁, h⟩ := exists_isPairNormalBasis hν hq (le_of_lt m.2)
    exact ⟨(Ψ₀, Ψ₁), h⟩
  choose pair_fn hpair_spec using hpair_ex
  -- Build explicit bijection between `Fin (2 * N₀ + 1 + ν) ⊕ ({m : ℕ // N₀ < m} × Fin 2)` and `ℤ`!
  let eqv_int : Fin (2 * N₀ + 1 + ν) ⊕ ({m : ℕ // N₀ < m} × Fin 2) ≃ ℤ := by
    have hcard_Icc : (Finset.Icc (-(N₀ : ℤ) - (ν : ℤ)) (N₀ : ℤ)).card = 2 * N₀ + 1 + ν := by
      rw [Int.card_Icc]; omega
    let e_low : Fin (2 * N₀ + 1 + ν) ≃ {k : ℤ // k ∈ Finset.Icc (-(N₀ : ℤ) - (ν : ℤ)) (N₀ : ℤ)} :=
      (Fintype.equivFinOfCardEq (by simp [hcard_Icc])).symm
    let e_high : ({m : ℕ // N₀ < m} × Fin 2) ≃
        {k : ℤ // k ∉ Finset.Icc (-(N₀ : ℤ) - (ν : ℤ)) (N₀ : ℤ)} :=
      { toFun := fun ⟨m, j⟩ ↦
          if (j : ℕ) = 0 then ⟨(m.1 : ℤ), by simp only [Finset.mem_Icc]; omega⟩
          else ⟨-(m.1 : ℤ) - (ν : ℤ), by simp only [Finset.mem_Icc]; omega⟩
        invFun := fun ⟨k, hk⟩ ↦
          if hpos : 0 ≤ k then
            (⟨k.toNat, by simp only [Finset.mem_Icc] at hk; omega⟩, 0)
          else
            (⟨(-k - (ν : ℤ)).toNat, by
              simp only [Finset.mem_Icc] at hk
              rcases hν with rfl | rfl <;> omega⟩, 1)
        left_inv := fun ⟨⟨m, hm⟩, j⟩ ↦ by
          fin_cases j
          · simp only [Fin.zero_eta, ↓reduceIte, Nat.cast_nonneg, ↓reduceDIte]
            exact Prod.ext (Subtype.ext (Int.toNat_natCast m)) rfl
          · have hneg : ¬ (0 ≤ -(m : ℤ) - (ν : ℤ)) := by omega
            simp only [Fin.mk_one, one_ne_zero, ↓reduceIte, hneg, ↓reduceDIte]
            exact Prod.ext (Subtype.ext (by dsimp only; omega)) rfl
        right_inv := fun ⟨k, hk⟩ ↦ by
          by_cases hpos : 0 ≤ k
          · simp only [hpos, ↓reduceDIte, Fin.val_zero, ↓reduceIte]
            ext; exact Int.toNat_of_nonneg hpos
          · simp only [hpos, ↓reduceDIte, Fin.val_one, one_ne_zero, ↓reduceIte]
            ext
            dsimp only
            omega }
    exact (Equiv.sumCongr e_low e_high).trans (Equiv.Set.sumCompl _)
  let Φ_sum : Fin (2 * N₀ + 1 + ν) ⊕ ({m : ℕ // N₀ < m} × Fin 2) → HillSpace :=
    Sum.elim b_low (fun ⟨m, j⟩ ↦ if (j : ℕ) = 0 then (pair_fn m).1 else (pair_fn m).2)
  let Φ : ℤ → HillSpace := Φ_sum ∘ eqv_int.symm
  refine ⟨Φ, ?_, N₀, eqv_int, hN₀, ?_, ?_, ?_⟩
  · intro k
    dsimp only [Φ, Function.comp_apply]
    rcases eqv_int.symm k with j | ⟨m, j⟩
    · exact hlow_root j
    · fin_cases j
      · exact (hpair_spec m).isRootFunction.1
      · exact (hpair_spec m).isRootFunction.2
  · simpa only [Φ, Function.comp_apply, Equiv.symm_apply_apply, Φ_sum, Sum.elim_inl] using hlow_li
  · simpa only [Φ, Function.comp_apply, Equiv.symm_apply_apply, Φ_sum, Sum.elim_inl,
      cumulativeProjection_def] using hlow_span
  · intro m
    simpa only [Φ, Function.comp_apply, Equiv.symm_apply_apply, Φ_sum, Sum.elim_inr,
      Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero] using hpair_spec m

end Papers.arxiv_1407_0216.SturmLiouville

end
