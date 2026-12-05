module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cédric Herzet, Angélique Drémeau, Charles
   Soussen, "Relaxed Recovery Conditions for OMP/OLS by Exploiting both Coherence and Decay",
   arXiv:1401.7533, https://arxiv.org/abs/1401.7533. Original paper copyright (c) 2014–2015 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.MoorePenrose
public import PaperLib.LinearAlgebra.Matrix.Spark

/-!
# Signal Model, Restricted Norms, Orthogonal Projections, and Projected Atoms

Core dictionary, linear measurement, restricted-norm, support-ordering, orthogonal-projection,
Moore–Penrose residual, and projected-atom definitions for Orthogonal Matching Pursuit (OMP) and
Orthogonal Least Squares (OLS), unified as `Oxx`, on canonical Euclidean and matrix carriers
(`Matrix m n ℝ`, `EuclideanSpace ℝ m`, `Matrix.colEuclidean`, `Matrix.mutualCoherence`,
`Submodule.starProjection`, and `ContinuousLinearMap.moorePenrose`).

## Main declarations

- `Papers.arxiv_1401_7533.IsUnitNormDictionary`, `Papers.arxiv_1401_7533.linearMeasurement`,
  `Papers.arxiv_1401_7533.noiselessMeasurement`: unit-norm dictionary and linear observation
  models.
- `Papers.arxiv_1401_7533.l1NormOn`, `Papers.arxiv_1401_7533.linftyNormOn`,
  `Papers.arxiv_1401_7533.l1NormCompl`, `Papers.arxiv_1401_7533.IsSupportedOn`,
  `Papers.arxiv_1401_7533.IsFlatOn`, `Papers.arxiv_1401_7533.IsOrderedEnumeration`,
  `Papers.arxiv_1401_7533.nextOrderedMag`: restricted signal norms, exact support sparsity, flat
  signals, and nonincreasing-magnitude support enumerations.
- `Papers.arxiv_1401_7533.colSpan`, `Papers.arxiv_1401_7533.submatrixCLM`,
  `Papers.arxiv_1401_7533.orthProjCompl`, `Papers.arxiv_1401_7533.residual`,
  `Papers.arxiv_1401_7533.projectedAtom`, `Papers.arxiv_1401_7533.normalizedProjectedAtom`,
  `Papers.arxiv_1401_7533.OxxAlg`, `Papers.arxiv_1401_7533.oxxAtom`: active-set column span,
  orthogonal complement projector (with Moore–Penrose identity
  `orthProjCompl_eq_id_sub_moorePenrose`), data residual, and projected dictionary atoms.

## Source correspondence

Corresponds to `arXiv:1401.7533` (revised 2015-10-08;
`muvsdecay_final.tex`):
- `eq:defy` (lines 531–542), `eq:defflatv` (line 709), `eq:h1`–`eq:h2` (lines 741–747),
  `eq:h1B`–`eq:h2B` (lines 1130–1136): `IsUnitNormDictionary`, `linearMeasurement`,
  `noiselessMeasurement`, `IsSupportedOn`, `IsFlatOn`, `IsOrderedEnumeration`,
  `exists_isOrderedEnumeration`, `nextOrderedMag`.
- `sec:Oxx` (lines 1540–1599): `colSpan`, `submatrixCLM`, `orthProjCompl`,
  `orthProjCompl_eq_id_sub_moorePenrose`, `residual`, `projectedAtom`, `normalizedProjectedAtom`,
  `OxxAlg`, `oxxAtom`, `residual_linearMeasurement_eq`, `residual_noiselessMeasurement_eq`.
-/

public section

namespace Papers.arxiv_1401_7533

open scoped InnerProductSpace

/-! ### Section 1: Dictionary, Linear Observation Model, and Restricted Signal Norms -/

section DictionaryAndNorms

variable {m n : Type*}

/-- Every column of the real dictionary `A : Matrix m n ℝ` has unit Euclidean norm. -/
def IsUnitNormDictionary [Fintype m] (A : Matrix m n ℝ) : Prop :=
  ∀ j : n, ‖A.colEuclidean j‖ = 1

theorem isUnitNormDictionary_def [Fintype m] (A : Matrix m n ℝ) :
    IsUnitNormDictionary A = ∀ j : n, ‖A.colEuclidean j‖ = 1 := by rfl

@[simp, grind =]
theorem isUnitNormDictionary_iff [Fintype m] {A : Matrix m n ℝ} :
    IsUnitNormDictionary A ↔ ∀ j : n, ‖A.colEuclidean j‖ = 1 := by rfl

/-- Under unit-norm columns, every distinct pair of columns has inner product bounded in absolute
value by `A.mutualCoherence`. -/
theorem abs_inner_colEuclidean_le_of_isUnitNormDictionary [Fintype m] {A : Matrix m n ℝ}
    (hA : IsUnitNormDictionary A) {i j : n} (hij : i ≠ j) :
    |⟪A.colEuclidean i, A.colEuclidean j⟫_ℝ| ≤ A.mutualCoherence := by
  simpa [isUnitNormDictionary_iff.mp hA i, isUnitNormDictionary_iff.mp hA j] using
    A.abs_inner_colEuclidean_le_mutualCoherence hij

/-- Characterization of `A.mutualCoherence ≤ C` for a unit-norm dictionary `A`. -/
theorem mutualCoherence_le_iff_of_isUnitNormDictionary [Fintype m] {A : Matrix m n ℝ}
    (hA : IsUnitNormDictionary A) {C : ℝ} (hC : 0 ≤ C) :
    A.mutualCoherence ≤ C ↔ ∀ i j : n, i ≠ j → |⟪A.colEuclidean i, A.colEuclidean j⟫_ℝ| ≤ C := by
  simpa [isUnitNormDictionary_iff.mp hA] using A.mutualCoherence_le_iff hC

/-- Noiseless linear measurement vector `y = ∑ j, x j • a_j` in `EuclideanSpace ℝ m`. -/
noncomputable def noiselessMeasurement [Fintype n] (A : Matrix m n ℝ) (x : n → ℝ) :
    EuclideanSpace ℝ m :=
  ∑ j : n, x j • A.colEuclidean j

theorem noiselessMeasurement_def [Fintype n] (A : Matrix m n ℝ) (x : n → ℝ) :
    noiselessMeasurement A x = ∑ j : n, x j • A.colEuclidean j := by rfl

/-- Equivalence between `noiselessMeasurement A x` and `Matrix.toEuclideanLin`. -/
theorem noiselessMeasurement_eq_toEuclideanLin [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : n → ℝ) :
    noiselessMeasurement A x = A.toEuclideanLin (WithLp.toLp 2 x) := by
  ext r
  simp [noiselessMeasurement, Matrix.mulVec, dotProduct, mul_comm]

/-- Noisy linear measurement vector `y = A x + w` in `EuclideanSpace ℝ m`. -/
noncomputable def linearMeasurement [Fintype n] (A : Matrix m n ℝ) (x : n → ℝ)
    (w : EuclideanSpace ℝ m) : EuclideanSpace ℝ m :=
  noiselessMeasurement A x + w

theorem linearMeasurement_def [Fintype n] (A : Matrix m n ℝ) (x : n → ℝ)
    (w : EuclideanSpace ℝ m) :
    linearMeasurement A x w = noiselessMeasurement A x + w := by rfl

@[simp]
theorem linearMeasurement_zero [Fintype n] (A : Matrix m n ℝ) (x : n → ℝ) :
    linearMeasurement A x 0 = noiselessMeasurement A x := by
  simp [linearMeasurement]

/-- Expansion of `linearMeasurement A x w` as a column sum plus additive noise `w`. -/
theorem linearMeasurement_eq_sum_add [Fintype n] (A : Matrix m n ℝ) (x : n → ℝ)
    (w : EuclideanSpace ℝ m) :
    linearMeasurement A x w = (∑ j : n, x j • A.colEuclidean j) + w := by rfl

/-- Restricted `ℓ₁` norm `∑ i ∈ S, |x i|` of a signal `x : n → ℝ` on a finite index set `S`. -/
def l1NormOn (S : Finset n) (x : n → ℝ) : ℝ :=
  ∑ i ∈ S, |x i|

theorem l1NormOn_def (S : Finset n) (x : n → ℝ) : l1NormOn S x = ∑ i ∈ S, |x i| := by rfl

@[simp]
theorem l1NormOn_empty (x : n → ℝ) : l1NormOn (∅ : Finset n) x = 0 := by
  simp [l1NormOn]

theorem l1NormOn_nonneg (S : Finset n) (x : n → ℝ) : 0 ≤ l1NormOn S x :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem l1NormOn_erase [DecidableEq n] {S : Finset n} {j : n} (hj : j ∈ S) (x : n → ℝ) :
    l1NormOn (S.erase j) x = l1NormOn S x - |x j| := by
  rw [l1NormOn, l1NormOn, ← Finset.add_sum_erase _ _ hj]
  ring

/-- Restricted `ℓ₁` norm `(∑ i : n, |x i|) - l1NormOn S x` on the complement of `S`. -/
def l1NormCompl [Fintype n] (S : Finset n) (x : n → ℝ) : ℝ :=
  (∑ i : n, |x i|) - l1NormOn S x

theorem l1NormCompl_def [Fintype n] (S : Finset n) (x : n → ℝ) :
    l1NormCompl S x = (∑ i : n, |x i|) - l1NormOn S x := by rfl

theorem l1NormCompl_eq_l1NormOn_compl [Fintype n] [DecidableEq n] (S : Finset n) (x : n → ℝ) :
    l1NormCompl S x = l1NormOn Sᶜ x := by
  rw [l1NormCompl, l1NormOn, l1NormOn, ← Finset.sum_add_sum_compl S]
  ring

theorem l1NormCompl_nonneg [Fintype n] (S : Finset n) (x : n → ℝ) : 0 ≤ l1NormCompl S x := by
  classical
  rw [l1NormCompl_eq_l1NormOn_compl]
  exact l1NormOn_nonneg _ _

/-- Restricted `ℓ_∞` norm `max_{i ∈ S} |x i|` (with value `0` on `∅`). -/
noncomputable def linftyNormOn (S : Finset n) (x : n → ℝ) : ℝ :=
  if h : S.Nonempty then S.sup' h (fun i ↦ |x i|) else 0

theorem linftyNormOn_def (S : Finset n) (x : n → ℝ) :
    linftyNormOn S x = if h : S.Nonempty then S.sup' h (fun i ↦ |x i|) else 0 := by rfl

@[simp]
theorem linftyNormOn_empty (x : n → ℝ) : linftyNormOn (∅ : Finset n) x = 0 := by
  simp [linftyNormOn]

theorem le_linftyNormOn {S : Finset n} {i : n} (hi : i ∈ S) (x : n → ℝ) :
    |x i| ≤ linftyNormOn S x := by
  have hne : S.Nonempty := ⟨i, hi⟩
  simp only [linftyNormOn, hne, ↓reduceDIte]
  exact Finset.le_sup' (fun k ↦ |x k|) hi

theorem linftyNormOn_nonneg (S : Finset n) (x : n → ℝ) : 0 ≤ linftyNormOn S x := by
  by_cases h : S.Nonempty
  · obtain ⟨i, hi⟩ := h
    exact (abs_nonneg (x i)).trans (le_linftyNormOn hi x)
  · simp [linftyNormOn, h]

theorem exists_mem_eq_linftyNormOn {S : Finset n} (hS : S.Nonempty) (x : n → ℝ) :
    ∃ j ∈ S, |x j| = linftyNormOn S x := by
  simp only [linftyNormOn, hS, ↓reduceDIte]
  obtain ⟨j, hj, hmax⟩ := S.exists_max_image (fun i ↦ |x i|) hS
  refine ⟨j, hj, le_antisymm (Finset.le_sup' (fun i ↦ |x i|) hj) ?_⟩
  exact Finset.sup'_le hS (fun i ↦ |x i|) fun i hi ↦ hmax i hi

theorem l1NormOn_le_card_mul_linftyNormOn (S : Finset n) (x : n → ℝ) :
    l1NormOn S x ≤ (S.card : ℝ) * linftyNormOn S x := by
  calc
    l1NormOn S x = ∑ i ∈ S, |x i| := rfl
    _ ≤ ∑ _i ∈ S, linftyNormOn S x := Finset.sum_le_sum fun i hi ↦ le_linftyNormOn hi x
    _ = (S.card : ℝ) * linftyNormOn S x := by simp

/-- Exact support predicate `x i ≠ 0 ↔ i ∈ Qstar`. -/
def IsSupportedOn (x : n → ℝ) (Qstar : Finset n) : Prop :=
  ∀ i : n, x i ≠ 0 ↔ i ∈ Qstar

theorem isSupportedOn_def (x : n → ℝ) (Qstar : Finset n) :
    IsSupportedOn x Qstar = ∀ i : n, x i ≠ 0 ↔ i ∈ Qstar := by rfl

@[simp, grind =]
theorem isSupportedOn_iff {x : n → ℝ} {Qstar : Finset n} :
    IsSupportedOn x Qstar ↔ ∀ i : n, x i ≠ 0 ↔ i ∈ Qstar := by rfl

theorem IsSupportedOn.ne_zero_of_mem {x : n → ℝ} {Qstar : Finset n} (hx : IsSupportedOn x Qstar)
    {i : n} (hi : i ∈ Qstar) : x i ≠ 0 :=
  (hx i).mpr hi

theorem IsSupportedOn.eq_zero_of_notMem {x : n → ℝ} {Qstar : Finset n} (hx : IsSupportedOn x Qstar)
    {i : n} (hi : i ∉ Qstar) : x i = 0 :=
  not_imp_comm.mp (hx i).mp hi

theorem l1NormCompl_eq_zero_of_isSupportedOn [Fintype n] {x : n → ℝ} {Qstar : Finset n}
    (hx : IsSupportedOn x Qstar) : l1NormCompl Qstar x = 0 := by
  classical
  rw [l1NormCompl_eq_l1NormOn_compl, l1NormOn]
  exact Finset.sum_eq_zero fun i hi ↦ by simp [hx.eq_zero_of_notMem (Finset.mem_compl.mp hi)]

/-- Constant-magnitude ("flat") predicate on a subset `Qstar`: all entries in `Qstar` have equal
absolute value. -/
def IsFlatOn (x : n → ℝ) (Qstar : Finset n) : Prop :=
  ∀ i ∈ Qstar, ∀ j ∈ Qstar, |x i| = |x j|

theorem isFlatOn_def (x : n → ℝ) (Qstar : Finset n) :
    IsFlatOn x Qstar = ∀ i ∈ Qstar, ∀ j ∈ Qstar, |x i| = |x j| := by rfl

@[simp, grind =]
theorem isFlatOn_iff {x : n → ℝ} {Qstar : Finset n} :
    IsFlatOn x Qstar ↔ ∀ i ∈ Qstar, ∀ j ∈ Qstar, |x i| = |x j| := by rfl

/-- An injective enumeration `σ : Fin s ↪ n` of a finite index set `S` with nonincreasing positive
magnitudes `|x (σ 0)| ≥ ⋯ ≥ |x (σ (s - 1))| > 0`. -/
def IsOrderedEnumeration (x : n → ℝ) (S : Finset n) {s : ℕ} (σ : Fin s ↪ n) : Prop :=
  Finset.map σ Finset.univ = S ∧
    (∀ a b : Fin s, a ≤ b → |x (σ b)| ≤ |x (σ a)|) ∧
    ∀ a : Fin s, 0 < |x (σ a)|

theorem isOrderedEnumeration_def (x : n → ℝ) (S : Finset n) {s : ℕ} (σ : Fin s ↪ n) :
    IsOrderedEnumeration x S σ =
      (Finset.map σ Finset.univ = S ∧
        (∀ a b : Fin s, a ≤ b → |x (σ b)| ≤ |x (σ a)|) ∧
        ∀ a : Fin s, 0 < |x (σ a)|) := by rfl

@[simp]
theorem isOrderedEnumeration_iff {x : n → ℝ} {S : Finset n} {s : ℕ} {σ : Fin s ↪ n} :
    IsOrderedEnumeration x S σ ↔
      Finset.map σ Finset.univ = S ∧
        (∀ a b : Fin s, a ≤ b → |x (σ b)| ≤ |x (σ a)|) ∧
        ∀ a : Fin s, 0 < |x (σ a)| := by rfl

/-- Next-element magnitude `|x (σ (i + 1))|` along an ordered enumeration `σ : Fin s ↪ n`,
evaluating to `0` at the boundary `i + 1 ≥ s`. -/
def nextOrderedMag (x : n → ℝ) {s : ℕ} (σ : Fin s ↪ n) (i : ℕ) : ℝ :=
  if h : i + 1 < s then |x (σ ⟨i + 1, h⟩)| else 0

theorem nextOrderedMag_def (x : n → ℝ) {s : ℕ} (σ : Fin s ↪ n) (i : ℕ) :
    nextOrderedMag x σ i = if h : i + 1 < s then |x (σ ⟨i + 1, h⟩)| else 0 := by rfl

@[simp]
theorem nextOrderedMag_of_lt (x : n → ℝ) {s : ℕ} (σ : Fin s ↪ n) {i : ℕ} (h : i + 1 < s) :
    nextOrderedMag x σ i = |x (σ ⟨i + 1, h⟩)| := by
  simp [nextOrderedMag, h]

@[simp]
theorem nextOrderedMag_of_ge (x : n → ℝ) {s : ℕ} (σ : Fin s ↪ n) {i : ℕ} (h : s ≤ i + 1) :
    nextOrderedMag x σ i = 0 := by
  simp [nextOrderedMag, not_lt.mpr h]

theorem nextOrderedMag_nonneg (x : n → ℝ) {s : ℕ} (σ : Fin s ↪ n) (i : ℕ) :
    0 ≤ nextOrderedMag x σ i := by
  by_cases h : i + 1 < s
  · simp [h]
  · simp [Nat.le_of_not_lt h]

private lemma exists_isOrderedEnumeration_aux (x : n → ℝ) :
    ∀ (k : ℕ) (S : Finset n), S.card = k → (∀ i ∈ S, x i ≠ 0) →
      ∃ σ : Fin k ↪ n, IsOrderedEnumeration x S σ
  | 0, S, hcard, _ => by
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hS
    refine ⟨⟨Fin.elim0, fun a ↦ Fin.elim0 a⟩, ?_, fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a⟩
    ext z
    simp
  | k + 1, S, hcard, hnz => by
    classical
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j₀, hj₀, hmax⟩ := S.exists_max_image (fun i ↦ |x i|) hSne
    have hcard_er : (S.erase j₀).card = k := by
      rw [Finset.card_erase_of_mem hj₀, hcard]
      rfl
    obtain ⟨τ, hτ_map, hτ_ord, hτ_pos⟩ := exists_isOrderedEnumeration_aux x k (S.erase j₀) hcard_er
      (fun i hi ↦ hnz i (Finset.mem_of_mem_erase hi))
    let f : Fin (k + 1) → n := Fin.cons j₀ τ
    have hj₀_notMem : ∀ a : Fin k, τ a ≠ j₀ := by
      intro a heq
      have hmem : τ a ∈ S.erase j₀ := by
        rw [← hτ_map]
        exact Finset.mem_map.mpr ⟨a, Finset.mem_univ a, rfl⟩
      exact (Finset.mem_erase.mp hmem).1 heq
    have hf_inj : Function.Injective f := by
      intro a b
      refine Fin.cases ?_ (fun a' ↦ ?_) a <;> refine Fin.cases ?_ (fun b' ↦ ?_) b
      · intro _; rfl
      · intro hab; exfalso; exact hj₀_notMem b' (by simpa [f] using hab.symm)
      · intro hab; exfalso; exact hj₀_notMem a' (by simpa [f] using hab)
      · intro hab; congr 1; exact τ.injective (by simpa [f] using hab)
    let σ : Fin (k + 1) ↪ n := ⟨f, hf_inj⟩
    refine ⟨σ, ?_, ?_, ?_⟩
    · ext z
      simp only [Finset.mem_map, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, rfl⟩
        refine Fin.cases ?_ (fun a' ↦ ?_) a
        · exact hj₀
        · have hmem : τ a' ∈ S.erase j₀ := by
            rw [← hτ_map]
            exact Finset.mem_map.mpr ⟨a', Finset.mem_univ a', rfl⟩
          exact Finset.mem_of_mem_erase hmem
      · intro hz
        by_cases hzj : z = j₀
        · exact ⟨0, by simp [σ, f, hzj]⟩
        · have hmem : z ∈ Finset.map τ Finset.univ := by
            rw [hτ_map]
            exact Finset.mem_erase.mpr ⟨hzj, hz⟩
          obtain ⟨a', -, rfl⟩ := Finset.mem_map.mp hmem
          exact ⟨a'.succ, by simp [σ, f]⟩
    · intro a b
      refine Fin.cases ?_ (fun a' ↦ ?_) a <;> refine Fin.cases ?_ (fun b' ↦ ?_) b
      · intro _; exact le_rfl
      · intro _
        have hmem : τ b' ∈ S := Finset.mem_of_mem_erase (by
          rw [← hτ_map]; exact Finset.mem_map.mpr ⟨b', Finset.mem_univ b', rfl⟩)
        simpa [σ, f] using hmax (τ b') hmem
      · intro hab
        exact absurd hab (not_le.mpr (Fin.succ_pos a'))
      · intro hab
        simpa [σ, f] using hτ_ord a' b' (Fin.succ_le_succ_iff.mp hab)
    · intro a
      refine Fin.cases ?_ (fun a' ↦ ?_) a
      · simpa [σ, f] using abs_pos.mpr (hnz j₀ hj₀)
      · simpa [σ, f] using hτ_pos a'

/-- Every finite set `S` on which `x` is nonzero admits a nonincreasing-magnitude enumeration
`σ : Fin S.card ↪ n`. -/
theorem exists_isOrderedEnumeration {x : n → ℝ} {S : Finset n} (hnz : ∀ i ∈ S, x i ≠ 0) :
    ∃ σ : Fin S.card ↪ n, IsOrderedEnumeration x S σ :=
  exists_isOrderedEnumeration_aux x S.card S rfl hnz

end DictionaryAndNorms

/-! ### Section 2: Column Spans, Residuals, Projected Atoms, and Moore–Penrose Link -/

section ColSpanGeneral

variable {m n : Type*}

/-- Subspace of `EuclideanSpace ℝ m` spanned by the columns of `A` indexed by `Q`. -/
def colSpan (A : Matrix m n ℝ) (Q : Finset n) : Submodule ℝ (EuclideanSpace ℝ m) :=
  Submodule.span ℝ (A.colEuclidean '' (Q : Set n))

theorem colSpan_def (A : Matrix m n ℝ) (Q : Finset n) :
    colSpan A Q = Submodule.span ℝ (A.colEuclidean '' (Q : Set n)) := by rfl

@[simp]
theorem colSpan_empty (A : Matrix m n ℝ) : colSpan A (∅ : Finset n) = ⊥ := by
  simp [colSpan]

theorem mem_colSpan_of_mem (A : Matrix m n ℝ) {Q : Finset n} {i : n} (hi : i ∈ Q) :
    A.colEuclidean i ∈ colSpan A Q :=
  Submodule.subset_span ⟨i, hi, rfl⟩

theorem colSpan_mono (A : Matrix m n ℝ) {Q₁ Q₂ : Finset n} (h : Q₁ ⊆ Q₂) :
    colSpan A Q₁ ≤ colSpan A Q₂ :=
  Submodule.span_mono (Set.image_mono h)

end ColSpanGeneral

section ResidualsAndProjections

variable {m n : Type*} [Fintype m]

/-- Continuous linear map `A_Q : EuclideanSpace ℝ Q →L[ℝ] EuclideanSpace ℝ m` induced by the
submatrix of columns indexed by `Q`. -/
noncomputable def submatrixCLM [DecidableEq n] (A : Matrix m n ℝ) (Q : Finset n) :
    EuclideanSpace ℝ Q →L[ℝ] EuclideanSpace ℝ m :=
  (Matrix.toEuclideanLin (A.submatrix id Subtype.val)).toContinuousLinearMap

theorem submatrixCLM_def [DecidableEq n] (A : Matrix m n ℝ) (Q : Finset n) :
    submatrixCLM A Q =
      (Matrix.toEuclideanLin (A.submatrix id Subtype.val)).toContinuousLinearMap := by rfl

theorem range_submatrixCLM_eq_colSpan [DecidableEq n] (A : Matrix m n ℝ) (Q : Finset n) :
    (submatrixCLM A Q).range = colSpan A Q := by
  ext y
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨z, rfl⟩
    have hz : submatrixCLM A Q z = ∑ q : Q, z q • A.colEuclidean q.1 := by
      ext r
      simp [submatrixCLM, Matrix.mulVec, dotProduct, mul_comm]
    change submatrixCLM A Q z ∈ colSpan A Q
    rw [hz]
    exact Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _ (mem_colSpan_of_mem A q.2)
  · intro hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨i, hi, rfl⟩
      refine ⟨EuclideanSpace.single ⟨i, hi⟩ 1, ?_⟩
      ext r
      simp [submatrixCLM, Matrix.mulVec, dotProduct, Pi.single_apply]
    · exact ⟨0, map_zero _⟩
    · rintro u v _ _ ⟨zu, rfl⟩ ⟨zv, rfl⟩
      exact ⟨zu + zv, map_add _ _ _⟩
    · rintro c u _ ⟨zu, rfl⟩
      exact ⟨c • zu, map_smul _ _ _⟩

/-- Orthogonal projector `P_Q^⊥` onto the orthogonal complement of `colSpan A Q`. -/
noncomputable def orthProjCompl (A : Matrix m n ℝ) (Q : Finset n) :
    EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m :=
  (colSpan A Q)ᗮ.starProjection

theorem orthProjCompl_def (A : Matrix m n ℝ) (Q : Finset n) :
    orthProjCompl A Q = (colSpan A Q)ᗮ.starProjection := by rfl

@[simp]
theorem orthProjCompl_empty (A : Matrix m n ℝ) :
    orthProjCompl A (∅ : Finset n) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ m) := by
  simp [orthProjCompl, Submodule.starProjection_top]

private lemma starProjection_congr_eq {U V : Submodule ℝ (EuclideanSpace ℝ m)} (h : U = V) :
    U.starProjection = V.starProjection := by
  subst h
  rfl

/-- Identity `P_Q^⊥ = I - A_Q A_Q^†` connecting the orthogonal complement projector to the
Moore–Penrose pseudoinverse of `submatrixCLM A Q`. -/
theorem orthProjCompl_eq_id_sub_moorePenrose [DecidableEq n] (A : Matrix m n ℝ) (Q : Finset n) :
    orthProjCompl A Q =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ m) -
        (submatrixCLM A Q).comp
          ((submatrixCLM A Q).moorePenrose (Submodule.isClosed_of_finiteDimensional _)) := by
  rw [ContinuousLinearMap.comp_moorePenrose_eq_starProjection_range, orthProjCompl_def,
    Submodule.starProjection_orthogonal,
    starProjection_congr_eq (range_submatrixCLM_eq_colSpan A Q)]

/-- Data residual `r^Q = P_Q^⊥ y` associated with active index set `Q`. -/
noncomputable def residual (A : Matrix m n ℝ) (Q : Finset n) (y : EuclideanSpace ℝ m) :
    EuclideanSpace ℝ m :=
  orthProjCompl A Q y

theorem residual_def (A : Matrix m n ℝ) (Q : Finset n) (y : EuclideanSpace ℝ m) :
    residual A Q y = orthProjCompl A Q y := by rfl

@[simp]
theorem residual_empty (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m) :
    residual A (∅ : Finset n) y = y := by
  simp [residual]

/-- Projected dictionary atom `ã_i = P_Q^⊥ a_i`. -/
noncomputable def projectedAtom (A : Matrix m n ℝ) (Q : Finset n) (i : n) : EuclideanSpace ℝ m :=
  orthProjCompl A Q (A.colEuclidean i)

theorem projectedAtom_def (A : Matrix m n ℝ) (Q : Finset n) (i : n) :
    projectedAtom A Q i = orthProjCompl A Q (A.colEuclidean i) := by rfl

@[simp]
theorem projectedAtom_empty (A : Matrix m n ℝ) (i : n) :
    projectedAtom A (∅ : Finset n) i = A.colEuclidean i := by
  simp [projectedAtom]

@[simp]
theorem projectedAtom_eq_zero_of_mem (A : Matrix m n ℝ) {Q : Finset n} {i : n} (hi : i ∈ Q) :
    projectedAtom A Q i = 0 := by
  rw [projectedAtom_def, orthProjCompl_def, Submodule.starProjection_apply_eq_zero_iff,
    Submodule.orthogonal_orthogonal]
  exact mem_colSpan_of_mem A hi

theorem projectedAtom_mem_orthogonal (A : Matrix m n ℝ) (Q : Finset n) (i : n) :
    projectedAtom A Q i ∈ (colSpan A Q)ᗮ :=
  Submodule.starProjection_apply_mem _ _

theorem norm_projectedAtom_le_norm_colEuclidean (A : Matrix m n ℝ) (Q : Finset n) (i : n) :
    ‖projectedAtom A Q i‖ ≤ ‖A.colEuclidean i‖ :=
  Submodule.norm_starProjection_apply_le _ _

theorem norm_projectedAtom_le_one {A : Matrix m n ℝ} (hA : IsUnitNormDictionary A) (Q : Finset n)
    (i : n) : ‖projectedAtom A Q i‖ ≤ 1 :=
  (norm_projectedAtom_le_norm_colEuclidean A Q i).trans_eq (hA i)

/-- Normalized projected atom `b̃_i = (‖ã_i‖)⁻¹ • ã_i` (which equals `0` whenever `ã_i = 0`). -/
noncomputable def normalizedProjectedAtom (A : Matrix m n ℝ) (Q : Finset n) (i : n) :
    EuclideanSpace ℝ m :=
  (‖projectedAtom A Q i‖)⁻¹ • projectedAtom A Q i

theorem normalizedProjectedAtom_def (A : Matrix m n ℝ) (Q : Finset n) (i : n) :
    normalizedProjectedAtom A Q i = (‖projectedAtom A Q i‖)⁻¹ • projectedAtom A Q i := by rfl

@[simp]
theorem normalizedProjectedAtom_of_eq_zero {A : Matrix m n ℝ} {Q : Finset n} {i : n}
    (h : projectedAtom A Q i = 0) : normalizedProjectedAtom A Q i = 0 := by
  simp [normalizedProjectedAtom, h]

theorem norm_normalizedProjectedAtom_of_ne_zero {A : Matrix m n ℝ} {Q : Finset n} {i : n}
    (h : projectedAtom A Q i ≠ 0) : ‖normalizedProjectedAtom A Q i‖ = 1 := by
  rw [normalizedProjectedAtom, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

theorem norm_normalizedProjectedAtom_le_one (A : Matrix m n ℝ) (Q : Finset n) (i : n) :
    ‖normalizedProjectedAtom A Q i‖ ≤ 1 := by
  by_cases h : projectedAtom A Q i = 0
  · simp [h]
  · exact (norm_normalizedProjectedAtom_of_ne_zero h).le

theorem normalizedProjectedAtom_empty_of_isUnitNorm {A : Matrix m n ℝ} (hA : IsUnitNormDictionary A)
    (i : n) : normalizedProjectedAtom A (∅ : Finset n) i = A.colEuclidean i := by
  simp [normalizedProjectedAtom, isUnitNormDictionary_iff.mp hA i]

/-- Selector between Orthogonal Matching Pursuit (`omp`) and Orthogonal Least Squares (`ols`). -/
inductive OxxAlg : Type
  /-- Orthogonal Matching Pursuit: selects the unselected atom maximizing `|⟪a_i, r^Q⟫_ℝ|`. -/
  | omp
  /-- Orthogonal Least Squares: selects the unselected atom minimizing `‖r^{Q ∪ {i}}‖`. -/
  | ols
  deriving DecidableEq, Repr

/-- Unified projected test vector `c̃_i` (`projectedAtom` for OMP, `normalizedProjectedAtom` for
OLS). -/
noncomputable def oxxAtom (alg : OxxAlg) (A : Matrix m n ℝ) (Q : Finset n) (i : n) :
    EuclideanSpace ℝ m :=
  match alg with
  | .omp => projectedAtom A Q i
  | .ols => normalizedProjectedAtom A Q i

theorem oxxAtom_def (alg : OxxAlg) (A : Matrix m n ℝ) (Q : Finset n) (i : n) :
    oxxAtom alg A Q i =
      match alg with
      | .omp => projectedAtom A Q i
      | .ols => normalizedProjectedAtom A Q i := by rfl

@[simp]
theorem oxxAtom_omp (A : Matrix m n ℝ) (Q : Finset n) (i : n) :
    oxxAtom .omp A Q i = projectedAtom A Q i := by rfl

@[simp]
theorem oxxAtom_ols (A : Matrix m n ℝ) (Q : Finset n) (i : n) :
    oxxAtom .ols A Q i = normalizedProjectedAtom A Q i := by rfl

@[simp]
theorem oxxAtom_eq_zero_of_mem (alg : OxxAlg) (A : Matrix m n ℝ) {Q : Finset n} {i : n}
    (hi : i ∈ Q) : oxxAtom alg A Q i = 0 := by
  cases alg <;> simp [projectedAtom_eq_zero_of_mem A hi]

theorem oxxAtom_empty_of_isUnitNorm (alg : OxxAlg) {A : Matrix m n ℝ} (hA : IsUnitNormDictionary A)
    (i : n) : oxxAtom alg A (∅ : Finset n) i = A.colEuclidean i := by
  cases alg
  · simp
  · simp [normalizedProjectedAtom_empty_of_isUnitNorm hA]

theorem norm_oxxAtom_le_one (alg : OxxAlg) {A : Matrix m n ℝ} (hA : IsUnitNormDictionary A)
    (Q : Finset n) (i : n) : ‖oxxAtom alg A Q i‖ ≤ 1 := by
  cases alg
  · exact norm_projectedAtom_le_one hA Q i
  · exact norm_normalizedProjectedAtom_le_one A Q i

/-- Expansion of the noisy residual `r^Q = (∑_{i ∉ Q} x_i • ã_i) + P_Q^⊥ w`. -/
theorem residual_linearMeasurement_eq [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (Q : Finset n)
    (x : n → ℝ) (w : EuclideanSpace ℝ m) :
    residual A Q (linearMeasurement A x w) =
      (∑ i ∈ Qᶜ, x i • projectedAtom A Q i) + orthProjCompl A Q w := by
  rw [residual_def, linearMeasurement_eq_sum_add, map_add, map_sum]
  congr 1
  rw [← Finset.sum_add_sum_compl Q]
  have hQ : ∑ i ∈ Q, orthProjCompl A Q (x i • A.colEuclidean i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [map_smul, ← projectedAtom_def, projectedAtom_eq_zero_of_mem A hi, smul_zero]
  rw [hQ, zero_add]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, projectedAtom_def]

/-- Expansion of the noiseless residual `r^Q = ∑_{i ∉ Q} x_i • ã_i`. -/
theorem residual_noiselessMeasurement_eq [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
    (Q : Finset n) (x : n → ℝ) :
    residual A Q (noiselessMeasurement A x) = ∑ i ∈ Qᶜ, x i • projectedAtom A Q i := by
  simpa using residual_linearMeasurement_eq A Q x 0

end ResidualsAndProjections

end Papers.arxiv_1401_7533
