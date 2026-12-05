module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen Zhang, Jinchuan Hou, Xiaofei Qi, "Maps
   preserving peripheral spectrum of generalized Jordan products of operators", arXiv:1402.0946v1,
   https://arxiv.org/abs/1402.0946. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.LinearMap.FiniteRange
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Dimension.LinearMap
public import TauCeti.Analysis.Normed.Module.Dual.Spectrum

import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Normed.Algebra.Spectrum

/-!
# Peripheral Spectrum, Generalized Jordan Products, and Standard Operator Algebras

This module develops the foundational operator-theoretic definitions and algebraic/spectral
invariance properties for maps preserving the peripheral spectrum of generalized Jordan products
between standard operator algebras on complex Banach spaces, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-1402.0946».peripheralSpectrum`: the peripheral spectrum
  `{z ∈ spectrum ℂ T | (‖z‖₊ : ℝ≥0∞) = spectralRadius ℂ T}` of a bounded linear operator `T`,
  together with nonemptiness, scaling, similarity invariance, Banach-transpose invariance, and
  commutativity `peripheralSpectrum (A * B) = peripheralSpectrum (B * A)`.
* `Papers.«arxiv-1402.0946».IsGenProductWord`, `Papers.«arxiv-1402.0946».genProd`,
  `Papers.«arxiv-1402.0946».genJordanProd`: generalized products and generalized Jordan
  products associated to a surjective word containing at least one symbol of multiplicity one,
  specializations to the Jordan and Jordan triple products, substitution reduction
  `genJordanProd_subst_unique` to `B ^ r * A * B ^ s + B ^ s * A * B ^ r`, and invariance of the
  peripheral spectrum under roots-of-unity multiples of spatial similarities and Banach-transpose
  similarities (`peripheralSpectrum_genJordanProd_smul_conj`,
  `peripheralSpectrum_genJordanProd_smul_conj_precomp`).
* `Papers.«arxiv-1402.0946».IsStandardOperatorAlgebra`,
  `Papers.«arxiv-1402.0946».finiteRankSubalgebra`: standard operator algebras as non-unital
  subalgebras containing all bounded finite-rank operators, and the minimal standard operator
  algebra of continuous finite-rank operators.
* `Papers.«arxiv-1402.0946».exists_strongDual_apply_eq_of_linearIndependent`: Hahn–Banach
  interpolation of arbitrary target scalars on finite linearly independent tuples.
* `Papers.«arxiv-1402.0946».rankOneOp`, `Papers.«arxiv-1402.0946».rankOneIdempotents`: rank-one
  bounded operators `x ⊗ f` and rank-one idempotents `ℐ₁(X)`.

## Source correspondence

* `main.tex` (`arXiv:1402.0946v1`), Section 1, Definition 1.1
  (lines 91–102): `IsGenProductWord`, `genProd`, `genJordanProd`.
* Section 1, peripheral spectrum (lines 117–123): `peripheralSpectrum`.
* Section 1, standard operator algebras and reverse implication of Theorem 1.2 (lines 152–184):
  `IsStandardOperatorAlgebra`, `finiteRankSubalgebra`,
  `peripheralSpectrum_genJordanProd_smul_conj`,
  `peripheralSpectrum_genJordanProd_smul_conj_precomp`.
* Section 3, substitution reduction and rank-one idempotents (lines 660–685):
  `genJordanProd_subst_unique`, `rankOneOp`, `rankOneIdempotents`.
-/

@[expose] public section

open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_1402_0946

/-! ### Peripheral spectrum -/

/-- The peripheral spectrum `σ_π(T)` of a bounded linear operator `T` on a complex normed space,
consisting of all spectral values whose modulus equals the spectral radius of `T`. -/
noncomputable def peripheralSpectrum {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) : Set ℂ :=
  {z ∈ spectrum ℂ T | (‖z‖₊ : ℝ≥0∞) = spectralRadius ℂ T}

/-- Definitional unfolding of `peripheralSpectrum`. -/
theorem peripheralSpectrum_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) :
    peripheralSpectrum T = {z ∈ spectrum ℂ T | (‖z‖₊ : ℝ≥0∞) = spectralRadius ℂ T} :=
  rfl

/-- Membership in `peripheralSpectrum T` means membership in `spectrum ℂ T` with `‖z‖₊` equal to
the spectral radius. -/
@[simp, grind =]
theorem mem_peripheralSpectrum_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {T : X →L[ℂ] X} {z : ℂ} :
    z ∈ peripheralSpectrum T ↔ z ∈ spectrum ℂ T ∧ (‖z‖₊ : ℝ≥0∞) = spectralRadius ℂ T :=
  Iff.rfl

/-- The peripheral spectrum is contained in the spectrum. -/
theorem peripheralSpectrum_subset_spectrum {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) :
    peripheralSpectrum T ⊆ spectrum ℂ T :=
  fun _ hz ↦ hz.1

/-- An element belongs to `peripheralSpectrum T` if and only if it belongs to `spectrum ℂ T` and
dominates every spectral value of `T` in norm. -/
theorem mem_peripheralSpectrum_iff_forall_norm_le {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {T : X →L[ℂ] X} {z : ℂ} :
    z ∈ peripheralSpectrum T ↔ z ∈ spectrum ℂ T ∧ ∀ w ∈ spectrum ℂ T, ‖w‖ ≤ ‖z‖ := by
  rw [mem_peripheralSpectrum_iff, spectralRadius_eq_of_unital]
  refine and_congr_right fun hz ↦ ⟨fun h w hw ↦ ?_, fun h ↦ ?_⟩
  · have hle : (‖w‖₊ : ℝ≥0∞) ≤ ⨆ k ∈ spectrum ℂ T, (‖k‖₊ : ℝ≥0∞) :=
      le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ T) ↦ (‖k‖₊ : ℝ≥0∞)) w hw
    rw [← h, ENNReal.coe_le_coe] at hle
    exact hle
  · refine le_antisymm ?_ (iSup₂_le fun w hw ↦ ?_)
    · exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ T) ↦ (‖k‖₊ : ℝ≥0∞)) z hz
    · exact ENNReal.coe_le_coe.mpr (h w hw)

/-- Two operators with equal complex spectra have equal peripheral spectra. -/
theorem peripheralSpectrum_eq_of_spectrum_eq {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂]
    {S : X₁ →L[ℂ] X₁} {T : X₂ →L[ℂ] X₂} (h : spectrum ℂ S = spectrum ℂ T) :
    peripheralSpectrum S = peripheralSpectrum T := by
  ext z
  simp only [mem_peripheralSpectrum_iff_forall_norm_le, h]

/-- On a nontrivial complex Banach space, the peripheral spectrum of every bounded operator is
nonempty. -/
theorem peripheralSpectrum_nonempty {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] [Nontrivial X] (T : X →L[ℂ] X) :
    (peripheralSpectrum T).Nonempty :=
  spectrum.exists_nnNorm_eq_spectralRadius T

/-- On a nontrivial complex normed space, the peripheral spectrum of `0` is `{0}`. -/
@[simp]
theorem peripheralSpectrum_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [Nontrivial X] :
    peripheralSpectrum (0 : X →L[ℂ] X) = {0} := by
  ext z
  simp [mem_peripheralSpectrum_iff]

/-- On a nontrivial complex normed space, the peripheral spectrum of a scalar multiple of the
identity `c • 1` is `{c}`. -/
@[simp]
theorem peripheralSpectrum_smul_one {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [Nontrivial X] (c : ℂ) :
    peripheralSpectrum (c • (1 : X →L[ℂ] X)) = {c} := by
  ext z
  have hspec : spectrum ℂ (c • (1 : X →L[ℂ] X)) = {c} := by
    rw [← Algebra.algebraMap_eq_smul_one, spectrum.scalar_eq]
  rw [mem_peripheralSpectrum_iff_forall_norm_le, hspec]
  simp only [Set.mem_singleton_iff, forall_eq]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rw [h]⟩⟩

/-- On a nontrivial complex Banach space, the peripheral spectrum of `T` equals `{0}` if and only
if the spectral radius of `T` vanishes. -/
theorem peripheralSpectrum_eq_singleton_zero_iff {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] [Nontrivial X] (T : X →L[ℂ] X) :
    peripheralSpectrum T = {0} ↔ spectralRadius ℂ T = 0 := by
  constructor
  · intro h
    have h0 : (0 : ℂ) ∈ peripheralSpectrum T := by simp [h]
    simpa using h0.2.symm
  · intro h
    have hsub : peripheralSpectrum T ⊆ {0} :=
      (peripheralSpectrum_subset_spectrum T).trans
        (TauCeti.spectralRadius_eq_zero_iff_spectrum_subset_singleton_zero.mp h)
    obtain ⟨w, hw⟩ := peripheralSpectrum_nonempty T
    have hw0 : w = 0 := hsub hw
    ext z
    constructor
    · intro hz; exact hsub hz
    · intro hz; rw [Set.mem_singleton_iff.mp hz, ← hw0]; exact hw

/-- On a nontrivial complex Banach space, scalar multiplication scales the peripheral spectrum:
`σ_π(c • T) = c • σ_π(T)`. -/
theorem peripheralSpectrum_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] [Nontrivial X] (c : ℂ) (T : X →L[ℂ] X) :
    peripheralSpectrum (c • T) = c • peripheralSpectrum T := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, peripheralSpectrum_zero,
      Set.zero_smul_set (peripheralSpectrum_nonempty T)]
    rfl
  · have hspec : spectrum ℂ (c • T) = c • spectrum ℂ T :=
      spectrum.smul_eq_smul c T (spectrum.nonempty T)
    ext z
    simp only [mem_peripheralSpectrum_iff_forall_norm_le, hspec, Set.mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hmax⟩
      refine ⟨w, ⟨hw, fun u hu ↦ ?_⟩, rfl⟩
      have hcu : ‖c * u‖ ≤ ‖c * w‖ := hmax (c * u) ⟨u, hu, rfl⟩
      simpa only [norm_mul, mul_le_mul_iff_right₀ (norm_pos_iff.mpr hc)] using hcu
    · rintro ⟨w, ⟨hw, hmax⟩, rfl⟩
      refine ⟨⟨w, hw, rfl⟩, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      simp only [norm_mul]
      exact mul_le_mul_of_nonneg_left (hmax u hu) (norm_nonneg c)

/-- Negation negates the peripheral spectrum. -/
@[simp]
theorem peripheralSpectrum_neg {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) :
    peripheralSpectrum (-T) = -peripheralSpectrum T := by
  ext z
  simp only [mem_peripheralSpectrum_iff_forall_norm_le, ← spectrum.neg_eq, Set.mem_neg, norm_neg]
  exact and_congr_right fun _ ↦ ⟨fun h w hw ↦ by simpa using h (-w) (by simpa using hw),
    fun h w hw ↦ by simpa using h (-w) hw⟩

/-- Conjugation by a continuous linear equivalence preserves the peripheral spectrum. -/
@[simp]
theorem peripheralSpectrum_conj {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂]
    (e : X₁ ≃L[ℂ] X₂) (T : X₁ →L[ℂ] X₁) :
    peripheralSpectrum ((e : X₁ →L[ℂ] X₂) ∘L T ∘L (e.symm : X₂ →L[ℂ] X₁)) =
      peripheralSpectrum T := by
  apply peripheralSpectrum_eq_of_spectrum_eq
  exact AlgEquiv.spectrum_eq e.conjContinuousAlgEquiv.toAlgEquiv T

/-- Taking the Banach transpose preserves the peripheral spectrum on a complex Banach space. -/
@[simp]
theorem peripheralSpectrum_precomp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (T : X →L[ℂ] X) :
    peripheralSpectrum (ContinuousLinearMap.precomp ℂ T :
        StrongDual ℂ X →L[ℂ] StrongDual ℂ X) =
      peripheralSpectrum T :=
  peripheralSpectrum_eq_of_spectrum_eq (ContinuousLinearMap.spectrum_precomp T)

/-- The spectral radius of a product of two operators is symmetric: `r(A B) = r(B A)`. -/
theorem spectralRadius_mul_comm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (A B : X →L[ℂ] X) :
    spectralRadius ℂ (A * B) = spectralRadius ℂ (B * A) := by
  have haux : ∀ T : X →L[ℂ] X,
      spectralRadius ℂ T = ⨆ z ∈ spectrum ℂ T \ {0}, (‖z‖₊ : ℝ≥0∞) := by
    intro T
    rw [spectralRadius_eq_of_unital]
    refine le_antisymm (iSup₂_le fun z hz ↦ ?_)
      (iSup₂_le fun z hz ↦ le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ T) ↦ (‖k‖₊ : ℝ≥0∞)) z hz.1)
    rcases eq_or_ne z 0 with rfl | hz0
    · simp
    · exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ T \ {0}) ↦ (‖k‖₊ : ℝ≥0∞)) z ⟨hz, hz0⟩
  rw [haux (A * B), haux (B * A), spectrum.nonzero_mul_comm A B]

/-- Nonzero elements of the peripheral spectrum commute under operator multiplication. -/
theorem peripheralSpectrum_diff_zero_mul_comm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (A B : X →L[ℂ] X) :
    peripheralSpectrum (A * B) \ {0} = peripheralSpectrum (B * A) \ {0} := by
  ext z
  simp only [Set.mem_sdiff, mem_peripheralSpectrum_iff, Set.mem_singleton_iff,
    spectralRadius_mul_comm A B]
  have hcomm := Set.ext_iff.mp (spectrum.nonzero_mul_comm A B) z
  simp only [Set.mem_sdiff, Set.mem_singleton_iff] at hcomm
  tauto

/-- On a nontrivial complex Banach space, the peripheral spectrum of a product of two bounded
operators is symmetric: `σ_π(A B) = σ_π(B A)`. -/
theorem peripheralSpectrum_mul_comm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] [Nontrivial X] (A B : X →L[ℂ] X) :
    peripheralSpectrum (A * B) = peripheralSpectrum (B * A) := by
  by_cases hr : spectralRadius ℂ (A * B) = 0
  · have hr' : spectralRadius ℂ (B * A) = 0 := (spectralRadius_mul_comm B A).trans hr
    rw [(peripheralSpectrum_eq_singleton_zero_iff (A * B)).mpr hr,
      (peripheralSpectrum_eq_singleton_zero_iff (B * A)).mpr hr']
  · have hno0 : ∀ {T : X →L[ℂ] X}, spectralRadius ℂ T ≠ 0 → 0 ∉ peripheralSpectrum T := by
      intro T hT h0
      exact hT (by simpa using h0.2.symm)
    have hr' : spectralRadius ℂ (B * A) ≠ 0 := by rwa [spectralRadius_mul_comm B A]
    rw [← Set.sdiff_singleton_eq_self (hno0 hr), ← Set.sdiff_singleton_eq_self (hno0 hr'),
      peripheralSpectrum_diff_zero_mul_comm]

/-! ### Generalized products and generalized Jordan products -/

/-- A word `idx : Fin m → Fin k` defines a generalized product pattern if every symbol in `Fin k`
appears at least once and at least one symbol appears at a unique position `p : Fin m`. -/
def IsGenProductWord {k m : ℕ} (idx : Fin m → Fin k) : Prop :=
  Function.Surjective idx ∧ ∃ p : Fin m, ∀ q : Fin m, q ≠ p → idx q ≠ idx p

/-- Definitional unfolding of `IsGenProductWord`. -/
theorem isGenProductWord_def {k m : ℕ} (idx : Fin m → Fin k) :
    IsGenProductWord idx ↔
      Function.Surjective idx ∧ ∃ p : Fin m, ∀ q : Fin m, q ≠ p → idx q ≠ idx p :=
  Iff.rfl

/-- Characterization of `IsGenProductWord`. -/
@[simp, grind =]
theorem isGenProductWord_iff {k m : ℕ} {idx : Fin m → Fin k} :
    IsGenProductWord idx ↔
      Function.Surjective idx ∧ ∃ p : Fin m, ∀ q : Fin m, q ≠ p → idx q ≠ idx p :=
  Iff.rfl

/-- Any valid generalized product word has positive word length `0 < m`. -/
theorem IsGenProductWord.pos_left {k m : ℕ} {idx : Fin m → Fin k} (h : IsGenProductWord idx) :
    0 < m := by
  obtain ⟨_, p, _⟩ := h
  exact Fin.pos p

/-- Any valid generalized product word has a positive number of variables `0 < k`. -/
theorem IsGenProductWord.pos_right {k m : ℕ} {idx : Fin m → Fin k} (h : IsGenProductWord idx) :
    0 < k := by
  obtain ⟨_, p, _⟩ := h
  exact Fin.pos (idx p)

/-- In a valid generalized product word, the word length `m` is at least the arity `k`. -/
theorem IsGenProductWord.le {k m : ℕ} {idx : Fin m → Fin k} (h : IsGenProductWord idx) :
    k ≤ m := by
  simpa using Fintype.card_le_of_surjective idx h.1

/-- The generalized product `T_{i_1} T_{i_2} ⋯ T_{i_m}` of a tuple `T : Fin k → M` along a word
`idx : Fin m → Fin k`. -/
def genProd {M : Type*} [Monoid M] {k m : ℕ} (idx : Fin m → Fin k) (T : Fin k → M) : M :=
  (List.ofFn (fun j : Fin m ↦ T (idx j))).prod

/-- Definitional unfolding of `genProd`. -/
theorem genProd_def {M : Type*} [Monoid M] {k m : ℕ} (idx : Fin m → Fin k) (T : Fin k → M) :
    genProd idx T = (List.ofFn (fun j : Fin m ↦ T (idx j))).prod :=
  rfl

/-- The generalized Jordan product `T_{i_1} ⋯ T_{i_m} + T_{i_m} ⋯ T_{i_1}` of `T : Fin k → R` along
`idx : Fin m → Fin k`. -/
def genJordanProd {R : Type*} [Semiring R] {k m : ℕ} (idx : Fin m → Fin k) (T : Fin k → R) : R :=
  genProd idx T + (List.ofFn (fun j : Fin m ↦ T (idx j))).reverse.prod

/-- Definitional unfolding of `genJordanProd`. -/
theorem genJordanProd_def {R : Type*} [Semiring R] {k m : ℕ} (idx : Fin m → Fin k)
    (T : Fin k → R) :
    genJordanProd idx T = genProd idx T + (List.ofFn (fun j : Fin m ↦ T (idx j))).reverse.prod :=
  rfl

private theorem list_reverse_ofFn {α : Type*} {m : ℕ} (f : Fin m → α) :
    (List.ofFn f).reverse = List.ofFn (f ∘ Fin.rev) := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp only [List.getElem_reverse, List.length_ofFn, List.getElem_ofFn, Function.comp_apply]
    congr 1
    ext
    simp [Fin.val_rev]
    omega

/-- The generalized Jordan product equals the sum of `genProd` along `idx` and `idx ∘ Fin.rev`. -/
theorem genJordanProd_eq_add_rev {R : Type*} [Semiring R] {k m : ℕ} (idx : Fin m → Fin k)
    (T : Fin k → R) :
    genJordanProd idx T = genProd idx T + genProd (idx ∘ Fin.rev) T := by
  rw [genJordanProd_def, list_reverse_ofFn]
  rfl

/-- The identity word `![0, 1]` on two letters is a valid generalized product word. -/
theorem isGenProductWord_jordan : IsGenProductWord (![0, 1] : Fin 2 → Fin 2) := by
  refine ⟨?_, 0, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · intro q hq
    fin_cases q
    · exact (hq rfl).elim
    · decide

/-- Specializing `genJordanProd` to `![0, 1]` yields the binary Jordan product `T₀ T₁ + T₁ T₀`. -/
@[simp]
theorem genJordanProd_jordan {R : Type*} [Semiring R] (T : Fin 2 → R) :
    genJordanProd (![0, 1] : Fin 2 → Fin 2) T = T 0 * T 1 + T 1 * T 0 := by
  simp [genJordanProd_def, genProd_def, List.ofFn_succ]

/-- The identity word `![0, 1, 2]` on three letters is a valid generalized product word. -/
theorem isGenProductWord_jordanTriple : IsGenProductWord (![0, 1, 2] : Fin 3 → Fin 3) := by
  refine ⟨?_, 0, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  · intro q hq
    fin_cases q
    · exact (hq rfl).elim
    · decide
    · decide

/-- Specializing `genJordanProd` to `![0, 1, 2]` yields the Jordan triple product
`T₀ T₁ T₂ + T₂ T₁ T₀`. -/
@[simp]
theorem genJordanProd_jordanTriple {R : Type*} [Semiring R] (T : Fin 3 → R) :
    genJordanProd (![0, 1, 2] : Fin 3 → Fin 3) T = T 0 * T 1 * T 2 + T 2 * T 1 * T 0 := by
  simp [genJordanProd_def, genProd_def, List.ofFn_succ, mul_assoc]

private theorem list_ofFn_ite_unique_prod {M : Type*} [Monoid M] :
    ∀ {m : ℕ} (p : Fin m) (A B : M),
      (List.ofFn (fun j : Fin m ↦ if j = p then A else B)).prod =
        B ^ (p : ℕ) * A * B ^ (m - 1 - (p : ℕ))
  | 0, p, _, _ => Fin.elim0 p
  | m + 1, p, A, B => by
      refine Fin.cases ?_ ?_ p
      · rw [List.ofFn_succ]
        simp
      · intro p'
        have h0 : (if (0 : Fin (m + 1)) = p'.succ then A else B) = B :=
          ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Fin.succ_ne_zero p')
        have htail : (fun j : Fin m ↦ if j.succ = p'.succ then A else B) =
            fun j : Fin m ↦ if j = p' then A else B := by
          ext j
          simp [Fin.succ_inj]
        rw [List.ofFn_succ, List.prod_cons, h0, htail, list_ofFn_ite_unique_prod p' A B,
          Fin.val_succ]
        have hsub : m + 1 - 1 - ((p' : ℕ) + 1) = m - 1 - (p' : ℕ) := by omega
        rw [hsub, pow_succ']
        simp only [mul_assoc]

/-- Substituting `A` at a symbol appearing uniquely at position `p` and `B` at all other symbols
reduces `genProd` to `B ^ p * A * B ^ (m - 1 - p)`. -/
theorem genProd_subst_unique {M : Type*} [Monoid M] {k m : ℕ} (idx : Fin m → Fin k) (p : Fin m)
    (hp : ∀ q : Fin m, q ≠ p → idx q ≠ idx p) (A B : M) :
    genProd idx (fun i ↦ if i = idx p then A else B) =
      B ^ (p : ℕ) * A * B ^ (m - 1 - (p : ℕ)) := by
  have hfun : (fun j : Fin m ↦ if idx j = idx p then A else B) =
      fun j : Fin m ↦ if j = p then A else B := by
    ext j
    by_cases hjp : j = p
    · subst hjp; simp
    · simp [hjp, hp j hjp]
  rw [genProd_def, hfun, list_ofFn_ite_unique_prod]

/-- Substituting `A` at a symbol appearing uniquely at position `p` and `B` at all other symbols
reduces `genJordanProd` to `B ^ r * A * B ^ s + B ^ s * A * B ^ r` where `r = p`,
`s = m - 1 - p`, and `r + s + 1 = m`. -/
theorem genJordanProd_subst_unique {R : Type*} [Semiring R] {k m : ℕ} (idx : Fin m → Fin k)
    (p : Fin m) (hp : ∀ q : Fin m, q ≠ p → idx q ≠ idx p) (A B : R) :
    genJordanProd idx (fun i ↦ if i = idx p then A else B) =
      B ^ (p : ℕ) * A * B ^ (m - 1 - (p : ℕ)) +
        B ^ (m - 1 - (p : ℕ)) * A * B ^ (p : ℕ) := by
  rw [genJordanProd_eq_add_rev, genProd_subst_unique idx p hp A B]
  have hrev_unique : ∀ q : Fin m, q ≠ p.rev → (idx ∘ Fin.rev) q ≠ (idx ∘ Fin.rev) p.rev := by
    intro q hq
    simp only [Function.comp_apply, Fin.rev_rev]
    apply hp q.rev
    intro hqr
    exact hq (by simpa using congrArg Fin.rev hqr)
  have hrev_idx : (idx ∘ Fin.rev) p.rev = idx p := by simp
  have h2 := genProd_subst_unique (idx ∘ Fin.rev) p.rev hrev_unique A B
  rw [hrev_idx] at h2
  have hp1 : (p.rev : ℕ) = m - 1 - (p : ℕ) := by
    have := p.isLt
    simp [Fin.val_rev]
    omega
  have hp2 : m - 1 - (m - 1 - (p : ℕ)) = (p : ℕ) := by
    have := p.isLt
    omega
  rw [hp1, hp2] at h2
  rw [h2]

/-- The exponents `r = p` and `s = m - 1 - p` in `genJordanProd_subst_unique` satisfy
`r + s + 1 = m`. -/
theorem add_sub_add_one_of_fin {m : ℕ} (p : Fin m) :
    (p : ℕ) + (m - 1 - (p : ℕ)) + 1 = m := by
  have := p.isLt
  omega

/-- Nonempty generalized products preserve membership in any non-unital subalgebra. -/
theorem genProd_mem_of_pos {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (𝒜 : NonUnitalSubalgebra R A) {k m : ℕ} (hm : 0 < m) (idx : Fin m → Fin k) (T : Fin k → A)
    (hT : ∀ i, T i ∈ 𝒜) :
    genProd idx T ∈ 𝒜 := by
  have hlist : ∀ l : List A, l ≠ [] → (∀ a ∈ l, a ∈ 𝒜) → l.prod ∈ 𝒜 := by
    intro l
    induction l with
    | nil => intro h; exact (h rfl).elim
    | cons a tl ih =>
      intro _ ha
      cases tl with
      | nil => simpa using ha a List.mem_cons_self
      | cons b tl' =>
        rw [List.prod_cons]
        exact 𝒜.mul_mem (ha a List.mem_cons_self)
          (ih (List.cons_ne_nil b tl') fun x hx ↦ ha x (List.mem_cons_of_mem a hx))
  apply hlist
  · intro hnil
    have hlen := congrArg List.length hnil
    simp only [List.length_ofFn, List.length_nil] at hlen
    omega
  · intro a ha
    rw [List.mem_ofFn] at ha
    obtain ⟨j, rfl⟩ := ha
    exact hT (idx j)

/-- Nonempty generalized Jordan products preserve membership in any non-unital subalgebra. -/
theorem genJordanProd_mem_of_pos {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (𝒜 : NonUnitalSubalgebra R A) {k m : ℕ} (hm : 0 < m) (idx : Fin m → Fin k) (T : Fin k → A)
    (hT : ∀ i, T i ∈ 𝒜) :
    genJordanProd idx T ∈ 𝒜 := by
  rw [genJordanProd_eq_add_rev]
  exact 𝒜.add_mem (genProd_mem_of_pos 𝒜 hm idx T hT)
    (genProd_mem_of_pos 𝒜 hm (idx ∘ Fin.rev) T hT)

private theorem list_prod_smul {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (c : R) (l : List A) :
    (l.map (fun x ↦ c • x)).prod = c ^ l.length • l.prod := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.map_cons, List.prod_cons, List.prod_cons, ih, smul_mul_smul_comm, ← pow_succ',
      List.length_cons]

/-- Scaling every input by `c` scales `genProd` by `c ^ m`. -/
theorem genProd_smul {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] {k m : ℕ}
    (idx : Fin m → Fin k) (c : R) (T : Fin k → A) :
    genProd idx (fun i ↦ c • T i) = c ^ m • genProd idx T := by
  have hmap : List.ofFn (fun j : Fin m ↦ c • T (idx j)) =
      (List.ofFn (fun j : Fin m ↦ T (idx j))).map (fun x ↦ c • x) := by
    rw [List.map_ofFn]
    rfl
  rw [genProd_def, hmap, list_prod_smul, List.length_ofFn, ← genProd_def]

/-- Scaling every input by `c` scales `genJordanProd` by `c ^ m`. -/
theorem genJordanProd_smul {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] {k m : ℕ}
    (idx : Fin m → Fin k) (c : R) (T : Fin k → A) :
    genJordanProd idx (fun i ↦ c • T i) = c ^ m • genJordanProd idx T := by
  rw [genJordanProd_eq_add_rev, genJordanProd_eq_add_rev, genProd_smul, genProd_smul, smul_add]

/-- Any ring homomorphism preserves `genProd`. -/
theorem map_genProd {F R₁ R₂ : Type*} [Monoid R₁] [Monoid R₂] [FunLike F R₁ R₂]
    [MonoidHomClass F R₁ R₂] (φ : F) {k m : ℕ} (idx : Fin m → Fin k) (T : Fin k → R₁) :
    φ (genProd idx T) = genProd idx (fun i ↦ φ (T i)) := by
  rw [genProd_def, map_list_prod, List.map_ofFn]
  rfl

/-- Any semiring homomorphism preserves `genJordanProd`. -/
theorem map_genJordanProd {F R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂] [FunLike F R₁ R₂]
    [RingHomClass F R₁ R₂] (φ : F) {k m : ℕ} (idx : Fin m → Fin k) (T : Fin k → R₁) :
    φ (genJordanProd idx T) = genJordanProd idx (fun i ↦ φ (T i)) := by
  rw [genJordanProd_eq_add_rev, genJordanProd_eq_add_rev, map_add, map_genProd, map_genProd]

private theorem precomp_list_prod {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (l : List (X →L[ℂ] X)) :
    (ContinuousLinearMap.precomp ℂ l.prod : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) =
      (l.map (fun T ↦ (ContinuousLinearMap.precomp ℂ T :
        StrongDual ℂ X →L[ℂ] StrongDual ℂ X))).reverse.prod := by
  induction l with
  | nil =>
    ext f x
    simp
  | cons a tl ih =>
    rw [List.prod_cons, List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton,
      ← ih]
    ext f x
    simp

/-- The Banach transpose `precomp ℂ` commutes with the generalized Jordan product by exchanging
the forward and reverse products. -/
theorem precomp_genJordanProd {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {k m : ℕ}
    (idx : Fin m → Fin k) (T : Fin k → X →L[ℂ] X) :
    (ContinuousLinearMap.precomp ℂ (genJordanProd idx T) :
        StrongDual ℂ X →L[ℂ] StrongDual ℂ X) =
      genJordanProd idx (fun i ↦ (ContinuousLinearMap.precomp ℂ (T i) :
        StrongDual ℂ X →L[ℂ] StrongDual ℂ X)) := by
  have hadd : ∀ A B : X →L[ℂ] X,
      (ContinuousLinearMap.precomp ℂ (A + B) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) =
        ContinuousLinearMap.precomp ℂ A + ContinuousLinearMap.precomp ℂ B := by
    intro A B; ext f x; simp
  rw [genJordanProd_def, hadd, genProd_def, precomp_list_prod, precomp_list_prod]
  simp only [List.map_reverse, List.reverse_reverse, List.map_ofFn]
  rw [add_comm]
  rfl

/-- Conjugating operators by a continuous linear equivalence and scaling by an `m`-th root of unity
preserves the peripheral spectrum of any `m`-fold generalized Jordan product. -/
theorem peripheralSpectrum_genJordanProd_smul_conj {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂]
    {k m : ℕ} (idx : Fin m → Fin k) (e : X₁ ≃L[ℂ] X₂) {c : ℂ} (hc : c ^ m = 1)
    (T : Fin k → X₁ →L[ℂ] X₁) :
    peripheralSpectrum (genJordanProd idx
        (fun i ↦ c • ((e : X₁ →L[ℂ] X₂) ∘L T i ∘L (e.symm : X₂ →L[ℂ] X₁)))) =
      peripheralSpectrum (genJordanProd idx T) := by
  rw [genJordanProd_smul, hc, one_smul]
  have hconj : genJordanProd idx (fun i ↦ (e : X₁ →L[ℂ] X₂) ∘L T i ∘L (e.symm : X₂ →L[ℂ] X₁)) =
      (e : X₁ →L[ℂ] X₂) ∘L genJordanProd idx T ∘L (e.symm : X₂ →L[ℂ] X₁) :=
    (map_genJordanProd e.conjContinuousAlgEquiv.toAlgHom idx T).symm
  rw [hconj, peripheralSpectrum_conj]

/-- Taking the Banach transpose, conjugating by a continuous linear equivalence on `StrongDual`,
and scaling by an `m`-th root of unity preserves the peripheral spectrum of any `m`-fold
generalized Jordan product. -/
theorem peripheralSpectrum_genJordanProd_smul_conj_precomp {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℂ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂]
    {k m : ℕ} (idx : Fin m → Fin k) (e : StrongDual ℂ X₁ ≃L[ℂ] X₂) {c : ℂ} (hc : c ^ m = 1)
    (T : Fin k → X₁ →L[ℂ] X₁) :
    peripheralSpectrum (genJordanProd idx
        (fun i ↦ c • ((e : StrongDual ℂ X₁ →L[ℂ] X₂) ∘L
          ContinuousLinearMap.precomp ℂ (T i) ∘L (e.symm : X₂ →L[ℂ] StrongDual ℂ X₁)))) =
      peripheralSpectrum (genJordanProd idx T) := by
  rw [peripheralSpectrum_genJordanProd_smul_conj idx e hc, ← precomp_genJordanProd,
    peripheralSpectrum_precomp]

/-! ### Standard operator algebras, rank-one operators, and rank-one idempotents -/

/-- A non-unital subalgebra `𝒜` of `X →L[ℂ] X` is a **standard operator algebra** if it contains
all bounded linear operators on `X` with finite-dimensional range. -/
def IsStandardOperatorAlgebra {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (𝒜 : NonUnitalSubalgebra ℂ (X →L[ℂ] X)) : Prop :=
  ∀ T : X →L[ℂ] X, (T : X →ₗ[ℂ] X).HasFiniteRange → T ∈ 𝒜

/-- Definitional unfolding of `IsStandardOperatorAlgebra`. -/
theorem isStandardOperatorAlgebra_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (𝒜 : NonUnitalSubalgebra ℂ (X →L[ℂ] X)) :
    IsStandardOperatorAlgebra 𝒜 ↔ ∀ T : X →L[ℂ] X, (T : X →ₗ[ℂ] X).HasFiniteRange → T ∈ 𝒜 :=
  Iff.rfl

/-- Characterization of `IsStandardOperatorAlgebra`. -/
@[grind =]
theorem isStandardOperatorAlgebra_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {𝒜 : NonUnitalSubalgebra ℂ (X →L[ℂ] X)} :
    IsStandardOperatorAlgebra 𝒜 ↔ ∀ T : X →L[ℂ] X, (T : X →ₗ[ℂ] X).HasFiniteRange → T ∈ 𝒜 :=
  Iff.rfl

/-- The full bounded operator algebra `⊤` is a standard operator algebra. -/
@[simp]
theorem isStandardOperatorAlgebra_top {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] :
    IsStandardOperatorAlgebra (⊤ : NonUnitalSubalgebra ℂ (X →L[ℂ] X)) :=
  fun _ _ ↦ trivial

/-- The non-unital subalgebra of all continuous finite-rank operators on `X`. -/
def finiteRankSubalgebra (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    NonUnitalSubalgebra ℂ (X →L[ℂ] X) where
  carrier := {T : X →L[ℂ] X | (T : X →ₗ[ℂ] X).HasFiniteRange}
  mul_mem' {A _} hA _ := by exact LinearMap.HasFiniteRange.comp_right hA _
  add_mem' {_ _} hA hB := by exact LinearMap.HasFiniteRange.add hA hB
  zero_mem' := by exact LinearMap.HasFiniteRange.zero
  smul_mem' c {_} hA := by exact LinearMap.HasFiniteRange.smul hA c

/-- The subalgebra of continuous finite-rank operators is the minimal standard operator algebra. -/
@[simp]
theorem isStandardOperatorAlgebra_finiteRankSubalgebra (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℂ X] :
    IsStandardOperatorAlgebra (finiteRankSubalgebra X) :=
  fun _ hT ↦ hT

/-- Any linear map over `ℂ` of cardinal rank bounded by a natural number `n` has finitely
generated range. -/
theorem hasFiniteRange_of_rank_le_nat {X Y : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] {T : X →ₗ[ℂ] Y} {n : ℕ} (h : LinearMap.rank T ≤ n) :
    T.HasFiniteRange := by
  let b := Module.Basis.ofVectorSpace ℂ (LinearMap.range T)
  have hfin : Finite (Module.Basis.ofVectorSpaceIndex ℂ (LinearMap.range T)) :=
    b.finite_index_of_rank_lt_aleph0 (h.trans_lt Cardinal.natCast_lt_aleph0)
  have hmod : Module.Finite ℂ (LinearMap.range T) := Module.Finite.of_basis b
  exact Module.Finite.iff_fg.mp hmod

/-- Every bounded operator of finite cardinal rank `≤ n` belongs to any standard operator
algebra. -/
theorem IsStandardOperatorAlgebra.mem_of_rank_le {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {𝒜 : NonUnitalSubalgebra ℂ (X →L[ℂ] X)} (h𝒜 : IsStandardOperatorAlgebra 𝒜)
    {T : X →L[ℂ] X} {n : ℕ} (hr : LinearMap.rank (T : X →ₗ[ℂ] X) ≤ n) :
    T ∈ 𝒜 :=
  h𝒜 T (hasFiniteRange_of_rank_le_nat hr)

/-- Hahn–Banach interpolation on finite linearly independent tuples: for any linearly independent
tuple `v : Fin n → X` in a complex normed space and any target scalars `c : Fin n → ℂ`, there
exists `f : StrongDual ℂ X` satisfying `f (v i) = c i` for every `i`. -/
theorem exists_strongDual_apply_eq_of_linearIndependent {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {n : ℕ} {v : Fin n → X} (hv : LinearIndependent ℂ v) (c : Fin n → ℂ) :
    ∃ f : StrongDual ℂ X, ∀ i : Fin n, f (v i) = c i := by
  let p : Submodule ℂ X := Submodule.span ℂ (Set.range v)
  have hp : FiniteDimensional ℂ p := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  let b : Module.Basis (Fin n) ℂ p := Module.Basis.span hv
  let l : StrongDual ℂ p := LinearMap.toContinuousLinearMap (b.constr ℂ c)
  obtain ⟨f, hf, _⟩ := exists_extension_norm_eq p l
  refine ⟨f, fun i ↦ ?_⟩
  have hvi : (⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩ : p) = b i := by
    ext
    exact congrArg Subtype.val (Module.Basis.span_apply hv i).symm
  calc
    f (v i) = f (⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩ : p) := rfl
    _ = l (⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩ : p) := hf _
    _ = (b.constr ℂ c) (b i) := by rw [hvi]; rfl
    _ = c i := b.constr_basis ℂ c i

/-- The bounded rank-one operator `x ⊗ f` sending `z ↦ f(z) • x`. -/
noncomputable def rankOneOp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (x : X) (f : StrongDual ℂ X) : X →L[ℂ] X :=
  f.smulRight x

/-- Definitional unfolding of `rankOneOp`. -/
theorem rankOneOp_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (x : X) (f : StrongDual ℂ X) :
    rankOneOp x f = f.smulRight x :=
  rfl

/-- Evaluation of `rankOneOp x f` at `z`. -/
@[simp, grind =]
theorem rankOneOp_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (x : X) (f : StrongDual ℂ X) (z : X) :
    rankOneOp x f z = f z • x :=
  rfl

/-- `0 ⊗ f = 0`. -/
@[simp]
theorem rankOneOp_zero_left {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (f : StrongDual ℂ X) :
    rankOneOp (0 : X) f = 0 := by
  ext; simp

/-- `x ⊗ 0 = 0`. -/
@[simp]
theorem rankOneOp_zero_right {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (x : X) :
    rankOneOp x (0 : StrongDual ℂ X) = 0 := by
  ext; simp

/-- Scalar linearity of `rankOneOp` in the vector argument. -/
@[simp]
theorem rankOneOp_smul_left {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (c : ℂ) (x : X) (f : StrongDual ℂ X) :
    rankOneOp (c • x) f = c • rankOneOp x f := by
  ext z
  simp only [rankOneOp_apply, smul_apply]
  exact smul_comm _ _ _

/-- Scalar linearity of `rankOneOp` in the functional argument. -/
@[simp]
theorem rankOneOp_smul_right {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (x : X) (c : ℂ) (f : StrongDual ℂ X) :
    rankOneOp x (c • f) = c • rankOneOp x f := by
  ext z
  simp only [rankOneOp_apply, smul_apply, smul_eq_mul, mul_smul]

/-- Additivity of `rankOneOp` in the vector argument. -/
theorem rankOneOp_add_left {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (x₁ x₂ : X) (f : StrongDual ℂ X) :
    rankOneOp (x₁ + x₂) f = rankOneOp x₁ f + rankOneOp x₂ f := by
  ext z
  simp [smul_add]

/-- Additivity of `rankOneOp` in the functional argument. -/
theorem rankOneOp_add_right {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (x : X) (f₁ f₂ : StrongDual ℂ X) :
    rankOneOp x (f₁ + f₂) = rankOneOp x f₁ + rankOneOp x f₂ := by
  ext z
  simp [add_smul]

/-- `x ⊗ f = 0` if and only if `x = 0` or `f = 0`. -/
@[simp]
theorem rankOneOp_eq_zero_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {x : X} {f : StrongDual ℂ X} :
    rankOneOp x f = 0 ↔ x = 0 ∨ f = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra! hne
    obtain ⟨hx, hf⟩ := hne
    have hf' : ∃ z : X, f z ≠ 0 := by
      by_contra! hall
      exact hf (ContinuousLinearMap.ext hall)
    obtain ⟨z, hz⟩ := hf'
    have h0 : f z • x = 0 := by simpa using congr($h z)
    exact (smul_eq_zero.mp h0).elim hz hx
  · rintro (rfl | rfl) <;> simp

/-- Composition of two rank-one operators: `(x₁ ⊗ f₁)(x₂ ⊗ f₂) = f₁(x₂) • (x₁ ⊗ f₂)`. -/
theorem rankOneOp_mul_rankOneOp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (x₁ : X) (f₁ : StrongDual ℂ X) (x₂ : X) (f₂ : StrongDual ℂ X) :
    rankOneOp x₁ f₁ * rankOneOp x₂ f₂ = f₁ x₂ • rankOneOp x₁ f₂ := by
  ext z
  simp only [mul_apply_eq_comp, rankOneOp_apply, smul_apply, map_smul, smul_smul, mul_comm]

/-- Left multiplication of `x ⊗ f` by `A` equals `(A x) ⊗ f`. -/
@[simp]
theorem mul_rankOneOp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (A : X →L[ℂ] X) (x : X) (f : StrongDual ℂ X) :
    A * rankOneOp x f = rankOneOp (A x) f := by
  ext z
  simp

/-- Right multiplication of `x ⊗ f` by `A` equals `x ⊗ (f ∘ A)`. -/
@[simp]
theorem rankOneOp_mul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (x : X) (f : StrongDual ℂ X) (A : X →L[ℂ] X) :
    rankOneOp x f * A = rankOneOp x (f.comp A) := by
  ext z
  simp

/-- Positive powers of a rank-one operator satisfy `(x ⊗ f)^{n + 1} = f(x)^n • (x ⊗ f)`. -/
theorem rankOneOp_pow_succ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (x : X) (f : StrongDual ℂ X) (n : ℕ) :
    rankOneOp x f ^ (n + 1) = (f x) ^ n • rankOneOp x f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, smul_mul_assoc, rankOneOp_mul_rankOneOp, smul_smul, ← pow_succ]

/-- Every operator `rankOneOp x f` has finitely generated range. -/
theorem hasFiniteRange_rankOneOp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (x : X) (f : StrongDual ℂ X) :
    ((rankOneOp x f : X →L[ℂ] X) : X →ₗ[ℂ] X).HasFiniteRange := by
  have hsub : LinearMap.range ((rankOneOp x f : X →L[ℂ] X) : X →ₗ[ℂ] X) ≤
      Submodule.span ℂ {x} := by
    rintro _ ⟨z, rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨f z, rfl⟩
  exact (Submodule.fg_span_singleton x).of_le hsub

/-- Every rank-one operator belongs to any standard operator algebra. -/
theorem IsStandardOperatorAlgebra.rankOneOp_mem {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {𝒜 : NonUnitalSubalgebra ℂ (X →L[ℂ] X)} (h𝒜 : IsStandardOperatorAlgebra 𝒜)
    (x : X) (f : StrongDual ℂ X) :
    rankOneOp x f ∈ 𝒜 :=
  h𝒜 _ (hasFiniteRange_rankOneOp x f)

/-- The range of `x ⊗ f` when `f ≠ 0` is `Submodule.span ℂ {x}`. -/
theorem range_rankOneOp_of_ne_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (x : X) {f : StrongDual ℂ X} (hf : f ≠ 0) :
    LinearMap.range ((rankOneOp x f : X →L[ℂ] X) : X →ₗ[ℂ] X) = Submodule.span ℂ {x} := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨f z, rfl⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    have hf' : ∃ z : X, f z ≠ 0 := by
      by_contra! hall
      exact hf (ContinuousLinearMap.ext hall)
    obtain ⟨z, hz⟩ := hf'
    refine ⟨(f z)⁻¹ • z, ?_⟩
    change f ((f z)⁻¹ • z) • x = x
    simp [hz]

/-- Every operator `rankOneOp x f` has rank at most `1`. -/
theorem rank_rankOneOp_le_one {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (x : X) (f : StrongDual ℂ X) :
    LinearMap.rank ((rankOneOp x f : X →L[ℂ] X) : X →ₗ[ℂ] X) ≤ 1 := by
  by_cases hf : f = 0
  · subst hf; simp
  · rw [LinearMap.rank, range_rankOneOp_of_ne_zero x hf]
    exact (rank_span_le {x}).trans (by simp)

/-- The rank of `rankOneOp x f` equals `1` if and only if `x ≠ 0` and `f ≠ 0`. -/
@[simp]
theorem rank_rankOneOp_eq_one_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {x : X} {f : StrongDual ℂ X} :
    LinearMap.rank ((rankOneOp x f : X →L[ℂ] X) : X →ₗ[ℂ] X) = 1 ↔ x ≠ 0 ∧ f ≠ 0 := by
  constructor
  · intro hr
    refine ⟨?_, ?_⟩
    · rintro rfl; simp at hr
    · rintro rfl; simp at hr
  · rintro ⟨hx, hf⟩
    rw [LinearMap.rank, range_rankOneOp_of_ne_zero x hf]
    exact (rank_eq_one_iff (K := ℂ)).mpr ⟨⟨x, Submodule.subset_span rfl⟩,
      fun h ↦ hx (congrArg Subtype.val h), fun ⟨v, hv⟩ ↦ by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
        exact ⟨c, Subtype.ext rfl⟩⟩

/-- Every bounded operator of rank `1` on a complex normed space has the form `rankOneOp x f`
with `x ≠ 0` and `f ≠ 0`. -/
theorem exists_eq_rankOneOp_of_rank_eq_one {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {A : X →L[ℂ] X} (hA : LinearMap.rank (A : X →ₗ[ℂ] X) = 1) :
    ∃ (x : X) (f : StrongDual ℂ X), x ≠ 0 ∧ f ≠ 0 ∧ A = rankOneOp x f := by
  have hpos : 0 < Module.rank ℂ (LinearMap.range (A : X →ₗ[ℂ] X)) := by
    rw [show Module.rank ℂ (LinearMap.range (A : X →ₗ[ℂ] X)) = 1 from hA]
    exact zero_lt_one
  obtain ⟨x, hxmem, hx0⟩ := exists_mem_ne_zero_of_rank_pos hpos
  have hfin : Module.Finite ℂ (LinearMap.range (A : X →ₗ[ℂ] X)) :=
    Module.finite_of_rank_eq_one hA
  have hspan : Submodule.span ℂ ({⟨x, hxmem⟩} : Set (LinearMap.range (A : X →ₗ[ℂ] X))) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hx' : (⟨x, hxmem⟩ : LinearMap.range (A : X →ₗ[ℂ] X)) ≠ 0 :=
      fun h ↦ hx0 (congrArg Subtype.val h)
    rw [finrank_span_singleton hx']
    exact (Module.finrank_eq_of_rank_eq hA).symm
  let e := LinearEquiv.toSpanNonzeroSingleton ℂ
    (LinearMap.range (A : X →ₗ[ℂ] X)) ⟨x, hxmem⟩ (fun h ↦ hx0 (congrArg Subtype.val h))
  let l₀ : X →ₗ[ℂ] ℂ :=
    (e.trans (LinearEquiv.ofTop _ hspan)).symm.toLinearMap.comp (A : X →ₗ[ℂ] X).rangeRestrict
  have hl₀ : ∀ z : X, l₀ z • x = A z := by
    intro z
    have h1 : (e.trans (LinearEquiv.ofTop _ hspan)) (l₀ z) = ⟨A z, LinearMap.mem_range_self _ z⟩ :=
      (e.trans (LinearEquiv.ofTop _ hspan)).apply_symm_apply _
    exact congrArg Subtype.val h1
  have hker : (LinearMap.ker l₀ : Set X) = A ⁻¹' {0} := by
    ext z
    simp only [SetLike.mem_coe, LinearMap.mem_ker, Set.mem_preimage, Set.mem_singleton_iff,
      ← hl₀ z, smul_eq_zero, hx0, or_false]
  have hcont : Continuous l₀ :=
    l₀.continuous_of_isClosed_ker (hker ▸ isClosed_singleton.preimage A.continuous)
  let f : StrongDual ℂ X := ⟨l₀, hcont⟩
  have hAf : A = rankOneOp x f := by
    ext z
    exact (hl₀ z).symm
  have hf0 : f ≠ 0 := by
    intro hf0
    rw [hf0, rankOneOp_zero_right] at hAf
    subst hAf
    simp at hA
  exact ⟨x, f, hx0, hf0, hAf⟩

/-- Every bounded operator of rank at most `1` on a complex normed space can be written as
`rankOneOp x f`. -/
theorem exists_eq_rankOneOp_of_rank_le_one {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {A : X →L[ℂ] X} (hA : LinearMap.rank (A : X →ₗ[ℂ] X) ≤ 1) :
    ∃ (x : X) (f : StrongDual ℂ X), A = rankOneOp x f := by
  by_cases h0 : A = 0
  · subst h0
    exact ⟨0, 0, by simp⟩
  · have hpos : 0 < LinearMap.rank (A : X →ₗ[ℂ] X) := by
      rw [LinearMap.rank, rank_pos_iff_exists_ne_zero]
      have hne : ∃ z : X, A z ≠ 0 := by
        by_contra! hall
        exact h0 (ContinuousLinearMap.ext hall)
      obtain ⟨z, hz⟩ := hne
      exact ⟨⟨A z, LinearMap.mem_range_self _ z⟩, fun h ↦ hz (congrArg Subtype.val h)⟩
    obtain ⟨⟨v₀, hv₀mem⟩, hv₀⟩ := (rank_le_one_iff (K := ℂ)).mp hA
    have hv0 : (⟨v₀, hv₀mem⟩ : LinearMap.range (A : X →ₗ[ℂ] X)) ≠ 0 := by
      intro hzero
      rw [hzero] at hv₀
      have hbot : Subsingleton (LinearMap.range (A : X →ₗ[ℂ] X)) := by
        refine ⟨fun a b ↦ ?_⟩
        obtain ⟨ra, ha⟩ := hv₀ a
        obtain ⟨rb, hb⟩ := hv₀ b
        simp only [smul_zero] at ha hb
        exact ha.symm.trans hb
      exact (rank_zero_iff.mpr hbot).not_gt hpos
    have hge1 : 1 ≤ LinearMap.rank (A : X →ₗ[ℂ] X) := by
      have hr1 : Module.rank ℂ (LinearMap.range (A : X →ₗ[ℂ] X)) = 1 :=
        (rank_eq_one_iff (K := ℂ)).mpr ⟨⟨v₀, hv₀mem⟩, hv0, hv₀⟩
      exact hr1.symm.le
    obtain ⟨x, f, _, _, hAf⟩ := exists_eq_rankOneOp_of_rank_eq_one (le_antisymm hA hge1)
    exact ⟨x, f, hAf⟩

/-- The set `ℐ₁(X)` of bounded rank-one idempotent operators on `X`. -/
def rankOneIdempotents (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    Set (X →L[ℂ] X) :=
  {P : X →L[ℂ] X | IsIdempotentElem P ∧ LinearMap.rank (P : X →ₗ[ℂ] X) = 1}

/-- Definitional unfolding of `rankOneIdempotents`. -/
theorem rankOneIdempotents_def (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    rankOneIdempotents X =
      {P : X →L[ℂ] X | IsIdempotentElem P ∧ LinearMap.rank (P : X →ₗ[ℂ] X) = 1} :=
  rfl

/-- Membership in `rankOneIdempotents X`. -/
@[grind =]
theorem mem_rankOneIdempotents_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {P : X →L[ℂ] X} :
    P ∈ rankOneIdempotents X ↔ IsIdempotentElem P ∧ LinearMap.rank (P : X →ₗ[ℂ] X) = 1 :=
  Iff.rfl

/-- `x ⊗ f` is a rank-one idempotent if and only if `f x = 1`. -/
@[simp]
theorem rankOneOp_mem_rankOneIdempotents_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {x : X} {f : StrongDual ℂ X} :
    rankOneOp x f ∈ rankOneIdempotents X ↔ f x = 1 := by
  rw [mem_rankOneIdempotents_iff, IsIdempotentElem, rankOneOp_mul_rankOneOp,
    rank_rankOneOp_eq_one_iff]
  constructor
  · rintro ⟨hpow, hx, hf⟩
    have h0 : rankOneOp x f ≠ 0 := by simp [hx, hf]
    have hsub : (f x - 1) • rankOneOp x f = 0 := by
      rw [sub_smul, one_smul, hpow, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right h0)
  · intro hfx
    refine ⟨by simp [hfx], ?_, ?_⟩
    · rintro rfl; simp at hfx
    · rintro rfl; simp at hfx

/-- An operator belongs to `rankOneIdempotents X` if and only if it equals `rankOneOp x f` for
some `x : X` and `f : StrongDual ℂ X` satisfying `f x = 1`. -/
theorem mem_rankOneIdempotents_iff_exists_rankOneOp {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {P : X →L[ℂ] X} :
    P ∈ rankOneIdempotents X ↔
      ∃ (x : X) (f : StrongDual ℂ X), f x = 1 ∧ P = rankOneOp x f := by
  constructor
  · intro hP
    obtain ⟨x, f, _, _, rfl⟩ := exists_eq_rankOneOp_of_rank_eq_one hP.2
    exact ⟨x, f, rankOneOp_mem_rankOneIdempotents_iff.mp hP, rfl⟩
  · rintro ⟨x, f, hfx, rfl⟩
    exact rankOneOp_mem_rankOneIdempotents_iff.mpr hfx

/-- Every rank-one idempotent belongs to any standard operator algebra. -/
theorem IsStandardOperatorAlgebra.mem_of_mem_rankOneIdempotents {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {𝒜 : NonUnitalSubalgebra ℂ (X →L[ℂ] X)}
    (h𝒜 : IsStandardOperatorAlgebra 𝒜) {P : X →L[ℂ] X} (hP : P ∈ rankOneIdempotents X) :
    P ∈ 𝒜 :=
  h𝒜.mem_of_rank_le (n := 1) (by simp [hP.2])

end Papers.arxiv_1402_0946
