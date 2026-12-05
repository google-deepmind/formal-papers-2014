module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Ali Sedaghat, Ralf Müller, Farokh
   Marvasti, "On Optimum Asymptotic Multiuser Efficiency of Randomly Spread CDMA",
   arXiv:1410.8366 (v1), https://arxiv.org/abs/1410.8366. Original paper copyright (c) 2014 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1410_8366.BinarySpreading
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Random Detecting Matrices (Section III, Converse & Detecting-Efficiency Bridges)

This module formalizes the detecting-matrix characterizations, efficiency bridges, Lindström
converse, and finite-alphabet distribution predicates from Section III of Sedaghat, Müller, and
Marvasti (`arXiv:1410.8366v1`):

* Equivalent null-space and difference-set characterizations of detecting matrices
  (Eqs. (62)–(67)).
* Connection between detecting matrices and optimum asymptotic multiuser efficiency `η`:
  `¬IsDetectingMatrix ⟹ η = 0`, `η > 0 ⟹ IsDetectingMatrix`, the Erdős–Rényi random binary
  corollary for `ζ < 1 / 2`, and an explicit sequence of detecting matrices whose efficiency
  vanishes as `K → ∞`.
* The Lindström / Erdős–Rényi converse (Eq. (68)): for `{0, 1}` or `{± 1}` (and normalized
  `{± 1 / √N}`) matrices, if `ζ = K / (N log_3 K)` stays bounded strictly above `(log_2 3) / 2`,
  then `H` is not a detecting matrix and `η(H) = 0` eventually.
* Symmetric finite-alphabet and zero-mean non-degenerate distribution predicates
  (`IsSymmetricFinset`, `IsSymmetricNonDegenerateDistOn`) used in `FiniteAlphabetDetecting.lean`
  for Alishahi et al. (`[12, Lemma 3]`, Eq. (74)), Theorem 4, and the complex QPSK example.
-/

@[expose] public section

namespace Papers.arxiv_1410_8366

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

/-! ### Difference-set and null-space characterizations Eqs. (62)–(67) -/

/-- Set of difference vectors `{x₁ - x₂ | x₁, x₂ ∈ S^K}` from Eq. (64). -/
def vecDiffSet {E : Type*} [AddCommGroup E] (K : ℕ) (S : Set E) : Set (Fin K → E) :=
  {z | ∃ x₁ x₂ : Fin K → E, (∀ k, x₁ k ∈ S) ∧ (∀ k, x₂ k ∈ S) ∧ z = x₁ - x₂}

@[simp]
theorem vecDiffSet_singleton {E : Type*} [AddCommGroup E] (K : ℕ) (e : E) :
    vecDiffSet K ({e} : Set E) = {0} := by
  ext z
  simp only [vecDiffSet, Set.mem_ofPred, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x₁, x₂, hx₁, hx₂, rfl⟩
    ext k
    simp [hx₁ k, hx₂ k]
  · rintro rfl
    exact ⟨fun _ ↦ e, fun _ ↦ e, fun _ ↦ rfl, fun _ ↦ rfl, by ext; simp⟩

@[simp]
theorem vecDiffSet_univ {E : Type*} [AddCommGroup E] (K : ℕ) :
    vecDiffSet K (Set.univ : Set E) = Set.univ := by
  ext z
  simp only [vecDiffSet, Set.mem_ofPred, Set.mem_univ, iff_true]
  exact ⟨z, 0, by simp⟩

/-- Eqs. (63)–(65): For nonempty `S`, `H` is detecting for `S` iff the intersection of the
homogeneous kernel of `H` with `vecDiffSet K S` is `{0}`. -/
theorem isDetectingMatrix_iff_null_inter_vecDiffSet
    {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]
    {N K : ℕ} (H : Matrix (Fin N) (Fin K) R) {S : Set E} (hS : S.Nonempty) :
    IsDetectingMatrix H S ↔
      ({z : Fin K → E | (fun i : Fin N ↦ ∑ k : Fin K, H i k • z k) = 0} ∩
        vecDiffSet K S) = {0} := by
  rcases hS with ⟨s₀, hs₀⟩
  constructor
  · intro hdet
    ext z
    simp only [Set.mem_inter_iff, Set.mem_ofPred, vecDiffSet, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hz0, x₁, x₂, hx₁, hx₂, rfl⟩
      have heq :
          (fun i : Fin N ↦ ∑ k : Fin K, H i k • x₁ k) =
            (fun i : Fin N ↦ ∑ k : Fin K, H i k • x₂ k) := by
        ext i
        have hi := congr_fun hz0 i
        simp only [Pi.zero_apply, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib,
          sub_eq_zero] at hi
        exact hi
      rw [hdet x₁ x₂ hx₁ hx₂ heq, sub_self]
    · rintro rfl
      refine ⟨by ext i; simp, fun _ ↦ s₀, fun _ ↦ s₀, fun _ ↦ hs₀, fun _ ↦ hs₀, ?_⟩
      ext k
      simp
  · intro hinter x₁ x₂ hx₁ hx₂ heq
    have hmem :
        x₁ - x₂ ∈
          {z : Fin K → E | (fun i : Fin N ↦ ∑ k : Fin K, H i k • z k) = 0} ∩
            vecDiffSet K S := by
      refine ⟨?_, x₁, x₂, hx₁, hx₂, rfl⟩
      ext i
      have hi := congr_fun heq i
      simp [Pi.sub_apply, smul_sub, Finset.sum_sub_distrib, hi]
    rw [hinter, Set.mem_singleton_iff] at hmem
    exact sub_eq_zero.mp hmem

/-- Eq. (66): For any pair `{a, b}`, `vecDiffSet K {a, b}` consists of
vectors with entries in `{a - b, b - a, 0}`. -/
theorem vecDiffSet_pair {E : Type*} [AddCommGroup E] (K : ℕ) (a b : E) :
    vecDiffSet K ({a, b} : Set E) =
      {z : Fin K → E | ∀ k, z k = a - b ∨ z k = b - a ∨ z k = 0} := by
  ext z
  simp only [vecDiffSet, Set.mem_ofPred, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x₁, x₂, hx₁, hx₂, rfl⟩ k
    rcases hx₁ k with h1 | h1 <;> rcases hx₂ k with h2 | h2 <;> simp [h1, h2]
  · intro hz
    classical
    refine ⟨fun k ↦ if z k = a - b then a else b,
      fun k ↦ if z k = a - b then b else if z k = b - a then a else b,
      fun k ↦ by dsimp; split_ifs <;> simp,
      fun k ↦ by dsimp; split_ifs <;> simp, ?_⟩
    ext k
    rcases hz k with h | h | h
    · simp [h]
    · by_cases hab : a - b = b - a
      · simp [h, ← hab]
      · have hne : b - a ≠ a - b := Ne.symm hab
        simp [h, hne]
    · by_cases h1 : (0 : E) = a - b
      · simp [h, ← h1]
      · by_cases h2 : (0 : E) = b - a
        · simp [h, h1, ← h2]
        · simp [h, h1, h2]

/-- Eq. (67): Over any field `F`, for `a ≠ b`, `H` is detecting on `{a, b}` iff
no nonzero vector in `{-1, 0, 1}^K` lies in the kernel of `H.mulVec`. -/
theorem isDetectingMatrix_pair_iff_ternary {F : Type*} [Field F]
    {N K : ℕ} (H : Matrix (Fin N) (Fin K) F) {a b : F} (hab : a ≠ b) :
    IsDetectingMatrix H ({a, b} : Set F) ↔
      ∀ x : Fin K → F, (∀ k, x k = -1 ∨ x k = 0 ∨ x k = 1) → H.mulVec x = 0 → x = 0 := by
  have hd : a - b ≠ 0 := sub_ne_zero.mpr hab
  constructor
  · intro hdet x hx hmul
    classical
    let x₁ : Fin K → F := fun k ↦ if x k = 1 then a else b
    let x₂ : Fin K → F := fun k ↦ if x k = 1 then b else if x k = -1 then a else b
    have hx₁ : ∀ k, x₁ k ∈ ({a, b} : Set F) := fun k ↦ by dsimp [x₁]; split_ifs <;> simp
    have hx₂ : ∀ k, x₂ k ∈ ({a, b} : Set F) := fun k ↦ by dsimp [x₂]; split_ifs <;> simp
    have hdiff : ∀ k, x₁ k - x₂ k = (a - b) * x k := by
      intro k
      dsimp [x₁, x₂]
      rcases hx k with h | h | h
      · by_cases h1 : (-1 : F) = 1
        · rw [h, h1]; simp
        · simp [h, h1]
      · have h1 : (0 : F) ≠ 1 := zero_ne_one
        have hm1 : (0 : F) ≠ -1 := fun hm ↦ zero_ne_one (neg_eq_zero.mp hm.symm).symm
        simp [h, h1, hm1]
      · simp [h]
    have heq :
        (fun i : Fin N ↦ ∑ k : Fin K, H i k • x₁ k) =
          (fun i : Fin N ↦ ∑ k : Fin K, H i k • x₂ k) := by
      ext i
      have hi := congr_fun hmul i
      change ∑ k : Fin K, H i k * x k = 0 at hi
      have hsub :
          (∑ k : Fin K, H i k * x₁ k) - (∑ k : Fin K, H i k * x₂ k) =
            (a - b) * ∑ k : Fin K, H i k * x k := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← mul_sub, hdiff k]
        ring
      simp only [smul_eq_mul]
      linear_combination hsub + (a - b) * hi
    have hx12 := hdet x₁ x₂ hx₁ hx₂ heq
    ext k
    have hk : x₁ k - x₂ k = 0 := by rw [hx12] ; ring
    rw [hdiff k] at hk
    exact (mul_eq_zero.mp hk).resolve_left hd
  · intro hter x₁ x₂ hx₁ hx₂ heq
    let y : Fin K → F := fun k ↦ (x₁ k - x₂ k) / (a - b)
    have hy : ∀ k, y k = -1 ∨ y k = 0 ∨ y k = 1 := by
      intro k
      dsimp [y]
      rcases Set.mem_insert_iff.mp (hx₁ k) with h1 | h1 <;>
        rcases Set.mem_insert_iff.mp (hx₂ k) with h2 | h2
      · rw [h1, h2]; right; left; simp
      · rw [h1, Set.mem_singleton_iff.mp h2]; right; right; exact div_self hd
      · rw [Set.mem_singleton_iff.mp h1, h2]; left
        have hba : b - a = -(a - b) := by ring
        rw [hba, neg_div, div_self hd]
      · rw [Set.mem_singleton_iff.mp h1, Set.mem_singleton_iff.mp h2]; right; left; simp
    have hmul0 : H.mulVec y = 0 := by
      ext i
      change ∑ k : Fin K, H i k * ((x₁ k - x₂ k) / (a - b)) = 0
      have hi := congr_fun heq i
      simp only [smul_eq_mul] at hi
      have hsum : ∑ k : Fin K, H i k * (x₁ k - x₂ k) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, hi, sub_self]
      have hdiv :
          (∑ k : Fin K, H i k * ((x₁ k - x₂ k) / (a - b))) =
            (∑ k : Fin K, H i k * (x₁ k - x₂ k)) / (a - b) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      rw [hdiv, hsum, zero_div]
    have hy0 := hter y hy hmul0
    ext k
    have hk := congr_fun hy0 k
    dsimp [y] at hk
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hk).resolve_right hd)

/-- Nonzero scalar multiples of `H` preserve `IsDetectingMatrix` over any field. -/
theorem isDetectingMatrix_smul_iff {F E : Type*} [Field F] [AddCommGroup E] [Module F E]
    {N K : ℕ} (H : Matrix (Fin N) (Fin K) F) (S : Set E) {s : F} (hs : s ≠ 0) :
    IsDetectingMatrix (s • H) S ↔ IsDetectingMatrix H S := by
  constructor
  · intro h x₁ x₂ hx₁ hx₂ heq
    refine h x₁ x₂ hx₁ hx₂ ?_
    ext i
    have hi := congr_fun heq i
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
    rw [hi]
  · intro h x₁ x₂ hx₁ hx₂ heq
    refine h x₁ x₂ hx₁ hx₂ ?_
    ext i
    have hi := congr_fun heq i
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum] at hi
    exact (smul_right_injective E hs) hi

/-- Real specialization of Eq. (67) using `nonzeroTernaryErrorVectors K`. -/
theorem isDetectingMatrix_pair_real_iff {N K : ℕ}
    (H : Matrix (Fin N) (Fin K) ℝ) {a b : ℝ} (hab : a ≠ b) :
    IsDetectingMatrix H ({a, b} : Set ℝ) ↔
      ∀ x ∈ nonzeroTernaryErrorVectors K, H.mulVec x ≠ 0 := by
  rw [isDetectingMatrix_pair_iff_ternary H hab]
  constructor
  · intro h x hx h0
    rcases mem_nonzeroTernaryErrorVectors.mp hx with ⟨hx_ter, hne⟩
    exact hne (h x hx_ter h0)
  · intro h x hx_ter h0
    by_contra hne
    exact h x (mem_nonzeroTernaryErrorVectors.mpr ⟨hx_ter, hne⟩) h0

/-! ### Connection between detecting matrices and optimum asymptotic multiuser efficiency -/

/-- If `H` is not a detecting matrix for `{a, b}` (`a ≠ b`), then `η(H) = 0` (Section III,
paragraph following Eq. (67)). -/
theorem optAsymptoticMultiuserEfficiency_eq_zero_of_not_isDetectingMatrix
    {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) {a b : ℝ} (hab : a ≠ b)
    (hnot : ¬IsDetectingMatrix H ({a, b} : Set ℝ)) :
    optAsymptoticMultiuserEfficiency H = 0 := by
  rw [isDetectingMatrix_pair_real_iff H hab] at hnot
  push Not at hnot
  rcases hnot with ⟨x, hx, hmul0⟩
  have hle : optAsymptoticMultiuserEfficiency H ≤ errorEnergy H x :=
    optAsymptoticMultiuserEfficiency_le_of_mem H hx
  have he0 : errorEnergy H x = 0 := by
    rw [errorEnergy_eq_sum_sq, hmul0]
    simp
  exact le_antisymm (hle.trans_eq he0) (optAsymptoticMultiuserEfficiency_nonneg H)

/-- If `0 < η(H)`, then `H` is a detecting matrix for every binary alphabet `{a, b}` (`a ≠ b`). -/
theorem isDetectingMatrix_of_optAsymptoticMultiuserEfficiency_pos
    {N K : ℕ} {H : Matrix (Fin N) (Fin K) ℝ}
    (hpos : 0 < optAsymptoticMultiuserEfficiency H) {a b : ℝ} (hab : a ≠ b) :
    IsDetectingMatrix H ({a, b} : Set ℝ) := by
  by_contra hnot
  linarith [optAsymptoticMultiuserEfficiency_eq_zero_of_not_isDetectingMatrix H hab hnot]

/-- Erdős–Rényi (1963) random binary corollary deduced directly from Theorem 2: under i.i.d.
binary antipodal spreading with `ζ < 1 / 2`, `H_K` is eventually a detecting matrix for every
binary alphabet `{a, b}` almost surely. -/
theorem ae_eventually_isDetectingMatrix_binary {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {H : ∀ K : ℕ, Ω → Matrix (Fin (N K)) (Fin K) ℝ}
    (hH : ∀ K : ℕ, IsIIDBinaryAntipodalSpreading P (H K))
    (hζ : ∃ ζ₀ < (1 : ℝ) / 2, ∀ᶠ K in atTop, loadingFactorLog3 K (N K) ≤ ζ₀) :
    ∀ᵐ ω ∂P, ∀ᶠ K in atTop, ∀ a b : ℝ, a ≠ b →
      IsDetectingMatrix (H K ω) ({a, b} : Set ℝ) := by
  rcases hζ with ⟨ζ₀, hζ₀_lt, hζ₀_ev⟩
  let γ : ℝ := min (1 / 2) ((4 - 8 * ζ₀) / 2)
  have hγ0 : 0 < γ := lt_min (by norm_num) (by linarith)
  have hγ1 : γ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hζ' : ∃ ζ₁ < (4 - γ) / 8, ∀ᶠ K in atTop, loadingFactorLog3 K (N K) ≤ ζ₁ := by
    refine ⟨ζ₀, ?_, hζ₀_ev⟩
    have hm : γ ≤ (4 - 8 * ζ₀) / 2 := min_le_right _ _
    linarith
  filter_upwards [theorem_2 hN hH hγ0 hγ1 hζ'] with ω hω
  filter_upwards [hω] with K hK a b hab
  exact isDetectingMatrix_of_optAsymptoticMultiuserEfficiency_pos (lt_trans hγ0 hK) hab

/-- Explicit witness that being a detecting matrix does not imply non-vanishing `η` in the large
system limit (Section III, paragraph before Theorem 4). -/
theorem exists_detecting_seq_efficiency_tendsto_zero :
    ∃ H : ∀ K : ℕ, Matrix (Fin K) (Fin K) ℝ,
      (∀ K a b, a ≠ b → IsDetectingMatrix (H K) ({a, b} : Set ℝ)) ∧
        Tendsto (fun K ↦ optAsymptoticMultiuserEfficiency (H K)) atTop (nhds 0) := by
  refine ⟨fun K ↦ (1 / ((K : ℝ) + 1)) • (1 : Matrix (Fin K) (Fin K) ℝ), ?_, ?_⟩
  · intro K a b _
    have hs : (1 / ((K : ℝ) + 1)) ≠ 0 := by positivity
    rw [isDetectingMatrix_smul_iff _ _ hs]
    exact isDetectingMatrix_one K _
  · have hbound :
        ∀ᶠ K : ℕ in atTop,
          ‖optAsymptoticMultiuserEfficiency
              ((1 / ((K : ℝ) + 1)) • (1 : Matrix (Fin K) (Fin K) ℝ))‖ ≤
            (1 / ((K : ℝ) + 1)) ^ 2 := by
      filter_upwards [eventually_ge_atTop 1] with K hK1
      rw [Real.norm_of_nonneg (optAsymptoticMultiuserEfficiency_nonneg _)]
      have he₀ := single_one_mem_nonzeroTernaryErrorVectors (⟨0, hK1⟩ : Fin K)
      calc
        optAsymptoticMultiuserEfficiency
            ((1 / ((K : ℝ) + 1)) • (1 : Matrix (Fin K) (Fin K) ℝ)) ≤
            errorEnergy ((1 / ((K : ℝ) + 1)) • (1 : Matrix (Fin K) (Fin K) ℝ))
              (Pi.single ⟨0, hK1⟩ 1) :=
          optAsymptoticMultiuserEfficiency_le_of_mem _ he₀
        _ = (1 / ((K : ℝ) + 1)) ^ 2 := by
          simp [errorEnergy_eq_sum_sq, Matrix.mulVec_single, Matrix.one_apply]
    have htend0 : Tendsto (fun K : ℕ ↦ (1 / ((K : ℝ) + 1)) ^ 2) atTop (nhds 0) := by
      have h1 : Tendsto (fun K : ℕ ↦ ((K : ℝ) + 1)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [one_div] using h1.pow 2
    exact squeeze_zero_norm' hbound htend0

/-! ### Lindström / Erdős–Rényi converse Eq. (68): `ζ > (log_2 3) / 2` -/

private theorem sum_boolCube_pair_sign {K : ℕ} (k₁ k₂ : Fin K) :
    (∑ w : Fin K → Bool,
      (if w k₁ then (1 : ℝ) else -1) * (if w k₂ then (1 : ℝ) else -1)) =
      if k₁ = k₂ then (2 : ℝ) ^ K else 0 := by
  split_ifs with h
  · subst h
    have hsq : ∀ w : Fin K → Bool,
        (if w k₁ then (1 : ℝ) else -1) * (if w k₁ then (1 : ℝ) else -1) = 1 := by
      intro w; cases w k₁ <;> norm_num
    simp [hsq, Finset.sum_const, Fintype.card_pi, Fintype.card_bool, nsmul_eq_mul]
  · let flip : (Fin K → Bool) ≃ (Fin K → Bool) :=
      { toFun := fun w ↦ Function.update w k₁ (!w k₁)
        invFun := fun w ↦ Function.update w k₁ (!w k₁)
        left_inv := fun w ↦ by ext k; by_cases hk : k = k₁ <;> simp [hk]
        right_inv := fun w ↦ by ext k; by_cases hk : k = k₁ <;> simp [hk] }
    have hsum_eq := Equiv.sum_comp flip fun w : Fin K → Bool ↦
      (if w k₁ then (1 : ℝ) else -1) * (if w k₂ then (1 : ℝ) else -1)
    have hneg :
        (∑ w : Fin K → Bool,
          (if (flip w) k₁ then (1 : ℝ) else -1) * (if (flip w) k₂ then (1 : ℝ) else -1)) =
          -(∑ w : Fin K → Bool,
            (if w k₁ then (1 : ℝ) else -1) * (if w k₂ then (1 : ℝ) else -1)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have h1 : (flip w) k₁ = !w k₁ := Function.update_self k₁ (!w k₁) w
      have h2 : (flip w) k₂ = w k₂ := Function.update_of_ne (Ne.symm h) (!w k₁) w
      rw [h1, h2]
      cases w k₁ <;> cases w k₂ <;> norm_num
    linarith

private theorem int_gaussian_sum_le {K : ℕ} (hK : 2 ≤ K) :
    (∑ m ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
      Real.exp (-((m : ℝ) ^ 2) / (2 * (K : ℝ)))) ≤
      2 * Real.sqrt (2 * (K : ℝ) * Real.log K) + 6 := by
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
  have hlogK_nn : 0 ≤ Real.log K := Real.log_nonneg hK1
  let M : ℕ := Nat.ceil (Real.sqrt (2 * (K : ℝ) * Real.log K))
  have hM_ge : Real.sqrt (2 * (K : ℝ) * Real.log K) ≤ M := Nat.le_ceil _
  have hM_le : (M : ℝ) ≤ Real.sqrt (2 * (K : ℝ) * Real.log K) + 1 :=
    (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le
  let low := (Finset.Icc (-(K : ℤ)) (K : ℤ)).filter fun m : ℤ ↦ |m| ≤ (M : ℤ)
  let high := (Finset.Icc (-(K : ℤ)) (K : ℤ)).filter fun m : ℤ ↦ ¬(|m| ≤ (M : ℤ))
  have hsplit := (Finset.sum_filter_add_sum_filter_not
    (Finset.Icc (-(K : ℤ)) (K : ℤ)) (fun m : ℤ ↦ |m| ≤ (M : ℤ))
    (fun m : ℤ ↦ Real.exp (-((m : ℝ) ^ 2) / (2 * (K : ℝ))))).symm
  rw [hsplit]
  have hlow_sub : low ⊆ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
    intro m hm
    exact Finset.mem_Icc.mpr (abs_le.mp (Finset.mem_filter.mp hm).2)
  have hlow_le :
      (∑ m ∈ low, Real.exp (-((m : ℝ) ^ 2) / (2 * (K : ℝ)))) ≤ 2 * (M : ℝ) + 1 := by
    calc
      (∑ m ∈ low, Real.exp (-((m : ℝ) ^ 2) / (2 * (K : ℝ)))) ≤
          ∑ _m ∈ low, (1 : ℝ) := by
        refine Finset.sum_le_sum fun m _ ↦ Real.exp_le_one_iff.mpr ?_
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
      _ = (low.card : ℝ) := by simp
      _ ≤ ((Finset.Icc (-(M : ℤ)) (M : ℤ)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hlow_sub
      _ = 2 * (M : ℝ) + 1 := by
        rw [Int.card_Icc]
        have htoNat : ((M : ℤ) + 1 - -(M : ℤ)).toNat = 2 * M + 1 := by omega
        rw [htoNat]
        push_cast
        ring
  have hhigh_le :
      (∑ m ∈ high, Real.exp (-((m : ℝ) ^ 2) / (2 * (K : ℝ)))) ≤ 3 := by
    have hterm :
        ∀ m ∈ high, Real.exp (-((m : ℝ) ^ 2) / (2 * (K : ℝ))) ≤ (K : ℝ)⁻¹ := by
      intro m hm
      have hgt : (M : ℤ) < |m| := not_le.mp (Finset.mem_filter.mp hm).2
      have hM_abs : (M : ℝ) ≤ |(m : ℝ)| := by
        have h1 : (M : ℤ) ≤ |m| := hgt.le
        exact_mod_cast h1
      have hsq : 2 * (K : ℝ) * Real.log K ≤ (m : ℝ) ^ 2 := by
        calc
          2 * (K : ℝ) * Real.log K = (Real.sqrt (2 * (K : ℝ) * Real.log K)) ^ 2 :=
            (Real.sq_sqrt (by positivity)).symm
          _ ≤ (M : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hM_ge 2
          _ ≤ |(m : ℝ)| ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg M) hM_abs 2
          _ = (m : ℝ) ^ 2 := sq_abs _
      have hexp_arg : -((m : ℝ) ^ 2) / (2 * (K : ℝ)) ≤ -Real.log K := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      calc
        Real.exp (-((m : ℝ) ^ 2) / (2 * (K : ℝ))) ≤ Real.exp (-Real.log K) :=
          Real.exp_le_exp.mpr hexp_arg
        _ = (K : ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log hK_pos]
    calc
      (∑ m ∈ high, Real.exp (-((m : ℝ) ^ 2) / (2 * (K : ℝ)))) ≤
          ∑ _m ∈ high, (K : ℝ)⁻¹ := Finset.sum_le_sum hterm
      _ = (high.card : ℝ) * (K : ℝ)⁻¹ := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Finset.Icc (-(K : ℤ)) (K : ℤ)).card : ℝ) * (K : ℝ)⁻¹ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      _ = (2 * (K : ℝ) + 1) * (K : ℝ)⁻¹ := by
        congr 1
        rw [Int.card_Icc]
        have htoNat : ((K : ℤ) + 1 - -(K : ℤ)).toNat = 2 * K + 1 := by omega
        rw [htoNat]
        push_cast
        ring
      _ ≤ 3 := by
        rw [ ← div_eq_mul_inv, div_le_iff₀ hK_pos]
        linarith
  linarith

/-- Finite-`K` determinant-free counting bound behind Lindström's theorem Eq. (68): if an `N × K`
real matrix `H` (`1 ≤ N`, `2 ≤ K`) is a nonzero scalar multiple of a `{-1, 0, 1}` integer matrix
and is detecting on `{a, b}` (`a ≠ b`), then
`(K - 1) * log 2 ≤ N * (1 + log (2 * √(2 K log K) + 6))`. -/
theorem detecting_ternary_scaled_log_bound {N K : ℕ} (hN : 1 ≤ N) (hK : 2 ≤ K)
    {H : Matrix (Fin N) (Fin K) ℝ}
    {s : ℝ} (hs : s ≠ 0)
    (hA : ∃ A : Matrix (Fin N) (Fin K) ℤ,
      (∀ i k, |A i k| ≤ 1) ∧ ∀ i k, s * H i k = (A i k : ℝ))
    {a b : ℝ} (hab : a ≠ b) (hdet : IsDetectingMatrix H ({a, b} : Set ℝ)) :
    ((K : ℝ) - 1) * Real.log 2 ≤
      (N : ℝ) * (1 + Real.log (2 * Real.sqrt (2 * (K : ℝ) * Real.log K) + 6)) := by
  rcases hA with ⟨A, hA_abs, hA_eq⟩
  have hdet_pm1 : IsDetectingMatrix H ({(-1 : ℝ), 1} : Set ℝ) := by
    rw [isDetectingMatrix_pair_real_iff H (by norm_num)]
    exact (isDetectingMatrix_pair_real_iff H hab).mp hdet
  let xSign : (Fin K → Bool) → (Fin K → ℤ) := fun w k ↦ if w k then 1 else -1
  let mapZ : (Fin K → Bool) → (Fin N → ℤ) := fun w i ↦ ∑ k : Fin K, A i k * xSign w k
  have hmapZ_inj : Function.Injective mapZ := by
    intro w₁ w₂ heq
    have hx_eq :
        (fun k : Fin K ↦ (xSign w₁ k : ℝ)) = (fun k : Fin K ↦ (xSign w₂ k : ℝ)) := by
      refine hdet_pm1 _ _
        (fun k ↦ by dsimp [xSign]; cases w₁ k <;> simp)
        (fun k ↦ by dsimp [xSign]; cases w₂ k <;> simp) ?_
      ext i
      have hi : ((mapZ w₁ i : ℤ) : ℝ) = ((mapZ w₂ i : ℤ) : ℝ) := by rw [congr_fun heq i]
      simp only [mapZ, Int.cast_sum, Int.cast_mul, ← hA_eq] at hi
      simp only [smul_eq_mul]
      have hmul_s :
          s * (∑ k : Fin K, H i k * (xSign w₁ k : ℝ)) =
            s * (∑ k : Fin K, H i k * (xSign w₂ k : ℝ)) := by
        simpa [Finset.mul_sum, mul_assoc] using hi
      exact mul_left_cancel₀ hs hmul_s
    ext k
    have hk := congr_fun hx_eq k
    dsimp [xSign] at hk
    cases h1 : w₁ k <;> cases h2 : w₂ k
    · rfl
    · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, Int.cast_neg, Int.cast_one] at hk
      norm_num at hk
    · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, Int.cast_one, Int.cast_neg] at hk
      norm_num at hk
    · rfl
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  -- Second moment across `w ∈ Bool^K`
  have hrow_sq :
      ∀ i : Fin N,
        (∑ w : Fin K → Bool, ((mapZ w i : ℤ) : ℝ) ^ 2) ≤ (K : ℝ) * (2 : ℝ) ^ K := by
    intro i
    have hexpand :
        ∀ w : Fin K → Bool,
          ((mapZ w i : ℤ) : ℝ) ^ 2 =
            ∑ k₁ : Fin K, ∑ k₂ : Fin K,
              (A i k₁ : ℝ) * (A i k₂ : ℝ) *
                ((if w k₁ then (1 : ℝ) else -1) * (if w k₂ then (1 : ℝ) else -1)) := by
      intro w
      have hcast :
          ((mapZ w i : ℤ) : ℝ) =
            ∑ k : Fin K, (A i k : ℝ) * (if w k then (1 : ℝ) else -1) := by
        simp only [mapZ, xSign, Int.cast_sum, Int.cast_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        cases w k <;> simp
      rw [hcast, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
      ring
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    have hinner :
        ∀ k₁ k₂ : Fin K,
          (∑ x : Fin K → Bool,
              (A i k₁ : ℝ) * (A i k₂ : ℝ) *
                ((if x k₁ then (1 : ℝ) else -1) * (if x k₂ then (1 : ℝ) else -1))) =
            if k₁ = k₂ then ((A i k₁ : ℝ) ^ 2) * (2 : ℝ) ^ K else 0 := by
      intro k₁ k₂
      rw [← Finset.mul_sum, sum_boolCube_pair_sign]
      split_ifs with hk
      · subst hk; ring
      · simp
    -- Re-evaluate via direct `Finset.sum_comm`
    calc
      (∑ x : Fin K, ∑ y : Fin K → Bool, ∑ x_1 : Fin K,
          (A i x : ℝ) * (A i x_1 : ℝ) *
            ((if y x then (1 : ℝ) else -1) * (if y x_1 then (1 : ℝ) else -1))) =
          ∑ k₁ : Fin K, ∑ k₂ : Fin K,
            (if k₁ = k₂ then ((A i k₁ : ℝ) ^ 2) * (2 : ℝ) ^ K else 0) := by
        refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k₂ _ ↦ hinner k₁ k₂
      _ = ∑ k₁ : Fin K, ((A i k₁ : ℝ) ^ 2) * (2 : ℝ) ^ K := by
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      _ ≤ ∑ _k₁ : Fin K, 1 * (2 : ℝ) ^ K := by
        refine Finset.sum_le_sum fun k₁ _ ↦ mul_le_mul_of_nonneg_right ?_ (by positivity)
        have habs1 : |(A i k₁ : ℝ)| ≤ 1 := by exact_mod_cast hA_abs i k₁
        nlinarith [sq_abs (A i k₁ : ℝ), abs_nonneg (A i k₁ : ℝ)]
      _ = (K : ℝ) * (2 : ℝ) ^ K := by simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
  have htot_sq :
      (∑ w : Fin K → Bool, ∑ i : Fin N, ((mapZ w i : ℤ) : ℝ) ^ 2) ≤
        (N : ℝ) * (K : ℝ) * (2 : ℝ) ^ K := by
    rw [Finset.sum_comm]
    calc
      (∑ i : Fin N, ∑ w : Fin K → Bool, ((mapZ w i : ℤ) : ℝ) ^ 2) ≤
          ∑ _i : Fin N, (K : ℝ) * (2 : ℝ) ^ K := Finset.sum_le_sum fun i _ ↦ hrow_sq i
      _ = (N : ℝ) * (K : ℝ) * (2 : ℝ) ^ K := by
        simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  -- Good subset of `Bool^K` of norm² `≤ 2 N K`
  let goodW : Finset (Fin K → Bool) :=
    Finset.univ.filter fun w : Fin K → Bool ↦
      (∑ i : Fin N, ((mapZ w i : ℤ) : ℝ) ^ 2) ≤ 2 * (N : ℝ) * (K : ℝ)
  let badW : Finset (Fin K → Bool) :=
    Finset.univ.filter fun w : Fin K → Bool ↦
      ¬((∑ i : Fin N, ((mapZ w i : ℤ) : ℝ) ^ 2) ≤ 2 * (N : ℝ) * (K : ℝ))
  have hbad_card : (badW.card : ℝ) ≤ (2 : ℝ) ^ K / 2 := by
    have hbad_sum :
        (badW.card : ℝ) * (2 * (N : ℝ) * (K : ℝ)) ≤
          ∑ w : Fin K → Bool, ∑ i : Fin N, ((mapZ w i : ℤ) : ℝ) ^ 2 := by
      calc
        (badW.card : ℝ) * (2 * (N : ℝ) * (K : ℝ)) =
            ∑ _w ∈ badW, 2 * (N : ℝ) * (K : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ w ∈ badW, ∑ i : Fin N, ((mapZ w i : ℤ) : ℝ) ^ 2 :=
          Finset.sum_le_sum fun w hw ↦ (not_le.mp (Finset.mem_filter.mp hw).2).le
        _ ≤ ∑ w : Fin K → Bool, ∑ i : Fin N, ((mapZ w i : ℤ) : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hle := hbad_sum.trans htot_sq
    have hNK_pos : 0 < 2 * (N : ℝ) * (K : ℝ) := by positivity
    have hdiv := (le_div_iff₀ hNK_pos).mpr hle
    refine hdiv.trans_eq ?_
    field_simp [hN_pos.ne', hK_pos.ne']
  have hgood_card : (2 : ℝ) ^ (K - 1) ≤ (goodW.card : ℝ) := by
    have hcard_tot : goodW.card + badW.card = 2 ^ K := by
      simpa [goodW, badW, Fintype.card_pi, Fintype.card_bool] using
        Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin K → Bool)))
          (p := fun w : Fin K → Bool ↦
            (∑ i : Fin N, ((mapZ w i : ℤ) : ℝ) ^ 2) ≤ 2 * (N : ℝ) * (K : ℝ))
    have hcard_real : (goodW.card : ℝ) + (badW.card : ℝ) = (2 : ℝ) ^ K := by
      exact_mod_cast hcard_tot
    have hpow_pred : (2 : ℝ) ^ (K - 1) = (2 : ℝ) ^ K / 2 := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0) with ⟨k, rfl⟩
      simp [pow_succ]
    linarith
  -- Image `Z = goodW.image mapZ` inside `[-K, K]^N`
  classical
  let Z : Finset (Fin N → ℤ) := goodW.image mapZ
  have hZ_card : Z.card = goodW.card := Finset.card_image_of_injective _ hmapZ_inj
  let box : Finset (Fin N → ℤ) := Fintype.piFinset fun _ : Fin N ↦ Finset.Icc (-(K : ℤ)) (K : ℤ)
  have hZ_sub : Z ⊆ box := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨w, _, rfl⟩
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have habs_le : |mapZ w i| ≤ (K : ℤ) := by
      dsimp [mapZ]
      calc
        |∑ k : Fin K, A i k * xSign w k| ≤ ∑ k : Fin K, |A i k * xSign w k| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin K, (1 : ℤ) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [abs_mul]
          have hx1 : |xSign w k| = 1 := by dsimp [xSign]; cases w k <;> decide
          rw [hx1, mul_one]
          exact hA_abs i k
        _ = (K : ℤ) := by simp
    exact abs_le.mp habs_le
  have hZ_exp :
      ∀ z ∈ Z,
        (1 : ℝ) ≤ Real.exp N * ∏ i : Fin N, Real.exp (-((z i : ℝ) ^ 2) / (2 * (K : ℝ))) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
    have hnorm := (Finset.mem_filter.mp hw).2
    rw [← Real.exp_sum, ← Real.exp_add, Real.one_le_exp_iff]
    have hsum_div :
        (∑ i : Fin N, -(((mapZ w i : ℤ) : ℝ) ^ 2) / (2 * (K : ℝ))) =
          -((∑ i : Fin N, ((mapZ w i : ℤ) : ℝ) ^ 2) / (2 * (K : ℝ))) := by
      simp_rw [neg_div]
      rw [Finset.sum_neg_distrib, Finset.sum_div]
    rw [hsum_div]
    have hdiv : (∑ i : Fin N, ((mapZ w i : ℤ) : ℝ) ^ 2) / (2 * (K : ℝ)) ≤ N := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  have hbox_sum :
      (∑ z ∈ box, ∏ i : Fin N, Real.exp (-((z i : ℝ) ^ 2) / (2 * (K : ℝ)))) =
        (∑ m ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          Real.exp (-((m : ℝ) ^ 2) / (2 * (K : ℝ)))) ^ N := by
    have hpi := Finset.prod_univ_sum
      (t := fun _ : Fin N ↦ Finset.Icc (-(K : ℤ)) (K : ℤ))
      (f := fun (_ : Fin N) (m : ℤ) ↦ Real.exp (-((m : ℝ) ^ 2) / (2 * (K : ℝ))))
    simpa [box, Finset.prod_const, Fintype.card_fin] using hpi.symm
  have hcount_bound :
      (2 : ℝ) ^ (K - 1) ≤
        (Real.exp 1 * (2 * Real.sqrt (2 * (K : ℝ) * Real.log K) + 6)) ^ N := by
    calc
      (2 : ℝ) ^ (K - 1) ≤ (Z.card : ℝ) := by rwa [hZ_card]
      _ = ∑ _z ∈ Z, (1 : ℝ) := by simp
      _ ≤ ∑ z ∈ Z,
            Real.exp N * ∏ i : Fin N, Real.exp (-((z i : ℝ) ^ 2) / (2 * (K : ℝ))) :=
        Finset.sum_le_sum hZ_exp
      _ = Real.exp N *
            ∑ z ∈ Z, ∏ i : Fin N, Real.exp (-((z i : ℝ) ^ 2) / (2 * (K : ℝ))) := by
        rw [← Finset.mul_sum]
      _ ≤ Real.exp N *
            ∑ z ∈ box, ∏ i : Fin N, Real.exp (-((z i : ℝ) ^ 2) / (2 * (K : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        exact Finset.sum_le_sum_of_subset_of_nonneg hZ_sub fun _ _ _ ↦
          Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
      _ = Real.exp N *
            (∑ m ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
              Real.exp (-((m : ℝ) ^ 2) / (2 * (K : ℝ)))) ^ N := by
        rw [hbox_sum]
      _ ≤ Real.exp N * (2 * Real.sqrt (2 * (K : ℝ) * Real.log K) + 6) ^ N := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        exact pow_le_pow_left₀
          (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le) (int_gaussian_sum_le hK) N
      _ = (Real.exp 1 * (2 * Real.sqrt (2 * (K : ℝ) * Real.log K) + 6)) ^ N := by
        rw [mul_pow, ← Real.exp_nat_mul, mul_one]
  have hlog := Real.log_le_log (by positivity) hcount_bound
  rw [Real.log_pow, Real.log_pow, Real.log_mul (Real.exp_pos 1).ne' (by positivity),
    Real.log_exp] at hlog
  have hKm1 : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
  rwa [hKm1] at hlog

/-- Lindström / Erdős–Rényi converse (Eq. (68) and Section III discussion): if `H_K` is a
nonzero scalar multiple of a `{-1, 0, 1}` matrix (covering `{0, 1}` matrices, `{± 1}` matrices, and
normalized `{± 1 / √N}` binary antipodal matrices) and `ζ = K / (N(K) log_3 K)` stays bounded
strictly above `(log_2 3) / 2`, then `H_K` is eventually not a detecting matrix and
`optAsymptoticMultiuserEfficiency (H_K) = 0` eventually. -/
theorem converse_not_detecting_and_efficiency_zero_of_loadingFactor_gt
    {N : ℕ → ℕ}
    {H : ∀ K : ℕ, Matrix (Fin (N K)) (Fin K) ℝ}
    (hH : ∀ᶠ K in atTop, ∃ s : ℝ, s ≠ 0 ∧ ∃ A : Matrix (Fin (N K)) (Fin K) ℤ,
      (∀ i k, |A i k| ≤ 1) ∧ ∀ i k, s * H K i k = (A i k : ℝ))
    (hζ : ∃ ζ₁ > (Real.log 3 / Real.log 2) / 2, ∀ᶠ K in atTop, ζ₁ ≤ loadingFactorLog3 K (N K)) :
    (∀ᶠ K in atTop, ∀ a b : ℝ, a ≠ b → ¬IsDetectingMatrix (H K) ({a, b} : Set ℝ)) ∧
      (∀ᶠ K in atTop, optAsymptoticMultiuserEfficiency (H K) = 0) := by
  rcases hζ with ⟨ζ₁, hζ₁_gt, hζ₁_ev⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hζ₁_pos : 0 < ζ₁ := lt_trans (by positivity) hζ₁_gt
  let δ : ℝ := ζ₁ * (Real.log 2 / Real.log 3) - 1 / 2
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    have hm := mul_lt_mul_of_pos_right hζ₁_gt (div_pos hlog2_pos hlog3_pos)
    have hlhs : Real.log 3 / Real.log 2 / 2 * (Real.log 2 / Real.log 3) = 1 / 2 := by
      field_simp [hlog2_pos.ne', hlog3_pos.ne']
    linarith
  have hlog_atTop : Tendsto (fun K : ℕ ↦ Real.log (K : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev_log : ∀ᶠ K : ℕ in atTop, max 16 ((12 : ℝ) ^ 2 / (δ / 2) ^ 2) ≤ Real.log (K : ℝ) :=
    hlog_atTop.eventually (eventually_ge_atTop _)
  have hev_K : ∀ᶠ K : ℕ in atTop, max 16 (Nat.ceil (4 / δ) + 2) ≤ K :=
    eventually_ge_atTop _
  have hnot_det :
      ∀ᶠ K in atTop, ∀ a b : ℝ, a ≠ b → ¬IsDetectingMatrix (H K) ({a, b} : Set ℝ) := by
    filter_upwards [hH, hζ₁_ev, hev_log, hev_K] with K ⟨s, hs, A, hA_abs, hA_eq⟩ hζK hlogK hKbig
      a b hab hdet
    have hK2 : 2 ≤ K := le_trans (by omega : 2 ≤ 16) ((le_max_left _ _).trans hKbig)
    have hK1_real : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
    have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    have hlogK16 : 16 ≤ Real.log (K : ℝ) := (le_max_left _ _).trans hlogK
    have hlogK_pos : 0 < Real.log (K : ℝ) := by linarith
    rcases Nat.eq_zero_or_pos (N K) with hNK0 | hNK1
    · rw [loadingFactorLog3_eq_mul_log_three, hNK0, Nat.cast_zero, zero_mul, div_zero] at hζK
      linarith
    have hNK_pos : (0 : ℝ) < N K := by exact_mod_cast hNK1
    have hbound := detecting_ternary_scaled_log_bound hNK1 hK2 hs ⟨A, hA_abs, hA_eq⟩ hab hdet
    have hsqrt_ge1 : 1 ≤ Real.sqrt ((K : ℝ) * Real.log K) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      nlinarith
    have hinner_le :
        2 * Real.sqrt (2 * (K : ℝ) * Real.log K) + 6 ≤
          10 * Real.sqrt ((K : ℝ) * Real.log K) := by
      have h2 : Real.sqrt (2 * (K : ℝ) * Real.log K) ≤ 2 * Real.sqrt ((K : ℝ) * Real.log K) := by
        rw [mul_assoc, Real.sqrt_mul zero_le_two]
        have hs2 : Real.sqrt 2 ≤ 2 := by
          rw [Real.sqrt_le_iff]
          norm_num
        exact mul_le_mul_of_nonneg_right hs2 (Real.sqrt_nonneg _)
      linarith
    have hlog_inner :
        1 + Real.log (2 * Real.sqrt (2 * (K : ℝ) * Real.log K) + 6) ≤
          (1 / 2 + δ / 2) * Real.log K := by
      have hl1 := Real.log_le_log (by positivity) hinner_le
      rw [Real.log_mul (by norm_num) (by positivity),
        Real.log_sqrt (by positivity),
        Real.log_mul hK_pos.ne' hlogK_pos.ne'] at hl1
      -- Need `1 + log 10 + (1/2) log(log K) ≤ (δ / 2) * log K`
      have hlog10 : Real.log 10 ≤ 3 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have he15 : (2.5 : ℝ) ≤ Real.exp 1 := by
          have hs := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 3
          simp [Finset.sum_range_succ, Nat.factorial] at hs
          linarith
        have hp3 : (2.5 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he15 3
        rw [← Real.exp_nat_mul] at hp3
        norm_num at hp3 ⊢
        linarith
      have hll_sqrt : (1 / 2) * Real.log (Real.log K) ≤ Real.sqrt (Real.log K) := by
        have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hlogK_pos)
        have hsq : Real.log (Real.sqrt (Real.log K)) = Real.log (Real.log K) / 2 :=
          Real.log_sqrt hlogK_pos.le
        linarith
      have hsq_dom : 12 ≤ (δ / 2) * Real.sqrt (Real.log K) := by
        have hge : (12 : ℝ) ^ 2 / (δ / 2) ^ 2 ≤ Real.log K := (le_max_right _ _).trans hlogK
        have hmul := (div_le_iff₀ (by positivity : 0 < (δ / 2) ^ 2)).mp hge
        have hsq_rt := Real.sqrt_le_sqrt hmul
        rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 12),
          Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at hsq_rt
        linarith
      have hmul_sqrt := mul_le_mul_of_nonneg_right hsq_dom (Real.sqrt_nonneg (Real.log K))
      rw [mul_assoc, Real.mul_self_sqrt hlogK_pos.le] at hmul_sqrt
      have h1_le_sqrt : 1 ≤ Real.sqrt (Real.log K) := by
        rw [Real.le_sqrt (by norm_num) hlogK_pos.le]
        linarith
      nlinarith
    have hupper : ((K : ℝ) - 1) * Real.log 2 ≤ (N K : ℝ) * ((1 / 2 + δ / 2) * Real.log K) :=
      hbound.trans (mul_le_mul_of_nonneg_left hlog_inner hNK_pos.le)
    -- From `loadingFactorLog3 K (N K) ≥ ζ₁`, get `K * log 2 ≥ (1/2 + δ) * N K * log K`
    rw [loadingFactorLog3_eq_mul_log_three] at hζK
    have hKlog3 := (le_div_iff₀ (mul_pos hNK_pos hlogK_pos)).mp hζK
    have hKlog2 :
        (1 / 2 + δ) * (N K : ℝ) * Real.log K ≤ (K : ℝ) * Real.log 2 := by
      have hm := mul_le_mul_of_nonneg_right hKlog3 (div_pos hlog2_pos hlog3_pos).le
      have hrhs : (K : ℝ) * Real.log 3 * (Real.log 2 / Real.log 3) = (K : ℝ) * Real.log 2 := by
        field_simp [hlog3_pos.ne']
      have hlhs :
          ζ₁ * ((N K : ℝ) * Real.log K) * (Real.log 2 / Real.log 3) =
            (1 / 2 + δ) * (N K : ℝ) * Real.log K := by
        dsimp [δ]; ring
      linarith
    -- Compare `(K - 1) * log 2` against `K * log 2 ≥ (1 / 2 + δ) * N K * log K`
    have hK_gt_4d : 4 / δ + 2 ≤ (K : ℝ) := by
      have hc : Nat.ceil (4 / δ) + 2 ≤ K := (le_max_right _ _).trans hKbig
      have hc_real : (Nat.ceil (4 / δ) : ℝ) + 2 ≤ K := by exact_mod_cast hc
      linarith [Nat.le_ceil (4 / δ)]
    have hmul_K :
        ((K : ℝ) - 1) * ((1 / 2 + δ) * (N K : ℝ) * Real.log K) ≤
          (K : ℝ) * ((N K : ℝ) * ((1 / 2 + δ / 2) * Real.log K)) := by
      have h1 := mul_le_mul_of_nonneg_left hKlog2 (by linarith : 0 ≤ (K : ℝ) - 1)
      have h2 := mul_le_mul_of_nonneg_left hupper hK_pos.le
      have heq : ((K : ℝ) - 1) * ((K : ℝ) * Real.log 2) =
          (K : ℝ) * (((K : ℝ) - 1) * Real.log 2) := by ring
      linarith
    have hNK_log_pos : 0 < (N K : ℝ) * Real.log K := mul_pos hNK_pos hlogK_pos
    have hcancel :
        ((K : ℝ) - 1) * (1 / 2 + δ) ≤ (K : ℝ) * (1 / 2 + δ / 2) := by
      have hrew :
          ((N K : ℝ) * Real.log K) * (((K : ℝ) - 1) * (1 / 2 + δ)) ≤
            ((N K : ℝ) * Real.log K) * ((K : ℝ) * (1 / 2 + δ / 2)) := by
        linarith
      exact le_of_mul_le_mul_left hrew hNK_log_pos
    have hδK : 4 + 2 * δ ≤ δ * (K : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hK_gt_4d hδ_pos.le
      have h4 : δ * (4 / δ + 2) = 4 + 2 * δ := by
        field_simp [hδ_pos.ne']
      linarith
    linarith
  refine ⟨hnot_det, ?_⟩
  filter_upwards [hnot_det] with K hK
  exact optAsymptoticMultiuserEfficiency_eq_zero_of_not_isDetectingMatrix (H K)
    (by norm_num : (0 : ℝ) ≠ 1) (hK 0 1 (by norm_num))

/-! ### Finite symmetric alphabets, Alishahi et al. [12, Lemma 3] Eq. (74), and Theorem 4 -/

/-- A finite set `S` in an additive group is symmetric if `-x ∈ S` whenever `x ∈ S`. -/
def IsSymmetricFinset {E : Type*} [AddCommGroup E] (S : Finset E) : Prop :=
  ∀ x ∈ S, -x ∈ S

@[simp]
theorem isSymmetricFinset_empty (E : Type*) [AddCommGroup E] :
    IsSymmetricFinset (∅ : Finset E) := by
  intro _ hx
  exact False.elim (Finset.notMem_empty _ hx)

theorem isSymmetricFinset_pair_one_neg_one :
    IsSymmetricFinset ({(1 : ℝ), -1} : Finset ℝ) := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx'
  · simp
  · rw [Finset.mem_singleton.mp hx']
    simp

/-- A zero-mean symmetric non-degenerate discrete probability distribution `ψ` supported on a
finite alphabet `S`: `ψ` is a probability measure concentrated on `S`, assigns equal mass to `-x`
and `x`, gives strictly positive mass to every atom of `S`, and satisfies `ψ {0} < 1`
(Section III, Theorem 4 and discussion following Eq. (80)). -/
structure IsSymmetricNonDegenerateDistOn {E : Type*} [AddCommGroup E] [MeasurableSpace E]
    (S : Finset E) (ψ : Measure E) : Prop where
  prob_univ : ψ Set.univ = 1
  compl_zero : ψ (S : Set E)ᶜ = 0
  symm_singleton : ∀ x : E, ψ {-x} = ψ {x}
  atom_ne_zero : ∀ x ∈ S, ψ {x} ≠ 0
  zero_lt_one : ψ {0} < 1

theorem isSymmetricNonDegenerateDistOn_rademacher :
    IsSymmetricNonDegenerateDistOn ({(1 : ℝ), -1} : Finset ℝ)
      TauCeti.Probability.rademacherMeasure := by
  refine ⟨measure_univ, ?_, ?_, ?_, ?_⟩
  · rw [TauCeti.Probability.rademacherMeasure_eq]
    simp
  · intro x
    rw [TauCeti.Probability.rademacherMeasure_eq]
    have h1m1 : (1 : ℝ) ≠ -1 := by norm_num
    have hm11 : (-1 : ℝ) ≠ 1 := by norm_num
    by_cases hx1 : x = 1
    · subst hx1
      simp [Measure.dirac_apply' _ (measurableSet_singleton _), h1m1, hm11]
    · by_cases hxm1 : x = -1
      · subst hxm1
        simp [Measure.dirac_apply' _ (measurableSet_singleton _), h1m1, hm11]
      · have h1 : (1 : ℝ) ≠ -x := fun h ↦ hxm1 (by linarith)
        have h2 : (-1 : ℝ) ≠ -x := fun h ↦ hx1 (by linarith)
        have h3 : (1 : ℝ) ≠ x := Ne.symm hx1
        have h4 : (-1 : ℝ) ≠ x := Ne.symm hxm1
        simp [Measure.dirac_apply' _ (measurableSet_singleton _), h1, h2, h3, h4]
  · intro x hx
    rw [TauCeti.Probability.rademacherMeasure_eq]
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · simp [Measure.dirac_apply' _ (measurableSet_singleton _)]
    · rw [Finset.mem_singleton.mp hx']
      simp [Measure.dirac_apply' _ (measurableSet_singleton _)]
  · rw [TauCeti.Probability.rademacherMeasure_eq]
    simp [Measure.dirac_apply' _ (measurableSet_singleton _)]

theorem isSymmetricNonDegenerateDistOn_zero_pair_real :
    IsSymmetricNonDegenerateDistOn ({(-1 : ℝ), 0, 1} : Finset ℝ)
      ((3 : ℝ≥0∞)⁻¹ •
        (Measure.dirac (-1 : ℝ) + Measure.dirac (0 : ℝ) + Measure.dirac (1 : ℝ))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul]
    norm_num
    exact ENNReal.inv_mul_cancel (by norm_num) (by simp)
  · simp
  · intro x
    have h1m1 : (1 : ℝ) ≠ -1 := by norm_num
    have hm11 : (-1 : ℝ) ≠ 1 := by norm_num
    by_cases hx1 : x = 1
    · subst hx1
      simp [Measure.dirac_apply' _ (measurableSet_singleton _), h1m1, hm11]
    · by_cases hxm1 : x = -1
      · subst hxm1
        simp [Measure.dirac_apply' _ (measurableSet_singleton _), h1m1, hm11]
      · by_cases hx0 : x = 0
        · subst hx0
          simp [Measure.dirac_apply' _ (measurableSet_singleton _)]
        · have h1 : (1 : ℝ) ≠ -x := fun h ↦ hxm1 (by linarith)
          have h2 : (-1 : ℝ) ≠ -x := fun h ↦ hx1 (by linarith)
          have h3 : (0 : ℝ) ≠ -x := fun h ↦ hx0 (by linarith)
          have h4 : (1 : ℝ) ≠ x := Ne.symm hx1
          have h5 : (-1 : ℝ) ≠ x := Ne.symm hxm1
          have h6 : (0 : ℝ) ≠ x := Ne.symm hx0
          simp [Measure.dirac_apply' _ (measurableSet_singleton _), h1, h2, h3, h4, h5, h6]
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;>
      simp [Measure.dirac_apply' _ (measurableSet_singleton _)]
  · simp [smul_apply, add_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
      smul_eq_mul]

/-- Finite zero-mean property implied by `IsSymmetricFinset` and
`IsSymmetricNonDegenerateDistOn`. -/
theorem sum_smul_eq_zero_of_isSymmetricNonDegenerateDistOn
    {E : Type*} [AddCommGroup E] [Module ℝ E] [MeasurableSpace E]
    {S : Finset E} (hS : IsSymmetricFinset S)
    {ψ : Measure E} (hψ : IsSymmetricNonDegenerateDistOn S ψ) :
    ∑ x ∈ S, (ψ {x}).toReal • x = 0 := by
  let negEquiv : S ≃ S :=
    { toFun := fun a ↦ ⟨-a.1, hS a.1 a.2⟩
      invFun := fun a ↦ ⟨-a.1, hS a.1 a.2⟩
      left_inv := fun a ↦ Subtype.ext (neg_neg a.1)
      right_inv := fun a ↦ Subtype.ext (neg_neg a.1) }
  have h1 :
      (∑ x ∈ S, (ψ {x}).toReal • x) = ∑ a : S, (ψ {a.1}).toReal • a.1 := by
    rw [← Finset.sum_attach S, Finset.univ_eq_attach]
  have h2 := Equiv.sum_comp negEquiv (fun a : S ↦ (ψ {a.1}).toReal • a.1)
  have h3 :
      (∑ a : S, (ψ {(negEquiv a).1}).toReal • (negEquiv a).1) =
        -(∑ a : S, (ψ {a.1}).toReal • a.1) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp [negEquiv]
    rw [hψ.symm_singleton a.1, smul_neg]
  have h2sum : (2 : ℝ) • (∑ a : S, (ψ {a.1}).toReal • a.1) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp (h2.symm.trans h3)
  rw [h1]
  exact (smul_eq_zero.mp h2sum).resolve_left (by norm_num)


end Papers.arxiv_1410_8366
