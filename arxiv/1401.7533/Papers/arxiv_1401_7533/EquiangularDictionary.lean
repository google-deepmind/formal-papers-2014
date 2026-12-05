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

public import Papers.arxiv_1401_7533.MainStepLemma

/-!
# Equiangular Square-Root Dictionary and Exact Projected-Atom Correlations

Constructs the positive-semidefinite symmetric square-root dictionary `equiangularDict k μ` in
`ℝ^{(k+1)×(k+1)}` whose Gram matrix has `1` on the diagonal and `-μ` off the diagonal, proves that
its columns have unit Euclidean norm and mutual coherence `μ`, establishes the closed-form
projected-atom correlations attaining `α_g` and `-μ_g` on every active set `Q` with
`Q.card ≤ k - 1`, and defines the canonical `k`-element support and prefix index sets on
`Fin (k + 1)`.

## Main declarations

- `Papers.arxiv_1401_7533.allOnesProj`, `Papers.arxiv_1401_7533.equiangularGram`,
  `Papers.arxiv_1401_7533.equiangularDict`,
  `Papers.arxiv_1401_7533.equiangularDict_transpose_mul_self`,
  `Papers.arxiv_1401_7533.inner_colEuclidean_equiangularDict`,
  `Papers.arxiv_1401_7533.isUnitNormDictionary_equiangularDict`,
  `Papers.arxiv_1401_7533.mutualCoherence_equiangularDict`: rank-one all-ones projector,
  equiangular Gram matrix, and unit-norm square-root dictionary of mutual coherence `μ`.
- `Papers.arxiv_1401_7533.projectedAtom_equiangularDict`,
  `Papers.arxiv_1401_7533.equiangularDict_inner_oxxAtom_self`,
  `Papers.arxiv_1401_7533.equiangularDict_inner_oxxAtom_ne`: closed-form projected atoms and exact
  attainment of `α_g` and `-μ_g` on the equiangular dictionary.
- `Papers.arxiv_1401_7533.firstKSupport`, `Papers.arxiv_1401_7533.firstKEnum`,
  `Papers.arxiv_1401_7533.prefixSupport`,
  `Papers.arxiv_1401_7533.corr_prefixSupport_equiangular`: canonical `k`-element support,
  order-preserving enumeration, greedy prefix sets, and closed-form residual correlation.

## Source correspondence

Corresponds to `arXiv:1401.7533` (revised 2015-10-08;
`muvsdecay_final.tex`):
- `eq:dicodef`–`eq:prod_scal_atomes` (lines 2386–2414): `allOnesProj`, `equiangularGram`,
  `equiangularDict`, `equiangularDict_transpose_mul_self`, `inner_colEuclidean_equiangularDict`,
  `isUnitNormDictionary_equiangularDict`, `mutualCoherence_equiangularDict`.
- `lem:equiv_alphag_mu` / `eq:alphacst` (lines 2416–2470) and `eq:ineqg+1` (lines 2563–2566):
  `projectedAtom_equiangularDict`, `equiangularDict_inner_oxxAtom_self`,
  `equiangularDict_inner_oxxAtom_ne`, `corr_prefixSupport_equiangular`.
-/

public section

namespace Papers.arxiv_1401_7533

open scoped InnerProductSpace Matrix

/-! ### Section 1: Equiangular Gram Matrix and Positive-Semidefinite Square-Root Dictionary -/

section EquiangularDictionary

/-- Rank-one orthogonal projector `((k + 1 : ℝ))⁻¹ • J` onto the all-ones line in `ℝ^{k+1}`. -/
noncomputable def allOnesProj (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  ((k : ℝ) + 1)⁻¹ • Matrix.of fun _ _ ↦ 1

theorem allOnesProj_def (k : ℕ) :
    allOnesProj k = ((k : ℝ) + 1)⁻¹ • Matrix.of fun _ _ ↦ (1 : ℝ) := by rfl

@[simp]
theorem allOnesProj_apply (k : ℕ) (i j : Fin (k + 1)) :
    allOnesProj k i j = ((k : ℝ) + 1)⁻¹ := by simp [allOnesProj]

/-- Symmetry of the all-ones projector `allOnesProj k`. -/
@[simp]
theorem allOnesProj_transpose (k : ℕ) : (allOnesProj k)ᵀ = allOnesProj k := by ext i j; simp

/-- Idempotence of the all-ones projector `allOnesProj k`. -/
@[simp]
theorem allOnesProj_mul_self (k : ℕ) : allOnesProj k * allOnesProj k = allOnesProj k := by
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  ext i j; rw [Matrix.mul_apply]
  simp only [allOnesProj_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one]
  rw [← mul_assoc, mul_inv_cancel₀ hk1, one_mul]

/-- Equiangular `(k + 1) × (k + 1)` Gram matrix with `1` on the diagonal and `-μ` off the
diagonal. -/
def equiangularGram (k : ℕ) (μ : ℝ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else -μ

theorem equiangularGram_def (k : ℕ) (μ : ℝ) :
    equiangularGram k μ = Matrix.of fun i j ↦ if i = j then 1 else -μ := by rfl

@[simp]
theorem equiangularGram_apply (k : ℕ) (μ : ℝ) (i j : Fin (k + 1)) :
    equiangularGram k μ i j = if i = j then 1 else -μ := by rfl

/-- Spectral decomposition of `equiangularGram k μ` into eigenspaces `1 - allOnesProj k`
(eigenvalue `1 + μ`) and `allOnesProj k` (eigenvalue `1 - k * μ`). -/
theorem equiangularGram_eq_spectral (k : ℕ) (μ : ℝ) :
    equiangularGram k μ =
      (1 + μ) • (1 - allOnesProj k) + (1 - (k : ℝ) * μ) • allOnesProj k := by
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [equiangularGram_apply, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.one_apply_eq, allOnesProj_apply, smul_eq_mul]
    calc 1 = (1 + μ) - μ * (((k : ℝ) + 1) * ((k : ℝ) + 1)⁻¹) := by rw [mul_inv_cancel₀ hk1]; ring
      _ = (1 + μ) * (1 - ((k : ℝ) + 1)⁻¹) + (1 - (k : ℝ) * μ) * ((k : ℝ) + 1)⁻¹ := by ring
  · simp only [equiangularGram_apply, hij, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.one_apply_ne hij, allOnesProj_apply, smul_eq_mul, zero_sub, mul_neg]
    calc -μ = -μ * (((k : ℝ) + 1) * ((k : ℝ) + 1)⁻¹) := by rw [mul_inv_cancel₀ hk1]; ring
      _ = -((1 + μ) * ((k : ℝ) + 1)⁻¹) + (1 - (k : ℝ) * μ) * ((k : ℝ) + 1)⁻¹ := by ring

/-- Positive-semidefinite symmetric square-root dictionary of `equiangularGram k μ`. -/
noncomputable def equiangularDict (k : ℕ) (μ : ℝ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Real.sqrt (1 + μ) • (1 - allOnesProj k) + Real.sqrt (1 - (k : ℝ) * μ) • allOnesProj k

theorem equiangularDict_def (k : ℕ) (μ : ℝ) :
    equiangularDict k μ =
      Real.sqrt (1 + μ) • (1 - allOnesProj k) + Real.sqrt (1 - (k : ℝ) * μ) • allOnesProj k := by
  rfl

/-- Symmetry of `equiangularDict k μ`. -/
@[simp]
theorem equiangularDict_transpose (k : ℕ) (μ : ℝ) :
    (equiangularDict k μ)ᵀ = equiangularDict k μ := by
  simp [equiangularDict_def, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_sub]

/-- Gram-matrix factorization `(equiangularDict k μ)ᵀ * equiangularDict k μ = equiangularGram k μ`
for `-1 ≤ μ` and `(k : ℝ) * μ ≤ 1`. -/
theorem equiangularDict_transpose_mul_self {k : ℕ} {μ : ℝ} (hμ_low : -1 ≤ μ)
    (hμ_high : (k : ℝ) * μ ≤ 1) :
    (equiangularDict k μ)ᵀ * equiangularDict k μ = equiangularGram k μ := by
  set P := allOnesProj k
  have hP2 : P * P = P := allOnesProj_mul_self k
  have hQP : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP2, sub_self]
  have hPQ : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP2, sub_self]
  have hQ2 : (1 - P) * (1 - P) = 1 - P := by
    rw [sub_mul, one_mul, mul_sub, mul_one, hP2, sub_self, sub_zero]
  have hsq1 : Real.sqrt (1 + μ) * Real.sqrt (1 + μ) = 1 + μ := Real.mul_self_sqrt (by linarith)
  have hsq2 : Real.sqrt (1 - (k : ℝ) * μ) * Real.sqrt (1 - (k : ℝ) * μ) = 1 - (k : ℝ) * μ :=
    Real.mul_self_sqrt (by linarith)
  rw [equiangularDict_transpose, equiangularDict_def, equiangularGram_eq_spectral]
  change (Real.sqrt (1 + μ) • (1 - P) + Real.sqrt (1 - (k : ℝ) * μ) • P) *
      (Real.sqrt (1 + μ) • (1 - P) + Real.sqrt (1 - (k : ℝ) * μ) • P) =
    (1 + μ) • (1 - P) + (1 - (k : ℝ) * μ) • P
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hQ2, hQP, hPQ, hP2,
    smul_zero, add_zero, zero_add, hsq1, hsq2]

/-- Pairwise Euclidean inner products of the columns of `equiangularDict k μ`: `1` on the diagonal
and `-μ` off the diagonal. -/
theorem inner_colEuclidean_equiangularDict {k : ℕ} {μ : ℝ} (hμ_low : -1 ≤ μ)
    (hμ_high : (k : ℝ) * μ ≤ 1) (i j : Fin (k + 1)) :
    ⟪(equiangularDict k μ).colEuclidean i, (equiangularDict k μ).colEuclidean j⟫_ℝ =
      if i = j then 1 else -μ := by
  have hgram := congr_arg (fun M ↦ M i j) (equiangularDict_transpose_mul_self hμ_low hμ_high)
  rw [Matrix.mul_apply, equiangularGram_apply] at hgram
  rw [PiLp.inner_apply]
  exact (Finset.sum_congr rfl fun r _ ↦ by simp [mul_comm]).trans hgram

/-- Every column of `equiangularDict k μ` has unit Euclidean norm when `-1 ≤ μ` and
`(k : ℝ) * μ ≤ 1`. -/
theorem isUnitNormDictionary_equiangularDict {k : ℕ} {μ : ℝ} (hμ_low : -1 ≤ μ)
    (hμ_high : (k : ℝ) * μ ≤ 1) :
    IsUnitNormDictionary (equiangularDict k μ) := by
  rw [isUnitNormDictionary_iff]; intro j
  have hsq : ‖(equiangularDict k μ).colEuclidean j‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_colEuclidean_equiangularDict hμ_low hμ_high j j]; simp
  nlinarith [norm_nonneg ((equiangularDict k μ).colEuclidean j)]

/-- For `1 ≤ k`, `0 ≤ μ`, and `μ ≤ 1 / k`, the mutual coherence of `equiangularDict k μ` is
exactly `μ`. -/
theorem mutualCoherence_equiangularDict {k : ℕ} {μ : ℝ} (hk : 1 ≤ k) (hμ0 : 0 ≤ μ)
    (hμ : μ ≤ 1 / (k : ℝ)) :
    (equiangularDict k μ).mutualCoherence = μ := by
  have hkmul : (k : ℝ) * μ ≤ 1 := (le_div_iff₀' (Nat.cast_pos.mpr hk)).mp hμ
  have hlow : -1 ≤ μ := by linarith
  have hunit : IsUnitNormDictionary (equiangularDict k μ) :=
    isUnitNormDictionary_equiangularDict hlow hkmul
  apply le_antisymm
  · rw [mutualCoherence_le_iff_of_isUnitNormDictionary hunit hμ0]; intro i j hij
    rw [inner_colEuclidean_equiangularDict hlow hkmul i j]; simp [hij, abs_of_nonneg hμ0]
  · let i₀ : Fin (k + 1) := ⟨0, by omega⟩
    let j₀ : Fin (k + 1) := ⟨1, by omega⟩
    have hij₀ : i₀ ≠ j₀ := fun h ↦ by simpa [i₀, j₀] using congr_arg Fin.val h
    have hle := abs_inner_colEuclidean_le_of_isUnitNormDictionary hunit hij₀
    rw [inner_colEuclidean_equiangularDict hlow hkmul i₀ j₀] at hle
    simpa [hij₀, abs_of_nonneg hμ0] using hle

end EquiangularDictionary

/-! ### Section 2: Exact Projected-Atom Correlations on the Equiangular Dictionary -/

section EquiangularProjectedAtoms

private lemma equiangular_card_bounds {k : ℕ} {μ : ℝ} (hk : 1 ≤ k) (hμ0 : 0 ≤ μ)
    (hμ : μ ≤ 1 / (k : ℝ)) {Q : Finset (Fin (k + 1))} (hg : Q.card ≤ k - 1) :
    (Q.card : ℝ) * μ < 1 ∧ 0 < 1 - ((Q.card : ℝ) - 1) * μ ∧ μ ≤ 1 / ((Q.card : ℝ) + 1) := by
  have hkmul : (k : ℝ) * μ ≤ 1 := (le_div_iff₀' (Nat.cast_pos.mpr hk)).mp hμ
  have hcard_le : (Q.card : ℝ) ≤ (k : ℝ) - 1 := by
    have h1 : (Q.card : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hg
    rwa [Nat.cast_sub (R := ℝ) hk, Nat.cast_one] at h1
  have hg_lt : (Q.card : ℝ) * μ < 1 := by
    rcases eq_or_lt_of_le hμ0 with rfl | hμ_pos
    · simp
    · nlinarith
  exact ⟨hg_lt, by nlinarith, (le_div_iff₀' (by positivity)).mpr (by nlinarith)⟩

/-- Closed-form orthogonal complement projection of an unselected atom `i ∉ Q` (`Q.card ≤ k - 1`)
in `equiangularDict k μ`. -/
theorem projectedAtom_equiangularDict {k : ℕ} {μ : ℝ} (hk : 1 ≤ k) (hμ0 : 0 ≤ μ)
    (hμ : μ ≤ 1 / (k : ℝ)) {Q : Finset (Fin (k + 1))} (hg : Q.card ≤ k - 1)
    {i : Fin (k + 1)} (hi : i ∉ Q) :
    projectedAtom (equiangularDict k μ) Q i =
      (equiangularDict k μ).colEuclidean i +
        (μ / (1 - ((Q.card : ℝ) - 1) * μ)) •
          ∑ q ∈ Q, (equiangularDict k μ).colEuclidean q := by
  set A := equiangularDict k μ
  have hkmul : (k : ℝ) * μ ≤ 1 := (le_div_iff₀' (Nat.cast_pos.mpr hk)).mp hμ
  have hlow : -1 ≤ μ := by linarith
  have hden : 0 < 1 - ((Q.card : ℝ) - 1) * μ := (equiangular_card_bounds hk hμ0 hμ hg).2.1
  set c : ℝ := μ / (1 - ((Q.card : ℝ) - 1) * μ)
  set s : EuclideanSpace ℝ (Fin (k + 1)) := ∑ q ∈ Q, A.colEuclidean q
  set u : EuclideanSpace ℝ (Fin (k + 1)) := A.colEuclidean i + c • s
  have hdiff_mem : A.colEuclidean i - u ∈ colSpan A Q := by
    rw [show A.colEuclidean i - u = (-c) • s by simp [u]]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun q hq ↦ mem_colSpan_of_mem A hq)
  have hu_orth_gen : ∀ q₀ ∈ Q, ⟪A.colEuclidean q₀, u⟫_ℝ = 0 := fun q₀ hq₀ ↦ by
    have hne_i : q₀ ≠ i := fun h ↦ hi (h ▸ hq₀)
    have hconst : ∀ q ∈ Q.erase q₀, ⟪A.colEuclidean q₀, A.colEuclidean q⟫_ℝ = -μ := fun q hq ↦ by
      rw [inner_colEuclidean_equiangularDict hlow hkmul]; simp [(Finset.ne_of_mem_erase hq).symm]
    have hsum_q : ⟪A.colEuclidean q₀, s⟫_ℝ = 1 - ((Q.card : ℝ) - 1) * μ := by
      rw [inner_sum, ← Finset.add_sum_erase _ _ hq₀, inner_colEuclidean_equiangularDict hlow hkmul]
      simp only [↓reduceIte]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem hq₀, Nat.cast_sub (R := ℝ) (Finset.one_le_card.mpr ⟨q₀, hq₀⟩),
        Nat.cast_one]
      ring
    rw [inner_add_right, inner_smul_right, hsum_q,
      inner_colEuclidean_equiangularDict hlow hkmul q₀ i]
    simp only [hne_i, ↓reduceIte, c]; rw [div_mul_cancel₀ _ hden.ne']; ring
  have hu_mem_orth : u ∈ (colSpan A Q)ᗮ := by
    rw [Submodule.mem_orthogonal]; intro z hz; rw [colSpan_def] at hz
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun r x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hz
    rintro _ ⟨q₀, hq₀, rfl⟩; exact hu_orth_gen q₀ hq₀
  have hdecomp : A.colEuclidean i = (A.colEuclidean i - u) + u := by abel
  have h0 : (colSpan A Q)ᗮ.starProjection (A.colEuclidean i - u) = 0 := by
    rwa [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
  calc projectedAtom A Q i
      = (colSpan A Q)ᗮ.starProjection ((A.colEuclidean i - u) + u) := by
        rw [← hdecomp, projectedAtom_def, orthProjCompl_def]
    _ = (colSpan A Q)ᗮ.starProjection (A.colEuclidean i - u) +
          (colSpan A Q)ᗮ.starProjection u := map_add _ _ _
    _ = u := by rw [h0, Submodule.starProjection_eq_self_iff.mpr hu_mem_orth, zero_add]

private lemma inner_projectedAtom_equiangularDict_pair {k : ℕ} {μ : ℝ} (hk : 1 ≤ k) (hμ0 : 0 ≤ μ)
    (hμ : μ ≤ 1 / (k : ℝ)) {Q : Finset (Fin (k + 1))} (hg : Q.card ≤ k - 1)
    {i j : Fin (k + 1)} (hi : i ∉ Q) (hj : j ∉ Q) :
    ⟪projectedAtom (equiangularDict k μ) Q i, projectedAtom (equiangularDict k μ) Q j⟫_ℝ =
      (if i = j then 1 else -μ) -
        ((Q.card : ℝ) * μ ^ 2) / (1 - ((Q.card : ℝ) - 1) * μ) := by
  set A := equiangularDict k μ
  have hkmul : (k : ℝ) * μ ≤ 1 := (le_div_iff₀' (Nat.cast_pos.mpr hk)).mp hμ
  have hlow : -1 ≤ μ := by linarith
  have hsymm := inner_projectedAtom_residual A Q (A.colEuclidean j) i
  simp only [residual_def, projectedAtom_def] at hsymm
  have hconst : ∀ q ∈ Q, ⟪A.colEuclidean i, A.colEuclidean q⟫_ℝ = -μ := fun q hq ↦ by
    rw [inner_colEuclidean_equiangularDict hlow hkmul i q]
    simp [show i ≠ q from fun h ↦ hi (h ▸ hq)]
  calc ⟪projectedAtom A Q i, projectedAtom A Q j⟫_ℝ
      = ⟪A.colEuclidean i, projectedAtom A Q j⟫_ℝ := by simpa [projectedAtom_def] using hsymm
    _ = (if i = j then 1 else -μ) +
          (μ / (1 - ((Q.card : ℝ) - 1) * μ)) * ((Q.card : ℝ) * (-μ)) := by
        rw [projectedAtom_equiangularDict hk hμ0 hμ hg hj, inner_add_right, inner_smul_right,
          inner_sum, inner_colEuclidean_equiangularDict hlow hkmul i j,
          Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    _ = (if i = j then 1 else -μ) -
          ((Q.card : ℝ) * μ ^ 2) / (1 - ((Q.card : ℝ) - 1) * μ) := by ring

private lemma norm_projectedAtom_equiangularDict_sq {k : ℕ} {μ : ℝ} (hk : 1 ≤ k) (hμ0 : 0 ≤ μ)
    (hμ : μ ≤ 1 / (k : ℝ)) {Q : Finset (Fin (k + 1))} (hg : Q.card ≤ k - 1)
    {i : Fin (k + 1)} (hi : i ∉ Q) :
    ‖projectedAtom (equiangularDict k μ) Q i‖ ^ 2 = alphaG .omp μ Q.card := by
  have hden : 0 < 1 - ((Q.card : ℝ) - 1) * μ := (equiangular_card_bounds hk hμ0 hμ hg).2.1
  rw [← real_inner_self_eq_norm_sq, inner_projectedAtom_equiangularDict_pair hk hμ0 hμ hg hi hi]
  simp only [↓reduceIte, alphaG_omp]
  refine (eq_div_iff hden.ne').mpr ?_
  calc (1 - (Q.card : ℝ) * μ ^ 2 / (1 - ((Q.card : ℝ) - 1) * μ)) * (1 - ((Q.card : ℝ) - 1) * μ)
      = (1 - ((Q.card : ℝ) - 1) * μ) -
          ((Q.card : ℝ) * μ ^ 2 / (1 - ((Q.card : ℝ) - 1) * μ)) *
            (1 - ((Q.card : ℝ) - 1) * μ) := by ring
    _ = (μ + 1) * (1 - (Q.card : ℝ) * μ) := by rw [div_mul_cancel₀ _ hden.ne']; ring

/-- Exact self-correlation identity `⟪c̃_i, ã_i⟫_ℝ = α_g` for any unselected atom `i ∉ Q`
(`Q.card ≤ k - 1`) in `equiangularDict k μ` (`0 ≤ μ ≤ 1 / k`). -/
theorem equiangularDict_inner_oxxAtom_self (alg : OxxAlg) {k : ℕ} {μ : ℝ} (hk : 1 ≤ k)
    (hμ0 : 0 ≤ μ) (hμ : μ ≤ 1 / (k : ℝ)) {Q : Finset (Fin (k + 1))} (hg : Q.card ≤ k - 1)
    {i : Fin (k + 1)} (hi : i ∉ Q) :
    ⟪oxxAtom alg (equiangularDict k μ) Q i, projectedAtom (equiangularDict k μ) Q i⟫_ℝ =
      alphaG alg μ Q.card := by
  have hsq := norm_projectedAtom_equiangularDict_sq hk hμ0 hμ hg hi
  have hg_lt : (Q.card : ℝ) * μ < 1 := (equiangular_card_bounds hk hμ0 hμ hg).1
  cases alg
  · rw [oxxAtom_omp, real_inner_self_eq_norm_sq, hsq]
  · rw [oxxAtom_ols, normalizedProjectedAtom_def, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, alphaG_ols, ← hsq, Real.sqrt_sq (norm_nonneg _)]
    have ha_pos : 0 < alphaG .omp μ Q.card := alphaG_pos .omp hμ0 hg_lt
    have hnorm_ne : ‖projectedAtom (equiangularDict k μ) Q i‖ ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow two_ne_zero] at hsq; linarith only [hsq, ha_pos]
    rw [sq, ← mul_assoc, inv_mul_cancel₀ hnorm_ne, one_mul]

/-- Exact cross-correlation identity `⟪c̃_i, ã_j⟫_ℝ = -μ_g` for distinct unselected atoms
`i, j ∉ Q` (`i ≠ j`, `Q.card ≤ k - 1`) in `equiangularDict k μ` (`0 ≤ μ ≤ 1 / k`). -/
theorem equiangularDict_inner_oxxAtom_ne (alg : OxxAlg) {k : ℕ} {μ : ℝ} (hk : 1 ≤ k)
    (hμ0 : 0 ≤ μ) (hμ : μ ≤ 1 / (k : ℝ)) {Q : Finset (Fin (k + 1))} (hg : Q.card ≤ k - 1)
    {i j : Fin (k + 1)} (hi : i ∉ Q) (hj : j ∉ Q) (hij : i ≠ j) :
    ⟪oxxAtom alg (equiangularDict k μ) Q i, projectedAtom (equiangularDict k μ) Q j⟫_ℝ =
      -muG alg μ Q.card := by
  obtain ⟨hg_lt, hden, hμ_succ⟩ := equiangular_card_bounds hk hμ0 hμ hg
  have h1g : 0 < 1 - (Q.card : ℝ) * μ := by linarith
  have homp_id : (μ / (1 - (Q.card : ℝ) * μ)) * alphaG .omp μ Q.card =
      (μ * (μ + 1)) / (1 - ((Q.card : ℝ) - 1) * μ) := by
    rw [alphaG_omp]; simp only [div_eq_mul_inv]
    calc (μ * (1 - (Q.card : ℝ) * μ)⁻¹) *
          (((μ + 1) * (1 - (Q.card : ℝ) * μ)) * (1 - ((Q.card : ℝ) - 1) * μ)⁻¹)
        = ((1 - (Q.card : ℝ) * μ) * (1 - (Q.card : ℝ) * μ)⁻¹) *
            ((μ * (μ + 1)) * (1 - ((Q.card : ℝ) - 1) * μ)⁻¹) := by ring
      _ = (μ * (μ + 1)) * (1 - ((Q.card : ℝ) - 1) * μ)⁻¹ := by rw [mul_inv_cancel₀ h1g.ne', one_mul]
  have hne : ⟪projectedAtom (equiangularDict k μ) Q i, projectedAtom (equiangularDict k μ) Q j⟫_ℝ =
      -(μ * (μ + 1)) / (1 - ((Q.card : ℝ) - 1) * μ) := by
    rw [inner_projectedAtom_equiangularDict_pair hk hμ0 hμ hg hi hj]
    simp only [hij, ↓reduceIte]
    refine (eq_div_iff hden.ne').mpr ?_
    calc (-μ - (Q.card : ℝ) * μ ^ 2 / (1 - ((Q.card : ℝ) - 1) * μ)) * (1 - ((Q.card : ℝ) - 1) * μ)
        = -μ * (1 - ((Q.card : ℝ) - 1) * μ) -
            ((Q.card : ℝ) * μ ^ 2 / (1 - ((Q.card : ℝ) - 1) * μ)) *
              (1 - ((Q.card : ℝ) - 1) * μ) := by ring
      _ = -(μ * (μ + 1)) := by rw [div_mul_cancel₀ _ hden.ne']; ring
  have hsq := norm_projectedAtom_equiangularDict_sq hk hμ0 hμ hg hi
  rw [muG_eq_of_le_inv_succ alg hμ0 hμ_succ]
  cases alg
  · rw [oxxAtom_omp, hne, homp_id, neg_div]
  · rw [oxxAtom_ols, normalizedProjectedAtom_def, inner_smul_left, RCLike.conj_to_real, hne,
      alphaG_ols]
    have ha_pos : 0 < alphaG .omp μ Q.card := alphaG_pos .omp hμ0 hg_lt
    have hsqrt_pos : 0 < Real.sqrt (alphaG .omp μ Q.card) := Real.sqrt_pos.mpr ha_pos
    rw [show ‖projectedAtom (equiangularDict k μ) Q i‖ = Real.sqrt (alphaG .omp μ Q.card) by
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]]
    calc (Real.sqrt (alphaG .omp μ Q.card))⁻¹ * (-(μ * (μ + 1)) / (1 - ((Q.card : ℝ) - 1) * μ))
        = -(((μ * (μ + 1)) / (1 - ((Q.card : ℝ) - 1) * μ)) /
            Real.sqrt (alphaG .omp μ Q.card)) := by ring
      _ = -(μ / (1 - (Q.card : ℝ) * μ) * Real.sqrt (alphaG .omp μ Q.card)) := by
          congr 1; rw [div_eq_iff hsqrt_pos.ne', mul_assoc, Real.mul_self_sqrt ha_pos.le, homp_id]

end EquiangularProjectedAtoms

/-! ### Section 3: Canonical Support, Enumeration, and Greedy Prefix Residual Correlations -/

section CanonicalSupportAndPrefixes

/-- Canonical `k`-element support `{0, ..., k - 1} = univ \ {Fin.last k}` in `Fin (k + 1)`. -/
def firstKSupport (k : ℕ) : Finset (Fin (k + 1)) := Finset.univ.erase (Fin.last k)

theorem firstKSupport_def (k : ℕ) : firstKSupport k = Finset.univ.erase (Fin.last k) := by rfl

@[simp]
theorem mem_firstKSupport_iff {k : ℕ} {i : Fin (k + 1)} :
    i ∈ firstKSupport k ↔ i.1 < k := by
  rw [firstKSupport_def, Finset.mem_erase]
  have hi_lt : i.1 < k + 1 := i.2
  refine ⟨fun ⟨hne, _⟩ ↦ ?_, fun hlt ↦ ⟨fun h ↦ ?_, Finset.mem_univ i⟩⟩
  · have hne_val : i.1 ≠ k := fun hv ↦ hne (Fin.ext hv); omega
  · subst h; simp at hlt

/-- The final index `Fin.last k` lies outside `firstKSupport k`. -/
theorem last_notMem_firstKSupport (k : ℕ) : Fin.last k ∉ firstKSupport k := by simp

@[simp]
theorem card_firstKSupport (k : ℕ) : (firstKSupport k).card = k := by
  rw [firstKSupport_def, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin]
  omega

/-- Canonical order-preserving inclusion `Fin k ↪ Fin (k + 1)` enumerating `firstKSupport k`. -/
@[expose] def firstKEnum (k : ℕ) : Fin k ↪ Fin (k + 1) := Fin.castSuccEmb

theorem firstKEnum_def (k : ℕ) : firstKEnum k = Fin.castSuccEmb := by rfl

@[simp]
theorem firstKEnum_apply (k : ℕ) (a : Fin k) : firstKEnum k a = a.castSucc := by rfl

@[simp]
theorem map_firstKEnum_univ (k : ℕ) :
    Finset.map (firstKEnum k) Finset.univ = firstKSupport k := by
  ext z
  simp only [Finset.mem_map, Finset.mem_univ, true_and, firstKEnum_apply, mem_firstKSupport_iff]
  exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.2, fun hz ↦ ⟨⟨z.1, hz⟩, Fin.ext rfl⟩⟩

/-- Prefix `{0, ..., g - 1}` of `Fin (k + 1)` selected before iteration `g + 1`. -/
def prefixSupport (k g : ℕ) : Finset (Fin (k + 1)) :=
  Finset.univ.filter fun a : Fin (k + 1) ↦ a.1 < g

theorem prefixSupport_def (k g : ℕ) :
    prefixSupport k g = Finset.univ.filter fun a : Fin (k + 1) ↦ a.1 < g := by rfl

@[simp]
theorem mem_prefixSupport_iff {k g : ℕ} {a : Fin (k + 1)} :
    a ∈ prefixSupport k g ↔ a.1 < g := by simp [prefixSupport_def]

@[simp]
theorem prefixSupport_zero (k : ℕ) : prefixSupport k 0 = ∅ := by ext a; simp

/-- Extending `prefixSupport k g` by one element appends `⟨g, _⟩`. -/
theorem prefixSupport_succ {k g : ℕ} (hg : g ≤ k) :
    prefixSupport k (g + 1) = insert ⟨g, by omega⟩ (prefixSupport k g) := by
  ext a; simp only [mem_prefixSupport_iff, Finset.mem_insert, Fin.ext_iff]; omega

/-- Cardinality of `prefixSupport k g` when `g ≤ k + 1`. -/
theorem card_prefixSupport {k g : ℕ} (hg : g ≤ k + 1) : (prefixSupport k g).card = g := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [prefixSupport_succ (by omega), Finset.card_insert_of_notMem (by simp), ih (by omega)]

/-- Closed-form projected residual correlation on `equiangularDict k μ` after selecting
`prefixSupport k g` (`g ≤ k - 1`):
`⟪c̃_i, r^{prefixSupport k g}⟫_ℝ = α_g * x i - μ_g * ∑_{l ∈ (prefixSupport k g)ᶜ \ {i}} x l`. -/
theorem corr_prefixSupport_equiangular (alg : OxxAlg) {k : ℕ} {μ : ℝ} (hk : 1 ≤ k)
    (hμ0 : 0 ≤ μ) (hμ : μ ≤ 1 / (k : ℝ)) (x : Fin (k + 1) → ℝ) {g : ℕ} (hg : g ≤ k - 1)
    {i : Fin (k + 1)} (hi : i ∉ prefixSupport k g) :
    ⟪oxxAtom alg (equiangularDict k μ) (prefixSupport k g) i,
      residual (equiangularDict k μ) (prefixSupport k g)
        (noiselessMeasurement (equiangularDict k μ) x)⟫_ℝ =
      alphaG alg μ g * x i - muG alg μ g * ∑ l ∈ (prefixSupport k g)ᶜ.erase i, x l := by
  set A := equiangularDict k μ
  set Q := prefixSupport k g
  have hQcard : Q.card = g := card_prefixSupport (by omega)
  have hg_le : Q.card ≤ k - 1 := by omega
  rw [residual_noiselessMeasurement_eq, inner_sum]
  simp only [inner_smul_right]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_compl.mpr hi)]
  have hself := equiangularDict_inner_oxxAtom_self alg hk hμ0 hμ hg_le hi
  rw [hQcard] at hself; rw [hself]
  have hterm : ∀ l ∈ Qᶜ.erase i,
      x l * ⟪oxxAtom alg A Q i, projectedAtom A Q l⟫_ℝ = x l * (-muG alg μ g) := fun l hl ↦ by
    have hc := equiangularDict_inner_oxxAtom_ne alg hk hμ0 hμ hg_le hi
      (Finset.mem_compl.mp (Finset.mem_of_mem_erase hl)) (Finset.ne_of_mem_erase hl).symm
    rw [hQcard] at hc; rw [hc]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]; ring

end CanonicalSupportAndPrefixes

end Papers.arxiv_1401_7533
