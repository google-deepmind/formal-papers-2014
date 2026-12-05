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

public import Papers.arxiv_1401_7533.SelectionRule

/-!
# Projected-Atom Coherence Bounds and Unified OMP/OLS Correlation Parameters

Proves the projected-atom Euclidean norm lower bound and cross-correlation upper bound under mutual
coherence, together with the self-correlation (`α_g`) and cross-correlation (`μ_g`) bounds for the
unified `Oxx` test vectors in Orthogonal Matching Pursuit and Orthogonal Least Squares.

## Main declarations

- `Papers.arxiv_1401_7533.norm_projectedAtom_sq_ge`,
  `Papers.arxiv_1401_7533.abs_inner_projectedAtom_le`,
  `Papers.arxiv_1401_7533.projectedAtom_coherence_bounds`: projected-atom squared-norm lower
  bound and cross-inner-product upper bound under `(Q.card : ℝ) * A.mutualCoherence < 1`.
- `Papers.arxiv_1401_7533.alphaG_pos`, `Papers.arxiv_1401_7533.alphaG_le_one`,
  `Papers.arxiv_1401_7533.one_sub_mul_le_alphaG`, `Papers.arxiv_1401_7533.muG_nonneg`,
  `Papers.arxiv_1401_7533.muG_le_one`,
  `Papers.arxiv_1401_7533.inner_oxxAtom_projectedAtom_ge_alphaG`,
  `Papers.arxiv_1401_7533.abs_inner_oxxAtom_projectedAtom_le_muG`,
  `Papers.arxiv_1401_7533.oxxAtom_projectedAtom_bounds`: unified `α_g` and `μ_g` correlation
  bounds for OMP and OLS.

## Source correspondence

Corresponds to `arXiv:1401.7533` (revised 2015-10-08;
`muvsdecay_final.tex`):
- `lemma:laumu` / `eq:lem1` (lines 1624–1637): `norm_projectedAtom_sq_ge`,
  `abs_inner_projectedAtom_le`, `projectedAtom_coherence_bounds`.
- `lemma:alphabeta` / `eq:alphadef`–`eq:mudef` (lines 1640–1726) and line 2335: `alphaG_pos`,
  `alphaG_le_one`, `one_sub_mul_le_alphaG`, `muG_nonneg`, `muG_le_one`,
  `inner_oxxAtom_projectedAtom_ge_alphaG`, `abs_inner_oxxAtom_projectedAtom_le_muG`,
  `oxxAtom_projectedAtom_bounds`.
-/

public section

namespace Papers.arxiv_1401_7533

open scoped InnerProductSpace

/-! ### Section 1: Projected-Atom Norm and Cross-Correlation Bounds -/

section ProjectedAtomBounds

variable {m n : Type*} [Fintype m]

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    (∑ i : ι, f i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, (f i) ^ 2 := by
  have hnonneg : 0 ≤ ∑ i : ι, ∑ j : ι, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexpand : ∑ i : ι, ∑ j : ι, (f i - f j) ^ 2 =
      2 * (Fintype.card ι : ℝ) * (∑ i : ι, (f i) ^ 2) - 2 * (∑ i : ι, f i) ^ 2 := by
    have h1 : ∀ i : ι, ∑ j : ι, (f i - f j) ^ 2 =
        (Fintype.card ι : ℝ) * (f i) ^ 2 - 2 * f i * (∑ j : ι, f j) + ∑ j : ι, (f j) ^ 2 := by
      intro i
      calc
        ∑ j : ι, (f i - f j) ^ 2 = ∑ j : ι, ((f i) ^ 2 - 2 * f i * f j + (f j) ^ 2) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (∑ _j : ι, (f i) ^ 2) - (∑ j : ι, 2 * f i * f j) + ∑ j : ι, (f j) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (Fintype.card ι : ℝ) * (f i) ^ 2 - 2 * f i * (∑ j : ι, f j) + ∑ j : ι, (f j) ^ 2 := by
          simp [← Finset.mul_sum]
    calc
      ∑ i : ι, ∑ j : ι, (f i - f j) ^ 2
        = ∑ i : ι, ((Fintype.card ι : ℝ) * (f i) ^ 2 - 2 * f i * (∑ j : ι, f j) +
            ∑ j : ι, (f j) ^ 2) := Finset.sum_congr rfl fun i _ ↦ h1 i
      _ = (∑ i : ι, (Fintype.card ι : ℝ) * (f i) ^ 2) -
            (∑ i : ι, 2 * f i * (∑ j : ι, f j)) + ∑ _i : ι, ∑ j : ι, (f j) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (Fintype.card ι : ℝ) * (∑ i : ι, (f i) ^ 2) -
            2 * (∑ i : ι, f i) * (∑ j : ι, f j) +
            (Fintype.card ι : ℝ) * (∑ j : ι, (f j) ^ 2) := by
          rw [← Finset.mul_sum]
          have hmid : ∑ i : ι, 2 * f i * (∑ j : ι, f j) =
              2 * (∑ i : ι, f i) * (∑ j : ι, f j) := by
            calc
              ∑ i : ι, 2 * f i * (∑ j : ι, f j)
                = ∑ i : ι, f i * (2 * ∑ j : ι, f j) :=
                  Finset.sum_congr rfl fun _ _ ↦ by ring
              _ = (∑ i : ι, f i) * (2 * ∑ j : ι, f j) := (Finset.sum_mul _ _ _).symm
              _ = 2 * (∑ i : ι, f i) * (∑ j : ι, f j) := by ring
          rw [hmid]
          simp
      _ = 2 * (Fintype.card ι : ℝ) * (∑ i : ι, (f i) ^ 2) - 2 * (∑ i : ι, f i) ^ 2 := by ring
  linarith

private lemma exists_colSpan_projection_Expansion {A : Matrix m n ℝ} (hA : IsUnitNormDictionary A)
    {Q : Finset n} (hg : (Q.card : ℝ) * A.mutualCoherence < 1) {j : n} (hj : j ∉ Q) :
    ∃ z : Q → ℝ,
      (colSpan A Q).starProjection (A.colEuclidean j) = ∑ q : Q, z q • A.colEuclidean q.1 ∧
      ∑ q : Q, |z q| ≤
        (Q.card : ℝ) * A.mutualCoherence / (1 - ((Q.card : ℝ) - 1) * A.mutualCoherence) := by
  classical
  set μ := A.mutualCoherence
  set g := Q.card
  have hμ0 : 0 ≤ μ := A.mutualCoherence_nonneg
  have hdenom_pos : 0 < 1 - ((g : ℝ) - 1) * μ := by nlinarith
  set p := (colSpan A Q).starProjection (A.colEuclidean j)
  have hp_mem : p ∈ (submatrixCLM A Q).range := by
    rw [range_submatrixCLM_eq_colSpan]
    exact Submodule.starProjection_apply_mem _ _
  obtain ⟨zLp, hzLp⟩ := LinearMap.mem_range.mp hp_mem
  let z : Q → ℝ := fun q ↦ zLp q
  have hp_eq : p = ∑ q : Q, z q • A.colEuclidean q.1 := by
    have hz : submatrixCLM A Q zLp = ∑ q : Q, z q • A.colEuclidean q.1 := by
      ext r
      simp [submatrixCLM_def, z, Matrix.mulVec, dotProduct, mul_comm]
    exact hzLp.symm.trans hz
  refine ⟨z, hp_eq, ?_⟩
  rcases Nat.eq_zero_or_pos g with hg0 | hg_pos
  · have hQ : Q = ∅ := Finset.card_eq_zero.mp hg0
    subst hQ
    simp [g]
  · set S₁ := ∑ q : Q, |z q|
    set S₂ := ∑ q : Q, (z q) ^ 2
    have hS₁_nonneg : 0 ≤ S₁ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hCS : S₁ ^ 2 ≤ (g : ℝ) * S₂ := by
      have hcard : Fintype.card Q = g := Fintype.card_coe Q
      simpa [S₁, S₂, hcard, sq_abs] using sq_sum_le_card_mul_sum_sq (fun q : Q ↦ |z q|)
    have horth : A.colEuclidean j - p ∈ (colSpan A Q)ᗮ :=
      Submodule.sub_starProjection_mem_orthogonal _
    have hinner_eq :
        ∀ q : Q, ⟪A.colEuclidean q.1, p⟫_ℝ = ⟪A.colEuclidean q.1, A.colEuclidean j⟫_ℝ := by
      intro q
      have h0 : ⟪A.colEuclidean q.1, A.colEuclidean j - p⟫_ℝ = 0 :=
        ((colSpan A Q).mem_orthogonal _).mp horth _ (mem_colSpan_of_mem A q.2)
      rw [inner_sub_right, sub_eq_zero] at h0
      exact h0.symm
    have hp_upper : ‖p‖ ^ 2 ≤ μ * S₁ := by
      calc
        ‖p‖ ^ 2 = ⟪p, p⟫_ℝ := (real_inner_self_eq_norm_sq p).symm
        _ = ⟪∑ q : Q, z q • A.colEuclidean q.1, p⟫_ℝ := by rw [← hp_eq]
        _ = ∑ q : Q, z q * ⟪A.colEuclidean q.1, p⟫_ℝ := by
            rw [sum_inner]
            exact Finset.sum_congr rfl fun q _ ↦ by rw [inner_smul_left, RCLike.conj_to_real]
        _ = ∑ q : Q, z q * ⟪A.colEuclidean q.1, A.colEuclidean j⟫_ℝ :=
            Finset.sum_congr rfl fun q _ ↦ by rw [hinner_eq q]
        _ ≤ ∑ q : Q, |z q * ⟪A.colEuclidean q.1, A.colEuclidean j⟫_ℝ| :=
            Finset.sum_le_sum fun q _ ↦ le_abs_self _
        _ = ∑ q : Q, |z q| * |⟪A.colEuclidean q.1, A.colEuclidean j⟫_ℝ| :=
            Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
        _ ≤ ∑ q : Q, |z q| * μ := Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left
            (abs_inner_colEuclidean_le_of_isUnitNormDictionary hA
              (fun hqj ↦ hj (hqj ▸ q.2))) (abs_nonneg _)
        _ = μ * S₁ := by rw [← Finset.sum_mul, mul_comm]
    have hpair : ∀ q₁ q₂ : Q,
        (if q₁ = q₂ then (1 + μ) * (z q₁) ^ 2 else 0) - μ * |z q₁| * |z q₂| ≤
          z q₁ * z q₂ * ⟪A.colEuclidean q₁.1, A.colEuclidean q₂.1⟫_ℝ := by
      intro q₁ q₂
      by_cases hq : q₁ = q₂
      · subst hq
        simp only [↓reduceIte, real_inner_self_eq_norm_sq, isUnitNormDictionary_iff.mp hA q₁.1,
          one_pow]
        have hsq : |z q₁| * |z q₁| = (z q₁) ^ 2 := by rw [← sq, sq_abs]
        exact le_of_eq (by rw [mul_assoc μ, hsq]; ring)
      · simp only [hq, ↓reduceIte, zero_sub]
        have hne : q₁.1 ≠ q₂.1 := fun hval ↦ hq (Subtype.ext hval)
        have hcoh : |⟪A.colEuclidean q₁.1, A.colEuclidean q₂.1⟫_ℝ| ≤ μ :=
          abs_inner_colEuclidean_le_of_isUnitNormDictionary hA hne
        have habs : |z q₁ * z q₂ * ⟪A.colEuclidean q₁.1, A.colEuclidean q₂.1⟫_ℝ| ≤
            μ * |z q₁| * |z q₂| := by
          rw [abs_mul, abs_mul]
          calc
            |z q₁| * |z q₂| * |⟪A.colEuclidean q₁.1, A.colEuclidean q₂.1⟫_ℝ|
              ≤ |z q₁| * |z q₂| * μ :=
                mul_le_mul_of_nonneg_left hcoh (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            _ = μ * |z q₁| * |z q₂| := by ring
        linarith [neg_abs_le (z q₁ * z q₂ * ⟪A.colEuclidean q₁.1, A.colEuclidean q₂.1⟫_ℝ)]
    have hp_lower : (1 + μ) * S₂ - μ * S₁ ^ 2 ≤ ‖p‖ ^ 2 := by
      have hquad : ‖p‖ ^ 2 =
          ∑ q₁ : Q, ∑ q₂ : Q, z q₁ * z q₂ * ⟪A.colEuclidean q₁.1, A.colEuclidean q₂.1⟫_ℝ := by
        rw [← real_inner_self_eq_norm_sq, hp_eq, sum_inner]
        refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
        rw [inner_sum]
        refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
        rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        ring
      rw [hquad]
      calc
        (1 + μ) * S₂ - μ * S₁ ^ 2
          = ∑ q₁ : Q, ∑ q₂ : Q,
              ((if q₁ = q₂ then (1 + μ) * (z q₁) ^ 2 else 0) - μ * |z q₁| * |z q₂|) := by
            have hdiag : ∑ q₁ : Q, ∑ q₂ : Q, (if q₁ = q₂ then (1 + μ) * (z q₁) ^ 2 else 0) =
                (1 + μ) * S₂ := by
              simp [S₂, Finset.mul_sum]
            have hoff : ∑ q₁ : Q, ∑ q₂ : Q, μ * |z q₁| * |z q₂| = μ * S₁ ^ 2 := by
              calc
                ∑ q₁ : Q, ∑ q₂ : Q, μ * |z q₁| * |z q₂|
                  = ∑ q₁ : Q, (μ * |z q₁|) * S₁ :=
                    Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
                _ = (∑ q₁ : Q, μ * |z q₁|) * S₁ := (Finset.sum_mul _ _ _).symm
                _ = μ * S₁ ^ 2 := by rw [← Finset.mul_sum]; ring
            simp only [Finset.sum_sub_distrib, hdiag, hoff]
        _ ≤ ∑ q₁ : Q, ∑ q₂ : Q, z q₁ * z q₂ * ⟪A.colEuclidean q₁.1, A.colEuclidean q₂.1⟫_ℝ :=
            Finset.sum_le_sum fun q₁ _ ↦ Finset.sum_le_sum fun q₂ _ ↦ hpair q₁ q₂
    have hg_real_pos : (0 : ℝ) < g := Nat.cast_pos.mpr hg_pos
    have hcomb : (1 - ((g : ℝ) - 1) * μ) * S₁ ^ 2 ≤ (g : ℝ) * μ * S₁ := by
      have h1 : (g : ℝ) * ((1 + μ) * S₂ - μ * S₁ ^ 2) ≤ (g : ℝ) * (μ * S₁) :=
        mul_le_mul_of_nonneg_left (hp_lower.trans hp_upper) hg_real_pos.le
      have h2 : (1 + μ) * S₁ ^ 2 ≤ (1 + μ) * ((g : ℝ) * S₂) :=
        mul_le_mul_of_nonneg_left hCS (by linarith)
      nlinarith
    rw [le_div_iff₀ hdenom_pos]
    rcases eq_or_lt_of_le hS₁_nonneg with hS0 | hS_pos
    · rw [← hS0, zero_mul]
      exact mul_nonneg (Nat.cast_nonneg g) hμ0
    · nlinarith

/-- Lower bound on the squared Euclidean norm of any unselected projected atom `ã_i` (`i ∉ Q`)
when `(Q.card : ℝ) * A.mutualCoherence < 1`. -/
theorem norm_projectedAtom_sq_ge {A : Matrix m n ℝ} (hA : IsUnitNormDictionary A)
    {Q : Finset n} (hg : (Q.card : ℝ) * A.mutualCoherence < 1) {i : n} (hi : i ∉ Q) :
    ((A.mutualCoherence + 1) * (1 - (Q.card : ℝ) * A.mutualCoherence)) /
        (1 - ((Q.card : ℝ) - 1) * A.mutualCoherence) ≤
      ‖projectedAtom A Q i‖ ^ 2 := by
  set μ := A.mutualCoherence
  set g := Q.card
  have hμ0 : 0 ≤ μ := A.mutualCoherence_nonneg
  have hdenom_pos : 0 < 1 - ((g : ℝ) - 1) * μ := by nlinarith
  obtain ⟨z, hp_eq, hz_l1⟩ := exists_colSpan_projection_Expansion hA hg hi
  set p := (colSpan A Q).starProjection (A.colEuclidean i)
  have horth : A.colEuclidean i - p ∈ (colSpan A Q)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal _
  have hproj_eq : projectedAtom A Q i = A.colEuclidean i - p := by
    rw [projectedAtom_def, orthProjCompl_def, Submodule.starProjection_orthogonal]
    rfl
  have hp_orth_proj : ⟪p, A.colEuclidean i - p⟫_ℝ = 0 :=
    ((colSpan A Q).mem_orthogonal _).mp horth p (Submodule.starProjection_apply_mem _ _)
  have hpyth : ‖projectedAtom A Q i‖ ^ 2 = 1 - ‖p‖ ^ 2 := by
    have hnorm_ai : ‖A.colEuclidean i‖ ^ 2 = 1 := by
      rw [isUnitNormDictionary_iff.mp hA i, one_pow]
    have hsum : A.colEuclidean i = p + (A.colEuclidean i - p) := by abel
    have hsq : ‖A.colEuclidean i‖ ^ 2 = ‖p‖ ^ 2 + ‖A.colEuclidean i - p‖ ^ 2 := by
      calc
        ‖A.colEuclidean i‖ ^ 2
          = ⟪p + (A.colEuclidean i - p), p + (A.colEuclidean i - p)⟫_ℝ := by
            rw [← hsum, real_inner_self_eq_norm_sq]
        _ = ⟪p, p⟫_ℝ + 2 * ⟪p, A.colEuclidean i - p⟫_ℝ +
              ⟪A.colEuclidean i - p, A.colEuclidean i - p⟫_ℝ := by
            simp only [inner_add_left, inner_add_right]
            rw [real_inner_comm (A.colEuclidean i - p) p]
            ring
        _ = ‖p‖ ^ 2 + ‖A.colEuclidean i - p‖ ^ 2 := by
            rw [hp_orth_proj, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
            ring
    rw [hnorm_ai] at hsq
    rw [hproj_eq]
    linarith only [hsq]
  have hp_le : ‖p‖ ^ 2 ≤ (g : ℝ) * μ ^ 2 / (1 - ((g : ℝ) - 1) * μ) := by
    have hinner_eq :
        ∀ q : Q, ⟪A.colEuclidean q.1, p⟫_ℝ = ⟪A.colEuclidean q.1, A.colEuclidean i⟫_ℝ := by
      intro q
      have h0 : ⟪A.colEuclidean q.1, A.colEuclidean i - p⟫_ℝ = 0 :=
        ((colSpan A Q).mem_orthogonal _).mp horth _ (mem_colSpan_of_mem A q.2)
      rw [inner_sub_right, sub_eq_zero] at h0
      exact h0.symm
    calc
      ‖p‖ ^ 2 = ⟪p, p⟫_ℝ := (real_inner_self_eq_norm_sq p).symm
      _ = ⟪∑ q : Q, z q • A.colEuclidean q.1, p⟫_ℝ := by rw [← hp_eq]
      _ = ∑ q : Q, z q * ⟪A.colEuclidean q.1, A.colEuclidean i⟫_ℝ := by
          rw [sum_inner]
          exact Finset.sum_congr rfl fun q _ ↦ by
            rw [inner_smul_left, RCLike.conj_to_real, hinner_eq q]
      _ ≤ ∑ q : Q, |z q| * |⟪A.colEuclidean q.1, A.colEuclidean i⟫_ℝ| := by
          refine Finset.sum_le_sum fun q _ ↦ ?_
          rw [← abs_mul]
          exact le_abs_self _
      _ ≤ ∑ q : Q, |z q| * μ := Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left
          (abs_inner_colEuclidean_le_of_isUnitNormDictionary hA (fun hqi ↦ hi (hqi ▸ q.2)))
          (abs_nonneg _)
      _ = μ * ∑ q : Q, |z q| := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ μ * ((g : ℝ) * μ / (1 - ((g : ℝ) - 1) * μ)) :=
          mul_le_mul_of_nonneg_left hz_l1 hμ0
      _ = (g : ℝ) * μ ^ 2 / (1 - ((g : ℝ) - 1) * μ) := by ring
  have halg : 1 - (g : ℝ) * μ ^ 2 / (1 - ((g : ℝ) - 1) * μ) =
      ((μ + 1) * (1 - (g : ℝ) * μ)) / (1 - ((g : ℝ) - 1) * μ) := by
    refine (eq_div_iff hdenom_pos.ne').mpr ?_
    calc
      (1 - (g : ℝ) * μ ^ 2 / (1 - ((g : ℝ) - 1) * μ)) * (1 - ((g : ℝ) - 1) * μ)
        = (1 - ((g : ℝ) - 1) * μ) -
            ((g : ℝ) * μ ^ 2 / (1 - ((g : ℝ) - 1) * μ)) * (1 - ((g : ℝ) - 1) * μ) := by ring
      _ = (1 - ((g : ℝ) - 1) * μ) - (g : ℝ) * μ ^ 2 := by
          rw [div_mul_cancel₀ _ hdenom_pos.ne']
      _ = (μ + 1) * (1 - (g : ℝ) * μ) := by ring
  calc
    ((μ + 1) * (1 - (g : ℝ) * μ)) / (1 - ((g : ℝ) - 1) * μ)
      = 1 - (g : ℝ) * μ ^ 2 / (1 - ((g : ℝ) - 1) * μ) := halg.symm
    _ ≤ 1 - ‖p‖ ^ 2 := sub_le_sub_left hp_le 1
    _ = ‖projectedAtom A Q i‖ ^ 2 := hpyth.symm

/-- Upper bound on the cross-correlation `|⟪ã_i, ã_j⟫_ℝ|` of distinct projected atoms (`j ≠ i`)
when `(Q.card : ℝ) * A.mutualCoherence < 1`. -/
theorem abs_inner_projectedAtom_le {A : Matrix m n ℝ} (hA : IsUnitNormDictionary A)
    {Q : Finset n} (hg : (Q.card : ℝ) * A.mutualCoherence < 1) {i j : n} (hij : j ≠ i) :
    |⟪projectedAtom A Q i, projectedAtom A Q j⟫_ℝ| ≤
      (A.mutualCoherence * (A.mutualCoherence + 1)) /
        (1 - ((Q.card : ℝ) - 1) * A.mutualCoherence) := by
  set μ := A.mutualCoherence
  set g := Q.card
  have hμ0 : 0 ≤ μ := A.mutualCoherence_nonneg
  have hdenom_pos : 0 < 1 - ((g : ℝ) - 1) * μ := by nlinarith
  by_cases hi : i ∈ Q
  · rw [projectedAtom_eq_zero_of_mem A hi, inner_zero_left, abs_zero]
    positivity
  · by_cases hj : j ∈ Q
    · rw [projectedAtom_eq_zero_of_mem A hj, inner_zero_right, abs_zero]
      positivity
    · obtain ⟨z, hp_eq, hz_l1⟩ := exists_colSpan_projection_Expansion hA hg hj
      set pj := (colSpan A Q).starProjection (A.colEuclidean j)
      have hpj_proj : projectedAtom A Q j = A.colEuclidean j - pj := by
        rw [projectedAtom_def, orthProjCompl_def, Submodule.starProjection_orthogonal]
        rfl
      have hinner_id : ⟪projectedAtom A Q i, projectedAtom A Q j⟫_ℝ =
          ⟪A.colEuclidean i, A.colEuclidean j⟫_ℝ -
            ∑ q : Q, z q * ⟪A.colEuclidean i, A.colEuclidean q.1⟫_ℝ := by
        have h1 : ⟪projectedAtom A Q i, projectedAtom A Q j⟫_ℝ =
            ⟪A.colEuclidean i, projectedAtom A Q j⟫_ℝ := by
          have := inner_projectedAtom_residual A Q (A.colEuclidean j) i
          simpa [residual_def, projectedAtom_def] using this
        rw [h1, hpj_proj, inner_sub_right, hp_eq, inner_sum]
        simp [inner_smul_right]
      rw [hinner_id]
      have htri : |⟪A.colEuclidean i, A.colEuclidean j⟫_ℝ -
            ∑ q : Q, z q * ⟪A.colEuclidean i, A.colEuclidean q.1⟫_ℝ| ≤
          |⟪A.colEuclidean i, A.colEuclidean j⟫_ℝ| +
            ∑ q : Q, |z q| * |⟪A.colEuclidean i, A.colEuclidean q.1⟫_ℝ| := by
        refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
        exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
          (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
      have hsum_le : ∑ q : Q, |z q| * |⟪A.colEuclidean i, A.colEuclidean q.1⟫_ℝ| ≤
          μ * ((g : ℝ) * μ / (1 - ((g : ℝ) - 1) * μ)) := by
        calc
          ∑ q : Q, |z q| * |⟪A.colEuclidean i, A.colEuclidean q.1⟫_ℝ|
            ≤ ∑ q : Q, |z q| * μ := Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left
                (abs_inner_colEuclidean_le_of_isUnitNormDictionary hA
                  (fun hiq ↦ hi (hiq ▸ q.2))) (abs_nonneg _)
          _ = μ * ∑ q : Q, |z q| := by rw [← Finset.sum_mul, mul_comm]
          _ ≤ μ * ((g : ℝ) * μ / (1 - ((g : ℝ) - 1) * μ)) :=
              mul_le_mul_of_nonneg_left hz_l1 hμ0
      have hij_le : |⟪A.colEuclidean i, A.colEuclidean j⟫_ℝ| ≤ μ :=
        abs_inner_colEuclidean_le_of_isUnitNormDictionary hA hij.symm
      have halg : μ + μ * ((g : ℝ) * μ / (1 - ((g : ℝ) - 1) * μ)) =
          (μ * (μ + 1)) / (1 - ((g : ℝ) - 1) * μ) := by
        refine (eq_div_iff hdenom_pos.ne').mpr ?_
        calc
          (μ + μ * ((g : ℝ) * μ / (1 - ((g : ℝ) - 1) * μ))) * (1 - ((g : ℝ) - 1) * μ)
            = μ * (1 - ((g : ℝ) - 1) * μ) +
                μ * (((g : ℝ) * μ / (1 - ((g : ℝ) - 1) * μ)) * (1 - ((g : ℝ) - 1) * μ)) := by
              ring
          _ = μ * (1 - ((g : ℝ) - 1) * μ) + μ * ((g : ℝ) * μ) := by
              rw [div_mul_cancel₀ _ hdenom_pos.ne']
          _ = μ * (μ + 1) := by ring
      calc
        |⟪A.colEuclidean i, A.colEuclidean j⟫_ℝ -
            ∑ q : Q, z q * ⟪A.colEuclidean i, A.colEuclidean q.1⟫_ℝ|
          ≤ |⟪A.colEuclidean i, A.colEuclidean j⟫_ℝ| +
              ∑ q : Q, |z q| * |⟪A.colEuclidean i, A.colEuclidean q.1⟫_ℝ| := htri
        _ ≤ μ + μ * ((g : ℝ) * μ / (1 - ((g : ℝ) - 1) * μ)) := add_le_add hij_le hsum_le
        _ = (μ * (μ + 1)) / (1 - ((g : ℝ) - 1) * μ) := halg

/-- Bundled projected-atom norm and cross-correlation bounds under `(Q.card : ℝ) * μ < 1`. -/
theorem projectedAtom_coherence_bounds {A : Matrix m n ℝ} (hA : IsUnitNormDictionary A)
    {Q : Finset n} (hg : (Q.card : ℝ) * A.mutualCoherence < 1) :
    (∀ i : n, i ∉ Q →
      ((A.mutualCoherence + 1) * (1 - (Q.card : ℝ) * A.mutualCoherence)) /
          (1 - ((Q.card : ℝ) - 1) * A.mutualCoherence) ≤
        ‖projectedAtom A Q i‖ ^ 2) ∧
    (∀ i j : n, j ≠ i →
      |⟪projectedAtom A Q i, projectedAtom A Q j⟫_ℝ| ≤
        (A.mutualCoherence * (A.mutualCoherence + 1)) /
          (1 - ((Q.card : ℝ) - 1) * A.mutualCoherence)) :=
  ⟨fun _ hi ↦ norm_projectedAtom_sq_ge hA hg hi,
   fun _ _ hij ↦ abs_inner_projectedAtom_le hA hg hij⟩

end ProjectedAtomBounds

/-! ### Section 2: Properties of `α_g`, `μ_g`, `γ_k`, and `horizonDecayFactor` -/

section ParameterProperties

/-- Strict positivity of `alphaG alg μ g` when `0 ≤ μ` and `(g : ℝ) * μ < 1`. -/
theorem alphaG_pos (alg : OxxAlg) {μ : ℝ} {g : ℕ} (hμ0 : 0 ≤ μ) (hg : (g : ℝ) * μ < 1) :
    0 < alphaG alg μ g := by
  have h1 : 0 < μ + 1 := by linarith
  have h2 : 0 < 1 - (g : ℝ) * μ := by linarith
  have h3 : 0 < 1 - ((g : ℝ) - 1) * μ := by nlinarith
  have homp : 0 < alphaG .omp μ g := by
    rw [alphaG_omp]
    positivity
  cases alg
  · exact homp
  · rw [alphaG_ols]
    exact Real.sqrt_pos.mpr homp

/-- Upper bound `alphaG alg μ g ≤ 1` when `0 ≤ μ` and `(g : ℝ) * μ < 1`. -/
theorem alphaG_le_one (alg : OxxAlg) {μ : ℝ} {g : ℕ} (hμ0 : 0 ≤ μ) (hg : (g : ℝ) * μ < 1) :
    alphaG alg μ g ≤ 1 := by
  have hdenom : 0 < 1 - ((g : ℝ) - 1) * μ := by nlinarith
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have homp : alphaG .omp μ g ≤ 1 := by
    rw [alphaG_omp, div_le_one hdenom]
    nlinarith [sq_nonneg μ]
  cases alg
  · exact homp
  · rw [alphaG_ols]
    exact Real.sqrt_le_one.mpr homp

/-- Lower bound `1 - g * μ ≤ alphaG alg μ g` when `0 ≤ μ` and `(g : ℝ) * μ < 1`. -/
theorem one_sub_mul_le_alphaG (alg : OxxAlg) {μ : ℝ} {g : ℕ} (hμ0 : 0 ≤ μ)
    (hg : (g : ℝ) * μ < 1) :
    1 - (g : ℝ) * μ ≤ alphaG alg μ g := by
  have hdenom : 0 < 1 - ((g : ℝ) - 1) * μ := by nlinarith
  have h1g : 0 < 1 - (g : ℝ) * μ := by linarith
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have homp : 1 - (g : ℝ) * μ ≤ alphaG .omp μ g := by
    rw [alphaG_omp, le_div_iff₀ hdenom]
    refine sub_nonneg.mp ?_
    have hfac : (μ + 1) * (1 - (g : ℝ) * μ) -
        (1 - (g : ℝ) * μ) * (1 - ((g : ℝ) - 1) * μ) =
        (g : ℝ) * μ * (1 - (g : ℝ) * μ) := by ring
    rw [hfac]
    exact mul_nonneg (mul_nonneg hg0 hμ0) h1g.le
  cases alg
  · exact homp
  · rw [alphaG_ols]
    have hle1 : alphaG .omp μ g ≤ 1 := alphaG_le_one .omp hμ0 hg
    have hpos : 0 ≤ alphaG .omp μ g := (alphaG_pos .omp hμ0 hg).le
    have hsqrt : alphaG .omp μ g ≤ Real.sqrt (alphaG .omp μ g) :=
      (Real.le_sqrt hpos hpos).mpr (by nlinarith)
    exact homp.trans hsqrt

/-- Nonnegativity of `muG alg μ g` when `0 ≤ μ` and `(g : ℝ) * μ < 1`. -/
theorem muG_nonneg (alg : OxxAlg) {μ : ℝ} {g : ℕ} (hμ0 : 0 ≤ μ) (hg : (g : ℝ) * μ < 1) :
    0 ≤ muG alg μ g := by
  rw [muG_def]
  refine le_min zero_le_one ?_
  have h1g : 0 < 1 - (g : ℝ) * μ := by linarith
  have ha : 0 < alphaG alg μ g := alphaG_pos alg hμ0 hg
  positivity

/-- Upper bound `muG alg μ g ≤ 1`. -/
theorem muG_le_one (alg : OxxAlg) (μ : ℝ) (g : ℕ) : muG alg μ g ≤ 1 := by
  rw [muG_def]
  exact min_le_left _ _

/-- Self-correlation bound `⟪c̃_i, ã_i⟫_ℝ ≥ α_g` for `i ∉ Q` when `(Q.card : ℝ) * μ < 1`. -/
theorem inner_oxxAtom_projectedAtom_ge_alphaG {m n : Type*} [Fintype m] {A : Matrix m n ℝ}
    (hA : IsUnitNormDictionary A) (alg : OxxAlg) {Q : Finset n}
    (hg : (Q.card : ℝ) * A.mutualCoherence < 1) {i : n} (hi : i ∉ Q) :
    alphaG alg A.mutualCoherence Q.card ≤ ⟪oxxAtom alg A Q i, projectedAtom A Q i⟫_ℝ := by
  have hsq := norm_projectedAtom_sq_ge hA hg hi
  have hpos_rhs : 0 < alphaG .omp A.mutualCoherence Q.card :=
    alphaG_pos .omp A.mutualCoherence_nonneg hg
  cases alg
  · rw [oxxAtom_omp, real_inner_self_eq_norm_sq, alphaG_omp]
    exact hsq
  · rw [oxxAtom_ols, normalizedProjectedAtom_def, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, alphaG_ols]
    have hnorm_pos : 0 < ‖projectedAtom A Q i‖ := by
      by_contra hle
      have h0 : ‖projectedAtom A Q i‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
      rw [h0, zero_pow two_ne_zero] at hsq
      rw [alphaG_omp] at hpos_rhs
      linarith only [hsq, hpos_rhs]
    have hprod : ‖projectedAtom A Q i‖⁻¹ * ‖projectedAtom A Q i‖ ^ 2 = ‖projectedAtom A Q i‖ := by
      rw [sq, ← mul_assoc, inv_mul_cancel₀ hnorm_pos.ne', one_mul]
    rw [hprod]
    exact (Real.sqrt_le_iff.mpr ⟨hnorm_pos.le, by rwa [alphaG_omp]⟩)

/-- Cross-correlation bound `|⟪c̃_i, ã_j⟫_ℝ| ≤ μ_g` for all `j ≠ i` when `(Q.card : ℝ) * μ < 1`. -/
theorem abs_inner_oxxAtom_projectedAtom_le_muG {m n : Type*} [Fintype m] {A : Matrix m n ℝ}
    (hA : IsUnitNormDictionary A) (alg : OxxAlg) {Q : Finset n}
    (hg : (Q.card : ℝ) * A.mutualCoherence < 1) {i j : n} (hij : j ≠ i) :
    |⟪oxxAtom alg A Q i, projectedAtom A Q j⟫_ℝ| ≤ muG alg A.mutualCoherence Q.card := by
  set μ := A.mutualCoherence
  set g := Q.card
  have hμ0 : 0 ≤ μ := A.mutualCoherence_nonneg
  have h1g : 0 < 1 - (g : ℝ) * μ := by linarith
  have hdenom : 0 < 1 - ((g : ℝ) - 1) * μ := by nlinarith
  have homp_id : (μ / (1 - (g : ℝ) * μ)) *
      (((μ + 1) * (1 - (g : ℝ) * μ)) / (1 - ((g : ℝ) - 1) * μ)) =
      (μ * (μ + 1)) / (1 - ((g : ℝ) - 1) * μ) := by
    simp only [div_eq_mul_inv]
    calc
      (μ * (1 - (g : ℝ) * μ)⁻¹) * (((μ + 1) * (1 - (g : ℝ) * μ)) * (1 - ((g : ℝ) - 1) * μ)⁻¹)
        = ((1 - (g : ℝ) * μ) * (1 - (g : ℝ) * μ)⁻¹) *
            ((μ * (μ + 1)) * (1 - ((g : ℝ) - 1) * μ)⁻¹) := by ring
      _ = (μ * (μ + 1)) * (1 - ((g : ℝ) - 1) * μ)⁻¹ := by
          rw [mul_inv_cancel₀ h1g.ne', one_mul]
  rw [muG_def]
  refine le_min ?_ ?_
  · calc
      |⟪oxxAtom alg A Q i, projectedAtom A Q j⟫_ℝ|
        ≤ ‖oxxAtom alg A Q i‖ * ‖projectedAtom A Q j‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 * 1 := mul_le_mul (norm_oxxAtom_le_one alg hA Q i) (norm_projectedAtom_le_one hA Q j)
          (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · by_cases hi : i ∈ Q
    · rw [oxxAtom_eq_zero_of_mem alg A hi, inner_zero_left, abs_zero]
      have ha : 0 < alphaG alg μ g := alphaG_pos alg hμ0 hg
      positivity
    · have cross_le := abs_inner_projectedAtom_le hA hg hij
      cases alg
      · rw [oxxAtom_omp, alphaG_omp, homp_id]
        exact cross_le
      · rw [oxxAtom_ols, normalizedProjectedAtom_def, inner_smul_left, RCLike.conj_to_real,
          abs_mul, abs_inv, abs_norm]
        have hsq := norm_projectedAtom_sq_ge hA hg hi
        have ha_omp_pos : 0 < ((μ + 1) * (1 - (g : ℝ) * μ)) / (1 - ((g : ℝ) - 1) * μ) := by
          positivity
        have hnorm_ge : Real.sqrt (((μ + 1) * (1 - (g : ℝ) * μ)) / (1 - ((g : ℝ) - 1) * μ)) ≤
            ‖projectedAtom A Q i‖ :=
          Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hsq⟩
        have hsqrt_pos : 0 <
            Real.sqrt (((μ + 1) * (1 - (g : ℝ) * μ)) / (1 - ((g : ℝ) - 1) * μ)) :=
          Real.sqrt_pos.mpr ha_omp_pos
        calc
          ‖projectedAtom A Q i‖⁻¹ * |⟪projectedAtom A Q i, projectedAtom A Q j⟫_ℝ|
            = |⟪projectedAtom A Q i, projectedAtom A Q j⟫_ℝ| / ‖projectedAtom A Q i‖ :=
              inv_mul_eq_div _ _
          _ ≤ ((μ * (μ + 1)) / (1 - ((g : ℝ) - 1) * μ)) /
                Real.sqrt (((μ + 1) * (1 - (g : ℝ) * μ)) / (1 - ((g : ℝ) - 1) * μ)) :=
              div_le_div₀ (by positivity) cross_le hsqrt_pos hnorm_ge
          _ = (μ / (1 - (g : ℝ) * μ)) * alphaG .ols μ g := by
              rw [alphaG_ols, alphaG_omp, div_eq_iff hsqrt_pos.ne', mul_assoc,
                Real.mul_self_sqrt ha_omp_pos.le, homp_id]

/-- Bundled self-correlation (`≥ α_g > 0`) and cross-correlation (`≤ μ_g`) bounds for `Oxx`. -/
theorem oxxAtom_projectedAtom_bounds {m n : Type*} [Fintype m] {A : Matrix m n ℝ}
    (hA : IsUnitNormDictionary A) (alg : OxxAlg) {Q : Finset n}
    (hg : (Q.card : ℝ) * A.mutualCoherence < 1) :
    0 < alphaG alg A.mutualCoherence Q.card ∧
      (∀ i : n, i ∉ Q →
        alphaG alg A.mutualCoherence Q.card ≤ ⟪oxxAtom alg A Q i, projectedAtom A Q i⟫_ℝ) ∧
      (∀ i j : n, j ≠ i →
        |⟪oxxAtom alg A Q i, projectedAtom A Q j⟫_ℝ| ≤ muG alg A.mutualCoherence Q.card) :=
  ⟨alphaG_pos alg A.mutualCoherence_nonneg hg,
   fun _ hi ↦ inner_oxxAtom_projectedAtom_ge_alphaG hA alg hg hi,
   fun _ _ hij ↦ abs_inner_oxxAtom_projectedAtom_le_muG hA alg hg hij⟩

end ParameterProperties

end Papers.arxiv_1401_7533
