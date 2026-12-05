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

public import Papers.arxiv_1401_7533.Defs

/-!
# OMP and OLS Greedy Selection Rules, Projected-Atom Equivalence, Traces, and Parameters

Formalizes the greedy selection rules of Orthogonal Matching Pursuit (OMP) and Orthogonal Least
Squares (OLS), proves their unified reformulation in terms of projected dictionary atoms, defines
multi-step execution traces and exact `k`-step support recovery, and introduces the projected
correlation and horizon-1 decay parameters `α_g`, `μ_g`, `γ_k`, and `horizonDecayFactor`.

## Main declarations

- `Papers.arxiv_1401_7533.IsOMPStep`, `Papers.arxiv_1401_7533.IsOLSStep`,
  `Papers.arxiv_1401_7533.IsOxxStep`: one-step greedy atom selection rules for OMP, OLS, and
  their unified `Oxx` abstraction.
- `Papers.arxiv_1401_7533.residual_insert_eq`, `Papers.arxiv_1401_7533.norm_residual_insert_sq`,
  `Papers.arxiv_1401_7533.isOxxStep_iff_oxxAtom`: one-step orthogonal residual update,
  Pythagorean norm reduction, and unified projected-atom maximization characterization.
- `Papers.arxiv_1401_7533.IsOxxTrace`, `Papers.arxiv_1401_7533.exists_isOxxTrace`,
  `Papers.arxiv_1401_7533.OxxRecoversSupport`,
  `Papers.arxiv_1401_7533.oxxRecoversSupport_of_step`:
  multi-step greedy traces, unconditional existence, and `k`-step exact support recovery.
- `Papers.arxiv_1401_7533.alphaG`, `Papers.arxiv_1401_7533.muG`,
  `Papers.arxiv_1401_7533.gammaK`, `Papers.arxiv_1401_7533.horizonDecayFactor`: projected
  correlation bounds and horizon-1 decay factors.

## Source correspondence

Corresponds to `arXiv:1401.7533` (revised 2015-10-08;
`muvsdecay_final.tex`):
- `alg:Oxx` (lines 504–524) and `sec:Oxx` / `eq:atomselection2` (lines 1547–1599): `IsOMPStep`,
  `IsOLSStep`, `IsOxxStep`, `isOxxStep_iff_oxxAtom`, `IsOxxTrace`, `OxxRecoversSupport`.
- `eq:defgamma` (lines 1494–1501), `eq:alphadef`–`eq:mudef` (lines 1685–1695), and `eq:cond2`
  (line 755): `alphaG`, `muG`, `gammaK`, `horizonDecayFactor`.
-/

public section

namespace Papers.arxiv_1401_7533

open scoped InnerProductSpace

/-! ### Section 1: OMP and OLS Selection Rules, Unified Equivalence, and Multi-Step Traces -/

section SelectionAndTraces

variable {m n : Type*} [Fintype m]

/-- One-step Orthogonal Matching Pursuit selection criterion: `j ∉ Q` maximizes
`|⟪a_i, r^Q⟫_ℝ|` over all unselected indices `i ∉ Q`. -/
def IsOMPStep (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (Q : Finset n) (j : n) : Prop :=
  j ∉ Q ∧ ∀ i : n, i ∉ Q →
    |⟪A.colEuclidean i, residual A Q y⟫_ℝ| ≤ |⟪A.colEuclidean j, residual A Q y⟫_ℝ|

theorem isOMPStep_def (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (Q : Finset n) (j : n) :
    IsOMPStep A y Q j =
      (j ∉ Q ∧ ∀ i : n, i ∉ Q →
        |⟪A.colEuclidean i, residual A Q y⟫_ℝ| ≤ |⟪A.colEuclidean j, residual A Q y⟫_ℝ|) := by rfl

/-- One-step Orthogonal Least Squares selection criterion: `j ∉ Q` minimizes the updated residual
norm `‖r^{Q ∪ {i}}‖` over all unselected indices `i ∉ Q`. -/
def IsOLSStep [DecidableEq n] (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (Q : Finset n) (j : n) :
    Prop :=
  j ∉ Q ∧ ∀ i : n, i ∉ Q → ‖residual A (insert j Q) y‖ ≤ ‖residual A (insert i Q) y‖

theorem isOLSStep_def [DecidableEq n] (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (Q : Finset n)
    (j : n) :
    IsOLSStep A y Q j =
      (j ∉ Q ∧ ∀ i : n, i ∉ Q → ‖residual A (insert j Q) y‖ ≤ ‖residual A (insert i Q) y‖) := by
  rfl

/-- Unified one-step greedy selection predicate `IsOxxStep` dispatching to `IsOMPStep` or
`IsOLSStep`. -/
def IsOxxStep [DecidableEq n] (alg : OxxAlg) (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (Q : Finset n) (j : n) : Prop :=
  match alg with
  | .omp => IsOMPStep A y Q j
  | .ols => IsOLSStep A y Q j

theorem isOxxStep_def [DecidableEq n] (alg : OxxAlg) (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (Q : Finset n) (j : n) :
    IsOxxStep alg A y Q j =
      match alg with
      | .omp => IsOMPStep A y Q j
      | .ols => IsOLSStep A y Q j := by rfl

@[simp]
theorem isOxxStep_omp [DecidableEq n] (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (Q : Finset n)
    (j : n) : IsOxxStep .omp A y Q j ↔ IsOMPStep A y Q j := by rfl

@[simp]
theorem isOxxStep_ols [DecidableEq n] (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (Q : Finset n)
    (j : n) : IsOxxStep .ols A y Q j ↔ IsOLSStep A y Q j := by rfl

/-- Self-adjointness and idempotence of `P_Q^⊥` yield `⟪ã_i, r^Q⟫_ℝ = ⟪a_i, r^Q⟫_ℝ`. -/
theorem inner_projectedAtom_residual (A : Matrix m n ℝ) (Q : Finset n) (y : EuclideanSpace ℝ m)
    (i : n) :
    ⟪projectedAtom A Q i, residual A Q y⟫_ℝ = ⟪A.colEuclidean i, residual A Q y⟫_ℝ := by
  rw [projectedAtom_def, residual_def, orthProjCompl_def]
  set K := (colSpan A Q)ᗮ
  have horth : A.colEuclidean i - K.starProjection (A.colEuclidean i) ∈ Kᗮ :=
    Submodule.sub_starProjection_mem_orthogonal _
  have hmem : K.starProjection y ∈ K := Submodule.starProjection_apply_mem K y
  have hzero : ⟪K.starProjection y, A.colEuclidean i - K.starProjection (A.colEuclidean i)⟫_ℝ = 0 :=
    (K.mem_orthogonal _).mp horth _ hmem
  rw [inner_sub_right, sub_eq_zero] at hzero
  calc
    ⟪K.starProjection (A.colEuclidean i), K.starProjection y⟫_ℝ
      = ⟪K.starProjection y, K.starProjection (A.colEuclidean i)⟫_ℝ := real_inner_comm _ _
    _ = ⟪K.starProjection y, A.colEuclidean i⟫_ℝ := hzero.symm
    _ = ⟪A.colEuclidean i, K.starProjection y⟫_ℝ := real_inner_comm _ _

private lemma colSpan_insert_eq_sup_span_projectedAtom [DecidableEq n] (A : Matrix m n ℝ)
    (Q : Finset n) (i : n) :
    colSpan A (insert i Q) = colSpan A Q ⊔ Submodule.span ℝ {projectedAtom A Q i} := by
  have hdecomp : A.colEuclidean i =
      (colSpan A Q).starProjection (A.colEuclidean i) + projectedAtom A Q i := by
    rw [projectedAtom_def, orthProjCompl_def, Submodule.starProjection_orthogonal]
    simp
  have hins : colSpan A (insert i Q) = colSpan A Q ⊔ Submodule.span ℝ {A.colEuclidean i} := by
    simp [colSpan_def, Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert, sup_comm]
  rw [hins]
  apply le_antisymm
  · refine sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
    rw [hdecomp]
    exact add_mem (Submodule.mem_sup_left (Submodule.starProjection_apply_mem _ _))
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  · refine sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
    have hai : A.colEuclidean i - (colSpan A Q).starProjection (A.colEuclidean i) =
        projectedAtom A Q i := by
      rw [projectedAtom_def, orthProjCompl_def, Submodule.starProjection_orthogonal]
      rfl
    rw [← hai]
    exact sub_mem (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
      (Submodule.mem_sup_left (Submodule.starProjection_apply_mem _ _))

/-- One-step orthogonal residual update formula:
`r^{Q ∪ {i}} = r^Q - ⟪b̃_i, r^Q⟫_ℝ • b̃_i`. -/
theorem residual_insert_eq [DecidableEq n] (A : Matrix m n ℝ) (Q : Finset n)
    (y : EuclideanSpace ℝ m) (i : n) :
    residual A (insert i Q) y =
      residual A Q y -
        (⟪normalizedProjectedAtom A Q i, residual A Q y⟫_ℝ) • normalizedProjectedAtom A Q i := by
  set b := normalizedProjectedAtom A Q i with hb_eq
  set r := residual A Q y with hr_eq
  by_cases ha : projectedAtom A Q i = 0
  · have hspan : colSpan A (insert i Q) = colSpan A Q := by
      rw [colSpan_insert_eq_sup_span_projectedAtom, ha, Submodule.span_zero_singleton, sup_bot_eq]
    have hb0 : b = 0 := by simp [b, ha]
    rw [residual_def, orthProjCompl_def, hspan, hb0, smul_zero, sub_zero, ← orthProjCompl_def,
      ← residual_def, ← hr_eq]
  · have hb_norm : ‖b‖ = 1 := norm_normalizedProjectedAtom_of_ne_zero ha
    have hb_orth : b ∈ (colSpan A Q)ᗮ := by
      rw [hb_eq, normalizedProjectedAtom_def]
      exact Submodule.smul_mem _ _ (projectedAtom_mem_orthogonal A Q i)
    have hspan_b : Submodule.span ℝ {projectedAtom A Q i} = Submodule.span ℝ {b} := by
      apply le_antisymm
      · refine (Submodule.span_singleton_le_iff_mem _ _).mpr ?_
        have h1 : projectedAtom A Q i = ‖projectedAtom A Q i‖ • b := by
          simp [b, normalizedProjectedAtom_def, smul_smul,
            mul_inv_cancel₀ (norm_ne_zero_iff.mpr ha)]
        rw [h1]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self b)
      · rw [hb_eq, normalizedProjectedAtom_def]
        exact (Submodule.span_singleton_le_iff_mem _ _).mpr
          (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    have hcol : colSpan A (insert i Q) = colSpan A Q ⊔ Submodule.span ℝ {b} := by
      rw [colSpan_insert_eq_sup_span_projectedAtom, hspan_b]
    let pQ := (colSpan A Q).starProjection y
    have hy_decomp : y = pQ + r := by
      simp [pQ, r, residual_def, orthProjCompl_def, Submodule.starProjection_orthogonal]
    set u := r - (⟪b, r⟫_ℝ) • b
    have hu_orth_Q : u ∈ (colSpan A Q)ᗮ := by
      have hr_orth : r ∈ (colSpan A Q)ᗮ := by
        rw [hr_eq, residual_def, orthProjCompl_def]
        exact Submodule.starProjection_apply_mem _ _
      exact sub_mem hr_orth (Submodule.smul_mem _ _ hb_orth)
    have hu_orth_b : ⟪b, u⟫_ℝ = 0 := by
      calc
        ⟪b, u⟫_ℝ = ⟪b, r⟫_ℝ - ⟪b, r⟫_ℝ * ⟪b, b⟫_ℝ := by
          simp [u, inner_sub_right, inner_smul_right]
        _ = ⟪b, r⟫_ℝ - ⟪b, r⟫_ℝ * 1 := by
          rw [real_inner_self_eq_norm_sq, hb_norm, one_pow]
        _ = 0 := by ring
    have hu_mem : u ∈ (colSpan A (insert i Q))ᗮ := by
      rw [hcol, Submodule.mem_orthogonal]
      intro z hz
      obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := Submodule.mem_sup.mp hz
      rw [Submodule.mem_span_singleton] at hz₂
      rcases hz₂ with ⟨c, rfl⟩
      rw [inner_add_left, inner_smul_left, (Submodule.mem_orthogonal _ _).mp hu_orth_Q z₁ hz₁,
        hu_orth_b]
      simp
    have hw_mem : y - u ∈ colSpan A (insert i Q) := by
      have hyu : y - u = pQ + (⟪b, r⟫_ℝ) • b := by
        rw [hy_decomp]
        simp [u, sub_eq_add_neg, add_assoc]
      rw [hyu, hcol]
      exact add_mem (Submodule.mem_sup_left (Submodule.starProjection_apply_mem _ _))
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self b)))
    calc
      residual A (insert i Q) y
        = (colSpan A (insert i Q))ᗮ.starProjection ((y - u) + u) := by
          simp [residual_def, orthProjCompl_def]
      _ = (colSpan A (insert i Q))ᗮ.starProjection (y - u) +
            (colSpan A (insert i Q))ᗮ.starProjection u := map_add _ _ _
      _ = 0 + u := by
          have hzero : (colSpan A (insert i Q))ᗮ.starProjection (y - u) = 0 := by
            rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
            exact hw_mem
          rw [hzero, Submodule.starProjection_eq_self_iff.mpr hu_mem]
      _ = u := zero_add u

/-- Pythagorean residual decrease identity for OLS:
`‖r^{Q ∪ {i}}‖ ^ 2 = ‖r^Q‖ ^ 2 - |⟪b̃_i, r^Q⟫_ℝ| ^ 2`. -/
theorem norm_residual_insert_sq [DecidableEq n] (A : Matrix m n ℝ) (Q : Finset n)
    (y : EuclideanSpace ℝ m) (i : n) :
    ‖residual A (insert i Q) y‖ ^ 2 =
      ‖residual A Q y‖ ^ 2 - |⟪normalizedProjectedAtom A Q i, residual A Q y⟫_ℝ| ^ 2 := by
  by_cases ha : projectedAtom A Q i = 0
  · rw [residual_insert_eq, normalizedProjectedAtom_of_eq_zero ha]
    simp
  · set b := normalizedProjectedAtom A Q i
    set r := residual A Q y
    have hb_norm : ‖b‖ = 1 := norm_normalizedProjectedAtom_of_ne_zero ha
    rw [residual_insert_eq]
    calc
      ‖r - (⟪b, r⟫_ℝ) • b‖ ^ 2
        = ⟪r - (⟪b, r⟫_ℝ) • b, r - (⟪b, r⟫_ℝ) • b⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
      _ = ⟪r, r⟫_ℝ - 2 * ⟪b, r⟫_ℝ ^ 2 + ⟪b, r⟫_ℝ ^ 2 * ⟪b, b⟫_ℝ := by
          simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
            RCLike.conj_to_real]
          rw [real_inner_comm r b]
          ring
      _ = ‖r‖ ^ 2 - |⟪b, r⟫_ℝ| ^ 2 := by
          rw [real_inner_self_eq_norm_sq r, real_inner_self_eq_norm_sq b, hb_norm, sq_abs]
          ring

/-- Unified projected-correlation characterization of `IsOxxStep`: both OMP and OLS select an
unselected index `j ∉ Q` maximizing `|⟪oxxAtom alg A Q i, residual A Q y⟫_ℝ|`. -/
theorem isOxxStep_iff_oxxAtom [DecidableEq n] (alg : OxxAlg) (A : Matrix m n ℝ)
    (y : EuclideanSpace ℝ m) (Q : Finset n) (j : n) :
    IsOxxStep alg A y Q j ↔
      j ∉ Q ∧ ∀ i : n, i ∉ Q →
        |⟪oxxAtom alg A Q i, residual A Q y⟫_ℝ| ≤ |⟪oxxAtom alg A Q j, residual A Q y⟫_ℝ| := by
  cases alg
  · simp [isOxxStep_def, isOMPStep_def, inner_projectedAtom_residual]
  · simp only [isOxxStep_def, isOLSStep_def, oxxAtom_ols]
    refine and_congr_right fun _ ↦ forall_congr' fun i ↦ imp_congr_right fun _ ↦ ?_
    have h1 := norm_residual_insert_sq A Q y j
    have h2 := norm_residual_insert_sq A Q y i
    have hnorm_j : 0 ≤ ‖residual A (insert j Q) y‖ := norm_nonneg _
    have hnorm_i : 0 ≤ ‖residual A (insert i Q) y‖ := norm_nonneg _
    have habs_j : 0 ≤ |⟪normalizedProjectedAtom A Q j, residual A Q y⟫_ℝ| := abs_nonneg _
    have habs_i : 0 ≤ |⟪normalizedProjectedAtom A Q i, residual A Q y⟫_ℝ| := abs_nonneg _
    constructor
    · intro hle
      have hsq : ‖residual A (insert j Q) y‖ ^ 2 ≤ ‖residual A (insert i Q) y‖ ^ 2 :=
        pow_le_pow_left₀ hnorm_j hle 2
      nlinarith
    · intro hle
      have hsq : |⟪normalizedProjectedAtom A Q i, residual A Q y⟫_ℝ| ^ 2 ≤
          |⟪normalizedProjectedAtom A Q j, residual A Q y⟫_ℝ| ^ 2 :=
        pow_le_pow_left₀ habs_i hle 2
      have hres_sq : ‖residual A (insert j Q) y‖ ^ 2 ≤ ‖residual A (insert i Q) y‖ ^ 2 := by
        linarith
      nlinarith

/-- Whenever `Q` does not exhaust `n`, at least one valid `IsOxxStep` exists. -/
theorem exists_isOxxStep [Fintype n] [DecidableEq n] (alg : OxxAlg) (A : Matrix m n ℝ)
    (y : EuclideanSpace ℝ m) {Q : Finset n} (hcard : Q.card < Fintype.card n) :
    ∃ j : n, IsOxxStep alg A y Q j := by
  have hne : Qᶜ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have h1 : Q.card = Fintype.card n := by
      have hc := congr_arg Finset.card hemp
      rw [Finset.card_compl, Finset.card_empty] at hc
      have hle : Q.card ≤ Fintype.card n := Finset.card_le_univ Q
      omega
    omega
  obtain ⟨j, hj, hmax⟩ := Qᶜ.exists_max_image (fun i ↦ |⟪oxxAtom alg A Q i, residual A Q y⟫_ℝ|) hne
  exact ⟨j, (isOxxStep_iff_oxxAtom alg A y Q j).mpr
    ⟨Finset.mem_compl.mp hj, fun i hi ↦ hmax i (Finset.mem_compl.mpr hi)⟩⟩

/-- An `N`-step execution trace `s : ℕ → Finset n` of `Oxx` starting from `s 0 = ∅`. -/
def IsOxxTrace [DecidableEq n] (alg : OxxAlg) (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (N : ℕ) (s : ℕ → Finset n) : Prop :=
  s 0 = ∅ ∧ ∀ t < N, ∃ j : n, IsOxxStep alg A y (s t) j ∧ s (t + 1) = insert j (s t)

theorem isOxxTrace_def [DecidableEq n] (alg : OxxAlg) (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (N : ℕ) (s : ℕ → Finset n) :
    IsOxxTrace alg A y N s =
      (s 0 = ∅ ∧ ∀ t < N, ∃ j : n, IsOxxStep alg A y (s t) j ∧ s (t + 1) = insert j (s t)) := by
  rfl

theorem IsOxxTrace.notMem_of_isOxxStep [DecidableEq n] {alg : OxxAlg} {A : Matrix m n ℝ}
    {y : EuclideanSpace ℝ m} {Q : Finset n} {j : n} (h : IsOxxStep alg A y Q j) : j ∉ Q :=
  ((isOxxStep_iff_oxxAtom alg A y Q j).mp h).1

theorem IsOxxTrace.card_eq [DecidableEq n] {alg : OxxAlg} {A : Matrix m n ℝ}
    {y : EuclideanSpace ℝ m} {N : ℕ} {s : ℕ → Finset n} (hs : IsOxxTrace alg A y N s)
    {t : ℕ} (ht : t ≤ N) : (s t).card = t := by
  induction t with
  | zero => simp [hs.1]
  | succ t ih =>
    obtain ⟨j, hj, hstep⟩ := hs.2 t (Nat.lt_of_succ_le ht)
    rw [hstep, Finset.card_insert_of_notMem (IsOxxTrace.notMem_of_isOxxStep hj),
      ih (Nat.le_of_succ_le ht)]

theorem IsOxxTrace.subset_of_le [DecidableEq n] {alg : OxxAlg} {A : Matrix m n ℝ}
    {y : EuclideanSpace ℝ m} {N : ℕ} {s : ℕ → Finset n} (hs : IsOxxTrace alg A y N s)
    {t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂) (h2N : t₂ ≤ N) : s t₁ ⊆ s t₂ := by
  induction h12 with
  | refl => exact Finset.Subset.refl _
  | @step b _ ih =>
    obtain ⟨j, -, hstep⟩ := hs.2 b (Nat.lt_of_succ_le h2N)
    exact (ih (Nat.le_of_succ_le h2N)).trans (hstep ▸ Finset.subset_insert j (s b))

theorem IsOxxTrace.mono_len [DecidableEq n] {alg : OxxAlg} {A : Matrix m n ℝ}
    {y : EuclideanSpace ℝ m} {N₁ N₂ : ℕ} {s : ℕ → Finset n} (h12 : N₁ ≤ N₂)
    (hs : IsOxxTrace alg A y N₂ s) : IsOxxTrace alg A y N₁ s :=
  ⟨hs.1, fun t ht ↦ hs.2 t (lt_of_lt_of_le ht h12)⟩

/-- Every `N ≤ Fintype.card n` admits at least one valid `N`-step `Oxx` execution trace. -/
theorem exists_isOxxTrace [Fintype n] [DecidableEq n] (alg : OxxAlg) (A : Matrix m n ℝ)
    (y : EuclideanSpace ℝ m) {N : ℕ} (hN : N ≤ Fintype.card n) :
    ∃ s : ℕ → Finset n, IsOxxTrace alg A y N s := by
  let nextSet : ℕ → Finset n → Finset n := fun _ Q ↦
    if h : Q.card < Fintype.card n then
      insert (Classical.choose (exists_isOxxStep alg A y h)) Q
    else Q
  let s : ℕ → Finset n := fun t ↦ Nat.rec ∅ nextSet t
  have hs_card : ∀ t ≤ N, (s t).card = t := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      have hcard_t : (s t).card = t := ih (Nat.le_of_succ_le ht)
      have hlt_card : (s t).card < Fintype.card n := by omega
      change (nextSet t (s t)).card = t + 1
      simp only [nextSet, hlt_card, ↓reduceDIte]
      have hj := Classical.choose_spec (exists_isOxxStep alg A y hlt_card)
      rw [Finset.card_insert_of_notMem (IsOxxTrace.notMem_of_isOxxStep hj), hcard_t]
  refine ⟨s, rfl, fun t ht ↦ ?_⟩
  have hcard_t : (s t).card = t := hs_card t ht.le
  have hlt_card : (s t).card < Fintype.card n := by omega
  refine ⟨Classical.choose (exists_isOxxStep alg A y hlt_card),
    Classical.choose_spec (exists_isOxxStep alg A y hlt_card), ?_⟩
  change nextSet t (s t) = _
  simp only [nextSet, hlt_card, ↓reduceDIte]

/-- Exact `k`-step support recovery by `Oxx`: at least one `k`-step trace exists and every `k`-step
trace starting from `∅` stays inside `Qstar` and outputs `s Qstar.card = Qstar`. -/
def OxxRecoversSupport [DecidableEq n] (alg : OxxAlg) (A : Matrix m n ℝ)
    (y : EuclideanSpace ℝ m) (Qstar : Finset n) : Prop :=
  (∃ s : ℕ → Finset n, IsOxxTrace alg A y Qstar.card s) ∧
    ∀ s : ℕ → Finset n, IsOxxTrace alg A y Qstar.card s →
      (∀ t ≤ Qstar.card, s t ⊆ Qstar) ∧ s Qstar.card = Qstar

theorem oxxRecoversSupport_def [DecidableEq n] (alg : OxxAlg) (A : Matrix m n ℝ)
    (y : EuclideanSpace ℝ m) (Qstar : Finset n) :
    OxxRecoversSupport alg A y Qstar =
      ((∃ s : ℕ → Finset n, IsOxxTrace alg A y Qstar.card s) ∧
        ∀ s : ℕ → Finset n, IsOxxTrace alg A y Qstar.card s →
          (∀ t ≤ Qstar.card, s t ⊆ Qstar) ∧ s Qstar.card = Qstar) := by rfl

/-- Since `Qstar.card ≤ Fintype.card n` guarantees trace existence and trace monotonicity implies
intermediate containment, `OxxRecoversSupport` is equivalent to `s Qstar.card = Qstar` for all
valid `Qstar.card`-step traces `s`. -/
theorem oxxRecoversSupport_iff_forall_trace [Finite n] [DecidableEq n] (alg : OxxAlg)
    (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (Qstar : Finset n) :
    OxxRecoversSupport alg A y Qstar ↔
      ∀ s : ℕ → Finset n, IsOxxTrace alg A y Qstar.card s → s Qstar.card = Qstar := by
  let _ := Fintype.ofFinite n
  constructor
  · exact fun h s hs ↦ (h.2 s hs).2
  · intro h
    refine ⟨exists_isOxxTrace alg A y (Finset.card_le_univ Qstar), fun s hs ↦ ?_⟩
    have hfinal : s Qstar.card = Qstar := h s hs
    exact ⟨fun t ht ↦ hfinal ▸ hs.subset_of_le ht le_rfl, hfinal⟩

/-- Inductive criterion for `OxxRecoversSupport`: if every valid one-step update from any proper
subset `Q ⊂ Qstar` picks an element in `Qstar \ Q`, then `OxxRecoversSupport alg A y Qstar`
holds. -/
theorem oxxRecoversSupport_of_step [Finite n] [DecidableEq n] {alg : OxxAlg} {A : Matrix m n ℝ}
    {y : EuclideanSpace ℝ m} {Qstar : Finset n}
    (hstep : ∀ Q : Finset n, Q ⊂ Qstar → ∀ j : n, IsOxxStep alg A y Q j → j ∈ Qstar \ Q) :
    OxxRecoversSupport alg A y Qstar := by
  rw [oxxRecoversSupport_iff_forall_trace]
  intro s hs
  have hsub : ∀ t ≤ Qstar.card, s t ⊆ Qstar := by
    intro t ht
    induction t with
    | zero => simp [hs.1]
    | succ t ih =>
      have ht_lt : t < Qstar.card := Nat.lt_of_succ_le ht
      have hst_sub : s t ⊆ Qstar := ih (Nat.le_of_succ_le ht)
      have hssub : s t ⊂ Qstar := Finset.ssubset_iff_subset_ne.mpr ⟨hst_sub, fun heq ↦ by
        have hc := hs.card_eq (Nat.le_of_succ_le ht)
        rw [heq] at hc
        omega⟩
      obtain ⟨j, hj, hnext⟩ := hs.2 t ht_lt
      have hj_mem : j ∈ Qstar := (Finset.mem_sdiff.mp (hstep (s t) hssub j hj)).1
      rw [hnext]
      exact Finset.insert_subset_iff.mpr ⟨hj_mem, hst_sub⟩
  exact Finset.eq_of_subset_of_card_le (hsub Qstar.card le_rfl)
    (hs.card_eq le_rfl).ge

end SelectionAndTraces

/-! ### Section 2: Projected-Correlation Parameters `α_g`, `μ_g`, `γ_k`, and Decay Factor -/

section Parameters

/-- Lower bound `α_g` on self-correlation `⟪c̃_i, ã_i⟫_ℝ` after `g` steps under mutual coherence
`μ`. -/
noncomputable def alphaG (alg : OxxAlg) (μ : ℝ) (g : ℕ) : ℝ :=
  match alg with
  | .omp => ((μ + 1) * (1 - (g : ℝ) * μ)) / (1 - ((g : ℝ) - 1) * μ)
  | .ols => Real.sqrt (((μ + 1) * (1 - (g : ℝ) * μ)) / (1 - ((g : ℝ) - 1) * μ))

theorem alphaG_def (alg : OxxAlg) (μ : ℝ) (g : ℕ) :
    alphaG alg μ g =
      match alg with
      | .omp => ((μ + 1) * (1 - (g : ℝ) * μ)) / (1 - ((g : ℝ) - 1) * μ)
      | .ols => Real.sqrt (((μ + 1) * (1 - (g : ℝ) * μ)) / (1 - ((g : ℝ) - 1) * μ)) := by rfl

@[simp]
theorem alphaG_omp (μ : ℝ) (g : ℕ) :
    alphaG .omp μ g = ((μ + 1) * (1 - (g : ℝ) * μ)) / (1 - ((g : ℝ) - 1) * μ) := by rfl

@[simp]
theorem alphaG_ols (μ : ℝ) (g : ℕ) :
    alphaG .ols μ g = Real.sqrt (alphaG .omp μ g) := by rfl

@[simp]
theorem alphaG_zero (alg : OxxAlg) {μ : ℝ} (hμ : 0 ≤ μ) : alphaG alg μ 0 = 1 := by
  have h1 : (μ + 1 : ℝ) ≠ 0 := by linarith
  have homp : alphaG .omp μ 0 = 1 := by
    rw [alphaG_omp]
    push_cast
    have hd : 1 - (0 - 1) * μ = μ + 1 := by ring
    have hn : (μ + 1) * (1 - 0 * μ) = μ + 1 := by ring
    rw [hn, hd, div_self h1]
  cases alg
  · exact homp
  · rw [alphaG_ols, homp, Real.sqrt_one]

/-- Upper bound `μ_g = min 1 ((μ / (1 - g μ)) * α_g)` on cross-correlation `|⟪c̃_i, ã_j⟫_ℝ|`
(`j ≠ i`) after `g` steps. -/
noncomputable def muG (alg : OxxAlg) (μ : ℝ) (g : ℕ) : ℝ :=
  min 1 ((μ / (1 - (g : ℝ) * μ)) * alphaG alg μ g)

theorem muG_def (alg : OxxAlg) (μ : ℝ) (g : ℕ) :
    muG alg μ g = min 1 ((μ / (1 - (g : ℝ) * μ)) * alphaG alg μ g) := by rfl

@[simp]
theorem muG_zero (alg : OxxAlg) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) : muG alg μ 0 = μ := by
  simp [muG, alphaG_zero alg hμ0, hμ1]

/-- Noise-amplification constant `γ_k` for noisy `k`-step recovery under OMP and OLS. -/
noncomputable def gammaK (alg : OxxAlg) (μ : ℝ) (k : ℕ) : ℝ :=
  match alg with
  | .omp => (1 - ((k : ℝ) - 2) * μ) / ((μ + 1) * (1 - (k : ℝ) * μ))
  | .ols =>
      Real.sqrt ((1 - ((k : ℝ) - 2) * μ) / (μ + 1)) *
        (Real.sqrt (1 - ((k : ℝ) - 1) * μ) / (1 - (k : ℝ) * μ))

theorem gammaK_def (alg : OxxAlg) (μ : ℝ) (k : ℕ) :
    gammaK alg μ k =
      match alg with
      | .omp => (1 - ((k : ℝ) - 2) * μ) / ((μ + 1) * (1 - (k : ℝ) * μ))
      | .ols =>
          Real.sqrt ((1 - ((k : ℝ) - 2) * μ) / (μ + 1)) *
            (Real.sqrt (1 - ((k : ℝ) - 1) * μ) / (1 - (k : ℝ) * μ)) := by rfl

/-- Horizon-1 decay factor `(2 * μ * (k - i)) / (1 - i * μ)` for 1-based position `i`. -/
noncomputable def horizonDecayFactor (μ : ℝ) (k i : ℕ) : ℝ :=
  (2 * μ * ((k : ℝ) - (i : ℝ))) / (1 - (i : ℝ) * μ)

theorem horizonDecayFactor_def (μ : ℝ) (k i : ℕ) :
    horizonDecayFactor μ k i = (2 * μ * ((k : ℝ) - (i : ℝ))) / (1 - (i : ℝ) * μ) := by rfl

@[simp]
theorem horizonDecayFactor_self (μ : ℝ) (k : ℕ) : horizonDecayFactor μ k k = 0 := by
  simp [horizonDecayFactor]

end Parameters

end Papers.arxiv_1401_7533
