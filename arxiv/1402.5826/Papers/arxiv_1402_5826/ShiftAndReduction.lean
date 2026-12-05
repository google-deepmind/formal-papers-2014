module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Popescu, "Depth and Stanley Depth of
   the Canonical Form of a factor of monomial ideals", arXiv:1402.5826,
   https://arxiv.org/abs/1402.5826. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1402_5826.CanonicalForm

/-!
# Threshold Shift, Gap Reduction, and Shift-Invariance Master Induction

Threshold shift (`shiftIdealAt`), inverse gap reduction (`reduceGapIdealAt`), and the
shift-invariance master induction principles for transferring properties from the canonical form
`canonicalFormFactorAt` / `canonicalFormFactor` back to arbitrary pairs `(I, J)` of monomial ideals:

1. **Threshold shift**: `shiftExponentAt` and `shiftIdealAt` with their monomial, antichain,
   upper-set membership (`mem_monomialUpperSet_shiftIdealAt_iff_reduceGap`), and binary
   intersection (`shiftIdealAt_inf`) properties.
2. **Gap reduction**: `reduceGapExponentAt` and `reduceGapIdealAt` inverting `shiftIdealAt` across
   a missing exponent `r ≥ 1` (`shiftIdealAt_reduceGapIdealAt`), preserving inclusion
   (`reduceGapIdealAt_le_of_le`), and commuting with `canonicalFormFactorAt`
   (`canonicalFormFactorAt_reduceGapIdealAt`).
3. **Master shift-invariance induction**: `eq_canonicalFormFactorAt_of_shiftIdealAt_invariant` and
   `eq_canonicalFormFactor_of_shiftIdealAt_invariant`.

## Main declarations

- `Papers.arxiv_1402_5826.shiftExponentAt`, `Papers.arxiv_1402_5826.shiftIdealAt`,
  `Papers.arxiv_1402_5826.minimalMonomialExponents_shiftIdealAt`,
  `Papers.arxiv_1402_5826.mem_monomialUpperSet_shiftIdealAt_iff_reduceGap`,
  `Papers.arxiv_1402_5826.shiftIdealAt_inf`: threshold shift and upper-set / intersection API.
- `Papers.arxiv_1402_5826.reduceGapExponentAt`, `Papers.arxiv_1402_5826.reduceGapIdealAt`,
  `Papers.arxiv_1402_5826.shiftIdealAt_reduceGapIdealAt`,
  `Papers.arxiv_1402_5826.reduceGapIdealAt_le_of_le`,
  `Papers.arxiv_1402_5826.canonicalFormFactorAt_reduceGapIdealAt`: gap reduction and
  canonical-form commutation.
- `Papers.arxiv_1402_5826.eq_canonicalFormFactorAt_of_shiftIdealAt_invariant`,
  `Papers.arxiv_1402_5826.eq_canonicalFormFactor_of_shiftIdealAt_invariant`: master
  shift-invariance induction principles.

## Source correspondence

Cites `main.tex` (`arXiv:1402.5826`):

- Lemma 1 (lines 227–230): `Papers.arxiv_1402_5826.shiftIdealAt`,
  `Papers.arxiv_1402_5826.reduceGapIdealAt`,
  `Papers.arxiv_1402_5826.shiftIdealAt_reduceGapIdealAt`,
  `Papers.arxiv_1402_5826.eq_canonicalFormFactorAt_of_shiftIdealAt_invariant`,
  `Papers.arxiv_1402_5826.eq_canonicalFormFactor_of_shiftIdealAt_invariant`.
-/

@[expose] public section

namespace Papers.arxiv_1402_5826

open MvPolynomial

/-! ### 1. Threshold shift, gap reduction, and master shift-invariance induction -/

section ShiftAndMasterInduction

/-- Threshold shift on exponent vectors at variable `x` and threshold `r`:
increments `α x` by `1` whenever `r ≤ α x`, and leaves `α x` unchanged when `α x < r`. -/
noncomputable def shiftExponentAt {σ : Type*} (x : σ) (r : ℕ) (α : σ →₀ ℕ) : σ →₀ ℕ :=
  α.update x (if r ≤ α x then α x + 1 else α x)

/-- Definitional unfolding of `Papers.arxiv_1402_5826.shiftExponentAt`. -/
lemma shiftExponentAt_def {σ : Type*} (x : σ) (r : ℕ) (α : σ →₀ ℕ) :
    shiftExponentAt x r α = α.update x (if r ≤ α x then α x + 1 else α x) := rfl

@[simp, grind =]
lemma shiftExponentAt_apply_same {σ : Type*} (x : σ) (r : ℕ) (α : σ →₀ ℕ) :
    shiftExponentAt x r α x = if r ≤ α x then α x + 1 else α x := by
  classical
  rw [shiftExponentAt_def, Finsupp.update_apply, ite_eq_left rfl]

@[simp, grind =]
lemma shiftExponentAt_apply_ne {σ : Type*} {x y : σ} (r : ℕ) (α : σ →₀ ℕ) (hyx : y ≠ x) :
    shiftExponentAt x r α y = α y := by
  classical
  rw [shiftExponentAt_def, Finsupp.update_apply, ite_eq_right hyx]

lemma shiftExponentAt_zero {σ : Type*} (x : σ) (α : σ →₀ ℕ) :
    shiftExponentAt x 0 α = α.update x (α x + 1) := by
  classical
  ext y
  by_cases hyx : y = x
  · subst hyx
    rw [shiftExponentAt_apply_same, Finsupp.update_apply, ite_eq_left rfl]
    simp
  · rw [shiftExponentAt_apply_ne _ _ hyx, Finsupp.update_apply, ite_eq_right hyx]

lemma shiftExponentAt_le_iff {σ : Type*} (x : σ) (r : ℕ) (α β : σ →₀ ℕ) :
    shiftExponentAt x r α ≤ shiftExponentAt x r β ↔ α ≤ β := by
  refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
  · by_cases hyx : y = x
    · subst hyx
      have hx := h y
      simp only [shiftExponentAt_apply_same] at hx
      split_ifs at hx <;> omega
    · have hy := h y
      rwa [shiftExponentAt_apply_ne r α hyx, shiftExponentAt_apply_ne r β hyx] at hy
  · by_cases hyx : y = x
    · subst hyx
      simp only [shiftExponentAt_apply_same]
      have hy := h y
      split_ifs <;> omega
    · rw [shiftExponentAt_apply_ne r α hyx, shiftExponentAt_apply_ne r β hyx]
      exact h y

lemma shiftExponentAt_injective {σ : Type*} (x : σ) (r : ℕ) :
    Function.Injective (shiftExponentAt x r) :=
  fun _ _ heq ↦
    le_antisymm ((shiftExponentAt_le_iff x r _ _).mp heq.le)
      ((shiftExponentAt_le_iff x r _ _).mp heq.ge)

/-- Threshold shift of a monomial ideal `I` at variable `x` and threshold `r`:
replaces each minimal generator `monomial α 1` by `monomial (shiftExponentAt x r α) 1`. -/
noncomputable def shiftIdealAt (K : Type*) {σ : Type*} [CommSemiring K]
    (x : σ) (r : ℕ) (I : Ideal (MvPolynomial σ K)) : Ideal (MvPolynomial σ K) :=
  Ideal.span ((fun α : σ →₀ ℕ ↦ MvPolynomial.monomial (shiftExponentAt x r α) (1 : K)) ''
    MvPolynomial.minimalMonomialExponents I)

/-- Definitional unfolding of `Papers.arxiv_1402_5826.shiftIdealAt`. -/
lemma shiftIdealAt_def (K : Type*) {σ : Type*} [CommSemiring K]
    (x : σ) (r : ℕ) (I : Ideal (MvPolynomial σ K)) :
    shiftIdealAt K x r I =
      Ideal.span ((fun α : σ →₀ ℕ ↦ MvPolynomial.monomial (shiftExponentAt x r α) (1 : K)) ''
        MvPolynomial.minimalMonomialExponents I) := rfl

private noncomputable def unshiftCoord (r k : ℕ) : ℕ :=
  if r + 1 ≤ k then k - 1 else k

private lemma shiftCoord_le_iff_unshiftCoord (r a k : ℕ) (ha : a ≠ r) :
    (if r ≤ a then a + 1 else a) ≤ k ↔ a ≤ unshiftCoord r k := by
  simp only [unshiftCoord]
  split_ifs <;> omega

/-- Inverse gap-reduction exponent map at variable `x` and threshold `r`:
decrements `α x` by `1` whenever `r + 1 ≤ α x`, and leaves `α x` unchanged otherwise. -/
noncomputable def reduceGapExponentAt {σ : Type*} (x : σ) (r : ℕ) (α : σ →₀ ℕ) : σ →₀ ℕ :=
  α.update x (if r + 1 ≤ α x then α x - 1 else α x)

/-- Definitional unfolding of `Papers.arxiv_1402_5826.reduceGapExponentAt`. -/
lemma reduceGapExponentAt_def {σ : Type*} (x : σ) (r : ℕ) (α : σ →₀ ℕ) :
    reduceGapExponentAt x r α = α.update x (if r + 1 ≤ α x then α x - 1 else α x) := rfl

@[simp, grind =]
lemma reduceGapExponentAt_apply_same {σ : Type*} (x : σ) (r : ℕ) (α : σ →₀ ℕ) :
    reduceGapExponentAt x r α x = if r + 1 ≤ α x then α x - 1 else α x := by
  classical
  rw [reduceGapExponentAt_def, Finsupp.update_apply, ite_eq_left rfl]

@[simp, grind =]
lemma reduceGapExponentAt_apply_ne {σ : Type*} {x y : σ} (r : ℕ) (α : σ →₀ ℕ) (hyx : y ≠ x) :
    reduceGapExponentAt x r α y = α y := by
  classical
  rw [reduceGapExponentAt_def, Finsupp.update_apply, ite_eq_right hyx]

lemma reduceGapExponentAt_shiftExponentAt {σ : Type*} (x : σ) (r : ℕ) (α : σ →₀ ℕ) :
    reduceGapExponentAt x r (shiftExponentAt x r α) = α := by
  ext y
  by_cases hyx : y = x
  · subst hyx
    rw [reduceGapExponentAt_apply_same, shiftExponentAt_apply_same]
    split_ifs <;> omega
  · rw [reduceGapExponentAt_apply_ne _ _ hyx, shiftExponentAt_apply_ne _ _ hyx]

lemma shiftExponentAt_reduceGapExponentAt_of_ne {σ : Type*} (x : σ) (r : ℕ) {α : σ →₀ ℕ}
    (hne : α x ≠ r) :
    shiftExponentAt x r (reduceGapExponentAt x r α) = α := by
  ext y
  by_cases hyx : y = x
  · subst hyx
    rw [shiftExponentAt_apply_same, reduceGapExponentAt_apply_same]
    split_ifs <;> omega
  · rw [shiftExponentAt_apply_ne _ _ hyx, reduceGapExponentAt_apply_ne _ _ hyx]

lemma shiftExponentAt_le_iff_le_reduceGapExponentAt {σ : Type*} (x : σ) (r : ℕ) {α β : σ →₀ ℕ}
    (hne : α x ≠ r) :
    shiftExponentAt x r α ≤ β ↔ α ≤ reduceGapExponentAt x r β := by
  refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
  · by_cases hyx : y = x
    · subst hyx
      have hx := h y
      rw [shiftExponentAt_apply_same] at hx
      rw [reduceGapExponentAt_apply_same]
      exact (shiftCoord_le_iff_unshiftCoord r (α y) (β y) hne).mp hx
    · have hy := h y
      rw [shiftExponentAt_apply_ne r α hyx] at hy
      rw [reduceGapExponentAt_apply_ne r β hyx]
      exact hy
  · by_cases hyx : y = x
    · subst hyx
      have hx := h y
      rw [reduceGapExponentAt_apply_same] at hx
      rw [shiftExponentAt_apply_same]
      exact (shiftCoord_le_iff_unshiftCoord r (α y) (β y) hne).mpr hx
    · have hy := h y
      rw [reduceGapExponentAt_apply_ne r β hyx] at hy
      rw [shiftExponentAt_apply_ne r α hyx]
      exact hy

/-- Gap-reduction of a monomial ideal `I` at variable `x` and threshold `r`:
replaces each minimal exponent `α` with `reduceGapExponentAt x r α`. -/
noncomputable def reduceGapIdealAt (K : Type*) {σ : Type*} [CommSemiring K]
    (x : σ) (r : ℕ) (I : Ideal (MvPolynomial σ K)) : Ideal (MvPolynomial σ K) :=
  Ideal.span ((fun α : σ →₀ ℕ ↦ MvPolynomial.monomial (reduceGapExponentAt x r α) (1 : K)) ''
    MvPolynomial.minimalMonomialExponents I)

/-- Definitional unfolding of `Papers.arxiv_1402_5826.reduceGapIdealAt`. -/
lemma reduceGapIdealAt_def (K : Type*) {σ : Type*} [CommSemiring K]
    (x : σ) (r : ℕ) (I : Ideal (MvPolynomial σ K)) :
    reduceGapIdealAt K x r I =
      Ideal.span ((fun α : σ →₀ ℕ ↦ MvPolynomial.monomial (reduceGapExponentAt x r α) (1 : K)) ''
        MvPolynomial.minimalMonomialExponents I) := rfl

section ShiftProperties

variable {K σ : Type*} [CommSemiring K]

theorem isMonomialIdeal_shiftIdealAt (x : σ) (r : ℕ) (I : Ideal (MvPolynomial σ K)) :
    MvPolynomial.IsMonomialIdeal (shiftIdealAt K x r I) := by
  rw [shiftIdealAt_def, ← Set.image_image (g := fun β ↦ MvPolynomial.monomial β (1 : K))]
  exact MvPolynomial.isMonomialIdeal_span_monomial_image _

@[simp]
theorem shiftIdealAt_bot (x : σ) (r : ℕ) :
    shiftIdealAt K x r (⊥ : Ideal (MvPolynomial σ K)) = ⊥ := by
  by_cases hnt : Nontrivial K
  · have hbot : MvPolynomial.minimalMonomialExponents (⊥ : Ideal (MvPolynomial σ K)) = ∅ := by
      ext α; simp [MvPolynomial.mem_minimalMonomialExponents_iff]
    rw [shiftIdealAt_def, hbot, Set.image_empty, Ideal.span_empty]
  · have : Subsingleton K := not_nontrivial_iff_subsingleton.mp hnt
    exact Subsingleton.elim _ _

section Nontrivial

variable [Nontrivial K]

theorem minimalMonomialExponents_shiftIdealAt (x : σ) (r : ℕ) (I : Ideal (MvPolynomial σ K)) :
    MvPolynomial.minimalMonomialExponents (shiftIdealAt K x r I) =
      (shiftExponentAt x r) '' MvPolynomial.minimalMonomialExponents I := by
  symm
  refine (isMonomialIdeal_shiftIdealAt x r I).eq_minimalMonomialExponents_iff.mpr ⟨?_, ?_⟩
  · rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩ hne hle
    exact MvPolynomial.isAntichain_minimalMonomialExponents I hα hβ
      (fun h ↦ hne (congrArg (shiftExponentAt x r) h))
      ((shiftExponentAt_le_iff x r α β).mp hle)
  · rw [shiftIdealAt_def, Set.image_image]

/-- Upper-set membership criterion for `shiftIdealAt K x r I`. -/
theorem mem_monomialUpperSet_shiftIdealAt_iff (x : σ) (r : ℕ)
    (I : Ideal (MvPolynomial σ K)) (β : σ →₀ ℕ) :
    β ∈ MvPolynomial.monomialUpperSet (shiftIdealAt K x r I) ↔
      ∃ α ∈ MvPolynomial.minimalMonomialExponents I, shiftExponentAt x r α ≤ β := by
  have hspan : shiftIdealAt K x r I =
      Ideal.span ((fun γ ↦ MvPolynomial.monomial γ (1 : K)) ''
        ((shiftExponentAt x r) '' MvPolynomial.minimalMonomialExponents I)) := by
    rw [shiftIdealAt_def, Set.image_image]
  rw [MvPolynomial.mem_monomialUpperSet_iff, hspan,
    MvPolynomial.mem_ideal_span_monomial_image]
  constructor
  · intro h
    classical
    obtain ⟨γ, ⟨α, hα, rfl⟩, hle⟩ :=
      h β (MvPolynomial.mem_support_iff.mpr (by rw [MvPolynomial.coeff_monomial]; simp))
    exact ⟨α, hα, hle⟩
  · rintro ⟨α, hα, hle⟩ m hm
    have hm' : m ∈ ({β} : Finset (σ →₀ ℕ)) := MvPolynomial.support_monomial_subset hm
    rw [Finset.mem_singleton.mp hm']
    exact ⟨shiftExponentAt x r α, ⟨α, hα, rfl⟩, hle⟩

/-- Upper-set membership for `shiftIdealAt K x r I` reduces to `reduceGapExponentAt` when `r`
does not enter in `I` (for `r ≥ 1`). -/
theorem mem_monomialUpperSet_shiftIdealAt_iff_reduceGap {x : σ} {r : ℕ} (_hr : 1 ≤ r)
    {I : Ideal (MvPolynomial σ K)} (_hI : MvPolynomial.IsMonomialIdeal I)
    (hnot : ∀ α ∈ MvPolynomial.minimalMonomialExponents I, α x ≠ r) (β : σ →₀ ℕ) :
    β ∈ MvPolynomial.monomialUpperSet (shiftIdealAt K x r I) ↔
      reduceGapExponentAt x r β ∈ MvPolynomial.monomialUpperSet I := by
  rw [mem_monomialUpperSet_shiftIdealAt_iff]
  constructor
  · rintro ⟨α, hα, hle⟩
    exact (MvPolynomial.mem_monomialUpperSet_iff).mpr <|
      MvPolynomial.monomial_one_mem_of_le
        ((shiftExponentAt_le_iff_le_reduceGapExponentAt x r (hnot α hα)).mp hle)
        (MvPolynomial.minimalMonomialExponents_subset_monomialUpperSet I hα)
  · intro hmem
    obtain ⟨α, hα, hle⟩ := MvPolynomial.exists_minimalMonomialExponents_le hmem
    exact ⟨α, hα, (shiftExponentAt_le_iff_le_reduceGapExponentAt x r (hnot α hα)).mpr hle⟩

/-- `shiftIdealAt` commutes with binary intersection of monomial ideals when `r` does not enter
in `I` or `J`. -/
theorem shiftIdealAt_inf {x : σ} {r : ℕ} (hr : 1 ≤ r)
    {I J : Ideal (MvPolynomial σ K)}
    (hI : MvPolynomial.IsMonomialIdeal I) (hJ : MvPolynomial.IsMonomialIdeal J)
    (hnotI : ∀ α ∈ MvPolynomial.minimalMonomialExponents I, α x ≠ r)
    (hnotJ : ∀ α ∈ MvPolynomial.minimalMonomialExponents J, α x ≠ r) :
    shiftIdealAt K x r (I ⊓ J) = shiftIdealAt K x r I ⊓ shiftIdealAt K x r J := by
  have hnotInf : ∀ α ∈ MvPolynomial.minimalMonomialExponents (I ⊓ J), α x ≠ r := by
    intro α hα heq
    have hα_mem := MvPolynomial.minimalMonomialExponents_subset_monomialUpperSet (I ⊓ J) hα
    rw [MvPolynomial.monomialUpperSet_inf] at hα_mem
    obtain ⟨hαI, hαJ⟩ := UpperSet.mem_sup_iff.mp hα_mem
    obtain ⟨βI, hβI, hβI_le⟩ := MvPolynomial.exists_minimalMonomialExponents_le hαI
    obtain ⟨βJ, hβJ, hβJ_le⟩ := MvPolynomial.exists_minimalMonomialExponents_le hαJ
    have hsup_mem : βI ⊔ βJ ∈ MvPolynomial.monomialUpperSet (I ⊓ J) := by
      rw [MvPolynomial.monomialUpperSet_inf]
      exact UpperSet.mem_sup_iff.mpr
        ⟨(MvPolynomial.monomialUpperSet I).upper le_sup_left
            (MvPolynomial.minimalMonomialExponents_subset_monomialUpperSet I hβI),
          (MvPolynomial.monomialUpperSet J).upper le_sup_right
            (MvPolynomial.minimalMonomialExponents_subset_monomialUpperSet J hβJ)⟩
    have h_eq := hα.eq_of_le hsup_mem (sup_le hβI_le hβJ_le)
    have hx_eq : α x = max (βI x) (βJ x) := by rw [← h_eq]; rfl
    rcases le_total (βI x) (βJ x) with h | h
    · rw [max_eq_right h] at hx_eq
      exact hnotJ βJ hβJ (hx_eq.symm.trans heq)
    · rw [max_eq_left h] at hx_eq
      exact hnotI βI hβI (hx_eq.symm.trans heq)
  refine ((isMonomialIdeal_shiftIdealAt x r (I ⊓ J)).ext_iff
    ((isMonomialIdeal_shiftIdealAt x r I).inf (isMonomialIdeal_shiftIdealAt x r J))).mpr
    fun β ↦ ?_
  rw [← MvPolynomial.mem_monomialUpperSet_iff, ← MvPolynomial.mem_monomialUpperSet_iff,
    MvPolynomial.monomialUpperSet_inf, UpperSet.mem_sup_iff,
    mem_monomialUpperSet_shiftIdealAt_iff_reduceGap hr (hI.inf hJ) hnotInf,
    mem_monomialUpperSet_shiftIdealAt_iff_reduceGap hr hI hnotI,
    mem_monomialUpperSet_shiftIdealAt_iff_reduceGap hr hJ hnotJ,
    MvPolynomial.monomialUpperSet_inf, UpperSet.mem_sup_iff]

omit [Nontrivial K] in
theorem isMonomialIdeal_reduceGapIdealAt (x : σ) (r : ℕ) (I : Ideal (MvPolynomial σ K)) :
    MvPolynomial.IsMonomialIdeal (reduceGapIdealAt K x r I) := by
  rw [reduceGapIdealAt_def, ← Set.image_image (g := fun β ↦ MvPolynomial.monomial β (1 : K))]
  exact MvPolynomial.isMonomialIdeal_span_monomial_image _

lemma reduceGapExponentAt_le_iff_of_ne {x : σ} {r : ℕ} {α β : σ →₀ ℕ}
    (hα : α x ≠ r) (hβ : β x ≠ r) :
    reduceGapExponentAt x r α ≤ reduceGapExponentAt x r β ↔ α ≤ β := by
  refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
  · by_cases hyx : y = x
    · subst hyx
      have hx := h y
      simp only [reduceGapExponentAt_apply_same] at hx
      split_ifs at hx <;> omega
    · have hy := h y
      rwa [reduceGapExponentAt_apply_ne r α hyx, reduceGapExponentAt_apply_ne r β hyx] at hy
  · by_cases hyx : y = x
    · subst hyx
      simp only [reduceGapExponentAt_apply_same]
      have hx := h y
      split_ifs <;> omega
    · rw [reduceGapExponentAt_apply_ne r α hyx, reduceGapExponentAt_apply_ne r β hyx]
      exact h y

theorem minimalMonomialExponents_reduceGapIdealAt {x : σ} {r : ℕ} {I : Ideal (MvPolynomial σ K)}
    (hnot : ∀ α ∈ MvPolynomial.minimalMonomialExponents I, α x ≠ r) :
    MvPolynomial.minimalMonomialExponents (reduceGapIdealAt K x r I) =
      (reduceGapExponentAt x r) '' MvPolynomial.minimalMonomialExponents I := by
  symm
  refine (isMonomialIdeal_reduceGapIdealAt x r I).eq_minimalMonomialExponents_iff.mpr ⟨?_, ?_⟩
  · rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩ hne hle
    exact MvPolynomial.isAntichain_minimalMonomialExponents I hα hβ
      (fun h ↦ hne (congrArg (reduceGapExponentAt x r) h))
      ((reduceGapExponentAt_le_iff_of_ne (hnot α hα) (hnot β hβ)).mp hle)
  · rw [reduceGapIdealAt_def, Set.image_image]

/-- When `r` does not enter in `I`, `shiftIdealAt K x r (reduceGapIdealAt K x r I) = I`. -/
theorem shiftIdealAt_reduceGapIdealAt {x : σ} {r : ℕ} {I : Ideal (MvPolynomial σ K)}
    (hI : MvPolynomial.IsMonomialIdeal I)
    (hnot : ∀ α ∈ MvPolynomial.minimalMonomialExponents I, α x ≠ r) :
    shiftIdealAt K x r (reduceGapIdealAt K x r I) = I := by
  rw [shiftIdealAt_def, minimalMonomialExponents_reduceGapIdealAt hnot, Set.image_image]
  conv_rhs => rw [hI.eq_span_minimalMonomialExponents]
  congr 1
  refine Set.image_congr fun α hα ↦ ?_
  rw [shiftExponentAt_reduceGapExponentAt_of_ne x r (hnot α hα)]

omit [Nontrivial K] in
/-- Gap reduction of `(I, J)` at `(x, r)` preserves ideal inclusion `I ≤ J`. -/
theorem reduceGapIdealAt_le_of_le {x : σ} {r : ℕ} {I J : Ideal (MvPolynomial σ K)}
    (hnotI : ∀ α ∈ MvPolynomial.minimalMonomialExponents I, α x ≠ r)
    (hnotJ : ∀ α ∈ MvPolynomial.minimalMonomialExponents J, α x ≠ r) (hIJ : I ≤ J) :
    reduceGapIdealAt K x r I ≤ reduceGapIdealAt K x r J := by
  rw [reduceGapIdealAt_def, Ideal.span_le]
  rintro _ ⟨α, hαI, rfl⟩
  have hαJ_up : α ∈ MvPolynomial.monomialUpperSet J :=
    hIJ (MvPolynomial.minimalMonomialExponents_subset_monomialUpperSet I hαI)
  obtain ⟨β, hβJ, hβα⟩ := MvPolynomial.exists_minimalMonomialExponents_le hαJ_up
  have hle : reduceGapExponentAt x r β ≤ reduceGapExponentAt x r α :=
    (reduceGapExponentAt_le_iff_of_ne (hnotJ β hβJ) (hnotI α hαI)).mpr hβα
  exact MvPolynomial.monomial_one_mem_of_le hle (Ideal.subset_span ⟨β, hβJ, rfl⟩)

private lemma minimalMonomialFinset_union_reduceGap [Finite σ] {x : σ} {r : ℕ}
    {I J : Ideal (MvPolynomial σ K)}
    (hnotI : ∀ α ∈ MvPolynomial.minimalMonomialExponents I, α x ≠ r)
    (hnotJ : ∀ α ∈ MvPolynomial.minimalMonomialExponents J, α x ≠ r)
    [DecidableEq (σ →₀ ℕ)] :
    MvPolynomial.minimalMonomialFinset (reduceGapIdealAt K x r I) ∪
        MvPolynomial.minimalMonomialFinset (reduceGapIdealAt K x r J) =
      (MvPolynomial.minimalMonomialFinset I ∪ MvPolynomial.minimalMonomialFinset J).image
        (reduceGapExponentAt x r) := by
  ext γ
  simp only [Finset.mem_union, Finset.mem_image, MvPolynomial.mem_minimalMonomialFinset_iff]
  rw [minimalMonomialExponents_reduceGapIdealAt hnotI,
    minimalMonomialExponents_reduceGapIdealAt hnotJ]
  simp only [Set.mem_image]
  constructor
  · rintro (⟨α, hα, rfl⟩ | ⟨α, hα, rfl⟩)
    · exact ⟨α, Or.inl hα, rfl⟩
    · exact ⟨α, Or.inr hα, rfl⟩
  · rintro ⟨α, hα | hα, rfl⟩
    · exact Or.inl ⟨α, hα, rfl⟩
    · exact Or.inr ⟨α, hα, rfl⟩

/-- Canonical form commutes with gap reduction: when `r ≥ 1` does not enter in `I` or `J`,
`canonicalFormFactorAt K x (reduceGapIdealAt K x r I) (reduceGapIdealAt K x r J) =
canonicalFormFactorAt K x I J`. -/
theorem canonicalFormFactorAt_reduceGapIdealAt [Finite σ] {x : σ} {r : ℕ} (_hr : 1 ≤ r)
    {I J : Ideal (MvPolynomial σ K)}
    (hnotI : ∀ α ∈ MvPolynomial.minimalMonomialExponents I, α x ≠ r)
    (hnotJ : ∀ α ∈ MvPolynomial.minimalMonomialExponents J, α x ≠ r) :
    canonicalFormFactorAt K x (reduceGapIdealAt K x r I) (reduceGapIdealAt K x r J) =
      canonicalFormFactorAt K x I J := by
  classical
  let B := MvPolynomial.minimalMonomialFinset I ∪ MvPolynomial.minimalMonomialFinset J
  let I' := reduceGapIdealAt K x r I
  let J' := reduceGapIdealAt K x r J
  let B' := MvPolynomial.minimalMonomialFinset I' ∪ MvPolynomial.minimalMonomialFinset J'
  have hB' : B' = B.image (reduceGapExponentAt x r) :=
    minimalMonomialFinset_union_reduceGap hnotI hnotJ
  have hnotB : ∀ α ∈ B, α x ≠ r := by
    intro α hα
    rcases Finset.mem_union.mp hα with h | h
    · exact hnotI α ((MvPolynomial.mem_minimalMonomialFinset_iff).mp h)
    · exact hnotJ α ((MvPolynomial.mem_minimalMonomialFinset_iff).mp h)
  have hcomp_eq : ∀ α ∈ B, compressExponentAt x B' (reduceGapExponentAt x r α) =
      compressExponentAt x B α := by
    intro α hαB
    ext y
    by_cases hyx : y = x
    · subst hyx
      rw [compressExponentAt_apply_same, compressExponentAt_apply_same]
      by_cases hα0 : α y = 0
      · have h0' : reduceGapExponentAt y r α y = 0 := by
          rw [reduceGapExponentAt_apply_same, hα0]; split_ifs <;> omega
        rw [hα0, h0', compressCoord_zero, compressCoord_zero]
      · have hα1 : 1 ≤ α y := Nat.one_le_iff_ne_zero.mpr hα0
        have hα1' : 1 ≤ reduceGapExponentAt y r α y := by
          rw [reduceGapExponentAt_apply_same]
          split_ifs with hlt
          · omega
          · exact hα1
        rw [compressCoord_of_pos _ hα1', compressCoord_of_pos _ hα1]
        have hbij :
            ((enteringExponentFinsetAt y B).filter (fun t ↦ 1 ≤ t ∧ t ≤ α y)).image
              (fun t ↦ if r + 1 ≤ t then t - 1 else t) =
            (enteringExponentFinsetAt y B').filter
              (fun t ↦ 1 ≤ t ∧ t ≤ reduceGapExponentAt y r α y) := by
          ext u
          simp only [Finset.mem_image, Finset.mem_filter, mem_enteringExponentFinsetAt,
            hB', Finset.mem_image]
          constructor
          · rintro ⟨t, ⟨⟨ht1, β, hβB, rfl⟩, _, htα⟩, rfl⟩
            have hne_β : β y ≠ r := hnotB β hβB
            have hne_α : α y ≠ r := hnotB α hαB
            have hβ_pos : 1 ≤ if r + 1 ≤ β y then β y - 1 else β y := by split_ifs <;> omega
            refine ⟨⟨hβ_pos, reduceGapExponentAt y r β, ⟨β, hβB, rfl⟩,
              reduceGapExponentAt_apply_same y r β⟩, hβ_pos, ?_⟩
            · rw [reduceGapExponentAt_apply_same]; split_ifs <;> omega
          · rintro ⟨⟨_, _, ⟨β, hβB, rfl⟩, hβu⟩, hu1, huα⟩
            have hne_β : β y ≠ r := hnotB β hβB
            have hne_α : α y ≠ r := hnotB α hαB
            rw [reduceGapExponentAt_apply_same] at hβu huα
            refine ⟨β y, ⟨⟨?_, β, hβB, rfl⟩, ?_, ?_⟩, ?_⟩
            · split_ifs at hβu <;> omega
            · split_ifs at hβu <;> omega
            · split_ifs at hβu huα <;> omega
            · exact hβu
        rw [← hbij, Finset.card_image_of_injOn]
        intro a ha b hb heq
        simp only [Finset.mem_coe, Finset.mem_filter, mem_enteringExponentFinsetAt] at ha hb
        obtain ⟨α₁, hα₁, rfl⟩ := ha.1.2
        obtain ⟨α₂, hα₂, rfl⟩ := hb.1.2
        have ha_ne : α₁ y ≠ r := hnotB α₁ hα₁
        have hb_ne : α₂ y ≠ r := hnotB α₂ hα₂
        change (if r + 1 ≤ α₁ y then α₁ y - 1 else α₁ y) =
            (if r + 1 ≤ α₂ y then α₂ y - 1 else α₂ y) at heq
        split_ifs at heq <;> omega
    · rw [compressExponentAt_apply_ne _ _ hyx, compressExponentAt_apply_ne _ _ hyx,
        reduceGapExponentAt_apply_ne _ _ hyx]
  rw [canonicalFormFactorAt_def, canonicalFormFactorAt_def]
  dsimp only
  rw [minimalMonomialExponents_reduceGapIdealAt hnotI,
    minimalMonomialExponents_reduceGapIdealAt hnotJ,
    Set.image_image, Set.image_image, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · congr 1
    refine Set.image_congr fun α hαI ↦ ?_
    rw [hcomp_eq α
      (Finset.mem_union_left _ ((MvPolynomial.mem_minimalMonomialFinset_iff).mpr hαI))]
  · congr 1
    refine Set.image_congr fun α hαJ ↦ ?_
    rw [hcomp_eq α
      (Finset.mem_union_right _ ((MvPolynomial.mem_minimalMonomialFinset_iff).mpr hαJ))]

private noncomputable def factorGapMeasure [Finite σ]
    (x : σ) (I J : Ideal (MvPolynomial σ K)) : ℕ := by
  classical
  let B := MvPolynomial.minimalMonomialFinset I ∪ MvPolynomial.minimalMonomialFinset J
  exact ∑ α ∈ B, α x

private lemma factorGapMeasure_reduceGapIdealAt_lt
    [Finite σ] {x : σ} {r : ℕ} (_hr : 1 ≤ r) {I J : Ideal (MvPolynomial σ K)}
    (hnotI : ∀ α ∈ MvPolynomial.minimalMonomialExponents I, α x ≠ r)
    (hnotJ : ∀ α ∈ MvPolynomial.minimalMonomialExponents J, α x ≠ r)
    (hgt : ∃ α ∈ MvPolynomial.minimalMonomialExponents I ∪
        MvPolynomial.minimalMonomialExponents J, r + 1 ≤ α x) :
    factorGapMeasure x (reduceGapIdealAt K x r I) (reduceGapIdealAt K x r J) <
      factorGapMeasure x I J := by
  classical
  let B := MvPolynomial.minimalMonomialFinset I ∪ MvPolynomial.minimalMonomialFinset J
  let I' := reduceGapIdealAt K x r I
  let J' := reduceGapIdealAt K x r J
  let B' := MvPolynomial.minimalMonomialFinset I' ∪ MvPolynomial.minimalMonomialFinset J'
  have hB' : B' = B.image (reduceGapExponentAt x r) :=
    minimalMonomialFinset_union_reduceGap hnotI hnotJ
  have hnotB : ∀ α ∈ B, α x ≠ r := by
    intro α hα
    rcases Finset.mem_union.mp hα with h | h
    · exact hnotI α ((MvPolynomial.mem_minimalMonomialFinset_iff).mp h)
    · exact hnotJ α ((MvPolynomial.mem_minimalMonomialFinset_iff).mp h)
  have hinj : Set.InjOn (reduceGapExponentAt x r) (B : Set (σ →₀ ℕ)) := by
    intro α hα β hβ heq
    have heq' : shiftExponentAt x r (reduceGapExponentAt x r α) =
        shiftExponentAt x r (reduceGapExponentAt x r β) := congrArg (shiftExponentAt x r) heq
    rwa [shiftExponentAt_reduceGapExponentAt_of_ne x r (hnotB α hα),
      shiftExponentAt_reduceGapExponentAt_of_ne x r (hnotB β hβ)] at heq'
  change ∑ γ ∈ B', γ x < ∑ α ∈ B, α x
  rw [hB', Finset.sum_image (fun α hα β hβ heq ↦ hinj hα hβ heq)]
  obtain ⟨α₀, hα₀, hα₀_gt⟩ := hgt
  have hα₀B : α₀ ∈ B := by
    rcases hα₀ with h | h
    · exact Finset.mem_union_left _ ((MvPolynomial.mem_minimalMonomialFinset_iff).mpr h)
    · exact Finset.mem_union_right _ ((MvPolynomial.mem_minimalMonomialFinset_iff).mpr h)
  refine Finset.sum_lt_sum (fun α _ ↦ ?_) ⟨α₀, hα₀B, ?_⟩
  · rw [reduceGapExponentAt_apply_same]; split_ifs <;> omega
  · rw [reduceGapExponentAt_apply_same, ite_eq_left hα₀_gt]; omega

omit [Nontrivial K] in
private lemma exists_gap_of_not_isCanonicalFormFactorAt {x : σ}
    {I J : Ideal (MvPolynomial σ K)} [Finite σ]
    (hnot_can : ¬ IsCanonicalFormFactorAt x I J) :
    ∃ r : ℕ, 1 ≤ r ∧
      (∀ α ∈ MvPolynomial.minimalMonomialExponents I, α x ≠ r) ∧
      (∀ α ∈ MvPolynomial.minimalMonomialExponents J, α x ≠ r) ∧
      (∃ α ∈ MvPolynomial.minimalMonomialExponents I ∪
        MvPolynomial.minimalMonomialExponents J, r + 1 ≤ α x) := by
  classical
  let B := MvPolynomial.minimalMonomialFinset I ∪ MvPolynomial.minimalMonomialFinset J
  let S := (enteringExponentFinsetAt x B).filter (1 ≤ ·)
  have hne : S ≠ Finset.Icc 1 S.card := by
    intro heq
    apply hnot_can
    refine ⟨S.card, List.Ico.pairwise_lt _ _, fun r hr ↦ (List.Ico.mem.mp hr).1, fun r hr ↦ ?_⟩
    rw [List.Ico.mem]
    have hmem : r ∈ S ↔ r ∈ Finset.Icc 1 S.card := by
      conv_lhs => rw [heq]
    simp only [S, Finset.mem_filter, mem_enteringExponentFinsetAt, B, Finset.mem_union,
      MvPolynomial.mem_minimalMonomialFinset_iff, Finset.mem_Icc] at hmem
    refine ⟨fun ⟨hr1, hr_lt⟩ ↦ ?_, fun ⟨α, hα, hαx⟩ ↦ ?_⟩
    · obtain ⟨⟨_, α, hα, hαx⟩, _⟩ := hmem.mpr ⟨hr1, Nat.lt_succ_iff.mp hr_lt⟩
      exact ⟨α, hα, hαx⟩
    · exact (hmem.mp ⟨⟨hr, α, hα, hαx⟩, hr⟩).imp_right Nat.lt_succ_of_le
  have hnot_sub : ¬ Finset.Icc 1 S.card ⊆ S := fun hsub ↦
    hne (Finset.eq_of_subset_of_card_le hsub (by rw [Nat.card_Icc, Nat.add_sub_cancel])).symm
  obtain ⟨r, hrIcc, hrNotS⟩ := Finset.not_subset.mp hnot_sub
  rw [Finset.mem_Icc] at hrIcc
  have hnotI : ∀ α ∈ MvPolynomial.minimalMonomialExponents I, α x ≠ r := by
    intro α hα hαx
    apply hrNotS
    rw [Finset.mem_filter, mem_enteringExponentFinsetAt]
    exact ⟨⟨hrIcc.1, α, Finset.mem_union_left _
      ((MvPolynomial.mem_minimalMonomialFinset_iff).mpr hα), hαx⟩, hrIcc.1⟩
  have hnotJ : ∀ α ∈ MvPolynomial.minimalMonomialExponents J, α x ≠ r := by
    intro α hα hαx
    apply hrNotS
    rw [Finset.mem_filter, mem_enteringExponentFinsetAt]
    exact ⟨⟨hrIcc.1, α, Finset.mem_union_right _
      ((MvPolynomial.mem_minimalMonomialFinset_iff).mpr hα), hαx⟩, hrIcc.1⟩
  have hgt : ∃ α ∈ MvPolynomial.minimalMonomialExponents I ∪
      MvPolynomial.minimalMonomialExponents J, r + 1 ≤ α x := by
    by_contra hnone
    push Not at hnone
    have hsub : S ⊆ (Finset.Icc 1 S.card).erase r := by
      intro t ht
      rw [Finset.mem_erase, Finset.mem_Icc]
      have ht_filt := (Finset.mem_filter.mp ht).1
      obtain ⟨ht1, α, hαB, rfl⟩ := (mem_enteringExponentFinsetAt x B t).mp ht_filt
      have hα_union : α ∈ MvPolynomial.minimalMonomialExponents I ∪
          MvPolynomial.minimalMonomialExponents J := by
        rcases Finset.mem_union.mp hαB with h | h
        · exact Or.inl ((MvPolynomial.mem_minimalMonomialFinset_iff).mp h)
        · exact Or.inr ((MvPolynomial.mem_minimalMonomialFinset_iff).mp h)
      have hne_r : α x ≠ r := by
        rcases hα_union with h | h
        · exact hnotI α h
        · exact hnotJ α h
      have hle_r : α x ≤ r := Nat.lt_succ_iff.mp (hnone α hα_union)
      exact ⟨hne_r, ht1, hle_r.trans hrIcc.2⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_Icc.mpr hrIcc), Nat.card_Icc, Nat.add_sub_cancel]
      at hcard
    have hpos : 1 ≤ S.card := hrIcc.1.trans hrIcc.2
    omega
  exact ⟨r, hrIcc.1, hnotI, hnotJ, hgt⟩

/-- The threshold `r` never enters in `shiftIdealAt K x r I`. -/
theorem minimalMonomialExponents_shiftIdealAt_ne {x : σ} (r : ℕ)
    (I : Ideal (MvPolynomial σ K)) :
    ∀ α ∈ MvPolynomial.minimalMonomialExponents (shiftIdealAt K x r I), α x ≠ r := by
  intro α hα heq
  rw [minimalMonomialExponents_shiftIdealAt] at hα
  obtain ⟨β, _, rfl⟩ := hα
  rw [shiftExponentAt_apply_same] at heq
  split_ifs at heq <;> omega

/-- **Single-variable shift-invariance master induction principle**: if a predicate `P` on pairs
of monomial ideals `(I, J)` is preserved under threshold shifts `shiftIdealAt K x r` for all
`r ≥ 1`, then `P` transfers from `canonicalFormFactorAt K x I J` to `(I, J)`. -/
theorem eq_canonicalFormFactorAt_of_shiftIdealAt_invariant [Finite σ] (x : σ)
    (P : Ideal (MvPolynomial σ K) → Ideal (MvPolynomial σ K) → Prop)
    (hstep : ∀ r : ℕ, 1 ≤ r → ∀ I' J' : Ideal (MvPolynomial σ K),
      MvPolynomial.IsMonomialIdeal I' → MvPolynomial.IsMonomialIdeal J' →
      P I' J' → P (shiftIdealAt K x r I') (shiftIdealAt K x r J')) :
    ∀ I J : Ideal (MvPolynomial σ K),
      MvPolynomial.IsMonomialIdeal I → MvPolynomial.IsMonomialIdeal J →
      P (canonicalFormFactorAt K x I J).1 (canonicalFormFactorAt K x I J).2 →
      P I J := by
  intro I J hI hJ hPcan
  suffices hmain : ∀ n : ℕ, ∀ I J : Ideal (MvPolynomial σ K),
      factorGapMeasure x I J = n →
      MvPolynomial.IsMonomialIdeal I → MvPolynomial.IsMonomialIdeal J →
      P (canonicalFormFactorAt K x I J).1 (canonicalFormFactorAt K x I J).2 →
      P I J from
    hmain (factorGapMeasure x I J) I J rfl hI hJ hPcan
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro I J hn hI hJ hPcan
    by_cases hcan : IsCanonicalFormFactorAt x I J
    · have heq := (canonicalFormFactorAt_eq_self_iff (K := K) hI hJ x).mpr hcan
      rwa [heq] at hPcan
    · obtain ⟨r, hr1, hnotI, hnotJ, hgt⟩ := exists_gap_of_not_isCanonicalFormFactorAt hcan
      let I' := reduceGapIdealAt K x r I
      let J' := reduceGapIdealAt K x r J
      have hI' : MvPolynomial.IsMonomialIdeal I' := isMonomialIdeal_reduceGapIdealAt x r I
      have hJ' : MvPolynomial.IsMonomialIdeal J' := isMonomialIdeal_reduceGapIdealAt x r J
      have hlt : factorGapMeasure x I' J' < n :=
        hn ▸ factorGapMeasure_reduceGapIdealAt_lt hr1 hnotI hnotJ hgt
      have hcan_eq : canonicalFormFactorAt K x I' J' = canonicalFormFactorAt K x I J :=
        canonicalFormFactorAt_reduceGapIdealAt hr1 hnotI hnotJ
      have hPI'J' : P I' J' :=
        ih (factorGapMeasure x I' J') hlt I' J' rfl hI' hJ' (hcan_eq ▸ hPcan)
      have hstep_app := hstep r hr1 I' J' hI' hJ' hPI'J'
      rwa [shiftIdealAt_reduceGapIdealAt hI hnotI, shiftIdealAt_reduceGapIdealAt hJ hnotJ]
        at hstep_app

/-- **Global shift-invariance master induction principle**: if a predicate `P` on pairs of
monomial ideals `(I, J)` is preserved under single-variable threshold shifts `shiftIdealAt K x r`
for every variable `x : σ` and `r ≥ 1`, then `P` transfers from `canonicalFormFactor K I J` to
`(I, J)`. -/
theorem eq_canonicalFormFactor_of_shiftIdealAt_invariant [Finite σ]
    (P : Ideal (MvPolynomial σ K) → Ideal (MvPolynomial σ K) → Prop)
    (hstep : ∀ x : σ, ∀ r : ℕ, 1 ≤ r → ∀ I' J' : Ideal (MvPolynomial σ K),
      MvPolynomial.IsMonomialIdeal I' → MvPolynomial.IsMonomialIdeal J' →
      P I' J' → P (shiftIdealAt K x r I') (shiftIdealAt K x r J')) :
    ∀ I J : Ideal (MvPolynomial σ K),
      MvPolynomial.IsMonomialIdeal I → MvPolynomial.IsMonomialIdeal J →
      P (canonicalFormFactor K I J).1 (canonicalFormFactor K I J).2 →
      P I J := by
  classical
  intro I J hI hJ hPcan
  have : Fintype σ := Fintype.ofFinite σ
  let l := (Finset.univ : Finset σ).toList
  have hl_nodup : l.Nodup := Finset.nodup_toList Finset.univ
  have hl_cov : ∀ x : σ, x ∈ l := fun x ↦ Finset.mem_toList.mpr (Finset.mem_univ x)
  rw [canonicalFormFactor_eq_foldl hI hJ l hl_nodup hl_cov] at hPcan
  suffices hfold : ∀ (m : List σ) (I₀ J₀ : Ideal (MvPolynomial σ K)),
      MvPolynomial.IsMonomialIdeal I₀ → MvPolynomial.IsMonomialIdeal J₀ →
      P (m.foldl (fun p x ↦ canonicalFormFactorAt K x p.1 p.2) (I₀, J₀)).1
        (m.foldl (fun p x ↦ canonicalFormFactorAt K x p.1 p.2) (I₀, J₀)).2 →
      P I₀ J₀ from hfold l I J hI hJ hPcan
  intro m
  induction m with
  | nil => intro I₀ J₀ _ _ h; exact h
  | cons x xs ih =>
    intro I₀ J₀ hI₀ hJ₀ hfold
    rw [List.foldl_cons] at hfold
    have h1 := isMonomialIdeal_canonicalFormFactorAt_fst (K := K) x I₀ J₀
    have h2 := isMonomialIdeal_canonicalFormFactorAt_snd (K := K) x I₀ J₀
    have hPcan_x : P (canonicalFormFactorAt K x I₀ J₀).1 (canonicalFormFactorAt K x I₀ J₀).2 :=
      ih _ _ h1 h2 hfold
    exact eq_canonicalFormFactorAt_of_shiftIdealAt_invariant x P (hstep x) I₀ J₀ hI₀ hJ₀ hPcan_x

end Nontrivial

end ShiftProperties

end ShiftAndMasterInduction

end Papers.arxiv_1402_5826

