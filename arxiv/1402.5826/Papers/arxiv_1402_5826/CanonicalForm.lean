module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Popescu, "Depth and Stanley Depth of
   the Canonical Form of a factor of monomial ideals", arXiv:1402.5826,
   https://arxiv.org/abs/1402.5826. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1402_5826.CanonicalFormTypes

/-!
# Canonical Form of Monomial Ideals and Factors: Operators and Properties

Canonical form operators (`canonicalFormIdealAt`, `canonicalFormIdeal`, `canonicalFormFactorAt`,
`canonicalFormFactor`) and their structural properties:

1. **Monomial ideal and minimal exponent characterizations**:
   `isMonomialIdeal_canonicalFormIdeal*`, `isMonomialIdeal_canonicalFormFactor*`,
   `minimalMonomialExponents_canonicalForm*`, and explicit antichain span formulas.
2. **Canonical-form, fixed-point, idempotence, squarefree, and inclusion properties**:
   `isCanonicalFormIdeal_canonicalFormIdeal`, `isCanonicalFormFactor_canonicalFormFactor`,
   `canonicalFormIdeal*_eq_self_iff`, `canonicalFormFactor*_eq_self_iff`, `canonicalForm*_idem`,
   `isCanonicalFormIdeal_of_isSquarefreeMonomialIdeal`,
   `canonicalFormIdeal_eq_self_of_isSquarefree`,
   `canonicalFormIdeal_bot`, `canonicalFormFactor_bot_right`, and `canonicalFormFactor_fst_le_snd`.
3. **Sequential variable-by-variable fold characterizations**:
   `canonicalFormIdeal_eq_foldl` and `canonicalFormFactor_eq_foldl`.

## Main declarations

- `Papers.arxiv_1402_5826.canonicalFormIdealAt`, `Papers.arxiv_1402_5826.canonicalFormIdeal`,
  `Papers.arxiv_1402_5826.canonicalFormFactorAt`, `Papers.arxiv_1402_5826.canonicalFormFactor`:
  single-variable and global canonical form operators for monomial ideals and factors.
- `Papers.arxiv_1402_5826.canonicalFormIdealAt_eq_self_iff`,
  `Papers.arxiv_1402_5826.canonicalFormIdeal_eq_self_iff`,
  `Papers.arxiv_1402_5826.canonicalFormFactorAt_eq_self_iff`,
  `Papers.arxiv_1402_5826.canonicalFormFactor_eq_self_iff`,
  `Papers.arxiv_1402_5826.canonicalFormIdeal_eq_foldl`,
  `Papers.arxiv_1402_5826.canonicalFormFactor_eq_foldl`,
  `Papers.arxiv_1402_5826.isCanonicalFormIdeal_of_isSquarefreeMonomialIdeal`,
  `Papers.arxiv_1402_5826.canonicalFormIdeal_eq_self_of_isSquarefree`,
  `Papers.arxiv_1402_5826.canonicalFormFactor_fst_le_snd`: fixed-point, fold, squarefree, and
  inclusion theorems.

## Source correspondence

Cites `main.tex` (`arXiv:1402.5826`):

- Remark 1 (lines 180–182): `Papers.arxiv_1402_5826.canonicalFormIdealAt`,
  `Papers.arxiv_1402_5826.canonicalFormIdeal`,
  `Papers.arxiv_1402_5826.isCanonicalFormIdeal_canonicalFormIdeal`,
  `Papers.arxiv_1402_5826.canonicalFormIdeal_eq_foldl`,
  `Papers.arxiv_1402_5826.isCanonicalFormIdeal_of_isSquarefreeMonomialIdeal`,
  `Papers.arxiv_1402_5826.canonicalFormIdeal_eq_self_of_isSquarefree`.
- Remark 2 (lines 192–196): `Papers.arxiv_1402_5826.canonicalFormFactorAt`,
  `Papers.arxiv_1402_5826.canonicalFormFactor`,
  `Papers.arxiv_1402_5826.isCanonicalFormFactor_canonicalFormFactor`,
  `Papers.arxiv_1402_5826.canonicalFormFactor_eq_foldl`.
-/

@[expose] public section

namespace Papers.arxiv_1402_5826

open MvPolynomial

/-! ### 1. Canonical form operators -/

section CanonicalFormOperators

/-- Canonical form of a monomial ideal `I` with respect to a single variable `x`. -/
noncomputable def canonicalFormIdealAt (K : Type*) {σ : Type*} [CommSemiring K] [Finite σ]
    (x : σ) (I : Ideal (MvPolynomial σ K)) : Ideal (MvPolynomial σ K) :=
  Ideal.span ((fun α : σ →₀ ℕ ↦
      MvPolynomial.monomial
        (compressExponentAt x (MvPolynomial.minimalMonomialFinset I) α) (1 : K)) ''
    MvPolynomial.minimalMonomialExponents I)

/-- Definitional unfolding of `Papers.arxiv_1402_5826.canonicalFormIdealAt`. -/
lemma canonicalFormIdealAt_def (K : Type*) {σ : Type*} [CommSemiring K] [Finite σ]
    (x : σ) (I : Ideal (MvPolynomial σ K)) :
    canonicalFormIdealAt K x I =
      Ideal.span ((fun α : σ →₀ ℕ ↦
        MvPolynomial.monomial
          (compressExponentAt x (MvPolynomial.minimalMonomialFinset I) α) (1 : K)) ''
        MvPolynomial.minimalMonomialExponents I) := rfl

/-- Canonical form of a monomial ideal `I` with respect to all variables simultaneously. -/
noncomputable def canonicalFormIdeal (K : Type*) {σ : Type*} [CommSemiring K] [Finite σ]
    (I : Ideal (MvPolynomial σ K)) : Ideal (MvPolynomial σ K) :=
  Ideal.span ((fun α : σ →₀ ℕ ↦
      MvPolynomial.monomial
        (compressExponent (MvPolynomial.minimalMonomialFinset I) α) (1 : K)) ''
    MvPolynomial.minimalMonomialExponents I)

/-- Definitional unfolding of `Papers.arxiv_1402_5826.canonicalFormIdeal`. -/
lemma canonicalFormIdeal_def (K : Type*) {σ : Type*} [CommSemiring K] [Finite σ]
    (I : Ideal (MvPolynomial σ K)) :
    canonicalFormIdeal K I =
      Ideal.span ((fun α : σ →₀ ℕ ↦
        MvPolynomial.monomial
          (compressExponent (MvPolynomial.minimalMonomialFinset I) α) (1 : K)) ''
        MvPolynomial.minimalMonomialExponents I) := rfl

/-- Canonical form of a factor `(I, J)` of monomial ideals with respect to variable `x`. -/
noncomputable def canonicalFormFactorAt (K : Type*) {σ : Type*} [CommSemiring K] [Finite σ]
    (x : σ) (I J : Ideal (MvPolynomial σ K)) :
    Ideal (MvPolynomial σ K) × Ideal (MvPolynomial σ K) := by
  classical
  let B := MvPolynomial.minimalMonomialFinset I ∪ MvPolynomial.minimalMonomialFinset J
  exact
    (Ideal.span ((fun α : σ →₀ ℕ ↦ MvPolynomial.monomial (compressExponentAt x B α) (1 : K)) ''
        MvPolynomial.minimalMonomialExponents I),
      Ideal.span ((fun α : σ →₀ ℕ ↦ MvPolynomial.monomial (compressExponentAt x B α) (1 : K)) ''
        MvPolynomial.minimalMonomialExponents J))

/-- Definitional unfolding of `Papers.arxiv_1402_5826.canonicalFormFactorAt`. -/
lemma canonicalFormFactorAt_def (K : Type*) {σ : Type*} [CommSemiring K] [Finite σ]
    (x : σ) (I J : Ideal (MvPolynomial σ K)) :
    canonicalFormFactorAt K x I J = by
      classical
      let B := MvPolynomial.minimalMonomialFinset I ∪ MvPolynomial.minimalMonomialFinset J
      exact
        (Ideal.span ((fun α : σ →₀ ℕ ↦ MvPolynomial.monomial (compressExponentAt x B α) (1 : K)) ''
            MvPolynomial.minimalMonomialExponents I),
          Ideal.span ((fun α : σ →₀ ℕ ↦ MvPolynomial.monomial (compressExponentAt x B α) (1 : K)) ''
            MvPolynomial.minimalMonomialExponents J)) := rfl

/-- Canonical form of a factor `(I, J)` of monomial ideals with respect to all variables. -/
noncomputable def canonicalFormFactor (K : Type*) {σ : Type*} [CommSemiring K] [Finite σ]
    (I J : Ideal (MvPolynomial σ K)) :
    Ideal (MvPolynomial σ K) × Ideal (MvPolynomial σ K) := by
  classical
  let B := MvPolynomial.minimalMonomialFinset I ∪ MvPolynomial.minimalMonomialFinset J
  exact
    (Ideal.span ((fun α : σ →₀ ℕ ↦ MvPolynomial.monomial (compressExponent B α) (1 : K)) ''
        MvPolynomial.minimalMonomialExponents I),
      Ideal.span ((fun α : σ →₀ ℕ ↦ MvPolynomial.monomial (compressExponent B α) (1 : K)) ''
        MvPolynomial.minimalMonomialExponents J))

/-- Definitional unfolding of `Papers.arxiv_1402_5826.canonicalFormFactor`. -/
lemma canonicalFormFactor_def (K : Type*) {σ : Type*} [CommSemiring K] [Finite σ]
    (I J : Ideal (MvPolynomial σ K)) :
    canonicalFormFactor K I J = by
      classical
      let B := MvPolynomial.minimalMonomialFinset I ∪ MvPolynomial.minimalMonomialFinset J
      exact
        (Ideal.span ((fun α : σ →₀ ℕ ↦ MvPolynomial.monomial (compressExponent B α) (1 : K)) ''
            MvPolynomial.minimalMonomialExponents I),
          Ideal.span ((fun α : σ →₀ ℕ ↦ MvPolynomial.monomial (compressExponent B α) (1 : K)) ''
            MvPolynomial.minimalMonomialExponents J)) := rfl

private lemma enteringExponentFinsetAt_eq_Icc_of_isCanonicalFormIdealAt
    {K σ : Type*} [CommSemiring K] [Finite σ] {x : σ}
    {I : Ideal (MvPolynomial σ K)} (hcan : IsCanonicalFormIdealAt x I) :
    ∃ s : ℕ, (enteringExponentFinsetAt x (MvPolynomial.minimalMonomialFinset I)).filter (1 ≤ ·) =
      Finset.Icc 1 s := by
  rcases hcan with ⟨s, hs⟩
  refine ⟨s, ?_⟩
  ext r
  simp only [Finset.mem_filter, mem_enteringExponentFinsetAt,
    MvPolynomial.mem_minimalMonomialFinset_iff, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hr1, α, hα, hαx⟩, _⟩
    have hm := List.Ico.mem.mp ((hs.2.2 r hr1).mpr ⟨α, hα, hαx⟩)
    exact ⟨hr1, Nat.lt_succ_iff.mp hm.2⟩
  · rintro ⟨hr1, hrs⟩
    obtain ⟨α, hα, hαx⟩ := (hs.2.2 r hr1).mp (List.Ico.mem.mpr ⟨hr1, Nat.lt_succ_of_le hrs⟩)
    exact ⟨⟨hr1, α, hα, hαx⟩, hr1⟩

private lemma enteringExponentFinsetAt_eq_Icc_of_isCanonicalFormFactorAt
    {K σ : Type*} [CommSemiring K] [Finite σ] {x : σ}
    {I J : Ideal (MvPolynomial σ K)} (hcan : IsCanonicalFormFactorAt x I J) :
    ∃ s : ℕ, ∀ [DecidableEq (σ →₀ ℕ)],
      (enteringExponentFinsetAt x
        (MvPolynomial.minimalMonomialFinset I ∪ MvPolynomial.minimalMonomialFinset J)).filter
          (1 ≤ ·) = Finset.Icc 1 s := by
  rcases hcan with ⟨s, hs⟩
  refine ⟨s, fun {_} ↦ ?_⟩
  ext r
  simp only [Finset.mem_filter, mem_enteringExponentFinsetAt, Finset.mem_union,
    MvPolynomial.mem_minimalMonomialFinset_iff, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hr1, α, hα, hαx⟩, _⟩
    have hm := List.Ico.mem.mp ((hs.2.2 r hr1).mpr ⟨α, hα, hαx⟩)
    exact ⟨hr1, Nat.lt_succ_iff.mp hm.2⟩
  · rintro ⟨hr1, hrs⟩
    obtain ⟨α, hα, hαx⟩ := (hs.2.2 r hr1).mp (List.Ico.mem.mpr ⟨hr1, Nat.lt_succ_of_le hrs⟩)
    exact ⟨⟨hr1, α, hα, hαx⟩, hr1⟩

section CanonicalFormProperties

variable {K σ : Type*} [CommSemiring K] [Finite σ]

theorem isMonomialIdeal_canonicalFormIdealAt (x : σ) (I : Ideal (MvPolynomial σ K)) :
    MvPolynomial.IsMonomialIdeal (canonicalFormIdealAt K x I) := by
  rw [canonicalFormIdealAt_def, ← Set.image_image (g := fun β ↦ MvPolynomial.monomial β (1 : K))]
  exact MvPolynomial.isMonomialIdeal_span_monomial_image _

theorem isMonomialIdeal_canonicalFormIdeal (I : Ideal (MvPolynomial σ K)) :
    MvPolynomial.IsMonomialIdeal (canonicalFormIdeal K I) := by
  rw [canonicalFormIdeal_def, ← Set.image_image (g := fun β ↦ MvPolynomial.monomial β (1 : K))]
  exact MvPolynomial.isMonomialIdeal_span_monomial_image _

theorem isMonomialIdeal_canonicalFormFactorAt_fst (x : σ) (I J : Ideal (MvPolynomial σ K)) :
    MvPolynomial.IsMonomialIdeal (canonicalFormFactorAt K x I J).1 := by
  classical
  rw [canonicalFormFactorAt_def]
  dsimp only
  rw [← Set.image_image (g := fun β ↦ MvPolynomial.monomial β (1 : K))]
  exact MvPolynomial.isMonomialIdeal_span_monomial_image _

theorem isMonomialIdeal_canonicalFormFactorAt_snd (x : σ) (I J : Ideal (MvPolynomial σ K)) :
    MvPolynomial.IsMonomialIdeal (canonicalFormFactorAt K x I J).2 := by
  classical
  rw [canonicalFormFactorAt_def]
  dsimp only
  rw [← Set.image_image (g := fun β ↦ MvPolynomial.monomial β (1 : K))]
  exact MvPolynomial.isMonomialIdeal_span_monomial_image _

theorem isMonomialIdeal_canonicalFormFactor_fst (I J : Ideal (MvPolynomial σ K)) :
    MvPolynomial.IsMonomialIdeal (canonicalFormFactor K I J).1 := by
  classical
  rw [canonicalFormFactor_def]
  dsimp only
  rw [← Set.image_image (g := fun β ↦ MvPolynomial.monomial β (1 : K))]
  exact MvPolynomial.isMonomialIdeal_span_monomial_image _

theorem isMonomialIdeal_canonicalFormFactor_snd (I J : Ideal (MvPolynomial σ K)) :
    MvPolynomial.IsMonomialIdeal (canonicalFormFactor K I J).2 := by
  classical
  rw [canonicalFormFactor_def]
  dsimp only
  rw [← Set.image_image (g := fun β ↦ MvPolynomial.monomial β (1 : K))]
  exact MvPolynomial.isMonomialIdeal_span_monomial_image _

section Nontrivial

variable [Nontrivial K]

theorem minimalMonomialExponents_canonicalFormIdealAt (x : σ)
    (I : Ideal (MvPolynomial σ K)) :
    MvPolynomial.minimalMonomialExponents (canonicalFormIdealAt K x I) =
      (compressExponentAt x (MvPolynomial.minimalMonomialFinset I)) ''
        MvPolynomial.minimalMonomialExponents I := by
  symm
  refine (isMonomialIdeal_canonicalFormIdealAt x I).eq_minimalMonomialExponents_iff.mpr ⟨?_, ?_⟩
  · rw [← MvPolynomial.coe_minimalMonomialFinset]
    exact isAntichain_image_compressExponentAt x _
      (by simpa [MvPolynomial.coe_minimalMonomialFinset] using
        MvPolynomial.isAntichain_minimalMonomialExponents I)
  · rw [canonicalFormIdealAt_def, Set.image_image]

theorem minimalMonomialExponents_canonicalFormIdeal (I : Ideal (MvPolynomial σ K)) :
    MvPolynomial.minimalMonomialExponents (canonicalFormIdeal K I) =
      (compressExponent (MvPolynomial.minimalMonomialFinset I)) ''
        MvPolynomial.minimalMonomialExponents I := by
  symm
  refine (isMonomialIdeal_canonicalFormIdeal I).eq_minimalMonomialExponents_iff.mpr ⟨?_, ?_⟩
  · rw [← MvPolynomial.coe_minimalMonomialFinset]
    exact isAntichain_image_compressExponent _
      (by simpa [MvPolynomial.coe_minimalMonomialFinset] using
        MvPolynomial.isAntichain_minimalMonomialExponents I)
  · rw [canonicalFormIdeal_def, Set.image_image]

theorem minimalMonomialExponents_canonicalFormFactorAt_fst (x : σ)
    (I J : Ideal (MvPolynomial σ K)) :
    MvPolynomial.minimalMonomialExponents (canonicalFormFactorAt K x I J).1 =
      (compressExponentAt x (by classical exact
        MvPolynomial.minimalMonomialFinset I ∪ MvPolynomial.minimalMonomialFinset J)) ''
        MvPolynomial.minimalMonomialExponents I := by
  classical
  symm
  refine (isMonomialIdeal_canonicalFormFactorAt_fst x I J).eq_minimalMonomialExponents_iff.mpr
    ⟨?_, ?_⟩
  · rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩ hne hle
    have hαB : α ∈ MvPolynomial.minimalMonomialFinset I ∪ MvPolynomial.minimalMonomialFinset J :=
      Finset.mem_union_left _ ((MvPolynomial.mem_minimalMonomialFinset_iff).mpr hα)
    exact MvPolynomial.isAntichain_minimalMonomialExponents I hα hβ
      (fun h ↦ hne (congrArg (compressExponentAt x _) h))
      ((compressExponentAt_le_iff x _ hαB).mp hle)
  · rw [canonicalFormFactorAt_def]; dsimp only; rw [Set.image_image]

theorem minimalMonomialExponents_canonicalFormFactorAt_snd (x : σ)
    (I J : Ideal (MvPolynomial σ K)) :
    MvPolynomial.minimalMonomialExponents (canonicalFormFactorAt K x I J).2 =
      (compressExponentAt x (by classical exact
        MvPolynomial.minimalMonomialFinset I ∪ MvPolynomial.minimalMonomialFinset J)) ''
        MvPolynomial.minimalMonomialExponents J := by
  classical
  symm
  refine (isMonomialIdeal_canonicalFormFactorAt_snd x I J).eq_minimalMonomialExponents_iff.mpr
    ⟨?_, ?_⟩
  · rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩ hne hle
    have hαB : α ∈ MvPolynomial.minimalMonomialFinset I ∪ MvPolynomial.minimalMonomialFinset J :=
      Finset.mem_union_right _ ((MvPolynomial.mem_minimalMonomialFinset_iff).mpr hα)
    exact MvPolynomial.isAntichain_minimalMonomialExponents J hα hβ
      (fun h ↦ hne (congrArg (compressExponentAt x _) h))
      ((compressExponentAt_le_iff x _ hαB).mp hle)
  · rw [canonicalFormFactorAt_def]; dsimp only; rw [Set.image_image]

theorem minimalMonomialExponents_canonicalFormFactor_fst
    (I J : Ideal (MvPolynomial σ K)) :
    MvPolynomial.minimalMonomialExponents (canonicalFormFactor K I J).1 =
      (compressExponent (by classical exact
        MvPolynomial.minimalMonomialFinset I ∪ MvPolynomial.minimalMonomialFinset J)) ''
        MvPolynomial.minimalMonomialExponents I := by
  classical
  symm
  refine (isMonomialIdeal_canonicalFormFactor_fst I J).eq_minimalMonomialExponents_iff.mpr
    ⟨?_, ?_⟩
  · rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩ hne hle
    have hαB : α ∈ MvPolynomial.minimalMonomialFinset I ∪ MvPolynomial.minimalMonomialFinset J :=
      Finset.mem_union_left _ ((MvPolynomial.mem_minimalMonomialFinset_iff).mpr hα)
    exact MvPolynomial.isAntichain_minimalMonomialExponents I hα hβ
      (fun h ↦ hne (congrArg (compressExponent _) h))
      ((compressExponent_le_iff _ hαB).mp hle)
  · rw [canonicalFormFactor_def]; dsimp only; rw [Set.image_image]

theorem minimalMonomialExponents_canonicalFormFactor_snd
    (I J : Ideal (MvPolynomial σ K)) :
    MvPolynomial.minimalMonomialExponents (canonicalFormFactor K I J).2 =
      (compressExponent (by classical exact
        MvPolynomial.minimalMonomialFinset I ∪ MvPolynomial.minimalMonomialFinset J)) ''
        MvPolynomial.minimalMonomialExponents J := by
  classical
  symm
  refine (isMonomialIdeal_canonicalFormFactor_snd I J).eq_minimalMonomialExponents_iff.mpr
    ⟨?_, ?_⟩
  · rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩ hne hle
    have hαB : α ∈ MvPolynomial.minimalMonomialFinset I ∪ MvPolynomial.minimalMonomialFinset J :=
      Finset.mem_union_right _ ((MvPolynomial.mem_minimalMonomialFinset_iff).mpr hα)
    exact MvPolynomial.isAntichain_minimalMonomialExponents J hα hβ
      (fun h ↦ hne (congrArg (compressExponent _) h))
      ((compressExponent_le_iff _ hαB).mp hle)
  · rw [canonicalFormFactor_def]; dsimp only; rw [Set.image_image]

/-- Explicit antichain span formula for `canonicalFormIdealAt`. -/
theorem canonicalFormIdealAt_span_antichain (x : σ) {B : Finset (σ →₀ ℕ)}
    (hanti : IsAntichain (· ≤ ·) (B : Set (σ →₀ ℕ))) :
    let I : Ideal (MvPolynomial σ K) :=
      Ideal.span ((fun α ↦ MvPolynomial.monomial α (1 : K)) '' (B : Set (σ →₀ ℕ)))
    canonicalFormIdealAt K x I =
      Ideal.span ((fun α ↦ MvPolynomial.monomial (compressExponentAt x B α) (1 : K)) ''
        (B : Set (σ →₀ ℕ))) := by
  intro I
  have hI : MvPolynomial.IsMonomialIdeal I := MvPolynomial.isMonomialIdeal_span_monomial_image _
  have hmin : (B : Set (σ →₀ ℕ)) = MvPolynomial.minimalMonomialExponents I :=
    hI.eq_minimalMonomialExponents_iff.mpr ⟨hanti, rfl⟩
  have hfin : MvPolynomial.minimalMonomialFinset I = B := by
    ext α; rw [MvPolynomial.mem_minimalMonomialFinset_iff, ← hmin, Finset.mem_coe]
  rw [canonicalFormIdealAt_def, hfin, ← hmin]

/-- Explicit antichain span formula for `canonicalFormIdeal`. -/
theorem canonicalFormIdeal_span_antichain {B : Finset (σ →₀ ℕ)}
    (hanti : IsAntichain (· ≤ ·) (B : Set (σ →₀ ℕ))) :
    let I : Ideal (MvPolynomial σ K) :=
      Ideal.span ((fun α ↦ MvPolynomial.monomial α (1 : K)) '' (B : Set (σ →₀ ℕ)))
    canonicalFormIdeal K I =
      Ideal.span ((fun α ↦ MvPolynomial.monomial (compressExponent B α) (1 : K)) ''
        (B : Set (σ →₀ ℕ))) := by
  intro I
  have hI : MvPolynomial.IsMonomialIdeal I := MvPolynomial.isMonomialIdeal_span_monomial_image _
  have hmin : (B : Set (σ →₀ ℕ)) = MvPolynomial.minimalMonomialExponents I :=
    hI.eq_minimalMonomialExponents_iff.mpr ⟨hanti, rfl⟩
  have hfin : MvPolynomial.minimalMonomialFinset I = B := by
    ext α; rw [MvPolynomial.mem_minimalMonomialFinset_iff, ← hmin, Finset.mem_coe]
  rw [canonicalFormIdeal_def, hfin, ← hmin]

/-- Explicit antichain span formula for `canonicalFormFactor`. -/
theorem canonicalFormFactor_span_antichain {BI BJ : Finset (σ →₀ ℕ)}
    (hantiI : IsAntichain (· ≤ ·) (BI : Set (σ →₀ ℕ)))
    (hantiJ : IsAntichain (· ≤ ·) (BJ : Set (σ →₀ ℕ))) :
    let I : Ideal (MvPolynomial σ K) :=
      Ideal.span ((fun α ↦ MvPolynomial.monomial α (1 : K)) '' (BI : Set (σ →₀ ℕ)))
    let J : Ideal (MvPolynomial σ K) :=
      Ideal.span ((fun α ↦ MvPolynomial.monomial α (1 : K)) '' (BJ : Set (σ →₀ ℕ)))
    canonicalFormFactor K I J = by
      classical
      exact
        (Ideal.span ((fun α ↦ MvPolynomial.monomial (compressExponent (BI ∪ BJ) α) (1 : K)) ''
            (BI : Set (σ →₀ ℕ))),
          Ideal.span ((fun α ↦ MvPolynomial.monomial (compressExponent (BI ∪ BJ) α) (1 : K)) ''
            (BJ : Set (σ →₀ ℕ)))) := by
  classical
  intro I J
  have hI : MvPolynomial.IsMonomialIdeal I := MvPolynomial.isMonomialIdeal_span_monomial_image _
  have hJ : MvPolynomial.IsMonomialIdeal J := MvPolynomial.isMonomialIdeal_span_monomial_image _
  have hminI : (BI : Set (σ →₀ ℕ)) = MvPolynomial.minimalMonomialExponents I :=
    hI.eq_minimalMonomialExponents_iff.mpr ⟨hantiI, rfl⟩
  have hminJ : (BJ : Set (σ →₀ ℕ)) = MvPolynomial.minimalMonomialExponents J :=
    hJ.eq_minimalMonomialExponents_iff.mpr ⟨hantiJ, rfl⟩
  have hfinI : MvPolynomial.minimalMonomialFinset I = BI := by
    ext α; rw [MvPolynomial.mem_minimalMonomialFinset_iff, ← hminI, Finset.mem_coe]
  have hfinJ : MvPolynomial.minimalMonomialFinset J = BJ := by
    ext α; rw [MvPolynomial.mem_minimalMonomialFinset_iff, ← hminJ, Finset.mem_coe]
  rw [canonicalFormFactor_def, hfinI, hfinJ, ← hminI, ← hminJ]

omit [Finite σ] in
private lemma isCanonicalForm_of_compress_eq {x : σ} (B : Finset (σ →₀ ℕ))
    (M : Set (σ →₀ ℕ)) (hMB : ∀ α ∈ M, α ∈ B) (hBM : ∀ α ∈ B, α ∈ M)
    (f : (σ →₀ ℕ) → (σ →₀ ℕ))
    (hf_apply : ∀ α, f α x = compressCoord (enteringExponentFinsetAt x B) (α x)) :
    ∀ r : ℕ, 1 ≤ r →
      (r ∈ List.Ico 1 (((enteringExponentFinsetAt x B).filter (1 ≤ ·)).card + 1) ↔
        ∃ β ∈ f '' M, EntersInMonomial x r β) := by
  intro r _
  rw [List.Ico.mem]
  constructor
  · rintro ⟨hr1, hr_lt⟩
    have hrIcc : r ∈ Finset.Icc 1 ((enteringExponentFinsetAt x B).filter (1 ≤ ·)).card :=
      Finset.mem_Icc.mpr ⟨hr1, by omega⟩
    rw [← image_compressCoord_filter_one_le (enteringExponentFinsetAt x B)] at hrIcc
    obtain ⟨t, ht_filt, ht_eq⟩ := Finset.mem_image.mp hrIcc
    obtain ⟨_, α, hαB, hαx⟩ :=
      (mem_enteringExponentFinsetAt x B t).mp (Finset.mem_filter.mp ht_filt).1
    refine ⟨f α, ⟨α, hBM α hαB, rfl⟩, ?_⟩
    rw [entersInMonomial_iff, hf_apply, hαx, ht_eq]
  · rintro ⟨_, ⟨α, hαM, rfl⟩, hαx⟩
    rw [entersInMonomial_iff, hf_apply] at hαx
    have hαx_pos : 1 ≤ α x := by
      by_contra h0
      have hα0 : α x = 0 := by omega
      rw [hα0, compressCoord_zero] at hαx
      omega
    have hmemS : α x ∈ enteringExponentFinsetAt x B :=
      (mem_enteringExponentFinsetAt x B (α x)).mpr ⟨hαx_pos, α, hMB α hαM, rfl⟩
    have himg : compressCoord (enteringExponentFinsetAt x B) (α x) ∈
        Finset.Icc 1 ((enteringExponentFinsetAt x B).filter (1 ≤ ·)).card := by
      rw [← image_compressCoord_filter_one_le (enteringExponentFinsetAt x B)]
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hmemS, hαx_pos⟩)
    rw [hαx, Finset.mem_Icc] at himg
    exact ⟨himg.1, Nat.lt_succ_of_le himg.2⟩

/-- `canonicalFormIdealAt K x I` is in canonical form with respect to `x`. -/
theorem isCanonicalFormIdealAt_canonicalFormIdealAt (x : σ) (I : Ideal (MvPolynomial σ K)) :
    IsCanonicalFormIdealAt x (canonicalFormIdealAt K x I) := by
  refine ⟨((enteringExponentFinsetAt x (MvPolynomial.minimalMonomialFinset I)).filter (1 ≤ ·)).card,
    List.Ico.pairwise_lt _ _, fun r hr ↦ (List.Ico.mem.mp hr).1, fun r hr ↦ ?_⟩
  rw [minimalMonomialExponents_canonicalFormIdealAt]
  exact isCanonicalForm_of_compress_eq (MvPolynomial.minimalMonomialFinset I)
    (MvPolynomial.minimalMonomialExponents I)
    (fun _ h ↦ (MvPolynomial.mem_minimalMonomialFinset_iff).mpr h)
    (fun _ h ↦ (MvPolynomial.mem_minimalMonomialFinset_iff).mp h)
    (compressExponentAt x _) (fun _ ↦ compressExponentAt_apply_same x _ _) r hr

/-- `canonicalFormIdeal K I` is in canonical form with respect to every variable. -/
theorem isCanonicalFormIdeal_canonicalFormIdeal (I : Ideal (MvPolynomial σ K)) :
    IsCanonicalFormIdeal (canonicalFormIdeal K I) := by
  intro x
  refine ⟨((enteringExponentFinsetAt x (MvPolynomial.minimalMonomialFinset I)).filter (1 ≤ ·)).card,
    List.Ico.pairwise_lt _ _, fun r hr ↦ (List.Ico.mem.mp hr).1, fun r hr ↦ ?_⟩
  rw [minimalMonomialExponents_canonicalFormIdeal]
  exact isCanonicalForm_of_compress_eq (MvPolynomial.minimalMonomialFinset I)
    (MvPolynomial.minimalMonomialExponents I)
    (fun _ h ↦ (MvPolynomial.mem_minimalMonomialFinset_iff).mpr h)
    (fun _ h ↦ (MvPolynomial.mem_minimalMonomialFinset_iff).mp h)
    (compressExponent _) (fun _ ↦ compressExponent_apply _ _ x) r hr

/-- `(canonicalFormFactorAt K x I J)` is in canonical form with respect to `x`. -/
theorem isCanonicalFormFactorAt_canonicalFormFactorAt (x : σ)
    (I J : Ideal (MvPolynomial σ K)) :
    IsCanonicalFormFactorAt x
      (canonicalFormFactorAt K x I J).1 (canonicalFormFactorAt K x I J).2 := by
  classical
  let B := MvPolynomial.minimalMonomialFinset I ∪ MvPolynomial.minimalMonomialFinset J
  refine ⟨((enteringExponentFinsetAt x B).filter (1 ≤ ·)).card,
    List.Ico.pairwise_lt _ _, fun r hr ↦ (List.Ico.mem.mp hr).1, fun r hr ↦ ?_⟩
  rw [minimalMonomialExponents_canonicalFormFactorAt_fst,
    minimalMonomialExponents_canonicalFormFactorAt_snd, ← Set.image_union]
  exact isCanonicalForm_of_compress_eq B
    (MvPolynomial.minimalMonomialExponents I ∪ MvPolynomial.minimalMonomialExponents J)
    (fun α h ↦ by
      rcases h with h | h
      · exact Finset.mem_union_left _ ((MvPolynomial.mem_minimalMonomialFinset_iff).mpr h)
      · exact Finset.mem_union_right _ ((MvPolynomial.mem_minimalMonomialFinset_iff).mpr h))
    (fun α h ↦ by
      rcases Finset.mem_union.mp h with h | h
      · exact Or.inl ((MvPolynomial.mem_minimalMonomialFinset_iff).mp h)
      · exact Or.inr ((MvPolynomial.mem_minimalMonomialFinset_iff).mp h))
    (compressExponentAt x B) (fun _ ↦ compressExponentAt_apply_same x B _) r hr

/-- `canonicalFormFactor K I J` is in canonical form with respect to every variable. -/
theorem isCanonicalFormFactor_canonicalFormFactor (I J : Ideal (MvPolynomial σ K)) :
    IsCanonicalFormFactor (canonicalFormFactor K I J).1 (canonicalFormFactor K I J).2 := by
  classical
  intro x
  let B := MvPolynomial.minimalMonomialFinset I ∪ MvPolynomial.minimalMonomialFinset J
  refine ⟨((enteringExponentFinsetAt x B).filter (1 ≤ ·)).card,
    List.Ico.pairwise_lt _ _, fun r hr ↦ (List.Ico.mem.mp hr).1, fun r hr ↦ ?_⟩
  rw [minimalMonomialExponents_canonicalFormFactor_fst,
    minimalMonomialExponents_canonicalFormFactor_snd, ← Set.image_union]
  exact isCanonicalForm_of_compress_eq B
    (MvPolynomial.minimalMonomialExponents I ∪ MvPolynomial.minimalMonomialExponents J)
    (fun α h ↦ by
      rcases h with h | h
      · exact Finset.mem_union_left _ ((MvPolynomial.mem_minimalMonomialFinset_iff).mpr h)
      · exact Finset.mem_union_right _ ((MvPolynomial.mem_minimalMonomialFinset_iff).mpr h))
    (fun α h ↦ by
      rcases Finset.mem_union.mp h with h | h
      · exact Or.inl ((MvPolynomial.mem_minimalMonomialFinset_iff).mp h)
      · exact Or.inr ((MvPolynomial.mem_minimalMonomialFinset_iff).mp h))
    (compressExponent B) (fun _ ↦ compressExponent_apply B _ x) r hr

/-- `canonicalFormIdealAt K x I = I` iff `I` is already in canonical form with respect to `x`
(assuming `I` is a monomial ideal). -/
theorem canonicalFormIdealAt_eq_self_iff {I : Ideal (MvPolynomial σ K)}
    (hI : MvPolynomial.IsMonomialIdeal I) (x : σ) :
    canonicalFormIdealAt K x I = I ↔ IsCanonicalFormIdealAt x I := by
  refine ⟨fun heq ↦ heq ▸ isCanonicalFormIdealAt_canonicalFormIdealAt x I, fun hcan ↦ ?_⟩
  obtain ⟨s, hs⟩ := enteringExponentFinsetAt_eq_Icc_of_isCanonicalFormIdealAt hcan
  conv_rhs => rw [hI.eq_span_minimalMonomialExponents]
  rw [canonicalFormIdealAt_def]
  congr 1
  refine Set.image_congr fun α hα ↦ ?_
  have hmem := mem_insert_zero_entering x ((MvPolynomial.mem_minimalMonomialFinset_iff).mpr hα)
  have hfx : compressExponentAt x (MvPolynomial.minimalMonomialFinset I) α = α := by
    ext y
    by_cases hyx : y = x
    · subst hyx; rw [compressExponentAt_apply_same, compressCoord_eq_self_of_Icc hs hmem]
    · rw [compressExponentAt_apply_ne _ _ hyx]
  rw [hfx]

/-- `canonicalFormIdeal K I = I` iff `I` is already in canonical form (assuming `I` is a monomial
ideal). -/
theorem canonicalFormIdeal_eq_self_iff {I : Ideal (MvPolynomial σ K)}
    (hI : MvPolynomial.IsMonomialIdeal I) :
    canonicalFormIdeal K I = I ↔ IsCanonicalFormIdeal I := by
  refine ⟨fun heq ↦ heq ▸ isCanonicalFormIdeal_canonicalFormIdeal I, fun hcan ↦ ?_⟩
  conv_rhs => rw [hI.eq_span_minimalMonomialExponents]
  rw [canonicalFormIdeal_def]
  congr 1
  refine Set.image_congr fun α hα ↦ ?_
  have hfx : compressExponent (MvPolynomial.minimalMonomialFinset I) α = α := by
    ext x
    obtain ⟨s, hs⟩ := enteringExponentFinsetAt_eq_Icc_of_isCanonicalFormIdealAt (hcan x)
    have hmem := mem_insert_zero_entering x ((MvPolynomial.mem_minimalMonomialFinset_iff).mpr hα)
    rw [compressExponent_apply, compressCoord_eq_self_of_Icc hs hmem]
  rw [hfx]

/-- `canonicalFormFactorAt K x I J = (I, J)` iff `(I, J)` is already in canonical form at `x`
(for monomial ideals `I, J`). -/
theorem canonicalFormFactorAt_eq_self_iff {I J : Ideal (MvPolynomial σ K)}
    (hI : MvPolynomial.IsMonomialIdeal I) (hJ : MvPolynomial.IsMonomialIdeal J) (x : σ) :
    canonicalFormFactorAt K x I J = (I, J) ↔ IsCanonicalFormFactorAt x I J := by
  classical
  refine ⟨fun heq ↦ ?_, fun hcan ↦ ?_⟩
  · have h := isCanonicalFormFactorAt_canonicalFormFactorAt (K := K) x I J
    rwa [heq] at h
  · obtain ⟨s, hs⟩ := enteringExponentFinsetAt_eq_Icc_of_isCanonicalFormFactorAt hcan
    let B := MvPolynomial.minimalMonomialFinset I ∪ MvPolynomial.minimalMonomialFinset J
    have hfix : ∀ α ∈ B, compressExponentAt x B α = α := by
      intro α hαB
      have hmem := mem_insert_zero_entering x hαB
      ext y
      by_cases hyx : y = x
      · subst hyx
        rw [compressExponentAt_apply_same, compressCoord_eq_self_of_Icc hs hmem]
      · rw [compressExponentAt_apply_ne _ _ hyx]
    rw [canonicalFormFactorAt_def]
    dsimp only
    rw [Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · conv_rhs => rw [hI.eq_span_minimalMonomialExponents]
      congr 1
      refine Set.image_congr fun α hα ↦ ?_
      rw [hfix α (Finset.mem_union_left _ ((MvPolynomial.mem_minimalMonomialFinset_iff).mpr hα))]
    · conv_rhs => rw [hJ.eq_span_minimalMonomialExponents]
      congr 1
      refine Set.image_congr fun α hα ↦ ?_
      rw [hfix α (Finset.mem_union_right _ ((MvPolynomial.mem_minimalMonomialFinset_iff).mpr hα))]

/-- `canonicalFormFactor K I J = (I, J)` iff `(I, J)` is already in canonical form (for monomial
ideals `I, J`). -/
theorem canonicalFormFactor_eq_self_iff {I J : Ideal (MvPolynomial σ K)}
    (hI : MvPolynomial.IsMonomialIdeal I) (hJ : MvPolynomial.IsMonomialIdeal J) :
    canonicalFormFactor K I J = (I, J) ↔ IsCanonicalFormFactor I J := by
  classical
  refine ⟨fun heq ↦ ?_, fun hcan ↦ ?_⟩
  · have h := isCanonicalFormFactor_canonicalFormFactor (K := K) I J
    rwa [heq] at h
  · let B := MvPolynomial.minimalMonomialFinset I ∪ MvPolynomial.minimalMonomialFinset J
    have hfix : ∀ α ∈ B, compressExponent B α = α := by
      intro α hαB
      ext x
      obtain ⟨s, hs⟩ := enteringExponentFinsetAt_eq_Icc_of_isCanonicalFormFactorAt (hcan x)
      rw [compressExponent_apply,
        compressCoord_eq_self_of_Icc hs (mem_insert_zero_entering x hαB)]
    rw [canonicalFormFactor_def]
    dsimp only
    rw [Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · conv_rhs => rw [hI.eq_span_minimalMonomialExponents]
      congr 1
      refine Set.image_congr fun α hα ↦ ?_
      rw [hfix α (Finset.mem_union_left _ ((MvPolynomial.mem_minimalMonomialFinset_iff).mpr hα))]
    · conv_rhs => rw [hJ.eq_span_minimalMonomialExponents]
      congr 1
      refine Set.image_congr fun α hα ↦ ?_
      rw [hfix α (Finset.mem_union_right _ ((MvPolynomial.mem_minimalMonomialFinset_iff).mpr hα))]

/-- Idempotence of `canonicalFormIdealAt`. -/
@[simp]
theorem canonicalFormIdealAt_idem (x : σ) (I : Ideal (MvPolynomial σ K)) :
    canonicalFormIdealAt K x (canonicalFormIdealAt K x I) = canonicalFormIdealAt K x I :=
  (canonicalFormIdealAt_eq_self_iff (isMonomialIdeal_canonicalFormIdealAt x I) x).mpr
    (isCanonicalFormIdealAt_canonicalFormIdealAt x I)

/-- Idempotence of `canonicalFormIdeal`. -/
@[simp]
theorem canonicalFormIdeal_idem (I : Ideal (MvPolynomial σ K)) :
    canonicalFormIdeal K (canonicalFormIdeal K I) = canonicalFormIdeal K I :=
  (canonicalFormIdeal_eq_self_iff (isMonomialIdeal_canonicalFormIdeal I)).mpr
    (isCanonicalFormIdeal_canonicalFormIdeal I)

/-- Idempotence of `canonicalFormFactorAt`. -/
@[simp]
theorem canonicalFormFactorAt_idem (x : σ) (I J : Ideal (MvPolynomial σ K)) :
    canonicalFormFactorAt K x
      (canonicalFormFactorAt K x I J).1 (canonicalFormFactorAt K x I J).2 =
      canonicalFormFactorAt K x I J :=
  (canonicalFormFactorAt_eq_self_iff
    (isMonomialIdeal_canonicalFormFactorAt_fst x I J)
    (isMonomialIdeal_canonicalFormFactorAt_snd x I J) x).mpr
    (isCanonicalFormFactorAt_canonicalFormFactorAt x I J)

/-- Idempotence of `canonicalFormFactor`. -/
@[simp]
theorem canonicalFormFactor_idem (I J : Ideal (MvPolynomial σ K)) :
    canonicalFormFactor K (canonicalFormFactor K I J).1 (canonicalFormFactor K I J).2 =
      canonicalFormFactor K I J :=
  (canonicalFormFactor_eq_self_iff
    (isMonomialIdeal_canonicalFormFactor_fst I J)
    (isMonomialIdeal_canonicalFormFactor_snd I J)).mpr
    (isCanonicalFormFactor_canonicalFormFactor I J)

omit [Finite σ] in
private lemma minimalMonomialExponents_subset_zero_one_of_isSquarefree
    {I : Ideal (MvPolynomial σ K)} (hsq : MvPolynomial.IsSquarefreeMonomialIdeal I) :
    ∀ α ∈ MvPolynomial.minimalMonomialExponents I, ∀ x : σ, α x = 0 ∨ α x = 1 := by
  classical
  intro α hα x
  obtain ⟨S, hS⟩ := (MvPolynomial.isSquarefreeMonomialIdeal_iff).mp hsq
  subst hS
  have himg : (MvPolynomial.squarefreeMonomial K) '' S =
      (fun d ↦ MvPolynomial.monomial d (1 : K)) ''
        ((fun T : Finset σ ↦ ∑ t ∈ T, Finsupp.single t 1) '' S) := by
    ext p; simp [Set.mem_image, MvPolynomial.squarefreeMonomial_eq_monomial]
  have hmem : MvPolynomial.monomial α (1 : K) ∈
      Ideal.span ((MvPolynomial.squarefreeMonomial K) '' S) :=
    (MvPolynomial.minimalMonomialExponents_subset_monomialUpperSet _ hα : _)
  rw [himg, MvPolynomial.mem_ideal_span_monomial_image] at hmem
  obtain ⟨_, ⟨T, hTS, rfl⟩, hT_le⟩ := hmem α (by simp)
  have hT_mem : (∑ t ∈ T, Finsupp.single t 1) ∈ MvPolynomial.monomialUpperSet
      (Ideal.span ((MvPolynomial.squarefreeMonomial K) '' S)) := by
    rw [MvPolynomial.mem_monomialUpperSet_iff, ← MvPolynomial.squarefreeMonomial_eq_monomial]
    exact Ideal.subset_span (Set.mem_image_of_mem _ hTS)
  have h_eq := hα.eq_of_le hT_mem hT_le
  rw [← h_eq]
  have hsum : ∀ (U : Finset σ) (t : σ),
      (∑ i ∈ U, Finsupp.single i 1) t = if t ∈ U then 1 else 0 := by
    intro U t
    induction U using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finsupp.single_apply]
      split_ifs <;> simp_all
  rw [hsum]
  split_ifs
  · right; rfl
  · left; rfl

omit [Finite σ] in
/-- Every squarefree monomial ideal is already in canonical form. -/
theorem isCanonicalFormIdeal_of_isSquarefreeMonomialIdeal {I : Ideal (MvPolynomial σ K)}
    (hsq : MvPolynomial.IsSquarefreeMonomialIdeal I) : IsCanonicalFormIdeal I := by
  intro x
  have h01 := minimalMonomialExponents_subset_zero_one_of_isSquarefree hsq
  by_cases hex : ∃ α ∈ MvPolynomial.minimalMonomialExponents I, α x = 1
  · refine ⟨1, List.Ico.pairwise_lt _ _, fun r hr ↦ (List.Ico.mem.mp hr).1, fun r hr ↦ ?_⟩
    rw [List.Ico.mem]
    refine ⟨fun ⟨hr1, hr2⟩ ↦ ?_, fun ⟨α, hα, hαx⟩ ↦ ?_⟩
    · have : r = 1 := by omega
      subst this; exact hex
    · rcases h01 α hα x with h0 | h1
      · rw [entersInMonomial_iff] at hαx; omega
      · rw [entersInMonomial_iff] at hαx; omega
  · refine ⟨0, List.Ico.pairwise_lt _ _, fun r hr ↦ (List.Ico.mem.mp hr).1, fun r hr ↦ ?_⟩
    rw [List.Ico.mem]
    refine ⟨fun ⟨hr1, hr2⟩ ↦ absurd hr2 (by omega), fun ⟨α, hα, hαx⟩ ↦ ?_⟩
    rcases h01 α hα x with h0 | h1
    · rw [entersInMonomial_iff] at hαx; omega
    · exact absurd ⟨α, hα, h1⟩ hex

/-- For any squarefree monomial ideal `I`, `canonicalFormIdeal K I = I`. -/
theorem canonicalFormIdeal_eq_self_of_isSquarefree {I : Ideal (MvPolynomial σ K)}
    (hsq : MvPolynomial.IsSquarefreeMonomialIdeal I) : canonicalFormIdeal K I = I :=
  (canonicalFormIdeal_eq_self_iff hsq.isMonomialIdeal).mpr
    (isCanonicalFormIdeal_of_isSquarefreeMonomialIdeal hsq)

/-- The zero ideal `⊥` satisfies `canonicalFormIdeal K ⊥ = ⊥`. -/
@[simp]
theorem canonicalFormIdeal_bot : canonicalFormIdeal K (⊥ : Ideal (MvPolynomial σ K)) = ⊥ := by
  have hbot : MvPolynomial.minimalMonomialExponents (⊥ : Ideal (MvPolynomial σ K)) = ∅ := by
    ext α; simp [MvPolynomial.mem_minimalMonomialExponents_iff]
  rw [canonicalFormIdeal_def, hbot, Set.image_empty, Ideal.span_empty]

/-- For `(I, ⊥)`, `canonicalFormFactor K I ⊥ = (canonicalFormIdeal K I, ⊥)`. -/
theorem canonicalFormFactor_bot_right (I : Ideal (MvPolynomial σ K)) :
    canonicalFormFactor K I (⊥ : Ideal (MvPolynomial σ K)) = (canonicalFormIdeal K I, ⊥) := by
  classical
  have hbot_min : MvPolynomial.minimalMonomialExponents (⊥ : Ideal (MvPolynomial σ K)) = ∅ := by
    ext α; simp [MvPolynomial.mem_minimalMonomialExponents_iff]
  have hbot_fin : MvPolynomial.minimalMonomialFinset (⊥ : Ideal (MvPolynomial σ K)) = ∅ := by
    ext α; rw [MvPolynomial.mem_minimalMonomialFinset_iff, hbot_min]; simp
  rw [canonicalFormFactor_def]
  dsimp only
  rw [hbot_fin, Finset.union_empty, hbot_min, Set.image_empty, Ideal.span_empty,
    canonicalFormIdeal_def]

omit [Nontrivial K] in
/-- `canonicalFormFactor` preserves ideal inclusion `I ≤ J`: if `I ≤ J` are monomial ideals,
then `(canonicalFormFactor K I J).1 ≤ (canonicalFormFactor K I J).2`. -/
theorem canonicalFormFactor_fst_le_snd {I J : Ideal (MvPolynomial σ K)}
    (_hI : MvPolynomial.IsMonomialIdeal I) (_hJ : MvPolynomial.IsMonomialIdeal J) (hIJ : I ≤ J) :
    (canonicalFormFactor K I J).1 ≤ (canonicalFormFactor K I J).2 := by
  classical
  rw [canonicalFormFactor_def]
  dsimp only
  rw [Ideal.span_le]
  rintro _ ⟨α, hαI, rfl⟩
  let B := MvPolynomial.minimalMonomialFinset I ∪ MvPolynomial.minimalMonomialFinset J
  have hαJ_up : α ∈ MvPolynomial.monomialUpperSet J :=
    hIJ (MvPolynomial.minimalMonomialExponents_subset_monomialUpperSet I hαI)
  obtain ⟨β, hβJ, hβα⟩ := MvPolynomial.exists_minimalMonomialExponents_le hαJ_up
  have hβB : β ∈ B :=
    Finset.mem_union_right _ ((MvPolynomial.mem_minimalMonomialFinset_iff).mpr hβJ)
  have hle : compressExponent B β ≤ compressExponent B α :=
    (compressExponent_le_iff B hβB).mpr hβα
  exact MvPolynomial.monomial_one_mem_of_le hle (Ideal.subset_span ⟨β, hβJ, rfl⟩)

omit [Nontrivial K] in
/-- `canonicalFormFactor` preserves factor denominator inclusion `J ≤ I`: if `J ≤ I` are monomial
ideals, then `(canonicalFormFactor K I J).2 ≤ (canonicalFormFactor K I J).1`. -/
theorem canonicalFormFactor_snd_le_fst {I J : Ideal (MvPolynomial σ K)}
    (_hI : MvPolynomial.IsMonomialIdeal I) (_hJ : MvPolynomial.IsMonomialIdeal J) (hJI : J ≤ I) :
    (canonicalFormFactor K I J).2 ≤ (canonicalFormFactor K I J).1 := by
  classical
  rw [canonicalFormFactor_def]
  dsimp only
  rw [Ideal.span_le]
  rintro _ ⟨α, hαJ, rfl⟩
  let B := MvPolynomial.minimalMonomialFinset I ∪ MvPolynomial.minimalMonomialFinset J
  have hαI_up : α ∈ MvPolynomial.monomialUpperSet I :=
    hJI (MvPolynomial.minimalMonomialExponents_subset_monomialUpperSet J hαJ)
  obtain ⟨β, hβI, hβα⟩ := MvPolynomial.exists_minimalMonomialExponents_le hαI_up
  have hβB : β ∈ B :=
    Finset.mem_union_left _ ((MvPolynomial.mem_minimalMonomialFinset_iff).mpr hβI)
  have hle : compressExponent B β ≤ compressExponent B α :=
    (compressExponent_le_iff B hβB).mpr hβα
  exact MvPolynomial.monomial_one_mem_of_le hle (Ideal.subset_span ⟨β, hβI, rfl⟩)

private noncomputable def compressOnList {σ : Type*} [DecidableEq σ]
    (B : Finset (σ →₀ ℕ)) (l : List σ) (α : σ →₀ ℕ) : σ →₀ ℕ :=
  Finsupp.onFinset α.support
    (fun y ↦ if y ∈ l then compressCoord (enteringExponentFinsetAt y B) (α y) else α y)
    (fun y hy ↦ by
      by_contra hnot
      rw [Finsupp.notMem_support_iff.mp hnot, compressCoord_zero, ite_self] at hy
      exact hy rfl)

private lemma compressOnList_apply {σ : Type*} [DecidableEq σ]
    (B : Finset (σ →₀ ℕ)) (l : List σ) (α : σ →₀ ℕ) (y : σ) :
    compressOnList B l α y =
      if y ∈ l then compressCoord (enteringExponentFinsetAt y B) (α y) else α y := rfl

private lemma compressOnList_nil {σ : Type*} [DecidableEq σ]
    (B : Finset (σ →₀ ℕ)) (α : σ →₀ ℕ) :
    compressOnList B [] α = α := by
  ext y; simp [compressOnList_apply]

private lemma compressOnList_univ {σ : Type*} [DecidableEq σ]
    (B : Finset (σ →₀ ℕ)) (l : List σ) (hl : ∀ x : σ, x ∈ l) (α : σ →₀ ℕ) :
    compressOnList B l α = compressExponent B α := by
  ext y; simp [compressOnList_apply, hl y, compressExponent_apply]

private lemma compressOnList_le_iff {σ : Type*} [DecidableEq σ]
    (B : Finset (σ →₀ ℕ)) (l : List σ) {α β : σ →₀ ℕ} (hα : α ∈ B) :
    compressOnList B l α ≤ compressOnList B l β ↔ α ≤ β := by
  refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
  · have hy := h y
    simp only [compressOnList_apply] at hy
    split_ifs at hy with hyl
    · exact (compressCoord_le_iff (mem_insert_zero_entering y hα)).mp hy
    · exact hy
  · simp only [compressOnList_apply]
    split_ifs
    · exact compressCoord_mono _ (h y)
    · exact h y

private lemma compressExponentAt_compressOnList_set {σ : Type*} [DecidableEq σ]
    (B₁ B₂ : Finset (σ →₀ ℕ)) (l : List σ) {x : σ} (hx : x ∉ l)
    (hset : (B₁ : Set (σ →₀ ℕ)) = (compressOnList B₂ l) '' (B₂ : Set (σ →₀ ℕ))) (α : σ →₀ ℕ) :
    compressExponentAt x B₁ (compressOnList B₂ l α) = compressOnList B₂ (l ++ [x]) α := by
  have hfin : enteringExponentFinsetAt x B₁ = enteringExponentFinsetAt x B₂ := by
    ext r
    simp only [mem_enteringExponentFinsetAt]
    constructor
    · rintro ⟨hr1, γ, hγ, hγx⟩
      have hγ' : γ ∈ (B₁ : Set (σ →₀ ℕ)) := hγ
      rw [hset] at hγ'
      obtain ⟨δ, hδ, rfl⟩ := hγ'
      rw [compressOnList_apply, ite_eq_right hx] at hγx
      exact ⟨hr1, δ, hδ, hγx⟩
    · rintro ⟨hr1, δ, hδ, hδx⟩
      have hmem : compressOnList B₂ l δ ∈ (B₁ : Set (σ →₀ ℕ)) := by
        rw [hset]; exact Set.mem_image_of_mem _ hδ
      refine ⟨hr1, compressOnList B₂ l δ, hmem, ?_⟩
      rw [compressOnList_apply, ite_eq_right hx, hδx]
  ext y
  by_cases hyx : y = x
  · subst hyx
    rw [compressExponentAt_apply_same, hfin, compressOnList_apply, compressOnList_apply,
      ite_eq_right hx, ite_eq_left (by simp)]
  · rw [compressExponentAt_apply_ne _ _ hyx, compressOnList_apply, compressOnList_apply]
    have hmem : y ∈ l ++ [x] ↔ y ∈ l := by simp [hyx]
    simp only [hmem]

private lemma foldl_canonicalFormIdealAt_eq [DecidableEq σ] (I : Ideal (MvPolynomial σ K))
    (hI : MvPolynomial.IsMonomialIdeal I) :
    ∀ (l : List σ), l.Nodup →
      l.foldl (fun J x ↦ canonicalFormIdealAt K x J) I =
        Ideal.span ((fun α ↦ MvPolynomial.monomial
          (compressOnList (MvPolynomial.minimalMonomialFinset I) l α) (1 : K)) ''
          MvPolynomial.minimalMonomialExponents I) := by
  classical
  intro l hl
  induction l using List.reverseRecOn with
  | nil =>
    rw [List.foldl_nil]
    conv_lhs => rw [hI.eq_span_minimalMonomialExponents]
    congr 1; refine Set.image_congr fun α _ ↦ ?_; rw [compressOnList_nil]
  | append_singleton l x ih =>
    have hl_nodup : l.Nodup := hl.sublist (List.sublist_append_left l [x])
    have hx_not : x ∉ l := fun hx ↦
      (List.nodup_append.mp hl).2.2 x hx x (by simp) rfl
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih hl_nodup]
    let B := MvPolynomial.minimalMonomialFinset I
    let J := Ideal.span ((fun α ↦ MvPolynomial.monomial (compressOnList B l α) (1 : K)) ''
      MvPolynomial.minimalMonomialExponents I)
    have hJ : MvPolynomial.IsMonomialIdeal J := by
      dsimp only [J]; rw [← Set.image_image (g := fun β ↦ MvPolynomial.monomial β (1 : K))]
      exact MvPolynomial.isMonomialIdeal_span_monomial_image _
    have hJ_min : MvPolynomial.minimalMonomialExponents J =
        (compressOnList B l) '' MvPolynomial.minimalMonomialExponents I := by
      symm
      refine hJ.eq_minimalMonomialExponents_iff.mpr ⟨?_, ?_⟩
      · rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩ hne hle
        exact MvPolynomial.isAntichain_minimalMonomialExponents I hα hβ
          (fun h ↦ hne (congrArg (compressOnList B l) h))
          ((compressOnList_le_iff B l ((MvPolynomial.mem_minimalMonomialFinset_iff).mpr hα)).mp hle)
      · dsimp only [J]; rw [Set.image_image]
    have hset : (MvPolynomial.minimalMonomialFinset J : Set (σ →₀ ℕ)) =
        (compressOnList B l) '' (B : Set (σ →₀ ℕ)) := by
      rw [MvPolynomial.coe_minimalMonomialFinset, hJ_min, MvPolynomial.coe_minimalMonomialFinset]
    change canonicalFormIdealAt K x J = _
    rw [canonicalFormIdealAt_def, hJ_min, Set.image_image]
    congr 1; refine Set.image_congr fun α _ ↦ ?_
    rw [compressExponentAt_compressOnList_set _ B l hx_not hset α]

/-- Sequential coordinate compression across any duplicate-free list `l` covering `σ` computes
`canonicalFormIdeal K I` for any monomial ideal `I`. -/
theorem canonicalFormIdeal_eq_foldl {I : Ideal (MvPolynomial σ K)}
    (hI : MvPolynomial.IsMonomialIdeal I) (l : List σ) (hl : l.Nodup) (hcov : ∀ x : σ, x ∈ l) :
    canonicalFormIdeal K I = l.foldl (fun J x ↦ canonicalFormIdealAt K x J) I := by
  classical
  rw [foldl_canonicalFormIdealAt_eq I hI l hl, canonicalFormIdeal_def]
  congr 1; refine Set.image_congr fun α _ ↦ ?_
  rw [compressOnList_univ _ l hcov α]

private lemma foldl_canonicalFormFactorAt_eq [DecidableEq σ] (I J : Ideal (MvPolynomial σ K))
    (hI : MvPolynomial.IsMonomialIdeal I) (hJ : MvPolynomial.IsMonomialIdeal J) :
    ∀ (l : List σ), l.Nodup →
      l.foldl (fun p x ↦ canonicalFormFactorAt K x p.1 p.2) (I, J) =
        (Ideal.span ((fun α ↦ MvPolynomial.monomial
            (compressOnList (by classical exact
              MvPolynomial.minimalMonomialFinset I ∪ MvPolynomial.minimalMonomialFinset J) l α)
            (1 : K)) '' MvPolynomial.minimalMonomialExponents I),
          Ideal.span ((fun α ↦ MvPolynomial.monomial
            (compressOnList (by classical exact
              MvPolynomial.minimalMonomialFinset I ∪ MvPolynomial.minimalMonomialFinset J) l α)
            (1 : K)) '' MvPolynomial.minimalMonomialExponents J)) := by
  classical
  intro l hl
  let B := MvPolynomial.minimalMonomialFinset I ∪ MvPolynomial.minimalMonomialFinset J
  induction l using List.reverseRecOn with
  | nil =>
    rw [List.foldl_nil, Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · conv_lhs => rw [hI.eq_span_minimalMonomialExponents]
      congr 1; refine Set.image_congr fun α _ ↦ ?_; rw [compressOnList_nil]
    · conv_lhs => rw [hJ.eq_span_minimalMonomialExponents]
      congr 1; refine Set.image_congr fun α _ ↦ ?_; rw [compressOnList_nil]
  | append_singleton l x ih =>
    have hl_nodup : l.Nodup := hl.sublist (List.sublist_append_left l [x])
    have hx_not : x ∉ l := fun hx ↦
      (List.nodup_append.mp hl).2.2 x hx x (by simp) rfl
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih hl_nodup]
    let I' := Ideal.span ((fun α ↦ MvPolynomial.monomial (compressOnList B l α) (1 : K)) ''
      MvPolynomial.minimalMonomialExponents I)
    let J' := Ideal.span ((fun α ↦ MvPolynomial.monomial (compressOnList B l α) (1 : K)) ''
      MvPolynomial.minimalMonomialExponents J)
    have hI' : MvPolynomial.IsMonomialIdeal I' := by
      dsimp only [I']; rw [← Set.image_image (g := fun β ↦ MvPolynomial.monomial β (1 : K))]
      exact MvPolynomial.isMonomialIdeal_span_monomial_image _
    have hJ' : MvPolynomial.IsMonomialIdeal J' := by
      dsimp only [J']; rw [← Set.image_image (g := fun β ↦ MvPolynomial.monomial β (1 : K))]
      exact MvPolynomial.isMonomialIdeal_span_monomial_image _
    have hI'_min : MvPolynomial.minimalMonomialExponents I' =
        (compressOnList B l) '' MvPolynomial.minimalMonomialExponents I := by
      symm; refine hI'.eq_minimalMonomialExponents_iff.mpr ⟨?_, ?_⟩
      · rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩ hne hle
        exact MvPolynomial.isAntichain_minimalMonomialExponents I hα hβ
          (fun h ↦ hne (congrArg (compressOnList B l) h))
          ((compressOnList_le_iff B l (Finset.mem_union_left _
            ((MvPolynomial.mem_minimalMonomialFinset_iff).mpr hα))).mp hle)
      · dsimp only [I']; rw [Set.image_image]
    have hJ'_min : MvPolynomial.minimalMonomialExponents J' =
        (compressOnList B l) '' MvPolynomial.minimalMonomialExponents J := by
      symm; refine hJ'.eq_minimalMonomialExponents_iff.mpr ⟨?_, ?_⟩
      · rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩ hne hle
        exact MvPolynomial.isAntichain_minimalMonomialExponents J hα hβ
          (fun h ↦ hne (congrArg (compressOnList B l) h))
          ((compressOnList_le_iff B l (Finset.mem_union_right _
            ((MvPolynomial.mem_minimalMonomialFinset_iff).mpr hα))).mp hle)
      · dsimp only [J']; rw [Set.image_image]
    have hstep : canonicalFormFactorAt K x I' J' =
        (Ideal.span ((fun α ↦ MvPolynomial.monomial (compressOnList B (l ++ [x]) α) (1 : K)) ''
            MvPolynomial.minimalMonomialExponents I),
          Ideal.span ((fun α ↦ MvPolynomial.monomial (compressOnList B (l ++ [x]) α) (1 : K)) ''
            MvPolynomial.minimalMonomialExponents J)) := by
      rw [canonicalFormFactorAt_def]
      dsimp only
      rw [hI'_min, hJ'_min, Set.image_image, Set.image_image, Prod.mk.injEq]
      refine ⟨?_, ?_⟩
      · congr 1; refine Set.image_congr fun α _ ↦ ?_
        refine congrArg (fun γ ↦ MvPolynomial.monomial γ (1 : K))
          (compressExponentAt_compressOnList_set _ B l hx_not ?_ α)
        simp only [Finset.coe_union, MvPolynomial.coe_minimalMonomialFinset, hI'_min, hJ'_min,
          ← Set.image_union, B]
      · congr 1; refine Set.image_congr fun α _ ↦ ?_
        refine congrArg (fun γ ↦ MvPolynomial.monomial γ (1 : K))
          (compressExponentAt_compressOnList_set _ B l hx_not ?_ α)
        simp only [Finset.coe_union, MvPolynomial.coe_minimalMonomialFinset, hI'_min, hJ'_min,
          ← Set.image_union, B]
    exact hstep

/-- Sequential coordinate compression across any duplicate-free list `l` covering `σ` computes
`canonicalFormFactor K I J` for monomial ideals `I, J`. -/
theorem canonicalFormFactor_eq_foldl {I J : Ideal (MvPolynomial σ K)}
    (hI : MvPolynomial.IsMonomialIdeal I) (hJ : MvPolynomial.IsMonomialIdeal J)
    (l : List σ) (hl : l.Nodup) (hcov : ∀ x : σ, x ∈ l) :
    canonicalFormFactor K I J = l.foldl (fun p x ↦ canonicalFormFactorAt K x p.1 p.2) (I, J) := by
  classical
  have hfold := foldl_canonicalFormFactorAt_eq I J hI hJ l hl
  rw [hfold, canonicalFormFactor_def]
  dsimp only
  rw [Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · congr 1; refine Set.image_congr fun α _ ↦ ?_
    rw [compressOnList_univ _ l hcov α]
  · congr 1; refine Set.image_congr fun α _ ↦ ?_
    rw [compressOnList_univ _ l hcov α]

end Nontrivial

end CanonicalFormProperties

end CanonicalFormOperators

end Papers.arxiv_1402_5826
