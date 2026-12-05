module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Popescu, "Depth and Stanley Depth of
   the Canonical Form of a factor of monomial ideals", arXiv:1402.5826,
   https://arxiv.org/abs/1402.5826. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1402_5826.MonomialFactor
public import Papers.arxiv_1402_5826.ShiftAndReduction

/-!
# Stanley Depth Invariance under Threshold Shifts, Gap Reductions, and Canonical Form

Combinatorial invariance of Stanley depth `MvPolynomial.stanleyDepth` on monomial factors `I / J`
(`Papers.arxiv_1402_5826.MonomialFactor`) under arbitrary-threshold variable shifts
`shiftIdealAt`, gap reductions `reduceGapIdealAt`, and single-variable or global canonical form
operators `canonicalFormFactorAt`, `canonicalFormFactor`, and `canonicalFormIdeal`:

1. **Right adjoint `unshiftThresholdAt` and arbitrary-threshold upper-set / intersection laws**:
   `unshiftThresholdAt` as the right adjoint to `shiftExponentAt` for positive thresholds `1 ≤ k`,
   unconditional upper-set characterizations for both `k = 0` and `1 ≤ k`, the `k = 0`
   multiplication formula `shiftIdealAt K x 0 I = Ideal.span {X x} * I`, and binary intersection
   commutativity `shiftIdealAt_inf_all` for all thresholds `k : ℕ`.
2. **Threshold-shift invariance of Stanley depth**:
   `stanleyDepth_monomialFactor_shiftIdealAt` establishing
   `stanleyDepth (monomialFactorPiece K (shiftIdealAt K x k I) (shiftIdealAt K x k J)) =
   stanleyDepth (monomialFactorPiece K I J)` for all `k : ℕ` via bijective and splitting/filtering
   transfers of exponent cone partitions.
3. **Gap-reduction invariance of Stanley depth**:
   `stanleyDepth_monomialFactor_reduceGapIdealAt`, the minimal-exponent substitution formula
   `reduceGapExponentAt_eq_of_hasFactorTypeAt_gap`, and
   `stanleyDepth_monomialFactor_of_hasFactorTypeAt_gap`.
4. **Canonical-form invariance of Stanley depth**:
   `stanleyDepth_monomialFactor_canonicalFormFactorAt`,
   `stanleyDepth_monomialFactor_canonicalFormFactor`, and `stanleyDepth_canonicalFormIdeal`.

## Main declarations

- `Papers.arxiv_1402_5826.unshiftThresholdAt`,
  `Papers.arxiv_1402_5826.unshiftThresholdAt_shiftExponentAt`,
  `Papers.arxiv_1402_5826.shiftExponentAt_le_iff_le_unshiftThresholdAt`,
  `Papers.arxiv_1402_5826.mem_monomialUpperSet_shiftIdealAt_iff_unshiftThresholdAt`,
  `Papers.arxiv_1402_5826.shiftIdealAt_zero_eq_span_X_mul`,
  `Papers.arxiv_1402_5826.mem_monomialUpperSet_shiftIdealAt_zero_iff`,
  `Papers.arxiv_1402_5826.shiftIdealAt_inf_all`: right adjoint to `shiftExponentAt` and
  arbitrary-threshold upper-set / intersection formulas.
- `Papers.arxiv_1402_5826.stanleyDepth_monomialFactor_shiftIdealAt`: invariance of `stanleyDepth`
  on `I / J` under `shiftIdealAt K x k` for every `k : ℕ`.
- `Papers.arxiv_1402_5826.stanleyDepth_monomialFactor_reduceGapIdealAt`,
  `Papers.arxiv_1402_5826.reduceGapExponentAt_eq_of_hasFactorTypeAt_gap`,
  `Papers.arxiv_1402_5826.stanleyDepth_monomialFactor_of_hasFactorTypeAt_gap`: gap-reduction
  substitution formula and `stanleyDepth` invariance.
- `Papers.arxiv_1402_5826.stanleyDepth_monomialFactor_canonicalFormFactorAt`,
  `Papers.arxiv_1402_5826.stanleyDepth_monomialFactor_canonicalFormFactor`,
  `Papers.arxiv_1402_5826.stanleyDepth_canonicalFormIdeal`: invariance of `stanleyDepth` under
  canonical form operators.

## Source correspondence

Cites `main.tex` (`arXiv:1402.5826`):

- Proposition 1 (lines 151–153): `Papers.arxiv_1402_5826.unshiftThresholdAt`,
  `Papers.arxiv_1402_5826.shiftExponentAt_le_iff_le_unshiftThresholdAt`,
  `Papers.arxiv_1402_5826.mem_monomialUpperSet_shiftIdealAt_iff_unshiftThresholdAt`,
  `Papers.arxiv_1402_5826.shiftIdealAt_zero_eq_span_X_mul`,
  `Papers.arxiv_1402_5826.shiftIdealAt_inf_all`,
  `Papers.arxiv_1402_5826.stanleyDepth_monomialFactor_shiftIdealAt`.
- Lemma 1 (lines 227–230): `Papers.arxiv_1402_5826.stanleyDepth_monomialFactor_reduceGapIdealAt`,
  `Papers.arxiv_1402_5826.reduceGapExponentAt_eq_of_hasFactorTypeAt_gap`,
  `Papers.arxiv_1402_5826.stanleyDepth_monomialFactor_of_hasFactorTypeAt_gap`.
- Theorem 1 (lines 221–223):
  `Papers.arxiv_1402_5826.stanleyDepth_monomialFactor_canonicalFormFactorAt`,
  `Papers.arxiv_1402_5826.stanleyDepth_monomialFactor_canonicalFormFactor`,
  `Papers.arxiv_1402_5826.stanleyDepth_canonicalFormIdeal`.
-/

@[expose] public section

namespace Papers.arxiv_1402_5826

open MvPolynomial

/-! ### 1. Right adjoint `unshiftThresholdAt` and arbitrary-threshold upper-set / inf laws -/

section UnshiftThreshold

/-- Right adjoint to `shiftExponentAt x k` on `(σ →₀ ℕ)` (for `1 ≤ k`):
decrements `β x` by `1` whenever `k ≤ β x`, and leaves `β x` unchanged when `β x < k`. -/
noncomputable def unshiftThresholdAt {σ : Type*} (x : σ) (k : ℕ) (β : σ →₀ ℕ) : σ →₀ ℕ :=
  β.update x (if k ≤ β x then β x - 1 else β x)

/-- Definitional unfolding of `Papers.arxiv_1402_5826.unshiftThresholdAt`. -/
lemma unshiftThresholdAt_def {σ : Type*} (x : σ) (k : ℕ) (β : σ →₀ ℕ) :
    unshiftThresholdAt x k β = β.update x (if k ≤ β x then β x - 1 else β x) := rfl

@[simp, grind =]
lemma unshiftThresholdAt_apply_same {σ : Type*} (x : σ) (k : ℕ) (β : σ →₀ ℕ) :
    unshiftThresholdAt x k β x = if k ≤ β x then β x - 1 else β x := by
  classical
  rw [unshiftThresholdAt_def, Finsupp.update_apply, ite_eq_left rfl]

@[simp, grind =]
lemma unshiftThresholdAt_apply_ne {σ : Type*} {x y : σ} (k : ℕ) (β : σ →₀ ℕ) (hyx : y ≠ x) :
    unshiftThresholdAt x k β y = β y := by
  classical
  rw [unshiftThresholdAt_def, Finsupp.update_apply, ite_eq_right hyx]

/-- `unshiftThresholdAt x k` is a left inverse to `shiftExponentAt x k` for every `k : ℕ`. -/
@[simp, grind =]
theorem unshiftThresholdAt_shiftExponentAt {σ : Type*} (x : σ) (k : ℕ) (α : σ →₀ ℕ) :
    unshiftThresholdAt x k (shiftExponentAt x k α) = α := by
  ext y
  by_cases hyx : y = x
  · subst hyx
    rw [unshiftThresholdAt_apply_same, shiftExponentAt_apply_same]
    split_ifs <;> omega
  · rw [unshiftThresholdAt_apply_ne _ _ hyx, shiftExponentAt_apply_ne _ _ hyx]

/-- Galois connection between `shiftExponentAt x k` and `unshiftThresholdAt x k` for `1 ≤ k`:
`shiftExponentAt x k α ≤ β ↔ α ≤ unshiftThresholdAt x k β` for all `α β : σ →₀ ℕ`. -/
theorem shiftExponentAt_le_iff_le_unshiftThresholdAt {σ : Type*} {x : σ} {k : ℕ} (hk : 1 ≤ k)
    (α β : σ →₀ ℕ) :
    shiftExponentAt x k α ≤ β ↔ α ≤ unshiftThresholdAt x k β := by
  refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
  · by_cases hyx : y = x
    · subst hyx
      have hx := h y
      rw [shiftExponentAt_apply_same] at hx
      rw [unshiftThresholdAt_apply_same]
      split_ifs at hx ⊢ <;> omega
    · have hy := h y
      rw [shiftExponentAt_apply_ne k α hyx] at hy
      rwa [unshiftThresholdAt_apply_ne k β hyx]
  · by_cases hyx : y = x
    · subst hyx
      have hx := h y
      rw [unshiftThresholdAt_apply_same] at hx
      rw [shiftExponentAt_apply_same]
      split_ifs at hx ⊢ <;> omega
    · have hy := h y
      rw [unshiftThresholdAt_apply_ne k β hyx] at hy
      rwa [shiftExponentAt_apply_ne k α hyx]

private lemma add_single_one_apply_same {σ : Type*} (x : σ) (α : σ →₀ ℕ) :
    (α + Finsupp.single x (1 : ℕ)) x = α x + 1 := by
  rw [Finsupp.add_apply, Finsupp.single_eq_same]

private lemma add_single_one_apply_ne {σ : Type*} {x y : σ} (α : σ →₀ ℕ) (hyx : y ≠ x) :
    (α + Finsupp.single x (1 : ℕ)) y = α y := by
  rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hyx, add_zero]

private lemma sub_single_one_apply_same {σ : Type*} (x : σ) (β : σ →₀ ℕ) :
    (β - Finsupp.single x (1 : ℕ)) x = β x - 1 := by
  rw [Finsupp.tsub_apply, Finsupp.single_eq_same]

private lemma sub_single_one_apply_ne {σ : Type*} {x y : σ} (β : σ →₀ ℕ) (hyx : y ≠ x) :
    (β - Finsupp.single x (1 : ℕ)) y = β y := by
  rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hyx, Nat.sub_zero]

private lemma add_sub_single_one_eq {σ : Type*} (x : σ) (γ : σ →₀ ℕ) :
    γ + Finsupp.single x (1 : ℕ) - Finsupp.single x (1 : ℕ) = γ := by
  ext y
  by_cases hyx : y = x
  · subst hyx
    rw [sub_single_one_apply_same, add_single_one_apply_same, Nat.add_sub_cancel]
  · rw [sub_single_one_apply_ne _ hyx, add_single_one_apply_ne _ hyx]

private lemma shiftExponentAt_zero_eq_single_add {σ : Type*} (x : σ) (α : σ →₀ ℕ) :
    shiftExponentAt x 0 α = Finsupp.single x 1 + α := by
  ext y
  by_cases hyx : y = x
  · subst hyx
    rw [shiftExponentAt_apply_same, ite_eq_left (Nat.zero_le _),
      add_comm (Finsupp.single y (1 : ℕ)) α, add_single_one_apply_same]
  · rw [shiftExponentAt_apply_ne _ _ hyx, add_comm (Finsupp.single x (1 : ℕ)) α,
      add_single_one_apply_ne _ hyx]

private lemma shiftExponentAt_zero_le_iff {σ : Type*} (x : σ) (α β : σ →₀ ℕ) :
    shiftExponentAt x 0 α ≤ β ↔ 1 ≤ β x ∧ α ≤ β - Finsupp.single x 1 := by
  refine ⟨fun h ↦ ⟨?_, fun y ↦ ?_⟩, fun ⟨hβx, hle⟩ y ↦ ?_⟩
  · have hx := h x
    rw [shiftExponentAt_apply_same, ite_eq_left (Nat.zero_le _)] at hx
    omega
  · by_cases hyx : y = x
    · subst hyx
      have hx := h y
      rw [shiftExponentAt_apply_same, ite_eq_left (Nat.zero_le _)] at hx
      rw [sub_single_one_apply_same]
      omega
    · have hy := h y
      rw [shiftExponentAt_apply_ne 0 α hyx] at hy
      rwa [sub_single_one_apply_ne β hyx]
  · by_cases hyx : y = x
    · subst hyx
      have hx := hle y
      rw [sub_single_one_apply_same] at hx
      rw [shiftExponentAt_apply_same, ite_eq_left (Nat.zero_le _)]
      omega
    · have hy := hle y
      rw [sub_single_one_apply_ne β hyx] at hy
      rwa [shiftExponentAt_apply_ne 0 α hyx]

section Semiring

variable {K σ : Type*} [CommSemiring K]

/-- For `1 ≤ k`, `β` belongs to `monomialUpperSet (shiftIdealAt K x k I)` if and only if
`unshiftThresholdAt x k β` belongs to `monomialUpperSet I`. -/
theorem mem_monomialUpperSet_shiftIdealAt_iff_unshiftThresholdAt {x : σ} {k : ℕ} (hk : 1 ≤ k)
    (I : Ideal (MvPolynomial σ K)) (β : σ →₀ ℕ) :
    β ∈ MvPolynomial.monomialUpperSet (shiftIdealAt K x k I) ↔
      unshiftThresholdAt x k β ∈ MvPolynomial.monomialUpperSet I := by
  rcases subsingleton_or_nontrivial K with _ | _
  · have h1 : (1 : K) = 0 := Subsingleton.elim 1 0
    simp only [MvPolynomial.mem_monomialUpperSet_iff, h1, MvPolynomial.monomial_zero,
      Submodule.zero_mem]
  · rw [mem_monomialUpperSet_shiftIdealAt_iff]
    constructor
    · rintro ⟨α, hα, hle⟩
      exact (MvPolynomial.monomialUpperSet I).upper
        ((shiftExponentAt_le_iff_le_unshiftThresholdAt hk α β).mp hle)
        (MvPolynomial.minimalMonomialExponents_subset_monomialUpperSet I hα)
    · intro hmem
      obtain ⟨α, hα, hle⟩ := MvPolynomial.exists_minimalMonomialExponents_le hmem
      exact ⟨α, hα, (shiftExponentAt_le_iff_le_unshiftThresholdAt hk α β).mpr hle⟩

/-- At threshold `0`, shifting a monomial ideal `I` at `x` multiplies `I` by `Ideal.span {X x}`. -/
theorem shiftIdealAt_zero_eq_span_X_mul (x : σ) {I : Ideal (MvPolynomial σ K)}
    (hI : MvPolynomial.IsMonomialIdeal I) :
    shiftIdealAt K x 0 I = Ideal.span {MvPolynomial.X x} * I := by
  have hX : ({MvPolynomial.X x} : Set (MvPolynomial σ K)) =
      (fun α : σ →₀ ℕ ↦ MvPolynomial.monomial α (1 : K)) '' {Finsupp.single x 1} := by
    rw [Set.image_singleton]
    have hpow : (MvPolynomial.X x : MvPolynomial σ K) ^ 1 =
        MvPolynomial.monomial (Finsupp.single x 1) (1 : K) := MvPolynomial.X_pow_eq_monomial
    rw [pow_one] at hpow
    rw [hpow]
  conv_rhs => rw [hX, hI.eq_span_minimalMonomialExponents]
  rw [MvPolynomial.span_monomial_image_mul_span_monomial_image, shiftIdealAt_def,
    ← Set.image_image (g := fun γ ↦ MvPolynomial.monomial γ (1 : K))]
  congr 2
  ext γ
  simp only [Set.mem_image, Set.mem_image2, Set.mem_singleton_iff, exists_eq_left]
  exact exists_congr fun α ↦ and_congr_right fun _ ↦ by rw [shiftExponentAt_zero_eq_single_add]

/-- Over a nontrivial commutative semiring, `β ∈ monomialUpperSet (shiftIdealAt K x 0 I)` iff
`1 ≤ β x` and `β - Finsupp.single x 1 ∈ monomialUpperSet I`. -/
theorem mem_monomialUpperSet_shiftIdealAt_zero_iff [Nontrivial K] (x : σ)
    (I : Ideal (MvPolynomial σ K)) (β : σ →₀ ℕ) :
    β ∈ MvPolynomial.monomialUpperSet (shiftIdealAt K x 0 I) ↔
      1 ≤ β x ∧ β - Finsupp.single x 1 ∈ MvPolynomial.monomialUpperSet I := by
  rw [mem_monomialUpperSet_shiftIdealAt_iff]
  constructor
  · rintro ⟨α, hα, hle⟩
    obtain ⟨hβx, hαβ⟩ := (shiftExponentAt_zero_le_iff x α β).mp hle
    exact ⟨hβx, (MvPolynomial.monomialUpperSet I).upper hαβ
      (MvPolynomial.minimalMonomialExponents_subset_monomialUpperSet I hα)⟩
  · rintro ⟨hβx, hmem⟩
    obtain ⟨α, hα, hαβ⟩ := MvPolynomial.exists_minimalMonomialExponents_le hmem
    exact ⟨α, hα, (shiftExponentAt_zero_le_iff x α β).mpr ⟨hβx, hαβ⟩⟩

/-- `shiftIdealAt` commutes with binary intersection of ideals for every variable `x` and every
threshold `k : ℕ` (with no gap restriction on `k`). -/
theorem shiftIdealAt_inf_all (x : σ) (k : ℕ) (I J : Ideal (MvPolynomial σ K)) :
    shiftIdealAt K x k (I ⊓ J) = shiftIdealAt K x k I ⊓ shiftIdealAt K x k J := by
  rcases subsingleton_or_nontrivial K with _ | _
  · have : Subsingleton (MvPolynomial σ K) := inferInstance
    exact Subsingleton.elim _ _
  · refine ((isMonomialIdeal_shiftIdealAt x k (I ⊓ J)).ext_iff
      ((isMonomialIdeal_shiftIdealAt x k I).inf (isMonomialIdeal_shiftIdealAt x k J))).mpr
      fun β ↦ ?_
    rw [← MvPolynomial.mem_monomialUpperSet_iff, ← MvPolynomial.mem_monomialUpperSet_iff,
      MvPolynomial.monomialUpperSet_inf, UpperSet.mem_sup_iff]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [mem_monomialUpperSet_shiftIdealAt_zero_iff,
        mem_monomialUpperSet_shiftIdealAt_zero_iff,
        mem_monomialUpperSet_shiftIdealAt_zero_iff,
        MvPolynomial.monomialUpperSet_inf, UpperSet.mem_sup_iff]
      tauto
    · rw [mem_monomialUpperSet_shiftIdealAt_iff_unshiftThresholdAt hk,
        mem_monomialUpperSet_shiftIdealAt_iff_unshiftThresholdAt hk,
        mem_monomialUpperSet_shiftIdealAt_iff_unshiftThresholdAt hk,
        MvPolynomial.monomialUpperSet_inf, UpperSet.mem_sup_iff]

end Semiring

end UnshiftThreshold

/-! ### 2. Threshold-shift invariance of Stanley depth -/

section StanleyDepthShift

private lemma exists_fin_conePartition_of_fintype {σ : Type*} {E : Set (σ →₀ ℕ)}
    {r : ℕ} (Z₀ : Fin r → Finset σ) {ι : Type*} [Finite ι]
    (α' : ι → (σ →₀ ℕ)) (Z' : ι → Finset σ)
    (hmem : ∀ (idx : ι) (γ : σ →₀ ℕ), MvPolynomial.MemExponentCone (α' idx) (Z' idx) γ → γ ∈ E)
    (huniq : ∀ γ ∈ E, ∃! idx : ι, MvPolynomial.MemExponentCone (α' idx) (Z' idx) γ)
    (hZ : ∀ idx : ι, ∃ i : Fin r, Z' idx = Z₀ i) :
    ∃ (r' : ℕ) (α'' : Fin r' → (σ →₀ ℕ)) (Z'' : Fin r' → Finset σ),
      MvPolynomial.IsExponentConePartition E α'' Z'' ∧
        MvPolynomial.decompStanleyDepth Z₀ ≤ MvPolynomial.decompStanleyDepth Z'' := by
  have : Fintype ι := Fintype.ofFinite ι
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, fun j ↦ α' (e j), fun j ↦ Z' (e j), ?_, ?_⟩
  · rw [MvPolynomial.isExponentConePartition_iff]
    refine ⟨fun j γ h ↦ hmem (e j) γ h, fun γ hγ ↦ ?_⟩
    obtain ⟨idx₀, h₀, huniq₀⟩ := huniq γ hγ
    refine ⟨e.symm idx₀, ?_, fun j hj ↦ ?_⟩
    · simpa only [Equiv.apply_symm_apply] using h₀
    · exact e.injective ((huniq₀ (e j) hj).trans (e.apply_symm_apply idx₀).symm)
  · rw [MvPolynomial.le_decompStanleyDepth_iff]
    intro j
    obtain ⟨i, hi⟩ := hZ (e j)
    rw [hi]
    exact (MvPolynomial.le_decompStanleyDepth_iff.mp le_rfl) i

private lemma memExponentCone_add_single_iff {σ : Type*} (x : σ) (α₀ : σ →₀ ℕ) (W : Finset σ)
    (β : σ →₀ ℕ) :
    MvPolynomial.MemExponentCone (α₀ + Finsupp.single x 1) W β ↔
      1 ≤ β x ∧ MvPolynomial.MemExponentCone α₀ W (β - Finsupp.single x 1) := by
  rw [MvPolynomial.memExponentCone_iff, MvPolynomial.memExponentCone_iff]
  refine ⟨fun ⟨hle, hsupp⟩ ↦ ⟨?_, fun y ↦ ?_, fun y hlt ↦ hsupp y ?_⟩,
    fun ⟨hβx, hle, hsupp⟩ ↦ ⟨fun y ↦ ?_, fun y hlt ↦ hsupp y ?_⟩⟩
  · have hx := hle x
    rw [add_single_one_apply_same] at hx
    omega
  · by_cases hyx : y = x
    · subst hyx
      have hx := hle y
      rw [add_single_one_apply_same] at hx
      rw [sub_single_one_apply_same]
      omega
    · have hy := hle y
      rw [add_single_one_apply_ne α₀ hyx] at hy
      rwa [sub_single_one_apply_ne β hyx]
  · by_cases hyx : y = x
    · subst hyx
      have hx := hle y
      rw [add_single_one_apply_same] at hx ⊢
      rw [sub_single_one_apply_same] at hlt
      omega
    · rw [add_single_one_apply_ne α₀ hyx]
      rwa [sub_single_one_apply_ne β hyx] at hlt
  · by_cases hyx : y = x
    · subst hyx
      have hx := hle y
      rw [sub_single_one_apply_same] at hx
      rw [add_single_one_apply_same]
      omega
    · have hy := hle y
      rw [sub_single_one_apply_ne β hyx] at hy
      rwa [add_single_one_apply_ne α₀ hyx]
  · by_cases hyx : y = x
    · subst hyx
      rw [add_single_one_apply_same] at hlt
      rw [sub_single_one_apply_same]
      omega
    · rw [add_single_one_apply_ne α₀ hyx] at hlt
      rwa [sub_single_one_apply_ne β hyx]

private lemma conePartition_shift_zero_forward {σ : Type*} (x : σ) {E : Set (σ →₀ ℕ)}
    {r : ℕ} {α : Fin r → (σ →₀ ℕ)} {Z : Fin r → Finset σ}
    (hP : MvPolynomial.IsExponentConePartition E α Z) :
    MvPolynomial.IsExponentConePartition
      {β : σ →₀ ℕ | 1 ≤ β x ∧ β - Finsupp.single x 1 ∈ E}
      (fun i ↦ α i + Finsupp.single x 1) Z := by
  rw [MvPolynomial.isExponentConePartition_iff] at hP ⊢
  refine ⟨fun i β hcone ↦ ?_, fun β ⟨hβx, hβE⟩ ↦ ?_⟩
  · obtain ⟨hβx, hcone'⟩ := (memExponentCone_add_single_iff x (α i) (Z i) β).mp hcone
    exact ⟨hβx, hP.1 i _ hcone'⟩
  · obtain ⟨i₀, hi₀, huniq⟩ := hP.2 (β - Finsupp.single x 1) hβE
    refine ⟨i₀, (memExponentCone_add_single_iff x (α i₀) (Z i₀) β).mpr ⟨hβx, hi₀⟩,
      fun i hi ↦ huniq i ((memExponentCone_add_single_iff x (α i) (Z i) β).mp hi).2⟩

private lemma sub_add_single_one_eq {σ : Type*} {x : σ} {β : σ →₀ ℕ} (hβx : 1 ≤ β x) :
    β - Finsupp.single x 1 + Finsupp.single x 1 = β := by
  ext y
  by_cases hyx : y = x
  · subst hyx
    rw [add_single_one_apply_same, sub_single_one_apply_same]
    omega
  · rw [add_single_one_apply_ne _ hyx, sub_single_one_apply_ne _ hyx]

private lemma conePartition_shift_zero_backward {σ : Type*} (x : σ) {E : Set (σ →₀ ℕ)}
    {r : ℕ} {β : Fin r → (σ →₀ ℕ)} {Z : Fin r → Finset σ}
    (hP : MvPolynomial.IsExponentConePartition
      {δ : σ →₀ ℕ | 1 ≤ δ x ∧ δ - Finsupp.single x 1 ∈ E} β Z) :
    MvPolynomial.IsExponentConePartition E (fun i ↦ β i - Finsupp.single x 1) Z := by
  have hβ_eq : ∀ i : Fin r, β i - Finsupp.single x 1 + Finsupp.single x 1 = β i :=
    fun i ↦ sub_add_single_one_eq (hP.alpha_mem i).1
  rw [MvPolynomial.isExponentConePartition_iff] at hP ⊢
  refine ⟨fun i γ hcone ↦ ?_, fun γ hγE ↦ ?_⟩
  · have hpos : 1 ≤ (γ + Finsupp.single x (1 : ℕ)) x := by
      rw [add_single_one_apply_same]; omega
    have hcone' : MvPolynomial.MemExponentCone (β i) (Z i) (γ + Finsupp.single x 1) := by
      rw [← hβ_eq i, memExponentCone_add_single_iff, add_sub_single_one_eq]
      exact ⟨hpos, hcone⟩
    have hmem := hP.1 i (γ + Finsupp.single x 1) hcone'
    simpa only [Set.mem_ofPred_eq, add_sub_single_one_eq] using hmem.2
  · have hpos : 1 ≤ (γ + Finsupp.single x (1 : ℕ)) x := by
      rw [add_single_one_apply_same]; omega
    have hmemE₀ : γ + Finsupp.single x 1 ∈
        {δ : σ →₀ ℕ | 1 ≤ δ x ∧ δ - Finsupp.single x 1 ∈ E} := by
      simp only [Set.mem_ofPred_eq, add_sub_single_one_eq]
      exact ⟨hpos, hγE⟩
    obtain ⟨i₀, hi₀, huniq⟩ := hP.2 (γ + Finsupp.single x 1) hmemE₀
    have hiff : ∀ i : Fin r,
        MvPolynomial.MemExponentCone (β i - Finsupp.single x 1) (Z i) γ ↔
          MvPolynomial.MemExponentCone (β i) (Z i) (γ + Finsupp.single x 1) := by
      intro i
      conv_rhs => rw [← hβ_eq i, memExponentCone_add_single_iff, add_sub_single_one_eq]
      exact ⟨fun h ↦ ⟨hpos, h⟩, fun h ↦ h.2⟩
    exact ⟨i₀, (hiff i₀).mpr hi₀, fun i hi ↦ huniq i ((hiff i).mp hi)⟩

private noncomputable def unshiftPreimageApex {σ : Type*} (x : σ) (k : ℕ)
    (α₀ : σ →₀ ℕ) : σ →₀ ℕ :=
  if k ≤ α₀ x then α₀ + Finsupp.single x 1 else α₀

private lemma unshiftPreimageApex_apply_same {σ : Type*} (x : σ) (k : ℕ) (α₀ : σ →₀ ℕ) :
    unshiftPreimageApex x k α₀ x = if k ≤ α₀ x then α₀ x + 1 else α₀ x := by
  dsimp only [unshiftPreimageApex]
  split_ifs
  · exact add_single_one_apply_same x α₀
  · rfl

private lemma unshiftPreimageApex_apply_ne {σ : Type*} {x y : σ} (k : ℕ) (α₀ : σ →₀ ℕ)
    (hyx : y ≠ x) :
    unshiftPreimageApex x k α₀ y = α₀ y := by
  dsimp only [unshiftPreimageApex]
  split_ifs
  · exact add_single_one_apply_ne α₀ hyx
  · rfl

private lemma memExponentCone_unshiftThresholdAt_iff_of_split {σ : Type*} {x : σ} {k : ℕ}
    (hk : 1 ≤ k) {α₀ : σ →₀ ℕ} {W : Finset σ} (hx : x ∉ W) (hα : α₀ x = k - 1)
    (β : σ →₀ ℕ) :
    MvPolynomial.MemExponentCone α₀ W (unshiftThresholdAt x k β) ↔
      MvPolynomial.MemExponentCone α₀ W β ∨
        MvPolynomial.MemExponentCone (α₀ + Finsupp.single x 1) W β := by
  rw [MvPolynomial.memExponentCone_iff, MvPolynomial.memExponentCone_iff,
    MvPolynomial.memExponentCone_iff]
  constructor
  · rintro ⟨hle, hsupp⟩
    have hx_le := hle x
    have hx_not_lt : ¬ α₀ x < unshiftThresholdAt x k β x := fun hlt ↦ hx (hsupp x hlt)
    have hx_eq : unshiftThresholdAt x k β x = k - 1 := by omega
    rw [unshiftThresholdAt_apply_same] at hx_eq
    by_cases hβk : k ≤ β x
    · right
      rw [ite_eq_left hβk] at hx_eq
      have hβx : β x = α₀ x + 1 := by omega
      refine ⟨fun y ↦ ?_, fun y hlt ↦ ?_⟩
      · by_cases hyx : y = x
        · subst hyx; rw [add_single_one_apply_same, hβx]
        · rw [add_single_one_apply_ne α₀ hyx]
          have hy := hle y
          rwa [unshiftThresholdAt_apply_ne k β hyx] at hy
      · by_cases hyx : y = x
        · subst hyx; rw [add_single_one_apply_same, hβx] at hlt; omega
        · rw [add_single_one_apply_ne α₀ hyx] at hlt
          exact hsupp y (by rwa [unshiftThresholdAt_apply_ne k β hyx])
    · left
      rw [ite_eq_right hβk] at hx_eq
      have hβx : β x = α₀ x := by omega
      refine ⟨fun y ↦ ?_, fun y hlt ↦ ?_⟩
      · by_cases hyx : y = x
        · subst hyx; rw [hβx]
        · have hy := hle y
          rwa [unshiftThresholdAt_apply_ne k β hyx] at hy
      · by_cases hyx : y = x
        · subst hyx; rw [hβx] at hlt; omega
        · exact hsupp y (by rwa [unshiftThresholdAt_apply_ne k β hyx])
  · rintro (⟨hle, hsupp⟩ | ⟨hle, hsupp⟩)
    · have hx_le := hle x
      have hx_not_lt : ¬ α₀ x < β x := fun hlt ↦ hx (hsupp x hlt)
      have hβx : β x = k - 1 := by omega
      refine ⟨fun y ↦ ?_, fun y hlt ↦ ?_⟩
      · by_cases hyx : y = x
        · subst hyx; rw [unshiftThresholdAt_apply_same]; split_ifs <;> omega
        · rw [unshiftThresholdAt_apply_ne k β hyx]; exact hle y
      · by_cases hyx : y = x
        · subst hyx; rw [unshiftThresholdAt_apply_same] at hlt; split_ifs at hlt <;> omega
        · rw [unshiftThresholdAt_apply_ne k β hyx] at hlt; exact hsupp y hlt
    · have hx_le := hle x
      rw [add_single_one_apply_same] at hx_le
      have hx_not_lt : ¬ α₀ x + 1 < β x := fun hlt ↦
        hx (hsupp x (by rwa [add_single_one_apply_same]))
      have hβx : β x = k := by omega
      refine ⟨fun y ↦ ?_, fun y hlt ↦ ?_⟩
      · by_cases hyx : y = x
        · subst hyx; rw [unshiftThresholdAt_apply_same]; split_ifs <;> omega
        · rw [unshiftThresholdAt_apply_ne k β hyx]
          have hy := hle y
          rwa [add_single_one_apply_ne α₀ hyx] at hy
      · by_cases hyx : y = x
        · subst hyx; rw [unshiftThresholdAt_apply_same] at hlt; split_ifs at hlt <;> omega
        · rw [unshiftThresholdAt_apply_ne k β hyx] at hlt
          exact hsupp y (by rwa [add_single_one_apply_ne α₀ hyx])

private lemma not_memExponentCone_both_of_notMem {σ : Type*} {x : σ} (α₀ : σ →₀ ℕ) {W : Finset σ}
    (hx : x ∉ W) (β : σ →₀ ℕ) :
    ¬ (MvPolynomial.MemExponentCone α₀ W β ∧
      MvPolynomial.MemExponentCone (α₀ + Finsupp.single x 1) W β) := by
  rintro ⟨h1, h2⟩
  rw [MvPolynomial.memExponentCone_iff] at h1 h2
  have hx_not_lt : ¬ α₀ x < β x := fun hlt ↦ hx (h1.2 x hlt)
  have hx_le2 := h2.1 x
  rw [add_single_one_apply_same] at hx_le2
  omega

private lemma memExponentCone_unshiftThresholdAt_iff_of_not_split {σ : Type*} {x : σ} {k : ℕ}
    (hk : 1 ≤ k) {α₀ : σ →₀ ℕ} {W : Finset σ} (hns : ¬ (x ∉ W ∧ α₀ x = k - 1))
    (β : σ →₀ ℕ) :
    MvPolynomial.MemExponentCone α₀ W (unshiftThresholdAt x k β) ↔
      MvPolynomial.MemExponentCone (unshiftPreimageApex x k α₀) W β := by
  rw [MvPolynomial.memExponentCone_iff, MvPolynomial.memExponentCone_iff]
  have hx_iff :
      (α₀ x ≤ unshiftThresholdAt x k β x ∧ (α₀ x < unshiftThresholdAt x k β x → x ∈ W)) ↔
        (unshiftPreimageApex x k α₀ x ≤ β x ∧
          (unshiftPreimageApex x k α₀ x < β x → x ∈ W)) := by
    rw [unshiftThresholdAt_apply_same, unshiftPreimageApex_apply_same]
    by_cases hxW : x ∈ W
    · simp only [hxW, imp_true_iff, and_true]
      split_ifs <;> omega
    · have hne : α₀ x ≠ k - 1 := fun heq ↦ hns ⟨hxW, heq⟩
      simp only [hxW, imp_false, not_lt]
      split_ifs <;> omega
  constructor
  · rintro ⟨hle, hsupp⟩
    have hx' := hx_iff.mp ⟨hle x, hsupp x⟩
    refine ⟨fun y ↦ ?_, fun y hlt ↦ ?_⟩
    · by_cases hyx : y = x
      · subst hyx; exact hx'.1
      · rw [unshiftPreimageApex_apply_ne k α₀ hyx]
        have hy := hle y
        rwa [unshiftThresholdAt_apply_ne k β hyx] at hy
    · by_cases hyx : y = x
      · subst hyx; exact hx'.2 hlt
      · rw [unshiftPreimageApex_apply_ne k α₀ hyx] at hlt
        exact hsupp y (by rwa [unshiftThresholdAt_apply_ne k β hyx])
  · rintro ⟨hle, hsupp⟩
    have hx' := hx_iff.mpr ⟨hle x, hsupp x⟩
    refine ⟨fun y ↦ ?_, fun y hlt ↦ ?_⟩
    · by_cases hyx : y = x
      · subst hyx; exact hx'.1
      · rw [unshiftThresholdAt_apply_ne k β hyx]
        have hy := hle y
        rwa [unshiftPreimageApex_apply_ne k α₀ hyx] at hy
    · by_cases hyx : y = x
      · subst hyx; exact hx'.2 hlt
      · rw [unshiftThresholdAt_apply_ne k β hyx] at hlt
        exact hsupp y (by rwa [unshiftPreimageApex_apply_ne k α₀ hyx])

private lemma exists_conePartition_unshiftThresholdAt_preimage {σ : Type*} {x : σ} {k : ℕ}
    (hk : 1 ≤ k) {E : Set (σ →₀ ℕ)} {r : ℕ} {α : Fin r → (σ →₀ ℕ)} {Z : Fin r → Finset σ}
    (hP : MvPolynomial.IsExponentConePartition E α Z) :
    ∃ (r' : ℕ) (α' : Fin r' → (σ →₀ ℕ)) (Z' : Fin r' → Finset σ),
      MvPolynomial.IsExponentConePartition
        {β : σ →₀ ℕ | unshiftThresholdAt x k β ∈ E} α' Z' ∧
      MvPolynomial.decompStanleyDepth Z ≤ MvPolynomial.decompStanleyDepth Z' := by
  classical
  let Split (i : Fin r) : Prop := x ∉ Z i ∧ α i x = k - 1
  let ι := ({i : Fin r // Split i} × Bool) ⊕ {i : Fin r // ¬ Split i}
  let baseIdx : ι → Fin r
    | Sum.inl (⟨i, _⟩, _) => i
    | Sum.inr ⟨i, _⟩ => i
  let α₁ : ι → (σ →₀ ℕ)
    | Sum.inl (⟨i, _⟩, false) => α i
    | Sum.inl (⟨i, _⟩, true) => α i + Finsupp.single x 1
    | Sum.inr ⟨i, _⟩ => unshiftPreimageApex x k (α i)
  let Z₁ : ι → Finset σ := fun idx ↦ Z (baseIdx idx)
  have hpush : ∀ (idx : ι) (β : σ →₀ ℕ),
      MvPolynomial.MemExponentCone (α₁ idx) (Z₁ idx) β →
        MvPolynomial.MemExponentCone (α (baseIdx idx)) (Z (baseIdx idx))
          (unshiftThresholdAt x k β) := by
    rintro (⟨⟨i, hi⟩, false | true⟩ | ⟨i, hi⟩) β hcone
    · exact (memExponentCone_unshiftThresholdAt_iff_of_split hk hi.1 hi.2 β).mpr (Or.inl hcone)
    · exact (memExponentCone_unshiftThresholdAt_iff_of_split hk hi.1 hi.2 β).mpr (Or.inr hcone)
    · exact (memExponentCone_unshiftThresholdAt_iff_of_not_split hk hi β).mpr hcone
  refine exists_fin_conePartition_of_fintype Z α₁ Z₁
    (fun idx β hcone ↦ hP.1 (baseIdx idx) _ (hpush idx β hcone)) (fun β hβE ↦ ?_)
    (fun idx ↦ ⟨baseIdx idx, rfl⟩)
  obtain ⟨i₀, hi₀, huniq⟩ := hP.2 (unshiftThresholdAt x k β) hβE
  by_cases hsp : Split i₀
  · have hdisj := not_memExponentCone_both_of_notMem (α i₀) hsp.1 β
    rcases (memExponentCone_unshiftThresholdAt_iff_of_split hk hsp.1 hsp.2 β).mp hi₀ with
      hleft | hright
    · refine ⟨Sum.inl (⟨i₀, hsp⟩, false), hleft, ?_⟩
      rintro (⟨⟨i, hi⟩, false | true⟩ | ⟨i, hi⟩) hcone
      · have heq : i = i₀ := huniq i (hpush (Sum.inl (⟨i, hi⟩, false)) β hcone)
        subst heq; rfl
      · have heq : i = i₀ := huniq i (hpush (Sum.inl (⟨i, hi⟩, true)) β hcone)
        subst heq; exact absurd ⟨hleft, hcone⟩ hdisj
      · have heq : i = i₀ := huniq i (hpush (Sum.inr ⟨i, hi⟩) β hcone)
        subst heq; exact absurd hsp hi
    · refine ⟨Sum.inl (⟨i₀, hsp⟩, true), hright, ?_⟩
      rintro (⟨⟨i, hi⟩, false | true⟩ | ⟨i, hi⟩) hcone
      · have heq : i = i₀ := huniq i (hpush (Sum.inl (⟨i, hi⟩, false)) β hcone)
        subst heq; exact absurd ⟨hcone, hright⟩ hdisj
      · have heq : i = i₀ := huniq i (hpush (Sum.inl (⟨i, hi⟩, true)) β hcone)
        subst heq; rfl
      · have heq : i = i₀ := huniq i (hpush (Sum.inr ⟨i, hi⟩) β hcone)
        subst heq; exact absurd hsp hi
  · have hcone₀ := (memExponentCone_unshiftThresholdAt_iff_of_not_split hk hsp β).mp hi₀
    refine ⟨Sum.inr ⟨i₀, hsp⟩, hcone₀, ?_⟩
    rintro (⟨⟨i, hi⟩, b⟩ | ⟨i, hi⟩) hcone
    · have heq : i = i₀ := huniq i (hpush (Sum.inl (⟨i, hi⟩, b)) β hcone)
      subst heq; exact absurd hi hsp
    · have heq : i = i₀ := huniq i (hpush (Sum.inr ⟨i, hi⟩) β hcone)
      subst heq; rfl

private noncomputable def shiftPreimageApex {σ : Type*} (x : σ) (k : ℕ)
    (β₀ : σ →₀ ℕ) : σ →₀ ℕ :=
  if k + 1 ≤ β₀ x then β₀ - Finsupp.single x 1 else β₀

private lemma shiftPreimageApex_apply_same {σ : Type*} (x : σ) (k : ℕ) (β₀ : σ →₀ ℕ) :
    shiftPreimageApex x k β₀ x = if k + 1 ≤ β₀ x then β₀ x - 1 else β₀ x := by
  dsimp only [shiftPreimageApex]
  split_ifs
  · exact sub_single_one_apply_same x β₀
  · rfl

private lemma shiftPreimageApex_apply_ne {σ : Type*} {x y : σ} (k : ℕ) (β₀ : σ →₀ ℕ)
    (hyx : y ≠ x) :
    shiftPreimageApex x k β₀ y = β₀ y := by
  dsimp only [shiftPreimageApex]
  split_ifs
  · exact sub_single_one_apply_ne β₀ hyx
  · rfl

private lemma not_memExponentCone_shiftExponentAt_of_drop {σ : Type*} {x : σ} {k : ℕ}
    {β₀ : σ →₀ ℕ} {U : Finset σ} (hx : x ∉ U) (hβ : β₀ x = k) (γ : σ →₀ ℕ) :
    ¬ MvPolynomial.MemExponentCone β₀ U (shiftExponentAt x k γ) := by
  rw [MvPolynomial.memExponentCone_iff]
  rintro ⟨hle, hsupp⟩
  have hx_le := hle x
  have hx_not_lt : ¬ β₀ x < shiftExponentAt x k γ x := fun hlt ↦ hx (hsupp x hlt)
  rw [shiftExponentAt_apply_same] at hx_le hx_not_lt
  split_ifs at hx_le hx_not_lt <;> omega

private lemma memExponentCone_shiftExponentAt_iff_of_not_drop {σ : Type*} {x : σ} (k : ℕ)
    {β₀ : σ →₀ ℕ} {U : Finset σ} (hnd : ¬ (x ∉ U ∧ β₀ x = k)) (γ : σ →₀ ℕ) :
    MvPolynomial.MemExponentCone β₀ U (shiftExponentAt x k γ) ↔
      MvPolynomial.MemExponentCone (shiftPreimageApex x k β₀) U γ := by
  rw [MvPolynomial.memExponentCone_iff, MvPolynomial.memExponentCone_iff]
  have hx_iff :
      (β₀ x ≤ shiftExponentAt x k γ x ∧ (β₀ x < shiftExponentAt x k γ x → x ∈ U)) ↔
        (shiftPreimageApex x k β₀ x ≤ γ x ∧ (shiftPreimageApex x k β₀ x < γ x → x ∈ U)) := by
    rw [shiftExponentAt_apply_same, shiftPreimageApex_apply_same]
    by_cases hxU : x ∈ U
    · simp only [hxU, imp_true_iff, and_true]
      split_ifs <;> omega
    · have hne : β₀ x ≠ k := fun heq ↦ hnd ⟨hxU, heq⟩
      simp only [hxU, imp_false, not_lt]
      split_ifs <;> omega
  constructor
  · rintro ⟨hle, hsupp⟩
    have hx' := hx_iff.mp ⟨hle x, hsupp x⟩
    refine ⟨fun y ↦ ?_, fun y hlt ↦ ?_⟩
    · by_cases hyx : y = x
      · subst hyx; exact hx'.1
      · rw [shiftPreimageApex_apply_ne k β₀ hyx]
        have hy := hle y
        rwa [shiftExponentAt_apply_ne k γ hyx] at hy
    · by_cases hyx : y = x
      · subst hyx; exact hx'.2 hlt
      · rw [shiftPreimageApex_apply_ne k β₀ hyx] at hlt
        exact hsupp y (by rwa [shiftExponentAt_apply_ne k γ hyx])
  · rintro ⟨hle, hsupp⟩
    have hx' := hx_iff.mpr ⟨hle x, hsupp x⟩
    refine ⟨fun y ↦ ?_, fun y hlt ↦ ?_⟩
    · by_cases hyx : y = x
      · subst hyx; exact hx'.1
      · rw [shiftExponentAt_apply_ne k γ hyx]
        have hy := hle y
        rwa [shiftPreimageApex_apply_ne k β₀ hyx] at hy
    · by_cases hyx : y = x
      · subst hyx; exact hx'.2 hlt
      · rw [shiftExponentAt_apply_ne k γ hyx] at hlt
        exact hsupp y (by rwa [shiftPreimageApex_apply_ne k β₀ hyx])

private lemma exists_conePartition_of_unshiftThresholdAt_preimage {σ : Type*} (x : σ) (k : ℕ)
    {E : Set (σ →₀ ℕ)} {r : ℕ} {β : Fin r → (σ →₀ ℕ)} {W : Fin r → Finset σ}
    (hP' : MvPolynomial.IsExponentConePartition
      {δ : σ →₀ ℕ | unshiftThresholdAt x k δ ∈ E} β W) :
    ∃ (r' : ℕ) (α : Fin r' → (σ →₀ ℕ)) (Z : Fin r' → Finset σ),
      MvPolynomial.IsExponentConePartition E α Z ∧
      MvPolynomial.decompStanleyDepth W ≤ MvPolynomial.decompStanleyDepth Z := by
  classical
  let Keep (j : Fin r) : Prop := ¬ (x ∉ W j ∧ β j x = k)
  let ι := {j : Fin r // Keep j}
  let α₁ : ι → (σ →₀ ℕ) := fun j ↦ shiftPreimageApex x k (β j.1)
  let Z₁ : ι → Finset σ := fun j ↦ W j.1
  refine exists_fin_conePartition_of_fintype W α₁ Z₁ (fun j γ hcone ↦ ?_)
    (fun γ hγE ↦ ?_) (fun j ↦ ⟨j.1, rfl⟩)
  · have hcone' := (memExponentCone_shiftExponentAt_iff_of_not_drop k j.2 γ).mpr hcone
    have hmem := hP'.1 j.1 (shiftExponentAt x k γ) hcone'
    simpa only [Set.mem_ofPred_eq, unshiftThresholdAt_shiftExponentAt] using hmem
  · have hmemE' : shiftExponentAt x k γ ∈ {δ : σ →₀ ℕ | unshiftThresholdAt x k δ ∈ E} := by
      simp only [Set.mem_ofPred_eq, unshiftThresholdAt_shiftExponentAt]
      exact hγE
    obtain ⟨j₀, hj₀, huniq⟩ := hP'.2 (shiftExponentAt x k γ) hmemE'
    have hkeep₀ : Keep j₀ := fun hdrop ↦
      not_memExponentCone_shiftExponentAt_of_drop hdrop.1 hdrop.2 γ hj₀
    refine ⟨⟨j₀, hkeep₀⟩,
      (memExponentCone_shiftExponentAt_iff_of_not_drop k hkeep₀ γ).mp hj₀, fun j hj ↦ ?_⟩
    apply Subtype.ext
    exact huniq j.1 ((memExponentCone_shiftExponentAt_iff_of_not_drop k j.2 γ).mpr hj)

private lemma stanleyDepth_monomialFactor_eq_sSup_conePartition
    {K σ : Type*} [Field K] {I J : Ideal (MvPolynomial σ K)}
    (hI : MvPolynomial.IsMonomialIdeal I) (hJ : MvPolynomial.IsMonomialIdeal J) :
    stanleyDepth (monomialFactorPiece K I J) =
      sSup {d : ℕ∞ | ∃ (r : ℕ) (α : Fin r → (σ →₀ ℕ)) (Z : Fin r → Finset σ),
        MvPolynomial.IsExponentConePartition
          {γ : σ →₀ ℕ | MvPolynomial.monomial γ (1 : K) ∈ I ∧
            MvPolynomial.monomial γ (1 : K) ∉ J} α Z ∧
        d = MvPolynomial.decompStanleyDepth Z} := by
  rw [monomialFactorPiece_def]
  exact MvPolynomial.stanleyDepth_monomialSubquotient_eq_sSup_conePartition hJ hI

/-- Shifting two monomial ideals `I, J` at any variable `x` and any threshold `k : ℕ` preserves
the Stanley depth of the monomial factor `I / J`. -/
theorem stanleyDepth_monomialFactor_shiftIdealAt {K σ : Type*} [Field K] (x : σ) (k : ℕ)
    {I J : Ideal (MvPolynomial σ K)}
    (hI : MvPolynomial.IsMonomialIdeal I) (hJ : MvPolynomial.IsMonomialIdeal J) :
    stanleyDepth (monomialFactorPiece K (shiftIdealAt K x k I) (shiftIdealAt K x k J)) =
      stanleyDepth (monomialFactorPiece K I J) := by
  let E : Set (σ →₀ ℕ) :=
    {γ : σ →₀ ℕ | MvPolynomial.monomial γ (1 : K) ∈ I ∧ MvPolynomial.monomial γ (1 : K) ∉ J}
  rw [stanleyDepth_monomialFactor_eq_sSup_conePartition
      (isMonomialIdeal_shiftIdealAt x k I) (isMonomialIdeal_shiftIdealAt x k J),
    stanleyDepth_monomialFactor_eq_sSup_conePartition hI hJ]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hE' : {β : σ →₀ ℕ | MvPolynomial.monomial β (1 : K) ∈ shiftIdealAt K x 0 I ∧
        MvPolynomial.monomial β (1 : K) ∉ shiftIdealAt K x 0 J} =
        {β : σ →₀ ℕ | 1 ≤ β x ∧ β - Finsupp.single x 1 ∈ E} := by
      ext β
      simp only [Set.mem_ofPred_eq, E, ← MvPolynomial.mem_monomialUpperSet_iff,
        mem_monomialUpperSet_shiftIdealAt_zero_iff]
      tauto
    rw [hE']
    refine le_antisymm (sSup_le ?_) (sSup_le ?_)
    · rintro _ ⟨r, β, Z, hP, rfl⟩
      exact le_sSup ⟨r, fun i ↦ β i - Finsupp.single x 1, Z,
        conePartition_shift_zero_backward x hP, rfl⟩
    · rintro _ ⟨r, α, Z, hP, rfl⟩
      exact le_sSup ⟨r, fun i ↦ α i + Finsupp.single x 1, Z,
        conePartition_shift_zero_forward x hP, rfl⟩
  · have hE' : {β : σ →₀ ℕ | MvPolynomial.monomial β (1 : K) ∈ shiftIdealAt K x k I ∧
        MvPolynomial.monomial β (1 : K) ∉ shiftIdealAt K x k J} =
        {β : σ →₀ ℕ | unshiftThresholdAt x k β ∈ E} := by
      ext β
      simp only [Set.mem_ofPred_eq, E, ← MvPolynomial.mem_monomialUpperSet_iff,
        mem_monomialUpperSet_shiftIdealAt_iff_unshiftThresholdAt hk]
    rw [hE']
    refine le_antisymm (sSup_le ?_) (sSup_le ?_)
    · rintro _ ⟨r, β, W, hP', rfl⟩
      obtain ⟨r', α, Z, hP, hle⟩ := exists_conePartition_of_unshiftThresholdAt_preimage x k hP'
      exact hle.trans (le_sSup ⟨r', α, Z, hP, rfl⟩)
    · rintro _ ⟨r, α, Z, hP, rfl⟩
      obtain ⟨r', α', Z', hP', hle⟩ := exists_conePartition_unshiftThresholdAt_preimage hk hP
      exact hle.trans (le_sSup ⟨r', α', Z', hP', rfl⟩)

end StanleyDepthShift

/-! ### 3. Gap-reduction substitution formula and Stanley depth invariance -/

section GapReductionStanleyDepth

/-- When `r` does not enter in `minimalMonomialExponents I` or `minimalMonomialExponents J`,
gap reduction `reduceGapIdealAt K x r` preserves the Stanley depth of `I / J`. -/
theorem stanleyDepth_monomialFactor_reduceGapIdealAt {K σ : Type*} [Field K] {x : σ} {r : ℕ}
    {I J : Ideal (MvPolynomial σ K)}
    (hI : MvPolynomial.IsMonomialIdeal I) (hJ : MvPolynomial.IsMonomialIdeal J)
    (hnotI : ∀ α ∈ MvPolynomial.minimalMonomialExponents I, α x ≠ r)
    (hnotJ : ∀ α ∈ MvPolynomial.minimalMonomialExponents J, α x ≠ r) :
    stanleyDepth (monomialFactorPiece K (reduceGapIdealAt K x r I) (reduceGapIdealAt K x r J)) =
      stanleyDepth (monomialFactorPiece K I J) := by
  have hs := stanleyDepth_monomialFactor_shiftIdealAt x r
    (isMonomialIdeal_reduceGapIdealAt x r I) (isMonomialIdeal_reduceGapIdealAt x r J)
  rw [shiftIdealAt_reduceGapIdealAt hI hnotI, shiftIdealAt_reduceGapIdealAt hJ hnotJ] at hs
  exact hs.symm

private lemma ne_gap_of_hasFactorTypeAt_gap {K σ : Type*} [CommSemiring K] {x : σ} {k : List ℕ}
    {I J : Ideal (MvPolynomial σ K)} (hk : HasFactorTypeAt x k I J) {j : ℕ} (hj : j < k.length)
    (hgap : (if j = 0 then 0 else k[j - 1]) + 1 < k[j])
    {α : σ →₀ ℕ}
    (hα : α ∈ MvPolynomial.minimalMonomialExponents I ∪ MvPolynomial.minimalMonomialExponents J) :
    α x ≠ (if j = 0 then 0 else k[j - 1]) + 1 := by
  obtain ⟨hpair, _, hmem_iff⟩ := (hasFactorTypeAt_iff x k I J).mp hk
  let r := (if j = 0 then 0 else k[j - 1]) + 1
  intro heq
  have hr1 : 1 ≤ r := Nat.le_add_left 1 _
  have hr_mem : r ∈ k := (hmem_iff r hr1).mpr ⟨α, hα, (entersInMonomial_iff x r α).mpr heq⟩
  obtain ⟨i, hi, hki⟩ := List.getElem_of_mem hr_mem
  have hmono := List.pairwise_iff_getElem.mp hpair
  by_cases hji : j ≤ i
  · rcases eq_or_lt_of_le hji with rfl | hlt
    · omega
    · have := hmono j i hj hi hlt
      omega
  · have hij : i < j := Nat.lt_of_not_ge hji
    have hj0 : j ≠ 0 := by omega
    have hr_val : r = k[j - 1] + 1 := by simp only [r, ite_eq_right hj0]
    rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hij) with h_eq | hlt
    · subst h_eq; omega
    · have := hmono i (j - 1) hi (by omega) hlt
      omega

/-- If `(I, J)` has factor type `k` at `x` with a gap `(if j = 0 then 0 else k[j - 1]) + 1 < k[j]`
at `j < k.length`, then for every minimal exponent `α` of `I` or `J`, `reduceGapExponentAt x r α`
at `r := (if j = 0 then 0 else k[j - 1]) + 1` decrements `α x` by `1` whenever `α x = k[i]` for
some `i` with `j ≤ i` and leaves `α` unchanged otherwise. -/
theorem reduceGapExponentAt_eq_of_hasFactorTypeAt_gap {K σ : Type*} [CommSemiring K]
    {x : σ} {k : List ℕ} {I J : Ideal (MvPolynomial σ K)}
    (hk : HasFactorTypeAt x k I J) {j : ℕ} (hj : j < k.length)
    (hgap : (if j = 0 then 0 else k[j - 1]) + 1 < k[j])
    {α : σ →₀ ℕ}
    (hα : α ∈ MvPolynomial.minimalMonomialExponents I ∪ MvPolynomial.minimalMonomialExponents J) :
    let r := (if j = 0 then 0 else k[j - 1]) + 1
    reduceGapExponentAt x r α =
      if ∃ i : Fin k.length, j ≤ (i : ℕ) ∧ α x = k[i.1] then α.update x (α x - 1) else α := by
  obtain ⟨hpair, _, hmem_iff⟩ := (hasFactorTypeAt_iff x k I J).mp hk
  have hmono := List.pairwise_iff_getElem.mp hpair
  intro r
  have hcond_iff : (r + 1 ≤ α x) ↔ ∃ i : Fin k.length, j ≤ (i : ℕ) ∧ α x = k[i.1] := by
    constructor
    · intro hrα
      have hα1 : 1 ≤ α x := by omega
      have hα_mem : α x ∈ k :=
        (hmem_iff (α x) hα1).mpr ⟨α, hα, (entersInMonomial_iff x (α x) α).mpr rfl⟩
      obtain ⟨i, hi, hki⟩ := List.getElem_of_mem hα_mem
      refine ⟨⟨i, hi⟩, ?_, hki.symm⟩
      by_contra hnot
      have hij : i < j := Nat.lt_of_not_ge hnot
      have hj0 : j ≠ 0 := by omega
      have hr_val : r = k[j - 1] + 1 := by simp only [r, ite_eq_right hj0]
      rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hij) with h_eq | hlt
      · subst h_eq; omega
      · have := hmono i (j - 1) hi (by omega) hlt
        omega
    · rintro ⟨⟨i, hi⟩, hji, hαeq⟩
      dsimp only at hji hαeq
      rcases eq_or_lt_of_le hji with rfl | hlt
      · omega
      · have := hmono j i hj hi hlt
        omega
  ext y
  by_cases hyx : y = x
  · subst hyx
    rw [reduceGapExponentAt_apply_same]
    by_cases hc : ∃ i : Fin k.length, j ≤ (i : ℕ) ∧ α y = k[i.1]
    · rw [ite_eq_left (hcond_iff.mpr hc), ite_eq_left hc]
      classical
      rw [Finsupp.update_apply, ite_eq_left rfl]
    · have hnot : ¬ r + 1 ≤ α y := fun hr ↦ hc (hcond_iff.mp hr)
      rw [ite_eq_right hnot, ite_eq_right hc]
  · rw [reduceGapExponentAt_apply_ne _ _ hyx]
    split_ifs
    · classical
      rw [Finsupp.update_apply, ite_eq_right hyx]
    · rfl

/-- If `(I, J)` has factor type `k` at `x` for monomial ideals `I, J` and exhibits a gap
`(if j = 0 then 0 else k[j - 1]) + 1 < k[j]` at `j < k.length`, reducing the gap at
`r := (if j = 0 then 0 else k[j - 1]) + 1` preserves the Stanley depth of `I / J`. -/
theorem stanleyDepth_monomialFactor_of_hasFactorTypeAt_gap {K σ : Type*} [Field K]
    {x : σ} {k : List ℕ} {I J : Ideal (MvPolynomial σ K)}
    (hk : HasFactorTypeAt x k I J)
    (hI : MvPolynomial.IsMonomialIdeal I) (hJ : MvPolynomial.IsMonomialIdeal J)
    {j : ℕ} (hj : j < k.length)
    (hgap : (if j = 0 then 0 else k[j - 1]) + 1 < k[j]) :
    let r := (if j = 0 then 0 else k[j - 1]) + 1
    stanleyDepth (monomialFactorPiece K (reduceGapIdealAt K x r I) (reduceGapIdealAt K x r J)) =
      stanleyDepth (monomialFactorPiece K I J) :=
  stanleyDepth_monomialFactor_reduceGapIdealAt hI hJ
    (fun _ hα ↦ ne_gap_of_hasFactorTypeAt_gap hk hj hgap (Or.inl hα))
    (fun _ hα ↦ ne_gap_of_hasFactorTypeAt_gap hk hj hgap (Or.inr hα))

end GapReductionStanleyDepth

/-! ### 4. Canonical-form invariance of Stanley depth -/

section CanonicalFormStanleyDepth

variable {K σ : Type*} [Field K] [Finite σ]

/-- Taking the single-variable canonical form `canonicalFormFactorAt K x I J` preserves the
Stanley depth of the monomial factor `I / J`. -/
theorem stanleyDepth_monomialFactor_canonicalFormFactorAt (x : σ)
    {I J : Ideal (MvPolynomial σ K)}
    (hI : MvPolynomial.IsMonomialIdeal I) (hJ : MvPolynomial.IsMonomialIdeal J) :
    stanleyDepth (monomialFactorPiece K I J) =
      stanleyDepth (monomialFactorPiece K
        (canonicalFormFactorAt K x I J).1 (canonicalFormFactorAt K x I J).2) := by
  let d := stanleyDepth (monomialFactorPiece K
    (canonicalFormFactorAt K x I J).1 (canonicalFormFactorAt K x I J).2)
  exact eq_canonicalFormFactorAt_of_shiftIdealAt_invariant x
    (fun A B ↦ stanleyDepth (monomialFactorPiece K A B) = d)
    (fun r _ I' J' hI' hJ' hP ↦
      (stanleyDepth_monomialFactor_shiftIdealAt x r hI' hJ').trans hP)
    I J hI hJ rfl

/-- Taking the global canonical form `canonicalFormFactor K I J` across all variables preserves
the Stanley depth of the monomial factor `I / J`. -/
theorem stanleyDepth_monomialFactor_canonicalFormFactor
    {I J : Ideal (MvPolynomial σ K)}
    (hI : MvPolynomial.IsMonomialIdeal I) (hJ : MvPolynomial.IsMonomialIdeal J) :
    stanleyDepth (monomialFactorPiece K I J) =
      stanleyDepth (monomialFactorPiece K
        (canonicalFormFactor K I J).1 (canonicalFormFactor K I J).2) := by
  let d := stanleyDepth (monomialFactorPiece K
    (canonicalFormFactor K I J).1 (canonicalFormFactor K I J).2)
  exact eq_canonicalFormFactor_of_shiftIdealAt_invariant
    (fun A B ↦ stanleyDepth (monomialFactorPiece K A B) = d)
    (fun x r _ I' J' hI' hJ' hP ↦
      (stanleyDepth_monomialFactor_shiftIdealAt x r hI' hJ').trans hP)
    I J hI hJ rfl

/-- Taking the canonical form `canonicalFormIdeal K I` of any monomial ideal `I` preserves its
Stanley depth. -/
theorem stanleyDepth_canonicalFormIdeal {I : Ideal (MvPolynomial σ K)}
    (hI : MvPolynomial.IsMonomialIdeal I) :
    stanleyDepth (MvPolynomial.submoduleMultigradedPiece (MvPolynomial.multigradedPiece K σ)
      (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) =
      stanleyDepth (MvPolynomial.submoduleMultigradedPiece (MvPolynomial.multigradedPiece K σ)
        (canonicalFormIdeal K I : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) := by
  rw [← stanleyDepth_monomialFactor_bot I,
    stanleyDepth_monomialFactor_canonicalFormFactor hI MvPolynomial.isMonomialIdeal_bot,
    canonicalFormFactor_bot_right, stanleyDepth_monomialFactor_bot]

end CanonicalFormStanleyDepth

end Papers.arxiv_1402_5826
