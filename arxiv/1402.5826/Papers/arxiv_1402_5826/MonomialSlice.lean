module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Popescu, "Depth and Stanley Depth of
   the Canonical Form of a factor of monomial ideals", arXiv:1402.5826,
   https://arxiv.org/abs/1402.5826. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1402_5826.PolynomialTower
public import Papers.arxiv_1402_5826.StanleyDepthInvariance

import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective

/-!
# Monomial Coefficient Slices, Threshold-Zero Equivalence, and Variable-Splitting Transfer

Bridges single-variable threshold shifts `shiftIdealAt` on monomial ideals `I, J` in
`MvPolynomial σ K` with the polynomial-extension tower `polyTowerExtIdeal` on
`MvPolynomial (Option τ) K`, supporting graded depth invariance under threshold shifts:

1. **Monomial slice and tail ideals**: `monomialSliceIdeal` and `monomialTailIdeal`, their monomial
   and homogeneous properties, monotonicity, and tower reconstructions at `e + 1` and `e + 2`
   (`polyTowerExtIdeal_succ_eq_self`, `polyTowerExtIdeal_add_two_eq_shiftIdealAt`).
2. **Threshold-zero equivalence**: `monomialFactorShiftZeroEquiv` and
   `mvPolyGradedDepth_monomialFactor_shiftIdealAt_zero` via multiplication by `MvPolynomial.X x`.
3. **Variable-splitting transfer**: `varSplitEquiv`, `map_renameEquiv_shiftIdealAt`,
   `map_varSplitEquiv_shiftIdealAt_none`, and `mvPolyGradedDepth_monomialFactor_map_renameEquiv`.

## Main declarations

- Slice and tail ideals: `Papers.arxiv_1402_5826.monomialSliceIdeal`,
  `Papers.arxiv_1402_5826.monomialTailIdeal`,
  `Papers.arxiv_1402_5826.polyTowerExtIdeal_succ_eq_self`,
  `Papers.arxiv_1402_5826.polyTowerExtIdeal_add_two_eq_shiftIdealAt`.
- Threshold-zero multiplication equivalence:
  `Papers.arxiv_1402_5826.monomialFactorShiftZeroEquiv`,
  `Papers.arxiv_1402_5826.mvPolyGradedDepth_monomialFactor_shiftIdealAt_zero`.
- Variable splitting and depth transfer: `Papers.arxiv_1402_5826.varSplitEquiv`,
  `Papers.arxiv_1402_5826.map_renameEquiv_shiftIdealAt`,
  `Papers.arxiv_1402_5826.map_varSplitEquiv_shiftIdealAt_none`,
  `Papers.arxiv_1402_5826.mvPolyGradedDepth_monomialFactor_map_renameEquiv`,
  `Papers.arxiv_1402_5826.mvPolyGradedDepth_monomialFactor_map_varSplitEquiv_symm`.

## Source correspondence

Cites `main.tex` (`arXiv:1402.5826`), supporting Corollary 1
(lines 275–278).
-/

public section
namespace Papers.arxiv_1402_5826
open CategoryTheory MvPolynomial
open scoped Pointwise
attribute [local instance] MvPolynomial.gradedAlgebra
universe u v
/-! ### 1. Monomial coefficient slice and tail ideals on `MvPolynomial (Option τ) K` -/
section MonomialSliceAndTail
variable {K : Type u} {τ : Type v} [CommRing K]
/-- Coefficient slice ideal `{r ∈ MvPolynomial τ K | X none ^ m * rename some r ∈ A}` of an ideal
`A` in `MvPolynomial (Option τ) K` at `X none`-degree `m`. -/
noncomputable def monomialSliceIdeal (m : ℕ) (A : Ideal (MvPolynomial (Option τ) K)) :
    Ideal (MvPolynomial τ K) :=
  Ideal.comap (MvPolynomial.rename (some : τ → Option τ))
    (A.colon {MvPolynomial.X (none : Option τ) ^ m})
/-- Definitional unfolding of `Papers.arxiv_1402_5826.monomialSliceIdeal`. -/
lemma monomialSliceIdeal_def (m : ℕ) (A : Ideal (MvPolynomial (Option τ) K)) :
    monomialSliceIdeal m A =
      Ideal.comap (MvPolynomial.rename (some : τ → Option τ))
        (A.colon {MvPolynomial.X (none : Option τ) ^ m}) := by rfl
/-- Membership characterization for `monomialSliceIdeal m A`. -/
@[simp, grind =] theorem mem_monomialSliceIdeal_iff {m : ℕ}
    {A : Ideal (MvPolynomial (Option τ) K)} {r : MvPolynomial τ K} :
    r ∈ monomialSliceIdeal m A ↔
      MvPolynomial.X (none : Option τ) ^ m * MvPolynomial.rename (some : τ → Option τ) r ∈ A := by
  rw [monomialSliceIdeal_def, Ideal.mem_comap, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
/-- Tail colon ideal `{p ∈ MvPolynomial (Option τ) K | X none ^ (e + 1) * p ∈ A}` of an ideal `A`
above degree `e` in `X none`. -/
noncomputable def monomialTailIdeal (e : ℕ) (A : Ideal (MvPolynomial (Option τ) K)) :
    Ideal (MvPolynomial (Option τ) K) :=
  A.colon {MvPolynomial.X (none : Option τ) ^ (e + 1)}
/-- Definitional unfolding of `Papers.arxiv_1402_5826.monomialTailIdeal`. -/
lemma monomialTailIdeal_def (e : ℕ) (A : Ideal (MvPolynomial (Option τ) K)) :
    monomialTailIdeal e A = A.colon {MvPolynomial.X (none : Option τ) ^ (e + 1)} := by rfl
/-- Membership characterization for `monomialTailIdeal e A`. -/
@[simp, grind =] theorem mem_monomialTailIdeal_iff {e : ℕ}
    {A : Ideal (MvPolynomial (Option τ) K)} {p : MvPolynomial (Option τ) K} :
    p ∈ monomialTailIdeal e A ↔ MvPolynomial.X (none : Option τ) ^ (e + 1) * p ∈ A := by
  rw [monomialTailIdeal_def, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
private lemma isMonomialIdeal_comap_rename_of_injective {σ₁ σ₂ : Type*} {f : σ₁ → σ₂}
    (hf : Function.Injective f) {B : Ideal (MvPolynomial σ₂ K)}
    (hB : MvPolynomial.IsMonomialIdeal B) :
    MvPolynomial.IsMonomialIdeal (Ideal.comap (MvPolynomial.rename f) B) := by
  rw [MvPolynomial.isMonomialIdeal_iff]; intro r hr α hα
  rw [Ideal.mem_comap] at hr ⊢; rw [MvPolynomial.rename_monomial]
  have hsupp : α.mapDomain f ∈ (MvPolynomial.rename f r).support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_rename_mapDomain f hf]
    exact MvPolynomial.mem_support_iff.mp hα
  exact MvPolynomial.isMonomialIdeal_iff.mp hB hr _ hsupp
private lemma isMonomialIdeal_map_rename {σ₁ σ₂ : Type*} (f : σ₁ → σ₂)
    {I : Ideal (MvPolynomial σ₁ K)} (hI : MvPolynomial.IsMonomialIdeal I) :
    MvPolynomial.IsMonomialIdeal (Ideal.map (MvPolynomial.rename f) I) := by
  obtain ⟨M, rfl⟩ := MvPolynomial.isMonomialIdeal_iff_exists_span.mp hI
  have hmap : Ideal.map (MvPolynomial.rename f)
      (Ideal.span ((fun α : σ₁ →₀ ℕ ↦ MvPolynomial.monomial α (1 : K)) '' M)) =
      Ideal.span ((fun β : σ₂ →₀ ℕ ↦ MvPolynomial.monomial β (1 : K)) ''
        (Finsupp.mapDomain f '' M)) := by
    rw [Ideal.map_span]; congr 1; ext p; simp [Set.mem_image, MvPolynomial.rename_monomial]
  exact hmap ▸ MvPolynomial.isMonomialIdeal_span_monomial_image _
private lemma isMonomialIdeal_colon_X_pow (x : Option τ) (m : ℕ)
    {A : Ideal (MvPolynomial (Option τ) K)} (hA : MvPolynomial.IsMonomialIdeal A) :
    MvPolynomial.IsMonomialIdeal (A.colon {MvPolynomial.X x ^ m}) := by
  rw [MvPolynomial.X_pow_eq_monomial]
  exact hA.isMonomialIdeal_colon_singleton_monomial (Finsupp.single x m)
/-- Every slice ideal `monomialSliceIdeal m A` of a monomial ideal `A` is a monomial ideal. -/
theorem isMonomialIdeal_monomialSliceIdeal (m : ℕ) {A : Ideal (MvPolynomial (Option τ) K)}
    (hA : MvPolynomial.IsMonomialIdeal A) :
    MvPolynomial.IsMonomialIdeal (monomialSliceIdeal m A) :=
  monomialSliceIdeal_def m A ▸ isMonomialIdeal_comap_rename_of_injective
    (Option.some_injective τ) (isMonomialIdeal_colon_X_pow none m hA)
/-- Every slice ideal `monomialSliceIdeal m A` of a monomial ideal `A` is homogeneous for the
standard total-degree grading. -/
theorem isHomogeneous_monomialSliceIdeal (m : ℕ) {A : Ideal (MvPolynomial (Option τ) K)}
    (hA : MvPolynomial.IsMonomialIdeal A) :
    (monomialSliceIdeal m A).IsHomogeneous (MvPolynomial.homogeneousSubmodule τ K) :=
  (isMonomialIdeal_monomialSliceIdeal m hA).isHomogeneous
/-- Every tail colon ideal `monomialTailIdeal e A` of a monomial ideal `A` is a monomial ideal. -/
theorem isMonomialIdeal_monomialTailIdeal (e : ℕ) {A : Ideal (MvPolynomial (Option τ) K)}
    (hA : MvPolynomial.IsMonomialIdeal A) :
    MvPolynomial.IsMonomialIdeal (monomialTailIdeal e A) :=
  monomialTailIdeal_def e A ▸ isMonomialIdeal_colon_X_pow none (e + 1) hA
/-- Every tail colon ideal `monomialTailIdeal e A` of a monomial ideal `A` is homogeneous for the
standard total-degree grading. -/
theorem isHomogeneous_monomialTailIdeal (e : ℕ) {A : Ideal (MvPolynomial (Option τ) K)}
    (hA : MvPolynomial.IsMonomialIdeal A) :
    (monomialTailIdeal e A).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Option τ) K) :=
  (isMonomialIdeal_monomialTailIdeal e hA).isHomogeneous
/-- Monotonicity of `monomialSliceIdeal` in the `X none`-exponent: `i ≤ j` implies
`monomialSliceIdeal i A ≤ monomialSliceIdeal j A`. -/
theorem monomialSliceIdeal_mono {i j : ℕ} (hij : i ≤ j)
    (A : Ideal (MvPolynomial (Option τ) K)) :
    monomialSliceIdeal i A ≤ monomialSliceIdeal j A := fun r hr ↦ by
  rw [mem_monomialSliceIdeal_iff] at hr ⊢
  rw [show (X (none : Option τ) : MvPolynomial (Option τ) K) ^ j = X none ^ (j - i) * X none ^ i by
    rw [← pow_add, Nat.sub_add_cancel hij], mul_assoc]
  exact A.mul_mem_left _ hr
/-- Monotonicity of `monomialSliceIdeal m` with respect to ideal inclusion `B ≤ A`. -/
theorem monomialSliceIdeal_mono_ideal (m : ℕ) {B A : Ideal (MvPolynomial (Option τ) K)}
    (hBA : B ≤ A) : monomialSliceIdeal m B ≤ monomialSliceIdeal m A :=
  fun _ hr ↦ mem_monomialSliceIdeal_iff.mpr (hBA (mem_monomialSliceIdeal_iff.mp hr))
/-- Monotonicity of `monomialTailIdeal e` with respect to ideal inclusion `B ≤ A`. -/
theorem monomialTailIdeal_mono_ideal (e : ℕ) {B A : Ideal (MvPolynomial (Option τ) K)}
    (hBA : B ≤ A) : monomialTailIdeal e B ≤ monomialTailIdeal e A :=
  fun _ hp ↦ mem_monomialTailIdeal_iff.mpr (hBA (mem_monomialTailIdeal_iff.mp hp))
/-- The embedded `e`-th slice ideal `Ideal.map (rename some) (monomialSliceIdeal e A)` is contained
in `monomialTailIdeal e A`. -/
theorem map_monomialSliceIdeal_le_monomialTailIdeal (e : ℕ)
    (A : Ideal (MvPolynomial (Option τ) K)) :
    Ideal.map (MvPolynomial.rename (some : τ → Option τ)) (monomialSliceIdeal e A) ≤
      monomialTailIdeal e A :=
  Ideal.map_le_iff_le_comap.mpr fun _ hr ↦ by
    rw [Ideal.mem_comap, mem_monomialTailIdeal_iff, pow_succ', mul_assoc]
    exact A.mul_mem_left _ (mem_monomialSliceIdeal_iff.mp hr)
private noncomputable def optionTailExp (β : Option τ →₀ ℕ) : τ →₀ ℕ :=
  β.comapDomain (some : τ → Option τ) (Option.some_injective τ).injOn
private lemma single_none_add_mapDomain_optionTailExp (β : Option τ →₀ ℕ) :
    Finsupp.single (none : Option τ) (β none) +
      (optionTailExp β).mapDomain (some : τ → Option τ) = β := by
  ext o; cases o with
  | none => simp [Finsupp.mapDomain_of_notMem_range]
  | some t =>
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Option.some_ne_none t), zero_add,
      Finsupp.mapDomain_apply_of_injective (Option.some_injective τ), optionTailExp,
      Finsupp.comapDomain_apply]
private lemma X_none_pow_mul_rename_optionTailExp (β : Option τ →₀ ℕ) :
    X (none : Option τ) ^ (β none) *
        rename (some : τ → Option τ) (monomial (optionTailExp β) (1 : K)) =
      monomial β (1 : K) := by
  rw [X_pow_eq_monomial, rename_monomial, monomial_mul_monomial, one_mul,
    single_none_add_mapDomain_optionTailExp]
private lemma polyCoeff_monomial_self (β : Option τ →₀ ℕ) :
    polyCoeff (β none) (monomial β (1 : K)) = monomial (optionTailExp β) (1 : K) := by
  rw [← X_none_pow_mul_rename_optionTailExp, polyCoeff_X_none_pow_mul,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl _)), Nat.sub_self,
    polyCoeff_rename_some, ite_eq_left rfl]
private lemma X_none_pow_mul_sub_single {k : ℕ} {β : Option τ →₀ ℕ} (hk : k ≤ β none) :
    X (none : Option τ) ^ k * monomial (β - Finsupp.single none k) (1 : K) =
      monomial β (1 : K) := by
  rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul]; congr 2; ext o; cases o with
  | none => rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
  | some t =>
    rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Option.some_ne_none t)]
    omega
private lemma single_succ_add_sub_add_two_eq_unshiftThresholdAt {e : ℕ} {β : Option τ →₀ ℕ}
    (hge1 : e + 1 ≤ β none) (hge2 : e + 2 ≤ β none) :
    Finsupp.single (none : Option τ) (e + 1) + (β - Finsupp.single none (e + 2)) =
      unshiftThresholdAt (none : Option τ) (e + 1) β := by
  ext o; cases o with
  | none =>
    rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same, Finsupp.single_eq_same,
      unshiftThresholdAt_apply_same, ite_eq_left hge1]; omega
  | some t =>
    rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Option.some_ne_none t),
      Finsupp.single_eq_of_ne (Option.some_ne_none t),
      unshiftThresholdAt_apply_ne (e + 1) β (Option.some_ne_none t)]; omega
private lemma isMonomialIdeal_span_X_none_pow (i : ℕ) :
    MvPolynomial.IsMonomialIdeal
      (Ideal.span {X (none : Option τ) ^ i} : Ideal (MvPolynomial (Option τ) K)) := by
  have hset : ({X (none : Option τ) ^ i} : Set (MvPolynomial (Option τ) K)) =
      (fun α : Option τ →₀ ℕ ↦ monomial α (1 : K)) '' {Finsupp.single none i} := by
    rw [Set.image_singleton, X_pow_eq_monomial]
  exact hset ▸ MvPolynomial.isMonomialIdeal_span_monomial_image _
private lemma isMonomialIdeal_polyTowerIdeal (e : ℕ) {I : ℕ → Ideal (MvPolynomial τ K)}
    (hI : ∀ i ≤ e, MvPolynomial.IsMonomialIdeal (I i)) :
    MvPolynomial.IsMonomialIdeal (polyTowerIdeal e I) := by
  rw [polyTowerIdeal_def]
  refine Finset.sum_induction _ (fun L : Ideal (MvPolynomial (Option τ) K) ↦
      MvPolynomial.IsMonomialIdeal L)
    (fun _ _ h₁ h₂ ↦ by rw [Submodule.add_eq_sup]; exact h₁.sup h₂)
    MvPolynomial.isMonomialIdeal_bot fun i hi ↦ (isMonomialIdeal_span_X_none_pow i).mul
      (isMonomialIdeal_map_rename (some : τ → Option τ)
        (hI i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))
private lemma isMonomialIdeal_polyTowerExtIdeal (e k : ℕ) {I : ℕ → Ideal (MvPolynomial τ K)}
    {J : Ideal (MvPolynomial (Option τ) K)}
    (hI : ∀ i ≤ e, MvPolynomial.IsMonomialIdeal (I i)) (hJ : MvPolynomial.IsMonomialIdeal J) :
    MvPolynomial.IsMonomialIdeal (polyTowerExtIdeal e k I J) :=
  polyTowerExtIdeal_def e k I J ▸
    (isMonomialIdeal_polyTowerIdeal e hI).sup ((isMonomialIdeal_span_X_none_pow k).mul hJ)
private lemma polyTowerIdeal_slice_le_self (e : ℕ) (A : Ideal (MvPolynomial (Option τ) K)) :
    polyTowerIdeal e (fun i ↦ monomialSliceIdeal i A) ≤ A := by
  rw [polyTowerIdeal_def]
  refine Finset.sum_induction _ (· ≤ A)
    (fun _ _ h₁ h₂ ↦ by rw [Submodule.add_eq_sup]; exact sup_le h₁ h₂) bot_le fun i _ ↦ ?_
  rw [Ideal.map, Ideal.span_mul_span, Ideal.span_le]
  rintro _ ⟨_, rfl, _, ⟨r, hr, rfl⟩, rfl⟩; exact mem_monomialSliceIdeal_iff.mp hr
private lemma polyTowerExtIdeal_slice_tail_le_self {e k : ℕ} (hk : e < k)
    (A : Ideal (MvPolynomial (Option τ) K)) :
    polyTowerExtIdeal e k (fun i ↦ monomialSliceIdeal i A) (monomialTailIdeal e A) ≤ A := by
  rw [polyTowerExtIdeal_def]
  refine sup_le (polyTowerIdeal_slice_le_self e A) (Ideal.mul_le.mpr fun x hx p hp ↦ ?_)
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hx
  rw [show (X (none : Option τ) : MvPolynomial (Option τ) K) ^ k =
    X none ^ (k - (e + 1)) * X none ^ (e + 1) by rw [← pow_add, Nat.sub_add_cancel hk]]
  rw [show X (none : Option τ) ^ (k - (e + 1)) * X none ^ (e + 1) * c * p =
    (c * X none ^ (k - (e + 1))) * (X none ^ (e + 1) * p) by ring]
  exact A.mul_mem_left _ (mem_monomialTailIdeal_iff.mp hp)
private lemma mem_polyTowerIdeal_of_mem_summand {e i : ℕ} (hi : i ≤ e)
    {I : ℕ → Ideal (MvPolynomial τ K)} {p : MvPolynomial (Option τ) K}
    (hp : p ∈ Ideal.span {X (none : Option τ) ^ i} *
      Ideal.map (rename (some : τ → Option τ)) (I i)) :
    p ∈ polyTowerIdeal e I := by
  rw [polyTowerIdeal_def]
  have hle := Finset.single_le_sum
    (f := fun j ↦ Ideal.span {X (none : Option τ) ^ j} *
      Ideal.map (rename (some : τ → Option τ)) (I j))
    (fun _ _ ↦ bot_le) (Finset.mem_range.mpr (Nat.lt_add_one_of_le hi))
  exact hle hp
private lemma monomial_mem_polyTowerIdeal_slice_of_le {e : ℕ}
    {A : Ideal (MvPolynomial (Option τ) K)} {β : Option τ →₀ ℕ}
    (hle : β none ≤ e) (hβ : monomial β (1 : K) ∈ A) :
    monomial β (1 : K) ∈ polyTowerIdeal e (fun i ↦ monomialSliceIdeal i A) := by
  rw [← X_none_pow_mul_rename_optionTailExp] at hβ ⊢
  exact mem_polyTowerIdeal_of_mem_summand hle
    (Ideal.mul_mem_mul (Ideal.subset_span rfl)
      (Ideal.mem_map_of_mem _ (mem_monomialSliceIdeal_iff.mpr hβ)))
/-- Reconstructing any monomial ideal `A` in `MvPolynomial (Option τ) K` from its coefficient
slices `monomialSliceIdeal i A` (`0 ≤ i ≤ e`) and tail colon ideal `monomialTailIdeal e A` at
exponent `k = e + 1`. -/
theorem polyTowerExtIdeal_succ_eq_self (e : ℕ) {A : Ideal (MvPolynomial (Option τ) K)}
    (hA : MvPolynomial.IsMonomialIdeal A) :
    polyTowerExtIdeal e (e + 1) (fun i ↦ monomialSliceIdeal i A) (monomialTailIdeal e A) = A := by
  refine le_antisymm (polyTowerExtIdeal_slice_tail_le_self (Nat.lt_succ_self e) A) ?_
  conv_lhs => rw [hA.eq_span_monomial]
  rw [Ideal.span_le]; rintro _ ⟨β, hβ, rfl⟩
  change monomial β (1 : K) ∈ A at hβ
  change monomial β (1 : K) ∈ polyTowerExtIdeal e (e + 1) _ _
  rw [polyTowerExtIdeal_def]
  by_cases hle : β none ≤ e
  · exact Submodule.mem_sup_left (monomial_mem_polyTowerIdeal_slice_of_le hle hβ)
  · have hk : e + 1 ≤ β none := by omega
    rw [← X_none_pow_mul_sub_single hk] at hβ ⊢
    exact Submodule.mem_sup_right
      (Ideal.mul_mem_mul (Ideal.subset_span rfl) (mem_monomialTailIdeal_iff.mpr hβ))
/-- Reconstructing the threshold-shifted monomial ideal `shiftIdealAt K none (e + 1) A` from the
coefficient slices `monomialSliceIdeal i A` (`0 ≤ i ≤ e`) and tail colon ideal
`monomialTailIdeal e A` at exponent `k = e + 2`. -/
theorem polyTowerExtIdeal_add_two_eq_shiftIdealAt (e : ℕ)
    {A : Ideal (MvPolynomial (Option τ) K)} (hA : MvPolynomial.IsMonomialIdeal A) :
    polyTowerExtIdeal e (e + 2) (fun i ↦ monomialSliceIdeal i A) (monomialTailIdeal e A) =
      shiftIdealAt K (none : Option τ) (e + 1) A := by
  rcases subsingleton_or_nontrivial K with _ | _
  · have : Subsingleton (MvPolynomial (Option τ) K) := inferInstance
    exact Subsingleton.elim _ _
  · have hI_mon : ∀ i ≤ e, MvPolynomial.IsMonomialIdeal (monomialSliceIdeal i A) :=
      fun i _ ↦ isMonomialIdeal_monomialSliceIdeal i hA
    have hJ_mon := isMonomialIdeal_monomialTailIdeal e hA
    have hT_mon := isMonomialIdeal_polyTowerExtIdeal e (e + 2) hI_mon hJ_mon
    have hT_le_A := polyTowerExtIdeal_slice_tail_le_self (by omega : e < e + 2) A
    refine (hT_mon.ext_iff (isMonomialIdeal_shiftIdealAt (none : Option τ) (e + 1) A)).mpr
      fun β ↦ ?_
    rw [← MvPolynomial.mem_monomialUpperSet_iff (I := shiftIdealAt K _ _ _),
      mem_monomialUpperSet_shiftIdealAt_iff_unshiftThresholdAt (Nat.le_add_left 1 e),
      MvPolynomial.mem_monomialUpperSet_iff]
    by_cases hle : β none ≤ e
    · have hunshift : unshiftThresholdAt (none : Option τ) (e + 1) β = β := by
        ext o; cases o with
        | none => rw [unshiftThresholdAt_apply_same, ite_eq_right (by omega)]
        | some t => exact unshiftThresholdAt_apply_ne (e + 1) β (Option.some_ne_none t)
      rw [hunshift]; refine ⟨fun h ↦ hT_le_A h, fun h ↦ ?_⟩
      rw [polyTowerExtIdeal_def]
      exact Submodule.mem_sup_left (monomial_mem_polyTowerIdeal_slice_of_le hle h)
    · have hge1 : e + 1 ≤ β none := by omega
      have hmon_unshift : monomial (unshiftThresholdAt (none : Option τ) (e + 1) β) (1 : K) =
          X (none : Option τ) ^ (β none - 1) *
            rename (some : τ → Option τ) (monomial (optionTailExp β) (1 : K)) := by
        rw [X_pow_eq_monomial, rename_monomial, monomial_mul_monomial, one_mul]
        congr 2; ext o; cases o with
        | none => simp [unshiftThresholdAt_apply_same, hge1, Finsupp.mapDomain_of_notMem_range]
        | some t =>
          rw [unshiftThresholdAt_apply_ne (e + 1) β (Option.some_ne_none t),
            Finsupp.add_apply, Finsupp.single_eq_of_ne (Option.some_ne_none t), zero_add,
            Finsupp.mapDomain_apply_of_injective (Option.some_injective τ), optionTailExp,
            Finsupp.comapDomain_apply]
      rw [polyTowerExtIdeal_def, (isMonomialIdeal_polyTowerIdeal e hI_mon).monomial_mem_sup_iff
        ((isMonomialIdeal_span_X_none_pow (e + 2)).mul hJ_mon)]
      constructor
      · rintro (hleft | hright)
        · have hcoeff := (mem_polyTowerIdeal_iff
            (fun hij _ ↦ monomialSliceIdeal_mono hij A)).mp hleft (β none)
          rw [polyCoeff_monomial_self, Nat.min_eq_right (by omega : e ≤ β none),
            mem_monomialSliceIdeal_iff] at hcoeff
          rw [hmon_unshift, show (X (none : Option τ) : MvPolynomial (Option τ) K) ^ (β none - 1) =
            X none ^ (β none - 1 - e) * X none ^ e by
              rw [← pow_add, Nat.sub_add_cancel (by omega)], mul_assoc]
          exact A.mul_mem_left _ hcoeff
        · obtain ⟨q, hq, heq⟩ := Ideal.mem_span_singleton_mul.mp hright
          have hge2 : e + 2 ≤ β none := by
            by_contra hlt; classical
            have hpc := congrArg (polyCoeff (β none)) heq
            rw [polyCoeff_X_none_pow_mul, ite_eq_left_iff.mpr (by omega),
              polyCoeff_monomial_self] at hpc
            have hc := congrArg (fun p : MvPolynomial τ K ↦ p.coeff (optionTailExp β)) hpc
            rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, coeff_monomial,
              ite_eq_left rfl] at hc
            exact one_ne_zero hc.symm
          have hq_eq : q = monomial (β - Finsupp.single none (e + 2)) (1 : K) :=
            mul_X_none_pow_injective (e + 2) (heq.trans (X_none_pow_mul_sub_single hge2).symm)
          rwa [hq_eq, mem_monomialTailIdeal_iff, X_pow_eq_monomial, monomial_mul_monomial, one_mul,
            single_succ_add_sub_add_two_eq_unshiftThresholdAt hge1 hge2] at hq
      · intro hA_mem
        by_cases hge2 : e + 2 ≤ β none
        · right; rw [← X_none_pow_mul_sub_single hge2]
          refine Ideal.mul_mem_mul (Ideal.subset_span rfl) (mem_monomialTailIdeal_iff.mpr ?_)
          rwa [X_pow_eq_monomial, monomial_mul_monomial, one_mul,
            single_succ_add_sub_add_two_eq_unshiftThresholdAt hge1 hge2]
        · left; have hβnone : β none = e + 1 := by omega
          rw [hmon_unshift, hβnone, Nat.add_sub_cancel] at hA_mem
          have hmem_e := mem_polyTowerIdeal_of_mem_summand (le_refl e)
            (I := fun i ↦ monomialSliceIdeal i A)
            (Ideal.mul_mem_mul (Ideal.subset_span rfl)
              (Ideal.mem_map_of_mem _ (mem_monomialSliceIdeal_iff.mpr hA_mem)))
          have hmul := (polyTowerIdeal e (fun i ↦ monomialSliceIdeal i A)).mul_mem_left
            (X (none : Option τ)) hmem_e
          rwa [← mul_assoc, ← pow_succ', ← hβnone, X_none_pow_mul_rename_optionTailExp] at hmul
end MonomialSliceAndTail
/-! ### 2. Threshold `0` multiplication equivalence (`shiftIdealAt K x 0`) -/
section ShiftZeroEquiv
variable {K : Type u} {σ : Type v} [CommRing K]
private lemma mul_X_injective (x : σ) :
    Function.Injective (fun p : MvPolynomial σ K ↦ MvPolynomial.X x * p) := fun p q hpq ↦ by
  ext α
  have hc := congrArg (fun p : MvPolynomial σ K ↦ p.coeff (Finsupp.single x 1 + α)) hpq
  simpa only [MvPolynomial.X, MvPolynomial.coeff_monomial_mul, one_mul] using hc
private lemma X_mul_mem_shiftIdealAt_zero_iff (x : σ) {L : Ideal (MvPolynomial σ K)}
    (hL : MvPolynomial.IsMonomialIdeal L) {p : MvPolynomial σ K} :
    MvPolynomial.X x * p ∈ shiftIdealAt K x 0 L ↔ p ∈ L := by
  rw [shiftIdealAt_zero_eq_span_X_mul x hL, Ideal.mem_span_singleton_mul]
  exact ⟨fun ⟨l, hl, heq⟩ ↦ (mul_X_injective x heq) ▸ hl, fun hp ↦ ⟨p, hp, rfl⟩⟩
private noncomputable def monomialFactorShiftZeroHom (x : σ) {I J : Ideal (MvPolynomial σ K)}
    (hI : MvPolynomial.IsMonomialIdeal I) (hJ : MvPolynomial.IsMonomialIdeal J) :
    MonomialFactor K σ I J →ₗ[MvPolynomial σ K]
      MonomialFactor K σ (shiftIdealAt K x 0 I) (shiftIdealAt K x 0 J) :=
  let raw : ↥I →ₗ[MvPolynomial σ K] ↥(shiftIdealAt K x 0 I) :=
    { toFun := fun a ↦ ⟨MvPolynomial.X x * a.1, (X_mul_mem_shiftIdealAt_zero_iff x hI).mpr a.2⟩
      map_add' := fun a b ↦ Subtype.ext (mul_add (MvPolynomial.X x) a.1 b.1)
      map_smul' := fun s a ↦ Subtype.ext (by
        change MvPolynomial.X x * (s * a.1) = s * (MvPolynomial.X x * a.1); ring) }
  Submodule.liftQ _ ((Submodule.mkQ _).comp raw) fun a ha ↦ by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    exact (X_mul_mem_shiftIdealAt_zero_iff x hJ).mpr (Submodule.mem_comap.mp ha)
private lemma monomialFactorShiftZeroHom_bijective (x : σ) {I J : Ideal (MvPolynomial σ K)}
    (hI : MvPolynomial.IsMonomialIdeal I) (hJ : MvPolynomial.IsMonomialIdeal J) :
    Function.Bijective (monomialFactorShiftZeroHom x hI hJ) := by
  refine ⟨?_, fun q ↦ ?_⟩
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro q hq
    induction q using Submodule.Quotient.induction_on with | H a =>
    rw [LinearMap.mem_ker] at hq
    change (Submodule.Quotient.mk ⟨MvPolynomial.X x * a.1, _⟩ :
      MonomialFactor K σ (shiftIdealAt K x 0 I) (shiftIdealAt K x 0 J)) = 0 at hq
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hq
    have haJ := (X_mul_mem_shiftIdealAt_zero_iff x hJ).mp hq
    rwa [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
  · induction q using Submodule.Quotient.induction_on with | H b =>
    have hbI : b.1 ∈ Ideal.span {MvPolynomial.X x} * I := by
      rw [← shiftIdealAt_zero_eq_span_X_mul x hI]; exact b.2
    obtain ⟨a, haI, heq⟩ := Ideal.mem_span_singleton_mul.mp hbI
    exact ⟨Submodule.Quotient.mk ⟨a, haI⟩, congrArg Submodule.Quotient.mk (Subtype.ext heq)⟩
/-- `MvPolynomial σ K`-linear equivalence between `I / J` and
`shiftIdealAt K x 0 I / shiftIdealAt K x 0 J` induced by left multiplication by `X x`. -/
noncomputable def monomialFactorShiftZeroEquiv (x : σ) {I J : Ideal (MvPolynomial σ K)}
    (hI : MvPolynomial.IsMonomialIdeal I) (hJ : MvPolynomial.IsMonomialIdeal J) :
    MonomialFactor K σ I J ≃ₗ[MvPolynomial σ K]
      MonomialFactor K σ (shiftIdealAt K x 0 I) (shiftIdealAt K x 0 J) :=
  LinearEquiv.ofBijective (monomialFactorShiftZeroHom x hI hJ)
    (monomialFactorShiftZeroHom_bijective x hI hJ)
/-- Definitional characterization of `monomialFactorShiftZeroEquiv` on quotient classes. -/
lemma monomialFactorShiftZeroEquiv_def (x : σ) {I J : Ideal (MvPolynomial σ K)}
    (hI : MvPolynomial.IsMonomialIdeal I) (hJ : MvPolynomial.IsMonomialIdeal J) :
    ∀ a : ↥I, monomialFactorShiftZeroEquiv x hI hJ (Submodule.Quotient.mk a) =
      Submodule.Quotient.mk
        ⟨MvPolynomial.X x * a.1,
          by rw [shiftIdealAt_zero_eq_span_X_mul x hI]
             exact Ideal.mul_mem_mul (Ideal.subset_span rfl) a.2⟩ := fun _ ↦ rfl
/-- Evaluation of `monomialFactorShiftZeroEquiv` on a quotient class `Submodule.Quotient.mk a`. -/
@[simp, grind =] theorem monomialFactorShiftZeroEquiv_apply (x : σ)
    {I J : Ideal (MvPolynomial σ K)} (hI : MvPolynomial.IsMonomialIdeal I)
    (hJ : MvPolynomial.IsMonomialIdeal J) (a : ↥I) :
    monomialFactorShiftZeroEquiv x hI hJ (Submodule.Quotient.mk a) =
      Submodule.Quotient.mk
        ⟨MvPolynomial.X x * a.1,
          by rw [shiftIdealAt_zero_eq_span_X_mul x hI]
             exact Ideal.mul_mem_mul (Ideal.subset_span rfl) a.2⟩ := by rfl
/-- Graded depth invariance of `MonomialFactor K σ I J` under threshold-zero shift
`shiftIdealAt K x 0`. -/
theorem mvPolyGradedDepth_monomialFactor_shiftIdealAt_zero (x : σ)
    {I J : Ideal (MvPolynomial σ K)}
    (hI : MvPolynomial.IsMonomialIdeal I) (hJ : MvPolynomial.IsMonomialIdeal J) :
    mvPolyGradedDepth K σ (MonomialFactor K σ (shiftIdealAt K x 0 I) (shiftIdealAt K x 0 J)) =
      mvPolyGradedDepth K σ (MonomialFactor K σ I J) :=
  (mvPolyGradedDepth_congr (monomialFactorShiftZeroEquiv x hI hJ)).symm
end ShiftZeroEquiv
/-! ### 3. Variable-splitting equivalence and graded depth transfer along variable bijections -/
section VarSplitAndRenameTransfer
/-- Variable-splitting bijection `Option {y : σ // y ≠ x} ≃ σ` sending `none` to `x` and
`some y` to `y.1`. -/
noncomputable def varSplitEquiv {σ : Type*} (x : σ) : Option {y : σ // y ≠ x} ≃ σ where
  toFun | none => x | some y => y.1
  invFun z := by classical exact if h : z = x then none else some ⟨z, h⟩
  left_inv | none => by simp | some ⟨y, hy⟩ => by classical simp [hy]
  right_inv z := by classical by_cases h : z = x <;> simp [h]
/-- Definitional unfolding of `Papers.arxiv_1402_5826.varSplitEquiv`. -/
lemma varSplitEquiv_def {σ : Type*} (x : σ) :
    varSplitEquiv x =
      { toFun := fun o ↦ match o with | none => x | some y => y.1
        invFun := fun z ↦ by classical exact if h : z = x then none else some ⟨z, h⟩
        left_inv := fun o ↦ by cases o with | none => simp | some y => classical simp [y.2]
        right_inv := fun z ↦ by classical by_cases h : z = x <;> simp [h] } := by rfl
/-- `varSplitEquiv x` maps `none` to `x`. -/
@[simp, grind =] theorem varSplitEquiv_none {σ : Type*} (x : σ) : varSplitEquiv x none = x := by
  rfl
/-- `varSplitEquiv x` maps `some y` to `y.1`. -/
@[simp, grind =] theorem varSplitEquiv_some {σ : Type*} (x : σ) (y : {y : σ // y ≠ x}) :
    varSplitEquiv x (some y) = y.1 := by rfl
/-- `(varSplitEquiv x).symm` maps `x` to `none`. -/
@[simp, grind =] theorem varSplitEquiv_symm_self {σ : Type*} (x : σ) :
    (varSplitEquiv x).symm x = none := by classical simp [varSplitEquiv_def]
/-- `(varSplitEquiv x).symm` maps `z ≠ x` to `some ⟨z, hz⟩`. -/
@[simp, grind =] theorem varSplitEquiv_symm_of_ne {σ : Type*} {x z : σ} (hz : z ≠ x) :
    (varSplitEquiv x).symm z = some ⟨z, hz⟩ := by classical simp [varSplitEquiv_def, hz]
private lemma ringEquiv_apply_mem_map_iff {R₁ R₂ : Type*} [CommSemiring R₁] [CommSemiring R₂]
    (e : R₁ ≃+* R₂) (I : Ideal R₁) (p : R₁) : e p ∈ Ideal.map e.toRingHom I ↔ p ∈ I := by
  refine ⟨fun hp ↦ ?_, fun hp ↦ Ideal.mem_map_of_mem e.toRingHom hp⟩
  have hle : Ideal.map e.toRingHom I ≤ Ideal.comap e.symm.toRingHom I :=
    Ideal.map_le_iff_le_comap.mpr fun q hq ↦ by
      rw [Ideal.mem_comap, Ideal.mem_comap]; simpa using hq
  simpa using Ideal.mem_comap.mp (hle hp)
private lemma map_ringEquiv_symm_eq_comap {R₁ R₂ : Type*} [CommSemiring R₁] [CommSemiring R₂]
    (e : R₁ ≃+* R₂) (I : Ideal R₂) :
    Ideal.map e.symm.toRingHom I = Ideal.comap e.toRingHom I := by
  ext p; rw [Ideal.mem_comap]; simpa using ringEquiv_apply_mem_map_iff e.symm I (e p)
private lemma map_ringEquiv_map_symm {R₁ R₂ : Type*} [CommSemiring R₁] [CommSemiring R₂]
    (e : R₁ ≃+* R₂) (I : Ideal R₂) :
    Ideal.map e.toRingHom (Ideal.map e.symm.toRingHom I) = I := by
  rw [Ideal.map_map, e.toRingHom_comp_symm_toRingHom, Ideal.map_id]
private lemma moduleCat_depth_restrictScalars_of_ringEquiv.{w} {R₁ R₂ : Type w}
    [CommRing R₁] [CommRing R₂] (e : R₁ ≃+* R₂) (N M : ModuleCat.{w} R₂) :
    ((ModuleCat.restrictScalars.{w} e.toRingHom).obj N).depth
        ((ModuleCat.restrictScalars.{w} e.toRingHom).obj M) = N.depth M := by
  simp only [ModuleCat.depth]; congr; ext n; refine forall₂_congr fun i _ ↦ ?_
  exact (Equiv.ofBijective _ (Functor.mapExt_bijective_of_preservesProjectiveObjects
    (ModuleCat.restrictScalars.{w} e.toRingHom) N M i)).subsingleton_congr.symm
private def semilinearToRestrictScalars.{w} {R₁ R₂ M₁ M₂ : Type w} [CommRing R₁] [CommRing R₂]
    [AddCommGroup M₁] [Module R₁ M₁] [AddCommGroup M₂] [Module R₂ M₂] (e : R₁ ≃+* R₂)
    [RingHomInvPair (e : R₁ →+* R₂) (e.symm : R₂ →+* R₁)]
    [RingHomInvPair (e.symm : R₂ →+* R₁) (e : R₁ →+* R₂)] (f : M₁ ≃ₛₗ[(e : R₁ →+* R₂)] M₂) :
    M₁ ≃ₗ[R₁] ↥((ModuleCat.restrictScalars.{w} e.toRingHom).obj (ModuleCat.of R₂ M₂)) :=
  { toFun := f.toFun, invFun := f.invFun, left_inv := f.left_inv, right_inv := f.right_inv,
    map_add' := f.map_add', map_smul' := fun r x ↦ f.map_smul' r x }
private noncomputable def quotientRestrictScalarsLinearEquiv.{w} {R₁ R₂ : Type w}
    [CommRing R₁] [CommRing R₂] (e : R₁ ≃+* R₂) (𝔪₁ : Ideal R₁) :
    (R₁ ⧸ 𝔪₁) ≃ₗ[R₁]
      (ModuleCat.restrictScalars.{w} e.toRingHom).obj
        (ModuleCat.of R₂ (R₂ ⧸ Ideal.map e.toRingHom 𝔪₁)) := by
  have : RingHomInvPair (e : R₁ →+* R₂) (e.symm : R₂ →+* R₁) :=
    ⟨e.symm_toRingHom_comp_toRingHom, e.toRingHom_comp_symm_toRingHom⟩
  have : RingHomInvPair (e.symm : R₂ →+* R₁) (e : R₁ →+* R₂) :=
    ⟨e.toRingHom_comp_symm_toRingHom, e.symm_toRingHom_comp_toRingHom⟩
  have hmap : Submodule.map (e.toSemilinearEquiv : R₁ →ₛₗ[(e : R₁ →+* R₂)] R₂)
      (𝔪₁ : Submodule R₁ R₁) = (Ideal.map e.toRingHom 𝔪₁ : Submodule R₂ R₂) := by
    ext y; simp only [Submodule.mem_map]
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ Ideal.mem_map_of_mem e.toRingHom hx, fun hy ↦ ?_⟩
    refine ⟨e.symm y, (ringEquiv_apply_mem_map_iff e 𝔪₁ (e.symm y)).mp ?_, e.apply_symm_apply y⟩
    rwa [e.apply_symm_apply]
  exact semilinearToRestrictScalars e
    (Submodule.Quotient.equiv (𝔪₁ : Submodule R₁ R₁)
      (Ideal.map e.toRingHom 𝔪₁ : Submodule R₂ R₂) e.toSemilinearEquiv hmap)
section RenameEquivMonomial
variable {K : Type u} {σ₁ σ₂ σ : Type v} [CommRing K]
/-- Pushing a monomial ideal forward along `MvPolynomial.renameEquiv K φ` yields a monomial
ideal. -/
theorem isMonomialIdeal_map_renameEquiv (φ : σ₁ ≃ σ₂) {I : Ideal (MvPolynomial σ₁ K)}
    (hI : MvPolynomial.IsMonomialIdeal I) :
    MvPolynomial.IsMonomialIdeal (Ideal.map (MvPolynomial.renameEquiv K φ).toRingHom I) :=
  isMonomialIdeal_map_rename φ hI
/-- Pushing a monomial ideal forward along `(MvPolynomial.renameEquiv K φ).symm` yields a monomial
ideal. -/
theorem isMonomialIdeal_map_renameEquiv_symm (φ : σ₁ ≃ σ₂) {I : Ideal (MvPolynomial σ₂ K)}
    (hI : MvPolynomial.IsMonomialIdeal I) :
    MvPolynomial.IsMonomialIdeal (Ideal.map (MvPolynomial.renameEquiv K φ).symm.toRingHom I) := by
  rw [MvPolynomial.renameEquiv_symm]; exact isMonomialIdeal_map_renameEquiv φ.symm hI
/-- Pulling a monomial ideal back along `MvPolynomial.renameEquiv K φ` yields a monomial ideal. -/
theorem isMonomialIdeal_comap_renameEquiv (φ : σ₁ ≃ σ₂) {I : Ideal (MvPolynomial σ₂ K)}
    (hI : MvPolynomial.IsMonomialIdeal I) :
    MvPolynomial.IsMonomialIdeal (Ideal.comap (MvPolynomial.renameEquiv K φ).toRingHom I) := by
  rw [← map_ringEquiv_symm_eq_comap (MvPolynomial.renameEquiv K φ).toRingEquiv I]
  exact isMonomialIdeal_map_renameEquiv_symm φ hI
private lemma map_renameEquiv_map_symm (φ : σ₁ ≃ σ₂) (I : Ideal (MvPolynomial σ₂ K)) :
    Ideal.map (MvPolynomial.renameEquiv K φ).toRingHom
      (Ideal.map (MvPolynomial.renameEquiv K φ).symm.toRingHom I) = I :=
  map_ringEquiv_map_symm (MvPolynomial.renameEquiv K φ).toRingEquiv I
private lemma map_renameEquiv_symm_map (φ : σ₁ ≃ σ₂) (I : Ideal (MvPolynomial σ₁ K)) :
    Ideal.map (MvPolynomial.renameEquiv K φ).symm.toRingHom
      (Ideal.map (MvPolynomial.renameEquiv K φ).toRingHom I) = I :=
  map_ringEquiv_map_symm (MvPolynomial.renameEquiv K φ).toRingEquiv.symm I
/-- Pulling an ideal back along `MvPolynomial.renameEquiv K (varSplitEquiv x)` coincides with
pushing it forward along `(MvPolynomial.renameEquiv K (varSplitEquiv x)).symm`. -/
theorem comap_varSplitEquiv_eq_map_symm (x : σ) (I : Ideal (MvPolynomial σ K)) :
    Ideal.comap (MvPolynomial.renameEquiv K (varSplitEquiv x)).toRingHom I =
      Ideal.map (MvPolynomial.renameEquiv K (varSplitEquiv x)).symm.toRingHom I :=
  (map_ringEquiv_symm_eq_comap (MvPolynomial.renameEquiv K (varSplitEquiv x)).toRingEquiv I).symm
/-- Pushing forward along `renameEquiv K (varSplitEquiv x)` cancels its inverse. -/
theorem map_varSplitEquiv_map_symm (x : σ) (I : Ideal (MvPolynomial σ K)) :
    Ideal.map (MvPolynomial.renameEquiv K (varSplitEquiv x)).toRingHom
      (Ideal.map (MvPolynomial.renameEquiv K (varSplitEquiv x)).symm.toRingHom I) = I :=
  map_renameEquiv_map_symm (varSplitEquiv x) I
/-- Pushing forward along `(renameEquiv K (varSplitEquiv x)).symm` reflects and preserves ideal
inclusion. -/
theorem map_varSplitEquiv_symm_le_iff (x : σ) {I J : Ideal (MvPolynomial σ K)} :
    Ideal.map (MvPolynomial.renameEquiv K (varSplitEquiv x)).symm.toRingHom I ≤
        Ideal.map (MvPolynomial.renameEquiv K (varSplitEquiv x)).symm.toRingHom J ↔ I ≤ J :=
  ⟨fun h ↦ by
    have h' := Ideal.map_mono (f := (MvPolynomial.renameEquiv K (varSplitEquiv x)).toRingHom) h
    rwa [map_varSplitEquiv_map_symm, map_varSplitEquiv_map_symm] at h', Ideal.map_mono⟩
private lemma mapDomain_shiftExponentAt (φ : σ₁ ≃ σ₂) (a : σ₁) (k : ℕ) (α : σ₁ →₀ ℕ) :
    (shiftExponentAt a k α).mapDomain φ = shiftExponentAt (φ a) k (α.mapDomain φ) := by
  ext y; obtain ⟨z, rfl⟩ := φ.surjective y
  rw [Finsupp.mapDomain_apply_of_injective φ.injective]
  by_cases hza : z = a
  · subst hza; rw [shiftExponentAt_apply_same, shiftExponentAt_apply_same,
      Finsupp.mapDomain_apply_of_injective φ.injective]
  · rw [shiftExponentAt_apply_ne k α hza,
      shiftExponentAt_apply_ne k (α.mapDomain φ) (φ.injective.ne hza),
      Finsupp.mapDomain_apply_of_injective φ.injective]
private lemma mapDomain_le_iff_of_equiv (φ : σ₁ ≃ σ₂) (α β : σ₁ →₀ ℕ) :
    α.mapDomain φ ≤ β.mapDomain φ ↔ α ≤ β := by
  refine ⟨fun h z ↦ ?_, fun h y ↦ ?_⟩
  · simpa only [Finsupp.mapDomain_apply_of_injective φ.injective] using h (φ z)
  · obtain ⟨z, rfl⟩ := φ.surjective y
    simpa only [Finsupp.mapDomain_apply_of_injective φ.injective] using h z
private lemma minimalMonomialExponents_map_renameEquiv (φ : σ₁ ≃ σ₂)
    (I : Ideal (MvPolynomial σ₁ K)) :
    MvPolynomial.minimalMonomialExponents
        (Ideal.map (MvPolynomial.renameEquiv K φ).toRingHom I) =
      Finsupp.mapDomain φ '' MvPolynomial.minimalMonomialExponents I := by
  let e := (MvPolynomial.renameEquiv K φ).toRingEquiv
  have hmem_up : ∀ α : σ₁ →₀ ℕ,
      α.mapDomain φ ∈ MvPolynomial.monomialUpperSet (Ideal.map e.toRingHom I) ↔
        α ∈ MvPolynomial.monomialUpperSet I := fun α ↦ by
    rw [MvPolynomial.mem_monomialUpperSet_iff, MvPolynomial.mem_monomialUpperSet_iff]
    have hren : e (MvPolynomial.monomial α (1 : K)) =
        MvPolynomial.monomial (α.mapDomain φ) (1 : K) := MvPolynomial.rename_monomial φ α 1
    rw [← hren]; exact ringEquiv_apply_mem_map_iff e I _
  ext β
  obtain ⟨α, rfl⟩ : ∃ α : σ₁ →₀ ℕ, α.mapDomain φ = β :=
    ⟨β.mapDomain φ.symm,
      by rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]⟩
  simp only [MvPolynomial.mem_minimalMonomialExponents_iff, Set.mem_image,
    (Finsupp.mapDomain_injective φ.injective).eq_iff, exists_eq_right]
  refine ⟨fun h ↦ ⟨(hmem_up α).mp h.prop, fun γ hγ hle ↦ ?_⟩,
    fun h ↦ ⟨(hmem_up α).mpr h.prop, fun δ hδ hle ↦ ?_⟩⟩
  · exact (mapDomain_le_iff_of_equiv φ α γ).mp
      (h.le_of_le ((hmem_up γ).mpr hγ) ((mapDomain_le_iff_of_equiv φ γ α).mpr hle))
  · obtain ⟨γ, rfl⟩ : ∃ γ : σ₁ →₀ ℕ, γ.mapDomain φ = δ :=
      ⟨δ.mapDomain φ.symm,
        by rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]⟩
    exact (mapDomain_le_iff_of_equiv φ α γ).mpr
      (h.le_of_le ((hmem_up γ).mp hδ) ((mapDomain_le_iff_of_equiv φ γ α).mp hle))
/-- `shiftIdealAt` commutes with pushing forward along any variable bijection `φ : σ₁ ≃ σ₂`. -/
theorem map_renameEquiv_shiftIdealAt (φ : σ₁ ≃ σ₂) (a : σ₁) (k : ℕ)
    (I : Ideal (MvPolynomial σ₁ K)) :
    Ideal.map (MvPolynomial.renameEquiv K φ).toRingHom (shiftIdealAt K a k I) =
      shiftIdealAt K (φ a) k (Ideal.map (MvPolynomial.renameEquiv K φ).toRingHom I) := by
  rw [shiftIdealAt_def, Ideal.map_span, shiftIdealAt_def,
    minimalMonomialExponents_map_renameEquiv, Set.image_image, Set.image_image]
  congr 1; refine Set.image_congr fun α _ ↦ ?_
  change MvPolynomial.rename φ (MvPolynomial.monomial _ 1) = MvPolynomial.monomial _ 1
  rw [MvPolynomial.rename_monomial, mapDomain_shiftExponentAt]
/-- Conjugating `shiftIdealAt K none k` by `MvPolynomial.renameEquiv K (varSplitEquiv x)` yields
`shiftIdealAt K x k` on `MvPolynomial σ K`. -/
theorem map_varSplitEquiv_shiftIdealAt_none (x : σ) (k : ℕ) (I : Ideal (MvPolynomial σ K)) :
    Ideal.map (MvPolynomial.renameEquiv K (varSplitEquiv x)).toRingHom
      (shiftIdealAt K (none : Option {y : σ // y ≠ x}) k
        (Ideal.map (MvPolynomial.renameEquiv K (varSplitEquiv x)).symm.toRingHom I)) =
      shiftIdealAt K x k I := by
  rw [map_renameEquiv_shiftIdealAt, varSplitEquiv_none, map_varSplitEquiv_map_symm]
private noncomputable def factorRestrictScalarsLinearEquiv (φ : σ₁ ≃ σ₂)
    (I J : Ideal (MvPolynomial σ₁ K)) :
    MonomialFactor K σ₁ I J ≃ₗ[MvPolynomial σ₁ K]
      (ModuleCat.restrictScalars.{max u v} (MvPolynomial.renameEquiv K φ).toRingHom).obj
        (ModuleCat.of (MvPolynomial σ₂ K)
          (MonomialFactor K σ₂
            (Ideal.map (MvPolynomial.renameEquiv K φ).toRingHom I)
            (Ideal.map (MvPolynomial.renameEquiv K φ).toRingHom J))) := by
  let R₁ := MvPolynomial σ₁ K; let R₂ := MvPolynomial σ₂ K
  let e : R₁ ≃+* R₂ := (MvPolynomial.renameEquiv K φ).toRingEquiv
  have : RingHomInvPair (e : R₁ →+* R₂) (e.symm : R₂ →+* R₁) :=
    ⟨e.symm_toRingHom_comp_toRingHom, e.toRingHom_comp_symm_toRingHom⟩
  have : RingHomInvPair (e.symm : R₂ →+* R₁) (e : R₁ →+* R₂) :=
    ⟨e.toRingHom_comp_symm_toRingHom, e.symm_toRingHom_comp_toRingHom⟩
  let I₂ := Ideal.map e.toRingHom I; let J₂ := Ideal.map e.toRingHom J
  let eI : ↥I ≃ₛₗ[(e : R₁ →+* R₂)] ↥I₂ :=
    { toFun := fun a ↦ ⟨e a.1, Ideal.mem_map_of_mem e.toRingHom a.2⟩
      invFun := fun b ↦ ⟨e.symm b.1,
        (ringEquiv_apply_mem_map_iff e I (e.symm b.1)).mp ((e.apply_symm_apply b.1).symm ▸ b.2)⟩
      left_inv := fun a ↦ Subtype.ext (e.symm_apply_apply a.1)
      right_inv := fun b ↦ Subtype.ext (e.apply_symm_apply b.1)
      map_add' := fun a b ↦ Subtype.ext (map_add e a.1 b.1)
      map_smul' := fun r a ↦ Subtype.ext (map_mul e r a.1) }
  have hmap : Submodule.map (eI : ↥I →ₛₗ[(e : R₁ →+* R₂)] ↥I₂) (Submodule.comap I.subtype J) =
      Submodule.comap I₂.subtype J₂ := by
    ext b; simp only [Submodule.mem_map, Submodule.mem_comap]
    refine ⟨fun ⟨a, ha, hab⟩ ↦ hab ▸ Ideal.mem_map_of_mem e.toRingHom ha, fun hb ↦ ?_⟩
    refine ⟨eI.symm b, (ringEquiv_apply_mem_map_iff e J (e.symm b.1)).mp ?_, eI.apply_symm_apply b⟩
    change e (e.symm b.1) ∈ J₂; rwa [e.apply_symm_apply]
  exact semilinearToRestrictScalars e (Submodule.Quotient.equiv _ _ eI hmap)
private lemma map_renameEquiv_coordVarIdeal_univ (φ : σ₁ ≃ σ₂) :
    Ideal.map (MvPolynomial.renameEquiv K φ).toRingHom (coordVarIdeal K (Set.univ : Set σ₁)) =
      coordVarIdeal K (Set.univ : Set σ₂) := by
  rw [coordVarIdeal_def, coordVarIdeal_def, Ideal.map_span]
  congr 1; ext p; simp only [Set.mem_image, Set.mem_univ, true_and]
  exact ⟨by rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨φ i, (MvPolynomial.rename_X φ i).symm⟩,
    by rintro ⟨j, rfl⟩; refine ⟨MvPolynomial.X (φ.symm j), ⟨φ.symm j, rfl⟩, ?_⟩
       change MvPolynomial.rename φ (MvPolynomial.X (φ.symm j)) = MvPolynomial.X j
       rw [MvPolynomial.rename_X, φ.apply_symm_apply]⟩
/-- Graded depth invariance of `MonomialFactor` along any variable bijection `φ : σ₁ ≃ σ₂`. -/
theorem mvPolyGradedDepth_monomialFactor_map_renameEquiv (φ : σ₁ ≃ σ₂)
    (I J : Ideal (MvPolynomial σ₁ K)) :
    mvPolyGradedDepth K σ₂
      (MonomialFactor K σ₂
        (Ideal.map (MvPolynomial.renameEquiv K φ).toRingHom I)
        (Ideal.map (MvPolynomial.renameEquiv K φ).toRingHom J)) =
      mvPolyGradedDepth K σ₁ (MonomialFactor K σ₁ I J) := by
  let R₁ := MvPolynomial σ₁ K; let R₂ := MvPolynomial σ₂ K
  let e : R₁ ≃+* R₂ := (MvPolynomial.renameEquiv K φ).toRingEquiv
  let 𝔪₁ := coordVarIdeal K (Set.univ : Set σ₁)
  let 𝔪₂ := coordVarIdeal K (Set.univ : Set σ₂)
  have h𝔪 : Ideal.map e.toRingHom 𝔪₁ = 𝔪₂ := map_renameEquiv_coordVarIdeal_univ φ
  let M₁ := MonomialFactor K σ₁ I J
  let M₂ := MonomialFactor K σ₂ (Ideal.map e.toRingHom I) (Ideal.map e.toRingHom J)
  rw [mvPolyGradedDepth_def, mvPolyGradedDepth_def, Ideal.depth, Ideal.depth,
    ModuleCat.depth_eq_of_linearEquiv (Shrink.linearEquiv R₂ (R₂ ⧸ 𝔪₂)) (LinearEquiv.refl R₂ M₂),
    ModuleCat.depth_eq_of_linearEquiv (Shrink.linearEquiv R₁ (R₁ ⧸ 𝔪₁)) (LinearEquiv.refl R₁ M₁),
    ← moduleCat_depth_restrictScalars_of_ringEquiv e
      (ModuleCat.of R₂ (R₂ ⧸ 𝔪₂)) (ModuleCat.of R₂ M₂), ← h𝔪]
  exact (ModuleCat.depth_eq_of_linearEquiv
    (quotientRestrictScalarsLinearEquiv e 𝔪₁)
    (factorRestrictScalarsLinearEquiv φ I J)).symm
/-- Graded depth invariance of `MonomialFactor` under inverse variable-splitting along
`varSplitEquiv x`. -/
theorem mvPolyGradedDepth_monomialFactor_map_varSplitEquiv_symm (x : σ)
    (I J : Ideal (MvPolynomial σ K)) :
    mvPolyGradedDepth K (Option {y : σ // y ≠ x})
      (MonomialFactor K (Option {y : σ // y ≠ x})
        (Ideal.map (MvPolynomial.renameEquiv K (varSplitEquiv x)).symm.toRingHom I)
        (Ideal.map (MvPolynomial.renameEquiv K (varSplitEquiv x)).symm.toRingHom J)) =
      mvPolyGradedDepth K σ (MonomialFactor K σ I J) := by
  have h := mvPolyGradedDepth_monomialFactor_map_renameEquiv (varSplitEquiv x)
    (Ideal.map (MvPolynomial.renameEquiv K (varSplitEquiv x)).symm.toRingHom I)
    (Ideal.map (MvPolynomial.renameEquiv K (varSplitEquiv x)).symm.toRingHom J)
  rwa [map_varSplitEquiv_map_symm, map_varSplitEquiv_map_symm, eq_comm] at h
end RenameEquivMonomial
end VarSplitAndRenameTransfer
end Papers.arxiv_1402_5826
