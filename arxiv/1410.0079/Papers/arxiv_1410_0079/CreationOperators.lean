module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "Dual immaculate creation
   operators and a dendriform algebra structure on the quasisymmetric functions",
   arXiv:1410.0079v10, https://arxiv.org/abs/1410.0079, DOI:
   https://doi.org/10.4153/CJM-2016-018-8. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1410_0079.AntipodeIdentities
public import Papers.arxiv_1410_0079.DualImmaculate

/-!
# Zabrocki Creation Operators and Perpendicular Ribbon Identities

Formalizes Section 5 (`sect.zabrocki`) of Darij Grinberg, *"Dual immaculate creation operators
and a dendriform algebra structure on the quasisymmetric functions"* (`arXiv:1410.0079v10`), under
standard Lean axioms and without any topological assumption on the base ring `R`:

- Finite-support bounds for `NSym.perpSeriesOp R (NSym.RBasis (NSym.compOmega α)) f` via
  `qsymWeightBound`, and dual-basis expansion in `(NSym.fundamentalQSymSeries R, NSym.RBasis)`.
- Lemma 5.4 (`verlong` Lemma 5.5, `lem.hmDless.lem`): unconditional identity
  `sum_antipode_belgthor_perp_eq_prec_add`, generalized statement
  `sum_antipode_belgthor_perp_eq_prec` (`constantCoeff a.1 = 0 ∨ counitQSymSeries R f = 0`), and
  sharpness witness `sum_antipode_belgthor_perp_one_one_ne_prec` at `a = 1, f = 1`.
- Theorem 5.3 (`verlong` Theorem 5.4, `thm.hmDless`) and Corollary 5.5 (`verlong` Corollary 5.6,
  `cor.zabrocki`): unconditional formula `completeHomogQSym_qsymPrec_eq_sum`, Zabrocki's operator
  `creationOperator`, and the creation identities `dualImmaculateSeries_cons_eq_creationOperator`
  and `dualImmaculateSeries_eq_foldr_creationOperator`.
- Proposition 5.6 (`verlong` Proposition 5.7, `prop.hmDless.analogue0`):
  `counit_eq_sum_fundamental_perp`.
- Proposition 5.7 (`verlong` Proposition 5.8, `prop.hmDless.analogue-`): `fundamentalTrunc`
  (`F_α^{\m}`) and `sum_fundamentalTrunc_perp_eq_counit_perp_replicate`.

Note on Lemma 5.4 (`verlong` Lemma 5.5, `lem.hmDless.lem`): in `v10`, Lemma 5.4 assumes that the
constant term of `a` is `0`. Here `sum_antipode_belgthor_perp_eq_prec_add` proves the exact
unconditional identity adding `algebraMap R _ (constantCoeff a.1 * counitQSymSeries R f)`,
`sum_antipode_belgthor_perp_eq_prec` strictly generalizes Lemma 5.4 to
`constantCoeff a.1 = 0 ∨ counitQSymSeries R f = 0`, and
`sum_antipode_belgthor_perp_one_one_ne_prec` witnesses sharpness of the `v10` hypothesis at
`a = 1, f = 1` (`1 ≠ 0` over any nontrivial commutative ring `R`). Theorem 5.3 (`thm.hmDless`)
holds unconditionally since `constantCoeff (completeHomogQSym R m.val) = 0` for every `m : ℕ+`.

## Main declarations

- `qsymWeightBound`, `perpSeriesOp_RBasis_qsymMonomial_eq_zero_of_lt`,
  `perpSeriesOp_RBasis_eq_zero_of_weight_lt`, `perpSeriesOp_RBasis_compOmega_eq_zero_of_weight_lt`,
  `finite_support_perpSeriesOp_RBasis_compOmega`,
  `eq_sum_nsymQSymSeriesPairing_RBasis_smul_fundamentalQSymSeries`.
- `sum_antipode_belgthor_perp_eq_prec_add`, `sum_antipode_belgthor_perp_eq_prec`,
  `sum_antipode_belgthor_perp_one_one_ne_prec`.
- `constantCoeff_completeHomogQSym`, `completeHomogQSym_qsymPrec_eq_sum`, `creationOperator`,
  `creationOperator_apply_eq_qsymPrec`, `dualImmaculateSeries_cons_eq_creationOperator`,
  `dualImmaculateSeries_eq_foldr_creationOperator`.
- `counit_eq_sum_fundamental_perp`.
- `fundamentalTrunc`, `sum_fundamentalTrunc_perp_eq_counit_perp_replicate`.
-/

public section

namespace Papers.arxiv_1410_0079

open Finset

/-! ### 1. Weight Bounds, Finite Support, and Dual-Basis Expansion -/

section FiniteSupportAndDuality

/-- Upper bound on the composition weights occurring in the monomial expansion of
`f : NSym.QSymSeries R`. -/
noncomputable def qsymWeightBound (R : Type*) [CommSemiring R] (f : NSym.QSymSeries R) : ℕ :=
  ((NSym.qsymEquivSeries R).symm f).support.sup NSym.compWeight

theorem qsymWeightBound_def (R : Type*) [CommSemiring R] (f : NSym.QSymSeries R) :
    qsymWeightBound R f = ((NSym.qsymEquivSeries R).symm f).support.sup NSym.compWeight := by
  rw [qsymWeightBound]

private lemma compWeight_le_qsymWeightBound {R : Type*} [CommSemiring R] {f : NSym.QSymSeries R}
    {β : List ℕ+} (hβ : β ∈ ((NSym.qsymEquivSeries R).symm f).support) :
    NSym.compWeight β ≤ qsymWeightBound R f := by
  rw [qsymWeightBound_def]
  exact Finset.le_sup (f := NSym.compWeight) hβ

private lemma qsymWeightBound_le_iff {R : Type*} [CommSemiring R] {f : NSym.QSymSeries R}
    {N : ℕ} :
    qsymWeightBound R f ≤ N ↔
      ∀ μ : List ℕ+, N < NSym.compWeight μ → ((NSym.qsymEquivSeries R).symm f) μ = 0 := by
  rw [qsymWeightBound_def, Finset.sup_le_iff]
  refine ⟨fun h μ hlt ↦ ?_, fun h μ hμ ↦ ?_⟩
  · by_contra hnz
    exact absurd (h μ (Finsupp.mem_support_iff.mpr hnz)) (not_le_of_gt hlt)
  · by_contra hnot
    exact (Finsupp.mem_support_iff.mp hμ) (h μ (lt_of_not_ge hnot))

private lemma qsymSeries_eq_sum_qsymMonomial {R : Type*} [CommSemiring R]
    (f : NSym.QSymSeries R) :
    f = ∑ β ∈ ((NSym.qsymEquivSeries R).symm f).support,
      NSym.coeffM β ((NSym.qsymEquivSeries R).symm f) • NSym.qsymMonomial R β := by
  conv_lhs => rw [← (NSym.qsymEquivSeries R).apply_symm_apply f]
  conv_lhs => rw [NSym.eq_sum_coeffM_smul_monomialQSym ((NSym.qsymEquivSeries R).symm f)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [map_smul, NSym.qsymEquivSeries_monomialQSym]

private lemma compWeight_drop_le (β : List ℕ+) (k : ℕ) :
    NSym.compWeight (β.drop k) ≤ NSym.compWeight β := by
  conv_rhs => rw [← List.take_append_drop k β, NSym.compWeight_append]
  exact Nat.le_add_left _ _

/-- Vanishing of `R_α^⊥(M_β)` when `|β| < |α|`. -/
theorem perpSeriesOp_RBasis_qsymMonomial_eq_zero_of_lt {R : Type*} [CommRing R]
    {α β : List ℕ+} (hlt : NSym.compWeight β < NSym.compWeight α) :
    NSym.perpSeriesOp R (NSym.RBasis α) (NSym.qsymMonomial R β) = 0 := by
  classical
  rw [NSym.perpSeriesOp_RBasis_qsymMonomial]
  refine Finset.sum_eq_zero fun γ hγ ↦ ?_
  have hw : NSym.compWeight γ = NSym.compWeight α :=
    (NSym.compPartialSums_coarsens_iff.mp (NSym.mem_coarsenings_iff.mp hγ)).1.symm
  have hnot : ¬ (γ <+: β) := fun hpref ↦ by
    rcases hpref with ⟨t, rfl⟩
    rw [NSym.compWeight_append, hw] at hlt
    omega
  simp [hnot]

/-- Vanishing of `R_α^⊥(f)` when `qsymWeightBound R f < |α|`. -/
theorem perpSeriesOp_RBasis_eq_zero_of_weight_lt {R : Type*} [CommRing R]
    (f : NSym.QSymSeries R) {α : List ℕ+} (hlt : qsymWeightBound R f < NSym.compWeight α) :
    NSym.perpSeriesOp R (NSym.RBasis α) f = 0 := by
  conv_lhs => rw [qsymSeries_eq_sum_qsymMonomial f]
  rw [map_sum]
  refine Finset.sum_eq_zero fun β hβ ↦ ?_
  rw [map_smul, perpSeriesOp_RBasis_qsymMonomial_eq_zero_of_lt
    (lt_of_le_of_lt (compWeight_le_qsymWeightBound hβ) hlt), smul_zero]

/-- Vanishing of `R_{ω(α)}^⊥(f)` when `qsymWeightBound R f < |α|`. -/
theorem perpSeriesOp_RBasis_compOmega_eq_zero_of_weight_lt {R : Type*} [CommRing R]
    (f : NSym.QSymSeries R) {α : List ℕ+} (hlt : qsymWeightBound R f < NSym.compWeight α) :
    NSym.perpSeriesOp R (NSym.RBasis (NSym.compOmega α)) f = 0 :=
  perpSeriesOp_RBasis_eq_zero_of_weight_lt f
    (by rwa [NSym.compWeight_compOmega])

private lemma mem_compsLeWeight_iff (N : ℕ) (α : List ℕ+) :
    α ∈ (Finset.range (N + 1)).biUnion NSym.compsOfWeight ↔ NSym.compWeight α ≤ N := by
  simp [Finset.mem_biUnion, Finset.mem_range, NSym.mem_compsOfWeight_iff]

/-- Only finitely many compositions `α` satisfy `R_{ω(α)}^⊥(f) ≠ 0`. -/
theorem finite_support_perpSeriesOp_RBasis_compOmega {R : Type*} [CommRing R]
    (f : NSym.QSymSeries R) :
    (Function.support fun α : List ℕ+ ↦
      NSym.perpSeriesOp R (NSym.RBasis (NSym.compOmega α)) f).Finite := by
  refine (((Finset.range (qsymWeightBound R f + 1)).biUnion NSym.compsOfWeight).finite_toSet).subset
    fun α hα ↦ ?_
  rw [Finset.mem_coe, mem_compsLeWeight_iff]
  by_contra hnot
  exact hα (perpSeriesOp_RBasis_compOmega_eq_zero_of_weight_lt f (not_le.mp hnot))

private lemma finset_finsum_eq_sum_compsLeWeight {R M : Type*} [CommRing R] [AddCommMonoid M]
    (f : NSym.QSymSeries R) {N : ℕ} (hN : qsymWeightBound R f ≤ N)
    (T : List ℕ+ → NSym.QSymSeries R → M)
    (hzero : ∀ α, T α 0 = 0) :
    (∑ᶠ α : List ℕ+, T α (NSym.perpSeriesOp R (NSym.RBasis (NSym.compOmega α)) f)) =
      ∑ α ∈ (Finset.range (N + 1)).biUnion NSym.compsOfWeight,
        T α (NSym.perpSeriesOp R (NSym.RBasis (NSym.compOmega α)) f) := by
  refine finsum_eq_sum_of_support_subset _ fun α hα ↦ ?_
  rw [Finset.mem_coe, mem_compsLeWeight_iff]
  by_contra hnot
  have hz : NSym.perpSeriesOp R (NSym.RBasis (NSym.compOmega α)) f = 0 :=
    perpSeriesOp_RBasis_compOmega_eq_zero_of_weight_lt f (lt_of_le_of_lt hN (not_le.mp hnot))
  exact hα (by dsimp only; rw [hz, hzero])

/-- Preserving weight bounds under `perpSeriesOp R (NSym.RBasis γ)`:
`qsymWeightBound R (R_γ^⊥ f) ≤ qsymWeightBound R f`. -/
theorem qsymWeightBound_perpSeriesOp_RBasis_le {R : Type*} [CommRing R]
    (γ : List ℕ+) (f : NSym.QSymSeries R) :
    qsymWeightBound R (NSym.perpSeriesOp R (NSym.RBasis γ) f) ≤ qsymWeightBound R f := by
  classical
  refine qsymWeightBound_le_iff.mpr fun μ hlt ↦ ?_
  have hf := qsymSeries_eq_sum_qsymMonomial f
  have hperp : NSym.perpSeriesOp R (NSym.RBasis γ) f =
      ∑ β ∈ ((NSym.qsymEquivSeries R).symm f).support,
        NSym.coeffM β ((NSym.qsymEquivSeries R).symm f) •
          ∑ δ ∈ NSym.coarsenings γ,
            ((-1 : R) ^ (γ.length - δ.length)) •
              if δ <+: β then NSym.qsymMonomial R (β.drop δ.length) else 0 := by
    conv_lhs => rw [hf, map_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [map_smul, NSym.perpSeriesOp_RBasis_qsymMonomial]
  rw [hperp, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun β hβ ↦ ?_
  rw [map_smul, Finsupp.smul_apply, map_sum, Finsupp.finsetSum_apply]
  suffices hinner : (∑ δ ∈ NSym.coarsenings γ,
      ((NSym.qsymEquivSeries R).symm
        (((-1 : R) ^ (γ.length - δ.length)) •
          if δ <+: β then NSym.qsymMonomial R (β.drop δ.length) else 0)) μ) = 0 by
    rw [hinner, smul_zero]
  refine Finset.sum_eq_zero fun δ _ ↦ ?_
  rw [map_smul, Finsupp.smul_apply]
  split_ifs with hp
  · rw [NSym.qsymEquivSeries_symm_qsymMonomial, NSym.monomialQSym_def]
    by_cases hμ : μ = β.drop δ.length
    · exfalso
      have hle : NSym.compWeight μ ≤ qsymWeightBound R f := by
        rw [hμ]; exact le_trans (compWeight_drop_le β δ.length) (compWeight_le_qsymWeightBound hβ)
      omega
    · rw [Finsupp.single_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hμ), smul_zero]
  · rw [map_zero, Finsupp.zero_apply, smul_zero]

private lemma basisQSymFundamental_repr_eq_pairing {R : Type*} [CommRing R]
    (g : NSym.QSymSeries R) (α : List ℕ+) :
    (NSym.basisQSymFundamental R).repr g α = NSym.nsymQSymSeriesPairing R (NSym.RBasis α) g := by
  let c := (NSym.basisQSymFundamental R).repr g
  have hg : g = ∑ μ ∈ c.support, c μ • NSym.fundamentalQSymSeries R μ := by
    conv_lhs => rw [← (NSym.basisQSymFundamental R).linearCombination_repr g,
      Finsupp.linearCombination_apply]
    change (∑ μ ∈ c.support, c μ • (NSym.basisQSymFundamental R) μ) = _
    simp_rw [NSym.basisQSymFundamental_apply]
  conv_rhs => rw [hg, map_sum]
  simp_rw [map_smul, smul_eq_mul, NSym.nsymQSymSeriesPairing_RBasis_fundamentalQSymSeries]
  by_cases hα : α ∈ c.support
  · rw [Finset.sum_eq_single α]
    · simp [c]
    · intro μ _ hne
      simp [hne.symm]
    · intro hnot; exact absurd hα hnot
  · have hc0 : c α = 0 := Finsupp.notMem_support_iff.mp hα
    change c α = _
    rw [hc0]
    symm
    refine Finset.sum_eq_zero fun μ hμ ↦ ?_
    have hne : α ≠ μ := fun heq ↦ hα (heq ▸ hμ)
    simp [hne]

/-- Dual-basis expansion of `g : NSym.QSymSeries R` in `NSym.fundamentalQSymSeries R` over any
finite set `s` containing `((NSym.basisQSymFundamental R).repr g).support`. -/
theorem eq_sum_nsymQSymSeriesPairing_RBasis_smul_fundamentalQSymSeries {R : Type*} [CommRing R]
    (g : NSym.QSymSeries R) {s : Finset (List ℕ+)}
    (hs : ((NSym.basisQSymFundamental R).repr g).support ⊆ s) :
    g = ∑ α ∈ s, NSym.nsymQSymSeriesPairing R (NSym.RBasis α) g •
      NSym.fundamentalQSymSeries R α := by
  let c := (NSym.basisQSymFundamental R).repr g
  have hg : g = ∑ α ∈ c.support, c α • NSym.fundamentalQSymSeries R α := by
    conv_lhs => rw [← (NSym.basisQSymFundamental R).linearCombination_repr g,
      Finsupp.linearCombination_apply]
    change (∑ α ∈ c.support, c α • (NSym.basisQSymFundamental R) α) = _
    simp_rw [NSym.basisQSymFundamental_apply]
  conv_lhs => rw [hg]
  rw [Finset.sum_subset hs]
  · refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [basisQSymFundamental_repr_eq_pairing]
  · intro α _ hnot
    rw [Finsupp.notMem_support_iff.mp hnot, zero_smul]

/-- Finite support of the pairing coefficients `(R_α, g)`. -/
theorem finite_support_nsymQSymSeriesPairing_RBasis {R : Type*} [CommRing R]
    (g : NSym.QSymSeries R) :
    (Function.support fun α : List ℕ+ ↦ NSym.nsymQSymSeriesPairing R (NSym.RBasis α) g).Finite := by
  refine ((NSym.basisQSymFundamental R).repr g).support.finite_toSet.subset fun α hα ↦ ?_
  rw [Finset.mem_coe, Finsupp.mem_support_iff, basisQSymFundamental_repr_eq_pairing]
  exact hα

/-- Dual-basis expansion of `g : NSym.QSymSeries R` as a `finsum` over all compositions. -/
theorem eq_finsum_nsymQSymSeriesPairing_RBasis_smul_fundamentalQSymSeries {R : Type*} [CommRing R]
    (g : NSym.QSymSeries R) :
    g = ∑ᶠ α : List ℕ+, NSym.nsymQSymSeriesPairing R (NSym.RBasis α) g •
      NSym.fundamentalQSymSeries R α := by
  symm
  calc
    (∑ᶠ α : List ℕ+, NSym.nsymQSymSeriesPairing R (NSym.RBasis α) g •
        NSym.fundamentalQSymSeries R α)
      = ∑ α ∈ ((NSym.basisQSymFundamental R).repr g).support,
          NSym.nsymQSymSeriesPairing R (NSym.RBasis α) g • NSym.fundamentalQSymSeries R α := by
        refine finsum_eq_sum_of_support_subset _ fun α hα ↦ ?_
        rw [Finset.mem_coe, Finsupp.mem_support_iff, basisQSymFundamental_repr_eq_pairing]
        intro hzero
        exact hα (by dsimp only; rw [hzero, zero_smul])
    _ = g := (eq_sum_nsymQSymSeriesPairing_RBasis_smul_fundamentalQSymSeries g
        (Subset.refl _)).symm

end FiniteSupportAndDuality

/-! ### 2. Lemma 5.4 (`lem.hmDless.lem`), Theorem 5.3 (`thm.hmDless`), and Corollary 5.5 -/

section CreationOperators

/-- Unconditional generalization of Lemma 5.4 (`verlong` Lemma 5.5, `lem.hmDless.lem`, finite-sum
form over weights `≤ N` with `qsymWeightBound R f ≤ N`), with the exact constant-term summand
`algebraMap R (NSym.QSymSeries R) (constantCoeff a.1 * counitQSymSeries R f)`. -/
theorem sum_antipode_belgthor_perp_eq_prec_add_finset {R : Type*} [CommRing R]
    (a f : NSym.QSymSeries R) {N : ℕ} (hN : qsymWeightBound R f ≤ N) :
    (∑ α ∈ (Finset.range (N + 1)).biUnion NSym.compsOfWeight,
      (-1 : R) ^ NSym.compWeight α •
        (qsymBelgthor R (NSym.fundamentalQSymSeries R α) a *
          NSym.perpSeriesOp R (NSym.RBasis (NSym.compOmega α)) f)) =
      qsymPrec R a f +
        algebraMap R (NSym.QSymSeries R)
          (MvPowerSeries.constantCoeff a.1 * NSym.counitQSymSeries R f) := by
  classical
  let s₀ : Finset (List ℕ+) := (Finset.range (N + 1)).biUnion NSym.compsOfWeight
  let repr := Coalgebra.Repr.arbitrary R f
  let u : Finset (List ℕ+) :=
    s₀ ∪ repr.index.biUnion fun i ↦ ((NSym.basisQSymFundamental R).repr (repr.left i)).support
  let S : Finset (List ℕ+) := u ∪ u.image NSym.compOmega
  have hs₀u : s₀ ⊆ u := Finset.subset_union_left
  have hs₀S : s₀ ⊆ S := hs₀u.trans Finset.subset_union_left
  have hS_omega : ∀ α ∈ S, NSym.compOmega α ∈ S := fun α hα ↦ by
    rcases Finset.mem_union.mp hα with h | h
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
    · rcases Finset.mem_image.mp h with ⟨β, hβ, rfl⟩
      rw [NSym.compOmega_compOmega]
      exact Finset.mem_union_left _ hβ
  have hS_sum :
      (∑ α ∈ s₀, (-1 : R) ^ NSym.compWeight α •
        (qsymBelgthor R (NSym.fundamentalQSymSeries R α) a *
          NSym.perpSeriesOp R (NSym.RBasis (NSym.compOmega α)) f)) =
      ∑ α ∈ S, (-1 : R) ^ NSym.compWeight α •
        (qsymBelgthor R (NSym.fundamentalQSymSeries R α) a *
          NSym.perpSeriesOp R (NSym.RBasis (NSym.compOmega α)) f) := by
    refine Finset.sum_subset hs₀S fun α _ hnot ↦ ?_
    have hlt : qsymWeightBound R f < NSym.compWeight α :=
      lt_of_le_of_lt hN (not_le.mp fun hle ↦ hnot ((mem_compsLeWeight_iff N α).mpr hle))
    rw [perpSeriesOp_RBasis_compOmega_eq_zero_of_weight_lt f hlt, mul_zero, smul_zero]
  have hreidx :
      (∑ α ∈ S, (-1 : R) ^ NSym.compWeight α •
        (qsymBelgthor R (NSym.fundamentalQSymSeries R α) a *
          NSym.perpSeriesOp R (NSym.RBasis (NSym.compOmega α)) f)) =
      ∑ α ∈ S, (-1 : R) ^ NSym.compWeight α •
        (qsymBelgthor R (NSym.fundamentalQSymSeries R (NSym.compOmega α)) a *
          NSym.perpSeriesOp R (NSym.RBasis α) f) := by
    let e : Equiv.Perm (List ℕ+) :=
      ⟨NSym.compOmega, NSym.compOmega, NSym.compOmega_compOmega, NSym.compOmega_compOmega⟩
    refine Finset.sum_equiv e
      (fun α ↦ ⟨fun h ↦ hS_omega α h, fun h ↦ by
        have := hS_omega (NSym.compOmega α) h
        rwa [NSym.compOmega_compOmega] at this⟩)
      (fun α _ ↦ ?_)
    change (-1 : R) ^ NSym.compWeight α •
        (qsymBelgthor R (NSym.fundamentalQSymSeries R α) a *
          NSym.perpSeriesOp R (NSym.RBasis (NSym.compOmega α)) f) =
      (-1 : R) ^ NSym.compWeight (NSym.compOmega α) •
        (qsymBelgthor R (NSym.fundamentalQSymSeries R (NSym.compOmega (NSym.compOmega α))) a *
          NSym.perpSeriesOp R (NSym.RBasis (NSym.compOmega α)) f)
    rw [NSym.compWeight_compOmega, NSym.compOmega_compOmega]
  have hrepr_sub : ∀ i ∈ repr.index,
      ((NSym.basisQSymFundamental R).repr (repr.left i)).support ⊆ S := fun i hi ↦
    (Finset.subset_biUnion_of_mem
      (fun j ↦ ((NSym.basisQSymFundamental R).repr (repr.left j)).support) hi).trans
      (Finset.subset_union_right.trans Finset.subset_union_left)
  have hexpand :
      (∑ α ∈ S, (-1 : R) ^ NSym.compWeight α •
        (qsymBelgthor R (NSym.fundamentalQSymSeries R (NSym.compOmega α)) a *
          NSym.perpSeriesOp R (NSym.RBasis α) f)) =
      ∑ i ∈ repr.index,
        qsymBelgthor R (HopfAlgebra.antipode R (repr.left i)) a * repr.right i := by
    have hinner : ∀ α ∈ S,
        (-1 : R) ^ NSym.compWeight α •
          (qsymBelgthor R (NSym.fundamentalQSymSeries R (NSym.compOmega α)) a *
            NSym.perpSeriesOp R (NSym.RBasis α) f) =
        ∑ i ∈ repr.index,
          qsymBelgthor R (NSym.nsymQSymSeriesPairing R (NSym.RBasis α) (repr.left i) •
            HopfAlgebra.antipode R (NSym.fundamentalQSymSeries R α)) a * repr.right i := by
      intro α _
      rw [NSym.perpSeriesOp_apply_eq_sum_repr repr, Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [NSym.antipode_fundamentalQSymSeries, map_smul, map_smul, LinearMap.smul_apply,
        LinearMap.smul_apply, smul_mul_assoc, smul_mul_assoc, mul_smul_comm]
      rw [smul_comm]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← Finset.sum_mul]
    congr 1
    have hF := eq_sum_nsymQSymSeriesPairing_RBasis_smul_fundamentalQSymSeries
      (repr.left i) (hrepr_sub i hi)
    conv_rhs => rw [hF]
    simp_rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp only [map_smul, LinearMap.smul_apply]
  rw [hS_sum, hreidx, hexpand]
  apply Subtype.ext
  rw [AddSubmonoidClass.coe_finsetSum]
  have hcoe : (∑ i ∈ repr.index,
      ((qsymBelgthor R (HopfAlgebra.antipode R (repr.left i)) a * repr.right i :
          NSym.QSymSeries R) : MvPowerSeries ℕ+ R)) =
      ∑ i ∈ repr.index,
        belgthor R ((HopfAlgebra.antipode R (repr.left i) : NSym.QSymSeries R) :
          MvPowerSeries ℕ+ R) a.1 * (repr.right i : MvPowerSeries ℕ+ R) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [coe_qsymBelgthor]
  rw [hcoe, sum_belgthor_antipode_mul_eq_prec_add a.1 repr, AddMemClass.coe_add, coe_qsymPrec,
    NSym.counit_QSymSeries_apply]
  congr 1

/-- Unconditional generalization of Lemma 5.4 (`verlong` Lemma 5.5, `lem.hmDless.lem`, `finsum`
form): `∑ᶠ α, (-1)^{|α|} (F_α ⧴ a) R_{ω(α)}^⊥ f = a ≺ f + C(a_0 ε(f))`. -/
theorem sum_antipode_belgthor_perp_eq_prec_add {R : Type*} [CommRing R]
    (a f : NSym.QSymSeries R) :
    (∑ᶠ α : List ℕ+, (-1 : R) ^ NSym.compWeight α •
      (qsymBelgthor R (NSym.fundamentalQSymSeries R α) a *
        NSym.perpSeriesOp R (NSym.RBasis (NSym.compOmega α)) f)) =
      qsymPrec R a f +
        algebraMap R (NSym.QSymSeries R)
          (MvPowerSeries.constantCoeff a.1 * NSym.counitQSymSeries R f) := by
  rw [finset_finsum_eq_sum_compsLeWeight f le_rfl
    (fun α y ↦ (-1 : R) ^ NSym.compWeight α •
      (qsymBelgthor R (NSym.fundamentalQSymSeries R α) a * y)) (by simp)]
  exact sum_antipode_belgthor_perp_eq_prec_add_finset a f le_rfl

/-- Lemma 5.4 (`verlong` Lemma 5.5, `lem.hmDless.lem`, finite-sum form), generalized from
`constantCoeff a.1 = 0` to `constantCoeff a.1 = 0 ∨ counitQSymSeries R f = 0`. -/
theorem sum_antipode_belgthor_perp_eq_prec_finset {R : Type*} [CommRing R]
    (a f : NSym.QSymSeries R) {N : ℕ} (hN : qsymWeightBound R f ≤ N)
    (hzero : MvPowerSeries.constantCoeff a.1 = 0 ∨ NSym.counitQSymSeries R f = 0) :
    (∑ α ∈ (Finset.range (N + 1)).biUnion NSym.compsOfWeight,
      (-1 : R) ^ NSym.compWeight α •
        (qsymBelgthor R (NSym.fundamentalQSymSeries R α) a *
          NSym.perpSeriesOp R (NSym.RBasis (NSym.compOmega α)) f)) =
      qsymPrec R a f := by
  rw [sum_antipode_belgthor_perp_eq_prec_add_finset a f hN]
  rcases hzero with h | h <;> simp [h]

/-- Lemma 5.4 (`verlong` Lemma 5.5, `lem.hmDless.lem`, `finsum` form), generalized from
`constantCoeff a.1 = 0` to `constantCoeff a.1 = 0 ∨ counitQSymSeries R f = 0`. -/
theorem sum_antipode_belgthor_perp_eq_prec {R : Type*} [CommRing R]
    (a f : NSym.QSymSeries R)
    (hzero : MvPowerSeries.constantCoeff a.1 = 0 ∨ NSym.counitQSymSeries R f = 0) :
    (∑ᶠ α : List ℕ+, (-1 : R) ^ NSym.compWeight α •
      (qsymBelgthor R (NSym.fundamentalQSymSeries R α) a *
        NSym.perpSeriesOp R (NSym.RBasis (NSym.compOmega α)) f)) =
      qsymPrec R a f := by
  rw [sum_antipode_belgthor_perp_eq_prec_add a f]
  rcases hzero with h | h <;> simp [h]

/-- Sharpness witness for the zero-constant-term hypothesis of Lemma 5.4 (`verlong` Lemma 5.5,
`lem.hmDless.lem`) at `a = 1, f = 1`: over any nontrivial commutative ring `R`, the LHS equals `1`
while `1 ≺ 1 = 0`. -/
theorem sum_antipode_belgthor_perp_one_one_ne_prec (R : Type*) [CommRing R] [Nontrivial R] :
    (∑ᶠ α : List ℕ+, (-1 : R) ^ NSym.compWeight α •
      (qsymBelgthor R (NSym.fundamentalQSymSeries R α) 1 *
        NSym.perpSeriesOp R (NSym.RBasis (NSym.compOmega α)) 1)) ≠
      qsymPrec R (1 : NSym.QSymSeries R) 1 := by
  rw [sum_antipode_belgthor_perp_eq_prec_add]
  intro h
  have h1 := congrArg (fun x : NSym.QSymSeries R ↦ MvPowerSeries.constantCoeff x.1) h
  have hprec : qsymPrec R (1 : NSym.QSymSeries R) 1 = 0 := Subtype.ext (by simp [prec_one_left])
  rw [hprec, zero_add] at h1
  simp only [OneMemClass.coe_one, map_one, NSym.counitQSymSeries_apply, mul_one,
    ZeroMemClass.coe_zero, map_zero] at h1
  exact one_ne_zero h1

/-- Constant coefficient of `h_m` vanishes for every `m : ℕ+`. -/
@[simp] theorem constantCoeff_completeHomogQSym (R : Type*) [CommSemiring R] (m : ℕ+) :
    MvPowerSeries.constantCoeff
      (NSym.completeHomogQSym R m.val : MvPowerSeries ℕ+ R) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, NSym.coeff_completeHomogQSym,
    NSym.monomialDeg_zero]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm m.pos.ne'

/-- Theorem 5.3 (`verlong` Theorem 5.4, `thm.hmDless`, finite-sum form over weights `≤ N` with
`qsymWeightBound R f ≤ N`): `h_m ≺ f = ∑_{|α| ≤ N} (-1)^{|α|} F_{α ⊙ [m]} R_{ω(α)}^⊥ f`. -/
theorem completeHomogQSym_qsymPrec_eq_sum_finset {R : Type*} [CommRing R] (m : ℕ+)
    (f : NSym.QSymSeries R) {N : ℕ} (hN : qsymWeightBound R f ≤ N) :
    qsymPrec R (NSym.completeHomogQSym R m.val) f =
      ∑ α ∈ (Finset.range (N + 1)).biUnion NSym.compsOfWeight,
        (-1 : R) ^ NSym.compWeight α •
          (NSym.fundamentalQSymSeries R (NSym.nearConcat α [m]) *
            NSym.perpSeriesOp R (NSym.RBasis (NSym.compOmega α)) f) := by
  symm
  simp_rw [fundamentalQSymSeries_belgthor_completeHomog]
  exact sum_antipode_belgthor_perp_eq_prec_finset (NSym.completeHomogQSym R m.val) f hN
    (Or.inl (constantCoeff_completeHomogQSym R m))

private lemma finsum_nearConcat_eq_sum {R : Type*} [CommRing R] (m : ℕ+)
    (f : NSym.QSymSeries R) {N : ℕ} (hN : qsymWeightBound R f ≤ N) :
    (∑ᶠ α : List ℕ+, (-1 : R) ^ NSym.compWeight α •
      (NSym.fundamentalQSymSeries R (NSym.nearConcat α [m]) *
        NSym.perpSeriesOp R (NSym.RBasis (NSym.compOmega α)) f)) =
      ∑ α ∈ (Finset.range (N + 1)).biUnion NSym.compsOfWeight,
        (-1 : R) ^ NSym.compWeight α •
          (NSym.fundamentalQSymSeries R (NSym.nearConcat α [m]) *
            NSym.perpSeriesOp R (NSym.RBasis (NSym.compOmega α)) f) :=
  finset_finsum_eq_sum_compsLeWeight f hN
    (fun α y ↦ (-1 : R) ^ NSym.compWeight α •
      (NSym.fundamentalQSymSeries R (NSym.nearConcat α [m]) * y)) (by simp)

/-- Theorem 5.3 (`verlong` Theorem 5.4, `thm.hmDless`, `finsum` form):
`h_m ≺ f = ∑ᶠ α, (-1)^{|α|} F_{α ⊙ [m]} R_{ω(α)}^⊥ f`. -/
theorem completeHomogQSym_qsymPrec_eq_sum {R : Type*} [CommRing R] (m : ℕ+)
    (f : NSym.QSymSeries R) :
    qsymPrec R (NSym.completeHomogQSym R m.val) f =
      ∑ᶠ α : List ℕ+, (-1 : R) ^ NSym.compWeight α •
        (NSym.fundamentalQSymSeries R (NSym.nearConcat α [m]) *
          NSym.perpSeriesOp R (NSym.RBasis (NSym.compOmega α)) f) := by
  rw [completeHomogQSym_qsymPrec_eq_sum_finset m f le_rfl, finsum_nearConcat_eq_sum m f le_rfl]

/-- Mike Zabrocki's creation operator `W_m : QSym →ₗ[R] QSym` (Corollary 5.5 / `verlong`
Corollary 5.6, `cor.zabrocki`), defined directly by the alternating fundamental-and-ribbon
perpendicular series `W_m(f) = ∑_{α} (-1)^{|α|} F_{α ⊙ (m)} R_{ω(α)}^⊥(f)`. -/
noncomputable def creationOperator (R : Type*) [CommRing R] (m : ℕ+) :
    NSym.QSymSeries R →ₗ[R] NSym.QSymSeries R where
  toFun f := ∑ᶠ α : List ℕ+, (-1 : R) ^ NSym.compWeight α •
    (NSym.fundamentalQSymSeries R (NSym.nearConcat α [m]) *
      NSym.perpSeriesOp R (NSym.RBasis (NSym.compOmega α)) f)
  map_add' f g := by
    let N := max (max (qsymWeightBound R f) (qsymWeightBound R g)) (qsymWeightBound R (f + g))
    rw [finsum_nearConcat_eq_sum m (f + g) (N := N) (le_max_right _ _),
      finsum_nearConcat_eq_sum m f (N := N) ((le_max_left _ _).trans (le_max_left _ _)),
      finsum_nearConcat_eq_sum m g (N := N) ((le_max_right _ _).trans (le_max_left _ _)),
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [map_add, mul_add, smul_add]
  map_smul' c f := by
    let N := max (qsymWeightBound R f) (qsymWeightBound R (c • f))
    rw [finsum_nearConcat_eq_sum m (c • f) (N := N) (le_max_right _ _),
      finsum_nearConcat_eq_sum m f (N := N) (le_max_left _ _), RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [map_smul, mul_smul_comm, smul_comm]

@[simp] theorem creationOperator_apply (R : Type*) [CommRing R] (m : ℕ+)
    (f : NSym.QSymSeries R) :
    creationOperator R m f =
      ∑ᶠ α : List ℕ+, (-1 : R) ^ NSym.compWeight α •
        (NSym.fundamentalQSymSeries R (NSym.nearConcat α [m]) *
          NSym.perpSeriesOp R (NSym.RBasis (NSym.compOmega α)) f) := by rfl

theorem creationOperator_apply_eq_sum (R : Type*) [CommRing R] (m : ℕ+)
    (f : NSym.QSymSeries R) {N : ℕ} (hN : qsymWeightBound R f ≤ N) :
    creationOperator R m f =
      ∑ α ∈ (Finset.range (N + 1)).biUnion NSym.compsOfWeight,
        (-1 : R) ^ NSym.compWeight α •
          (NSym.fundamentalQSymSeries R (NSym.nearConcat α [m]) *
            NSym.perpSeriesOp R (NSym.RBasis (NSym.compOmega α)) f) := by
  rw [creationOperator_apply, finsum_nearConcat_eq_sum m f hN]

/-- Agreement of Zabrocki's creation operator `W_m` with `h_m ≺ ·`
(Theorem 5.3 / `verlong` Theorem 5.4). -/
theorem creationOperator_apply_eq_qsymPrec (R : Type*) [CommRing R] (m : ℕ+)
    (f : NSym.QSymSeries R) :
    creationOperator R m f = qsymPrec R (NSym.completeHomogQSym R m.val) f := by
  rw [creationOperator_apply, completeHomogQSym_qsymPrec_eq_sum]

/-- Corollary 5.5 (`verlong` Corollary 5.6, `cor.zabrocki`, one-step recursion):
`𝔖*_{a :: α} = W_a(𝔖*_α)`. -/
theorem dualImmaculateSeries_cons_eq_creationOperator (R : Type*) [CommRing R]
    (a : ℕ+) (α : List ℕ+) :
    dualImmaculateSeries R (a :: α) = creationOperator R a (dualImmaculateSeries R α) := by
  rw [dualImmaculateSeries_cons, creationOperator_apply_eq_qsymPrec]

/-- Corollary 5.5 (`verlong` Corollary 5.6, `cor.zabrocki`, composition form):
`𝔖*_α = (W_{α_1} ∘ W_{α_2} ∘ ... ∘ W_{α_ℓ})(1)`. -/
theorem dualImmaculateSeries_eq_foldr_creationOperator (R : Type*) [CommRing R]
    (α : List ℕ+) :
    dualImmaculateSeries R α =
      ((α.map (creationOperator R)).foldr LinearMap.comp LinearMap.id) 1 := by
  induction α with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.foldr_cons, LinearMap.comp_apply, ← ih,
        dualImmaculateSeries_cons_eq_creationOperator]

/-- Corollary 5.5 (`verlong` Corollary 5.6, `cor.zabrocki`, iterated-application form):
`𝔖*_α = W_{α_1}(W_{α_2}(... W_{α_ℓ}(1) ...))`. -/
theorem dualImmaculateSeries_eq_foldr_apply_creationOperator (R : Type*) [CommRing R]
    (α : List ℕ+) :
    dualImmaculateSeries R α =
      (α.map (creationOperator R)).foldr (fun W acc ↦ W acc) 1 := by
  induction α with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.foldr_cons, ← ih,
        dualImmaculateSeries_cons_eq_creationOperator]

end CreationOperators

/-! ### 3. Proposition 5.6 (`prop.hmDless.analogue0`) and Proposition 5.7 (`analogue-`) -/

section Analogues

/-- Proposition 5.6 (`verlong` Proposition 5.7, `prop.hmDless.analogue0`, finite-sum form over
weights `≤ N`): `ε(f) = ∑_{|α| ≤ N} (-1)^{|α|} F_α R_{ω(α)}^⊥ f`. -/
theorem counit_eq_sum_fundamental_perp_finset {R : Type*} [CommRing R]
    (f : NSym.QSymSeries R) {N : ℕ} (hN : qsymWeightBound R f ≤ N) :
    algebraMap R (NSym.QSymSeries R) (NSym.counitQSymSeries R f) =
      ∑ α ∈ (Finset.range (N + 1)).biUnion NSym.compsOfWeight,
        (-1 : R) ^ NSym.compWeight α •
          (NSym.fundamentalQSymSeries R α *
            NSym.perpSeriesOp R (NSym.RBasis (NSym.compOmega α)) f) := by
  have h := sum_antipode_belgthor_perp_eq_prec_add_finset (1 : NSym.QSymSeries R) f hN
  have hprec : qsymPrec R (1 : NSym.QSymSeries R) f = 0 := Subtype.ext (by simp [prec_one_left])
  simp only [qsymBelgthor_one] at h
  rw [h, hprec, zero_add]
  simp only [OneMemClass.coe_one, map_one, one_mul]

/-- Proposition 5.6 (`verlong` Proposition 5.7, `prop.hmDless.analogue0`, `finsum` form):
`ε(f) = ∑ᶠ α, (-1)^{|α|} F_α R_{ω(α)}^⊥ f`. -/
theorem counit_eq_sum_fundamental_perp {R : Type*} [CommRing R] (f : NSym.QSymSeries R) :
    algebraMap R (NSym.QSymSeries R) (NSym.counitQSymSeries R f) =
      ∑ᶠ α : List ℕ+, (-1 : R) ^ NSym.compWeight α •
        (NSym.fundamentalQSymSeries R α *
          NSym.perpSeriesOp R (NSym.RBasis (NSym.compOmega α)) f) := by
  rw [counit_eq_sum_fundamental_perp_finset f le_rfl,
    finset_finsum_eq_sum_compsLeWeight f le_rfl
      (fun α y ↦ (-1 : R) ^ NSym.compWeight α • (NSym.fundamentalQSymSeries R α * y))
      (by simp)]

/-- Truncated fundamental series `F_α^{\m}` (Proposition 5.7 / `verlong` Proposition 5.8,
`prop.hmDless.analogue-`): `0` if `α = []` or the last part of `α` is `< m`, `F_{init}` if
`α = init ++ [m]`, and `F_{init ++ [a - m]}` if `α = init ++ [a]` with `m < a`. -/
noncomputable def fundamentalTrunc (R : Type*) [CommSemiring R] (m : ℕ+) (α : List ℕ+) :
    NSym.QSymSeries R :=
  match α.reverse with
  | [] => 0
  | a :: r =>
      if hgt : m < a then
        NSym.fundamentalQSymSeries R
          (r.reverse ++ [⟨a.val - m.val, Nat.sub_pos_of_lt hgt⟩])
      else if a = m then
        NSym.fundamentalQSymSeries R r.reverse
      else 0

@[simp] theorem fundamentalTrunc_nil (R : Type*) [CommSemiring R] (m : ℕ+) :
    fundamentalTrunc R m [] = 0 := by
  simp [fundamentalTrunc]

theorem fundamentalTrunc_append_singleton_lt {R : Type*} [CommSemiring R] {m a : ℕ+}
    (ha : a < m) (init : List ℕ+) :
    fundamentalTrunc R m (init ++ [a]) = 0 := by
  have h1 : ¬ m < a := not_lt.mpr ha.le
  have h2 : a ≠ m := ha.ne
  simp [fundamentalTrunc, h1, h2]

@[simp] theorem fundamentalTrunc_append_singleton_self (R : Type*) [CommSemiring R] (m : ℕ+)
    (init : List ℕ+) :
    fundamentalTrunc R m (init ++ [m]) = NSym.fundamentalQSymSeries R init := by
  simp [fundamentalTrunc]

theorem fundamentalTrunc_append_singleton_gt {R : Type*} [CommSemiring R] {m a : ℕ+}
    (ha : m < a) (init : List ℕ+) :
    fundamentalTrunc R m (init ++ [a]) =
      NSym.fundamentalQSymSeries R (init ++ [⟨a.val - m.val, Nat.sub_pos_of_lt ha⟩]) := by
  simp [fundamentalTrunc, ha]

theorem fundamentalTrunc_singleton_lt {R : Type*} [CommSemiring R] {m a : ℕ+}
    (ha : a < m) :
    fundamentalTrunc R m [a] = 0 :=
  fundamentalTrunc_append_singleton_lt ha []

@[simp] theorem fundamentalTrunc_singleton_self (R : Type*) [CommSemiring R] (m : ℕ+) :
    fundamentalTrunc R m [m] = 1 := by
  simpa using fundamentalTrunc_append_singleton_self R m []

theorem fundamentalTrunc_singleton_gt {R : Type*} [CommSemiring R] {m a : ℕ+}
    (ha : m < a) :
    fundamentalTrunc R m [a] =
      NSym.fundamentalQSymSeries R [⟨a.val - m.val, Nat.sub_pos_of_lt ha⟩] :=
  fundamentalTrunc_append_singleton_gt ha []

private lemma nearConcat_append_singleton (init : List ℕ+) (b m : ℕ+) :
    NSym.nearConcat (init ++ [b]) [m] = init ++ [b + m] := by
  induction init with
  | nil => exact NSym.nearConcat_singleton_cons b m []
  | cons c t ih =>
      simp only [List.cons_append]
      cases t with
      | nil =>
          change c :: NSym.nearConcat [b] [m] = c :: [b + m]
          rw [NSym.nearConcat_singleton_cons]
      | cons d t' =>
          change c :: NSym.nearConcat ((d :: t') ++ [b]) [m] = _
          rw [ih]

private lemma append_singleton_inj_right {α : Type*} {u₁ u₂ : List α} {a₁ a₂ : α}
    (h : u₁ ++ [a₁] = u₂ ++ [a₂]) : u₁ = u₂ ∧ a₁ = a₂ := by
  have hrev := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.cons.injEq] at hrev
  exact ⟨List.reverse_injective hrev.2, hrev.1⟩

private lemma nearConcat_singleton_injOn (m : ℕ+) {init₁ init₂ : List ℕ+}
    (h₁ : init₁ ≠ []) (h₂ : init₂ ≠ [])
    (heq : NSym.nearConcat init₁ [m] = NSym.nearConcat init₂ [m]) : init₁ = init₂ := by
  rcases List.eq_nil_or_concat init₁ with rfl | ⟨u₁, b₁, rfl⟩
  · exact absurd rfl h₁
  rcases List.eq_nil_or_concat init₂ with rfl | ⟨u₂, b₂, rfl⟩
  · exact absurd rfl h₂
  simp only [List.concat_eq_append] at heq ⊢
  rw [nearConcat_append_singleton, nearConcat_append_singleton] at heq
  obtain ⟨hu, hb⟩ := append_singleton_inj_right heq
  have hb' : b₁ = b₂ := PNat.eq (by
    have := congrArg PNat.val hb
    simp only [PNat.add_coe] at this
    omega)
  rw [hu, hb']

private lemma perpSeriesOp_RBasis_omega_append_add_nearConcat {R : Type*} [CommRing R]
    (m : ℕ+) {init : List ℕ+} (hinit : init ≠ []) (f : NSym.QSymSeries R) :
    NSym.perpSeriesOp R (NSym.RBasis (NSym.compOmega (init ++ [m]))) f +
      NSym.perpSeriesOp R (NSym.RBasis (NSym.compOmega (NSym.nearConcat init [m]))) f =
      NSym.perpSeriesOp R (NSym.RBasis (NSym.compOmega init))
        (NSym.perpSeriesOp R (NSym.RBasis (List.replicate m.val 1)) f) := by
  have hrep_ne : List.replicate m.val (1 : ℕ+) ≠ [] := by
    simp [m.pos.ne']
  have hom_ne : NSym.compOmega init ≠ [] := fun h0 ↦ by
    have := congrArg NSym.compWeight h0
    rw [NSym.compWeight_compOmega, NSym.compWeight_nil, NSym.compWeight_eq_zero_iff] at this
    exact hinit this
  rw [NSym.compOmega_append, NSym.compOmega_nearConcat, NSym.compOmega_singleton,
    add_comm (NSym.perpSeriesOp R _ f), ← NSym.perpSeriesOp_add,
    ← NSym.RBasis_mul hrep_ne hom_ne, NSym.perpSeriesOp_mul]

/-- Proposition 5.7 (`verlong` Proposition 5.8, `prop.hmDless.analogue-`, finite-sum form over
weights `≤ N` with `qsymWeightBound R f ≤ N`):
`(-1)^m ∑_{|α| ≤ N} (-1)^{|α|} F_α^{\m} R_{ω(α)}^⊥ f = ε(R_{(1^m)}^⊥ f)`. -/
theorem sum_fundamentalTrunc_perp_eq_counit_perp_replicate_finset {R : Type*} [CommRing R]
    (m : ℕ+) (f : NSym.QSymSeries R) {N : ℕ} (hN : qsymWeightBound R f ≤ N) :
    (-1 : R) ^ m.val •
      ∑ α ∈ (Finset.range (N + 1)).biUnion NSym.compsOfWeight,
        (-1 : R) ^ NSym.compWeight α •
          (fundamentalTrunc R m α *
            NSym.perpSeriesOp R (NSym.RBasis (NSym.compOmega α)) f) =
      algebraMap R (NSym.QSymSeries R)
        (NSym.counitQSymSeries R
          (NSym.perpSeriesOp R (NSym.RBasis (List.replicate m.val 1)) f)) := by
  classical
  let sN : Finset (List ℕ+) := (Finset.range (N + 1)).biUnion NSym.compsOfWeight
  let sK : Finset (List ℕ+) := (Finset.range (N + m.val + 1)).biUnion NSym.compsOfWeight
  let term : List ℕ+ → NSym.QSymSeries R := fun α ↦
    (-1 : R) ^ NSym.compWeight α •
      (fundamentalTrunc R m α * NSym.perpSeriesOp R (NSym.RBasis (NSym.compOmega α)) f)
  have hsN_mem (α : List ℕ+) : α ∈ sN ↔ NSym.compWeight α ≤ N := mem_compsLeWeight_iff N α
  have hsK_mem (α : List ℕ+) : α ∈ sK ↔ NSym.compWeight α ≤ N + m.val :=
    mem_compsLeWeight_iff (N + m.val) α
  have hsN_K : (∑ α ∈ sN, term α) = ∑ α ∈ sK, term α := by
    refine Finset.sum_subset (fun α hα ↦ (hsK_mem α).mpr (Nat.le_add_right_of_le
      ((hsN_mem α).mp hα))) fun α _ hnot ↦ ?_
    have hlt : qsymWeightBound R f < NSym.compWeight α :=
      lt_of_le_of_lt hN (not_le.mp (mt (hsN_mem α).mpr hnot))
    simp [term, perpSeriesOp_RBasis_compOmega_eq_zero_of_weight_lt f hlt]
  let s₁ : Finset (List ℕ+) := sN.image (fun init ↦ init ++ [m])
  let s₂ : Finset (List ℕ+) := (sN.filter (· ≠ [])).image (fun init ↦ NSym.nearConcat init [m])
  have hs₁_sub : s₁ ⊆ sK := fun α hα ↦ by
    rcases Finset.mem_image.mp hα with ⟨init, hinit, rfl⟩
    rw [hsK_mem, NSym.compWeight_append, NSym.compWeight_singleton]
    exact Nat.add_le_add_right ((hsN_mem init).mp hinit) m.val
  have hs₂_sub : s₂ ⊆ sK := fun α hα ↦ by
    rcases Finset.mem_image.mp hα with ⟨init, hinit, rfl⟩
    rw [hsK_mem, NSym.compWeight_nearConcat, NSym.compWeight_singleton]
    exact Nat.add_le_add_right ((hsN_mem init).mp (Finset.mem_filter.mp hinit).1) m.val
  have hdisj : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun α h₁ h₂ ↦ by
    rcases Finset.mem_image.mp h₁ with ⟨init₁, _, hα₁⟩
    rcases Finset.mem_image.mp h₂ with ⟨init₂, hinit₂, hα₂⟩
    rcases List.eq_nil_or_concat init₂ with rfl | ⟨u₂, b₂, rfl⟩
    · exact (Finset.mem_filter.mp hinit₂).2 rfl
    rw [List.concat_eq_append, nearConcat_append_singleton] at hα₂
    obtain ⟨_, hbm⟩ := append_singleton_inj_right (hα₁.trans hα₂.symm)
    have hbm_val := congrArg PNat.val hbm
    simp only [PNat.add_coe] at hbm_val
    have := b₂.pos
    omega
  have hsplit_sK : (∑ α ∈ sK, term α) = (∑ α ∈ s₁, term α) + ∑ α ∈ s₂, term α := by
    rw [← Finset.sum_union hdisj]
    symm
    refine Finset.sum_subset (Finset.union_subset hs₁_sub hs₂_sub) fun α hαK hnot ↦ ?_
    rcases List.eq_nil_or_concat α with rfl | ⟨init, a, rfl⟩
    · simp [term]
    rw [List.concat_eq_append] at hαK hnot ⊢
    rcases lt_trichotomy a m with hlt | heq | hgt
    · simp [term, fundamentalTrunc_append_singleton_lt hlt init]
    · rw [heq] at hαK hnot ⊢
      refine absurd (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨init, ?_, rfl⟩)) hnot
      have hw := (hsK_mem (init ++ [m])).mp hαK
      rw [hsN_mem]
      rw [NSym.compWeight_append, NSym.compWeight_singleton] at hw
      omega
    · let b : ℕ+ := ⟨a.val - m.val, Nat.sub_pos_of_lt hgt⟩
      have hma : m.val < a.val := (PNat.coe_lt_coe m a).mpr hgt
      have hw := (hsK_mem (init ++ [a])).mp hαK
      rw [NSym.compWeight_append, NSym.compWeight_singleton] at hw
      refine absurd (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨init ++ [b],
        Finset.mem_filter.mpr ⟨(hsN_mem _).mpr ?_,
          List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)⟩, ?_⟩)) hnot
      · rw [NSym.compWeight_append, NSym.compWeight_singleton]
        change NSym.compWeight init + (a.val - m.val) ≤ N
        omega
      · rw [nearConcat_append_singleton]
        congr 2
        exact PNat.eq (by rw [PNat.add_coe]; change (a.val - m.val) + m.val = a.val; omega)
  have hs₁_sum : (∑ α ∈ s₁, term α) =
      ∑ init ∈ sN, (-1 : R) ^ (NSym.compWeight init + m.val) •
        (NSym.fundamentalQSymSeries R init *
          NSym.perpSeriesOp R (NSym.RBasis (NSym.compOmega (init ++ [m]))) f) := by
    rw [Finset.sum_image (fun x _ y _ hxy ↦ (append_singleton_inj_right hxy).1)]
    refine Finset.sum_congr rfl fun init _ ↦ ?_
    simp only [term, NSym.compWeight_append, NSym.compWeight_singleton,
      fundamentalTrunc_append_singleton_self]
  have hs₂_sum : (∑ α ∈ s₂, term α) =
      ∑ init ∈ sN.filter (· ≠ []), (-1 : R) ^ (NSym.compWeight init + m.val) •
        (NSym.fundamentalQSymSeries R init *
          NSym.perpSeriesOp R (NSym.RBasis (NSym.compOmega (NSym.nearConcat init [m]))) f) := by
    rw [Finset.sum_image (fun x hx y hy hxy ↦
      nearConcat_singleton_injOn m (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 hxy)]
    refine Finset.sum_congr rfl fun init hinit ↦ ?_
    have hne : init ≠ [] := (Finset.mem_filter.mp hinit).2
    rcases List.eq_nil_or_concat init with rfl | ⟨u, b, rfl⟩
    · exact absurd rfl hne
    rw [List.concat_eq_append]
    simp only [term, nearConcat_append_singleton, NSym.compWeight_append,
      NSym.compWeight_singleton, PNat.add_coe]
    have hgt : m < b + m := PNat.coe_lt_coe m (b + m) |>.mp (by simp [PNat.add_coe, b.pos])
    rw [fundamentalTrunc_append_singleton_gt hgt u]
    have hsub : (⟨(b + m).val - m.val, Nat.sub_pos_of_lt hgt⟩ : ℕ+) = b :=
      PNat.eq (by simp [PNat.add_coe])
    rw [hsub, add_assoc]
  have hnil_mem : ([] : List ℕ+) ∈ sN := (hsN_mem []).mpr (Nat.zero_le N)
  have hsN_split : ∀ g : List ℕ+ → NSym.QSymSeries R,
      (∑ init ∈ sN, g init) = g [] + ∑ init ∈ sN.filter (· ≠ []), g init := fun g ↦ by
    have hfil : sN.filter (· = []) = {[]} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨_, hx⟩ ↦ hx, by rintro rfl; exact ⟨hnil_mem, rfl⟩⟩
    rw [← Finset.sum_filter_add_sum_filter_not sN (· = []), hfil, Finset.sum_singleton]
  let g_rep : NSym.QSymSeries R := NSym.perpSeriesOp R (NSym.RBasis (List.replicate m.val 1)) f
  let term₀ : List ℕ+ → NSym.QSymSeries R := fun init ↦
    (-1 : R) ^ NSym.compWeight init • (NSym.fundamentalQSymSeries R init *
      NSym.perpSeriesOp R (NSym.RBasis (NSym.compOmega init)) g_rep)
  have hcomb : (∑ α ∈ s₁, term α) + ∑ α ∈ s₂, term α =
      (-1 : R) ^ m.val • ∑ init ∈ sN, term₀ init := by
    rw [hs₁_sum, hs₂_sum, hsN_split, hsN_split term₀, add_assoc, ← Finset.sum_add_distrib,
      smul_add, Finset.smul_sum]
    congr 1
    · simp [term₀, g_rep, NSym.compOmega_singleton, NSym.compOmega_nil, NSym.RBasis_nil,
        NSym.perpSeriesOp_one]
    · refine Finset.sum_congr rfl fun init hinit ↦ ?_
      have hne : init ≠ [] := (Finset.mem_filter.mp hinit).2
      rw [← smul_add, ← mul_add, perpSeriesOp_RBasis_omega_append_add_nearConcat m hne f,
        pow_add, mul_comm ((-1 : R) ^ NSym.compWeight init), mul_smul]
  rw [hsN_K, hsplit_sK, hcomb, ← mul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  exact (counit_eq_sum_fundamental_perp_finset g_rep
    ((qsymWeightBound_perpSeriesOp_RBasis_le (List.replicate m.val 1) f).trans hN)).symm

/-- Proposition 5.7 (`verlong` Proposition 5.8, `prop.hmDless.analogue-`, `finsum` form):
`(-1)^m ∑ᶠ α, (-1)^{|α|} F_α^{\m} R_{ω(α)}^⊥ f = ε(R_{(1^m)}^⊥ f)`. -/
theorem sum_fundamentalTrunc_perp_eq_counit_perp_replicate {R : Type*} [CommRing R]
    (m : ℕ+) (f : NSym.QSymSeries R) :
    (-1 : R) ^ m.val •
      ∑ᶠ α : List ℕ+, (-1 : R) ^ NSym.compWeight α •
        (fundamentalTrunc R m α *
          NSym.perpSeriesOp R (NSym.RBasis (NSym.compOmega α)) f) =
      algebraMap R (NSym.QSymSeries R)
        (NSym.counitQSymSeries R
          (NSym.perpSeriesOp R (NSym.RBasis (List.replicate m.val 1)) f)) := by
  rw [finset_finsum_eq_sum_compsLeWeight f le_rfl
    (fun α y ↦ (-1 : R) ^ NSym.compWeight α • (fundamentalTrunc R m α * y)) (by simp)]
  exact sum_fundamentalTrunc_perp_eq_counit_perp_replicate_finset m f le_rfl

end Analogues

end Papers.arxiv_1410_0079
