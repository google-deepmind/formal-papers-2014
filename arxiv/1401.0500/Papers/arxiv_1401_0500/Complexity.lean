module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amanda Cameron, "Kinser inequalities and
   related matroids", arXiv:1401.0500 (v1), https://arxiv.org/abs/1401.0500. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1401_0500.KinserClasses
public import PaperLib.Combinatorics.Matroid.BinarySpike
public import PaperLib.Computability.QueryComplexity.StepCountedOracle
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Chapter 6: Binary Spikes and Exponential Oracle Complexity of Kinser Classes

This module formalizes Chapter 6 of Amanda Cameron's *"Kinser inequalities and related
matroids"* (`final2.tex:1888-1927`, `matrix.pdf`) inside `namespace Papers.«arxiv-1401.0500»`
under standard Lean axioms.

## Contents

- **Definition 6.1 (`final2.tex:1894-1903`, `matrix.pdf`)**: Bridges
  `Matroid.binarySpike r`, `Matroid.binarySpikeVec`, the literal matrix vectors `[I_r | 1 - I_r]`
  (`binarySpikeMatrixVec` and `binarySpike_iso_matrixVec` via swapping leg `0`), binarity,
  circuit and circuit–hyperplane characterizations, and self-duality for even rank `r`.
- **Lemma (`final2.tex:1905-1918`)**: Relaxing any circuit–hyperplane `H` of an even-rank binary
  spike (`4 ≤ r`, `Even r`) violates Ingleton, hence leaves `\mathcal{K}_n` and `\mathcal{K}_n^*`
  for all `n ≥ 4`.
- **Theorem (`final2.tex:1920-1926`)**: Proves both the exact `2 ^ (r - 1)` query and step lower
  bound on `QueryComplexity.OracleAlg` deciding `\mathcal{K}_n` or `\mathcal{K}_n^*` (`4 ≤ n`) on
  rank-`r` binary spikes and their relaxations, and the impossibility of any polynomial-time
  oracle algorithm (`∀ p : Polynomial ℕ, ...`) for `\mathcal{K}_n` and `\mathcal{K}_n^*`.
-/

public section

namespace Papers.arxiv_1401_0500

open Set Function
open scoped Matroid

/-! ### Binary Spikes (`final2.tex:1894-1903`, `matrix.pdf`) -/

section BinarySpike

/-- The rank-`r` binary spike `Z_r` on `Fin r ⊕ Fin r` (Definition 6.1, `final2.tex:1894`). -/
abbrev binarySpike (r : ℕ) : Matroid (Fin r ⊕ Fin r) := Matroid.binarySpike r

/-- Binary vector representation `Matroid.binarySpikeVec` of `Z_r`. -/
abbrev binarySpikeVec (r : ℕ) : (Fin r ⊕ Fin r) → (Fin r → ZMod 2) := Matroid.binarySpikeVec r

/-- The ground set of `Matroid.binarySpike r` is `Set.univ`. -/
theorem binarySpike_ground (r : ℕ) : (Matroid.binarySpike r).E = Set.univ :=
  Matroid.binarySpike_ground r

/-- Ground-set cardinality (`final2.tex:1913, 1925`): `|E(Z_r)| = 2 * r`. -/
theorem binarySpike_ground_ncard (r : ℕ) : (Matroid.binarySpike r).E.ncard = 2 * r := by
  rw [Matroid.binarySpike_ground, Set.ncard_univ, Nat.card_sum, Nat.card_fin]
  omega

/-- Rank of `Matroid.binarySpike r`. -/
theorem binarySpike_rank (r : ℕ) : (Matroid.binarySpike r).rank = r :=
  Matroid.binarySpike_rank r

/-- Every binary spike `Z_r` is binary (`ZMod 2`-representable). -/
theorem binarySpike_isBinary (r : ℕ) : (Matroid.binarySpike r).IsBinary :=
  Matroid.binarySpike_isBinary r

/-- Every binary spike `Z_r` belongs to `\mathcal{K}_n` for all `4 ≤ n`. -/
theorem binarySpike_isInKinserClass (r : ℕ) {n : ℕ} (hn : 4 ≤ n) :
    (Matroid.binarySpike r).IsInKinserClass n :=
  isRepresentableOver_isInKinserClass (Matroid.binarySpike_isBinary r) hn

/-- Every binary spike `Z_r` belongs to `\mathcal{K}_\infty`. -/
theorem binarySpike_isInKinserClassInf (r : ℕ) : (Matroid.binarySpike r).IsInKinserClassInf :=
  isRepresentableOver_isInKinserClassInf (Matroid.binarySpike_isBinary r)

/-- Circuit characterization of `Z_r` (`final2.tex:1896`) for `1 ≤ r`. -/
theorem binarySpike_isCircuit_iff {r : ℕ} (hr : 1 ≤ r) (C : Set (Fin r ⊕ Fin r)) :
    (Matroid.binarySpike r).IsCircuit C ↔
      (3 ≤ r ∧ ∃ i j : Fin r, i ≠ j ∧ C = Matroid.spikeLeg r i ∪ Matroid.spikeLeg r j) ∨
        (Matroid.IsSpikeTransversal C ∧ Even (C ∩ Set.range Sum.inr).ncard) :=
  Matroid.binarySpike_isCircuit_iff hr C

/-- Circuit–hyperplane characterization of `Z_r` (`final2.tex:1896`) for `1 ≤ r`. -/
theorem binarySpike_isCircuitHyperplane_iff {r : ℕ} (hr : 1 ≤ r) (H : Set (Fin r ⊕ Fin r)) :
    (Matroid.binarySpike r).IsCircuitHyperplane H ↔
      (r = 4 ∧ ∃ i j : Fin r, i ≠ j ∧ H = Matroid.spikeLeg r i ∪ Matroid.spikeLeg r j) ∨
        (Matroid.IsSpikeTransversal H ∧ Even (H ∩ Set.range Sum.inr).ncard) :=
  Matroid.binarySpike_isCircuitHyperplane_iff hr H

/-- Every even-rank binary spike `Z_r` is self-dual (`final2.tex:1925`). -/
theorem binarySpike_dual_eq_self {r : ℕ} (hr : Even r) :
    (Matroid.binarySpike r)✶ = Matroid.binarySpike r :=
  Matroid.binarySpike_dual_eq_self hr

/-- Every even-rank binary spike `Z_r` belongs to `\mathcal{K}_n^*` for all `4 ≤ n`. -/
theorem binarySpike_isInDualKinserClass {r n : ℕ} (hr : Even r) (hn : 4 ≤ n) :
    (Matroid.binarySpike r).IsInDualKinserClass n := by
  rw [Matroid.isInDualKinserClass_iff, Matroid.binarySpike_dual_eq_self hr]
  exact binarySpike_isInKinserClass r hn

/-- Columns of the block matrix `[I_r | [1]_{r×r} - I_r]` over `ZMod 2` (`matrix.pdf`,
`final2.tex:1902`). -/
def binarySpikeMatrixVec (r : ℕ) : (Fin r ⊕ Fin r) → (Fin r → ZMod 2)
  | Sum.inl i => fun j ↦ if i = j then 1 else 0
  | Sum.inr i => fun j ↦ if i = j then 0 else 1

/-- Definitional evaluation of `binarySpikeMatrixVec` on `Sum.inl`. -/
@[simp]
theorem binarySpikeMatrixVec_inl (r : ℕ) (i j : Fin r) :
    binarySpikeMatrixVec r (Sum.inl i) j = if i = j then 1 else 0 := by
  rw [binarySpikeMatrixVec]

/-- Definitional evaluation of `binarySpikeMatrixVec` on `Sum.inr`. -/
@[simp]
theorem binarySpikeMatrixVec_inr (r : ℕ) (i j : Fin r) :
    binarySpikeMatrixVec r (Sum.inr i) j = if i = j then 0 else 1 := by
  rw [binarySpikeMatrixVec]

private def swapLegZero (r : ℕ) : (Fin r ⊕ Fin r) ≃ (Fin r ⊕ Fin r) where
  toFun
    | Sum.inl i => if i.1 = 0 then Sum.inr i else Sum.inl i
    | Sum.inr i => if i.1 = 0 then Sum.inl i else Sum.inr i
  invFun
    | Sum.inl i => if i.1 = 0 then Sum.inr i else Sum.inl i
    | Sum.inr i => if i.1 = 0 then Sum.inl i else Sum.inr i
  left_inv x := by rcases x with i | i <;> by_cases h : i.1 = 0 <;> simp [h]
  right_inv x := by rcases x with i | i <;> by_cases h : i.1 = 0 <;> simp [h]

private lemma binarySpikeVec_eq_matrixVec_swapLegZero (r : ℕ) (x : Fin r ⊕ Fin r) :
    Matroid.binarySpikeVec r x = binarySpikeMatrixVec r (swapLegZero r x) := by
  ext j
  rcases x with i | i <;> by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0 <;>
    by_cases hij : i = j <;> simp_all [swapLegZero, Fin.ext_iff]

/-- The matrix `[I_r | [1]_{r×r} - I_r]` (`matrix.pdf`, `final2.tex:1902`) represents `Z_r`
(`Matroid.binarySpike r`) up to swapping the two elements of leg `0`. -/
theorem binarySpike_iso_matrixVec (r : ℕ) :
    (Matroid.binarySpike r).IsIso
      (Matroid.vectorMatroid (ZMod 2) (binarySpikeMatrixVec r) Set.univ) := by
  let σ := swapLegZero r
  have hmap : (Matroid.binarySpike r).mapEquiv σ =
      Matroid.vectorMatroid (ZMod 2) (binarySpikeMatrixVec r) Set.univ := by
    refine Matroid.ext_indep (by simp) fun I _ ↦ ?_
    rw [Matroid.mapEquiv_indep_iff, Matroid.binarySpike_indep_iff,
      Matroid.vectorMatroid_indep_iff, and_iff_right (Set.subset_univ I)]
    have hσ_symm : ∀ x : Fin r ⊕ Fin r, σ (σ.symm x) = x := σ.apply_symm_apply
    let e : (σ.symm '' I) ≃ I :=
      { toFun := fun x ↦ ⟨σ x.1, by obtain ⟨y, hy, hyx⟩ := x.2; rw [← hyx, hσ_symm]; exact hy⟩
        invFun := fun y ↦ ⟨σ.symm y.1, ⟨y.1, y.2, rfl⟩⟩
        left_inv := fun x ↦ Subtype.ext (σ.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (hσ_symm y.1) }
    have hcomp : (fun x : ↥(σ.symm '' I) ↦ Matroid.binarySpikeVec r x.1) =
        (fun y : I ↦ binarySpikeMatrixVec r y.1) ∘ e := funext fun x ↦ by
      exact binarySpikeVec_eq_matrixVec_swapLegZero r x.1
    rw [hcomp]
    exact linearIndependent_equiv e
  exact ⟨Matroid.Iso.ofEquiv hmap⟩

end BinarySpike

/-! ### Relaxation of Even Binary Spikes (`final2.tex:1905-1918`) -/

section BinarySpikeRelaxation

/-- Lemma (`final2.tex:1905-1918`): relaxing any circuit–hyperplane `H` (in particular any
`H ≠ Set.range Sum.inl`) of an even-rank binary spike `Z_r` (`4 ≤ r`) violates the Ingleton
condition. -/
theorem even_binarySpike_relax_not_satisfiesIngleton {r : ℕ} (hr4 : 4 ≤ r) (hr : Even r)
    {H : Set (Fin r ⊕ Fin r)} (hH : (Matroid.binarySpike r).IsCircuitHyperplane H) :
    ¬ ((Matroid.binarySpike r).relax H).SatisfiesIngleton :=
  Matroid.even_binarySpike_relax_not_satisfiesIngleton hr4 hr hH

/-- Relaxing any circuit–hyperplane of an even-rank binary spike (`4 ≤ r`) places it outside
`\mathcal{K}_n` for all `4 ≤ n`. -/
theorem even_binarySpike_relax_not_isInKinserClass {r n : ℕ} (hr4 : 4 ≤ r) (hr : Even r)
    (hn : 4 ≤ n) {H : Set (Fin r ⊕ Fin r)} (hH : (Matroid.binarySpike r).IsCircuitHyperplane H) :
    ¬ ((Matroid.binarySpike r).relax H).IsInKinserClass n := fun hK ↦
  Matroid.even_binarySpike_relax_not_isInKinserClass_four hr4 hr hH
    (isInKinserClass_of_le (by omega) hn hK)

/-- Relaxing any circuit–hyperplane of an even-rank binary spike (`4 ≤ r`) places it outside
`\mathcal{K}_n^*` for all `4 ≤ n`. -/
theorem even_binarySpike_relax_not_isInDualKinserClass {r n : ℕ} (hr4 : 4 ≤ r) (hr : Even r)
    (hn : 4 ≤ n) {H : Set (Fin r ⊕ Fin r)} (hH : (Matroid.binarySpike r).IsCircuitHyperplane H) :
    ¬ ((Matroid.binarySpike r).relax H).IsInDualKinserClass n := fun hK ↦
  Matroid.even_binarySpike_relax_not_isInDualKinserClass_four hr4 hr hH
    ((Matroid.isInDualKinserClass_iff _ 4).mpr
      (isInKinserClass_of_le (by omega) hn ((Matroid.isInDualKinserClass_iff _ n).mp hK)))

end BinarySpikeRelaxation

/-! ### Exponential Oracle Lower Bound (`final2.tex:1920-1926`) -/

section OracleLowerBound

/-- The finite set of queries issued by `alg` when executed against oracle `O`. -/
def queriedInputs {Q : Type*} [DecidableEq Q] {A : Q → Type*} {R : Type*}
    (alg : QueryComplexity.OracleAlg Q A R) (O : ∀ q : Q, A q) : Finset Q :=
  match alg with
  | .pure _ => ∅
  | .step _ next => queriedInputs next O
  | .query q next => insert q (queriedInputs (next (O q)) O)

/-- Definitional unfolding of `queriedInputs`. -/
theorem queriedInputs_def {Q : Type*} [DecidableEq Q] {A : Q → Type*} {R : Type*}
    (alg : QueryComplexity.OracleAlg Q A R) (O : ∀ q : Q, A q) :
    queriedInputs alg O =
      match alg with
      | .pure _ => ∅
      | .step _ next => queriedInputs next O
      | .query q next => insert q (queriedInputs (next (O q)) O) := by
  cases alg <;> rfl

@[simp]
theorem queriedInputs_pure {Q : Type*} [DecidableEq Q] {A : Q → Type*} {R : Type*}
    (ret : R) (O : ∀ q : Q, A q) :
    queriedInputs (QueryComplexity.OracleAlg.pure (Q := Q) (A := A) ret) O = ∅ := by
  rw [queriedInputs_def]

@[simp]
theorem queriedInputs_step {Q : Type*} [DecidableEq Q] {A : Q → Type*} {R : Type*}
    (cost : ℕ) (next : QueryComplexity.OracleAlg Q A R) (O : ∀ q : Q, A q) :
    queriedInputs (QueryComplexity.OracleAlg.step cost next) O = queriedInputs next O := by
  rw [queriedInputs_def]

@[simp]
theorem queriedInputs_query {Q : Type*} [DecidableEq Q] {A : Q → Type*} {R : Type*}
    (q : Q) (next : A q → QueryComplexity.OracleAlg Q A R) (O : ∀ q : Q, A q) :
    queriedInputs (QueryComplexity.OracleAlg.query q next) O =
      insert q (queriedInputs (next (O q)) O) := by
  rw [queriedInputs_def]

/-- The number of distinct queried inputs never exceeds `alg.queries O`. -/
theorem card_queriedInputs_le_queries {Q : Type*} [DecidableEq Q] {A : Q → Type*} {R : Type*}
    (alg : QueryComplexity.OracleAlg Q A R) (O : ∀ q : Q, A q) :
    (queriedInputs alg O).card ≤ alg.queries O := by
  induction alg with
  | pure _ => simp
  | step _ _ ih => simp [ih]
  | query q _ ih =>
    simp only [queriedInputs_query, QueryComplexity.OracleAlg.queries_query]
    exact (Finset.card_insert_le _ _).trans (by have := ih (O q); omega)

/-- If two oracles agree on every query in `queriedInputs alg O₁`, then `alg` returns the same
output on both oracles. -/
theorem run_eq_of_eqOn_queriedInputs {Q : Type*} [DecidableEq Q] {A : Q → Type*} {R : Type*}
    (alg : QueryComplexity.OracleAlg Q A R) {O₁ O₂ : ∀ q : Q, A q}
    (h : ∀ q ∈ queriedInputs alg O₁, O₁ q = O₂ q) : alg.run O₁ = alg.run O₂ := by
  induction alg with
  | pure _ => rfl
  | step _ _ ih => exact ih h
  | query q next ih =>
    have hq : O₁ q = O₂ q := h q (by simp)
    simp only [QueryComplexity.OracleAlg.run_query]
    have hsub := ih (O₁ q) fun x hx ↦ h x (by simp [hx])
    rw [hsub, hq]

private lemma queriedInputs_lower_bound_of_distinguish {r : ℕ} (hr4 : 4 ≤ r)
    (alg : QueryComplexity.OracleAlg (Set (Fin r ⊕ Fin r)) (fun _ ↦ ℕ) Bool)
    (hZ : alg.run (fun S ↦ (Matroid.binarySpike r).rk S) = true)
    (hH_false : ∀ H : Set (Fin r ⊕ Fin r),
      (Matroid.binarySpike r).IsCircuitHyperplane H →
      alg.run (fun S ↦ ((Matroid.binarySpike r).relax H).rk S) = false) :
    2 ^ (r - 1) ≤ alg.queries (fun S ↦ (Matroid.binarySpike r).rk S) ∧
      2 ^ (r - 1) ≤ alg.steps (fun S ↦ (Matroid.binarySpike r).rk S) := by
  classical
  let O₀ : Set (Fin r ⊕ Fin r) → ℕ := fun S ↦ (Matroid.binarySpike r).rk S
  let 𝒯 : Set (Set (Fin r ⊕ Fin r)) :=
    {H | Matroid.IsSpikeTransversal H ∧ Even (H ∩ Set.range Sum.inr).ncard}
  have hsub : 𝒯 ⊆ (queriedInputs alg O₀ : Set (Set (Fin r ⊕ Fin r))) := by
    intro H hHT
    by_contra hnot
    have hH : (Matroid.binarySpike r).IsCircuitHyperplane H :=
      (Matroid.binarySpike_isCircuitHyperplane_of_isSpikeTransversal (by omega) hHT.1).mpr hHT.2
    have heq : ∀ S ∈ queriedInputs alg O₀, O₀ S = ((Matroid.binarySpike r).relax H).rk S := by
      intro S hS
      have hne : S ≠ H := fun h ↦ hnot (h ▸ hS)
      exact (hH.relax_rk_of_ne (by simpa [Matroid.binarySpike_ground] using hne)).symm
    have hrun := run_eq_of_eqOn_queriedInputs alg heq
    rw [hZ, hH_false H hH] at hrun
    cases hrun
  have hcard_le : 𝒯.ncard ≤ (queriedInputs alg O₀).card := by
    rw [← Set.ncard_coe_finset (queriedInputs alg O₀)]
    exact Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  have hcard_𝒯 : 𝒯.ncard = 2 ^ (r - 1) := Matroid.binarySpike_evenTransversal_ncard (by omega)
  have hq : 2 ^ (r - 1) ≤ alg.queries O₀ := by
    have := card_queriedInputs_le_queries alg O₀
    omega
  exact ⟨hq, hq.trans (alg.queries_le_steps O₀)⟩

/-- Theorem (`final2.tex:1920-1926`, primal class): for `4 ≤ n` and any even `r ≥ 4`, any
rank-oracle algorithm deciding `\mathcal{K}_n` on all ground-set-`Set.univ` matroids on
`Fin r ⊕ Fin r` must make at least `2 ^ (r - 1)` queries (and hence at least `2 ^ (r - 1)` steps)
on `Z_r`. -/
theorem oracleAlg_kinserClass_lower_bound {n r : ℕ} (hn : 4 ≤ n) (hr4 : 4 ≤ r) (hr : Even r)
    (alg : QueryComplexity.OracleAlg (Set (Fin r ⊕ Fin r)) (fun _ ↦ ℕ) Bool)
    (hcorr : ∀ M : Matroid (Fin r ⊕ Fin r), M.E = Set.univ →
      ((alg.run (fun S ↦ M.rk S) = true) ↔ M.IsInKinserClass n)) :
    2 ^ (r - 1) ≤ alg.queries (fun S ↦ (Matroid.binarySpike r).rk S) ∧
      2 ^ (r - 1) ≤ alg.steps (fun S ↦ (Matroid.binarySpike r).rk S) := by
  refine queriedInputs_lower_bound_of_distinguish hr4 alg
    ((hcorr _ (Matroid.binarySpike_ground r)).mpr (binarySpike_isInKinserClass r hn))
    fun H hH ↦ ?_
  have hnot := even_binarySpike_relax_not_isInKinserClass hr4 hr hn hH
  rw [← hcorr _ (by rw [Matroid.relax_ground, Matroid.binarySpike_ground])] at hnot
  exact Bool.eq_false_iff.mpr hnot

/-- Theorem (`final2.tex:1920-1926`, dual class): for `4 ≤ n` and any even `r ≥ 4`, any
rank-oracle algorithm deciding `\mathcal{K}_n^*` on all ground-set-`Set.univ` matroids on
`Fin r ⊕ Fin r` must make at least `2 ^ (r - 1)` queries (and hence at least `2 ^ (r - 1)` steps)
on `Z_r`. -/
theorem oracleAlg_dualKinserClass_lower_bound {n r : ℕ} (hn : 4 ≤ n) (hr4 : 4 ≤ r) (hr : Even r)
    (alg : QueryComplexity.OracleAlg (Set (Fin r ⊕ Fin r)) (fun _ ↦ ℕ) Bool)
    (hcorr : ∀ M : Matroid (Fin r ⊕ Fin r), M.E = Set.univ →
      ((alg.run (fun S ↦ M.rk S) = true) ↔ M.IsInDualKinserClass n)) :
    2 ^ (r - 1) ≤ alg.queries (fun S ↦ (Matroid.binarySpike r).rk S) ∧
      2 ^ (r - 1) ≤ alg.steps (fun S ↦ (Matroid.binarySpike r).rk S) := by
  refine queriedInputs_lower_bound_of_distinguish hr4 alg
    ((hcorr _ (Matroid.binarySpike_ground r)).mpr (binarySpike_isInDualKinserClass hr hn))
    fun H hH ↦ ?_
  have hnot := even_binarySpike_relax_not_isInDualKinserClass hr4 hr hn hH
  rw [← hcorr _ (by rw [Matroid.relax_ground, Matroid.binarySpike_ground])] at hnot
  exact Bool.eq_false_iff.mpr hnot

private lemma succ_sq_le_two_pow {t : ℕ} (ht : 6 ≤ t) : (t + 1) ^ 2 ≤ 2 ^ t := by
  induction t with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 6
    · obtain rfl : k = 5 := by omega
      norm_num
    · have hk6 : 6 ≤ k := by omega
      have ihk := ih hk6
      have hlin : 2 * k + 3 ≤ (k + 1) ^ 2 := by nlinarith
      calc (k + 1 + 1) ^ 2 = (k + 1) ^ 2 + (2 * k + 3) := by ring
        _ ≤ (k + 1) ^ 2 + (k + 1) ^ 2 := Nat.add_le_add_left hlin _
        _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add ihk ihk
        _ = 2 ^ (k + 1) := by ring

private lemma exists_two_pow_gt_poly_eval (p : Polynomial ℕ) :
    ∃ k : ℕ, 2 ≤ k ∧ p.eval (4 * k) < 2 ^ (2 * k - 1) := by
  let d := p.natDegree
  let C : ℕ := ∑ i ∈ Finset.range (d + 1), p.coeff i
  let A : ℕ := C * 4 ^ d + 1
  let t : ℕ := max 6 (A + d + 1)
  let k : ℕ := 2 ^ t
  have ht6 : 6 ≤ t := le_max_left _ _
  have hAt : A ≤ t := le_trans (by omega) (le_max_right _ _)
  have hdt : d ≤ t := le_trans (by omega) (le_max_right _ _)
  have hk2 : 2 ≤ k := by
    have : 2 ≤ 2 ^ t := Nat.le_self_pow (by omega) 2
    exact this
  have hk1 : 1 ≤ 4 * k := by omega
  have heval_le : p.eval (4 * k) ≤ C * (4 * k) ^ d := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk1 hid)
  have hpow_A : A < 2 ^ A := Nat.lt_two_pow_self
  have hC_lt : C * 4 ^ d < 2 ^ A := Nat.lt_of_lt_of_le (by omega : C * 4 ^ d < A) hpow_A.le
  have hexp_lt : A + t * d < 2 * k - 1 := by
    have h1 : A + t * d ≤ t + t * t := Nat.add_le_add hAt (Nat.mul_le_mul_left t hdt)
    have h2 : t + t * t < (t + 1) ^ 2 := by nlinarith
    have h3 := succ_sq_le_two_pow ht6
    have h4 : 2 ^ t ≤ 2 * 2 ^ t - 1 := by
      have : 1 ≤ 2 ^ t := Nat.one_le_two_pow
      omega
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 (le_trans h3 h4))
  refine ⟨k, hk2, ?_⟩
  have hkd : (4 * k) ^ d = 4 ^ d * 2 ^ (t * d) := by
    rw [mul_pow, ← pow_mul]
  calc p.eval (4 * k) ≤ C * (4 * k) ^ d := heval_le
    _ = (C * 4 ^ d) * 2 ^ (t * d) := by rw [hkd]; ring
    _ < 2 ^ A * 2 ^ (t * d) := Nat.mul_lt_mul_of_pos_right hC_lt (Nat.two_pow_pos (t * d))
    _ = 2 ^ (A + t * d) := (pow_add 2 A (t * d)).symm
    _ < 2 ^ (2 * k - 1) := Nat.pow_lt_pow_right (by omega) hexp_lt

/-- Theorem (`final2.tex:1920-1926`, primal class): for `4 ≤ n`, there is no polynomial-time
oracle algorithm (`HasStepBound` bounded by `p.eval (2 * r)`) deciding `\mathcal{K}_n`. -/
theorem no_polytime_oracleAlg_kinserClass {n : ℕ} (hn : 4 ≤ n) (p : Polynomial ℕ)
    (alg : ∀ r : ℕ, QueryComplexity.OracleAlg (Set (Fin r ⊕ Fin r)) (fun _ ↦ ℕ) Bool)
    (hcorr : ∀ (r : ℕ) (M : Matroid (Fin r ⊕ Fin r)), M.E = Set.univ →
      ((alg r).run (fun S ↦ M.rk S) = true ↔ M.IsInKinserClass n)) :
    ¬ ∀ r : ℕ, (alg r).HasStepBound
      (fun M : {M : Matroid (Fin r ⊕ Fin r) // M.E = Set.univ} ↦ fun S ↦ M.1.rk S)
      (p.eval (2 * r)) := by
  intro hpoly
  obtain ⟨k, hk2, hgt⟩ := exists_two_pow_gt_poly_eval p
  have hlb := (oracleAlg_kinserClass_lower_bound hn (by omega : 4 ≤ 2 * k)
    ⟨k, two_mul k⟩ (alg (2 * k)) (hcorr (2 * k))).2
  have hstep := hpoly (2 * k) ⟨Matroid.binarySpike (2 * k), Matroid.binarySpike_ground (2 * k)⟩
  dsimp only at hstep
  rw [show 2 * (2 * k) = 4 * k by omega] at hstep
  omega

/-- Theorem (`final2.tex:1920-1926`, dual class): for `4 ≤ n`, there is no polynomial-time oracle
algorithm (`HasStepBound` bounded by `p.eval (2 * r)`) deciding `\mathcal{K}_n^*`. -/
theorem no_polytime_oracleAlg_dualKinserClass {n : ℕ} (hn : 4 ≤ n) (p : Polynomial ℕ)
    (alg : ∀ r : ℕ, QueryComplexity.OracleAlg (Set (Fin r ⊕ Fin r)) (fun _ ↦ ℕ) Bool)
    (hcorr : ∀ (r : ℕ) (M : Matroid (Fin r ⊕ Fin r)), M.E = Set.univ →
      ((alg r).run (fun S ↦ M.rk S) = true ↔ M.IsInDualKinserClass n)) :
    ¬ ∀ r : ℕ, (alg r).HasStepBound
      (fun M : {M : Matroid (Fin r ⊕ Fin r) // M.E = Set.univ} ↦ fun S ↦ M.1.rk S)
      (p.eval (2 * r)) := by
  intro hpoly
  obtain ⟨k, hk2, hgt⟩ := exists_two_pow_gt_poly_eval p
  have hlb := (oracleAlg_dualKinserClass_lower_bound hn (by omega : 4 ≤ 2 * k)
    ⟨k, two_mul k⟩ (alg (2 * k)) (hcorr (2 * k))).2
  have hstep := hpoly (2 * k) ⟨Matroid.binarySpike (2 * k), Matroid.binarySpike_ground (2 * k)⟩
  dsimp only at hstep
  rw [show 2 * (2 * k) = 4 * k by omega] at hstep
  omega

/-- Ground-set cardinality formulation (`p.eval M.E.ncard`) of
`no_polytime_oracleAlg_kinserClass`. -/
theorem no_polytime_oracleAlg_kinserClass_ncard {n : ℕ} (hn : 4 ≤ n) (p : Polynomial ℕ)
    (alg : ∀ r : ℕ, QueryComplexity.OracleAlg (Set (Fin r ⊕ Fin r)) (fun _ ↦ ℕ) Bool)
    (hcorr : ∀ (r : ℕ) (M : Matroid (Fin r ⊕ Fin r)), M.E = Set.univ →
      ((alg r).run (fun S ↦ M.rk S) = true ↔ M.IsInKinserClass n)) :
    ¬ ∀ (r : ℕ) (M : Matroid (Fin r ⊕ Fin r)), M.E = Set.univ →
      (alg r).steps (fun S ↦ M.rk S) ≤ p.eval M.E.ncard := by
  intro hpoly
  refine no_polytime_oracleAlg_kinserClass hn p alg hcorr fun r ⟨M, hME⟩ ↦ ?_
  have hcard : M.E.ncard = 2 * r := by
    rw [hME, Set.ncard_univ, Nat.card_sum, Nat.card_fin]; omega
  simpa only [hcard] using hpoly r M hME

/-- Ground-set cardinality formulation (`p.eval M.E.ncard`) of
`no_polytime_oracleAlg_dualKinserClass`. -/
theorem no_polytime_oracleAlg_dualKinserClass_ncard {n : ℕ} (hn : 4 ≤ n) (p : Polynomial ℕ)
    (alg : ∀ r : ℕ, QueryComplexity.OracleAlg (Set (Fin r ⊕ Fin r)) (fun _ ↦ ℕ) Bool)
    (hcorr : ∀ (r : ℕ) (M : Matroid (Fin r ⊕ Fin r)), M.E = Set.univ →
      ((alg r).run (fun S ↦ M.rk S) = true ↔ M.IsInDualKinserClass n)) :
    ¬ ∀ (r : ℕ) (M : Matroid (Fin r ⊕ Fin r)), M.E = Set.univ →
      (alg r).steps (fun S ↦ M.rk S) ≤ p.eval M.E.ncard := by
  intro hpoly
  refine no_polytime_oracleAlg_dualKinserClass hn p alg hcorr fun r ⟨M, hME⟩ ↦ ?_
  have hcard : M.E.ncard = 2 * r := by
    rw [hME, Set.ncard_univ, Nat.card_sum, Nat.card_fin]; omega
  simpa only [hcard] using hpoly r M hME

/-- Non-vacuity witness on `r = 4`: `Z_4` has `8` elements, rank `4`, and belongs to both
`\mathcal{K}_4` and `\mathcal{K}_4^*`, while relaxing `Set.range Sum.inr` preserves the ground set
`Set.univ` and exits both `\mathcal{K}_4` and `\mathcal{K}_4^*`. -/
theorem binarySpike_four_witness :
    (Matroid.binarySpike 4).E.ncard = 8 ∧
      (Matroid.binarySpike 4).rank = 4 ∧
      (Matroid.binarySpike 4).IsInKinserClass 4 ∧
      (Matroid.binarySpike 4).IsInDualKinserClass 4 ∧
      ((Matroid.binarySpike 4).relax (Set.range Sum.inr)).E = Set.univ ∧
      ¬ ((Matroid.binarySpike 4).relax (Set.range Sum.inr)).IsInKinserClass 4 ∧
      ¬ ((Matroid.binarySpike 4).relax (Set.range Sum.inr)).IsInDualKinserClass 4 := by
  have hr4 : Even 4 := ⟨2, rfl⟩
  have hH : (Matroid.binarySpike 4).IsCircuitHyperplane (Set.range Sum.inr) := by
    refine (Matroid.binarySpike_isCircuitHyperplane_of_isSpikeTransversal (by omega)
      (Matroid.range_inr_isSpikeTransversal 4)).mpr ?_
    rw [Set.inter_self, Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin]
    exact ⟨2, rfl⟩
  refine ⟨by rw [binarySpike_ground_ncard], binarySpike_rank 4,
    binarySpike_isInKinserClass 4 le_rfl, binarySpike_isInDualKinserClass hr4 le_rfl,
    by rw [Matroid.relax_ground, binarySpike_ground],
    even_binarySpike_relax_not_isInKinserClass le_rfl hr4 le_rfl hH,
    even_binarySpike_relax_not_isInDualKinserClass le_rfl hr4 le_rfl hH⟩

end OracleLowerBound

end Papers.arxiv_1401_0500
