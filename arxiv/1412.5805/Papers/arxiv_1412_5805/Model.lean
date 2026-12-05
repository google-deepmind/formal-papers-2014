module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Costa, M. Farber, "Random Simplicial
   Complexes", arXiv:1412.5805 (v2, 2015), https://arxiv.org/abs/1412.5805. Public domain
   dedication under CC Public Domain (https://creativecommons.org/licenses/publicdomain/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.AlgebraicTopology.SimplicialComplex.Skeleton

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum

/-!
# Multi-Parameter Random Simplicial Complexes: Model and Containment Formula

Formalization of Section 2.1 of A. Costa and M. Farber, *Random Simplicial Complexes*
(`arXiv:1412.5805v2`, 2015): external faces and external face counts `e_i(Y)`, the space of
`r`-dimensional subcomplexes of the simplex `\Delta_n`, the multi-parameter probability measure
`\mathbb{P}_r` on `Y_r(n; \mathbf{p})`, the interval containment identity (Lemma 2.2),
and normalization `\sum_{Y \subset \Delta_n^{(r)}} \mathbb{P}_r(Y) = 1` (Corollary 2.3).

## Main declarations

- `Papers.«arxiv-1412.5805».IsExternalFace`, `Papers.«arxiv-1412.5805».externalFaceCount`,
  `Papers.«arxiv-1412.5805».boundaryInCount`: external faces `\sigma \notin Y` with
  `\partial \sigma \subset Y`, external face counts `e_i(Y)`, and boundary-contained counts
  `g_i(Y) = f_i(Y) + e_i(Y)`.
- `Papers.«arxiv-1412.5805».ambientSkeleton`, `Papers.«arxiv-1412.5805».SubcomplexSpace`:
  the `r`-skeleton `\Delta_n^{(r)}` on `Fin n` and the finite type of its subcomplexes.
- `Papers.«arxiv-1412.5805».IsProbParam`, `Papers.«arxiv-1412.5805».probWeight`,
  `Papers.«arxiv-1412.5805».probEvent`, `Papers.«arxiv-1412.5805».randomComplexPMF`:
  the multi-parameter probability weights `\mathbb{P}_r(Y)` and `PMF` on `SubcomplexSpace r n`.
- `Papers.«arxiv-1412.5805».sum_probWeight_Icc`: Lemma 2.2, computing
  `\mathbb{P}_r(A \subset Y \subset B)` when `\partial \sigma \subset A` for every external face
  `\sigma` of `B` of dimension `\le r`.
- `Papers.«arxiv-1412.5805».sum_probWeight_eq_one`: Corollary 2.3, showing
  `\sum_{Y \subset \Delta_n^{(r)}} \mathbb{P}_r(Y) = 1`.

## Source correspondence

- `multiparameter2a.tex` (Section 2.1):
  - Definition 2.1: `IsExternalFace`, `externalFaceCount`,
    `externalFaceCount_zero_add_faceCount_zero`, `faceCount_add_externalFaceCount_le_choose`.
  - Eq. (1): `probWeight`, `probWeight_eq_zero_of_param_eq_zero`,
    `probWeight_eq_zero_of_param_eq_one`.
  - Lemma 2.2 (Eq. (3)): `sum_probWeight_Icc`.
  - Corollary 2.3 (Eq. (2)): `sum_probWeight_eq_one`, `randomComplexPMF`.
-/

@[expose] public section

namespace Papers.arxiv_1412_5805

open Finset

/-! ### 1. External faces and boundary-contained simplex counts -/

section ExternalFaces

variable {ι : Type*}

/-- A finite vertex set `σ` is an *external face* of `Y` if `σ` is nonempty, `σ ∉ Y`, and every
nonempty proper subset of `σ` belongs to `Y` (`\partial \sigma \subset Y`). -/
def IsExternalFace (Y : PreAbstractSimplicialComplex ι) (σ : Finset ι) : Prop :=
  σ.Nonempty ∧ σ ∉ Y ∧ ∀ τ : Finset ι, τ ⊂ σ → τ.Nonempty → τ ∈ Y

/-- Definitional characterization of `IsExternalFace`. -/
theorem isExternalFace_def (Y : PreAbstractSimplicialComplex ι) (σ : Finset ι) :
    IsExternalFace Y σ ↔
      σ.Nonempty ∧ σ ∉ Y ∧ ∀ τ : Finset ι, τ ⊂ σ → τ.Nonempty → τ ∈ Y :=
  Iff.rfl

/-- Characterization of `IsExternalFace Y σ`. -/
@[simp, grind =]
theorem isExternalFace_iff {Y : PreAbstractSimplicialComplex ι} {σ : Finset ι} :
    IsExternalFace Y σ ↔
      σ.Nonempty ∧ σ ∉ Y ∧ ∀ τ : Finset ι, τ ⊂ σ → τ.Nonempty → τ ∈ Y :=
  Iff.rfl

/-- Number `e_i(Y)` of `i`-dimensional external faces of `Y` (`σ.card = i + 1`). -/
noncomputable def externalFaceCount (Y : PreAbstractSimplicialComplex ι) (i : ℕ) : ℕ :=
  Set.ncard {σ : Finset ι | IsExternalFace Y σ ∧ σ.card = i + 1}

/-- Definitional equation for `externalFaceCount`. -/
theorem externalFaceCount_def (Y : PreAbstractSimplicialComplex ι) (i : ℕ) :
    externalFaceCount Y i = Set.ncard {σ : Finset ι | IsExternalFace Y σ ∧ σ.card = i + 1} :=
  rfl

/-- Number `g_i(Y)` of `(i + 1)`-element sets whose boundary is contained in `Y`. -/
noncomputable def boundaryInCount (Y : PreAbstractSimplicialComplex ι) (i : ℕ) : ℕ :=
  Set.ncard {σ : Finset ι | σ.Nonempty ∧ σ.card = i + 1 ∧
    ∀ τ : Finset ι, τ ⊂ σ → τ.Nonempty → τ ∈ Y}

/-- Definitional equation for `boundaryInCount`. -/
theorem boundaryInCount_def (Y : PreAbstractSimplicialComplex ι) (i : ℕ) :
    boundaryInCount Y i = Set.ncard {σ : Finset ι | σ.Nonempty ∧ σ.card = i + 1 ∧
      ∀ τ : Finset ι, τ ⊂ σ → τ.Nonempty → τ ∈ Y} :=
  rfl

/-- Every face of `Y` has its boundary contained in `Y` by downward closure. -/
theorem boundary_mem_of_mem {Y : PreAbstractSimplicialComplex ι} {σ : Finset ι} (hσ : σ ∈ Y)
    {τ : Finset ι} (hτσ : τ ⊂ σ) (hτ : τ.Nonempty) : τ ∈ Y :=
  (Y.isRelLowerSet_faces hσ).2 hτσ.1 hτ

/-- Partition `g_i(Y) = f_i(Y) + e_i(Y)` on finite vertex types. -/
theorem boundaryInCount_eq_faceCount_add_externalFaceCount [Finite ι]
    (Y : PreAbstractSimplicialComplex ι) (i : ℕ) :
    boundaryInCount Y i = Y.faceCount i + externalFaceCount Y i := by
  classical
  let _ := Fintype.ofFinite ι
  let G : Finset (Finset ι) := Finset.univ.filter fun σ ↦
    σ.Nonempty ∧ σ.card = i + 1 ∧ ∀ τ : Finset ι, τ ⊂ σ → τ.Nonempty → τ ∈ Y
  let F : Finset (Finset ι) := Finset.univ.filter fun σ ↦ σ ∈ Y ∧ σ.card = i + 1
  let E : Finset (Finset ι) := Finset.univ.filter fun σ ↦ IsExternalFace Y σ ∧ σ.card = i + 1
  have hG : {σ : Finset ι | σ.Nonempty ∧ σ.card = i + 1 ∧
      ∀ τ : Finset ι, τ ⊂ σ → τ.Nonempty → τ ∈ Y} = (G : Set (Finset ι)) := by
    ext σ; simp [G]
  have hF : {σ : Finset ι | σ ∈ Y ∧ σ.card = i + 1} = (F : Set (Finset ι)) := by
    ext σ; simp [F]
  have hE : {σ : Finset ι | IsExternalFace Y σ ∧ σ.card = i + 1} = (E : Set (Finset ι)) := by
    ext σ; simp [E]
  have hunion : G = F ∪ E := by
    ext σ
    simp only [G, F, E, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      isExternalFace_iff]
    constructor
    · rintro ⟨hne, hcard, hbdry⟩
      by_cases hσ : σ ∈ Y
      · exact Or.inl ⟨hσ, hcard⟩
      · exact Or.inr ⟨⟨hne, hσ, hbdry⟩, hcard⟩
    · rintro (⟨hσ, hcard⟩ | ⟨⟨hne, _, hbdry⟩, hcard⟩)
      · exact ⟨(Y.isRelLowerSet_faces hσ).1, hcard,
          fun τ hτσ hτ ↦ boundary_mem_of_mem hσ hτσ hτ⟩
      · exact ⟨hne, hcard, hbdry⟩
  have hdisj : Disjoint F E := Finset.disjoint_filter.mpr fun σ _ h1 h2 ↦ h2.1.2.1 h1.1
  rw [boundaryInCount_def, PreAbstractSimplicialComplex.faceCount_def, externalFaceCount_def,
    hG, hF, hE, Set.ncard_coe_finset, Set.ncard_coe_finset, Set.ncard_coe_finset, hunion,
    Finset.card_union_of_disjoint hdisj]

/-- For `i = 0` on `Fin n`, `e_0(Y) + f_0(Y) = n`. -/
theorem externalFaceCount_zero_add_faceCount_zero {n : ℕ}
    (Y : PreAbstractSimplicialComplex (Fin n)) :
    externalFaceCount Y 0 + Y.faceCount 0 = n := by
  classical
  have hG : boundaryInCount Y 0 = n := by
    have heq : {σ : Finset (Fin n) | σ.Nonempty ∧ σ.card = 1 ∧
        ∀ τ : Finset (Fin n), τ ⊂ σ → τ.Nonempty → τ ∈ Y} =
        ((Finset.univ : Finset (Fin n)).powersetCard 1 : Set (Finset (Fin n))) := by
      ext σ
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ,
        true_and]
      refine ⟨fun ⟨_, hc, _⟩ ↦ hc, fun hc ↦ ⟨Finset.card_pos.mp (by omega), hc, ?_⟩⟩
      intro τ hτσ hτ
      have := Finset.card_lt_card hτσ
      have := Finset.card_pos.mpr hτ
      omega
    rw [boundaryInCount_def, heq, Set.ncard_coe_finset, Finset.card_powersetCard,
      Finset.card_fin, Nat.choose_one_right]
  rw [add_comm, ← boundaryInCount_eq_faceCount_add_externalFaceCount, hG]

/-- For any `i` on `Fin n`, `f_i(Y) + e_i(Y) ≤ n.choose (i + 1)`. -/
theorem faceCount_add_externalFaceCount_le_choose {n : ℕ}
    (Y : PreAbstractSimplicialComplex (Fin n)) (i : ℕ) :
    Y.faceCount i + externalFaceCount Y i ≤ n.choose (i + 1) := by
  classical
  rw [← boundaryInCount_eq_faceCount_add_externalFaceCount, boundaryInCount_def]
  have hsub : {σ : Finset (Fin n) | σ.Nonempty ∧ σ.card = i + 1 ∧
      ∀ τ : Finset (Fin n), τ ⊂ σ → τ.Nonempty → τ ∈ Y} ⊆
      ((Finset.univ : Finset (Fin n)).powersetCard (i + 1) : Set (Finset (Fin n))) := by
    intro σ hσ
    simp only [Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact hσ.2.1
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rwa [Set.ncard_coe_finset, Finset.card_powersetCard, Finset.card_fin] at hle

/-- The void complex `⊥` on `Fin n` has `n` external `0`-faces and `0` higher external faces. -/
@[simp, grind =]
theorem externalFaceCount_bot (n i : ℕ) :
    externalFaceCount (⊥ : PreAbstractSimplicialComplex (Fin n)) i = if i = 0 then n else 0 := by
  split_ifs with hi
  · subst hi
    have h := externalFaceCount_zero_add_faceCount_zero (⊥ : PreAbstractSimplicialComplex (Fin n))
    rw [PreAbstractSimplicialComplex.faceCount_bot] at h
    omega
  · have hemp : {σ : Finset (Fin n) |
        IsExternalFace (⊥ : PreAbstractSimplicialComplex (Fin n)) σ ∧ σ.card = i + 1} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun σ ⟨hExt, hc⟩ ↦ ?_
      have h2 : 2 ≤ σ.card := by omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < σ.card)
      have hss : ({v} : Finset (Fin n)) ⊂ σ :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hv, fun h ↦ by
          have := congrArg Finset.card h; simp at this; omega⟩
      exact hExt.2.2 {v} hss (Finset.singleton_nonempty v)
    rw [externalFaceCount_def, hemp, Set.ncard_empty]

/-- The `r`-skeleton of `\Delta_n` has no external faces of dimension `i ≤ r`. -/
@[simp, grind =]
theorem externalFaceCount_top_skeleton {n r i : ℕ} (hi : i ≤ r) :
    externalFaceCount ((⊤ : PreAbstractSimplicialComplex (Fin n)).skeleton r) i = 0 := by
  have hemp : {σ : Finset (Fin n) |
      IsExternalFace ((⊤ : PreAbstractSimplicialComplex (Fin n)).skeleton r) σ ∧
      σ.card = i + 1} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun σ ⟨hExt, hc⟩ ↦ hExt.2.1 ?_
    rw [PreAbstractSimplicialComplex.mem_skeleton]
    exact ⟨hExt.1, by omega⟩
  rw [externalFaceCount_def, hemp, Set.ncard_empty]

end ExternalFaces

/-! ### 2. Subcomplex sample space and probability weights -/

section ProbabilityModel

/-- Ambient `r`-skeleton `\Delta_n^{(r)}` on vertex set `Fin n`. -/
def ambientSkeleton (r n : ℕ) : PreAbstractSimplicialComplex (Fin n) :=
  (⊤ : PreAbstractSimplicialComplex (Fin n)).skeleton r

/-- Definitional equation for `ambientSkeleton`. -/
theorem ambientSkeleton_def (r n : ℕ) :
    ambientSkeleton r n = (⊤ : PreAbstractSimplicialComplex (Fin n)).skeleton r :=
  rfl

/-- Membership characterization for `ambientSkeleton r n`. -/
@[simp, grind =]
theorem mem_ambientSkeleton {r n : ℕ} {σ : Finset (Fin n)} :
    σ ∈ ambientSkeleton r n ↔ σ.Nonempty ∧ σ.card ≤ r + 1 := by
  rw [ambientSkeleton_def, PreAbstractSimplicialComplex.mem_skeleton]
  rfl

/-- Sample space of all simplicial subcomplexes `Y ⊂ \Delta_n^{(r)}`. -/
abbrev SubcomplexSpace (r n : ℕ) : Type :=
  {Y : PreAbstractSimplicialComplex (Fin n) // Y ≤ ambientSkeleton r n}

/-- Finite set of faces of a subcomplex `Y \in \mathrm{SubcomplexSpace}\ r\ n`. -/
noncomputable def subcomplexToFinset (r n : ℕ) (Y : SubcomplexSpace r n) :
    Finset (Finset (Fin n)) :=
  let _ := Classical.decPred (· ∈ Y.1)
  Finset.univ.filter (· ∈ Y.1)

theorem subcomplexToFinset_injective (r n : ℕ) :
    Function.Injective (subcomplexToFinset r n) := by
  intro Y₁ Y₂ h
  apply Subtype.ext
  apply SetLike.ext
  intro σ
  have hmem := Finset.ext_iff.mp h σ
  simpa [subcomplexToFinset] using hmem

noncomputable instance instFintypeSubcomplexSpace (r n : ℕ) : Fintype (SubcomplexSpace r n) :=
  Fintype.ofInjective (subcomplexToFinset r n) (subcomplexToFinset_injective r n)

/-- Predicate stating that `p = (p_0, ..., p_r)` consists of valid probabilities in `[0, 1]`. -/
def IsProbParam (r : ℕ) (p : Fin (r + 1) → ℝ) : Prop :=
  ∀ i : Fin (r + 1), 0 ≤ p i ∧ p i ≤ 1

/-- Definitional characterization of `IsProbParam`. -/
theorem isProbParam_def (r : ℕ) (p : Fin (r + 1) → ℝ) :
    IsProbParam r p ↔ ∀ i : Fin (r + 1), 0 ≤ p i ∧ p i ≤ 1 :=
  Iff.rfl

/-- Characterization of `IsProbParam r p`. -/
@[simp, grind =]
theorem isProbParam_iff {r : ℕ} {p : Fin (r + 1) → ℝ} :
    IsProbParam r p ↔ ∀ i : Fin (r + 1), 0 ≤ p i ∧ p i ≤ 1 :=
  Iff.rfl

/-- Probability weight `\mathbb{P}_r(Y) = \prod_{i=0}^r p_i^{f_i(Y)} (1 - p_i)^{e_i(Y)}`. -/
noncomputable def probWeight (r n : ℕ) (p : Fin (r + 1) → ℝ)
    (Y : PreAbstractSimplicialComplex (Fin n)) : ℝ :=
  (∏ i : Fin (r + 1), p i ^ Y.faceCount i) *
    (∏ i : Fin (r + 1), (1 - p i) ^ externalFaceCount Y i)

/-- Definitional equation for `probWeight`. -/
theorem probWeight_def (r n : ℕ) (p : Fin (r + 1) → ℝ)
    (Y : PreAbstractSimplicialComplex (Fin n)) :
    probWeight r n p Y =
      (∏ i : Fin (r + 1), p i ^ Y.faceCount i) *
        (∏ i : Fin (r + 1), (1 - p i) ^ externalFaceCount Y i) :=
  rfl

/-- Nonnegativity of `probWeight` for valid probability parameters. -/
theorem probWeight_nonneg {r n : ℕ} {p : Fin (r + 1) → ℝ} (hp : IsProbParam r p)
    (Y : PreAbstractSimplicialComplex (Fin n)) : 0 ≤ probWeight r n p Y := by
  rw [probWeight_def]
  refine mul_nonneg (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hp i).1 _)
    (Finset.prod_nonneg fun i _ ↦ pow_nonneg (sub_nonneg.mpr (hp i).2) _)

/-- If `p_i = 0` and `f_i(Y) > 0`, then `\mathbb{P}_r(Y) = 0`. -/
theorem probWeight_eq_zero_of_param_eq_zero {r n : ℕ} {p : Fin (r + 1) → ℝ}
    {Y : PreAbstractSimplicialComplex (Fin n)} {i : Fin (r + 1)}
    (hpi : p i = 0) (hf : 0 < Y.faceCount i) : probWeight r n p Y = 0 := by
  rw [probWeight_def]
  have h0 : ∏ j : Fin (r + 1), p j ^ Y.faceCount j = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hpi, zero_pow (Nat.ne_of_gt hf)])
  rw [h0, zero_mul]

/-- If `p_i = 1` and `e_i(Y) > 0`, then `\mathbb{P}_r(Y) = 0`. -/
theorem probWeight_eq_zero_of_param_eq_one {r n : ℕ} {p : Fin (r + 1) → ℝ}
    {Y : PreAbstractSimplicialComplex (Fin n)} {i : Fin (r + 1)}
    (hpi : p i = 1) (he : 0 < externalFaceCount Y i) : probWeight r n p Y = 0 := by
  rw [probWeight_def]
  have h0 : ∏ j : Fin (r + 1), (1 - p j) ^ externalFaceCount Y j = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [hpi, sub_self, zero_pow (Nat.ne_of_gt he)])
  rw [h0, mul_zero]

/-! ### 3. Inductive proof of Lemma 2.2 and Corollary 2.3 -/

private theorem faceCount_skeleton_of_le {ι : Type*} (Y : PreAbstractSimplicialComplex ι)
    {r i : ℕ} (hi : i ≤ r) : (Y.skeleton r).faceCount i = Y.faceCount i := by
  rw [PreAbstractSimplicialComplex.faceCount_def, PreAbstractSimplicialComplex.faceCount_def]
  congr 1; ext σ
  simp only [Set.mem_ofPred_eq, PreAbstractSimplicialComplex.mem_skeleton]
  exact ⟨fun ⟨⟨hY, _⟩, hc⟩ ↦ ⟨hY, hc⟩, fun ⟨hY, hc⟩ ↦ ⟨⟨hY, by omega⟩, hc⟩⟩

private theorem externalFaceCount_skeleton_of_le {ι : Type*} (Y : PreAbstractSimplicialComplex ι)
    {r i : ℕ} (hi : i ≤ r) : externalFaceCount (Y.skeleton r) i = externalFaceCount Y i := by
  rw [externalFaceCount_def, externalFaceCount_def]
  congr 1; ext σ
  simp only [Set.mem_ofPred_eq, isExternalFace_iff, PreAbstractSimplicialComplex.mem_skeleton]
  refine ⟨fun ⟨⟨hne, hnot, hbdry⟩, hc⟩ ↦ ⟨⟨hne, fun hY ↦ hnot ⟨hY, by omega⟩, ?_⟩, hc⟩,
    fun ⟨⟨hne, hnot, hbdry⟩, hc⟩ ↦ ⟨⟨hne, fun ⟨hY, _⟩ ↦ hnot hY, ?_⟩, hc⟩⟩
  · intro τ hτσ hτ
    exact (hbdry τ hτσ hτ).1
  · intro τ hτσ hτ
    have := Finset.card_lt_card hτσ
    exact ⟨hbdry τ hτσ hτ, by omega⟩

private theorem probWeight_succ_eq {r n : ℕ} (p : Fin (r + 2) → ℝ)
    (Y : PreAbstractSimplicialComplex (Fin n)) :
    probWeight (r + 1) n p Y =
      probWeight r n (fun i ↦ p i.castSucc) (Y.skeleton r) *
        (p (Fin.last (r + 1)) ^ Y.faceCount (r + 1) *
          (1 - p (Fin.last (r + 1))) ^ externalFaceCount Y (r + 1)) := by
  rw [probWeight_def, probWeight_def,
    Fin.prod_univ_castSucc (n := r + 1), Fin.prod_univ_castSucc (n := r + 1)]
  simp only [Fin.val_castSucc, Fin.val_last]
  have hf : ∏ i : Fin (r + 1), p i.castSucc ^ (Y.skeleton r).faceCount i =
      ∏ i : Fin (r + 1), p i.castSucc ^ Y.faceCount i :=
    Finset.prod_congr rfl fun i _ ↦ by rw [faceCount_skeleton_of_le Y (Nat.le_of_lt_succ i.2)]
  have he : ∏ i : Fin (r + 1), (1 - p i.castSucc) ^ externalFaceCount (Y.skeleton r) i =
      ∏ i : Fin (r + 1), (1 - p i.castSucc) ^ externalFaceCount Y i :=
    Finset.prod_congr rfl fun i _ ↦ by
      rw [externalFaceCount_skeleton_of_le Y (Nat.le_of_lt_succ i.2)]
  rw [hf, he]
  ring

private def finsetInterval {α : Type*} [DecidableEq α] (F_A G_B : Finset α) :
    Finset (Finset α) :=
  G_B.powerset.filter (F_A ⊆ ·)

private theorem mem_finsetInterval {α : Type*} [DecidableEq α] {F_A G_B F : Finset α} :
    F ∈ finsetInterval F_A G_B ↔ F_A ⊆ F ∧ F ⊆ G_B := by
  simp [finsetInterval, and_comm]

private theorem sum_pow_binomial_interval {α : Type*} [DecidableEq α]
    {F_A G_B : Finset α} (hsub : F_A ⊆ G_B) (g : ℕ) (hg : G_B.card ≤ g) (x : ℝ) :
    ∑ F ∈ finsetInterval F_A G_B, x ^ F.card * (1 - x) ^ (g - F.card) =
      x ^ F_A.card * (1 - x) ^ (g - G_B.card) := by
  let D := G_B \ F_A
  let e : Finset α → Finset α := fun S ↦ F_A ∪ S
  have he_bij : ∀ S ∈ D.powerset, e S ∈ finsetInterval F_A G_B := by
    intro S hS
    rw [Finset.mem_powerset] at hS
    rw [mem_finsetInterval]
    exact ⟨Finset.subset_union_left,
      Finset.union_subset hsub (hS.trans Finset.sdiff_subset)⟩
  have he_inj : ∀ S₁ ∈ D.powerset, ∀ S₂ ∈ D.powerset, e S₁ = e S₂ → S₁ = S₂ := by
    intro S₁ hS₁ S₂ hS₂ hEq
    rw [Finset.mem_powerset] at hS₁ hS₂
    have hd1 : Disjoint F_A S₁ := Disjoint.mono_right hS₁ disjoint_sdiff_self_right
    have hd2 : Disjoint F_A S₂ := Disjoint.mono_right hS₂ disjoint_sdiff_self_right
    have h1 : (F_A ∪ S₁) \ F_A = S₁ := Finset.union_sdiff_cancel_left hd1
    have h2 : (F_A ∪ S₂) \ F_A = S₂ := Finset.union_sdiff_cancel_left hd2
    rw [← h1, ← h2]
    exact congrArg (· \ F_A) hEq
  have he_surj : ∀ F ∈ finsetInterval F_A G_B, ∃ S, ∃ (_ : S ∈ D.powerset), e S = F := by
    intro F hF
    rw [mem_finsetInterval] at hF
    refine ⟨F \ F_A, Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hF.2 Subset.rfl), ?_⟩
    exact Finset.union_sdiff_of_subset hF.1
  rw [← Finset.sum_bij (fun S _ ↦ e S) he_bij he_inj he_surj (fun _ _ ↦ rfl)]
  have hDcard : D.card = G_B.card - F_A.card := Finset.card_sdiff_of_subset hsub
  have hFAB_card : F_A.card ≤ G_B.card := Finset.card_le_card hsub
  have hterm : ∀ S ∈ D.powerset,
      x ^ (e S).card * (1 - x) ^ (g - (e S).card) =
        x ^ F_A.card * (1 - x) ^ (g - G_B.card) * (x ^ S.card * (1 - x) ^ (D.card - S.card)) := by
    intro S hS
    rw [Finset.mem_powerset] at hS
    have hdisj : Disjoint F_A S := Disjoint.mono_right hS disjoint_sdiff_self_right
    have hcard_e : (e S).card = F_A.card + S.card := Finset.card_union_of_disjoint hdisj
    have hScard : S.card ≤ D.card := Finset.card_le_card hS
    rw [hcard_e]
    have hexp : g - (F_A.card + S.card) = (g - G_B.card) + (D.card - S.card) := by omega
    rw [hexp, pow_add, pow_add]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    Finset.sum_powerset_apply_card (f := fun k ↦ x ^ k * (1 - x) ^ (D.card - k))]
  simp only [nsmul_eq_mul]
  have hbin : ∑ k ∈ Finset.range (D.card + 1),
      (D.card.choose k : ℝ) * (x ^ k * (1 - x) ^ (D.card - k)) = 1 := by
    have h := (add_pow x (1 - x) D.card).symm
    simp only [add_sub_cancel, one_pow] at h
    convert h using 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hbin, mul_one]

/-- **Lemma 2.2**: If `A ≤ B ≤ \Delta_n^{(r)}` and the boundary of every external
face `\sigma` of `B` with `\dim \sigma \le r` is contained in `A`, then
`\mathbb{P}_r(A \subset Y \subset B) = \prod_{i=0}^r p_i^{f_i(A)} (1 - p_i)^{e_i(B)}`. -/
theorem sum_probWeight_Icc :
    ∀ {r n : ℕ} {p : Fin (r + 1) → ℝ}
      {A B : PreAbstractSimplicialComplex (Fin n)},
      A ≤ B → B ≤ ambientSkeleton r n →
      (∀ σ : Finset (Fin n), IsExternalFace B σ → σ.card ≤ r + 1 →
        ∀ τ : Finset (Fin n), τ ⊂ σ → τ.Nonempty → τ ∈ A) →
      (∑ Y : SubcomplexSpace r n,
        Set.indicator {Y : SubcomplexSpace r n | A ≤ Y.1 ∧ Y.1 ≤ B}
          (fun Y ↦ probWeight r n p Y.1) Y) =
        (∏ i : Fin (r + 1), p i ^ A.faceCount i) *
          (∏ i : Fin (r + 1), (1 - p i) ^ externalFaceCount B i)
  | 0, n, p, A, B, hAB, hB, _ => by
      classical
      let F_A : Finset (Fin n) := Finset.univ.filter fun v ↦ ({v} : Finset (Fin n)) ∈ A
      let F_B : Finset (Fin n) := Finset.univ.filter fun v ↦ ({v} : Finset (Fin n)) ∈ B
      have hFAB : F_A ⊆ F_B := fun v hv ↦ by
        simp only [F_A, F_B, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        exact hAB hv
      have hcardA : F_A.card = A.faceCount 0 := by
        rw [PreAbstractSimplicialComplex.faceCount_def]
        have heq : {σ : Finset (Fin n) | σ ∈ A ∧ σ.card = 1} =
            ((F_A.image fun v ↦ ({v} : Finset (Fin n))) : Set (Finset (Fin n))) := by
          ext σ
          simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, F_A,
            Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun ⟨hA, hc⟩ ↦ ?_, fun ⟨v, hv, h⟩ ↦ h ▸ ⟨hv, Finset.card_singleton v⟩⟩
          obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc
          exact ⟨v, hA, rfl⟩
        rw [heq, Set.ncard_coe_finset,
          Finset.card_image_of_injective _ Finset.singleton_injective]
      have hcardB : F_B.card = B.faceCount 0 := by
        rw [PreAbstractSimplicialComplex.faceCount_def]
        have heq : {σ : Finset (Fin n) | σ ∈ B ∧ σ.card = 1} =
            ((F_B.image fun v ↦ ({v} : Finset (Fin n))) : Set (Finset (Fin n))) := by
          ext σ
          simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, F_B,
            Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun ⟨hB, hc⟩ ↦ ?_, fun ⟨v, hv, h⟩ ↦ h ▸ ⟨hv, Finset.card_singleton v⟩⟩
          obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc
          exact ⟨v, hB, rfl⟩
        rw [heq, Set.ncard_coe_finset,
          Finset.card_image_of_injective _ Finset.singleton_injective]
      let toSub : Finset (Fin n) → SubcomplexSpace 0 n := fun S ↦
        ⟨{ faces := {σ | ∃ v ∈ S, σ = {v}}
           isRelLowerSet_faces := by
             rintro σ ⟨v, hv, rfl⟩
             refine ⟨Finset.singleton_nonempty v, fun {τ} hτσ hτ ↦ ?_⟩
             cases Finset.subset_singleton_iff.mp hτσ with
             | inl h => exact absurd h hτ.ne_empty
             | inr h => exact ⟨v, hv, h⟩ },
         by
           rintro σ ⟨v, _, rfl⟩
           exact mem_ambientSkeleton.mpr ⟨Finset.singleton_nonempty v, by simp⟩⟩
      let S_dom := Finset.univ.filter fun Y : SubcomplexSpace 0 n ↦ A ≤ Y.1 ∧ Y.1 ≤ B
      have hind_eq : ∀ Y : SubcomplexSpace 0 n,
          Set.indicator {Y : SubcomplexSpace 0 n | A ≤ Y.1 ∧ Y.1 ≤ B}
            (fun Y ↦ probWeight 0 n p Y.1) Y =
            if A ≤ Y.1 ∧ Y.1 ≤ B then probWeight 0 n p Y.1 else 0 := by
        intro Y; by_cases hY : A ≤ Y.1 ∧ Y.1 ≤ B <;> simp [hY]
      simp_rw [hind_eq]
      rw [← Finset.sum_filter]
      have hbij : ∀ S ∈ finsetInterval F_A F_B, toSub S ∈ S_dom := by
        intro S hS
        rw [mem_finsetInterval] at hS
        simp only [S_dom, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun σ hσA ↦ ?_, fun σ hσS ↦ ?_⟩
        · have hc : σ.card ≤ 1 := (mem_ambientSkeleton.mp (hB (hAB hσA))).2
          have hpos : 1 ≤ σ.card := Finset.card_pos.mpr (A.isRelLowerSet_faces hσA).1
          obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (Nat.le_antisymm hc hpos)
          refine ⟨v, hS.1 ?_, rfl⟩
          simp only [F_A, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hσA
        · obtain ⟨v, hvS, rfl⟩ := hσS
          have hvB := hS.2 hvS
          simp only [F_B, Finset.mem_filter, Finset.mem_univ, true_and] at hvB
          exact hvB
      have hinj : ∀ S₁ ∈ finsetInterval F_A F_B, ∀ S₂ ∈ finsetInterval F_A F_B,
          toSub S₁ = toSub S₂ → S₁ = S₂ := by
        intro S₁ _ S₂ _ hEq
        ext v
        have hmem := SetLike.ext_iff.mp (congrArg Subtype.val hEq) {v}
        simp only [toSub] at hmem
        constructor
        · intro hv1
          obtain ⟨w, hw2, hvw⟩ := hmem.mp ⟨v, hv1, rfl⟩
          exact (Finset.singleton_injective hvw) ▸ hw2
        · intro hv2
          obtain ⟨w, hw1, hvw⟩ := hmem.mpr ⟨v, hv2, rfl⟩
          exact (Finset.singleton_injective hvw) ▸ hw1
      have hsurj : ∀ Y ∈ S_dom,
          ∃ S, ∃ (_ : S ∈ finsetInterval F_A F_B), toSub S = Y := by
        intro Y hY
        simp only [S_dom, Finset.mem_filter, Finset.mem_univ, true_and] at hY
        let S : Finset (Fin n) := Finset.univ.filter fun v ↦ ({v} : Finset (Fin n)) ∈ Y.1
        refine ⟨S, mem_finsetInterval.mpr ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩, ?_⟩
        · simp only [F_A, S, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          exact hY.1 hv
        · simp only [F_B, S, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          exact hY.2 hv
        · apply Subtype.ext
          apply SetLike.ext
          intro σ
          simp only [toSub, S, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun ⟨v, hv, h⟩ ↦ h ▸ hv, fun hσ ↦ ?_⟩
          have hc : σ.card ≤ 1 := (mem_ambientSkeleton.mp (Y.2 hσ)).2
          have hpos : 1 ≤ σ.card := Finset.card_pos.mpr (Y.1.isRelLowerSet_faces hσ).1
          obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (Nat.le_antisymm hc hpos)
          exact ⟨v, hσ, rfl⟩
      rw [← Finset.sum_bij (fun S _ ↦ toSub S) hbij hinj hsurj (fun _ _ ↦ rfl)]
      have hterm : ∀ S ∈ finsetInterval F_A F_B,
          probWeight 0 n p (toSub S).1 = p 0 ^ S.card * (1 - p 0) ^ (n - S.card) := by
        intro S _
        have hf0 : (toSub S).1.faceCount 0 = S.card := by
          rw [PreAbstractSimplicialComplex.faceCount_def]
          have heq : {σ : Finset (Fin n) | σ ∈ (toSub S).1 ∧ σ.card = 1} =
              ((S.image fun v ↦ ({v} : Finset (Fin n))) : Set (Finset (Fin n))) := by
            ext σ
            simp only [toSub, SetLike.mem_coe, Set.mem_ofPred_eq, Finset.mem_image]
            exact ⟨fun ⟨⟨v, hv, h⟩, _⟩ ↦ ⟨v, hv, h.symm⟩,
              fun ⟨v, hv, h⟩ ↦ ⟨⟨v, hv, h.symm⟩, h ▸ Finset.card_singleton v⟩⟩
          rw [heq, Set.ncard_coe_finset,
            Finset.card_image_of_injective _ Finset.singleton_injective]
        have he0 : externalFaceCount (toSub S).1 0 = n - S.card := by
          have h := externalFaceCount_zero_add_faceCount_zero (toSub S).1
          omega
        rw [probWeight_def, Fin.prod_univ_one, Fin.prod_univ_one]
        simp only [Fin.val_zero, hf0, he0]
      have hFB_le : F_B.card ≤ n := by
        have h := externalFaceCount_zero_add_faceCount_zero B
        omega
      rw [Finset.sum_congr rfl hterm, sum_pow_binomial_interval hFAB n hFB_le (p 0)]
      have heB0 : externalFaceCount B 0 = n - F_B.card := by
        have h := externalFaceCount_zero_add_faceCount_zero B
        omega
      rw [Fin.prod_univ_one, Fin.prod_univ_one]
      simp only [Fin.val_zero, hcardA, heB0]
  | r + 1, n, p, A, B, hAB, hB, hExtB => by
      classical
      let p' : Fin (r + 1) → ℝ := fun i ↦ p i.castSucc
      let A' : PreAbstractSimplicialComplex (Fin n) := A.skeleton r
      let B' : PreAbstractSimplicialComplex (Fin n) := B.skeleton r
      have hA'B' : A' ≤ B' := PreAbstractSimplicialComplex.skeleton_mono hAB le_rfl
      have hB' : B' ≤ ambientSkeleton r n := fun σ hσ ↦ by
        obtain ⟨hσB, hc⟩ := PreAbstractSimplicialComplex.mem_skeleton.mp hσ
        exact mem_ambientSkeleton.mpr ⟨(B.isRelLowerSet_faces hσB).1, hc⟩
      have hExtB' : ∀ σ : Finset (Fin n), IsExternalFace B' σ → σ.card ≤ r + 1 →
          ∀ τ : Finset (Fin n), τ ⊂ σ → τ.Nonempty → τ ∈ A' := by
        intro σ hExt hc τ hτσ hτ
        have hσnotB : σ ∉ B := fun hσB ↦
          hExt.2.1 (PreAbstractSimplicialComplex.mem_skeleton.mpr ⟨hσB, hc⟩)
        have hExt_in_B : IsExternalFace B σ := ⟨hExt.1, hσnotB, fun ρ hρσ hρ ↦
          (PreAbstractSimplicialComplex.mem_skeleton.mp (hExt.2.2 ρ hρσ hρ)).1⟩
        have hτA : τ ∈ A := hExtB σ hExt_in_B (by omega) τ hτσ hτ
        have hτc : τ.card < σ.card := Finset.card_lt_card hτσ
        exact PreAbstractSimplicialComplex.mem_skeleton.mpr ⟨hτA, by omega⟩
      let F_A : Finset (Finset (Fin n)) := Finset.univ.filter fun σ ↦ σ ∈ A ∧ σ.card = r + 2
      have hFA_card : F_A.card = A.faceCount (r + 1) := by
        rw [PreAbstractSimplicialComplex.faceCount_def]
        have heq : {σ : Finset (Fin n) | σ ∈ A ∧ σ.card = r + 2} =
            (F_A : Set (Finset (Fin n))) := by
          ext σ; simp [F_A]
        rw [heq, Set.ncard_coe_finset]
      let G_B : SubcomplexSpace r n → Finset (Finset (Fin n)) := fun Y₀ ↦
        Finset.univ.filter fun σ ↦
          σ ∈ B ∧ σ.card = r + 2 ∧ ∀ τ : Finset (Fin n), τ ⊂ σ → τ.Nonempty → τ ∈ Y₀.1
      have hGB_card : ∀ Y₀ : SubcomplexSpace r n, A' ≤ Y₀.1 → Y₀.1 ≤ B' →
          boundaryInCount Y₀.1 (r + 1) - (G_B Y₀).card = externalFaceCount B (r + 1) := by
        intro Y₀ hAY₀ hY₀B'
        let AllG : Finset (Finset (Fin n)) := Finset.univ.filter fun σ ↦
          σ.Nonempty ∧ σ.card = r + 2 ∧ ∀ τ : Finset (Fin n), τ ⊂ σ → τ.Nonempty → τ ∈ Y₀.1
        let ExtB : Finset (Finset (Fin n)) := Finset.univ.filter fun σ ↦
          IsExternalFace B σ ∧ σ.card = r + 2
        have hAllG_card : boundaryInCount Y₀.1 (r + 1) = AllG.card := by
          rw [boundaryInCount_def]
          have heq : {σ : Finset (Fin n) | σ.Nonempty ∧ σ.card = r + 2 ∧
              ∀ τ : Finset (Fin n), τ ⊂ σ → τ.Nonempty → τ ∈ Y₀.1} =
              (AllG : Set (Finset (Fin n))) := by
            ext σ; simp [AllG]
          rw [heq, Set.ncard_coe_finset]
        have hExtB_card : externalFaceCount B (r + 1) = ExtB.card := by
          rw [externalFaceCount_def]
          have heq : {σ : Finset (Fin n) | IsExternalFace B σ ∧ σ.card = r + 2} =
              (ExtB : Set (Finset (Fin n))) := by
            ext σ; simp [ExtB]
          rw [heq, Set.ncard_coe_finset]
        have hunion : AllG = G_B Y₀ ∪ ExtB := by
          ext σ
          simp only [AllG, G_B, ExtB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and, isExternalFace_iff]
          constructor
          · rintro ⟨hne, hc, hbdry⟩
            by_cases hσB : σ ∈ B
            · exact Or.inl ⟨hσB, hc, hbdry⟩
            · exact Or.inr ⟨⟨hne, hσB, fun τ hτσ hτ ↦
                PreAbstractSimplicialComplex.skeleton_le B r (hY₀B' (hbdry τ hτσ hτ))⟩, hc⟩
          · rintro (⟨hσB, hc, hbdry⟩ | ⟨⟨hne, hnotB, hbdryB⟩, hc⟩)
            · exact ⟨(B.isRelLowerSet_faces hσB).1, hc, hbdry⟩
            · refine ⟨hne, hc, fun τ hτσ hτ ↦ hAY₀ ?_⟩
              have hτc := Finset.card_lt_card hτσ
              exact PreAbstractSimplicialComplex.mem_skeleton.mpr
                ⟨hExtB σ ⟨hne, hnotB, hbdryB⟩ (by omega) τ hτσ hτ, by omega⟩
        have hdisj : Disjoint (G_B Y₀) ExtB :=
          Finset.disjoint_filter.mpr fun σ _ h1 h2 ↦ h2.1.2.1 h1.1
        rw [hAllG_card, hExtB_card, hunion, Finset.card_union_of_disjoint hdisj,
          Nat.add_sub_cancel_left]
      let Dom₀ := Finset.univ.filter fun Y₀ : SubcomplexSpace r n ↦ A' ≤ Y₀.1 ∧ Y₀.1 ≤ B'
      let Dom₁ := Finset.univ.filter fun Y : SubcomplexSpace (r + 1) n ↦ A ≤ Y.1 ∧ Y.1 ≤ B
      let proj : SubcomplexSpace (r + 1) n → SubcomplexSpace r n := fun Y ↦
        ⟨Y.1.skeleton r, fun σ hσ ↦ by
          obtain ⟨hσY, hc⟩ := PreAbstractSimplicialComplex.mem_skeleton.mp hσ
          exact mem_ambientSkeleton.mpr ⟨(Y.1.isRelLowerSet_faces hσY).1, hc⟩⟩
      have hproj_mem : ∀ Y ∈ Dom₁, proj Y ∈ Dom₀ := by
        intro Y hY
        simp only [Dom₁, Dom₀, Finset.mem_filter, Finset.mem_univ, true_and] at hY ⊢
        exact ⟨PreAbstractSimplicialComplex.skeleton_mono hY.1 le_rfl,
          PreAbstractSimplicialComplex.skeleton_mono hY.2 le_rfl⟩
      have hind1 : ∀ Y : SubcomplexSpace (r + 1) n,
          Set.indicator {Y : SubcomplexSpace (r + 1) n | A ≤ Y.1 ∧ Y.1 ≤ B}
            (fun Y ↦ probWeight (r + 1) n p Y.1) Y =
            if A ≤ Y.1 ∧ Y.1 ≤ B then probWeight (r + 1) n p Y.1 else 0 := by
        intro Y; by_cases hY : A ≤ Y.1 ∧ Y.1 ≤ B <;> simp [hY]
      simp_rw [hind1]
      rw [← Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to hproj_mem]
      have hfiber : ∀ Y₀ ∈ Dom₀,
          (∑ Y ∈ Dom₁ with proj Y = Y₀, probWeight (r + 1) n p Y.1) =
            probWeight r n p' Y₀.1 *
              (p (Fin.last (r + 1)) ^ A.faceCount (r + 1) *
                (1 - p (Fin.last (r + 1))) ^ externalFaceCount B (r + 1)) := by
        intro Y₀ hY₀
        simp only [Dom₀, Finset.mem_filter, Finset.mem_univ, true_and] at hY₀
        have hFAGB : F_A ⊆ G_B Y₀ := by
          intro σ hσ
          simp only [F_A, G_B, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
          refine ⟨hAB hσ.1, hσ.2, fun τ hτσ hτ ↦ hY₀.1 ?_⟩
          have hτc := Finset.card_lt_card hτσ
          exact PreAbstractSimplicialComplex.mem_skeleton.mpr
            ⟨boundary_mem_of_mem hσ.1 hτσ hτ, by omega⟩
        let lift : (F : Finset (Finset (Fin n))) → F ⊆ G_B Y₀ → SubcomplexSpace (r + 1) n :=
          fun F hFsub ↦
            ⟨{ faces := Y₀.1.faces ∪ (F : Set (Finset (Fin n)))
               isRelLowerSet_faces := by
                 rintro σ (hσY | hσF)
                 · exact ⟨(Y₀.1.isRelLowerSet_faces hσY).1,
                     fun {τ} hτσ hτ ↦ Or.inl ((Y₀.1.isRelLowerSet_faces hσY).2 hτσ hτ)⟩
                 · have hmemGB : σ ∈ G_B Y₀ := hFsub hσF
                   simp only [G_B, Finset.mem_filter, Finset.mem_univ, true_and] at hmemGB
                   refine ⟨(B.isRelLowerSet_faces hmemGB.1).1, fun {τ} hτσ hτ ↦ ?_⟩
                   by_cases heq : τ = σ
                   · exact Or.inr (heq ▸ hσF)
                   · exact Or.inl (hmemGB.2.2 τ (Finset.ssubset_iff_subset_ne.mpr ⟨hτσ, heq⟩) hτ) },
             by
               rintro σ (hσY | hσF)
               · obtain ⟨hne, hc⟩ := mem_ambientSkeleton.mp (Y₀.2 hσY)
                 exact mem_ambientSkeleton.mpr ⟨hne, by omega⟩
               · have hmemGB : σ ∈ G_B Y₀ := hFsub hσF
                 simp only [G_B, Finset.mem_filter, Finset.mem_univ, true_and] at hmemGB
                 exact mem_ambientSkeleton.mpr ⟨(B.isRelLowerSet_faces hmemGB.1).1, by omega⟩⟩
        let Fib := Dom₁.filter fun Y ↦ proj Y = Y₀
        have hbij_F : ∀ F (hF : F ∈ finsetInterval F_A (G_B Y₀)),
            lift F (mem_finsetInterval.mp hF).2 ∈ Fib := by
          intro F hF
          have hF2 := (mem_finsetInterval.mp hF).2
          have hskel : proj (lift F hF2) = Y₀ := by
            apply Subtype.ext; apply SetLike.ext; intro σ
            simp only [proj, lift, PreAbstractSimplicialComplex.mem_skeleton]
            change (σ ∈ Y₀.1 ∨ σ ∈ F) ∧ σ.card ≤ r + 1 ↔ σ ∈ Y₀.1
            refine ⟨fun ⟨h, hc⟩ ↦ h.elim id fun hFσ ↦ ?_,
              fun h ↦ ⟨Or.inl h, (mem_ambientSkeleton.mp (Y₀.2 h)).2⟩⟩
            have hGBσ := hF2 hFσ
            simp only [G_B, Finset.mem_filter, Finset.mem_univ, true_and] at hGBσ
            omega
          simp only [Fib, Dom₁, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨⟨fun σ hσA ↦ ?_, fun σ hσL ↦ ?_⟩, hskel⟩
          · have hcA := (mem_ambientSkeleton.mp (hB (hAB hσA))).2
            by_cases hc : σ.card ≤ r + 1
            · exact Or.inl (hY₀.1 (PreAbstractSimplicialComplex.mem_skeleton.mpr ⟨hσA, hc⟩))
            · exact Or.inr ((mem_finsetInterval.mp hF).1 (by
                simp only [F_A, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨hσA, by omega⟩))
          · rcases hσL with hσY | hσF
            · exact PreAbstractSimplicialComplex.skeleton_le B r (hY₀.2 hσY)
            · have hGBσ := hF2 hσF
              simp only [G_B, Finset.mem_filter, Finset.mem_univ, true_and] at hGBσ
              exact hGBσ.1
        have hinj_F : ∀ F₁ (hF₁ : F₁ ∈ finsetInterval F_A (G_B Y₀)),
            ∀ F₂ (hF₂ : F₂ ∈ finsetInterval F_A (G_B Y₀)),
              lift F₁ (mem_finsetInterval.mp hF₁).2 = lift F₂ (mem_finsetInterval.mp hF₂).2 →
                F₁ = F₂ := by
          intro F₁ hF₁ F₂ hF₂ hEq
          have hF₁2 := (mem_finsetInterval.mp hF₁).2
          have hF₂2 := (mem_finsetInterval.mp hF₂).2
          ext σ
          have hmem := SetLike.ext_iff.mp (congrArg Subtype.val hEq) σ
          change σ ∈ Y₀.1 ∨ σ ∈ F₁ ↔ σ ∈ Y₀.1 ∨ σ ∈ F₂ at hmem
          refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
          · rcases hmem.mp (Or.inr h1) with hY | h2
            · have hc1 := (mem_ambientSkeleton.mp (Y₀.2 hY)).2
              have hGB1 := hF₁2 h1
              simp only [G_B, Finset.mem_filter, Finset.mem_univ, true_and] at hGB1
              omega
            · exact h2
          · rcases hmem.mpr (Or.inr h2) with hY | h1
            · have hc2 := (mem_ambientSkeleton.mp (Y₀.2 hY)).2
              have hGB2 := hF₂2 h2
              simp only [G_B, Finset.mem_filter, Finset.mem_univ, true_and] at hGB2
              omega
            · exact h1
        have hsurj_F : ∀ Y ∈ Fib,
            ∃ F, ∃ (hF : F ∈ finsetInterval F_A (G_B Y₀)),
              lift F (mem_finsetInterval.mp hF).2 = Y := by
          intro Y hY
          simp only [Fib, Dom₁, Finset.mem_filter, Finset.mem_univ, true_and] at hY
          let F : Finset (Finset (Fin n)) := Finset.univ.filter fun σ ↦ σ ∈ Y.1 ∧ σ.card = r + 2
          have hFmem : F ∈ finsetInterval F_A (G_B Y₀) := by
            rw [mem_finsetInterval]
            refine ⟨fun σ hσ ↦ ?_, fun σ hσ ↦ ?_⟩
            · simp only [F_A, F, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
              exact ⟨hY.1.1 hσ.1, hσ.2⟩
            · simp only [F, G_B, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
              refine ⟨hY.1.2 hσ.1, hσ.2, fun τ hτσ hτ ↦ ?_⟩
              rw [← hY.2]
              have hτc := Finset.card_lt_card hτσ
              exact PreAbstractSimplicialComplex.mem_skeleton.mpr
                ⟨boundary_mem_of_mem hσ.1 hτσ hτ, by omega⟩
          refine ⟨F, hFmem, ?_⟩
          apply Subtype.ext; apply SetLike.ext; intro σ
          change σ ∈ Y₀.1 ∨ σ ∈ F ↔ σ ∈ Y.1
          simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun h ↦ h.elim (fun hY₀σ ↦ ?_) (fun hFσ ↦ hFσ.1), fun hYσ ↦ ?_⟩
          · rw [← hY.2] at hY₀σ
            exact PreAbstractSimplicialComplex.skeleton_le Y.1 r hY₀σ
          · have hc := (mem_ambientSkeleton.mp (Y.2 hYσ)).2
            by_cases hc' : σ.card ≤ r + 1
            · left; rw [← hY.2]
              exact PreAbstractSimplicialComplex.mem_skeleton.mpr ⟨hYσ, hc'⟩
            · right; exact ⟨hYσ, by omega⟩
        let liftTotal : Finset (Finset (Fin n)) → SubcomplexSpace (r + 1) n := fun F ↦
          if h : F ⊆ G_B Y₀ then lift F h else ⟨⊥, bot_le⟩
        have hliftTotal_eq : ∀ F (hF : F ∈ finsetInterval F_A (G_B Y₀)),
            liftTotal F = lift F (mem_finsetInterval.mp hF).2 := fun F hF ↦
          dite_eq_left (mem_finsetInterval.mp hF).2
        rw [← Finset.sum_bij (fun F _ ↦ liftTotal F)
          (fun F hF ↦ by rw [hliftTotal_eq F hF]; exact hbij_F F hF)
          (fun F₁ hF₁ F₂ hF₂ hEq ↦ by
            rw [hliftTotal_eq F₁ hF₁, hliftTotal_eq F₂ hF₂] at hEq
            exact hinj_F F₁ hF₁ F₂ hF₂ hEq)
          (fun Y hY ↦ by
            obtain ⟨F, hF, hEq⟩ := hsurj_F Y hY
            exact ⟨F, hF, by rw [hliftTotal_eq F hF]; exact hEq⟩)
          (fun _ _ ↦ rfl)]
        have hterm_F : ∀ F (hF : F ∈ finsetInterval F_A (G_B Y₀)),
            probWeight (r + 1) n p (liftTotal F).1 =
              probWeight r n p' Y₀.1 *
                (p (Fin.last (r + 1)) ^ F.card *
                  (1 - p (Fin.last (r + 1))) ^ (boundaryInCount Y₀.1 (r + 1) - F.card)) := by
          intro F hF
          rw [hliftTotal_eq F hF]
          have hF2 := (mem_finsetInterval.mp hF).2
          have hlift_mem := hbij_F F hF
          simp only [Fib, Finset.mem_filter] at hlift_mem
          have hskel_eq : (lift F hF2).1.skeleton r = Y₀.1 := congrArg Subtype.val hlift_mem.2
          have hf_r1 : (lift F hF2).1.faceCount (r + 1) = F.card := by
            rw [PreAbstractSimplicialComplex.faceCount_def]
            have heq : {σ : Finset (Fin n) | σ ∈ (lift F hF2).1 ∧ σ.card = r + 2} =
                (F : Set (Finset (Fin n))) := by
              ext σ
              change (σ ∈ Y₀.1 ∨ σ ∈ F) ∧ σ.card = r + 2 ↔ σ ∈ F
              refine ⟨fun ⟨h, hc⟩ ↦ h.elim (fun hY₀σ ↦ ?_) id, fun hFσ ↦ ⟨Or.inr hFσ, ?_⟩⟩
              · have := (mem_ambientSkeleton.mp (Y₀.2 hY₀σ)).2; omega
              · have hGBσ := hF2 hFσ
                simp only [G_B, Finset.mem_filter, Finset.mem_univ, true_and] at hGBσ
                exact hGBσ.2.1
            rw [heq, Set.ncard_coe_finset]
          have he_r1 : externalFaceCount (lift F hF2).1 (r + 1) =
              boundaryInCount Y₀.1 (r + 1) - F.card := by
            have h := boundaryInCount_eq_faceCount_add_externalFaceCount (lift F hF2).1 (r + 1)
            have hg_eq : boundaryInCount (lift F hF2).1 (r + 1) = boundaryInCount Y₀.1 (r + 1) := by
              rw [boundaryInCount_def, boundaryInCount_def]
              congr 1; ext σ
              simp only [Set.mem_ofPred_eq]
              refine and_congr_right fun _ ↦ and_congr_right fun hc ↦
                forall₂_congr fun τ hτσ ↦ forall_congr' fun hτ ↦ ?_
              have hτc := Finset.card_lt_card hτσ
              rw [← hskel_eq, PreAbstractSimplicialComplex.mem_skeleton]
              exact ⟨fun h ↦ ⟨h, by omega⟩, And.left⟩
            omega
          rw [probWeight_succ_eq, hskel_eq, hf_r1, he_r1]
        have hGB_le : (G_B Y₀).card ≤ boundaryInCount Y₀.1 (r + 1) := by
          rw [boundaryInCount_def]
          have hsub : (G_B Y₀ : Set (Finset (Fin n))) ⊆
              {σ : Finset (Fin n) | σ.Nonempty ∧ σ.card = r + 2 ∧
                ∀ τ : Finset (Fin n), τ ⊂ σ → τ.Nonempty → τ ∈ Y₀.1} := by
            intro σ hσ
            simp only [G_B, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
            exact ⟨(B.isRelLowerSet_faces hσ.1).1, hσ.2.1, hσ.2.2⟩
          have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
          rwa [Set.ncard_coe_finset] at hle
        rw [Finset.sum_congr rfl hterm_F, ← Finset.mul_sum,
          sum_pow_binomial_interval hFAGB _ hGB_le, hFA_card, hGB_card Y₀ hY₀.1 hY₀.2]
      have hIH := sum_probWeight_Icc (p := p') hA'B' hB' hExtB'
      have hind0 : ∀ Y : SubcomplexSpace r n,
          Set.indicator {Y : SubcomplexSpace r n | A' ≤ Y.1 ∧ Y.1 ≤ B'}
            (fun Y ↦ probWeight r n p' Y.1) Y =
            if A' ≤ Y.1 ∧ Y.1 ≤ B' then probWeight r n p' Y.1 else 0 := by
        intro Y; by_cases hY : A' ≤ Y.1 ∧ Y.1 ≤ B' <;> simp [hY]
      simp_rw [hind0] at hIH
      rw [← Finset.sum_filter] at hIH
      have hfA_prod : ∏ i : Fin (r + 1), p i.castSucc ^ A'.faceCount i =
          ∏ i : Fin (r + 1), p i.castSucc ^ A.faceCount i :=
        Finset.prod_congr rfl fun i _ ↦ by
          rw [faceCount_skeleton_of_le A (Nat.le_of_lt_succ i.2)]
      have heB_prod : ∏ i : Fin (r + 1), (1 - p i.castSucc) ^ externalFaceCount B' i =
          ∏ i : Fin (r + 1), (1 - p i.castSucc) ^ externalFaceCount B i :=
        Finset.prod_congr rfl fun i _ ↦ by
          rw [externalFaceCount_skeleton_of_le B (Nat.le_of_lt_succ i.2)]
      dsimp only [p'] at hIH
      rw [hfA_prod, heB_prod] at hIH
      rw [Finset.sum_congr rfl hfiber, ← Finset.sum_mul, hIH,
        Fin.prod_univ_castSucc (n := r + 1), Fin.prod_univ_castSucc (n := r + 1)]
      simp only [Fin.val_castSucc, Fin.val_last]
      ring

/-- **Corollary 2.3 (Eq. (2))**: The weights `\mathbb{P}_r(Y)` sum to `1`
over all subcomplexes `Y \subset \Delta_n^{(r)}`. -/
theorem sum_probWeight_eq_one (r n : ℕ) (p : Fin (r + 1) → ℝ) :
    (∑ Y : SubcomplexSpace r n, probWeight r n p Y.1) = 1 := by
  have h := sum_probWeight_Icc (r := r) (n := n) (p := p)
    (A := ⊥) (B := ambientSkeleton r n) bot_le le_rfl
    (fun σ hExt hc _ _ _ ↦ absurd (mem_ambientSkeleton.mpr ⟨hExt.1, hc⟩) hExt.2.1)
  have hcongr : (∑ Y : SubcomplexSpace r n,
      Set.indicator {Y : SubcomplexSpace r n |
        (⊥ : PreAbstractSimplicialComplex (Fin n)) ≤ Y.1 ∧ Y.1 ≤ ambientSkeleton r n}
        (fun Y ↦ probWeight r n p Y.1) Y) =
      ∑ Y : SubcomplexSpace r n, probWeight r n p Y.1 := by
    refine Finset.sum_congr rfl fun Y _ ↦ ?_
    exact Set.indicator_of_mem (show Y ∈ {Y : SubcomplexSpace r n |
      (⊥ : PreAbstractSimplicialComplex (Fin n)) ≤ Y.1 ∧ Y.1 ≤ ambientSkeleton r n} from
        ⟨bot_le, Y.2⟩) _
  rw [← hcongr, h, ambientSkeleton_def]
  have hf_bot : ∏ i : Fin (r + 1), p i ^ (⊥ : PreAbstractSimplicialComplex (Fin n)).faceCount i =
      1 := Finset.prod_eq_one fun i _ ↦ by simp [PreAbstractSimplicialComplex.faceCount_bot]
  have he_top : ∏ i : Fin (r + 1),
      (1 - p i) ^ externalFaceCount ((⊤ : PreAbstractSimplicialComplex (Fin n)).skeleton r) i =
      1 := Finset.prod_eq_one fun i _ ↦ by
    simp [externalFaceCount_top_skeleton (Nat.le_of_lt_succ i.2)]
  rw [hf_bot, he_top, mul_one]

/-- Probability of an event `E` on `Y_r(n; \mathbf{p})`. -/
noncomputable def probEvent (r n : ℕ) (p : Fin (r + 1) → ℝ)
    (E : PreAbstractSimplicialComplex (Fin n) → Prop) : ℝ :=
  ∑ Y : SubcomplexSpace r n,
    Set.indicator {Y : SubcomplexSpace r n | E Y.1} (fun Y ↦ probWeight r n p Y.1) Y

/-- Definitional equation for `probEvent`. -/
theorem probEvent_def (r n : ℕ) (p : Fin (r + 1) → ℝ)
    (E : PreAbstractSimplicialComplex (Fin n) → Prop) :
    probEvent r n p E =
      ∑ Y : SubcomplexSpace r n,
        Set.indicator {Y : SubcomplexSpace r n | E Y.1} (fun Y ↦ probWeight r n p Y.1) Y :=
  rfl

/-- `probEvent` equals `sum_probWeight_Icc` on intervals `[A, B]` satisfying Lemma 2.2. -/
theorem probEvent_Icc_eq {r n : ℕ} {p : Fin (r + 1) → ℝ}
    {A B : PreAbstractSimplicialComplex (Fin n)}
    (hAB : A ≤ B) (hB : B ≤ ambientSkeleton r n)
    (hExt : ∀ σ : Finset (Fin n), IsExternalFace B σ → σ.card ≤ r + 1 →
      ∀ τ : Finset (Fin n), τ ⊂ σ → τ.Nonempty → τ ∈ A) :
    probEvent r n p (fun Y ↦ A ≤ Y ∧ Y ≤ B) =
      (∏ i : Fin (r + 1), p i ^ A.faceCount i) *
        (∏ i : Fin (r + 1), (1 - p i) ^ externalFaceCount B i) :=
  sum_probWeight_Icc hAB hB hExt

/-- Nonnegativity of `probEvent`. -/
theorem probEvent_nonneg {r n : ℕ} {p : Fin (r + 1) → ℝ} (hp : IsProbParam r p)
    (E : PreAbstractSimplicialComplex (Fin n) → Prop) : 0 ≤ probEvent r n p E := by
  rw [probEvent_def]
  exact Finset.sum_nonneg fun Y _ ↦ Set.indicator_nonneg (fun _ _ ↦ probWeight_nonneg hp Y.1) Y

/-- Upper bound `probEvent ≤ 1`. -/
theorem probEvent_le_one {r n : ℕ} {p : Fin (r + 1) → ℝ} (hp : IsProbParam r p)
    (E : PreAbstractSimplicialComplex (Fin n) → Prop) : probEvent r n p E ≤ 1 := by
  rw [probEvent_def, ← sum_probWeight_eq_one r n p]
  refine Finset.sum_le_sum fun Y _ ↦ ?_
  by_cases hE : E Y.1
  · simp [hE]
  · simp [hE, probWeight_nonneg hp Y.1]

/-- Monotonicity of `probEvent` under event implication. -/
theorem probEvent_mono {r n : ℕ} {p : Fin (r + 1) → ℝ} (hp : IsProbParam r p)
    {E₁ E₂ : PreAbstractSimplicialComplex (Fin n) → Prop}
    (himp : ∀ Y : PreAbstractSimplicialComplex (Fin n),
      Y ≤ ambientSkeleton r n → E₁ Y → E₂ Y) :
    probEvent r n p E₁ ≤ probEvent r n p E₂ := by
  rw [probEvent_def, probEvent_def]
  refine Finset.sum_le_sum fun Y _ ↦ ?_
  by_cases h1 : E₁ Y.1
  · have h2 : E₂ Y.1 := himp Y.1 Y.2 h1
    simp [h1, h2]
  · by_cases h2 : E₂ Y.1
    · simp [h1, h2, probWeight_nonneg hp Y.1]
    · simp [h1, h2]

/-- Complement rule `probEvent (¬ E) = 1 - probEvent E`. -/
theorem probEvent_not (r n : ℕ) (p : Fin (r + 1) → ℝ)
    (E : PreAbstractSimplicialComplex (Fin n) → Prop) :
    probEvent r n p (fun Y ↦ ¬ E Y) = 1 - probEvent r n p E := by
  rw [probEvent_def, probEvent_def, ← sum_probWeight_eq_one r n p]
  have hsum : ∀ Y : SubcomplexSpace r n,
      Set.indicator {Y : SubcomplexSpace r n | E Y.1} (fun Y ↦ probWeight r n p Y.1) Y +
        Set.indicator {Y : SubcomplexSpace r n | ¬ E Y.1} (fun Y ↦ probWeight r n p Y.1) Y =
        probWeight r n p Y.1 := by
    intro Y
    by_cases hE : E Y.1 <;> simp [hE]
  have htot := Finset.sum_congr rfl (fun Y (_ : Y ∈ Finset.univ) ↦ hsum Y)
  rw [Finset.sum_add_distrib] at htot
  linarith

/-- Union bound `probEvent (E₁ ∨ E₂) ≤ probEvent E₁ + probEvent E₂`. -/
theorem probEvent_or_le {r n : ℕ} {p : Fin (r + 1) → ℝ} (hp : IsProbParam r p)
    (E₁ E₂ : PreAbstractSimplicialComplex (Fin n) → Prop) :
    probEvent r n p (fun Y ↦ E₁ Y ∨ E₂ Y) ≤ probEvent r n p E₁ + probEvent r n p E₂ := by
  rw [probEvent_def, probEvent_def, probEvent_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun Y _ ↦ ?_
  by_cases h1 : E₁ Y.1 <;> by_cases h2 : E₂ Y.1 <;>
    simp [h1, h2, probWeight_nonneg hp Y.1]

/-- Finite union bound over an indexed family of events. -/
theorem probEvent_exists_le_sum {r n : ℕ} {p : Fin (r + 1) → ℝ} (hp : IsProbParam r p)
    {ι : Type*} (s : Finset ι) (E : ι → PreAbstractSimplicialComplex (Fin n) → Prop) :
    probEvent r n p (fun Y ↦ ∃ a ∈ s, E a Y) ≤ ∑ a ∈ s, probEvent r n p (E a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have h0 : probEvent r n p (fun _ ↦ False) = 0 := by
        simp [probEvent_def]
      simpa using h0.le
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have hmono : probEvent r n p (fun Y ↦ ∃ b ∈ insert a s, E b Y) ≤
          probEvent r n p (fun Y ↦ E a Y ∨ ∃ b ∈ s, E b Y) :=
        probEvent_mono hp fun Y _ h ↦ by
          rcases h with ⟨b, hb, hEY⟩
          rcases Finset.mem_insert.mp hb with rfl | hbs
          · exact Or.inl hEY
          · exact Or.inr ⟨b, hbs, hEY⟩
      exact hmono.trans ((probEvent_or_le hp _ _).trans (add_le_add_right ih _))

/-- The multi-parameter random simplicial complex `Y_r(n; \mathbf{p})` as a `PMF` on
`SubcomplexSpace r n`. -/
noncomputable def randomComplexPMF (r n : ℕ) (p : Fin (r + 1) → ℝ) (hp : IsProbParam r p) :
    PMF (SubcomplexSpace r n) :=
  PMF.ofFintype (fun Y ↦ ENNReal.ofReal (probWeight r n p Y.1)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun Y _ ↦ probWeight_nonneg hp Y.1),
      sum_probWeight_eq_one, ENNReal.ofReal_one])

/-- Definitional evaluation of `randomComplexPMF` at `Y`. -/
@[simp, grind =]
theorem randomComplexPMF_apply (r n : ℕ) (p : Fin (r + 1) → ℝ) (hp : IsProbParam r p)
    (Y : SubcomplexSpace r n) :
    randomComplexPMF r n p hp Y = ENNReal.ofReal (probWeight r n p Y.1) :=
  PMF.ofFintype_apply _ _

end ProbabilityModel

end Papers.arxiv_1412_5805
