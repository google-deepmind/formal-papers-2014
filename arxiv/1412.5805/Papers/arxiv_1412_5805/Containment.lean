module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Costa, M. Farber, "Random Simplicial
   Complexes", arXiv:1412.5805 (v2, 2015), https://arxiv.org/abs/1412.5805. Public domain
   dedication under CC Public Domain (https://creativecommons.org/licenses/publicdomain/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_1412_5805.BasicProperties

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Density Invariants, Extended Density Domains, and Non-Embeddability

Formalization of Section 3.1 and the non-embeddability half of Section 3.2 of A. Costa and
M. Farber, *Random Simplicial Complexes* (`arXiv:1412.5805v2`, 2015): multi-exponent parameters
`\mathbf{p} = n^{-\alpha}`, density invariants `\mu_i(S) = f_0(S) / f_i(S)`, simplicial
embeddability, the non-embeddability threshold (Lemma 3.1 / Lemma 3.3),
and the extended density domains `\mathcal{M}(S)` and
`\tilde{\mathcal{M}}(S) = \bigcap_{T \subset S} \mathcal{M}(T)`.

## Main declarations

- `Papers.«arxiv-1412.5805».expParam`: multi-exponent probability vector
  `p_i = n^{-\alpha_i}`.
- `Papers.«arxiv-1412.5805».densityInvariant`, `Papers.«arxiv-1412.5805».densityRatioTerm`:
  the density invariants `\mu_i(S) \in [0, \infty]` and normalized ratios `\alpha_i / \mu_i(S)`.
- `Papers.«arxiv-1412.5805».vertexSet`, `Papers.«arxiv-1412.5805».mapComplex`,
  `Papers.«arxiv-1412.5805».IsSimplicialEmbedding`, `Papers.«arxiv-1412.5805».IsEmbeddable`:
  simplicial embeddings and embeddability `S \hookrightarrow Y`.
- `Papers.«arxiv-1412.5805».tendsto_probEvent_isEmbeddable_zero`: Lemma 3.1,
  showing `\sum_{i=0}^r \alpha_i / \mu_i(S) > 1 \implies \mathbb{P}_r(S \hookrightarrow Y) \to 0`.
- `Papers.«arxiv-1412.5805».extendedDensityDomain`,
  `Papers.«arxiv-1412.5805».extendedHereditaryDomain`: the convex domains `\mathcal{M}(S)` and
  `\tilde{\mathcal{M}}(S) \subset \mathbb{R}^{r+1}` and their closures.
- `Papers.«arxiv-1412.5805».tendsto_probEvent_isEmbeddable_zero_of_notMem_closure`: Lemma 3.3.

## Source correspondence

- `multiparameter2a.tex` (Sections 3.1–3.2):
  - Eq. (13) & Lemma 3.1: `densityInvariant`, `densityRatioTerm`,
    `tendsto_probEvent_isEmbeddable_zero`.
  - Definition 3.2 & Lemma 3.3: `extendedDensityDomain`,
    `convex_extendedDensityDomain`, `closure_extendedDensityDomain`,
    `tendsto_probEvent_isEmbeddable_zero_of_notMem_closure`.
  - Hereditary domain `\tilde{\mathcal{M}}(S)`: `extendedHereditaryDomain`,
    `convex_extendedHereditaryDomain`, `closure_extendedHereditaryDomain`.
-/

open Filter
open Topology
open scoped BigOperators

namespace Papers.arxiv_1412_5805

@[expose] public section

/-! ### 1. Multi-exponent parameters `\mathbf{p} = n^{-\alpha}` and density invariants `\mu_i(S)` -/

section DensityInvariants

/-- Multi-exponent edge/face probability vector `p_i = n^{-\alpha_i}` for `i = 0, \dots, r`. -/
noncomputable def expParam (r n : ℕ) (α : Fin (r + 1) → ℝ) (i : Fin (r + 1)) : ℝ :=
  (n : ℝ) ^ (-α i)

/-- Definitional unfolding of `expParam`. -/
theorem expParam_def (r n : ℕ) (α : Fin (r + 1) → ℝ) (i : Fin (r + 1)) :
    expParam r n α i = (n : ℝ) ^ (-α i) := by
  unfold expParam
  rfl

/-- For `n \ge 1` and `\alpha_i \ge 0`, `p_i = n^{-\alpha_i} \in [0, 1]`. -/
theorem isProbParam_expParam {r n : ℕ} (hn : 1 ≤ n) {α : Fin (r + 1) → ℝ}
    (hα : ∀ i : Fin (r + 1), 0 ≤ α i) :
    IsProbParam r (expParam r n α) := by
  intro i
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  rw [expParam_def]
  exact ⟨Real.rpow_nonneg hn0.le _,
    Real.rpow_le_one_of_one_le_of_nonpos hn1 (neg_nonpos.mpr (hα i))⟩

/-- Density invariant `\mu_i(S) = f_0(S) / f_i(S) \in [0, \infty]` (Section 3.1).
When `f_i(S) = 0`, `\mu_i(S) = \infty` (`\top : EReal`). -/
noncomputable def densityInvariant {ι : Type*}
    (S : PreAbstractSimplicialComplex ι) (i : ℕ) : EReal :=
  if S.faceCount i = 0 then (⊤ : EReal)
  else ((S.faceCount 0 : ℝ) / (S.faceCount i : ℝ) : ℝ)

/-- Definitional unfolding of `densityInvariant`. -/
theorem densityInvariant_def {ι : Type*}
    (S : PreAbstractSimplicialComplex ι) (i : ℕ) :
    densityInvariant S i =
      if S.faceCount i = 0 then (⊤ : EReal)
      else ((S.faceCount 0 : ℝ) / (S.faceCount i : ℝ) : ℝ) := by
  unfold densityInvariant
  rfl

/-- For any nonempty finite complex (`f_0(S) > 0`), `\mu_0(S) = 1`. -/
@[simp]
theorem densityInvariant_zero {ι : Type*}
    {S : PreAbstractSimplicialComplex ι} (h0 : 0 < S.faceCount 0) :
    densityInvariant S 0 = (1 : ℝ) := by
  rw [densityInvariant_def, ite_eq_right h0.ne']
  have hpos : (0 : ℝ) < (S.faceCount 0 : ℝ) := Nat.cast_pos.mpr h0
  rw [div_self hpos.ne']

/-- Normalized density ratio `\alpha_i / \mu_i(S) = \alpha_i \cdot f_i(S) / f_0(S)` (`0` when
`f_i(S) = 0`, i.e. `\mu_i(S) = \infty`). -/
noncomputable def densityRatioTerm {ι : Type*}
    (S : PreAbstractSimplicialComplex ι) (i : ℕ) (a : ℝ) : ℝ :=
  if S.faceCount i = 0 then 0
  else a * (S.faceCount i : ℝ) / (S.faceCount 0 : ℝ)

/-- Definitional unfolding of `densityRatioTerm`. -/
theorem densityRatioTerm_def {ι : Type*}
    (S : PreAbstractSimplicialComplex ι) (i : ℕ) (a : ℝ) :
    densityRatioTerm S i a =
      if S.faceCount i = 0 then 0
      else a * (S.faceCount i : ℝ) / (S.faceCount 0 : ℝ) := by
  unfold densityRatioTerm
  rfl

/-- `densityRatioTerm` at `0`. -/
@[simp]
theorem densityRatioTerm_zero {ι : Type*}
    (S : PreAbstractSimplicialComplex ι) (i : ℕ) :
    densityRatioTerm S i 0 = 0 := by
  simp [densityRatioTerm_def]

/-- Scalar linearity of `densityRatioTerm`. -/
theorem densityRatioTerm_mul {ι : Type*}
    (S : PreAbstractSimplicialComplex ι) (i : ℕ) (c a : ℝ) :
    densityRatioTerm S i (c * a) = c * densityRatioTerm S i a := by
  by_cases hi : S.faceCount i = 0
  · simp [densityRatioTerm_def, hi]
  · simp only [densityRatioTerm_def, ite_eq_right hi]
    ring

/-- Additivity of `densityRatioTerm`. -/
theorem densityRatioTerm_add {ι : Type*}
    (S : PreAbstractSimplicialComplex ι) (i : ℕ) (a b : ℝ) :
    densityRatioTerm S i (a + b) = densityRatioTerm S i a + densityRatioTerm S i b := by
  by_cases hi : S.faceCount i = 0
  · simp [densityRatioTerm_def, hi]
  · simp only [densityRatioTerm_def, ite_eq_right hi]
    ring

/-- Nonnegativity of `densityRatioTerm` when `a \ge 0`. -/
theorem densityRatioTerm_nonneg {ι : Type*}
    (S : PreAbstractSimplicialComplex ι) (i : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ densityRatioTerm S i a := by
  by_cases hi : S.faceCount i = 0
  · simp [densityRatioTerm_def, hi]
  · simp only [densityRatioTerm_def, ite_eq_right hi]
    positivity

/-- Identity `f_0(S) \cdot (\alpha_i / \mu_i(S)) = \alpha_i \cdot f_i(S)` when `f_0(S) > 0`. -/
theorem faceCount_zero_mul_densityRatioTerm {ι : Type*}
    {S : PreAbstractSimplicialComplex ι} (h0 : 0 < S.faceCount 0) (i : ℕ) (a : ℝ) :
    (S.faceCount 0 : ℝ) * densityRatioTerm S i a = a * (S.faceCount i : ℝ) := by
  by_cases hi : S.faceCount i = 0
  · simp [densityRatioTerm_def, hi]
  · simp only [densityRatioTerm_def, ite_eq_right hi]
    have h0' : (S.faceCount 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0.ne'
    field_simp [h0']

end DensityInvariants

/-! ### 2. Simplicial embeddability and Lemma 3.1 -/

section SimplicialEmbeddability

/-- Vertex set `V(S) = \{v \in \iota \mid \{v\} \in S\}` of a simplicial complex. -/
def vertexSet {ι : Type*} (S : PreAbstractSimplicialComplex ι) : Set ι :=
  {v : ι | ({v} : Finset ι) ∈ S}

/-- Every element of a face of `S` belongs to `vertexSet S`. -/
theorem mem_vertexSet_of_mem_face {ι : Type*}
    {S : PreAbstractSimplicialComplex ι} {σ : Finset ι} (hσ : σ ∈ S) {v : ι} (hv : v ∈ σ) :
    v ∈ vertexSet S :=
  (S.isRelLowerSet_faces hσ).2 (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)

/-- Pushforward of a simplicial complex `S` along a map `J : ι → κ`. -/
def mapComplex {ι κ : Type*} [DecidableEq κ] (J : ι → κ)
    (S : PreAbstractSimplicialComplex ι) : PreAbstractSimplicialComplex κ where
  faces := {τ : Finset κ | ∃ σ ∈ S, σ.image J = τ}
  isRelLowerSet_faces := by
    rintro τ ⟨σ, hσ, rfl⟩
    refine ⟨(S.isRelLowerSet_faces hσ).1.image J, ?_⟩
    intro ρ hρ hρne
    classical
    let σ' := σ.filter (fun v ↦ J v ∈ ρ)
    have himg : σ'.image J = ρ := by
      ext y
      simp only [σ', Finset.mem_image, Finset.mem_filter]
      refine ⟨fun ⟨v, ⟨_, hvy⟩, hEq⟩ ↦ hEq ▸ hvy, fun hy ↦ ?_⟩
      obtain ⟨v, hvσ, rfl⟩ := Finset.mem_image.mp (hρ hy)
      exact ⟨v, ⟨hvσ, hy⟩, rfl⟩
    have hσ'ne : σ'.Nonempty := by
      obtain ⟨y, hy⟩ := hρne
      obtain ⟨v, hv, _⟩ := Finset.mem_image.mp (himg ▸ hy)
      exact ⟨v, hv⟩
    exact ⟨σ', (S.isRelLowerSet_faces hσ).2 (Finset.filter_subset _ σ) hσ'ne, himg⟩

/-- Membership characterization for `mapComplex`. -/
@[simp]
theorem mem_mapComplex {ι κ : Type*} [DecidableEq κ] {J : ι → κ}
    {S : PreAbstractSimplicialComplex ι} {τ : Finset κ} :
    τ ∈ mapComplex J S ↔ ∃ σ ∈ S, σ.image J = τ :=
  Iff.rfl

/-- `J : ι → κ` is a simplicial embedding of `S` into `Y` if `J` is injective on `V(S)` and
maps every face of `S` into `Y`. -/
def IsSimplicialEmbedding {ι κ : Type*} [DecidableEq κ]
    (S : PreAbstractSimplicialComplex ι) (Y : PreAbstractSimplicialComplex κ) (J : ι → κ) : Prop :=
  Set.InjOn J (vertexSet S) ∧ ∀ σ : Finset ι, σ ∈ S → σ.image J ∈ Y

/-- `S` is embeddable into `Y` if there exists a simplicial embedding `J : ι → κ`. -/
def IsEmbeddable {ι κ : Type*} [DecidableEq κ]
    (S : PreAbstractSimplicialComplex ι) (Y : PreAbstractSimplicialComplex κ) : Prop :=
  ∃ J : ι → κ, IsSimplicialEmbedding S Y J

/-- Definitional characterization of `IsEmbeddable`. -/
theorem isEmbeddable_def {ι κ : Type*} [DecidableEq κ]
    (S : PreAbstractSimplicialComplex ι) (Y : PreAbstractSimplicialComplex κ) :
    IsEmbeddable S Y ↔ ∃ J : ι → κ, IsSimplicialEmbedding S Y J :=
  Iff.rfl

/-- `IsSimplicialEmbedding S Y J` is equivalent to `Set.InjOn J (vertexSet S)` and
`mapComplex J S ≤ Y`. -/
theorem isSimplicialEmbedding_iff_mapComplex_le {ι κ : Type*} [DecidableEq κ]
    {S : PreAbstractSimplicialComplex ι} {Y : PreAbstractSimplicialComplex κ} {J : ι → κ} :
    IsSimplicialEmbedding S Y J ↔ Set.InjOn J (vertexSet S) ∧ mapComplex J S ≤ Y := by
  refine ⟨fun ⟨hinj, hmap⟩ ↦ ⟨hinj, fun τ ⟨σ, hσ, hEq⟩ ↦ hEq ▸ hmap σ hσ⟩,
    fun ⟨hinj, hle⟩ ↦ ⟨hinj, fun σ hσ ↦ hle ⟨σ, hσ, rfl⟩⟩⟩

/-- An embedding `J` preserves face counts `f_i(mapComplex J S) = f_i(S)`. -/
theorem faceCount_mapComplex_eq {ι κ : Type*} [DecidableEq κ]
    {S : PreAbstractSimplicialComplex ι} {J : ι → κ} (hinj : Set.InjOn J (vertexSet S)) (i : ℕ) :
    (mapComplex J S).faceCount i = S.faceCount i := by
  classical
  rw [PreAbstractSimplicialComplex.faceCount_def, PreAbstractSimplicialComplex.faceCount_def]
  refine (Set.ncard_congr (s := {σ : Finset ι | σ ∈ S ∧ σ.card = i + 1})
    (t := {τ : Finset κ | τ ∈ mapComplex J S ∧ τ.card = i + 1})
    (fun σ _ ↦ σ.image J) (fun σ h ↦ ?_)
    (fun σ₁ σ₂ h₁ h₂ hEq ↦ ?_) (fun τ h ↦ ?_)).symm
  · have hinjσ : Set.InjOn J (σ : Set ι) :=
      hinj.mono fun v hv ↦ mem_vertexSet_of_mem_face h.1 hv
    exact ⟨⟨σ, h.1, rfl⟩, by rw [Finset.card_image_of_injOn hinjσ, h.2]⟩
  · ext v
    refine ⟨fun hv₁ ↦ ?_, fun hv₂ ↦ ?_⟩
    · have hmem : J v ∈ σ₂.image J := hEq ▸ Finset.mem_image_of_mem J hv₁
      obtain ⟨w, hw₂, hJw⟩ := Finset.mem_image.mp hmem
      have heq_vw : w = v := hinj (mem_vertexSet_of_mem_face h₂.1 hw₂)
        (mem_vertexSet_of_mem_face h₁.1 hv₁) hJw
      exact heq_vw ▸ hw₂
    · have hmem : J v ∈ σ₁.image J := hEq.symm ▸ Finset.mem_image_of_mem J hv₂
      obtain ⟨w, hw₁, hJw⟩ := Finset.mem_image.mp hmem
      have heq_vw : w = v := hinj (mem_vertexSet_of_mem_face h₁.1 hw₁)
        (mem_vertexSet_of_mem_face h₂.1 hv₂) hJw
      exact heq_vw ▸ hw₁
  · obtain ⟨σ, hσ, hEq⟩ := h.1
    have hinjσ : Set.InjOn J (σ : Set ι) :=
      hinj.mono fun v hv ↦ mem_vertexSet_of_mem_face hσ hv
    have hc := h.2
    rw [← hEq, Finset.card_image_of_injOn hinjσ] at hc
    exact ⟨σ, ⟨hσ, hc⟩, hEq⟩

/-- Finite vertex finset of `S` when `[Fintype ι]`. -/
noncomputable def vertexFinset {ι : Type*} [Fintype ι]
    (S : PreAbstractSimplicialComplex ι) : Finset ι :=
  let _ := Classical.decPred (fun v : ι ↦ ({v} : Finset ι) ∈ S)
  Finset.univ.filter fun v ↦ ({v} : Finset ι) ∈ S

/-- `(vertexFinset S).card = S.faceCount 0`. -/
theorem card_vertexFinset {ι : Type*} [Fintype ι]
    (S : PreAbstractSimplicialComplex ι) :
    (vertexFinset S).card = S.faceCount 0 := by
  classical
  rw [PreAbstractSimplicialComplex.faceCount_def]
  have heq : {σ : Finset ι | σ ∈ S ∧ σ.card = 1} =
      (((vertexFinset S).image fun v ↦ ({v} : Finset ι)) : Set (Finset ι)) := by
    ext σ
    simp only [SetLike.mem_coe, Set.mem_ofPred_eq, Finset.mem_image, vertexFinset,
      Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hS, hc⟩ ↦ ?_, fun ⟨v, hv, h⟩ ↦ h ▸ ⟨hv, Finset.card_singleton v⟩⟩
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc
    exact ⟨v, hS, rfl⟩
  rw [heq, Set.ncard_coe_finset, Finset.card_image_of_injective _ Finset.singleton_injective]

/-- Membership in `vertexFinset S` is equivalent to membership in `vertexSet S`. -/
theorem mem_vertexFinset_iff {ι : Type*} [Fintype ι]
    {S : PreAbstractSimplicialComplex ι} {v : ι} :
    v ∈ vertexFinset S ↔ v ∈ vertexSet S := by
  simp [vertexFinset, vertexSet]

/-- Extend an injection `vertexFinset S ↪ Fin n` to `ι → Fin n` when `0 < S.faceCount 0`. -/
noncomputable def extendEmb {ι : Type*} [Fintype ι]
    {S : PreAbstractSimplicialComplex ι} (h0 : 0 < S.faceCount 0) {n : ℕ}
    (j : vertexFinset S ↪ Fin n) (v : ι) : Fin n :=
  let _ := Classical.dec (v ∈ vertexFinset S)
  if hv : v ∈ vertexFinset S then j ⟨v, hv⟩
  else
    have hne : (vertexFinset S).Nonempty :=
      Finset.card_pos.mp (by rw [card_vertexFinset]; exact h0)
    j ⟨hne.choose, hne.choose_spec⟩

/-- `extendEmb` agrees with `j` on `vertexFinset S`. -/
theorem extendEmb_apply_of_mem {ι : Type*} [Fintype ι]
    {S : PreAbstractSimplicialComplex ι} (h0 : 0 < S.faceCount 0) {n : ℕ}
    (j : vertexFinset S ↪ Fin n) {v : ι} (hv : v ∈ vertexFinset S) :
    extendEmb h0 j v = j ⟨v, hv⟩ :=
  dite_eq_left hv

/-- `extendEmb` is injective on `vertexSet S`. -/
theorem injOn_extendEmb {ι : Type*} [Fintype ι]
    {S : PreAbstractSimplicialComplex ι} (h0 : 0 < S.faceCount 0) {n : ℕ}
    (j : vertexFinset S ↪ Fin n) :
    Set.InjOn (extendEmb h0 j) (vertexSet S) := by
  intro v₁ hv₁ v₂ hv₂ hEq
  have hv₁' : v₁ ∈ vertexFinset S := mem_vertexFinset_iff.mpr hv₁
  have hv₂' : v₂ ∈ vertexFinset S := mem_vertexFinset_iff.mpr hv₂
  rw [extendEmb_apply_of_mem h0 j hv₁', extendEmb_apply_of_mem h0 j hv₂'] at hEq
  exact congrArg Subtype.val (j.injective hEq)

/-- Image complex of `S` under an embedding `j : vertexFinset S ↪ Fin n`. -/
noncomputable def embedFromSubtype {ι : Type*} [Fintype ι]
    {S : PreAbstractSimplicialComplex ι} (h0 : 0 < S.faceCount 0) {n : ℕ}
    (j : vertexFinset S ↪ Fin n) : PreAbstractSimplicialComplex (Fin n) :=
  mapComplex (extendEmb h0 j) S

/-- Definitional unfolding of `embedFromSubtype`. -/
theorem embedFromSubtype_def {ι : Type*} [Fintype ι]
    {S : PreAbstractSimplicialComplex ι} (h0 : 0 < S.faceCount 0) {n : ℕ}
    (j : vertexFinset S ↪ Fin n) :
    embedFromSubtype h0 j = mapComplex (extendEmb h0 j) S :=
  rfl

/-- `embedFromSubtype h0 j` lies in the ambient `r`-skeleton when `S` has dimension `\le r`. -/
theorem embedFromSubtype_le_ambientSkeleton {ι : Type*} [Fintype ι]
    {S : PreAbstractSimplicialComplex ι} (h0 : 0 < S.faceCount 0) {r n : ℕ}
    (hdim : ∀ σ ∈ S, σ.card ≤ r + 1) (j : vertexFinset S ↪ Fin n) :
    embedFromSubtype h0 j ≤ ambientSkeleton r n := by
  rintro τ ⟨σ, hσ, rfl⟩
  refine mem_ambientSkeleton.mpr ⟨(S.isRelLowerSet_faces hσ).1.image _, ?_⟩
  exact Finset.card_image_le.trans (hdim σ hσ)

/-- `IsEmbeddable S Y` is equivalent to the existence of `j : vertexFinset S ↪ Fin n` with
`embedFromSubtype h0 j ≤ Y`. -/
theorem isEmbeddable_iff_exists_subtype {ι : Type*} [Fintype ι]
    {S : PreAbstractSimplicialComplex ι} (h0 : 0 < S.faceCount 0) {n : ℕ}
    (Y : PreAbstractSimplicialComplex (Fin n)) :
    IsEmbeddable S Y ↔ ∃ j : vertexFinset S ↪ Fin n, embedFromSubtype h0 j ≤ Y := by
  classical
  constructor
  · rintro ⟨J, hinj, hmap⟩
    let j : vertexFinset S ↪ Fin n :=
      ⟨fun v ↦ J v.1, fun v₁ v₂ hEq ↦ Subtype.ext
        (hinj (mem_vertexFinset_iff.mp v₁.2) (mem_vertexFinset_iff.mp v₂.2) hEq)⟩
    refine ⟨j, ?_⟩
    rintro τ ⟨σ, hσ, rfl⟩
    have himg : σ.image (extendEmb h0 j) = σ.image J := by
      refine Finset.image_congr fun v hv ↦ ?_
      have hv' : v ∈ vertexFinset S :=
        mem_vertexFinset_iff.mpr (mem_vertexSet_of_mem_face hσ hv)
      rw [extendEmb_apply_of_mem h0 j hv']
      rfl
    rw [himg]
    exact hmap σ hσ
  · rintro ⟨j, hle⟩
    exact ⟨extendEmb h0 j, isSimplicialEmbedding_iff_mapComplex_le.mpr
      ⟨injOn_extendEmb h0 j, hle⟩⟩

/-- Probability that a fixed labeled copy `embedFromSubtype h0 j` is contained in `Y`. -/
theorem probEvent_embedFromSubtype_le {ι : Type*} [Fintype ι]
    {S : PreAbstractSimplicialComplex ι} (h0 : 0 < S.faceCount 0) {r n : ℕ}
    (hdim : ∀ σ ∈ S, σ.card ≤ r + 1) (p : Fin (r + 1) → ℝ)
    (j : vertexFinset S ↪ Fin n) :
    probEvent r n p (fun Y ↦ embedFromSubtype h0 j ≤ Y) =
      ∏ i : Fin (r + 1), p i ^ S.faceCount i := by
  classical
  have heq : probEvent r n p (fun Y ↦ embedFromSubtype h0 j ≤ Y) =
      probEvent r n p (fun Y ↦ embedFromSubtype h0 j ≤ Y ∧ Y ≤ ambientSkeleton r n) := by
    rw [probEvent_def, probEvent_def]
    refine Finset.sum_congr rfl fun Y _ ↦ ?_
    by_cases hY : embedFromSubtype h0 j ≤ Y.1
    · rw [Set.indicator_of_mem (show Y ∈ {Y : SubcomplexSpace r n |
          embedFromSubtype h0 j ≤ Y.1} from hY),
        Set.indicator_of_mem (show Y ∈ {Y : SubcomplexSpace r n |
          embedFromSubtype h0 j ≤ Y.1 ∧ Y.1 ≤ ambientSkeleton r n} from ⟨hY, Y.2⟩)]
    · rw [Set.indicator_of_notMem (show Y ∉ {Y : SubcomplexSpace r n |
          embedFromSubtype h0 j ≤ Y.1} from hY),
        Set.indicator_of_notMem (show Y ∉ {Y : SubcomplexSpace r n |
          embedFromSubtype h0 j ≤ Y.1 ∧ Y.1 ≤ ambientSkeleton r n} from fun h ↦ hY h.1)]
  rw [heq, probEvent_Icc_eq (embedFromSubtype_le_ambientSkeleton h0 hdim j) le_rfl
    (fun σ hExt hc _ _ _ ↦ absurd (mem_ambientSkeleton.mpr ⟨hExt.1, hc⟩) hExt.2.1),
    ambientSkeleton_def]
  have hf : (∏ i : Fin (r + 1), p i ^ (embedFromSubtype h0 j).faceCount i) =
      ∏ i : Fin (r + 1), p i ^ S.faceCount i :=
    Finset.prod_congr rfl fun i _ ↦ by
      rw [embedFromSubtype, faceCount_mapComplex_eq (injOn_extendEmb h0 j)]
  have he : (∏ i : Fin (r + 1),
      (1 - p i) ^ externalFaceCount ((⊤ : PreAbstractSimplicialComplex (Fin n)).skeleton r) i) =
      1 := Finset.prod_eq_one fun i _ ↦ by
    simp [externalFaceCount_top_skeleton (Nat.le_of_lt_succ i.2)]
  rw [hf, he, mul_one]

/-- When `n = 0` and `0 < S.faceCount 0`, the embeddability probability is `0`. -/
theorem probEvent_isEmbeddable_zero_eq_zero {ι : Type*} [Finite ι]
    {S : PreAbstractSimplicialComplex ι} (h0 : 0 < S.faceCount 0) (r : ℕ)
    (p : Fin (r + 1) → ℝ) :
    probEvent r 0 p (fun Y ↦ IsEmbeddable S Y) = 0 := by
  let _ := Fintype.ofFinite ι
  have hemp : ∀ Y : SubcomplexSpace r 0, ¬ IsEmbeddable S Y.1 := by
    intro Y hEmb
    rw [isEmbeddable_iff_exists_subtype h0 Y.1] at hEmb
    obtain ⟨j, _⟩ := hEmb
    have hne : (vertexFinset S).Nonempty :=
      Finset.card_pos.mp (by rw [card_vertexFinset]; exact h0)
    exact Fin.elim0 (j ⟨hne.choose, hne.choose_spec⟩)
  rw [probEvent_def]
  exact Finset.sum_eq_zero fun Y _ ↦ Set.indicator_of_notMem (hemp Y) _

/-- **Lemma 3.1**: If `\sum_{i=0}^r \alpha_i / \mu_i(S) > 1`, then the
probability that `S` embeds into `Y \in Y_r(n; n^{-\alpha})` tends to `0` as `n \to \infty`. -/
theorem tendsto_probEvent_isEmbeddable_zero {ι : Type*} [Finite ι]
    {S : PreAbstractSimplicialComplex ι} (h0 : 0 < S.faceCount 0) {r : ℕ}
    (hdim : ∀ σ ∈ S, σ.card ≤ r + 1) {α : Fin (r + 1) → ℝ}
    (hα : ∀ i : Fin (r + 1), 0 ≤ α i)
    (hgt : 1 < ∑ i : Fin (r + 1), densityRatioTerm S i (α i)) :
    Tendsto (fun n : ℕ ↦
      probEvent r n (expParam r n α) (fun Y ↦ IsEmbeddable S Y)) atTop (nhds 0) := by
  let _ := Fintype.ofFinite ι
  classical
  let m := S.faceCount 0
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr h0
  let c : ℝ := (m : ℝ) * (∑ i : Fin (r + 1), densityRatioTerm S i (α i) - 1)
  have hc_pos : 0 < c := mul_pos hm_pos (sub_pos.mpr hgt)
  have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-c)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hc_pos).comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hpow (Eventually.of_forall fun n ↦ ?_) ?_
  · by_cases hn : 1 ≤ n
    · exact probEvent_nonneg (isProbParam_expParam hn hα) _
    · have hn0 : n = 0 := by omega
      subst hn0
      rw [probEvent_isEmbeddable_zero_eq_zero h0]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrewrite : probEvent r n (expParam r n α) (fun Y ↦ IsEmbeddable S Y) =
        probEvent r n (expParam r n α)
          (fun Y ↦ ∃ j ∈ (Finset.univ : Finset (vertexFinset S ↪ Fin n)),
            embedFromSubtype h0 j ≤ Y) := by
      rw [probEvent_def, probEvent_def]
      refine Finset.sum_congr rfl fun Y _ ↦ ?_
      have hiff : IsEmbeddable S Y.1 ↔
          ∃ j ∈ (Finset.univ : Finset (vertexFinset S ↪ Fin n)), embedFromSubtype h0 j ≤ Y.1 := by
        simp [isEmbeddable_iff_exists_subtype h0 Y.1]
      by_cases hY : IsEmbeddable S Y.1
      · rw [Set.indicator_of_mem (show Y ∈ {Y : SubcomplexSpace r n | IsEmbeddable S Y.1} from hY),
          Set.indicator_of_mem (show Y ∈ {Y : SubcomplexSpace r n |
            ∃ j ∈ (Finset.univ : Finset (vertexFinset S ↪ Fin n)),
              embedFromSubtype h0 j ≤ Y.1} from hiff.mp hY)]
      · rw [Set.indicator_of_notMem (show Y ∉ {Y : SubcomplexSpace r n |
            IsEmbeddable S Y.1} from hY),
          Set.indicator_of_notMem (show Y ∉ {Y : SubcomplexSpace r n |
            ∃ j ∈ (Finset.univ : Finset (vertexFinset S ↪ Fin n)),
              embedFromSubtype h0 j ≤ Y.1} from fun h ↦ hY (hiff.mpr h))]
    rw [hrewrite]
    have hunion := probEvent_exists_le_sum (isProbParam_expParam hn hα)
      (Finset.univ : Finset (vertexFinset S ↪ Fin n)) (fun j Y ↦ embedFromSubtype h0 j ≤ Y)
    simp_rw [probEvent_embedFromSubtype_le h0 hdim] at hunion
    have hcard_le : (Fintype.card (vertexFinset S ↪ Fin n) : ℝ) ≤ (n : ℝ) ^ m := by
      rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe, card_vertexFinset]
      exact_mod_cast Nat.descFactorial_le_pow n m
    have hprod_eq : (∏ i : Fin (r + 1), expParam r n α i ^ S.faceCount i) =
        (n : ℝ) ^ (-∑ i : Fin (r + 1), α i * (S.faceCount i : ℝ)) := by
      have hterm : ∀ i : Fin (r + 1),
          expParam r n α i ^ S.faceCount i = (n : ℝ) ^ (-α i * (S.faceCount i : ℝ)) := by
        intro i
        unfold expParam
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      simp_rw [hterm, ← Real.rpow_sum_of_pos hn_pos, neg_mul, Finset.sum_neg_distrib]
    have hexp_eq : (m : ℝ) + (-∑ i : Fin (r + 1), α i * (S.faceCount i : ℝ)) = -c := by
      have hsum_rel : (∑ i : Fin (r + 1), α i * (S.faceCount i : ℝ)) =
          (m : ℝ) * ∑ i : Fin (r + 1), densityRatioTerm S i (α i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact (faceCount_zero_mul_densityRatioTerm h0 i (α i)).symm
      rw [hsum_rel]
      dsimp only [c]
      ring
    calc
      probEvent r n (expParam r n α)
          (fun Y ↦ ∃ j ∈ (Finset.univ : Finset (vertexFinset S ↪ Fin n)),
            embedFromSubtype h0 j ≤ Y)
        ≤ (Fintype.card (vertexFinset S ↪ Fin n) : ℝ) *
            ∏ i : Fin (r + 1), expParam r n α i ^ S.faceCount i := by
          simpa [Finset.sum_const, nsmul_eq_mul] using hunion
      _ ≤ (n : ℝ) ^ m * ∏ i : Fin (r + 1), expParam r n α i ^ S.faceCount i := by
          refine mul_le_mul_of_nonneg_right hcard_le ?_
          exact Finset.prod_nonneg fun i _ ↦ pow_nonneg (isProbParam_expParam hn hα i).1 _
      _ = (n : ℝ) ^ (m : ℝ) * (n : ℝ) ^ (-∑ i : Fin (r + 1), α i * (S.faceCount i : ℝ)) := by
          rw [hprod_eq, Real.rpow_natCast]
      _ = (n : ℝ) ^ ((m : ℝ) + (-∑ i : Fin (r + 1), α i * (S.faceCount i : ℝ))) :=
          (Real.rpow_add hn_pos _ _).symm
      _ = (n : ℝ) ^ (-c) := by rw [hexp_eq]

end SimplicialEmbeddability

/-! ### 3. Density domains `\mathcal{M}(S)`, `\tilde{\mathcal{M}}(S)`, and Lemma 3.3 -/

section DensityDomains

/-- Extended density domain `\mathcal{M}(S) \subset \mathbb{R}^{r+1}` (Definition 3.2). -/
def extendedDensityDomain {ι : Type*} (r : ℕ)
    (S : PreAbstractSimplicialComplex ι) : Set (Fin (r + 1) → ℝ) :=
  {α | (∀ i : Fin (r + 1), 0 ≤ α i) ∧ ∑ i : Fin (r + 1), densityRatioTerm S i (α i) < 1}

/-- Membership characterization for `extendedDensityDomain`. -/
@[simp, grind =]
theorem mem_extendedDensityDomain {ι : Type*} {r : ℕ}
    {S : PreAbstractSimplicialComplex ι} {α : Fin (r + 1) → ℝ} :
    α ∈ extendedDensityDomain r S ↔
      (∀ i : Fin (r + 1), 0 ≤ α i) ∧ ∑ i : Fin (r + 1), densityRatioTerm S i (α i) < 1 :=
  Iff.rfl

/-- Convexity of `\mathcal{M}(S)`. -/
theorem convex_extendedDensityDomain {ι : Type*} (r : ℕ)
    (S : PreAbstractSimplicialComplex ι) :
    Convex ℝ (extendedDensityDomain r S) := by
  intro α hα β hβ a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hα.1 i)) (mul_nonneg hb (hβ.1 i)), ?_⟩
  have hsum : (∑ i : Fin (r + 1), densityRatioTerm S i ((a • α + b • β) i)) =
      a * (∑ i : Fin (r + 1), densityRatioTerm S i (α i)) +
        b * (∑ i : Fin (r + 1), densityRatioTerm S i (β i)) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, densityRatioTerm_add,
      densityRatioTerm_mul, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hsum]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_add] at hab
    subst hab
    simp [hβ.2]
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simp only [add_zero] at hab
      subst hab
      simp [hα.2]
    · have h1 : a * (∑ i : Fin (r + 1), densityRatioTerm S i (α i)) < a * 1 :=
        mul_lt_mul_of_pos_left hα.2 ha_pos
      have h2 : b * (∑ i : Fin (r + 1), densityRatioTerm S i (β i)) < b * 1 :=
        mul_lt_mul_of_pos_left hβ.2 hb_pos
      linarith

private theorem continuous_sum_densityRatioTerm {ι : Type*} (r : ℕ)
    (S : PreAbstractSimplicialComplex ι) (s : Finset (Fin (r + 1))) :
    Continuous (fun α : Fin (r + 1) → ℝ ↦ ∑ i ∈ s, densityRatioTerm S i (α i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      have hterm : Continuous (fun α : Fin (r + 1) → ℝ ↦ densityRatioTerm S i (α i)) := by
        by_cases hi0 : S.faceCount i = 0
        · simp_rw [densityRatioTerm_def, ite_eq_left hi0]
          exact continuous_const
        · simp_rw [densityRatioTerm_def, ite_eq_right hi0]
          exact ((continuous_apply i).mul continuous_const).div_const _
      exact Continuous.add hterm ih

/-- Closure of `\mathcal{M}(S)` is
`\{\alpha \in \mathbb{R}_{\ge 0}^{r+1} \mid \sum_{i=0}^r \alpha_i / \mu_i(S) \le 1\}`. -/
theorem closure_extendedDensityDomain {ι : Type*} (r : ℕ)
    (S : PreAbstractSimplicialComplex ι) :
    closure (extendedDensityDomain r S) =
      {α | (∀ i : Fin (r + 1), 0 ≤ α i) ∧ ∑ i : Fin (r + 1), densityRatioTerm S i (α i) ≤ 1} := by
  let C : Set (Fin (r + 1) → ℝ) :=
    {α | (∀ i : Fin (r + 1), 0 ≤ α i) ∧ ∑ i : Fin (r + 1), densityRatioTerm S i (α i) ≤ 1}
  have hclosed : IsClosed C := by
    have h1 : IsClosed {α : Fin (r + 1) → ℝ | ∀ i : Fin (r + 1), 0 ≤ α i} := by
      have heq : {α : Fin (r + 1) → ℝ | ∀ i : Fin (r + 1), 0 ≤ α i} =
          ⋂ i : Fin (r + 1), {α : Fin (r + 1) → ℝ | 0 ≤ α i} := by
        ext α; simp
      rw [heq]
      exact isClosed_iInter fun i ↦ isClosed_Ici.preimage (continuous_apply i)
    have h2 : IsClosed {α : Fin (r + 1) → ℝ |
        ∑ i : Fin (r + 1), densityRatioTerm S i (α i) ≤ 1} :=
      isClosed_Iic.preimage (continuous_sum_densityRatioTerm r S Finset.univ)
    exact h1.inter h2
  have hmin : closure (extendedDensityDomain r S) ⊆ C :=
    closure_minimal (fun α hα ↦ ⟨hα.1, hα.2.le⟩) hclosed
  refine Set.Subset.antisymm hmin ?_
  intro α hα
  rw [mem_closure_iff_seq_limit]
  refine ⟨fun k : ℕ ↦ (1 - 1 / ((k : ℝ) + 2)) • α, fun k ↦ ?_, ?_⟩
  · have ht0 : 0 ≤ 1 - 1 / ((k : ℝ) + 2) := by
      have : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have : 1 / ((k : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ this (by linarith)
      linarith
    have ht1 : 1 - 1 / ((k : ℝ) + 2) < 1 := by
      have : 0 < 1 / ((k : ℝ) + 2) := by positivity
      linarith
    refine ⟨fun i ↦ mul_nonneg ht0 (hα.1 i), ?_⟩
    have hsum : (∑ i : Fin (r + 1),
        densityRatioTerm S i (((1 - 1 / ((k : ℝ) + 2)) • α) i)) =
        (1 - 1 / ((k : ℝ) + 2)) * ∑ i : Fin (r + 1), densityRatioTerm S i (α i) := by
      simp only [Pi.smul_apply, smul_eq_mul, densityRatioTerm_mul, Finset.mul_sum]
    rw [hsum]
    nlinarith [Finset.sum_nonneg (s := Finset.univ) fun (i : Fin (r + 1)) _ ↦
      densityRatioTerm_nonneg S i (hα.1 i), hα.2]
  · have ht_lim : Tendsto (fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 2)) atTop (nhds (1 : ℝ)) := by
      have hdiv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (nhds (0 : ℝ)) := by
        have hcomp :=
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        refine hcomp.congr fun k ↦ ?_
        dsimp [Function.comp]
        push_cast
        ring
      simpa using tendsto_const_nhds.sub hdiv
    have hsmul : Tendsto (fun k : ℕ ↦ (1 - 1 / ((k : ℝ) + 2)) • α) atTop (nhds ((1 : ℝ) • α)) :=
      ht_lim.smul_const α
    simpa [one_smul] using hsmul

/-- **Lemma 3.3**: If `\alpha \in \mathbb{R}_{\ge 0}^{r+1}` does not belong to
`\overline{\mathcal{M}(S)}`, then `S` is not embeddable a.a.s. into `Y \in Y_r(n, n^{-\alpha})`. -/
theorem tendsto_probEvent_isEmbeddable_zero_of_notMem_closure {ι : Type*} [Finite ι]
    {S : PreAbstractSimplicialComplex ι} (h0 : 0 < S.faceCount 0) {r : ℕ}
    (hdim : ∀ σ ∈ S, σ.card ≤ r + 1) {α : Fin (r + 1) → ℝ}
    (hα : ∀ i : Fin (r + 1), 0 ≤ α i)
    (hnot : α ∉ closure (extendedDensityDomain r S)) :
    Tendsto (fun n : ℕ ↦
      probEvent r n (expParam r n α) (fun Y ↦ IsEmbeddable S Y)) atTop (nhds 0) := by
  rw [closure_extendedDensityDomain] at hnot
  have hgt : 1 < ∑ i : Fin (r + 1), densityRatioTerm S i (α i) := by
    by_contra hle
    exact hnot ⟨hα, not_lt.mp hle⟩
  exact tendsto_probEvent_isEmbeddable_zero h0 hdim hα hgt

/-- Hereditary extended density domain
`\tilde{\mathcal{M}}(S) = \bigcap_{\emptyset \ne T \subset S} \mathcal{M}(T)`. -/
def extendedHereditaryDomain {ι : Type*} (r : ℕ)
    (S : PreAbstractSimplicialComplex ι) : Set (Fin (r + 1) → ℝ) :=
  ⋂ (T : PreAbstractSimplicialComplex ι) (_ : T ≤ S) (_ : 0 < T.faceCount 0),
    extendedDensityDomain r T

/-- Membership characterization for `extendedHereditaryDomain`. -/
theorem mem_extendedHereditaryDomain {ι : Type*} {r : ℕ}
    {S : PreAbstractSimplicialComplex ι} {α : Fin (r + 1) → ℝ} :
    α ∈ extendedHereditaryDomain r S ↔
      ∀ T : PreAbstractSimplicialComplex ι, T ≤ S → 0 < T.faceCount 0 →
        α ∈ extendedDensityDomain r T := by
  simp [extendedHereditaryDomain]

/-- Convexity of `\tilde{\mathcal{M}}(S)`. -/
theorem convex_extendedHereditaryDomain {ι : Type*} (r : ℕ)
    (S : PreAbstractSimplicialComplex ι) :
    Convex ℝ (extendedHereditaryDomain r S) := by
  rw [extendedHereditaryDomain]
  exact convex_iInter fun T ↦ convex_iInter fun _ ↦ convex_iInter fun _ ↦
    convex_extendedDensityDomain r T

/-- Closure identity
`\overline{\tilde{\mathcal{M}}(S)} = \bigcap_{\emptyset \ne T \subset S} \overline{\mathcal{M}(T)}`
(used in Lemma 3.5). -/
theorem closure_extendedHereditaryDomain {ι : Type*} (r : ℕ)
    {S : PreAbstractSimplicialComplex ι} (h0 : 0 < S.faceCount 0) :
    closure (extendedHereditaryDomain r S) =
      ⋂ (T : PreAbstractSimplicialComplex ι) (_ : T ≤ S) (_ : 0 < T.faceCount 0),
        closure (extendedDensityDomain r T) := by
  let C : Set (Fin (r + 1) → ℝ) :=
    ⋂ (T : PreAbstractSimplicialComplex ι) (_ : T ≤ S) (_ : 0 < T.faceCount 0),
      closure (extendedDensityDomain r T)
  have hsub : extendedHereditaryDomain r S ⊆ C := by
    intro α hα
    rw [mem_extendedHereditaryDomain] at hα
    simp only [C, Set.mem_iInter]
    intro T hTS hT0
    exact subset_closure (hα T hTS hT0)
  have hclosed : IsClosed C :=
    isClosed_iInter fun T ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_closure
  have hmin : closure (extendedHereditaryDomain r S) ⊆ C := closure_minimal hsub hclosed
  refine Set.Subset.antisymm hmin ?_
  intro α hα
  simp only [Set.mem_iInter, closure_extendedDensityDomain] at hα
  have hα_nonneg : ∀ i : Fin (r + 1), 0 ≤ α i := (hα S le_rfl h0).1
  rw [mem_closure_iff_seq_limit]
  refine ⟨fun k : ℕ ↦ (1 - 1 / ((k : ℝ) + 2)) • α, fun k ↦ ?_, ?_⟩
  · have ht0 : 0 ≤ 1 - 1 / ((k : ℝ) + 2) := by
      have : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have : 1 / ((k : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ this (by linarith)
      linarith
    have ht1 : 1 - 1 / ((k : ℝ) + 2) < 1 := by
      have : 0 < 1 / ((k : ℝ) + 2) := by positivity
      linarith
    rw [mem_extendedHereditaryDomain]
    intro T hTS hT0
    refine ⟨fun i ↦ mul_nonneg ht0 (hα_nonneg i), ?_⟩
    have hsum : (∑ i : Fin (r + 1),
        densityRatioTerm T i (((1 - 1 / ((k : ℝ) + 2)) • α) i)) =
        (1 - 1 / ((k : ℝ) + 2)) * ∑ i : Fin (r + 1), densityRatioTerm T i (α i) := by
      simp only [Pi.smul_apply, smul_eq_mul, densityRatioTerm_mul, Finset.mul_sum]
    rw [hsum]
    nlinarith [Finset.sum_nonneg (s := Finset.univ) fun (i : Fin (r + 1)) _ ↦
      densityRatioTerm_nonneg T i (hα_nonneg i), (hα T hTS hT0).2]
  · have ht_lim : Tendsto (fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 2)) atTop (nhds (1 : ℝ)) := by
      have hdiv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (nhds (0 : ℝ)) := by
        have hcomp :=
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        refine hcomp.congr fun k ↦ ?_
        dsimp [Function.comp]
        push_cast
        ring
      simpa using tendsto_const_nhds.sub hdiv
    have hsmul : Tendsto (fun k : ℕ ↦ (1 - 1 / ((k : ℝ) + 2)) • α) atTop (nhds ((1 : ℝ) • α)) :=
      ht_lim.smul_const α
    simpa [one_smul] using hsmul

end DensityDomains

end

end Papers.arxiv_1412_5805
