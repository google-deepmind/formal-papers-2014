module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Costa, M. Farber, "Random Simplicial
   Complexes", arXiv:1412.5805 (v2), https://arxiv.org/abs/1412.5805. Public domain dedication
   under CC Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1412_5805.SecondMoment
import Papers.arxiv_1412_5805.Thinning

/-!
# The Reduced Density Domain and the Invariance Principle

Formalization of Sections 3.3 and 3.4 of A. Costa and M. Farber, *Random Simplicial Complexes*
(`arXiv:1412.5805v2`, 2015): the reduced density domains `\mu(S)` and `\tilde{\mu}(S)` in
`\mathbb{R}^r`, the cone structure of `\mathcal{M}(S)` and `\tilde{\mathcal{M}}(S)` with apex
`(1, 0, \dots, 0) \in \mathbb{R}^{r+1}`, the induced-subcomplex intersection formula
`\tilde{\mu}(S) = \bigcap_{W \subset V(S)} \mu(S_W)` (Eq. (19)), unconditional Corollary 3.6 on
embeddability invariance along rays through `(1, 0, \dots, 0)` (including the boundary
`\overline{\tilde{\mathcal{M}}(S)} \setminus \tilde{\mathcal{M}}(S)`), and the Section 3.4
Invariance Principle predicate on active-vertex-support isomorphism-invariant properties.

## Main declarations

- `Papers.«arxiv-1412.5805».reducedDensityDomain`,
  `Papers.«arxiv-1412.5805».reducedHereditaryDomain`: the reduced density domains
  `\mu(S) \subset \mathbb{R}^r` and `\tilde{\mu}(S) = \bigcap_{T \subset S} \mu(T)`.
- `Papers.«arxiv-1412.5805».apexPoint`, `Papers.«arxiv-1412.5805».embedReduced`,
  `Papers.«arxiv-1412.5805».projectReduced`: the apex `(1, 0, \dots, 0)` and radial cone
  projection/embedding between `\mathbb{R}^{r+1}` and `\mathbb{R}^r`.
- `Papers.«arxiv-1412.5805».mem_extendedDensityDomain_iff_mem_reducedDensityDomain`,
  `Papers.«arxiv-1412.5805».mem_extendedHereditaryDomain_iff_mem_reducedHereditaryDomain`:
  cone characterizations of `\mathcal{M}(S)` and `\tilde{\mathcal{M}}(S)`.
- `Papers.«arxiv-1412.5805».inducedSubcomplex`,
  `Papers.«arxiv-1412.5805».reducedHereditaryDomain_eq_iInter_inducedSubcomplex`:
  Eq. (19), `\tilde{\mu}(S) = \bigcap_{W \subset V(S)} \mu(S_W)`.
- `Papers.«arxiv-1412.5805».tendsto_probEvent_isEmbeddable_one_iff`,
  `Papers.«arxiv-1412.5805».tendsto_probEvent_isEmbeddable_zero_iff`,
  `Papers.«arxiv-1412.5805».invariance_principle_embeddability`: exact embeddability threshold
  characterizations and unconditional Corollary 3.6.
- `Papers.«arxiv-1412.5805».IsSimplicialIsoInvariant`,
  `Papers.«arxiv-1412.5805».SatisfiesInvariancePrinciple`,
  `Papers.«arxiv-1412.5805».satisfiesInvariancePrinciple_isEmbeddable`: active-vertex-support
  simplicial isomorphism invariance and the Section 3.4 Invariance Principle predicate.

## Source correspondence

- `multiparameter2a.tex` (Sections 3.3–3.4):
  - Eqs. (17)–(18): `reducedDensityDomain`, `reducedHereditaryDomain`,
    `mem_extendedDensityDomain_iff_mem_reducedDensityDomain`,
    `mem_extendedHereditaryDomain_iff_mem_reducedHereditaryDomain`.
  - Eq. (19): `inducedSubcomplex`, `densityInvariant_inducedSubcomplex_le`,
    `reducedDensityDomain_inducedSubcomplex_subset`,
    `reducedHereditaryDomain_eq_iInter_inducedSubcomplex`.
  - Corollary 3.6 & Section 3.4 Conjecture: `OnRayFromApex`,
    `tendsto_probEvent_isEmbeddable_one_iff`, `tendsto_probEvent_isEmbeddable_zero_iff`,
    `invariance_principle_embeddability`, `IsSimplicialIsoInvariant`,
    `SatisfiesInvariancePrinciple`, `satisfiesInvariancePrinciple_isEmbeddable`.
-/

open Filter
open Topology
open scoped BigOperators

namespace Papers.arxiv_1412_5805

@[expose] public section

/-! ### 1. Reduced density domains `\mu(S)`, `\tilde{\mu}(S)`, and cone structure -/

section ReducedDensityDomains

/-- Reduced density domain `\mu(S) \subset \mathbb{R}^r` (Section 3.3), consisting of
`(\alpha_1, \dots, \alpha_r) \in \mathbb{R}_{\ge 0}^r` with
`\sum_{i=1}^r \alpha_i / \mu_i(S) < 1`. -/
def reducedDensityDomain {ι : Type*} (r : ℕ)
    (S : PreAbstractSimplicialComplex ι) : Set (Fin r → ℝ) :=
  {β | (∀ i : Fin r, 0 ≤ β i) ∧ ∑ i : Fin r, densityRatioTerm S i.succ (β i) < 1}

/-- Membership characterization for `reducedDensityDomain`. -/
@[simp, grind =]
theorem mem_reducedDensityDomain {ι : Type*} {r : ℕ}
    {S : PreAbstractSimplicialComplex ι} {β : Fin r → ℝ} :
    β ∈ reducedDensityDomain r S ↔
      (∀ i : Fin r, 0 ≤ β i) ∧ ∑ i : Fin r, densityRatioTerm S i.succ (β i) < 1 :=
  Iff.rfl

/-- Convexity of `\mu(S)`. -/
theorem convex_reducedDensityDomain {ι : Type*} (r : ℕ)
    (S : PreAbstractSimplicialComplex ι) :
    Convex ℝ (reducedDensityDomain r S) := by
  intro β₁ hβ₁ β₂ hβ₂ a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hβ₁.1 i)) (mul_nonneg hb (hβ₂.1 i)), ?_⟩
  have hsum : (∑ i : Fin r, densityRatioTerm S i.succ ((a • β₁ + b • β₂) i)) =
      a * (∑ i : Fin r, densityRatioTerm S i.succ (β₁ i)) +
        b * (∑ i : Fin r, densityRatioTerm S i.succ (β₂ i)) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, densityRatioTerm_add,
      densityRatioTerm_mul, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hsum]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_add] at hab
    subst hab
    simp only [zero_mul, one_mul, zero_add]
    exact hβ₂.2
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simp only [add_zero] at hab
      subst hab
      simp only [zero_mul, one_mul, add_zero]
      exact hβ₁.2
    · have h1 : a * (∑ i : Fin r, densityRatioTerm S i.succ (β₁ i)) < a * 1 :=
        mul_lt_mul_of_pos_left hβ₁.2 ha_pos
      have h2 : b * (∑ i : Fin r, densityRatioTerm S i.succ (β₂ i)) < b * 1 :=
        mul_lt_mul_of_pos_left hβ₂.2 hb_pos
      linarith

/-- Apex point `(1, 0, \dots, 0) \in \mathbb{R}^{r+1}`. -/
def apexPoint (r : ℕ) : Fin (r + 1) → ℝ :=
  Fin.cases 1 (fun _ ↦ 0)

/-- Value of `apexPoint r` at `0`. -/
@[simp]
theorem apexPoint_zero (r : ℕ) : apexPoint r 0 = 1 :=
  rfl

/-- Value of `apexPoint r` at `i.succ`. -/
@[simp]
theorem apexPoint_succ (r : ℕ) (i : Fin r) : apexPoint r i.succ = 0 :=
  rfl

/-- Canonical embedding `\mathbb{R}^r \hookrightarrow \mathbb{R}^{r+1}`,
`(\beta_1, \dots, \beta_r) \mapsto (0, \beta_1, \dots, \beta_r)`. -/
def embedReduced (r : ℕ) (β : Fin r → ℝ) : Fin (r + 1) → ℝ :=
  Fin.cons 0 β

/-- Value of `embedReduced r β` at `0`. -/
@[simp]
theorem embedReduced_zero (r : ℕ) (β : Fin r → ℝ) : embedReduced r β 0 = 0 :=
  rfl

/-- Value of `embedReduced r β` at `i.succ`. -/
@[simp]
theorem embedReduced_succ (r : ℕ) (β : Fin r → ℝ) (i : Fin r) :
    embedReduced r β i.succ = β i :=
  rfl

/-- Radial cone projection from `(1, 0, \dots, 0)` onto the hyperplane `\alpha_0 = 0`:
`\alpha \mapsto (\alpha_1 / (1 - \alpha_0), \dots, \alpha_r / (1 - \alpha_0))`. -/
noncomputable def projectReduced {r : ℕ} (α : Fin (r + 1) → ℝ) : Fin r → ℝ :=
  fun i ↦ (1 - α 0)⁻¹ * α i.succ

/-- Definitional unfolding of `projectReduced`. -/
theorem projectReduced_def {r : ℕ} (α : Fin (r + 1) → ℝ) (i : Fin r) :
    projectReduced α i = (1 - α 0)⁻¹ * α i.succ := by
  unfold projectReduced
  rfl

/-- Every vector `\alpha \in \mathbb{R}^{r+1}` with `\alpha_0 \ne 1` decomposes as the cone
combination `\alpha_0 (1, 0, \dots, 0) + (1 - \alpha_0) (0, \mathrm{projectReduced}(\alpha))`.
-/
theorem eq_cone_combination {r : ℕ} {α : Fin (r + 1) → ℝ} (h0 : α 0 ≠ 1) :
    α = α 0 • apexPoint r + (1 - α 0) • embedReduced r (projectReduced α) := by
  ext j
  refine Fin.cases ?_ ?_ j
  · simp
  · intro i
    have hne : 1 - α 0 ≠ 0 := sub_ne_zero.mpr h0.symm
    simp [projectReduced_def, mul_inv_cancel_left₀ hne]

/-- Projecting a cone combination `t • apexPoint r + (1 - t) • embedReduced r β` with `t \ne 1`
recovers `β`. -/
@[simp]
theorem projectReduced_cone_combination {r : ℕ} {t : ℝ} (ht : t ≠ 1) (β : Fin r → ℝ) :
    projectReduced (t • apexPoint r + (1 - t) • embedReduced r β) = β := by
  ext i
  have hne : 1 - t ≠ 0 := sub_ne_zero.mpr ht.symm
  simp [projectReduced_def, inv_mul_cancel_left₀ hne]

/-- The apex `(1, 0, \dots, 0)` belongs to `\overline{\mathcal{M}(S)}` whenever `f_0(S) > 0`. -/
theorem apexPoint_mem_closure_extendedDensityDomain {ι : Type*} (r : ℕ)
    {S : PreAbstractSimplicialComplex ι} (h0 : 0 < S.faceCount 0) :
    apexPoint r ∈ closure (extendedDensityDomain r S) := by
  rw [closure_extendedDensityDomain]
  refine ⟨fun j ↦ Fin.cases zero_le_one (fun _ ↦ le_rfl) j, ?_⟩
  rw [Fin.sum_univ_succ]
  simp [densityRatioTerm_def, h0.ne']

/-- Cone characterization of `\mathcal{M}(S)` over `\mu(S)`: `\alpha \in \mathcal{M}(S)`
iff `0 \le \alpha_0 < 1` and `\mathrm{projectReduced}(\alpha) \in \mu(S)`. -/
theorem mem_extendedDensityDomain_iff_mem_reducedDensityDomain {ι : Type*} {r : ℕ}
    {S : PreAbstractSimplicialComplex ι} (h0 : 0 < S.faceCount 0) {α : Fin (r + 1) → ℝ} :
    α ∈ extendedDensityDomain r S ↔
      0 ≤ α 0 ∧ α 0 < 1 ∧ projectReduced α ∈ reducedDensityDomain r S := by
  rw [mem_extendedDensityDomain, mem_reducedDensityDomain, Fin.forall_fin_succ, Fin.sum_univ_succ]
  simp only [Fin.val_zero]
  have hterm0 : densityRatioTerm S 0 (α 0) = α 0 := by
    simp only [densityRatioTerm_def, ite_eq_right h0.ne']
    have h0' : (S.faceCount 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0.ne'
    field_simp [h0']
  rw [hterm0]
  constructor
  · rintro ⟨⟨hα0, hαs⟩, hsum⟩
    have hnonneg : 0 ≤ ∑ i : Fin r, densityRatioTerm S i.succ (α i.succ) :=
      Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ densityRatioTerm_nonneg S i.succ (hαs i)
    have hlt1 : α 0 < 1 := by linarith
    have h1m_pos : 0 < 1 - α 0 := sub_pos.mpr hlt1
    refine ⟨hα0, hlt1, fun i ↦ mul_nonneg (inv_nonneg.mpr h1m_pos.le) (hαs i), ?_⟩
    have hproj_sum : (∑ i : Fin r, densityRatioTerm S i.succ (projectReduced α i)) =
        (1 - α 0)⁻¹ * ∑ i : Fin r, densityRatioTerm S i.succ (α i.succ) := by
      simp only [projectReduced_def, densityRatioTerm_mul, Finset.mul_sum]
    rw [hproj_sum, inv_mul_lt_iff₀ h1m_pos]
    linarith
  · rintro ⟨hα0, hlt1, hβ_nonneg, hβ_sum⟩
    have h1m_pos : 0 < 1 - α 0 := sub_pos.mpr hlt1
    have hαs : ∀ i : Fin r, 0 ≤ α i.succ := by
      intro i
      have hi := mul_nonneg h1m_pos.le (hβ_nonneg i)
      rwa [projectReduced_def, mul_inv_cancel_left₀ h1m_pos.ne'] at hi
    refine ⟨⟨hα0, hαs⟩, ?_⟩
    have hproj_sum : (∑ i : Fin r, densityRatioTerm S i.succ (projectReduced α i)) =
        (1 - α 0)⁻¹ * ∑ i : Fin r, densityRatioTerm S i.succ (α i.succ) := by
      simp only [projectReduced_def, densityRatioTerm_mul, Finset.mul_sum]
    rw [hproj_sum, inv_mul_lt_iff₀ h1m_pos] at hβ_sum
    linarith

/-- Any cone combination `t • apexPoint r + (1 - t) • embedReduced r β` with `0 \le t < 1` and
`\beta \in \mu(S)` lies in `\mathcal{M}(S)`. -/
theorem cone_combination_mem_extendedDensityDomain {ι : Type*} {r : ℕ}
    {S : PreAbstractSimplicialComplex ι} (h0 : 0 < S.faceCount 0) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) {β : Fin r → ℝ} (hβ : β ∈ reducedDensityDomain r S) :
    t • apexPoint r + (1 - t) • embedReduced r β ∈ extendedDensityDomain r S := by
  rw [mem_extendedDensityDomain_iff_mem_reducedDensityDomain h0]
  refine ⟨by simpa using ht0, by simpa using ht1, ?_⟩
  rwa [projectReduced_cone_combination ht1.ne]

/-- Reduced hereditary density domain `\tilde{\mu}(S) = \bigcap_{\emptyset \ne T \subset S} \mu(T)`
(Eq. (18)). -/
def reducedHereditaryDomain {ι : Type*} (r : ℕ)
    (S : PreAbstractSimplicialComplex ι) : Set (Fin r → ℝ) :=
  ⋂ (T : PreAbstractSimplicialComplex ι) (_ : T ≤ S) (_ : 0 < T.faceCount 0),
    reducedDensityDomain r T

/-- Membership characterization for `reducedHereditaryDomain`. -/
theorem mem_reducedHereditaryDomain {ι : Type*} {r : ℕ}
    {S : PreAbstractSimplicialComplex ι} {β : Fin r → ℝ} :
    β ∈ reducedHereditaryDomain r S ↔
      ∀ T : PreAbstractSimplicialComplex ι, T ≤ S → 0 < T.faceCount 0 →
        β ∈ reducedDensityDomain r T := by
  simp [reducedHereditaryDomain]

/-- Convexity of `\tilde{\mu}(S)`. -/
theorem convex_reducedHereditaryDomain {ι : Type*} (r : ℕ)
    (S : PreAbstractSimplicialComplex ι) :
    Convex ℝ (reducedHereditaryDomain r S) := by
  rw [reducedHereditaryDomain]
  exact convex_iInter fun T ↦ convex_iInter fun _ ↦ convex_iInter fun _ ↦
    convex_reducedDensityDomain r T

/-- Cone characterization of `\tilde{\mathcal{M}}(S)` over `\tilde{\mu}(S)`:
`\alpha \in \tilde{\mathcal{M}}(S)` iff `0 \le \alpha_0 < 1` and
`\mathrm{projectReduced}(\alpha) \in \tilde{\mu}(S)`. -/
theorem mem_extendedHereditaryDomain_iff_mem_reducedHereditaryDomain {ι : Type*} {r : ℕ}
    {S : PreAbstractSimplicialComplex ι} (h0 : 0 < S.faceCount 0) {α : Fin (r + 1) → ℝ} :
    α ∈ extendedHereditaryDomain r S ↔
      0 ≤ α 0 ∧ α 0 < 1 ∧ projectReduced α ∈ reducedHereditaryDomain r S := by
  rw [mem_extendedHereditaryDomain, mem_reducedHereditaryDomain]
  constructor
  · intro h
    have hS := (mem_extendedDensityDomain_iff_mem_reducedDensityDomain h0).mp (h S le_rfl h0)
    refine ⟨hS.1, hS.2.1, fun T hTS hT0 ↦ ?_⟩
    exact ((mem_extendedDensityDomain_iff_mem_reducedDensityDomain hT0).mp (h T hTS hT0)).2.2
  · rintro ⟨hα0, hlt1, hproj⟩ T hTS hT0
    exact (mem_extendedDensityDomain_iff_mem_reducedDensityDomain hT0).mpr
      ⟨hα0, hlt1, hproj T hTS hT0⟩

/-- Any cone combination `t • apexPoint r + (1 - t) • embedReduced r β` with `0 \le t < 1` and
`\beta \in \tilde{\mu}(S)` lies in `\tilde{\mathcal{M}}(S)`. -/
theorem cone_combination_mem_extendedHereditaryDomain {ι : Type*} {r : ℕ}
    {S : PreAbstractSimplicialComplex ι} (h0 : 0 < S.faceCount 0) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) {β : Fin r → ℝ} (hβ : β ∈ reducedHereditaryDomain r S) :
    t • apexPoint r + (1 - t) • embedReduced r β ∈ extendedHereditaryDomain r S := by
  rw [mem_extendedHereditaryDomain_iff_mem_reducedHereditaryDomain h0]
  refine ⟨by simpa using ht0, by simpa using ht1, ?_⟩
  rwa [projectReduced_cone_combination ht1.ne]

end ReducedDensityDomains

/-! ### 2. Induced subcomplexes `S_W` and Eq. (19) -/

section InducedSubcomplex

/-- Induced subcomplex `S_W \subset S` on a subset of vertices `W \subset V(S)` (Section 3.3). -/
def inducedSubcomplex {ι : Type*}
    (S : PreAbstractSimplicialComplex ι) (W : Set ι) : PreAbstractSimplicialComplex ι where
  faces := {σ : Finset ι | σ ∈ S ∧ (σ : Set ι) ⊆ W}
  isRelLowerSet_faces := by
    rintro σ ⟨hσS, hσW⟩
    exact ⟨(S.isRelLowerSet_faces hσS).1, fun {τ} hτσ hτ ↦
      ⟨(S.isRelLowerSet_faces hσS).2 hτσ hτ,
        Set.Subset.trans (Finset.coe_subset.mpr hτσ) hσW⟩⟩

/-- Membership characterization for `inducedSubcomplex`. -/
@[simp]
theorem mem_inducedSubcomplex {ι : Type*}
    {S : PreAbstractSimplicialComplex ι} {W : Set ι} {σ : Finset ι} :
    σ ∈ inducedSubcomplex S W ↔ σ ∈ S ∧ (σ : Set ι) ⊆ W :=
  Iff.rfl

/-- `inducedSubcomplex S W` is a subcomplex of `S`. -/
theorem inducedSubcomplex_le {ι : Type*}
    (S : PreAbstractSimplicialComplex ι) (W : Set ι) :
    inducedSubcomplex S W ≤ S :=
  fun _ hσ ↦ hσ.1

/-- Any subcomplex `T \le S` is contained in the induced subcomplex `S_{V(T)}`. -/
theorem le_inducedSubcomplex_vertexSet {ι : Type*}
    {S T : PreAbstractSimplicialComplex ι} (hTS : T ≤ S) :
    T ≤ inducedSubcomplex S (vertexSet T) :=
  fun _ hσ ↦ ⟨hTS hσ, fun _ hv ↦ mem_vertexSet_of_mem_face hσ hv⟩

/-- `S_{V(T)}` has the exact same vertex count `f_0(S_{V(T)}) = f_0(T)` as `T` whenever
`T \le S`. -/
theorem faceCount_zero_inducedSubcomplex_vertexSet {ι : Type*}
    {S T : PreAbstractSimplicialComplex ι} (hTS : T ≤ S) :
    (inducedSubcomplex S (vertexSet T)).faceCount 0 = T.faceCount 0 := by
  rw [PreAbstractSimplicialComplex.faceCount_def, PreAbstractSimplicialComplex.faceCount_def]
  congr 1
  ext σ
  simp only [Set.mem_ofPred_eq, inducedSubcomplex]
  change (σ ∈ S ∧ (σ : Set ι) ⊆ vertexSet T) ∧ σ.card = 1 ↔ σ ∈ T ∧ σ.card = 1
  refine ⟨fun ⟨⟨_, hσW⟩, hc⟩ ↦ ?_, fun ⟨hσT, hc⟩ ↦
    ⟨⟨hTS hσT, fun _ hv ↦ mem_vertexSet_of_mem_face hσT hv⟩, hc⟩⟩
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc
  exact ⟨hσW (Finset.mem_coe.mpr (Finset.mem_singleton_self v)), hc⟩

/-- For `T \le S`, `f_i(T) \le f_i(S_{V(T)})` for every dimension `i`. -/
theorem faceCount_le_faceCount_inducedSubcomplex {ι : Type*} [Finite ι]
    {S T : PreAbstractSimplicialComplex ι} (hTS : T ≤ S) (i : ℕ) :
    T.faceCount i ≤ (inducedSubcomplex S (vertexSet T)).faceCount i := by
  rw [PreAbstractSimplicialComplex.faceCount_def, PreAbstractSimplicialComplex.faceCount_def]
  exact Set.ncard_le_ncard
    (fun σ ⟨hσ, hc⟩ ↦ ⟨le_inducedSubcomplex_vertexSet hTS hσ, hc⟩) (Set.toFinite _)

/-- Monotonicity `\mu_i(T) \ge \mu_i(S_{V(T)})` for any `T \le S` (Section 3.3). -/
theorem densityInvariant_inducedSubcomplex_le {ι : Type*} [Finite ι]
    {S T : PreAbstractSimplicialComplex ι} (hTS : T ≤ S) (i : ℕ) :
    densityInvariant (inducedSubcomplex S (vertexSet T)) i ≤ densityInvariant T i := by
  have h0_eq := faceCount_zero_inducedSubcomplex_vertexSet hTS
  have hi_le := faceCount_le_faceCount_inducedSubcomplex hTS i
  rw [densityInvariant_def, densityInvariant_def, h0_eq]
  by_cases hTi : T.faceCount i = 0
  · simp [hTi]
  · have hSi : (inducedSubcomplex S (vertexSet T)).faceCount i ≠ 0 := by omega
    rw [ite_eq_right hSi, ite_eq_right hTi, EReal.coe_le_coe_iff]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hTi)) (Nat.cast_le.mpr hi_le)

/-- Inequality `\alpha_i / \mu_i(T) \le \alpha_i / \mu_i(S_{V(T)})` for `T \le S` and `a \ge 0`. -/
theorem densityRatioTerm_le_densityRatioTerm_inducedSubcomplex {ι : Type*} [Finite ι]
    {S T : PreAbstractSimplicialComplex ι} (hTS : T ≤ S) (i : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    densityRatioTerm T i a ≤ densityRatioTerm (inducedSubcomplex S (vertexSet T)) i a := by
  have h0_eq := faceCount_zero_inducedSubcomplex_vertexSet hTS
  have hi_le := faceCount_le_faceCount_inducedSubcomplex hTS i
  rw [densityRatioTerm_def, densityRatioTerm_def, h0_eq]
  by_cases hTi : T.faceCount i = 0
  · simp only [hTi, ↓reduceIte]
    by_cases hSi : (inducedSubcomplex S (vertexSet T)).faceCount i = 0
    · simp [hSi]
    · simp only [ite_eq_right hSi]
      positivity
  · have hSi : (inducedSubcomplex S (vertexSet T)).faceCount i ≠ 0 := by omega
    rw [ite_eq_right hTi, ite_eq_right hSi]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi_le) ha) (Nat.cast_nonneg _)

/-- Inclusion `\mu(S_{V(T)}) \subseteq \mu(T)` for any nonempty subcomplex `T \le S`. -/
theorem reducedDensityDomain_inducedSubcomplex_subset {ι : Type*} [Finite ι] (r : ℕ)
    {S T : PreAbstractSimplicialComplex ι} (hTS : T ≤ S) :
    reducedDensityDomain r (inducedSubcomplex S (vertexSet T)) ⊆ reducedDensityDomain r T := by
  intro β hβ
  refine ⟨hβ.1, lt_of_le_of_lt ?_ hβ.2⟩
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact densityRatioTerm_le_densityRatioTerm_inducedSubcomplex hTS i.succ (hβ.1 i)

/-- **Eq. (19)**: `\tilde{\mu}(S) = \bigcap_{W \subset V(S)} \mu(S_W)`, where
`W` ranges over all vertex subsets inducing a nonempty subcomplex `S_W`. -/
theorem reducedHereditaryDomain_eq_iInter_inducedSubcomplex {ι : Type*} [Finite ι] (r : ℕ)
    (S : PreAbstractSimplicialComplex ι) :
    reducedHereditaryDomain r S =
      ⋂ (W : Set ι) (_ : W ⊆ vertexSet S) (_ : 0 < (inducedSubcomplex S W).faceCount 0),
        reducedDensityDomain r (inducedSubcomplex S W) := by
  ext β
  simp only [mem_reducedHereditaryDomain, Set.mem_iInter]
  refine ⟨fun h W _ hW0 ↦ h (inducedSubcomplex S W) (inducedSubcomplex_le S W) hW0,
    fun h T hTS hT0 ↦ ?_⟩
  have hWsub : vertexSet T ⊆ vertexSet S := fun _ hv ↦ hTS hv
  have hW0 : 0 < (inducedSubcomplex S (vertexSet T)).faceCount 0 := by
    rwa [faceCount_zero_inducedSubcomplex_vertexSet hTS]
  exact reducedDensityDomain_inducedSubcomplex_subset r hTS (h (vertexSet T) hWsub hW0)

end InducedSubcomplex

/-! ### 3. Section 3.4: The Invariance Principle Corollary and Conjecture -/

section InvariancePrinciple

/-- Two multi-exponents `\alpha, \alpha' \in \mathbb{R}^{r+1}` lie on the same open ray starting
at the apex `(1, 0, \dots, 0)` if `\alpha' - e_0 = t (\alpha - e_0)` for some `t > 0`. -/
def OnRayFromApex {r : ℕ} (α α' : Fin (r + 1) → ℝ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ ∀ i : Fin (r + 1), α' i - apexPoint r i = t * (α i - apexPoint r i)

/-- When `\alpha_0 < 1` and `\alpha'_0 < 1`, lying on the same open ray from `(1, 0, \dots, 0)` is
equivalent to having the same reduced projection
`\mathrm{projectReduced}(\alpha) = \mathrm{projectReduced}(\alpha')`. -/
theorem onRayFromApex_iff_projectReduced_eq {r : ℕ} {α α' : Fin (r + 1) → ℝ}
    (h0 : α 0 < 1) (h0' : α' 0 < 1) :
    OnRayFromApex α α' ↔ projectReduced α = projectReduced α' := by
  have h1m : 0 < 1 - α 0 := sub_pos.mpr h0
  have h1m' : 0 < 1 - α' 0 := sub_pos.mpr h0'
  constructor
  · rintro ⟨t, ht, hray⟩
    have ht_eq : α' 0 - 1 = t * (α 0 - 1) := by simpa using hray 0
    have h1m_rel : 1 - α' 0 = t * (1 - α 0) := by linarith
    ext i
    have hi_eq : α' i.succ = t * α i.succ := by simpa using hray i.succ
    simp only [projectReduced_def, h1m_rel, hi_eq]
    field_simp [ht.ne', h1m.ne']
  · intro hproj
    refine ⟨(1 - α' 0) / (1 - α 0), div_pos h1m' h1m, fun j ↦ ?_⟩
    refine Fin.cases ?_ ?_ j
    · simp only [apexPoint_zero]
      field_simp [h1m.ne']
      ring
    · intro i
      have hi : (1 - α 0)⁻¹ * α i.succ = (1 - α' 0)⁻¹ * α' i.succ := congrFun hproj i
      have hi' : α' i.succ = (1 - α' 0) * ((1 - α 0)⁻¹ * α i.succ) := by
        rw [hi, mul_inv_cancel_left₀ h1m'.ne']
      simp only [apexPoint_succ, sub_zero, hi']
      ring

/-- Reduction to the hyperplane `\alpha_0 = 0` (`p_0 = 1`): the point
`\alpha' = (0, \alpha_1 / (1 - \alpha_0), \dots, \alpha_r / (1 - \alpha_0))` satisfies
`\alpha'_0 = 0`, `p'_0 = 1`, and lies on the same ray from `(1, 0, \dots, 0)` whenever
`\alpha_0 < 1`. -/
theorem onRayFromApex_embedReduced_projectReduced {r : ℕ} {α : Fin (r + 1) → ℝ}
    (h0 : α 0 < 1) :
    OnRayFromApex α (embedReduced r (projectReduced α)) ∧
      embedReduced r (projectReduced α) 0 = 0 := by
  refine ⟨(onRayFromApex_iff_projectReduced_eq h0 (by simp)).mpr ?_, rfl⟩
  ext i
  simp [projectReduced_def]

/-- **Boundary and exterior non-a.a.s. embeddability**: If `\alpha \in \mathbb{R}_{\ge 0}^{r+1}`
does not belong to the open hereditary domain `\tilde{\mathcal{M}}(S)` (including the boundary
`\overline{\tilde{\mathcal{M}}(S)} \setminus \tilde{\mathcal{M}}(S)`), then
`\mathbb{P}_r(S \hookrightarrow Y)` does not tend to `1`. -/
theorem not_tendsto_probEvent_isEmbeddable_one_of_notMem {ι : Type*} [Finite ι]
    {S : PreAbstractSimplicialComplex ι} (h0 : 0 < S.faceCount 0) {r : ℕ}
    (hdim : ∀ σ ∈ S, σ.card ≤ r + 1) {α : Fin (r + 1) → ℝ}
    (hα : ∀ i : Fin (r + 1), 0 ≤ α i)
    (hnot : α ∉ extendedHereditaryDomain r S) :
    ¬ Tendsto (fun n : ℕ ↦
      probEvent r n (expParam r n α) (fun Y ↦ IsEmbeddable S Y)) atTop (nhds 1) := by
  let _ := Fintype.ofFinite ι
  classical
  rw [mem_extendedHereditaryDomain] at hnot
  push Not at hnot
  obtain ⟨T, hTS, hT0, hTnot⟩ := hnot
  rw [mem_extendedDensityDomain] at hTnot
  have hTge : 1 ≤ ∑ i : Fin (r + 1), densityRatioTerm T i (α i) := by
    by_contra hlt
    exact hTnot ⟨hα, not_le.mp hlt⟩
  have hTdim : ∀ σ ∈ T, σ.card ≤ r + 1 := fun σ hσ ↦ hdim σ (hTS hσ)
  intro hS1
  have hT1 : Tendsto (fun n : ℕ ↦
      probEvent r n (expParam r n α) (fun Y ↦ IsEmbeddable T Y)) atTop (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hS1 tendsto_const_nhds
      (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun n ↦ ?_)
    · by_cases hn : 1 ≤ n
      · refine probEvent_mono (isProbParam_expParam hn hα) fun Y _ ⟨J, hinj, hmap⟩ ↦
          ⟨J, hinj.mono fun _ hv ↦ hTS hv, fun σ hσ ↦ hmap σ (hTS hσ)⟩
      · have hn0 : n = 0 := by omega
        subst hn0
        rw [probEvent_isEmbeddable_zero_eq_zero h0, probEvent_isEmbeddable_zero_eq_zero hT0]
    · by_cases hn : 1 ≤ n
      · exact probEvent_le_one (isProbParam_expParam hn hα) _
      · have hn0 : n = 0 := by omega
        subst hn0
        rw [probEvent_isEmbeddable_zero_eq_zero hT0]
        exact zero_le_one
  let c : Fin (r + 1) → ℝ := fun i ↦ (2 : ℝ) ^ (-α i)
  have hc : IsProbParam r c := fun i ↦
    ⟨Real.rpow_nonneg (by positivity) _,
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (hα i))⟩
  let δ : ℝ := ∏ i : Fin (r + 1), c i ^ T.faceCount i
  have hδ_pos : 0 < δ :=
    Finset.prod_pos fun i _ ↦ pow_pos (Real.rpow_pos_of_pos (by norm_num) _) _
  have hT1_even : Tendsto (fun k : ℕ ↦
      probEvent r (2 * k) (expParam r (2 * k) α) (fun Y ↦ IsEmbeddable T Y)) atTop (nhds 1) :=
    hT1.comp (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩)
  have hev1 : ∀ᶠ k : ℕ in atTop,
      (1 : ℝ) / 2 ≤ probEvent r k (expParam r k α) (fun Y ↦ IsEmbeddable T Y) :=
    hT1.eventually (Ici_mem_nhds (by norm_num))
  have hev2 : ∀ᶠ k : ℕ in atTop,
      1 - δ ^ 2 / 8 < probEvent r (2 * k) (expParam r (2 * k) α) (fun Y ↦ IsEmbeddable T Y) :=
    hT1_even.eventually (Ioi_mem_nhds (by nlinarith))
  obtain ⟨k, hk1, hhalf, hnear1⟩ :=
    ((eventually_ge_atTop 1).and (hev1.and hev2)).exists
  have h2k1 : 1 ≤ 2 * k := by omega
  have hp_mul : expParam r (2 * k) α = fun i ↦ c i * expParam r k α i := by
    ext i
    rw [expParam_def, expParam_def]
    dsimp only [c]
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (Nat.cast_nonneg k)]
  have hthin := probEvent_isEmbeddable_mul_ge (k := k) hT0
    (isProbParam_expParam hk1 hα) hc
  rw [← hp_mul] at hthin
  have hhalf_thin : δ / 2 ≤
      probEvent r k (expParam r (2 * k) α) (fun Y ↦ IsEmbeddable T Y) := by
    have : δ * ((1 : ℝ) / 2) ≤ δ * probEvent r k (expParam r k α) (fun Y ↦ IsEmbeddable T Y) :=
      mul_le_mul_of_nonneg_left hhalf hδ_pos.le
    linarith
  have hdisj_prob :
      probEvent r (2 * k) (expParam r (2 * k) α)
          (fun Y ↦ IsEmbeddable T (pullbackEmb (leftEmb k) Y) ∧
            IsEmbeddable T (pullbackEmb (rightEmb k) Y)) =
        (probEvent r k (expParam r (2 * k) α) (fun Y ↦ IsEmbeddable T Y)) ^ 2 := by
    rw [probEvent_pullback_left_and_right, sq]
  let X : PreAbstractSimplicialComplex (Fin (2 * k)) → ℝ := fun Y ↦
    ∑ j : vertexFinset T ↪ Fin (2 * k), if embedFromSubtype hT0 j ≤ Y then (1 : ℝ) else 0
  have hX_ge2 : ∀ Y : PreAbstractSimplicialComplex (Fin (2 * k)),
      IsEmbeddable T (pullbackEmb (leftEmb k) Y) ∧ IsEmbeddable T (pullbackEmb (rightEmb k) Y) →
        (2 : ℝ) ≤ X Y := by
    intro Y ⟨hL, hR⟩
    obtain ⟨jL, hjL⟩ := (isEmbeddable_iff_exists_subtype hT0 (pullbackEmb (leftEmb k) Y)).mp hL
    obtain ⟨jR, hjR⟩ := (isEmbeddable_iff_exists_subtype hT0 (pullbackEmb (rightEmb k) Y)).mp hR
    let j₁ : vertexFinset T ↪ Fin (2 * k) := jL.trans (leftEmb k)
    let j₂ : vertexFinset T ↪ Fin (2 * k) := jR.trans (rightEmb k)
    have hj12 : j₁ ≠ j₂ := by
      intro hEq
      have hne : (vertexFinset T).Nonempty :=
        Finset.card_pos.mp (by rw [card_vertexFinset]; exact hT0)
      obtain ⟨v, hv⟩ := hne
      have hvEq := congrArg (fun f : vertexFinset T ↪ Fin (2 * k) ↦ f ⟨v, hv⟩) hEq
      exact leftEmb_ne_rightEmb k (jL ⟨v, hv⟩) (jR ⟨v, hv⟩) hvEq
    have hj1_le : embedFromSubtype hT0 j₁ ≤ Y := by
      rintro τ ⟨σ, hσT, rfl⟩
      have h1 : σ.image (extendEmb hT0 jL) ∈ pullbackEmb (leftEmb k) Y := hjL ⟨σ, hσT, rfl⟩
      have himg : (σ.image (extendEmb hT0 jL)).map (leftEmb k) = σ.image (extendEmb hT0 j₁) := by
        ext x
        simp only [Finset.mem_map, Finset.mem_image]
        refine ⟨fun ⟨y, ⟨v, hv, hy⟩, hx⟩ ↦ ⟨v, hv, ?_⟩, fun ⟨v, hv, hx⟩ ↦ ⟨extendEmb hT0 jL v,
            ⟨v, hv, rfl⟩, ?_⟩⟩
        · have hv' : v ∈ vertexFinset T :=
            mem_vertexFinset_iff.mpr (mem_vertexSet_of_mem_face hσT hv)
          rw [extendEmb_apply_of_mem hT0 j₁ hv', ← hx, ← hy, extendEmb_apply_of_mem hT0 jL hv']
          rfl
        · have hv' : v ∈ vertexFinset T :=
            mem_vertexFinset_iff.mpr (mem_vertexSet_of_mem_face hσT hv)
          rw [← hx, extendEmb_apply_of_mem hT0 j₁ hv', extendEmb_apply_of_mem hT0 jL hv']
          rfl
      rw [← himg]; exact h1
    have hj2_le : embedFromSubtype hT0 j₂ ≤ Y := by
      rintro τ ⟨σ, hσT, rfl⟩
      have h2 : σ.image (extendEmb hT0 jR) ∈ pullbackEmb (rightEmb k) Y := hjR ⟨σ, hσT, rfl⟩
      have himg : (σ.image (extendEmb hT0 jR)).map (rightEmb k) = σ.image (extendEmb hT0 j₂) := by
        ext x
        simp only [Finset.mem_map, Finset.mem_image]
        refine ⟨fun ⟨y, ⟨v, hv, hy⟩, hx⟩ ↦ ⟨v, hv, ?_⟩, fun ⟨v, hv, hx⟩ ↦ ⟨extendEmb hT0 jR v,
            ⟨v, hv, rfl⟩, ?_⟩⟩
        · have hv' : v ∈ vertexFinset T :=
            mem_vertexFinset_iff.mpr (mem_vertexSet_of_mem_face hσT hv)
          rw [extendEmb_apply_of_mem hT0 j₂ hv', ← hx, ← hy, extendEmb_apply_of_mem hT0 jR hv']
          rfl
        · have hv' : v ∈ vertexFinset T :=
            mem_vertexFinset_iff.mpr (mem_vertexSet_of_mem_face hσT hv)
          rw [← hx, extendEmb_apply_of_mem hT0 j₂ hv', extendEmb_apply_of_mem hT0 jR hv']
          rfl
      rw [← himg]; exact h2
    have hsub : ({j₁, j₂} : Finset (vertexFinset T ↪ Fin (2 * k))) ⊆ Finset.univ :=
      Finset.subset_univ _
    have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun j _ _ ↦ by split_ifs <;> norm_num :
        ∀ j ∈ (Finset.univ : Finset (vertexFinset T ↪ Fin (2 * k))), j ∉ ({j₁, j₂} : Finset _) →
          (0 : ℝ) ≤ if embedFromSubtype hT0 j ≤ Y then 1 else 0)
    rw [Finset.sum_pair hj12, ite_eq_left hj1_le, ite_eq_left hj2_le] at hsum_le
    linarith
  have hprob_ge2 : δ ^ 2 / 4 ≤
      probEvent r (2 * k) (expParam r (2 * k) α) (fun Y ↦ (2 : ℝ) ≤ X Y) := by
    have hsq :
        δ ^ 2 / 4 ≤ (probEvent r k (expParam r (2 * k) α) (fun Y ↦ IsEmbeddable T Y)) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hhalf_thin 2
      linarith
    have hmono := probEvent_mono (isProbParam_expParam h2k1 hα) (fun Y _ hY ↦ hX_ge2 Y hY)
    rw [hdisj_prob] at hmono
    exact hsq.trans hmono
  have hsum_le_EX :
      probEvent r (2 * k) (expParam r (2 * k) α) (fun Y ↦ IsEmbeddable T Y) +
        probEvent r (2 * k) (expParam r (2 * k) α) (fun Y ↦ (2 : ℝ) ≤ X Y) ≤
        expectation r (2 * k) (expParam r (2 * k) α) X := by
    rw [probEvent_def, probEvent_def, expectation_def, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun Y _ ↦ ?_
    have hw := probWeight_nonneg (isProbParam_expParam h2k1 hα) Y.1
    have hpt : (if IsEmbeddable T Y.1 then (1 : ℝ) else 0) +
        (if (2 : ℝ) ≤ X Y.1 then (1 : ℝ) else 0) ≤ X Y.1 := by
      by_cases h2 : (2 : ℝ) ≤ X Y.1
      · by_cases h1 : IsEmbeddable T Y.1 <;> simp [h1, h2] <;> linarith
      · simp only [h2, ↓reduceIte, add_zero]
        by_cases h1 : IsEmbeddable T Y.1
        · rw [ite_eq_left h1]
          obtain ⟨j, hj⟩ := (isEmbeddable_iff_exists_subtype hT0 Y.1).mp h1
          have h1le := Finset.single_le_sum
            (f := fun j : vertexFinset T ↪ Fin (2 * k) ↦
              if embedFromSubtype hT0 j ≤ Y.1 then (1 : ℝ) else 0)
            (fun j _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ j)
          rw [ite_eq_left hj] at h1le
          exact h1le
        · rw [ite_eq_right h1]
          exact Finset.sum_nonneg fun j _ ↦ by split_ifs <;> norm_num
    have hlhs : Set.indicator {Y : SubcomplexSpace r (2 * k) | IsEmbeddable T Y.1}
          (fun Y ↦ probWeight r (2 * k) (expParam r (2 * k) α) Y.1) Y +
        Set.indicator {Y : SubcomplexSpace r (2 * k) | (2 : ℝ) ≤ X Y.1}
          (fun Y ↦ probWeight r (2 * k) (expParam r (2 * k) α) Y.1) Y =
        probWeight r (2 * k) (expParam r (2 * k) α) Y.1 *
          ((if IsEmbeddable T Y.1 then (1 : ℝ) else 0) +
            (if (2 : ℝ) ≤ X Y.1 then (1 : ℝ) else 0)) := by
      by_cases h1 : IsEmbeddable T Y.1 <;> by_cases h2 : (2 : ℝ) ≤ X Y.1 <;>
        simp [h1, h2]; ring
    rw [hlhs]
    exact mul_le_mul_of_nonneg_left hpt hw
  have hEX_le_one : expectation r (2 * k) (expParam r (2 * k) α) X ≤ 1 := by
    have hEX_eq : expectation r (2 * k) (expParam r (2 * k) α) X =
        (Fintype.card (vertexFinset T ↪ Fin (2 * k)) : ℝ) *
          ∏ i : Fin (r + 1), expParam r (2 * k) α i ^ T.faceCount i := by
      rw [expectation_sum]
      have hterm : ∀ j : vertexFinset T ↪ Fin (2 * k),
          expectation r (2 * k) (expParam r (2 * k) α)
            (fun Y ↦ if embedFromSubtype hT0 j ≤ Y then (1 : ℝ) else 0) =
            ∏ i : Fin (r + 1), expParam r (2 * k) α i ^ T.faceCount i := by
        intro j
        rw [← probEvent_embedFromSubtype_le hT0 hTdim (j := j), expectation_def, probEvent_def]
        refine Finset.sum_congr rfl fun Y _ ↦ ?_
        by_cases hY : embedFromSubtype hT0 j ≤ Y.1 <;> simp [hY]
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hEX_eq]
    have h2k_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2k_ge1 : (1 : ℝ) ≤ ((2 * k : ℕ) : ℝ) := Nat.one_le_cast.mpr h2k1
    have hcard_le : (Fintype.card (vertexFinset T ↪ Fin (2 * k)) : ℝ) ≤
        ((2 * k : ℕ) : ℝ) ^ T.faceCount 0 := by
      rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe, card_vertexFinset]
      exact_mod_cast Nat.descFactorial_le_pow (2 * k) (T.faceCount 0)
    have hprod_eq : (∏ i : Fin (r + 1), expParam r (2 * k) α i ^ T.faceCount i) =
        ((2 * k : ℕ) : ℝ) ^ (-∑ i : Fin (r + 1), α i * (T.faceCount i : ℝ)) := by
      have ht : ∀ i : Fin (r + 1),
          expParam r (2 * k) α i ^ T.faceCount i =
            ((2 * k : ℕ) : ℝ) ^ (-α i * (T.faceCount i : ℝ)) := fun i ↦ by
        rw [expParam_def, ← Real.rpow_natCast, ← Real.rpow_mul h2k_pos.le]
      simp_rw [ht, ← Real.rpow_sum_of_pos h2k_pos, neg_mul, Finset.sum_neg_distrib]
    have hexp_nonpos : (T.faceCount 0 : ℝ) +
        (-∑ i : Fin (r + 1), α i * (T.faceCount i : ℝ)) ≤ 0 := by
      have hsum_rel : (∑ i : Fin (r + 1), α i * (T.faceCount i : ℝ)) =
          (T.faceCount 0 : ℝ) * ∑ i : Fin (r + 1), densityRatioTerm T i (α i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ (faceCount_zero_mul_densityRatioTerm hT0 i (α i)).symm
      rw [hsum_rel]
      nlinarith [Nat.cast_nonneg (α := ℝ) (T.faceCount 0)]
    calc
      (Fintype.card (vertexFinset T ↪ Fin (2 * k)) : ℝ) *
          ∏ i : Fin (r + 1), expParam r (2 * k) α i ^ T.faceCount i
        ≤ ((2 * k : ℕ) : ℝ) ^ T.faceCount 0 *
            ∏ i : Fin (r + 1), expParam r (2 * k) α i ^ T.faceCount i :=
          mul_le_mul_of_nonneg_right hcard_le
            (Finset.prod_nonneg fun i _ ↦ pow_nonneg (isProbParam_expParam h2k1 hα i).1 _)
      _ = ((2 * k : ℕ) : ℝ) ^ ((T.faceCount 0 : ℝ) +
            (-∑ i : Fin (r + 1), α i * (T.faceCount i : ℝ))) := by
          rw [hprod_eq, ← Real.rpow_natCast, ← Real.rpow_add h2k_pos]
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h2k_ge1 hexp_nonpos
  nlinarith

/-- **Exact a.a.s. embeddability characterization**: For `\alpha \in \mathbb{R}_{\ge 0}^{r+1}`
and any finite nonempty complex `S` of dimension `\le r`, `S` embeds a.a.s. into
`Y \in Y_r(n, n^{-\alpha})` if and only if `\alpha \in \tilde{\mathcal{M}}(S)`. -/
theorem tendsto_probEvent_isEmbeddable_one_iff {ι : Type*} [Finite ι]
    {S : PreAbstractSimplicialComplex ι} (h0 : 0 < S.faceCount 0) {r : ℕ}
    (hdim : ∀ σ ∈ S, σ.card ≤ r + 1) {α : Fin (r + 1) → ℝ}
    (hα : ∀ i : Fin (r + 1), 0 ≤ α i) :
    Tendsto (fun n : ℕ ↦
      probEvent r n (expParam r n α) (fun Y ↦ IsEmbeddable S Y)) atTop (nhds 1) ↔
      α ∈ extendedHereditaryDomain r S :=
  ⟨fun h ↦ by
      by_contra hnot
      exact not_tendsto_probEvent_isEmbeddable_one_of_notMem h0 hdim hα hnot h,
    tendsto_probEvent_isEmbeddable_one h0 hdim⟩

/-- **Exact a.a.s. non-embeddability characterization**: For `\alpha \in \mathbb{R}_{\ge 0}^{r+1}`
and any finite nonempty complex `S` of dimension `\le r`, `S` fails to embed a.a.s. into
`Y \in Y_r(n, n^{-\alpha})` if and only if `\alpha \notin \overline{\tilde{\mathcal{M}}(S)}`. -/
theorem tendsto_probEvent_isEmbeddable_zero_iff {ι : Type*} [Finite ι]
    {S : PreAbstractSimplicialComplex ι} (h0 : 0 < S.faceCount 0) {r : ℕ}
    (hdim : ∀ σ ∈ S, σ.card ≤ r + 1) {α : Fin (r + 1) → ℝ}
    (hα : ∀ i : Fin (r + 1), 0 ≤ α i) :
    Tendsto (fun n : ℕ ↦
      probEvent r n (expParam r n α) (fun Y ↦ IsEmbeddable S Y)) atTop (nhds 0) ↔
      α ∉ closure (extendedHereditaryDomain r S) :=
  ⟨fun h hmem ↦ not_tendsto_probEvent_isEmbeddable_zero_of_mem_closure h0 hdim hmem h,
    (containment_summary h0 hdim).2 hα⟩

/-- **Corollary 3.6 (Unconditional Invariance Principle for Embeddability, Section 3.4)**:
If `\alpha, \alpha' \in \mathbb{R}_{\ge 0}^{r+1}` lie on an open ray from `(1, 0, \dots, 0)` with
`\alpha_0, \alpha'_0 < 1` (equivalently
`\mathrm{projectReduced}(\alpha) = \mathrm{projectReduced}(\alpha')`), then `\alpha` and `\alpha'`
belong to the same threshold domains `\tilde{\mathcal{M}}(S)` and
`\overline{\tilde{\mathcal{M}}(S)}` and have unconditionally identical a.a.s. embeddability and
non-embeddability properties (including on the boundary
`\overline{\tilde{\mathcal{M}}(S)} \setminus \tilde{\mathcal{M}}(S)`) for every fixed finite
nonempty simplicial complex `S` of dimension `\le r`. -/
theorem invariance_principle_embeddability {ι : Type*} [Finite ι]
    {S : PreAbstractSimplicialComplex ι} (h0 : 0 < S.faceCount 0) {r : ℕ}
    (hdim : ∀ σ ∈ S, σ.card ≤ r + 1) {α α' : Fin (r + 1) → ℝ}
    (hα : ∀ i : Fin (r + 1), 0 ≤ α i) (hα' : ∀ i : Fin (r + 1), 0 ≤ α' i)
    (hα0 : α 0 < 1) (hα'0 : α' 0 < 1)
    (hray : OnRayFromApex α α') :
    (α ∈ extendedHereditaryDomain r S ↔ α' ∈ extendedHereditaryDomain r S) ∧
    (α ∈ closure (extendedHereditaryDomain r S) ↔
      α' ∈ closure (extendedHereditaryDomain r S)) ∧
    (Tendsto (fun n : ℕ ↦
        probEvent r n (expParam r n α) (fun Y ↦ IsEmbeddable S Y)) atTop (nhds 1) ↔
      Tendsto (fun n : ℕ ↦
        probEvent r n (expParam r n α') (fun Y ↦ IsEmbeddable S Y)) atTop (nhds 1)) ∧
    (Tendsto (fun n : ℕ ↦
        probEvent r n (expParam r n α) (fun Y ↦ IsEmbeddable S Y)) atTop (nhds 0) ↔
      Tendsto (fun n : ℕ ↦
        probEvent r n (expParam r n α') (fun Y ↦ IsEmbeddable S Y)) atTop (nhds 0)) := by
  have hproj : projectReduced α = projectReduced α' :=
    (onRayFromApex_iff_projectReduced_eq hα0 hα'0).mp hray
  have hdom : α ∈ extendedHereditaryDomain r S ↔ α' ∈ extendedHereditaryDomain r S := by
    rw [mem_extendedHereditaryDomain_iff_mem_reducedHereditaryDomain h0,
      mem_extendedHereditaryDomain_iff_mem_reducedHereditaryDomain h0, hproj]
    exact ⟨fun ⟨_, _, h⟩ ↦ ⟨hα' 0, hα'0, h⟩, fun ⟨_, _, h⟩ ↦ ⟨hα 0, hα0, h⟩⟩
  have hclos : α ∈ closure (extendedHereditaryDomain r S) ↔
      α' ∈ closure (extendedHereditaryDomain r S) := by
    have h1m : 0 < 1 - α 0 := sub_pos.mpr hα0
    have h1m' : 0 < 1 - α' 0 := sub_pos.mpr hα'0
    simp only [closure_extendedHereditaryDomain r h0, Set.mem_iInter,
      closure_extendedDensityDomain]
    refine ⟨fun h T hTS hT0 ↦ ⟨hα', ?_⟩, fun h T hTS hT0 ↦ ⟨hα, ?_⟩⟩
    · have hT := (h T hTS hT0).2
      rw [Fin.sum_univ_succ] at hT ⊢
      simp only [Fin.val_zero] at hT ⊢
      have hterm0 : densityRatioTerm T 0 (α 0) = α 0 := by
        simp only [densityRatioTerm_def, ite_eq_right hT0.ne']
        have hT0' : (T.faceCount 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT0.ne'
        field_simp [hT0']
      have hterm0' : densityRatioTerm T 0 (α' 0) = α' 0 := by
        simp only [densityRatioTerm_def, ite_eq_right hT0.ne']
        have hT0' : (T.faceCount 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT0.ne'
        field_simp [hT0']
      rw [hterm0] at hT
      rw [hterm0']
      have hsum_rel : (∑ i : Fin r, densityRatioTerm T i.succ (α' i.succ)) =
          ((1 - α' 0) / (1 - α 0)) * ∑ i : Fin r, densityRatioTerm T i.succ (α i.succ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : (1 - α 0)⁻¹ * α i.succ = (1 - α' 0)⁻¹ * α' i.succ := congrFun hproj i
        have hi' : α' i.succ = ((1 - α' 0) / (1 - α 0)) * α i.succ := by
          calc
            α' i.succ = (1 - α' 0) * ((1 - α' 0)⁻¹ * α' i.succ) :=
              (mul_inv_cancel_left₀ h1m'.ne' _).symm
            _ = (1 - α' 0) * ((1 - α 0)⁻¹ * α i.succ) := by rw [← hi]
            _ = ((1 - α' 0) / (1 - α 0)) * α i.succ := by ring
        rw [hi', densityRatioTerm_mul]
      rw [hsum_rel]
      have hle : ∑ i : Fin r, densityRatioTerm T i.succ (α i.succ) ≤ 1 - α 0 := by linarith
      have hmul := mul_le_mul_of_nonneg_left hle (div_nonneg h1m'.le h1m.le)
      have hcancel : ((1 - α' 0) / (1 - α 0)) * (1 - α 0) = 1 - α' 0 :=
        div_mul_cancel₀ _ h1m.ne'
      linarith
    · have hT := (h T hTS hT0).2
      rw [Fin.sum_univ_succ] at hT ⊢
      simp only [Fin.val_zero] at hT ⊢
      have hterm0 : densityRatioTerm T 0 (α 0) = α 0 := by
        simp only [densityRatioTerm_def, ite_eq_right hT0.ne']
        have hT0' : (T.faceCount 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT0.ne'
        field_simp [hT0']
      have hterm0' : densityRatioTerm T 0 (α' 0) = α' 0 := by
        simp only [densityRatioTerm_def, ite_eq_right hT0.ne']
        have hT0' : (T.faceCount 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT0.ne'
        field_simp [hT0']
      rw [hterm0'] at hT
      rw [hterm0]
      have hsum_rel : (∑ i : Fin r, densityRatioTerm T i.succ (α i.succ)) =
          ((1 - α 0) / (1 - α' 0)) * ∑ i : Fin r, densityRatioTerm T i.succ (α' i.succ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : (1 - α 0)⁻¹ * α i.succ = (1 - α' 0)⁻¹ * α' i.succ := congrFun hproj i
        have hi' : α i.succ = ((1 - α 0) / (1 - α' 0)) * α' i.succ := by
          calc
            α i.succ = (1 - α 0) * ((1 - α 0)⁻¹ * α i.succ) :=
              (mul_inv_cancel_left₀ h1m.ne' _).symm
            _ = (1 - α 0) * ((1 - α' 0)⁻¹ * α' i.succ) := by rw [hi]
            _ = ((1 - α 0) / (1 - α' 0)) * α' i.succ := by ring
        rw [hi', densityRatioTerm_mul]
      rw [hsum_rel]
      have hle : ∑ i : Fin r, densityRatioTerm T i.succ (α' i.succ) ≤ 1 - α' 0 := by linarith
      have hmul := mul_le_mul_of_nonneg_left hle (div_nonneg h1m.le h1m'.le)
      have hcancel : ((1 - α 0) / (1 - α' 0)) * (1 - α' 0) = 1 - α 0 :=
        div_mul_cancel₀ _ h1m'.ne'
      linarith
  refine ⟨hdom, hclos, ?_, ?_⟩
  · rw [tendsto_probEvent_isEmbeddable_one_iff h0 hdim hα,
      tendsto_probEvent_isEmbeddable_one_iff h0 hdim hα']
    exact hdom
  · rw [tendsto_probEvent_isEmbeddable_zero_iff h0 hdim hα,
      tendsto_probEvent_isEmbeddable_zero_iff h0 hdim hα']
    exact not_congr hclos

/-- A property `P` of finite simplicial complexes is **active-vertex-support simplicial
isomorphism invariant** if `P K₁ ↔ P K₂` whenever there is a face-preserving bijection
`e : vertexSet K₁ ≃ vertexSet K₂` between the active vertex sets of `K₁` and `K₂` (regardless
of the ambient vertex universe sizes `n₁` and `n₂`). -/
def IsSimplicialIsoInvariant
    (P : ∀ {n : ℕ}, PreAbstractSimplicialComplex (Fin n) → Prop) : Prop :=
  ∀ {n₁ n₂ : ℕ} (K₁ : PreAbstractSimplicialComplex (Fin n₁))
    (K₂ : PreAbstractSimplicialComplex (Fin n₂))
    (e : vertexSet K₁ ≃ vertexSet K₂),
    (∀ σ : Finset (vertexSet K₁),
      σ.map (Function.Embedding.subtype _) ∈ K₁ ↔
        (σ.map e.toEmbedding).map (Function.Embedding.subtype _) ∈ K₂) →
    (P K₁ ↔ P K₂)

/-- **Section 3.4 Invariance Principle predicate**: An active-vertex-support simplicial
isomorphism-invariant property `P` satisfies the Costa–Farber Invariance Principle in dimension
`r` if its a.a.s. occurrence in `Y_r(n, n^{-\alpha})` is invariant along every open ray from
`(1, 0, \dots, 0)` with `\alpha_0 < 1`. -/
def SatisfiesInvariancePrinciple (r : ℕ)
    (P : ∀ {n : ℕ}, PreAbstractSimplicialComplex (Fin n) → Prop) : Prop :=
  IsSimplicialIsoInvariant P ∧
    ∀ (α α' : Fin (r + 1) → ℝ),
      (∀ i : Fin (r + 1), 0 ≤ α i) → (∀ i : Fin (r + 1), 0 ≤ α' i) →
      α 0 < 1 → α' 0 < 1 → OnRayFromApex α α' →
      (Tendsto (fun n : ℕ ↦ probEvent r n (expParam r n α) P) atTop (nhds 1) ↔
        Tendsto (fun n : ℕ ↦ probEvent r n (expParam r n α') P) atTop (nhds 1))

/-- Embeddability of a fixed nonempty simplicial complex `S` is active-vertex-support simplicial
isomorphism invariant (independent of the ambient vertex universe `Fin n`). -/
theorem isSimplicialIsoInvariant_isEmbeddable {ι : Type*}
    {S : PreAbstractSimplicialComplex ι} (h0 : 0 < S.faceCount 0) :
    IsSimplicialIsoInvariant (fun {n} (K : PreAbstractSimplicialComplex (Fin n)) ↦
      IsEmbeddable S K) := by
  classical
  have hSne : (vertexSet S).Nonempty := by
    rw [PreAbstractSimplicialComplex.faceCount_def] at h0
    obtain ⟨σ, hσ, hc⟩ := Set.nonempty_of_ncard_ne_zero h0.ne'
    obtain ⟨v₀, rfl⟩ := Finset.card_eq_one.mp hc
    exact ⟨v₀, hσ⟩
  obtain ⟨v₀, hv₀⟩ := hSne
  have hdir : ∀ {n₁ n₂ : ℕ} (K₁ : PreAbstractSimplicialComplex (Fin n₁))
      (K₂ : PreAbstractSimplicialComplex (Fin n₂)) (e : vertexSet K₁ ≃ vertexSet K₂),
      (∀ σ : Finset (vertexSet K₁),
        σ.map (Function.Embedding.subtype _) ∈ K₁ ↔
          (σ.map e.toEmbedding).map (Function.Embedding.subtype _) ∈ K₂) →
      IsEmbeddable S K₁ → IsEmbeddable S K₂ := by
    intro n₁ n₂ K₁ K₂ e he ⟨J, hinj, hmap⟩
    have hJv₀ : J v₀ ∈ vertexSet K₁ := by
      change ({J v₀} : Finset (Fin n₁)) ∈ K₁
      simpa using hmap {v₀} hv₀
    let d₀ : Fin n₂ := (e ⟨J v₀, hJv₀⟩).1
    let J' : ι → Fin n₂ := fun v ↦
      if hv : J v ∈ vertexSet K₁ then (e ⟨J v, hv⟩).1 else d₀
    refine ⟨J', fun v₁ hv₁ v₂ hv₂ hEq ↦ ?_, fun σ hσ ↦ ?_⟩
    · have h1 : J v₁ ∈ vertexSet K₁ := by
        change ({J v₁} : Finset (Fin n₁)) ∈ K₁
        simpa using hmap {v₁} hv₁
      have h2 : J v₂ ∈ vertexSet K₁ := by
        change ({J v₂} : Finset (Fin n₁)) ∈ K₁
        simpa using hmap {v₂} hv₂
      dsimp only [J'] at hEq
      rw [dite_eq_left h1, dite_eq_left h2] at hEq
      have heq_sub : (⟨J v₁, h1⟩ : vertexSet K₁) = ⟨J v₂, h2⟩ := e.injective (Subtype.ext hEq)
      exact hinj hv₁ hv₂ (congrArg Subtype.val heq_sub)
    · have hσK₁ : σ.image J ∈ K₁ := hmap σ hσ
      let σ_sub : Finset (vertexSet K₁) :=
        σ.attach.image fun v ↦
          ⟨J v.1, mem_vertexSet_of_mem_face hσK₁ (Finset.mem_image_of_mem J v.2)⟩
      have hmap1 : σ_sub.map (Function.Embedding.subtype _) = σ.image J := by
        ext x
        simp only [σ_sub, Finset.mem_map, Finset.mem_image, Finset.mem_attach, true_and,
          Function.Embedding.coe_subtype]
        constructor
        · rintro ⟨_, ⟨⟨v, hv⟩, rfl⟩, rfl⟩
          exact ⟨v, hv, rfl⟩
        · rintro ⟨v, hv, rfl⟩
          have hvK₁ : J v ∈ vertexSet K₁ :=
            mem_vertexSet_of_mem_face hσK₁ (Finset.mem_image_of_mem J hv)
          exact ⟨⟨J v, hvK₁⟩, ⟨⟨v, hv⟩, rfl⟩, rfl⟩
      have hmap2 :
          (σ_sub.map e.toEmbedding).map (Function.Embedding.subtype _) = σ.image J' := by
        ext y
        simp only [σ_sub, Finset.mem_map, Finset.mem_image, Finset.mem_attach, true_and,
          Function.Embedding.coe_subtype, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨_, ⟨_, ⟨⟨v, hv⟩, rfl⟩, rfl⟩, rfl⟩
          refine ⟨v, hv, ?_⟩
          dsimp only [J']
          rw [dite_eq_left (mem_vertexSet_of_mem_face hσK₁ (Finset.mem_image_of_mem J hv))]
        · rintro ⟨v, hv, rfl⟩
          have hvK₁ : J v ∈ vertexSet K₁ :=
            mem_vertexSet_of_mem_face hσK₁ (Finset.mem_image_of_mem J hv)
          refine ⟨e ⟨J v, hvK₁⟩, ⟨⟨J v, hvK₁⟩, ⟨⟨v, hv⟩, rfl⟩, rfl⟩, ?_⟩
          dsimp only [J']
          rw [dite_eq_left hvK₁]
      rw [← hmap2]
      exact (he σ_sub).mp (hmap1.symm ▸ hσK₁)
  intro n₁ n₂ K₁ K₂ e he
  refine ⟨hdir K₁ K₂ e he, hdir K₂ K₁ e.symm (fun τ ↦ ?_)⟩
  have hinv := he (τ.map e.symm.toEmbedding)
  have hcancel : (τ.map e.symm.toEmbedding).map e.toEmbedding = τ := by
    ext x; simp
  rw [hcancel] at hinv
  exact hinv.symm

/-- **Corollary 3.6 as an instance of the Section 3.4 Invariance Principle**: Every fixed finite
nonempty simplicial complex `S` of dimension `\le r` satisfies `SatisfiesInvariancePrinciple r`
for embeddability `IsEmbeddable S`. -/
theorem satisfiesInvariancePrinciple_isEmbeddable {ι : Type*} [Finite ι]
    {S : PreAbstractSimplicialComplex ι} (h0 : 0 < S.faceCount 0) {r : ℕ}
    (hdim : ∀ σ ∈ S, σ.card ≤ r + 1) :
    SatisfiesInvariancePrinciple r
      (fun {n} (K : PreAbstractSimplicialComplex (Fin n)) ↦ IsEmbeddable S K) :=
  ⟨isSimplicialIsoInvariant_isEmbeddable h0, fun _ _ hα hα' hα0 hα'0 hray ↦
    (invariance_principle_embeddability h0 hdim hα hα' hα0 hα'0 hray).2.2.1⟩

end InvariancePrinciple

end

end Papers.arxiv_1412_5805
