module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Costa, M. Farber, "Random Simplicial
   Complexes", arXiv:1412.5805 (v2), https://arxiv.org/abs/1412.5805. Public domain dedication
   under CC Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1412_5805.Balanced
public import Papers.arxiv_1412_5805.SecondMoment

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dimension of a Random Simplicial Complex

Formalization of Section 5 (`Dimension of a random simplicial complex`, including Eq. (29),
thresholds `D_s(\alpha)`, monotonicity Eq. (31), Corollary 5.1, and the two-parameter
specialization `(\alpha_1, \alpha_2)`) of A. Costa and M. Farber, *Random Simplicial Complexes*
(`arXiv:1412.5805v2`, 2015).

## Main declarations

- `Papers.«arxiv-1412.5805».stdSimplex`, `Papers.«arxiv-1412.5805».isStrictlyBalanced_stdSimplex`,
  `Papers.«arxiv-1412.5805».stdSimplex_densityInvariant`: the standard `s`-simplex, its strict
  balancedness via Lemma 4.7, and its density invariants `\mu_i(\Delta^s)`.
- `Papers.«arxiv-1412.5805».dim_ge_iff_isEmbeddable_stdSimplex`: equivalence between
  `\dim Y \ge s` and simplicial embeddability of `\Delta^s` into `Y`.
- `Papers.«arxiv-1412.5805».dimThreshold`, `Papers.«arxiv-1412.5805».dimThreshold_mono`:
  threshold functions `D_s(\alpha)` and monotonicity (Eq. (31)).
- `Papers.«arxiv-1412.5805».tendsto_probEvent_dim_ge`,
  `Papers.«arxiv-1412.5805».tendsto_probEvent_dim_lt`,
  `Papers.«arxiv-1412.5805».dimExactDomain`, `Papers.«arxiv-1412.5805».convex_dimExactDomain`,
  `Papers.«arxiv-1412.5805».tendsto_probEvent_dim_eq`: Corollary 5.1 (parts 1, 2, 3).
- `Papers.«arxiv-1412.5805».twoParamAlpha`,
  `Papers.«arxiv-1412.5805».tendsto_probEvent_dim_eq_twoParam`:
  the two-parameter specialization `\alpha_0 = \alpha_3 = \dots = \alpha_r = 0` for
  `\dim Y \in \{1, 2, 3, 4\}`.

## Source correspondence

- Eq. (29) (`multiparameter2a.tex`, lines 749–760):
  `stdSimplex`, `isStrictlyBalanced_stdSimplex`, `stdSimplex_densityInvariant`,
  `mem_extendedDensityDomain_stdSimplex_iff`.
- Eq. (31) (`multiparameter2a.tex`, lines 761–777):
  `dimThreshold`, `dimThreshold_mono`, `dimThreshold_zero`..`dimThreshold_three`.
- Corollary 5.1 (`multiparameter2a.tex`, lines 789–835):
  `tendsto_probEvent_dim_ge`, `tendsto_probEvent_dim_lt`, `dimExactDomain`,
  `convex_dimExactDomain`, `tendsto_probEvent_dim_eq`, `tendsto_probEvent_dim_eq_twoParam`.
-/

namespace Papers.arxiv_1412_5805

open Filter Topology

@[expose] public section

/-! ### 1. Standard simplex `\Delta^s`: strict balance, density invariants, and dimension -/

section StandardSimplex

/-- The standard `s`-dimensional abstract simplex on `Fin (s + 1)`, consisting of all nonempty
subsets of `Fin (s + 1)` (Section 5). -/
def stdSimplex (s : ℕ) : PreAbstractSimplicialComplex (Fin (s + 1)) :=
  PreAbstractSimplicialComplex.simplex (Finset.univ : Finset (Fin (s + 1)))

@[simp]
theorem mem_stdSimplex_iff (s : ℕ) (σ : Finset (Fin (s + 1))) :
    σ ∈ stdSimplex s ↔ σ.Nonempty := by
  simp only [stdSimplex, PreAbstractSimplicialComplex.simplex_univ]
  rfl

/-- The `i`-dimensional face count of `\Delta^s` is `\binom{s+1}{i+1}`. -/
theorem faceCount_stdSimplex (s i : ℕ) :
    (stdSimplex s).faceCount i = (s + 1).choose (i + 1) := by
  rw [PreAbstractSimplicialComplex.faceCount_def]
  have hset : {σ : Finset (Fin (s + 1)) | σ ∈ stdSimplex s ∧ σ.card = i + 1} =
      ↑((Finset.univ : Finset (Fin (s + 1))).powersetCard (i + 1)) := by
    ext σ
    simp only [Set.mem_ofPred_eq, mem_stdSimplex_iff, Finset.mem_coe, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    exact ⟨fun ⟨_, hc⟩ ↦ hc, fun hc ↦ ⟨Finset.card_pos.mp (by omega), hc⟩⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- In `\Delta^s`, every `i`-dimensional simplex (`i < s`) has degree `s - i`. -/
theorem simplexDegree_stdSimplex {s i : ℕ} (hi : i < s)
    {σ : Finset (Fin (s + 1))} (hcard : σ.card = i + 1) :
    simplexDegree (stdSimplex s) σ = s - i := by
  rw [simplexDegree_def]
  have himg : {τ : Finset (Fin (s + 1)) | τ ∈ stdSimplex s ∧ τ.card = σ.card + 1 ∧ σ ⊆ τ} =
      (fun x : Fin (s + 1) ↦ insert x σ) '' ↑(Finset.univ \ σ) := by
    ext τ
    simp only [Set.mem_ofPred_eq, mem_stdSimplex_iff, hcard, Finset.mem_coe, Set.mem_image,
      Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, hcτ, hστ⟩
      have hdiff : (τ \ σ).card = 1 := by
        rw [Finset.card_sdiff_of_subset hστ, hcτ, hcard]; omega
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hdiff
      have hx_mem : x ∈ τ \ σ := hx ▸ Finset.mem_singleton_self x
      rw [Finset.mem_sdiff] at hx_mem
      refine ⟨x, hx_mem.2, Finset.eq_of_subset_of_card_le ?_ ?_⟩
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hyσ
        · exact hx_mem.1
        · exact hστ hyσ
      · rw [hcτ, Finset.card_insert_of_notMem hx_mem.2, hcard]
    · rintro ⟨x, hx_not, rfl⟩
      exact ⟨Finset.insert_nonempty x σ,
        by rw [Finset.card_insert_of_notMem hx_not, hcard],
        Finset.subset_insert x σ⟩
  have hinj : Set.InjOn (fun x : Fin (s + 1) ↦ insert x σ) ↑(Finset.univ \ σ) := by
    intro x₁ hx₁ x₂ hx₂ heq
    rw [Finset.mem_coe, Finset.mem_sdiff] at hx₁ hx₂
    have hmem : x₁ ∈ insert x₂ σ := by
      have h1 : x₁ ∈ insert x₁ σ := Finset.mem_insert_self x₁ σ
      change insert x₁ σ = insert x₂ σ at heq
      rwa [heq] at h1
    rcases Finset.mem_insert.mp hmem with rfl | hσ
    · rfl
    · exact (hx₁.2 hσ).elim
  rw [himg, hinj.ncard_image, Set.ncard_coe_finset,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hcard]
  omega

/-- By Lemma 4.7, the standard `s`-simplex `\Delta^s` (`1 \le s`) is strictly balanced. -/
theorem isStrictlyBalanced_stdSimplex {s : ℕ} (hs : 1 ≤ s) :
    IsStrictlyBalanced s (stdSimplex s) := by
  refine strictlyBalanced_of_regular hs
    (fun σ _ ↦ (Finset.card_le_univ σ).trans_eq (Fintype.card_fin (s + 1)))
    (by rw [faceCount_stdSimplex, Nat.choose_self]; decide)
    ?_ (fun i ↦ s - i) (fun i hi _ _ hcard ↦ simplexDegree_stdSimplex hi hcard)
  rw [PreAbstractSimplicialComplex.isConnected_iff_oneSkeleton_reachable]
  refine ⟨?_, fun u _ v _ ↦ ?_⟩
  · intro hbot
    have h0 : ({0} : Finset (Fin (s + 1))) ∈ stdSimplex s :=
      (mem_stdSimplex_iff s _).mpr (Finset.singleton_nonempty 0)
    rw [hbot] at h0
    exact h0.elim
  · by_cases huv : u = v
    · subst huv; exact SimpleGraph.Reachable.refl u
    · exact SimpleGraph.Adj.reachable
        (PreAbstractSimplicialComplex.oneSkeleton_adj.mpr
          ⟨huv, (mem_stdSimplex_iff s _).mpr (Finset.insert_nonempty u {v})⟩)

/-- Density invariants of the standard `s`-simplex (Section 5):
`\mu_i(\Delta^s) = (s + 1) / \binom{s+1}{i+1}` for `0 \le i \le s`, and `\infty` for `i > s`. -/
theorem stdSimplex_densityInvariant (s i : ℕ) :
    densityInvariant (stdSimplex s) i =
      if i ≤ s then (((s + 1 : ℝ) / ((s + 1).choose (i + 1) : ℝ) : ℝ) : EReal) else ⊤ := by
  rw [densityInvariant_def, faceCount_stdSimplex, faceCount_stdSimplex, Nat.choose_one_right]
  by_cases his : i ≤ s
  · have hpos : 0 < (s + 1).choose (i + 1) := Nat.choose_pos (by omega)
    rw [ite_eq_right hpos.ne', ite_eq_left his]
    push_cast
    rfl
  · have hzero : (s + 1).choose (i + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [ite_eq_left hzero, ite_eq_right his]

/-- A simplicial complex `Y` has dimension `\ge s` if and only if the standard `s`-simplex
embeds simplicially into `Y` (Section 5). -/
theorem dim_ge_iff_isEmbeddable_stdSimplex {ι : Type*} [DecidableEq ι]
    (Y : PreAbstractSimplicialComplex ι) (s : ℕ) :
    (s : WithBot ℕ∞) ≤ Y.dimension ↔ IsEmbeddable (stdSimplex s) Y := by
  constructor
  · intro hdim
    have hex : ∃ σ ∈ Y, s + 1 ≤ σ.card := by
      by_contra hall
      push Not at hall
      cases s with
      | zero =>
        have hemp : Y = ⊥ := by
          ext σ
          refine ⟨fun hσ ↦ ?_, fun hσ ↦ hσ.elim⟩
          have hc := hall σ hσ
          have hpos := Finset.card_pos.mpr (Y.isRelLowerSet_faces hσ).1
          omega
        rw [hemp, PreAbstractSimplicialComplex.dimension_bot] at hdim
        exact not_le_of_gt (WithBot.bot_lt_coe (0 : ℕ∞)) hdim
      | succ k =>
        have hle : Y.dimension ≤ ((k : ℕ∞) : WithBot ℕ∞) := by
          rw [PreAbstractSimplicialComplex.dimension_le_iff]
          intro σ hσ
          have hc := hall σ hσ
          exact WithBot.coe_le_coe.mpr (Nat.cast_le.mpr (by omega))
        have hlt : Y.dimension < (((k + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) :=
          lt_of_le_of_lt hle (WithBot.coe_lt_coe.mpr (Nat.cast_lt.mpr (by omega)))
        exact not_lt_of_ge hdim hlt
    obtain ⟨σ, hσY, hcσ⟩ := hex
    obtain ⟨τ, hτσ, hcτ⟩ := Finset.exists_subset_card_eq (s := σ) (n := s + 1) (by omega)
    have hτY : τ ∈ Y := (Y.isRelLowerSet_faces hσY).2 hτσ (Finset.card_pos.mp (by omega))
    let e : Fin (s + 1) ≃ τ := Fintype.equivOfCardEq (by simp [hcτ])
    refine ⟨fun x ↦ (e x).1, fun x _ y _ hxy ↦ e.injective (Subtype.ext hxy), fun ρ hρ ↦ ?_⟩
    have hsub : ρ.image (fun x ↦ (e x).1) ⊆ τ := by
      intro y hy
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
      exact (e x).2
    have hne : (ρ.image (fun x ↦ (e x).1)).Nonempty :=
      Finset.Nonempty.image ((mem_stdSimplex_iff s ρ).mp hρ) _
    exact (Y.isRelLowerSet_faces hτY).2 hsub hne
  · rintro ⟨f, hf_inj, hf_map⟩
    let τ : Finset ι := (Finset.univ : Finset (Fin (s + 1))).image f
    have hτY : τ ∈ Y := hf_map _ ((mem_stdSimplex_iff s _).mpr Finset.univ_nonempty)
    have hcτ : τ.card = s + 1 := by
      rw [Finset.card_image_of_injective _ (fun x y hxy ↦ hf_inj
        ((mem_stdSimplex_iff s _).mpr (Finset.singleton_nonempty x))
        ((mem_stdSimplex_iff s _).mpr (Finset.singleton_nonempty y)) hxy),
        Finset.card_univ, Fintype.card_fin]
    have hle := PreAbstractSimplicialComplex.le_dimension hτY
    rw [hcτ] at hle
    simpa using hle

end StandardSimplex

/-! ### 2. Threshold quantities `D_s(\alpha)` and monotonicity (Eq. (31)) -/

section Thresholds

/-- The dimension threshold quantity
`D_s(\alpha) = \sum_{i=0}^r \frac{\binom{s+1}{i+1}}{s+1} \alpha_i` (Section 5). -/
noncomputable def dimThreshold (r : ℕ) (α : Fin (r + 1) → ℝ) (s : ℕ) : ℝ :=
  ∑ i : Fin (r + 1), (((s + 1).choose ((i : ℕ) + 1) : ℝ) / (s + 1 : ℝ)) * α i

/-- Definitional unfolding of `dimThreshold`. -/
theorem dimThreshold_def (r : ℕ) (α : Fin (r + 1) → ℝ) (s : ℕ) :
    dimThreshold r α s =
      ∑ i : Fin (r + 1), (((s + 1).choose ((i : ℕ) + 1) : ℝ) / (s + 1 : ℝ)) * α i :=
  rfl

/-- Since `\binom{s+1}{i+1} = 0` for `i > s`, when `s \le r` the sum for `D_s(\alpha)` truncates at
`i = s`. -/
theorem dimThreshold_eq_sum_range_succ {r s : ℕ} (hs : s ≤ r) (α : Fin (r + 1) → ℝ) :
    dimThreshold r α s =
      ∑ i ∈ Finset.range (s + 1),
        (((s + 1).choose (i + 1) : ℝ) / (s + 1 : ℝ)) *
          (if h : i < r + 1 then α ⟨i, h⟩ else 0) := by
  have hfun : ∀ i : Fin (r + 1),
      (((s + 1).choose ((i : ℕ) + 1) : ℝ) / (s + 1 : ℝ)) * α i =
        (((s + 1).choose ((i : ℕ) + 1) : ℝ) / (s + 1 : ℝ)) *
          (if h : (i : ℕ) < r + 1 then α ⟨i, h⟩ else 0) := fun i ↦ by
    simp only [i.isLt, ↓reduceDIte]
  rw [dimThreshold_def]
  simp_rw [hfun]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
    (((s + 1).choose (j + 1) : ℝ) / (s + 1 : ℝ)) *
      (if h : j < r + 1 then α ⟨j, h⟩ else 0))]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun i hi hi_not ↦ ?_
  rw [Finset.mem_range] at hi hi_not
  have hzero : (s + 1).choose (i + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  simp [hzero]

/-- Binomial coefficient monotonicity `\binom{s+1}{i+1} / (s+1) \le \binom{s+2}{i+1} / (s+2)`
(Section 5). -/
theorem choose_div_succ_le_choose_div_succ (s i : ℕ) :
    ((s + 1).choose (i + 1) : ℝ) / (s + 1 : ℝ) ≤ ((s + 2).choose (i + 1) : ℝ) / (s + 2 : ℝ) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hnat : (s + 1).choose (i + 1) * (s + 2) ≤ (s + 2).choose (i + 1) * (s + 1) := by
    have h1 := Nat.choose_succ_right_eq (s + 1) i
    have h2 : (s + 2).choose (i + 1) = (s + 1).choose i + (s + 1).choose (i + 1) :=
      Nat.choose_succ_succ (s + 1) i
    have hle : s + 1 - i ≤ (s + 1) * (i + 1) := by
      have : s + 1 - i ≤ s + 1 := Nat.sub_le _ _
      nlinarith
    have hmul : (s + 1).choose (i + 1) * (s + 2) * (i + 1) ≤
        (s + 2).choose (i + 1) * (s + 1) * (i + 1) := by
      calc
        (s + 1).choose (i + 1) * (s + 2) * (i + 1)
          = (s + 1).choose (i + 1) * (s + 1) * (i + 1) +
              (s + 1).choose (i + 1) * (i + 1) := by ring
        _ = (s + 1).choose (i + 1) * (s + 1) * (i + 1) +
              (s + 1).choose i * (s + 1 - i) := by rw [h1]
        _ ≤ (s + 1).choose (i + 1) * (s + 1) * (i + 1) +
              (s + 1).choose i * ((s + 1) * (i + 1)) :=
              Nat.add_le_add_left (Nat.mul_le_mul_left _ hle) _
        _ = ((s + 1).choose i + (s + 1).choose (i + 1)) * (s + 1) * (i + 1) := by ring
        _ = (s + 2).choose (i + 1) * (s + 1) * (i + 1) := by rw [← h2]
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  exact_mod_cast hnat

/-- **Monotonicity (Eq. (31))**: For `\alpha_i \ge 0` (`0 \le i \le r`),
`D_0(\alpha) \le D_1(\alpha) \le \dots \le D_r(\alpha)`. -/
theorem dimThreshold_mono {r : ℕ} {α : Fin (r + 1) → ℝ} (hα : ∀ i : Fin (r + 1), 0 ≤ α i)
    {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    dimThreshold r α s₁ ≤ dimThreshold r α s₂ := by
  induction hs with
  | refl => exact le_rfl
  | @step k _ ih =>
    rw [Nat.succ_eq_add_one]
    refine ih.trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hstep := choose_div_succ_le_choose_div_succ k (i : ℕ)
    have h2 : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right hstep (hα i)

/-- Explicit formula `D_0(\alpha) = \alpha_0` (Section 5). -/
theorem dimThreshold_zero (r : ℕ) (α : Fin (r + 1) → ℝ) :
    dimThreshold r α 0 = α ⟨0, by omega⟩ := by
  rw [dimThreshold_eq_sum_range_succ (Nat.zero_le r)]
  simp

/-- Explicit formula `D_1(\alpha) = \alpha_0 + \frac{1}{2} \alpha_1` for `1 \le r` (Section 5). -/
theorem dimThreshold_one {r : ℕ} (hr : 1 ≤ r) (α : Fin (r + 1) → ℝ) :
    dimThreshold r α 1 = α ⟨0, by omega⟩ + (1 / 2 : ℝ) * α ⟨1, by omega⟩ := by
  rw [dimThreshold_eq_sum_range_succ hr, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.zero_lt_succ, ↓reduceDIte, show (1 : ℕ) < r + 1 by omega]
  norm_num

/-- Explicit formula `D_2(\alpha) = \alpha_0 + \alpha_1 + \frac{1}{3} \alpha_2` for `2 \le r`
(Section 5). -/
theorem dimThreshold_two {r : ℕ} (hr : 2 ≤ r) (α : Fin (r + 1) → ℝ) :
    dimThreshold r α 2 =
      α ⟨0, by omega⟩ + α ⟨1, by omega⟩ + (1 / 3 : ℝ) * α ⟨2, by omega⟩ := by
  rw [dimThreshold_eq_sum_range_succ hr, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.zero_lt_succ, ↓reduceDIte, show (1 : ℕ) < r + 1 by omega,
    show (2 : ℕ) < r + 1 by omega]
  norm_num

/-- Explicit formula
`D_3(\alpha) = \alpha_0 + \frac{3}{2} \alpha_1 + \alpha_2 + \frac{1}{4} \alpha_3` for `3 \le r`
(Section 5). -/
theorem dimThreshold_three {r : ℕ} (hr : 3 ≤ r) (α : Fin (r + 1) → ℝ) :
    dimThreshold r α 3 =
      α ⟨0, by omega⟩ + (3 / 2 : ℝ) * α ⟨1, by omega⟩ + α ⟨2, by omega⟩ +
        (1 / 4 : ℝ) * α ⟨3, by omega⟩ := by
  rw [dimThreshold_eq_sum_range_succ hr, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.zero_lt_succ, ↓reduceDIte, show (1 : ℕ) < r + 1 by omega,
    show (2 : ℕ) < r + 1 by omega, show (3 : ℕ) < r + 1 by omega]
  have hc2 : Nat.choose 4 2 = 6 := by decide
  have hc3 : Nat.choose 4 3 = 4 := by decide
  rw [hc2, hc3]
  norm_num

end Thresholds

/-! ### 3. Criterion (Eq. (29)), Corollary 5.1, and two-parameter regions -/

section CorollaryDim1

private lemma sum_densityRatioTerm_stdSimplex {r : ℕ} (s : ℕ) (α : Fin (r + 1) → ℝ) :
    (∑ i : Fin (r + 1), densityRatioTerm (stdSimplex s) (i : ℕ) (α i)) =
      dimThreshold r α s := by
  rw [dimThreshold_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [densityRatioTerm_def, faceCount_stdSimplex, faceCount_stdSimplex, Nat.choose_one_right]
  by_cases his : (i : ℕ) ≤ s
  · have hpos : 0 < (s + 1).choose ((i : ℕ) + 1) := Nat.choose_pos (by omega)
    rw [ite_eq_right hpos.ne']
    push_cast
    have hsp : (s : ℝ) + 1 ≠ 0 := by positivity
    have hch : (((s + 1).choose ((i : ℕ) + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    field_simp [hsp, hch]
  · have hzero : (s + 1).choose ((i : ℕ) + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [ite_eq_left hzero]
    simp [hzero]

private lemma mem_extendedHereditaryDomain_of_isBalanced {ι : Type*} [Finite ι] {r : ℕ}
    {S : PreAbstractSimplicialComplex ι} (h0 : 0 < S.faceCount 0) (hbal : IsBalanced r S)
    {α : Fin (r + 1) → ℝ} (hα_mem : α ∈ extendedDensityDomain r S) :
    α ∈ extendedHereditaryDomain r S := by
  rw [mem_extendedDensityDomain] at hα_mem
  rw [mem_extendedHereditaryDomain]
  intro T hTS hT0
  rw [mem_extendedDensityDomain]
  refine ⟨hα_mem.1, lt_of_le_of_lt (Finset.sum_le_sum fun i _ ↦ ?_) hα_mem.2⟩
  rcases eq_or_lt_of_le (Nat.zero_le (i : ℕ)) with hi0 | hi_pos
  · have hiz : (i : ℕ) = 0 := hi0.symm
    rw [hiz, densityRatioTerm_def, densityRatioTerm_def, ite_eq_right hT0.ne', ite_eq_right h0.ne',
      mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hT0.ne'),
      mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr h0.ne')]
  · have hle_mu := (isBalanced_iff_forall_densityInvariant_le h0).mp hbal T hTS hT0 (i : ℕ)
      (Finset.mem_Icc.mpr ⟨hi_pos, Nat.lt_succ_iff.mp i.isLt⟩)
    by_cases hTi : T.faceCount (i : ℕ) = 0
    · rw [densityRatioTerm_def, ite_eq_left hTi]
      exact densityRatioTerm_nonneg S (i : ℕ) (hα_mem.1 i)
    · have hTi_pos : 0 < T.faceCount (i : ℕ) := Nat.pos_of_ne_zero hTi
      have hSi_pos : 0 < S.faceCount (i : ℕ) := by
        rw [PreAbstractSimplicialComplex.faceCount_def] at hTi_pos ⊢
        exact lt_of_lt_of_le hTi_pos
          (Set.ncard_le_ncard (fun σ ⟨h1, h2⟩ ↦ ⟨hTS h1, h2⟩) (Set.toFinite _))
      rw [densityInvariant_def, densityInvariant_def, ite_eq_right hSi_pos.ne',
        ite_eq_right hTi_pos.ne', EReal.coe_le_coe_iff] at hle_mu
      rw [densityRatioTerm_def, densityRatioTerm_def, ite_eq_right hTi_pos.ne',
        ite_eq_right hSi_pos.ne']
      have hT0_pos : (0 : ℝ) < (T.faceCount 0 : ℝ) := Nat.cast_pos.mpr hT0
      have hS0_pos : (0 : ℝ) < (S.faceCount 0 : ℝ) := Nat.cast_pos.mpr h0
      have hTi_r : (0 : ℝ) < (T.faceCount (i : ℕ) : ℝ) := Nat.cast_pos.mpr hTi_pos
      have hSi_r : (0 : ℝ) < (S.faceCount (i : ℕ) : ℝ) := Nat.cast_pos.mpr hSi_pos
      rw [div_le_div_iff₀ hT0_pos hS0_pos]
      rw [div_le_div_iff₀ hSi_r hTi_r] at hle_mu
      nlinarith [hα_mem.1 i]

/-- **Criterion (Eq. (29))**: For `0 \le s \le r` and `\alpha_i \ge 0` (`0 \le i \le r`),
`\alpha \in \mathcal{M}(\Delta^s)` if and only if `D_s(\alpha) < 1`, and
`\alpha \notin \overline{\mathcal{M}(\Delta^s)}` if and only if `1 < D_s(\alpha)`. -/
theorem mem_extendedDensityDomain_stdSimplex_iff {r : ℕ} (s : ℕ) {α : Fin (r + 1) → ℝ}
    (hα : ∀ i : Fin (r + 1), 0 ≤ α i) :
    (α ∈ extendedDensityDomain r (stdSimplex s) ↔ dimThreshold r α s < 1) ∧
    (α ∉ closure (extendedDensityDomain r (stdSimplex s)) ↔ 1 < dimThreshold r α s) := by
  rw [mem_extendedDensityDomain, closure_extendedDensityDomain]
  simp only [Set.mem_ofPred_eq, sum_densityRatioTerm_stdSimplex s α]
  exact ⟨⟨fun h ↦ h.2, fun h ↦ ⟨hα, h⟩⟩,
    ⟨fun h ↦ not_le.mp fun hle ↦ h ⟨hα, hle⟩, fun h hmem ↦ not_lt_of_ge hmem.2 h⟩⟩

/-- **Corollary 5.1 (1)**: If `0 \le s \le r`, `\alpha_i \ge 0` (`0 \le i \le r`), and
`D_s(\alpha) < 1`, then a random complex `Y \in Y_r(n, n^{-\alpha})` satisfies `\dim Y \ge s`
asymptotically almost surely. -/
theorem tendsto_probEvent_dim_ge {r s : ℕ} (hs : s ≤ r) {α : Fin (r + 1) → ℝ}
    (hα : ∀ i : Fin (r + 1), 0 ≤ α i) (hlt : dimThreshold r α s < 1) :
    Tendsto (fun n : ℕ ↦
      probEvent r n (expParam r n α)
        (fun Y : PreAbstractSimplicialComplex (Fin n) ↦ (s : WithBot ℕ∞) ≤ Y.dimension))
      atTop (nhds 1) := by
  have heq : (fun n : ℕ ↦
      probEvent r n (expParam r n α)
        (fun Y : PreAbstractSimplicialComplex (Fin n) ↦ (s : WithBot ℕ∞) ≤ Y.dimension)) =
      (fun n : ℕ ↦
        probEvent r n (expParam r n α)
          (fun Y : PreAbstractSimplicialComplex (Fin n) ↦ IsEmbeddable (stdSimplex s) Y)) := by
    funext n
    congr 1
    ext Y
    exact dim_ge_iff_isEmbeddable_stdSimplex Y s
  rw [heq]
  have hmem : α ∈ extendedDensityDomain r (stdSimplex s) :=
    (mem_extendedDensityDomain_stdSimplex_iff s hα).1.mpr hlt
  have hf0 : 0 < (stdSimplex s).faceCount 0 := by
    rw [faceCount_stdSimplex, Nat.choose_one_right]; omega
  have hdim : ∀ σ ∈ stdSimplex s, σ.card ≤ r + 1 := fun σ _ ↦ by
    have hcard : σ.card ≤ Fintype.card (Fin (s + 1)) := Finset.card_le_univ σ
    rw [Fintype.card_fin] at hcard
    omega
  rcases eq_or_lt_of_le (Nat.zero_le s) with rfl | hs_pos
  · have hbal0 : IsBalanced r (stdSimplex 0) := by
      rw [isBalanced_def]
      ext β
      rw [mem_reducedHereditaryDomain]
      refine ⟨fun h ↦ h (stdSimplex 0) le_rfl hf0, fun h T hTS hT0 ↦ ?_⟩
      have hTeq : T = stdSimplex 0 := by
        ext σ
        refine ⟨fun hσ ↦ hTS hσ, fun hσ ↦ ?_⟩
        have hc_pos : 1 ≤ σ.card := Finset.card_pos.mpr ((mem_stdSimplex_iff 0 σ).mp hσ)
        have hc_le : σ.card ≤ 1 := by
          have := Finset.card_le_univ σ
          rwa [Fintype.card_fin] at this
        obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (by omega : σ.card = 1)
        have hT0' : 0 < Set.ncard {τ : Finset (Fin 1) | τ ∈ T ∧ τ.card = 1} := by
          rwa [PreAbstractSimplicialComplex.faceCount_def] at hT0
        obtain ⟨τ, hτT, hcτ⟩ := (Set.ncard_pos (Set.toFinite _)).mp hT0'
        obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hcτ
        have hxy : x = y := by fin_cases x; fin_cases y; rfl
        rwa [hxy]
      rwa [hTeq]
    exact tendsto_probEvent_isEmbeddable_one hf0 hdim
      (mem_extendedHereditaryDomain_of_isBalanced hf0 hbal0 hmem)
  · have hsb_r : IsStrictlyBalanced r (stdSimplex s) := by
      have hsb_s := isStrictlyBalanced_stdSimplex hs_pos
      intro T hTS_lt hT0
      obtain ⟨hle_s, i₀, hi₀, hlt_s⟩ := hsb_s T hTS_lt hT0
      rw [Finset.mem_Icc] at hi₀
      refine ⟨fun i hi ↦ ?_, ⟨i₀, Finset.mem_Icc.mpr ⟨hi₀.1, by omega⟩, hlt_s⟩⟩
      rw [Finset.mem_Icc] at hi
      by_cases his : i ≤ s
      · exact hle_s i (Finset.mem_Icc.mpr ⟨hi.1, his⟩)
      · have hTi0 : T.faceCount i = 0 := by
          have hle_fc : T.faceCount i ≤ (stdSimplex s).faceCount i := by
            rw [PreAbstractSimplicialComplex.faceCount_def,
              PreAbstractSimplicialComplex.faceCount_def]
            exact Set.ncard_le_ncard (fun σ ⟨h1, h2⟩ ↦ ⟨le_of_lt hTS_lt h1, h2⟩) (Set.toFinite _)
          rw [faceCount_stdSimplex, Nat.choose_eq_zero_of_lt (by omega)] at hle_fc
          omega
        rw [stdSimplex_densityInvariant, ite_eq_right his, densityInvariant_def, ite_eq_left hTi0]
    have hbal_r : IsBalanced r (stdSimplex s) := hsb_r.isBalanced hf0
    exact tendsto_probEvent_isEmbeddable_one hf0 hdim
      (mem_extendedHereditaryDomain_of_isBalanced hf0 hbal_r hmem)

/-- **Corollary 5.1 (2)**: If `0 \le s \le r`, `\alpha_i \ge 0` (`0 \le i \le r`), and
`D_s(\alpha) > 1`, then a random complex `Y \in Y_r(n, n^{-\alpha})` satisfies `\dim Y < s`
asymptotically almost surely. -/
theorem tendsto_probEvent_dim_lt {r s : ℕ} (hs : s ≤ r) {α : Fin (r + 1) → ℝ}
    (hα : ∀ i : Fin (r + 1), 0 ≤ α i) (hgt : 1 < dimThreshold r α s) :
    Tendsto (fun n : ℕ ↦
      probEvent r n (expParam r n α)
        (fun Y : PreAbstractSimplicialComplex (Fin n) ↦ Y.dimension < (s : WithBot ℕ∞)))
      atTop (nhds 1) := by
  have hf0 : 0 < (stdSimplex s).faceCount 0 := by
    rw [faceCount_stdSimplex, Nat.choose_one_right]; omega
  have hdim : ∀ σ ∈ stdSimplex s, σ.card ≤ r + 1 := fun σ _ ↦ by
    have hcard : σ.card ≤ Fintype.card (Fin (s + 1)) := Finset.card_le_univ σ
    rw [Fintype.card_fin] at hcard
    omega
  have hnot_cl : α ∉ closure (extendedDensityDomain r (stdSimplex s)) :=
    (mem_extendedDensityDomain_stdSimplex_iff s hα).2.mpr hgt
  have h0 := tendsto_probEvent_isEmbeddable_zero_of_notMem_closure hf0 hdim hα hnot_cl
  have heq : (fun n : ℕ ↦
      probEvent r n (expParam r n α)
        (fun Y : PreAbstractSimplicialComplex (Fin n) ↦ Y.dimension < (s : WithBot ℕ∞))) =
      (fun n : ℕ ↦
        1 - probEvent r n (expParam r n α)
          (fun Y : PreAbstractSimplicialComplex (Fin n) ↦ IsEmbeddable (stdSimplex s) Y)) := by
    funext n
    have hcompl : (fun Y : PreAbstractSimplicialComplex (Fin n) ↦
          Y.dimension < (s : WithBot ℕ∞)) =
        (fun Y : PreAbstractSimplicialComplex (Fin n) ↦
          ¬ IsEmbeddable (stdSimplex s) Y) := by
      funext Y
      apply propext
      rw [← not_le, dim_ge_iff_isEmbeddable_stdSimplex]
    rw [hcompl, probEvent_not]
  rw [heq]
  simpa using tendsto_const_nhds.sub h0

/-- The exact-dimension multi-parameter region (Corollary 5.1 (3)):
`\{\alpha \in \mathbb{R}_{\ge 0}^{r+1} \mid D_s(\alpha) < 1 < D_{s+1}(\alpha)\}`. -/
def dimExactDomain (r s : ℕ) : Set (Fin (r + 1) → ℝ) :=
  {α : Fin (r + 1) → ℝ |
    (∀ i : Fin (r + 1), 0 ≤ α i) ∧ dimThreshold r α s < 1 ∧ 1 < dimThreshold r α (s + 1)}

/-- **Corollary 5.1 (3, convexity)**: The exact-dimension parameter region
`\{\alpha \ge 0 \mid D_s(\alpha) < 1 < D_{s+1}(\alpha)\}` is convex. -/
theorem convex_dimExactDomain (r s : ℕ) : Convex ℝ (dimExactDomain r s) := by
  intro α hα β hβ a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hα.1 i)) (mul_nonneg hb (hβ.1 i)), ?_, ?_⟩
  · have hlin : dimThreshold r (a • α + b • β) s =
        a * dimThreshold r α s + b * dimThreshold r β s := by
      simp only [dimThreshold_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hlin]
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      linarith [hβ.2.1]
    · have h1 : a * dimThreshold r α s < a * 1 := mul_lt_mul_of_pos_left hα.2.1 ha_pos
      have h2 : b * dimThreshold r β s ≤ b * 1 := mul_le_mul_of_nonneg_left hβ.2.1.le hb
      linarith
  · have hlin : dimThreshold r (a • α + b • β) (s + 1) =
        a * dimThreshold r α (s + 1) + b * dimThreshold r β (s + 1) := by
      simp only [dimThreshold_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hlin]
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      linarith [hβ.2.2]
    · have h1 : a * 1 < a * dimThreshold r α (s + 1) := mul_lt_mul_of_pos_left hα.2.2 ha_pos
      have h2 : b * 1 ≤ b * dimThreshold r β (s + 1) := mul_le_mul_of_nonneg_left hβ.2.2.le hb
      linarith

/-- **Corollary 5.1 (3, asymptotic dimension)**: For `s + 1 \le r`, on the convex domain
`D_s(\alpha) < 1 < D_{s+1}(\alpha)` (`\alpha_i \ge 0`), a random complex `Y \in Y_r(n, n^{-\alpha})`
satisfies `\dim Y = s` asymptotically almost surely. -/
theorem tendsto_probEvent_dim_eq {r s : ℕ} (hs : s + 1 ≤ r) {α : Fin (r + 1) → ℝ}
    (hα : α ∈ dimExactDomain r s) :
    Tendsto (fun n : ℕ ↦
      probEvent r n (expParam r n α)
        (fun Y : PreAbstractSimplicialComplex (Fin n) ↦ Y.dimension = (s : WithBot ℕ∞)))
      atTop (nhds 1) := by
  have hge := tendsto_probEvent_dim_ge (by omega : s ≤ r) hα.1 hα.2.1
  have hlt := tendsto_probEvent_dim_lt hs hα.1 hα.2.2
  have hsum : Tendsto (fun n : ℕ ↦
      probEvent r n (expParam r n α)
        (fun Y : PreAbstractSimplicialComplex (Fin n) ↦ (s : WithBot ℕ∞) ≤ Y.dimension) +
      probEvent r n (expParam r n α)
        (fun Y : PreAbstractSimplicialComplex (Fin n) ↦
          Y.dimension < ((s + 1 : ℕ) : WithBot ℕ∞)) - 1)
      atTop (nhds (1 + 1 - 1)) := (hge.add hlt).sub tendsto_const_nhds
  norm_num at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsum tendsto_const_nhds
    (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  · let P₁ : PreAbstractSimplicialComplex (Fin n) → Prop :=
      fun Y ↦ (s : WithBot ℕ∞) ≤ Y.dimension
    let P₂ : PreAbstractSimplicialComplex (Fin n) → Prop :=
      fun Y ↦ Y.dimension < (s : WithBot ℕ∞) + 1
    have hcast_eq : (((s + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) = (s : WithBot ℕ∞) + 1 := by
      push_cast; rfl
    have hor : ∀ Y : PreAbstractSimplicialComplex (Fin n), P₁ Y ∨ P₂ Y := by
      intro Y
      simp only [P₁, P₂, ← hcast_eq]
      cases hY : Y.dimension with
      | bot => right; exact WithBot.bot_lt_coe ((s + 1 : ℕ) : ℕ∞)
      | coe d =>
        cases d with
        | top => left; exact WithBot.coe_le_coe.mpr le_top
        | coe m =>
          by_cases hsm : s ≤ m
          · left; exact WithBot.coe_le_coe.mpr (Nat.cast_le.mpr hsm)
          · right; exact WithBot.coe_lt_coe.mpr (Nat.cast_lt.mpr (by omega))
    have hand : ∀ Y : PreAbstractSimplicialComplex (Fin n),
        (P₁ Y ∧ P₂ Y) ↔ Y.dimension = (s : WithBot ℕ∞) := by
      intro Y
      simp only [P₁, P₂, ← hcast_eq]
      cases hY : Y.dimension with
      | bot =>
        exact ⟨fun h ↦ absurd h.1 (not_le_of_gt (WithBot.bot_lt_coe _)),
          fun h ↦ absurd h WithBot.bot_ne_coe⟩
      | coe d =>
        cases d with
        | top =>
          exact ⟨fun ⟨_, h⟩ ↦ absurd h not_top_lt,
            fun h ↦ False.elim (by injection h with h'; exact WithTop.top_ne_coe h')⟩
        | coe m =>
          simp only [WithBot.coe_lt_coe]
          exact_mod_cast (by omega : s ≤ m ∧ m < s + 1 ↔ m = s)
    have hdisj : probEvent r n (expParam r n α) (fun Y ↦ P₁ Y ∨ P₂ Y) +
        probEvent r n (expParam r n α) (fun Y ↦ P₁ Y ∧ P₂ Y) =
        probEvent r n (expParam r n α) P₁ + probEvent r n (expParam r n α) P₂ := by
      simp only [probEvent_def, Set.indicator_apply, Set.mem_ofPred_eq]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun Y _ ↦ ?_
      by_cases h1 : P₁ Y.1 <;> by_cases h2 : P₂ Y.1 <;> simp [h1, h2]
    have huniv : probEvent r n (expParam r n α) (fun Y ↦ P₁ Y ∨ P₂ Y) = 1 := by
      have heq_true : (fun Y : PreAbstractSimplicialComplex (Fin n) ↦ P₁ Y ∨ P₂ Y) =
          fun _ ↦ True := funext fun Y ↦ propext ⟨fun _ ↦ trivial, fun _ ↦ hor Y⟩
      rw [heq_true, probEvent_def]
      convert sum_probWeight_eq_one r n (expParam r n α) using 2
      simp
    have heq_and : probEvent r n (expParam r n α) (fun Y ↦ P₁ Y ∧ P₂ Y) =
        probEvent r n (expParam r n α)
          (fun Y : PreAbstractSimplicialComplex (Fin n) ↦ Y.dimension = (s : WithBot ℕ∞)) := by
      congr 1; ext Y; exact hand Y
    rw [huniv, heq_and] at hdisj
    dsimp only [P₁, P₂] at hdisj
    linarith [hdisj]
  · exact probEvent_le_one (isProbParam_expParam hn hα.1) _

/-! ### 4. Two-parameter specialization `\alpha_0 = \alpha_3 = \dots = \alpha_r = 0` -/

/-- The two-parameter multi-index `\alpha = (0, \alpha_1, \alpha_2, 0, \dots, 0)` (Section 5). -/
def twoParamAlpha (r : ℕ) (a₁ a₂ : ℝ) (i : Fin (r + 1)) : ℝ :=
  if (i : ℕ) = 1 then a₁ else if (i : ℕ) = 2 then a₂ else 0

theorem twoParamAlpha_nonneg (r : ℕ) {a₁ a₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (i : Fin (r + 1)) :
    0 ≤ twoParamAlpha r a₁ a₂ i := by
  dsimp only [twoParamAlpha]
  split_ifs <;> linarith

/-- Explicit threshold formulas `D_s(0, \alpha_1, \alpha_2, 0, \dots)` for `s = 1, 2, 3, 4, 5`
(Section 5). -/
theorem dimThreshold_twoParamAlpha {r : ℕ} (hr : 5 ≤ r) (a₁ a₂ : ℝ) :
    dimThreshold r (twoParamAlpha r a₁ a₂) 1 = a₁ / 2 ∧
    dimThreshold r (twoParamAlpha r a₁ a₂) 2 = a₁ + (1 / 3 : ℝ) * a₂ ∧
    dimThreshold r (twoParamAlpha r a₁ a₂) 3 = (3 / 2 : ℝ) * a₁ + a₂ ∧
    dimThreshold r (twoParamAlpha r a₁ a₂) 4 = 2 * a₁ + 2 * a₂ ∧
    dimThreshold r (twoParamAlpha r a₁ a₂) 5 = (5 / 2 : ℝ) * a₁ + (10 / 3 : ℝ) * a₂ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [dimThreshold_one (by omega)]
    simp [twoParamAlpha]; ring
  · rw [dimThreshold_two (by omega)]
    simp [twoParamAlpha]
  · rw [dimThreshold_three (by omega)]
    simp [twoParamAlpha]
  · rw [dimThreshold_eq_sum_range_succ (by omega)]
    have hc2 : Nat.choose 5 2 = 10 := by decide
    have hc3 : Nat.choose 5 3 = 10 := by decide
    suffices h :
        (((5 : ℕ).choose 1 : ℝ) / (4 + 1 : ℝ)) * 0 + (((5 : ℕ).choose 2 : ℝ) / (4 + 1 : ℝ)) * a₁ +
          (((5 : ℕ).choose 3 : ℝ) / (4 + 1 : ℝ)) * a₂ +
          (((5 : ℕ).choose 4 : ℝ) / (4 + 1 : ℝ)) * 0 +
          (((5 : ℕ).choose 5 : ℝ) / (4 + 1 : ℝ)) * 0 = 2 * a₁ + 2 * a₂ by
      simpa [Finset.sum_range_succ, twoParamAlpha, show 1 ≤ r by omega, show 2 ≤ r by omega] using h
    rw [hc2, hc3]
    norm_num
  · rw [dimThreshold_eq_sum_range_succ (by omega)]
    have hc2 : Nat.choose 6 2 = 15 := by decide
    have hc3 : Nat.choose 6 3 = 20 := by decide
    suffices h :
        (((6 : ℕ).choose 1 : ℝ) / (5 + 1 : ℝ)) * 0 + (((6 : ℕ).choose 2 : ℝ) / (5 + 1 : ℝ)) * a₁ +
          (((6 : ℕ).choose 3 : ℝ) / (5 + 1 : ℝ)) * a₂ +
          (((6 : ℕ).choose 4 : ℝ) / (5 + 1 : ℝ)) * 0 +
          (((6 : ℕ).choose 5 : ℝ) / (5 + 1 : ℝ)) * 0 +
          (((6 : ℕ).choose 6 : ℝ) / (5 + 1 : ℝ)) * 0 =
          (5 / 2 : ℝ) * a₁ + (10 / 3 : ℝ) * a₂ by
      simpa [Finset.sum_range_succ, twoParamAlpha, show 1 ≤ r by omega, show 2 ≤ r by omega] using h
    rw [hc2, hc3]
    norm_num

/-- **Section 5 two-parameter dimension regimes**: For `r \ge 5` and `\alpha_1, \alpha_2 \ge 0`
with `\alpha_0 = \alpha_3 = \dots = \alpha_r = 0`, the four polygonal regions of
`(\alpha_1, \alpha_2)` give `\dim Y = 1, 2, 3, 4` asymptotically almost surely. -/
theorem tendsto_probEvent_dim_eq_twoParam {r : ℕ} (hr : 5 ≤ r) {a₁ a₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) :
    (a₁ < 2 ∧ 1 < a₁ + (1 / 3 : ℝ) * a₂ →
      Tendsto (fun n : ℕ ↦
        probEvent r n (expParam r n (twoParamAlpha r a₁ a₂))
          (fun Y : PreAbstractSimplicialComplex (Fin n) ↦ Y.dimension = (1 : WithBot ℕ∞)))
        atTop (nhds 1)) ∧
    (a₁ + (1 / 3 : ℝ) * a₂ < 1 ∧ 1 < (3 / 2 : ℝ) * a₁ + a₂ →
      Tendsto (fun n : ℕ ↦
        probEvent r n (expParam r n (twoParamAlpha r a₁ a₂))
          (fun Y : PreAbstractSimplicialComplex (Fin n) ↦ Y.dimension = (2 : WithBot ℕ∞)))
        atTop (nhds 1)) ∧
    ((3 / 2 : ℝ) * a₁ + a₂ < 1 ∧ 1 < 2 * a₁ + 2 * a₂ →
      Tendsto (fun n : ℕ ↦
        probEvent r n (expParam r n (twoParamAlpha r a₁ a₂))
          (fun Y : PreAbstractSimplicialComplex (Fin n) ↦ Y.dimension = (3 : WithBot ℕ∞)))
        atTop (nhds 1)) ∧
    (2 * a₁ + 2 * a₂ < 1 ∧ 1 < (5 / 2 : ℝ) * a₁ + (10 / 3 : ℝ) * a₂ →
      Tendsto (fun n : ℕ ↦
        probEvent r n (expParam r n (twoParamAlpha r a₁ a₂))
          (fun Y : PreAbstractSimplicialComplex (Fin n) ↦ Y.dimension = (4 : WithBot ℕ∞)))
        atTop (nhds 1)) := by
  obtain ⟨hD1, hD2, hD3, hD4, hD5⟩ := dimThreshold_twoParamAlpha hr a₁ a₂
  have hnonneg : ∀ i : Fin (r + 1), 0 ≤ twoParamAlpha r a₁ a₂ i :=
    twoParamAlpha_nonneg r ha₁ ha₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨h1, h2⟩
    refine tendsto_probEvent_dim_eq (s := 1) (by omega) ⟨hnonneg, ?_, ?_⟩
    · rw [hD1]; linarith
    · rw [hD2]; linarith
  · rintro ⟨h1, h2⟩
    refine tendsto_probEvent_dim_eq (s := 2) (by omega) ⟨hnonneg, ?_, ?_⟩
    · rw [hD2]; linarith
    · rw [hD3]; linarith
  · rintro ⟨h1, h2⟩
    refine tendsto_probEvent_dim_eq (s := 3) (by omega) ⟨hnonneg, ?_, ?_⟩
    · rw [hD3]; linarith
    · rw [hD4]; linarith
  · rintro ⟨h1, h2⟩
    refine tendsto_probEvent_dim_eq (s := 4) (by omega) ⟨hnonneg, ?_, ?_⟩
    · rw [hD4]; linarith
    · rw [hD5]; linarith

end CorollaryDim1

end

end Papers.arxiv_1412_5805
