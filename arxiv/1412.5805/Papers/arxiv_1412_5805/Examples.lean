module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Costa, M. Farber, "Random Simplicial
   Complexes", arXiv:1412.5805 (v2), https://arxiv.org/abs/1412.5805. Public domain dedication
   under CC Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.SurfaceTriangulation.Models
public import Papers.arxiv_1412_5805.ReducedDomain

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_1412_5805.DiskCheck

/-!
# Examples of Reduced Density Domains

Formalization of Section 3.5 (`Examples`) of A. Costa and M. Farber, *Random Simplicial
Complexes* (`arXiv:1412.5805v2`, 2015):

- **Example 3.7**: density invariants `\mu_1(S) = 1/3 + \chi(S)/e(S)` and
  `\mu_2(S) = 1/2 + \chi(S)/f(S)` for closed triangulated surfaces, the slope relation
  `3\mu_1(S) = 2\mu_2(S)`, and the trichotomy `\chi(S) > 0`, `\chi(S) = 0`, `\chi(S) < 0`.
- **Example 3.8**: the edge degree deficit `L(Z) = \sum_e (2 - \deg_Z(e))`, Eq. (21), the general
  gluing theorem for `Z = P^2 \cup_C D^2` along a boundary 5-cycle deriving `\chi(Z) = 2` and
  `L(Z) = -5`, and an explicit 7-vertex triangulation `rp2UnionDisk` (`f_0 = 7, f_1 = 20,
  f_2 = 15`) gluing `rp2Six` to `diskFiveCone` along a non-`\mathbb{Z}_2`-boundary 5-cycle.
- **Example 3.9**: the 2-complex `S_t` on `t + 1` vertices (`t \ge 3`), induced subcomplexes
  `S_W`, and `\tilde{\mu}(S_t) = \mu(S_{W_1}) \cap \mu(S_{W_2})`.

## Main declarations

- `Papers.«arxiv-1412.5805».closedSurface_densityInvariant_one`,
  `Papers.«arxiv-1412.5805».closedSurface_densityInvariant_two`,
  `Papers.«arxiv-1412.5805».closedSurface_three_mul_mu_one_eq_two_mul_mu_two`: Example 3.7.
- `Papers.«arxiv-1412.5805».simplexDegree`,
  `Papers.«arxiv-1412.5805».sum_simplexDegree_eq`,
  `Papers.«arxiv-1412.5805».edgeDegreeDeficit`,
  `Papers.«arxiv-1412.5805».twoComplex_densityInvariant_one_eq`,
  `Papers.«arxiv-1412.5805».twoComplex_densityInvariant_two_eq`,
  `Papers.«arxiv-1412.5805».example_rp2_union_disk_densityInvariants`,
  `Papers.«arxiv-1412.5805».diskFiveCone`,
  `Papers.«arxiv-1412.5805».rp2UnionDisk`,
  `Papers.«arxiv-1412.5805».rp2Six_fiveCycle_not_z2Boundary`,
  `Papers.«arxiv-1412.5805».rp2UnionDisk_densityInvariants`: Eq. (21) and Example 3.8.
- `Papers.«arxiv-1412.5805».exampleNiceComplex`,
  `Papers.«arxiv-1412.5805».exampleNiceCorner`,
  `Papers.«arxiv-1412.5805».reducedHereditaryDomain_exampleNiceComplex`: Example 3.9.
-/

open scoped BigOperators

namespace Papers.arxiv_1412_5805

@[expose] public section

/-! ### 1. Example 3.7: Closed triangulated surfaces -/

section ClosedSurfaces

/-- A closed surface triangulation has `f_1(S) > 0` (in fact `f_1(S) \ge 6`). -/
theorem closedSurface_faceCount_one_pos {ι : Type*} {S : AbstractSimplicialComplex ι}
    (hS : S.IsClosedSurfaceTriangulation) : 0 < S.faceCount 1 := by
  have _ : Finite ι := hS.isSurfaceTriangulation.finite
  have h4 : 4 ≤ S.faceCount 0 := by
    rw [S.faceCount_zero_eq_natCard]
    exact hS.four_le_natCard
  have hchi : S.eulerChar ≤ 2 := hS.eulerChar_le_two
  have hf1 : (S.faceCount 1 : ℤ) = 3 * (S.faceCount 0 : ℤ) - 3 * S.eulerChar :=
    hS.faceCount_one_eq
  omega

/-- A closed surface triangulation has `f_2(S) > 0` (in fact `f_2(S) \ge 4`). -/
theorem closedSurface_faceCount_two_pos {ι : Type*} {S : AbstractSimplicialComplex ι}
    (hS : S.IsClosedSurfaceTriangulation) : 0 < S.faceCount 2 := by
  have _ : Finite ι := hS.isSurfaceTriangulation.finite
  have h4 : 4 ≤ S.faceCount 0 := by
    rw [S.faceCount_zero_eq_natCard]
    exact hS.four_le_natCard
  have hchi : S.eulerChar ≤ 2 := hS.eulerChar_le_two
  have hf2 : (S.faceCount 2 : ℤ) = 2 * (S.faceCount 0 : ℤ) - 2 * S.eulerChar :=
    hS.faceCount_two_eq
  omega

/-- **Example 3.7 (`\mu_1(S)`)**: For any closed triangulated surface `S`,
`\mu_1(S) = 1/3 + \chi(S)/e(S)`. -/
theorem closedSurface_densityInvariant_one {ι : Type*} {S : AbstractSimplicialComplex ι}
    (hS : S.IsClosedSurfaceTriangulation) :
    densityInvariant S.toPreAbstractSimplicialComplex 1 =
      (((1 : ℝ) / 3 + (S.eulerChar : ℝ) / (S.faceCount 1 : ℝ)) : ℝ) := by
  have hf1_pos : 0 < S.faceCount 1 := closedSurface_faceCount_one_pos hS
  rw [densityInvariant_def, S.toPreAbstractSimplicialComplex_faceCount,
    S.toPreAbstractSimplicialComplex_faceCount, ite_eq_right hf1_pos.ne', EReal.coe_eq_coe_iff]
  have hf1_z : (S.faceCount 1 : ℤ) = 3 * (S.faceCount 0 : ℤ) - 3 * S.eulerChar :=
    hS.faceCount_one_eq
  have hf1_r : (S.faceCount 1 : ℝ) = 3 * (S.faceCount 0 : ℝ) - 3 * (S.eulerChar : ℝ) := by
    exact_mod_cast hf1_z
  have hf1_ne : (S.faceCount 1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hf1_pos.ne'
  field_simp [hf1_ne]
  linarith

/-- **Example 3.7 (`\mu_2(S)`)**: For any closed triangulated surface `S`,
`\mu_2(S) = 1/2 + \chi(S)/f(S)`. -/
theorem closedSurface_densityInvariant_two {ι : Type*} {S : AbstractSimplicialComplex ι}
    (hS : S.IsClosedSurfaceTriangulation) :
    densityInvariant S.toPreAbstractSimplicialComplex 2 =
      (((1 : ℝ) / 2 + (S.eulerChar : ℝ) / (S.faceCount 2 : ℝ)) : ℝ) := by
  have hf2_pos : 0 < S.faceCount 2 := closedSurface_faceCount_two_pos hS
  rw [densityInvariant_def, S.toPreAbstractSimplicialComplex_faceCount,
    S.toPreAbstractSimplicialComplex_faceCount, ite_eq_right hf2_pos.ne', EReal.coe_eq_coe_iff]
  have hf2_z : (S.faceCount 2 : ℤ) = 2 * (S.faceCount 0 : ℤ) - 2 * S.eulerChar :=
    hS.faceCount_two_eq
  have hf2_r : (S.faceCount 2 : ℝ) = 2 * (S.faceCount 0 : ℝ) - 2 * (S.eulerChar : ℝ) := by
    exact_mod_cast hf2_z
  have hf2_ne : (S.faceCount 2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hf2_pos.ne'
  field_simp [hf2_ne]
  linarith

/-- **Example 3.7 (Slope identity)**: For any closed triangulated surface `S`,
`3 \mu_1(S) = 2 \mu_2(S)`. -/
theorem closedSurface_three_mul_mu_one_eq_two_mul_mu_two {ι : Type*}
    {S : AbstractSimplicialComplex ι} (hS : S.IsClosedSurfaceTriangulation) :
    3 * ((1 : ℝ) / 3 + (S.eulerChar : ℝ) / (S.faceCount 1 : ℝ)) =
      2 * ((1 : ℝ) / 2 + (S.eulerChar : ℝ) / (S.faceCount 2 : ℝ)) := by
  have hf1_ne : (S.faceCount 1 : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (closedSurface_faceCount_one_pos hS).ne'
  have hf2_ne : (S.faceCount 2 : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (closedSurface_faceCount_two_pos hS).ne'
  have hrel : 2 * (S.faceCount 1 : ℝ) = 3 * (S.faceCount 2 : ℝ) := by
    exact_mod_cast hS.two_mul_faceCount_one_eq_three_mul_faceCount_two
  field_simp [hf1_ne, hf2_ne]
  calc
    ((S.faceCount 1 : ℝ) + 3 * (S.eulerChar : ℝ)) * (S.faceCount 2 : ℝ)
      = (S.faceCount 1 : ℝ) * (S.faceCount 2 : ℝ) +
          (S.eulerChar : ℝ) * (3 * (S.faceCount 2 : ℝ)) := by ring
    _ = (S.faceCount 1 : ℝ) * (S.faceCount 2 : ℝ) +
          (S.eulerChar : ℝ) * (2 * (S.faceCount 1 : ℝ)) := by rw [← hrel]
    _ = (S.faceCount 1 : ℝ) * ((S.faceCount 2 : ℝ) + (S.eulerChar : ℝ) * 2) := by ring

/-- **Example 3.7 (Sign trichotomy)**:
For a closed triangulated surface `S`, `\mu_1(S) - 1/3` and `\mu_2(S) - 1/2` have the same
strict sign as `\chi(S)`. -/
theorem closedSurface_mu_trichotomy {ι : Type*} {S : AbstractSimplicialComplex ι}
    (hS : S.IsClosedSurfaceTriangulation) :
    (0 < S.eulerChar →
      1 / 3 < (1 : ℝ) / 3 + (S.eulerChar : ℝ) / (S.faceCount 1 : ℝ) ∧
      1 / 2 < (1 : ℝ) / 2 + (S.eulerChar : ℝ) / (S.faceCount 2 : ℝ)) ∧
    (S.eulerChar = 0 →
      (1 : ℝ) / 3 + (S.eulerChar : ℝ) / (S.faceCount 1 : ℝ) = 1 / 3 ∧
      (1 : ℝ) / 2 + (S.eulerChar : ℝ) / (S.faceCount 2 : ℝ) = 1 / 2) ∧
    (S.eulerChar < 0 →
      (1 : ℝ) / 3 + (S.eulerChar : ℝ) / (S.faceCount 1 : ℝ) < 1 / 3 ∧
      (1 : ℝ) / 2 + (S.eulerChar : ℝ) / (S.faceCount 2 : ℝ) < 1 / 2) := by
  have hf1 : (0 : ℝ) < (S.faceCount 1 : ℝ) :=
    Nat.cast_pos.mpr (closedSurface_faceCount_one_pos hS)
  have hf2 : (0 : ℝ) < (S.faceCount 2 : ℝ) :=
    Nat.cast_pos.mpr (closedSurface_faceCount_two_pos hS)
  refine ⟨fun hpos ↦ ?_, fun hzero ↦ ?_, fun hneg ↦ ?_⟩
  · have hc : (0 : ℝ) < (S.eulerChar : ℝ) := Int.cast_pos.mpr hpos
    exact ⟨by linarith [div_pos hc hf1], by linarith [div_pos hc hf2]⟩
  · simp [hzero]
  · have hc : (S.eulerChar : ℝ) < 0 := Int.cast_lt_zero.mpr hneg
    exact ⟨by linarith [div_neg_of_neg_of_pos hc hf1], by linarith [div_neg_of_neg_of_pos hc hf2]⟩

end ClosedSurfaces

/-! ### 2. Simplex degree, edge degree deficit `L(Z)`, and Example 3.8 (Eq. (21)) -/

section EdgeDegreeDeficit

/-- The degree `\deg_S(\sigma)` of a simplex `\sigma` in `S`: the number of
`(|\sigma|)`-dimensional simplices of `S` containing `\sigma`. -/
noncomputable def simplexDegree {ι : Type*}
    (S : PreAbstractSimplicialComplex ι) (σ : Finset ι) : ℕ :=
  Set.ncard {τ : Finset ι | τ ∈ S ∧ τ.card = σ.card + 1 ∧ σ ⊆ τ}

/-- Definitional unfolding of `simplexDegree`. -/
theorem simplexDegree_def {ι : Type*}
    (S : PreAbstractSimplicialComplex ι) (σ : Finset ι) :
    simplexDegree S σ = Set.ncard {τ : Finset ι | τ ∈ S ∧ τ.card = σ.card + 1 ∧ σ ⊆ τ} :=
  rfl

/-- Monotonicity of `simplexDegree` under subcomplex inclusion `T \le S`. -/
theorem simplexDegree_mono {ι : Type*} [Finite ι]
    {T S : PreAbstractSimplicialComplex ι} (hTS : T ≤ S) (σ : Finset ι) :
    simplexDegree T σ ≤ simplexDegree S σ := by
  rw [simplexDegree_def, simplexDegree_def]
  exact Set.ncard_le_ncard (fun _ ⟨hτ, hc, hsub⟩ ↦ ⟨hTS hτ, hc, hsub⟩) (Set.toFinite _)

/-- Double-counting identity (Sections 3.5 and 4):
`\sum_{\dim \sigma = i} \deg_S(\sigma) = (i + 2) f_{i+1}(S)`. -/
theorem sum_simplexDegree_eq {ι : Type*} [Finite ι]
    (S : PreAbstractSimplicialComplex ι) (i : ℕ) :
    (∑ σ ∈ (Set.toFinite {σ : Finset ι | σ ∈ S ∧ σ.card = i + 1}).toFinset,
      simplexDegree S σ) = (i + 2) * S.faceCount (i + 1) := by
  classical
  let Fi := (Set.toFinite {σ : Finset ι | σ ∈ S ∧ σ.card = i + 1}).toFinset
  let Fip1 := (Set.toFinite {τ : Finset ι | τ ∈ S ∧ τ.card = i + 2}).toFinset
  have hdeg : ∀ σ ∈ Fi, simplexDegree S σ =
      (Fip1.filter fun τ ↦ σ ⊆ τ).card := by
    intro σ hσ
    have hcσ : σ.card = i + 1 :=
      ((Set.Finite.mem_toFinset _).mp hσ).2
    have hset : {τ : Finset ι | τ ∈ S ∧ τ.card = σ.card + 1 ∧ σ ⊆ τ} =
        ((Fip1.filter fun τ ↦ σ ⊆ τ) : Set (Finset ι)) := by
      ext τ
      simp only [Set.mem_ofPred_eq, Finset.coe_filter, Set.Finite.mem_toFinset, Fip1, hcσ]
      tauto
    rw [simplexDegree_def, hset, Set.ncard_coe_finset]
  calc
    (∑ σ ∈ Fi, simplexDegree S σ)
      = ∑ σ ∈ Fi, (Fip1.filter fun τ ↦ σ ⊆ τ).card :=
          Finset.sum_congr rfl hdeg
    _ = ∑ σ ∈ Fi, ∑ τ ∈ Fip1, if σ ⊆ τ then 1 else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.card_filter _ _
    _ = ∑ τ ∈ Fip1, ∑ σ ∈ Fi, if σ ⊆ τ then 1 else 0 := Finset.sum_comm
    _ = ∑ τ ∈ Fip1, (Fi.filter fun σ ↦ σ ⊆ τ).card :=
          Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ _).symm
    _ = ∑ _τ ∈ Fip1, (i + 2) := by
          refine Finset.sum_congr rfl fun τ hτ ↦ ?_
          obtain ⟨hτS, hcτ⟩ := (Set.Finite.mem_toFinset _).mp hτ
          have hfil : Fi.filter (fun σ ↦ σ ⊆ τ) = τ.powersetCard (i + 1) := by
            ext σ
            simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Fi,
              Finset.mem_powersetCard]
            refine ⟨fun ⟨⟨_, hc⟩, hsub⟩ ↦ ⟨hsub, hc⟩, fun ⟨hsub, hc⟩ ↦ ⟨⟨?_, hc⟩, hsub⟩⟩
            exact (S.isRelLowerSet_faces hτS).2 hsub (Finset.card_pos.mp (by omega))
          rw [hfil, Finset.card_powersetCard, hcτ, Nat.choose_succ_self_right]
    _ = Fip1.card * (i + 2) := by simp
    _ = (i + 2) * S.faceCount (i + 1) := by
          rw [mul_comm, PreAbstractSimplicialComplex.faceCount_def]
          have hset : {τ : Finset ι | τ ∈ S ∧ τ.card = i + 2} = (Fip1 : Set (Finset ι)) := by
            ext τ; simp [Fip1]
          rw [hset, Set.ncard_coe_finset]

/-- Edge degree deficit `L(Z) = \sum_e (2 - \deg_Z(e))` of a finite complex `Z` (Example 3.8). -/
noncomputable def edgeDegreeDeficit {ι : Type*} [Finite ι]
    (Z : PreAbstractSimplicialComplex ι) : ℤ :=
  ∑ e ∈ (Set.toFinite {e : Finset ι | e ∈ Z ∧ e.card = 2}).toFinset,
    (2 - (simplexDegree Z e : ℤ))

/-- Definitional unfolding of `edgeDegreeDeficit`. -/
theorem edgeDegreeDeficit_def {ι : Type*} [Finite ι]
    (Z : PreAbstractSimplicialComplex ι) :
    edgeDegreeDeficit Z =
      ∑ e ∈ (Set.toFinite {e : Finset ι | e ∈ Z ∧ e.card = 2}).toFinset,
        (2 - (simplexDegree Z e : ℤ)) :=
  rfl

/-- Identity `L(Z) = 2 f_1(Z) - 3 f_2(Z)` for any finite complex `Z`. -/
theorem edgeDegreeDeficit_eq_two_mul_sub_three_mul {ι : Type*} [Finite ι]
    (Z : PreAbstractSimplicialComplex ι) :
    edgeDegreeDeficit Z = 2 * (Z.faceCount 1 : ℤ) - 3 * (Z.faceCount 2 : ℤ) := by
  let F1 := (Set.toFinite {e : Finset ι | e ∈ Z ∧ e.card = 2}).toFinset
  have hF1_card : F1.card = Z.faceCount 1 := by
    rw [PreAbstractSimplicialComplex.faceCount_def]
    have hset : {e : Finset ι | e ∈ Z ∧ e.card = 2} = (F1 : Set (Finset ι)) := by
      ext e; simp [F1]
    rw [hset, Set.ncard_coe_finset]
  have hdeg1 : (∑ e ∈ F1, (simplexDegree Z e : ℤ)) = 3 * (Z.faceCount 2 : ℤ) := by
    exact_mod_cast sum_simplexDegree_eq Z 1
  rw [edgeDegreeDeficit_def, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    mul_comm, hF1_card, hdeg1]

/-- Vertex-edge-Euler relation `3 f_0(Z) = f_1(Z) + 3 \chi(Z) + L(Z)` for finite 2-complexes. -/
theorem twoComplex_three_mul_faceCount_zero {ι : Type*} [Finite ι]
    {Z : PreAbstractSimplicialComplex ι} (hdim : ∀ σ ∈ Z, σ.card ≤ 3) :
    3 * (Z.faceCount 0 : ℤ) =
      (Z.faceCount 1 : ℤ) + 3 * Z.eulerChar + edgeDegreeDeficit Z := by
  have hchi : Z.eulerChar =
      (Z.faceCount 0 : ℤ) - (Z.faceCount 1 : ℤ) + (Z.faceCount 2 : ℤ) := by
    rw [Z.eulerChar_eq_sum_faceCount (Set.toFinite _) hdim,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    ring
  have hL := edgeDegreeDeficit_eq_two_mul_sub_three_mul Z
  omega

/-- Vertex-triangle-Euler relation `2 f_0(Z) = f_2(Z) + 2 \chi(Z) + L(Z)` for finite 2-complexes. -/
theorem twoComplex_two_mul_faceCount_zero {ι : Type*} [Finite ι]
    {Z : PreAbstractSimplicialComplex ι} (hdim : ∀ σ ∈ Z, σ.card ≤ 3) :
    2 * (Z.faceCount 0 : ℤ) =
      (Z.faceCount 2 : ℤ) + 2 * Z.eulerChar + edgeDegreeDeficit Z := by
  have hchi : Z.eulerChar =
      (Z.faceCount 0 : ℤ) - (Z.faceCount 1 : ℤ) + (Z.faceCount 2 : ℤ) := by
    rw [Z.eulerChar_eq_sum_faceCount (Set.toFinite _) hdim,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    ring
  have hL := edgeDegreeDeficit_eq_two_mul_sub_three_mul Z
  omega

/-- **Eq. (21) (`\mu_1(Z)`)**: For any finite 2-complex `Z` with `e(Z) > 0`,
`\mu_1(Z) = 1/3 + (\chi(Z) + L(Z)/3) / e(Z)`. -/
theorem twoComplex_densityInvariant_one_eq {ι : Type*} [Finite ι]
    {Z : PreAbstractSimplicialComplex ι} (hdim : ∀ σ ∈ Z, σ.card ≤ 3)
    (he : 0 < Z.faceCount 1) :
    densityInvariant Z 1 =
      (((1 : ℝ) / 3 + ((Z.eulerChar : ℝ) + (edgeDegreeDeficit Z : ℝ) / 3) /
        (Z.faceCount 1 : ℝ)) : ℝ) := by
  rw [densityInvariant_def, ite_eq_right he.ne', EReal.coe_eq_coe_iff]
  have hrel : 3 * (Z.faceCount 0 : ℝ) =
      (Z.faceCount 1 : ℝ) + 3 * (Z.eulerChar : ℝ) + (edgeDegreeDeficit Z : ℝ) := by
    exact_mod_cast twoComplex_three_mul_faceCount_zero hdim
  have he_ne : (Z.faceCount 1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr he.ne'
  field_simp [he_ne]
  linarith

/-- **Eq. (21) (`\mu_2(Z)`)**: For any finite 2-complex `Z` with `f(Z) > 0`,
`\mu_2(Z) = 1/2 + (\chi(Z) + L(Z)/2) / f(Z)`. -/
theorem twoComplex_densityInvariant_two_eq {ι : Type*} [Finite ι]
    {Z : PreAbstractSimplicialComplex ι} (hdim : ∀ σ ∈ Z, σ.card ≤ 3)
    (hf : 0 < Z.faceCount 2) :
    densityInvariant Z 2 =
      (((1 : ℝ) / 2 + ((Z.eulerChar : ℝ) + (edgeDegreeDeficit Z : ℝ) / 2) /
        (Z.faceCount 2 : ℝ)) : ℝ) := by
  rw [densityInvariant_def, ite_eq_right hf.ne', EReal.coe_eq_coe_iff]
  have hrel : 2 * (Z.faceCount 0 : ℝ) =
      (Z.faceCount 2 : ℝ) + 2 * (Z.eulerChar : ℝ) + (edgeDegreeDeficit Z : ℝ) := by
    exact_mod_cast twoComplex_two_mul_faceCount_zero hdim
  have hf_ne : (Z.faceCount 2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hf.ne'
  field_simp [hf_ne]
  linarith

/-- For any finite combinatorial surface triangulation `S`,
`2 f_1(S) = 3 f_2(S) + f_1(\partial S)`. -/
theorem surfaceTriangulation_two_mul_edges_eq {ι : Type*} {S : AbstractSimplicialComplex ι}
    (hS : S.IsSurfaceTriangulation) :
    2 * (S.faceCount 1 : ℤ) =
      3 * (S.faceCount 2 : ℤ) + ((S.pseudomanifoldBoundary 2).faceCount 1 : ℤ) := by
  classical
  have _ : Finite ι := hS.finite
  let _ := Fintype.ofFinite ι
  have hweak := AbstractSimplicialComplex.isWeakPseudomanifold_iff.mp hS.isWeakPseudomanifold_two
  have hdoors := PreAbstractSimplicialComplex.finsum_ncard_facetDoors_eq (d := 2) (by omega)
    hweak hS.finite_faces (fun _ ↦ True)
  have hlhs : (∑ᶠ σ : {σ : Finset ι // σ ∈ S.toPreAbstractSimplicialComplex ∧ σ.card = 3},
      Set.ncard (PreAbstractSimplicialComplex.facetDoors (fun _ ↦ True) 2 σ.1)) =
      3 * S.faceCount 2 := by
    have hconst : ∀ σ : {σ : Finset ι // σ ∈ S.toPreAbstractSimplicialComplex ∧ σ.card = 3},
        Set.ncard (PreAbstractSimplicialComplex.facetDoors (fun _ ↦ True) 2 σ.1) = 3 := fun σ ↦ by
      have heq : PreAbstractSimplicialComplex.facetDoors (fun _ ↦ True) 2 σ.1 =
          ↑(σ.1.powersetCard 2) := by ext ρ; simp [Finset.mem_powersetCard]
      rw [heq, Set.ncard_coe_finset, Finset.card_powersetCard, σ.2.2]; decide
    have hSfin : {σ : Finset ι | σ ∈ S.toPreAbstractSimplicialComplex ∧ σ.card = 3}.Finite :=
      hS.finite_faces.subset fun _ hs ↦ hs.1
    have _ : Finite {σ : Finset ι // σ ∈ S.toPreAbstractSimplicialComplex ∧ σ.card = 3} := hSfin
    let _ := Fintype.ofFinite {σ : Finset ι // σ ∈ S.toPreAbstractSimplicialComplex ∧ σ.card = 3}
    rw [finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun σ _ ↦ hconst σ, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_comm, S.faceCount_def,
      PreAbstractSimplicialComplex.faceCount_def, Set.ncard_ofPred, Nat.card_eq_fintype_card]
  let Bset : Finset (Finset ι) :=
    Finset.univ.filter fun ρ ↦ S.toPreAbstractSimplicialComplex.IsBoundaryRidge 2 ρ
  let Iset : Finset (Finset ι) :=
    Finset.univ.filter fun ρ ↦ S.toPreAbstractSimplicialComplex.IsInteriorRidge 2 ρ
  let Eset : Finset (Finset ι) :=
    Finset.univ.filter fun ρ ↦ ρ ∈ S.toPreAbstractSimplicialComplex ∧ ρ.card = 2
  have hB_eq : Bset.card = (S.pseudomanifoldBoundary 2).faceCount 1 := by
    rw [PreAbstractSimplicialComplex.faceCount_def, ← Set.ncard_coe_finset]
    congr 1; ext ρ
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Bset, AbstractSimplicialComplex.pseudomanifoldBoundary_def,
      PreAbstractSimplicialComplex.mem_pseudomanifoldBoundary_iff,
      PreAbstractSimplicialComplex.isBoundaryRidge_iff, PreAbstractSimplicialComplex.isRidge_iff]
    refine ⟨fun ⟨⟨hρS, hρ2⟩, hinc⟩ ↦ ⟨⟨Finset.card_pos.mp (by omega),
        ⟨ρ, ⟨⟨hρS, hρ2⟩, hinc⟩, le_rfl⟩⟩, hρ2⟩,
      fun ⟨⟨_, τ, ⟨⟨hτS, hτ2⟩, hinc⟩, hρτ⟩, hρ2⟩ ↦ ?_⟩
    have heq : ρ = τ := Finset.eq_of_subset_of_card_le hρτ (by omega)
    subst heq; exact ⟨⟨hτS, hτ2⟩, hinc⟩
  have hE_eq : Eset.card = S.faceCount 1 := by
    rw [S.faceCount_def, PreAbstractSimplicialComplex.faceCount_def, ← Set.ncard_coe_finset]
    congr 1; ext ρ; simp [Eset]
  have hBI_disj : Disjoint Bset Iset := by
    rw [Finset.disjoint_left]; intro ρ hB hI
    have hb := (Finset.mem_filter.mp hB).2
    have hi := (Finset.mem_filter.mp hI).2
    rw [hweak.isInteriorRidge_iff_not_isBoundaryRidge] at hi
    exact hi.2 hb
  have hBI_union : Bset ∪ Iset = Eset := by
    ext ρ
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Bset, Iset, Eset]
    rw [hweak.isInteriorRidge_iff_not_isBoundaryRidge,
      PreAbstractSimplicialComplex.isBoundaryRidge_iff, PreAbstractSimplicialComplex.isRidge_iff]
    tauto
  have hBI_card : Bset.card + Iset.card = Eset.card := by
    rw [← Finset.card_union_of_disjoint hBI_disj, hBI_union]
  have hB_ncard : Set.ncard {ρ : Finset ι |
      S.toPreAbstractSimplicialComplex.IsBoundaryRidge 2 ρ ∧ True} = Bset.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext ρ; simp [Bset]
  have hI_ncard : Set.ncard {ρ : Finset ι |
      S.toPreAbstractSimplicialComplex.IsInteriorRidge 2 ρ ∧ True} = Iset.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext ρ; simp [Iset]
  rw [hlhs, hB_ncard, hI_ncard] at hdoors
  omega

/-- Every finite 1-dimensional link cycle `C` has `f_0(C) = f_1(C)` and `f_2(C) = 0`. -/
theorem isLinkCycle_faceCounts {ι : Type*} [Finite ι]
    {C : PreAbstractSimplicialComplex ι} (hC : C.IsLinkCycle) :
    C.faceCount 0 = C.faceCount 1 ∧ C.faceCount 2 = 0 := by
  classical
  let _ := Fintype.ofFinite ι
  have hC' := PreAbstractSimplicialComplex.isLinkCycle_iff.mp hC
  refine ⟨?_, ?_⟩
  · have hdeg : ∀ x ∈ C.vertices, C.oneSkeleton.degree x = 2 := fun x hx ↦ by
      rw [SimpleGraph.degree]
      have hset : (C.oneSkeleton.neighborFinset x : Set ι) = {w : ι | C.oneSkeleton.Adj x w} := by
        ext w; simp
      rw [← Set.ncard_coe_finset, hset]
      exact hC'.2.2.2.2 x hx
    have hhand := C.oneSkeleton.sum_degrees_eq_twice_card_edges
    let Vfin := (Set.toFinite C.vertices).toFinset
    have hVfin_coe : (Vfin : Set ι) = C.vertices := (Set.toFinite C.vertices).coe_toFinset
    have hsum_deg : ∑ x : ι, C.oneSkeleton.degree x = 2 * C.vertices.ncard := by
      rw [← Finset.sum_subset (Finset.subset_univ Vfin)]
      · calc
          ∑ x ∈ Vfin, C.oneSkeleton.degree x
            = ∑ _x ∈ Vfin, 2 := Finset.sum_congr rfl fun x hx ↦
                hdeg x ((Set.Finite.mem_toFinset _).mp hx)
          _ = Vfin.card * 2 := by simp
          _ = 2 * C.vertices.ncard := by
                rw [mul_comm, ← Set.ncard_coe_finset, hVfin_coe]
      · intro x _ hx_not
        rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw
        have hadj : C.oneSkeleton.Adj x w := (C.oneSkeleton.mem_neighborFinset x w).mp hw
        exact hx_not ((Set.Finite.mem_toFinset _).mpr
          (PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj hadj.symm))
    let symToFin : Sym2 ι → Finset ι :=
      Sym2.lift ⟨fun u w ↦ ({u, w} : Finset ι), fun _ _ ↦ Finset.pair_comm _ _⟩
    have hC_edges : C.faceCount 1 = C.oneSkeleton.edgeFinset.card := by
      rw [PreAbstractSimplicialComplex.faceCount_def,
        ← (Set.toFinite {σ : Finset ι | σ ∈ C ∧ σ.card = 2}).coe_toFinset, Set.ncard_coe_finset]
      symm
      refine Finset.card_bij (fun e _ ↦ symToFin e) (fun e he ↦ ?_) (fun e₁ he₁ e₂ _ h ↦ ?_)
        (fun σ hσ ↦ ?_)
      · rw [SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ u w =>
          obtain ⟨huw, hmem⟩ := PreAbstractSimplicialComplex.oneSkeleton_adj.mp he
          rw [Set.Finite.mem_toFinset]
          exact ⟨hmem, Finset.card_pair huw⟩
      · induction e₁ using Sym2.ind with
        | _ u₁ w₁ =>
          induction e₂ using Sym2.ind with
          | _ u₂ w₂ =>
            dsimp only [symToFin, Sym2.lift_mk] at h
            have hu₁ : u₁ ∈ ({u₂, w₂} : Finset ι) := h ▸ Finset.mem_insert_self u₁ {w₁}
            have hw₁ : w₁ ∈ ({u₂, w₂} : Finset ι) :=
              h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₁)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁ hw₁
            rcases hu₁ with rfl | rfl <;> rcases hw₁ with rfl | rfl
            · exact absurd rfl (PreAbstractSimplicialComplex.oneSkeleton_adj.mp
                (SimpleGraph.mem_edgeFinset.mp he₁)).1
            · rfl
            · exact Sym2.eq_swap
            · exact absurd rfl (PreAbstractSimplicialComplex.oneSkeleton_adj.mp
                (SimpleGraph.mem_edgeFinset.mp he₁)).1
      · rw [Set.Finite.mem_toFinset] at hσ
        obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.mp hσ.2
        refine ⟨s(u, w), SimpleGraph.mem_edgeFinset.mpr
          (PreAbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨huw, hσ.1⟩), rfl⟩
    have hC_verts : C.faceCount 0 = C.vertices.ncard := by
      rw [PreAbstractSimplicialComplex.faceCount_def]
      have hset : {σ : Finset ι | σ ∈ C ∧ σ.card = 1} =
          (fun v : ι ↦ ({v} : Finset ι)) '' C.vertices := by
        ext σ
        simp only [Set.mem_ofPred_eq, Set.mem_image, PreAbstractSimplicialComplex.mem_vertices]
        refine ⟨fun ⟨hσ, hc⟩ ↦ ?_, fun ⟨v, hv, h⟩ ↦ h ▸ ⟨hv, Finset.card_singleton v⟩⟩
        obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc
        exact ⟨v, hσ, rfl⟩
      rw [hset, Set.ncard_image_of_injective _ Finset.singleton_injective]
    omega
  · rw [PreAbstractSimplicialComplex.faceCount_def]
    have hempty : {σ : Finset ι | σ ∈ C ∧ σ.card = 3} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      fun σ ⟨hσ, hc⟩ ↦ by
        have hle := hC'.2.1.card_le hσ
        omega
    rw [hempty, Set.ncard_empty]

/-- **Example 3.8 (`Z = P^2 \cup_C D^2`)**: Let `Z` be the union of a triangulated real projective
plane `P` (embedded via `fP : ι₁ ↪ ι`) and a triangulated disk `D` (embedded via `fD : ι₂ ↪ ι`)
glued precisely along the boundary cycle `C = \partial D` of length `5`. Then `\chi(Z) = 2`,
`L(Z) = -5`, `\mu_1(Z) = 1/3 + 1/(3 e(Z))`, and `\mu_2(Z) = 1/2 - 1/(2 f(Z))`. -/
theorem example_rp2_union_disk_densityInvariants {ι ι₁ ι₂ : Type*} [Finite ι]
    {Z : PreAbstractSimplicialComplex ι}
    {P : AbstractSimplicialComplex ι₁} {D : AbstractSimplicialComplex ι₂}
    (hP : P.IsProjectivePlaneTriangulation) (hD : D.IsDiskTriangulation)
    (fP : ι₁ ↪ ι) (fD : ι₂ ↪ ι)
    (hZ_union : ∀ σ : Finset ι, σ ∈ Z ↔
      (∃ τ ∈ P, τ.map fP = σ) ∨ (∃ τ ∈ D, τ.map fD = σ))
    (hZ_inter : ∀ σ : Finset ι,
      ((∃ τ ∈ P, τ.map fP = σ) ∧ (∃ τ ∈ D, τ.map fD = σ)) ↔
      ∃ τ ∈ D.pseudomanifoldBoundary 2, τ.map fD = σ)
    (hC5 : (D.pseudomanifoldBoundary 2).faceCount 1 = 5) :
    Z.eulerChar = 2 ∧
    edgeDegreeDeficit Z = -5 ∧
    densityInvariant Z 1 = (((1 : ℝ) / 3 + 1 / (3 * (Z.faceCount 1 : ℝ))) : ℝ) ∧
    densityInvariant Z 2 = (((1 : ℝ) / 2 - 1 / (2 * (Z.faceCount 2 : ℝ))) : ℝ) := by
  classical
  let _ := Fintype.ofFinite ι
  have hP_closed := (AbstractSimplicialComplex.isProjectivePlaneTriangulation_iff.mp hP).1
  have hP_chi := (AbstractSimplicialComplex.isProjectivePlaneTriangulation_iff.mp hP).2.2
  have hD_punc := (AbstractSimplicialComplex.isDiskTriangulation_iff.mp hD).1
  have hD_chi := (AbstractSimplicialComplex.isDiskTriangulation_iff.mp hD).2.2
  have _ : Finite ι₁ := hP_closed.isSurfaceTriangulation.finite
  have _ : Finite ι₂ := hD_punc.isSurfaceTriangulation.finite
  have hdim : ∀ σ ∈ Z, σ.card ≤ 3 := fun σ hσ ↦ by
    rcases (hZ_union σ).mp hσ with ⟨τ, hτ, rfl⟩ | ⟨τ, hτ, rfl⟩
    · rw [Finset.card_map]
      exact hP_closed.isSurfaceTriangulation.isPure_two.card_le hτ
    · rw [Finset.card_map]
      exact hD_punc.isSurfaceTriangulation.isPure_two.card_le hτ
  have hfk : ∀ k : ℕ, Z.faceCount k + (D.pseudomanifoldBoundary 2).faceCount k =
      P.faceCount k + D.faceCount k := fun k ↦ by
    let FP : Finset (Finset ι) :=
      Finset.univ.filter fun σ ↦ (∃ τ ∈ P, τ.map fP = σ) ∧ σ.card = k + 1
    let FD : Finset (Finset ι) :=
      Finset.univ.filter fun σ ↦ (∃ τ ∈ D, τ.map fD = σ) ∧ σ.card = k + 1
    have hZ_eq : Z.faceCount k = (FP ∪ FD).card := by
      rw [PreAbstractSimplicialComplex.faceCount_def, ← Set.ncard_coe_finset]
      congr 1; ext σ
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_union, FP, FD, Finset.mem_filter,
        Finset.mem_univ, true_and, hZ_union]
      exact or_and_right
    have hP_eq : P.faceCount k = FP.card := by
      rw [P.faceCount_def, PreAbstractSimplicialComplex.faceCount_def, ← Set.ncard_coe_finset]
      have hset : (FP : Set (Finset ι)) =
          (fun τ : Finset ι₁ ↦ τ.map fP) ''
            {τ : Finset ι₁ | τ ∈ P.toPreAbstractSimplicialComplex ∧ τ.card = k + 1} := by
        ext σ
        simp only [Finset.mem_coe, FP, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_image, Set.mem_ofPred_eq,
          AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex]
        constructor
        · rintro ⟨⟨τ, hτ, rfl⟩, hc⟩
          exact ⟨τ, ⟨hτ, by simpa using hc⟩, rfl⟩
        · rintro ⟨τ, ⟨hτ, hc⟩, rfl⟩
          exact ⟨⟨τ, hτ, rfl⟩, by simpa using hc⟩
      rw [hset, Set.ncard_image_of_injective _ (Finset.map_injective fP)]
    have hD_eq : D.faceCount k = FD.card := by
      rw [D.faceCount_def, PreAbstractSimplicialComplex.faceCount_def, ← Set.ncard_coe_finset]
      have hset : (FD : Set (Finset ι)) =
          (fun τ : Finset ι₂ ↦ τ.map fD) ''
            {τ : Finset ι₂ | τ ∈ D.toPreAbstractSimplicialComplex ∧ τ.card = k + 1} := by
        ext σ
        simp only [Finset.mem_coe, FD, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_image, Set.mem_ofPred_eq,
          AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex]
        constructor
        · rintro ⟨⟨τ, hτ, rfl⟩, hc⟩
          exact ⟨τ, ⟨hτ, by simpa using hc⟩, rfl⟩
        · rintro ⟨τ, ⟨hτ, hc⟩, rfl⟩
          exact ⟨⟨τ, hτ, rfl⟩, by simpa using hc⟩
      rw [hset, Set.ncard_image_of_injective _ (Finset.map_injective fD)]
    have hI_eq : (D.pseudomanifoldBoundary 2).faceCount k = (FP ∩ FD).card := by
      rw [PreAbstractSimplicialComplex.faceCount_def, ← Set.ncard_coe_finset]
      have hset : ((FP ∩ FD : Finset (Finset ι)) : Set (Finset ι)) =
          (fun τ : Finset ι₂ ↦ τ.map fD) ''
            {τ : Finset ι₂ | τ ∈ D.pseudomanifoldBoundary 2 ∧ τ.card = k + 1} := by
        ext σ
        simp only [Finset.mem_coe, Finset.mem_inter, FP, FD, Finset.mem_filter, Finset.mem_univ,
          true_and, Set.mem_image, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨hσP, hc⟩, ⟨hσD, _⟩⟩
          obtain ⟨τ, hτ, rfl⟩ := (hZ_inter σ).mp ⟨hσP, hσD⟩
          exact ⟨τ, ⟨hτ, by simpa using hc⟩, rfl⟩
        · rintro ⟨τ, ⟨hτ, hc⟩, rfl⟩
          obtain ⟨hP', hD'⟩ := (hZ_inter (τ.map fD)).mpr ⟨τ, hτ, rfl⟩
          have hc' : (τ.map fD).card = k + 1 := by simpa using hc
          exact ⟨⟨hP', hc'⟩, ⟨hD', hc'⟩⟩
      rw [hset, Set.ncard_image_of_injective _ (Finset.map_injective fD)]
    rw [hZ_eq, hP_eq, hD_eq, hI_eq]
    exact Finset.card_union_add_card_inter FP FD
  obtain ⟨hC01, hC2⟩ := isLinkCycle_faceCounts hD_punc.pseudomanifoldBoundary_isLinkCycle
  have hf0 := hfk 0; have hf1 := hfk 1; have hf2 := hfk 2
  have hP_eul : (P.faceCount 0 : ℤ) - (P.faceCount 1 : ℤ) + (P.faceCount 2 : ℤ) = 1 := by
    have := hP_closed.isSurfaceTriangulation.eulerChar_eq; omega
  have hD_eul : (D.faceCount 0 : ℤ) - (D.faceCount 1 : ℤ) + (D.faceCount 2 : ℤ) = 1 := by
    have := hD_punc.isSurfaceTriangulation.eulerChar_eq; omega
  have hZ_eul_eq : Z.eulerChar =
      (Z.faceCount 0 : ℤ) - (Z.faceCount 1 : ℤ) + (Z.faceCount 2 : ℤ) := by
    rw [Z.eulerChar_eq_sum_faceCount (Set.toFinite _) hdim,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    ring
  have hchi : Z.eulerChar = 2 := by omega
  have hP_hand : 2 * (P.faceCount 1 : ℤ) = 3 * (P.faceCount 2 : ℤ) := by
    exact_mod_cast hP_closed.two_mul_faceCount_one_eq_three_mul_faceCount_two
  have hD_hand := surfaceTriangulation_two_mul_edges_eq hD_punc.isSurfaceTriangulation
  have hL : edgeDegreeDeficit Z = -5 := by
    rw [edgeDegreeDeficit_eq_two_mul_sub_three_mul]
    omega
  have hP1_pos : 0 < P.faceCount 1 := closedSurface_faceCount_one_pos hP_closed
  have hP2_pos : 0 < P.faceCount 2 := closedSurface_faceCount_two_pos hP_closed
  have hD1_ge : 5 ≤ D.faceCount 1 := by
    have hsub : {σ : Finset ι₂ | σ ∈ D.pseudomanifoldBoundary 2 ∧ σ.card = 2} ⊆
        {σ : Finset ι₂ | σ ∈ D.toPreAbstractSimplicialComplex ∧ σ.card = 2} := fun σ ⟨hB, hc⟩ ↦ by
      rw [← AbstractSimplicialComplex.pseudomanifoldBoundary_toPreAbstractSimplicialComplex,
        PreAbstractSimplicialComplex.mem_pseudomanifoldBoundary_iff] at hB
      obtain ⟨_, ρ, hρ, hσρ⟩ := hB
      have hρD := (PreAbstractSimplicialComplex.isRidge_iff.mp
        (PreAbstractSimplicialComplex.isBoundaryRidge_iff.mp hρ).1).1
      exact ⟨(D.toPreAbstractSimplicialComplex.isRelLowerSet_faces hρD).2 hσρ
        (Finset.card_pos.mp (by omega)), hc⟩
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [← PreAbstractSimplicialComplex.faceCount_def,
      ← PreAbstractSimplicialComplex.faceCount_def, ← D.faceCount_def, hC5] at hle
    exact hle
  have he : 0 < Z.faceCount 1 := by omega
  have hf : 0 < Z.faceCount 2 := by omega
  have he_ne : (Z.faceCount 1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr he.ne'
  have hf_ne : (Z.faceCount 2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hf.ne'
  refine ⟨hchi, hL, ?_, ?_⟩
  · rw [twoComplex_densityInvariant_one_eq hdim he, hchi, hL, EReal.coe_eq_coe_iff]
    push_cast
    field_simp [he_ne]
    ring
  · rw [twoComplex_densityInvariant_two_eq hdim hf, hchi, hL, EReal.coe_eq_coe_iff]
    push_cast
    field_simp [hf_ne]
    ring

/-! #### 2a. Explicit Example 3.8 witness `Z = P^2 \cup_C D^2` on `Fin 7` -/

private def diskFiveList : List (Fin 6 × Fin 6 × Fin 6) :=
  [(0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 1, 5)]

private def diskFivePos : List (Fin 6 × Fin 6 × Fin 6) :=
  [(0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 5)]

/-- The five-triangle cone disk triangulation on `Fin 6` (center `0`, boundary 5-cycle
`1 - 2 - 3 - 4 - 5 - 1`). -/
def diskFiveCone : AbstractSimplicialComplex (Fin 6) :=
  AbstractSimplicialComplex.ofTriangles
    {{0, 1, 2}, {0, 2, 3}, {0, 3, 4}, {0, 4, 5}, {0, 1, 5}}
    (fun v ↦ by fin_cases v <;> simp)

private lemma diskFiveCone_eq_ofList :
    diskFiveCone = AbstractSimplicialComplex.ofTriangles (DiskCheck.listTris diskFiveList)
      (DiskCheck.cover_ofList diskFiveList (by decide)) := by
  have heq : ({{0, 1, 2}, {0, 2, 3}, {0, 3, 4}, {0, 4, 5}, {0, 1, 5}} : Finset (Finset (Fin 6))) =
      DiskCheck.listTris diskFiveList := by decide
  exact SetLike.ext fun σ ↦ by
    simp [diskFiveCone, AbstractSimplicialComplex.mem_ofTriangles_iff, heq]

/-- `diskFiveCone` is a combinatorial disk triangulation with boundary cycle of length `5`. -/
theorem isDiskTriangulation_diskFiveCone :
    diskFiveCone.IsDiskTriangulation ∧ (diskFiveCone.pseudomanifoldBoundary 2).faceCount 1 = 5 := by
  rw [diskFiveCone_eq_ofList]
  have h := DiskCheck.isDiskTriangulation_ofTriList diskFiveList diskFivePos
    ![true, false, false, false, false, false]
    [0, 1, 2, 3, 4, 5] [1, 2, 3, 4, 5]
    ![[1, 2, 3, 4, 5], [2, 0, 5], [1, 0, 3], [2, 0, 4], [3, 0, 5], [1, 0, 4]]
    (DiskCheck.cover_ofList diskFiveList (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨h.1, h.2.2⟩

/-- `rp2Six` is a combinatorial real projective plane triangulation. -/
theorem isProjectivePlaneTriangulation_rp2Six :
    AbstractSimplicialComplex.rp2Six.IsProjectivePlaneTriangulation := by
  obtain ⟨e⟩ := AbstractSimplicialComplex.nonempty_simplicialEquiv_projectivePlaneP1_rp2Six
  exact (AbstractSimplicialComplex.isProjectivePlaneTriangulation_iff_of_simplicialEquiv e).mpr
    AbstractSimplicialComplex.isProjectivePlaneTriangulation_projectivePlaneP1

/-- The non-contractible 5-cycle `1 - 4 - 2 - 5 - 3 - 1` in `rp2Six`. -/
def rp2SixNonContractibleCycle : Finset (Finset (Fin 6)) :=
  {{1, 4}, {2, 4}, {2, 5}, {3, 5}, {1, 3}}

/-- The 5-cycle `1 - 4 - 2 - 5 - 3 - 1` is not a `\mathbb{Z}_2`-boundary of any 2-chain in
`rp2Six` (representing the nontrivial homology class in `H_1(\mathbb{RP}^2; \mathbb{Z}_2)`). -/
theorem rp2Six_fiveCycle_not_z2Boundary :
    ¬ ∃ s : Finset (Finset (Fin 6)), s ⊆ AbstractSimplicialComplex.rp2SixTriangles ∧
      ∀ e : Finset (Fin 6), e ∈ AbstractSimplicialComplex.rp2Six → e.card = 2 →
        (s.filter fun t ↦ e ⊆ t).card % 2 =
          if e ∈ rp2SixNonContractibleCycle then 1 else 0 := by
  rintro ⟨s, hs, hbd⟩
  have hpair : ∀ (e t₁ t₂ : Finset (Fin 6)), t₁ ≠ t₂ →
      AbstractSimplicialComplex.rp2SixTriangles.filter (fun t ↦ e ⊆ t) = {t₁, t₂} →
      (s.filter fun t ↦ e ⊆ t).card =
        (if t₁ ∈ s then 1 else 0) + (if t₂ ∈ s then 1 else 0) := by
    intro e t₁ t₂ hne hfil
    have heq : s.filter (fun t ↦ e ⊆ t) = ({t₁, t₂} : Finset (Finset (Fin 6))).filter (· ∈ s) := by
      ext t
      simp only [Finset.mem_filter]
      constructor
      · intro ⟨ht, het⟩
        have hmem : t ∈ AbstractSimplicialComplex.rp2SixTriangles.filter (fun t ↦ e ⊆ t) :=
          Finset.mem_filter.mpr ⟨hs ht, het⟩
        rw [hfil] at hmem
        exact ⟨hmem, ht⟩
      · intro ⟨hmem, ht⟩
        rw [← hfil, Finset.mem_filter] at hmem
        exact ⟨ht, hmem.2⟩
    rw [heq]
    by_cases h1 : t₁ ∈ s <;> by_cases h2 : t₂ ∈ s
    · have : ({t₁, t₂} : Finset _).filter (· ∈ s) = {t₁, t₂} := by
        ext t; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨And.left, fun h ↦ ⟨h, h.elim (· ▸ h1) (· ▸ h2)⟩⟩
      rw [this, Finset.card_pair hne]; simp [h1, h2]
    · have : ({t₁, t₂} : Finset _).filter (· ∈ s) = {t₁} := by
        ext t; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨h, hts⟩ ↦ h.elim id (fun ht2 ↦ absurd (ht2 ▸ hts) h2),
          fun h ↦ ⟨Or.inl h, h ▸ h1⟩⟩
      rw [this]; simp [h1, h2]
    · have : ({t₁, t₂} : Finset _).filter (· ∈ s) = {t₂} := by
        ext t; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨h, hts⟩ ↦ h.elim (fun ht1 ↦ absurd (ht1 ▸ hts) h1) id,
          fun h ↦ ⟨Or.inr h, h ▸ h2⟩⟩
      rw [this]; simp [h1, h2]
    · have : ({t₁, t₂} : Finset _).filter (· ∈ s) = ∅ := by
        ext t; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, iff_false]
        rintro ⟨rfl | rfl, hts⟩ <;> [exact h1 hts; exact h2 hts]
      rw [this]; simp [h1, h2]
  have hequiv : ∀ (e t₁ t₂ : Finset (Fin 6)), t₁ ≠ t₂ →
      e ∈ AbstractSimplicialComplex.rp2Six → e.card = 2 → e ∉ rp2SixNonContractibleCycle →
      AbstractSimplicialComplex.rp2SixTriangles.filter (fun t ↦ e ⊆ t) = {t₁, t₂} →
      (t₁ ∈ s ↔ t₂ ∈ s) := fun e t₁ t₂ hne heM hec henot hfil ↦ by
    have hb := hbd e heM hec
    rw [ite_eq_right henot, hpair e t₁ t₂ hne hfil] at hb
    by_cases h1 : t₁ ∈ s <;> by_cases h2 : t₂ ∈ s <;> simp_all
  have h12 : ({0, 1, 2} : Finset (Fin 6)) ∈ s ↔ ({0, 2, 3} : Finset (Fin 6)) ∈ s :=
    hequiv {0, 2} {0, 1, 2} {0, 2, 3} (by decide)
      (AbstractSimplicialComplex.mem_rp2Six_iff.mpr
        (by rw [AbstractSimplicialComplex.rp2SixTriangles_def]; decide))
      (by decide) (by decide) (by rw [AbstractSimplicialComplex.rp2SixTriangles_def]; decide)
  have h23 : ({0, 2, 3} : Finset (Fin 6)) ∈ s ↔ ({0, 3, 4} : Finset (Fin 6)) ∈ s :=
    hequiv {0, 3} {0, 2, 3} {0, 3, 4} (by decide)
      (AbstractSimplicialComplex.mem_rp2Six_iff.mpr
        (by rw [AbstractSimplicialComplex.rp2SixTriangles_def]; decide))
      (by decide) (by decide) (by rw [AbstractSimplicialComplex.rp2SixTriangles_def]; decide)
  have ha1b1 : ({0, 1, 2} : Finset (Fin 6)) ∈ s ↔ ({1, 2, 4} : Finset (Fin 6)) ∈ s :=
    hequiv {1, 2} {0, 1, 2} {1, 2, 4} (by decide)
      (AbstractSimplicialComplex.mem_rp2Six_iff.mpr
        (by rw [AbstractSimplicialComplex.rp2SixTriangles_def]; decide))
      (by decide) (by decide) (by rw [AbstractSimplicialComplex.rp2SixTriangles_def]; decide)
  have ha3b3 : ({0, 3, 4} : Finset (Fin 6)) ∈ s ↔ ({1, 3, 4} : Finset (Fin 6)) ∈ s :=
    hequiv {3, 4} {0, 3, 4} {1, 3, 4} (by decide)
      (AbstractSimplicialComplex.mem_rp2Six_iff.mpr
        (by rw [AbstractSimplicialComplex.rp2SixTriangles_def]; decide))
      (by decide) (by decide) (by rw [AbstractSimplicialComplex.rp2SixTriangles_def]; decide)
  have hsame : ({1, 2, 4} : Finset (Fin 6)) ∈ s ↔ ({1, 3, 4} : Finset (Fin 6)) ∈ s :=
    ha1b1.symm.trans (h12.trans (h23.trans ha3b3))
  have hb14 := hbd {1, 4}
    (AbstractSimplicialComplex.mem_rp2Six_iff.mpr
      (by rw [AbstractSimplicialComplex.rp2SixTriangles_def]; decide))
    (by decide)
  rw [ite_eq_left (by decide : ({1, 4} : Finset (Fin 6)) ∈ rp2SixNonContractibleCycle),
    hpair {1, 4} {1, 2, 4} {1, 3, 4} (by decide)
      (by rw [AbstractSimplicialComplex.rp2SixTriangles_def]; decide)] at hb14
  by_cases h1 : ({1, 2, 4} : Finset (Fin 6)) ∈ s <;> simp_all

private def rp2DiskMap : Fin 6 ↪ Fin 7 :=
  ⟨![6, 1, 4, 2, 5, 3], by decide⟩

private def rp2UnionDiskTris : Finset (Finset (Fin 7)) :=
  {{0, 1, 2}, {0, 2, 3}, {0, 3, 4}, {0, 4, 5}, {0, 1, 5},
   {1, 2, 4}, {2, 3, 5}, {1, 3, 4}, {2, 4, 5}, {1, 3, 5},
   {1, 4, 6}, {2, 4, 6}, {2, 5, 6}, {3, 5, 6}, {1, 3, 6}}

/-- Explicit 7-vertex triangulation of `Z = P^2 \cup_C D^2` (Example 3.8): `rp2Six` on
`{0, 1, 2, 3, 4, 5}` glued to `diskFiveCone` (apex `6`) along the non-contractible 5-cycle
`1 - 4 - 2 - 5 - 3 - 1`. -/
def rp2UnionDisk : AbstractSimplicialComplex (Fin 7) :=
  AbstractSimplicialComplex.ofTriangles
    {{0, 1, 2}, {0, 2, 3}, {0, 3, 4}, {0, 4, 5}, {0, 1, 5},
     {1, 2, 4}, {2, 3, 5}, {1, 3, 4}, {2, 4, 5}, {1, 3, 5},
     {1, 4, 6}, {2, 4, 6}, {2, 5, 6}, {3, 5, 6}, {1, 3, 6}}
    (fun v ↦ by fin_cases v <;> simp)

/-- **Explicit Example 3.8 verification**: `rp2UnionDisk` satisfies `\chi(Z) = 2`, `L(Z) = -5`,
`f_0(Z) = 7`, `f_1(Z) = 20`, `f_2(Z) = 15`, `\mu_1(Z) = 7/20 = 1/3 + 1/(3 e(Z))`, and
`\mu_2(Z) = 7/15 = 1/2 - 1/(2 f(Z))`. -/
theorem rp2UnionDisk_densityInvariants :
    rp2UnionDisk.eulerChar = 2 ∧
    edgeDegreeDeficit rp2UnionDisk.toPreAbstractSimplicialComplex = -5 ∧
    rp2UnionDisk.faceCount 0 = 7 ∧
    rp2UnionDisk.faceCount 1 = 20 ∧
    rp2UnionDisk.faceCount 2 = 15 ∧
    densityInvariant rp2UnionDisk.toPreAbstractSimplicialComplex 1 =
      (((1 : ℝ) / 3 + 1 / (3 * (rp2UnionDisk.faceCount 1 : ℝ))) : ℝ) ∧
    densityInvariant rp2UnionDisk.toPreAbstractSimplicialComplex 2 =
      (((1 : ℝ) / 2 - 1 / (2 * (rp2UnionDisk.faceCount 2 : ℝ))) : ℝ) := by
  have hrp2_img :
      AbstractSimplicialComplex.rp2SixTriangles.image (Finset.map Fin.castSuccEmb) =
        {{0, 1, 2}, {0, 2, 3}, {0, 3, 4}, {0, 4, 5}, {0, 1, 5},
         {1, 2, 4}, {2, 3, 5}, {1, 3, 4}, {2, 4, 5}, {1, 3, 5}} := by
    rw [AbstractSimplicialComplex.rp2SixTriangles_def]; decide
  have hdisk_img :
      ({{0, 1, 2}, {0, 2, 3}, {0, 3, 4}, {0, 4, 5}, {0, 1, 5}} : Finset (Finset (Fin 6))).image
          (Finset.map rp2DiskMap) =
        {{1, 4, 6}, {2, 4, 6}, {2, 5, 6}, {3, 5, 6}, {1, 3, 6}} := by decide
  have hunion_tris : rp2UnionDiskTris =
      AbstractSimplicialComplex.rp2SixTriangles.image (Finset.map Fin.castSuccEmb) ∪
        ({{0, 1, 2}, {0, 2, 3}, {0, 3, 4}, {0, 4, 5}, {0, 1, 5}} :
          Finset (Finset (Fin 6))).image (Finset.map rp2DiskMap) := by
    rw [hrp2_img, hdisk_img]; decide
  have hP'_mem : ∀ σ : Finset (Fin 7), (∃ τ ∈ AbstractSimplicialComplex.rp2Six,
        τ.map Fin.castSuccEmb = σ) ↔
      σ.Nonempty ∧
        ∃ t ∈ AbstractSimplicialComplex.rp2SixTriangles.image (Finset.map Fin.castSuccEmb),
          σ ⊆ t := fun σ ↦ by
    simp only [AbstractSimplicialComplex.mem_rp2Six_iff, Finset.mem_image]
    constructor
    · rintro ⟨τ, ⟨hτne, t, ht, hτt⟩, rfl⟩
      exact ⟨hτne.map, t.map Fin.castSuccEmb, ⟨t, ht, rfl⟩, Finset.map_subset_map.mpr hτt⟩
    · rintro ⟨hσne, _, ⟨t, ht, rfl⟩, hsub⟩
      let τ := t.filter fun v ↦ Fin.castSuccEmb v ∈ σ
      have himg : τ.map Fin.castSuccEmb = σ := by
        ext x; simp only [τ, Finset.mem_map, Finset.mem_filter]
        refine ⟨fun ⟨v, ⟨_, h⟩, hEq⟩ ↦ hEq ▸ h, fun hx ↦ ?_⟩
        obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp (hsub hx)
        exact ⟨v, ⟨hv, hx⟩, rfl⟩
      have hτne : τ.Nonempty := by
        obtain ⟨x, hx⟩ := hσne
        obtain ⟨v, hv, _⟩ := Finset.mem_map.mp (himg ▸ hx)
        exact ⟨v, hv⟩
      exact ⟨τ, ⟨hτne, t, ht, Finset.filter_subset _ t⟩, himg⟩
  have hD'_mem : ∀ σ : Finset (Fin 7), (∃ τ ∈ diskFiveCone, τ.map rp2DiskMap = σ) ↔
      σ.Nonempty ∧
        ∃ t ∈ ({{0, 1, 2}, {0, 2, 3}, {0, 3, 4}, {0, 4, 5}, {0, 1, 5}} :
            Finset (Finset (Fin 6))).image (Finset.map rp2DiskMap),
          σ ⊆ t := fun σ ↦ by
    simp only [diskFiveCone, AbstractSimplicialComplex.mem_ofTriangles_iff, Finset.mem_image]
    constructor
    · rintro ⟨τ, ⟨hτne, t, ht, hτt⟩, rfl⟩
      exact ⟨hτne.map, t.map rp2DiskMap, ⟨t, ht, rfl⟩, Finset.map_subset_map.mpr hτt⟩
    · rintro ⟨hσne, _, ⟨t, ht, rfl⟩, hsub⟩
      let τ := t.filter fun v ↦ rp2DiskMap v ∈ σ
      have himg : τ.map rp2DiskMap = σ := by
        ext x; simp only [τ, Finset.mem_map, Finset.mem_filter]
        refine ⟨fun ⟨v, ⟨_, h⟩, hEq⟩ ↦ hEq ▸ h, fun hx ↦ ?_⟩
        obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp (hsub hx)
        exact ⟨v, ⟨hv, hx⟩, rfl⟩
      have hτne : τ.Nonempty := by
        obtain ⟨x, hx⟩ := hσne
        obtain ⟨v, hv, _⟩ := Finset.mem_map.mp (himg ▸ hx)
        exact ⟨v, hv⟩
      exact ⟨τ, ⟨hτne, t, ht, Finset.filter_subset _ t⟩, himg⟩
  have hZ_union : ∀ σ : Finset (Fin 7), σ ∈ rp2UnionDisk.toPreAbstractSimplicialComplex ↔
      (∃ τ ∈ AbstractSimplicialComplex.rp2Six, τ.map Fin.castSuccEmb = σ) ∨
      (∃ τ ∈ diskFiveCone, τ.map rp2DiskMap = σ) := fun σ ↦ by
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, rp2UnionDisk,
      AbstractSimplicialComplex.mem_ofTriangles_iff, hP'_mem, hD'_mem]
    change (σ.Nonempty ∧ ∃ t ∈ rp2UnionDiskTris, σ ⊆ t) ↔ _
    rw [hunion_tris]
    simp only [Finset.mem_union]
    constructor
    · rintro ⟨hσne, t, htP | htD, hsub⟩
      · exact Or.inl ⟨hσne, t, htP, hsub⟩
      · exact Or.inr ⟨hσne, t, htD, hsub⟩
    · rintro (⟨hσne, t, htP, hsub⟩ | ⟨hσne, t, htD, hsub⟩)
      · exact ⟨hσne, t, Or.inl htP, hsub⟩
      · exact ⟨hσne, t, Or.inr htD, hsub⟩
  have hbdry_disk : ∀ τ : Finset (Fin 6), τ ∈ diskFiveCone.pseudomanifoldBoundary 2 ↔
      τ.Nonempty ∧ ∃ e ∈ ({{1, 2}, {2, 3}, {3, 4}, {4, 5}, {1, 5}} : Finset (Finset (Fin 6))),
        τ ⊆ e := fun τ ↦ by
    rw [← AbstractSimplicialComplex.pseudomanifoldBoundary_toPreAbstractSimplicialComplex,
      PreAbstractSimplicialComplex.mem_pseudomanifoldBoundary_iff]
    refine and_congr_right fun _ ↦ ?_
    have hbr_iff : ∀ ρ : Finset (Fin 6),
        diskFiveCone.toPreAbstractSimplicialComplex.IsBoundaryRidge 2 ρ ↔
          ρ ∈ ({{1, 2}, {2, 3}, {3, 4}, {4, 5}, {1, 5}} : Finset (Finset (Fin 6))) := fun ρ ↦ by
      rw [PreAbstractSimplicialComplex.isBoundaryRidge_iff_ncard_of_finite (Set.toFinite _),
        PreAbstractSimplicialComplex.isRidge_iff]
      let F5 : Finset (Finset (Fin 6)) := {{0, 1, 2}, {0, 2, 3}, {0, 3, 4}, {0, 4, 5}, {0, 1, 5}}
      have hinc : (diskFiveCone.toPreAbstractSimplicialComplex.incidentFacets 2 ρ).ncard =
          (F5.filter (fun t ↦ ρ ⊆ t)).card := by
        have hset : diskFiveCone.toPreAbstractSimplicialComplex.incidentFacets 2 ρ =
            ↑(F5.filter (fun t ↦ ρ ⊆ t)) := by
          ext s
          simp only [PreAbstractSimplicialComplex.mem_incidentFacets_iff,
            AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, diskFiveCone,
            AbstractSimplicialComplex.mem_ofTriangles_iff, Finset.mem_coe, Finset.mem_filter]
          have h3 : ∀ t ∈ F5, t.card = 3 := by decide
          refine ⟨fun ⟨⟨_, t, ht, hst⟩, hρs, hsc⟩ ↦
              ⟨(Finset.eq_of_subset_of_card_le hst (by rw [hsc, h3 t ht])) ▸ ht, hρs⟩,
            fun ⟨hs, hρs⟩ ↦ ⟨⟨Finset.card_pos.mp (by rw [h3 s hs]; omega), s, hs,
              Finset.Subset.rfl⟩, hρs, h3 s hs⟩⟩
        rw [hset, Set.ncard_coe_finset]
      rw [hinc, AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, diskFiveCone,
        AbstractSimplicialComplex.mem_ofTriangles_iff]
      clear hinc
      revert ρ; decide
    exact ⟨fun ⟨ρ, hρ, hsub⟩ ↦ ⟨ρ, (hbr_iff ρ).mp hρ, hsub⟩,
      fun ⟨ρ, hρ, hsub⟩ ↦ ⟨ρ, (hbr_iff ρ).mpr hρ, hsub⟩⟩
  have hZ_inter : ∀ σ : Finset (Fin 7),
      ((∃ τ ∈ AbstractSimplicialComplex.rp2Six, τ.map Fin.castSuccEmb = σ) ∧
        (∃ τ ∈ diskFiveCone, τ.map rp2DiskMap = σ)) ↔
      ∃ τ ∈ diskFiveCone.pseudomanifoldBoundary 2, τ.map rp2DiskMap = σ := fun σ ↦ by
    rw [hP'_mem, hD'_mem, hrp2_img, hdisk_img]
    have hRHS : (∃ τ ∈ diskFiveCone.pseudomanifoldBoundary 2, τ.map rp2DiskMap = σ) ↔
        σ.Nonempty ∧ ∃ e ∈ ({{1, 4}, {2, 4}, {2, 5}, {3, 5}, {1, 3}} : Finset (Finset (Fin 7))),
          σ ⊆ e := by
      have himg5 : ({{1, 2}, {2, 3}, {3, 4}, {4, 5}, {1, 5}} : Finset (Finset (Fin 6))).image
          (Finset.map rp2DiskMap) = {{1, 4}, {2, 4}, {2, 5}, {3, 5}, {1, 3}} := by decide
      rw [← himg5]
      simp only [hbdry_disk, Finset.mem_image]
      constructor
      · rintro ⟨τ, ⟨hτne, e, he, hτe⟩, rfl⟩
        exact ⟨hτne.map, e.map rp2DiskMap, ⟨e, he, rfl⟩, Finset.map_subset_map.mpr hτe⟩
      · rintro ⟨hσne, _, ⟨e, he, rfl⟩, hsub⟩
        let τ := e.filter fun v ↦ rp2DiskMap v ∈ σ
        have himg : τ.map rp2DiskMap = σ := by
          ext x; simp only [τ, Finset.mem_map, Finset.mem_filter]
          refine ⟨fun ⟨v, ⟨_, h⟩, hEq⟩ ↦ hEq ▸ h, fun hx ↦ ?_⟩
          obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp (hsub hx)
          exact ⟨v, ⟨hv, hx⟩, rfl⟩
        have hτne : τ.Nonempty := by
          obtain ⟨x, hx⟩ := hσne
          obtain ⟨v, hv, _⟩ := Finset.mem_map.mp (himg ▸ hx)
          exact ⟨v, hv⟩
        exact ⟨τ, ⟨hτne, e, he, Finset.filter_subset _ e⟩, himg⟩
    rw [hRHS]
    clear hRHS
    constructor
    · rintro ⟨⟨hσne, t₁, ht₁, hsub₁⟩, ⟨_, t₂, ht₂, hsub₂⟩⟩
      rw [← hrp2_img] at ht₁
      obtain ⟨t₀, _, rfl⟩ := Finset.mem_image.mp ht₁
      have hnot6 : (6 : Fin 7) ∉ σ := fun h6 ↦ by
        obtain ⟨v, _, hv⟩ := Finset.mem_map.mp (hsub₁ h6)
        exact absurd (congrArg Fin.val hv) (Nat.ne_of_lt v.2)
      have hdrop6 : ∀ {a b : Fin 7}, σ ⊆ {a, b, 6} → σ ⊆ {a, b} := by
        intro a b hsub x hx
        have hmem := hsub hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
        rcases hmem with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hx hnot6
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht₂
      rcases ht₂ with rfl | rfl | rfl | rfl | rfl
      · exact ⟨hσne, {1, 4}, by simp, hdrop6 hsub₂⟩
      · exact ⟨hσne, {2, 4}, by simp, hdrop6 hsub₂⟩
      · exact ⟨hσne, {2, 5}, by simp, hdrop6 hsub₂⟩
      · exact ⟨hσne, {3, 5}, by simp, hdrop6 hsub₂⟩
      · exact ⟨hσne, {1, 3}, by simp, hdrop6 hsub₂⟩
    · rintro ⟨hσne, e, he, hsub⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      · exact ⟨⟨hσne, {1, 2, 4}, by simp, hsub.trans (by decide)⟩,
          ⟨hσne, {1, 4, 6}, by simp, hsub.trans (by decide)⟩⟩
      · exact ⟨⟨hσne, {1, 2, 4}, by simp, hsub.trans (by decide)⟩,
          ⟨hσne, {2, 4, 6}, by simp, hsub.trans (by decide)⟩⟩
      · exact ⟨⟨hσne, {2, 3, 5}, by simp, hsub.trans (by decide)⟩,
          ⟨hσne, {2, 5, 6}, by simp, hsub.trans (by decide)⟩⟩
      · exact ⟨⟨hσne, {2, 3, 5}, by simp, hsub.trans (by decide)⟩,
          ⟨hσne, {3, 5, 6}, by simp, hsub.trans (by decide)⟩⟩
      · exact ⟨⟨hσne, {1, 3, 4}, by simp, hsub.trans (by decide)⟩,
          ⟨hσne, {1, 3, 6}, by simp, hsub.trans (by decide)⟩⟩
  obtain ⟨hchi, hL, hμ1, hμ2⟩ := example_rp2_union_disk_densityInvariants
    isProjectivePlaneTriangulation_rp2Six isDiskTriangulation_diskFiveCone.1
    Fin.castSuccEmb rp2DiskMap hZ_union hZ_inter isDiskTriangulation_diskFiveCone.2
  have hdimZ : ∀ σ ∈ rp2UnionDisk.toPreAbstractSimplicialComplex, σ.card ≤ 3 := fun σ hσ ↦ by
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, rp2UnionDisk,
      AbstractSimplicialComplex.mem_ofTriangles_iff] at hσ
    obtain ⟨_, t, ht, hsub⟩ := hσ
    have hcard : t.card ≤ 3 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl <;> decide
    exact (Finset.card_le_card hsub).trans hcard
  have hf0 : rp2UnionDisk.faceCount 0 = 7 := by
    rw [AbstractSimplicialComplex.faceCount_zero_eq_natCard, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have hrel1 := twoComplex_three_mul_faceCount_zero hdimZ
  have hrel2 := twoComplex_two_mul_faceCount_zero hdimZ
  simp only [AbstractSimplicialComplex.toPreAbstractSimplicialComplex_faceCount,
    AbstractSimplicialComplex.toPreAbstractSimplicialComplex_eulerChar] at hchi hμ1 hμ2 hrel1 hrel2
  have hf1 : rp2UnionDisk.faceCount 1 = 20 := by omega
  have hf2 : rp2UnionDisk.faceCount 2 = 15 := by omega
  exact ⟨hchi, hL, hf0, hf1, hf2, hμ1, hμ2⟩

end EdgeDegreeDeficit

/-! ### 3. Example 3.9: The 2-complex `S_t` and `\tilde{\mu}(S_t)` -/

section ExampleNiceComplex

/-- The 2-complex `S_t` of Example 3.9 on vertex set `Fin (t + 1)` (`\{0, \dots, t\}`):
its 1-skeleton is the complete graph `K_{t+1}` and its 2-simplices are all triples inside
`\{0, \dots, t - 1\}` (avoiding the apex `Fin.last t`). -/
def exampleNiceComplex (t : ℕ) : PreAbstractSimplicialComplex (Fin (t + 1)) where
  faces := {σ : Finset (Fin (t + 1)) |
    σ.Nonempty ∧ (σ.card ≤ 2 ∨ (σ.card = 3 ∧ Fin.last t ∉ σ))}
  isRelLowerSet_faces := by
    rintro σ ⟨hσ_ne, hσ⟩
    refine ⟨hσ_ne, fun {τ} hτσ hτ ↦ ⟨hτ, ?_⟩⟩
    have hcard_le : τ.card ≤ σ.card := Finset.card_le_card hτσ
    rcases hσ with h2 | ⟨h3, hnot⟩
    · exact Or.inl (le_trans hcard_le h2)
    · by_cases hτ2 : τ.card ≤ 2
      · exact Or.inl hτ2
      · exact Or.inr ⟨by omega, fun hmem ↦ hnot (hτσ hmem)⟩

/-- Vertex count `f_0((S_t)_W) = W.card` of the induced subcomplex on `W : Finset (Fin (t + 1))`. -/
theorem faceCount_zero_inducedSubcomplex_exampleNiceComplex (t : ℕ)
    (W : Finset (Fin (t + 1))) :
    (inducedSubcomplex (exampleNiceComplex t) (W : Set (Fin (t + 1)))).faceCount 0 = W.card := by
  have heq : {σ : Finset (Fin (t + 1)) |
      σ ∈ inducedSubcomplex (exampleNiceComplex t) (W : Set (Fin (t + 1))) ∧ σ.card = 1} =
      (W.powersetCard 1 : Set (Finset (Fin (t + 1)))) := by
    ext σ
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_powersetCard, mem_inducedSubcomplex]
    dsimp only [exampleNiceComplex]
    refine ⟨fun ⟨⟨_, hsub⟩, hc⟩ ↦ ⟨hsub, hc⟩, fun ⟨hsub, hc⟩ ↦ ?_⟩
    exact ⟨⟨⟨Finset.card_pos.mp (by omega), Or.inl (by omega)⟩, hsub⟩, hc⟩
  rw [PreAbstractSimplicialComplex.faceCount_def, heq, Set.ncard_coe_finset,
    Finset.card_powersetCard, Nat.choose_one_right]

/-- Edge count `f_1((S_t)_W) = \binom{|W|}{2}` of the induced subcomplex on `W`. -/
theorem faceCount_one_inducedSubcomplex_exampleNiceComplex (t : ℕ)
    (W : Finset (Fin (t + 1))) :
    (inducedSubcomplex (exampleNiceComplex t) (W : Set (Fin (t + 1)))).faceCount 1 =
      W.card.choose 2 := by
  have heq : {σ : Finset (Fin (t + 1)) |
      σ ∈ inducedSubcomplex (exampleNiceComplex t) (W : Set (Fin (t + 1))) ∧ σ.card = 2} =
      (W.powersetCard 2 : Set (Finset (Fin (t + 1)))) := by
    ext σ
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_powersetCard, mem_inducedSubcomplex]
    dsimp only [exampleNiceComplex]
    refine ⟨fun ⟨⟨_, hsub⟩, hc⟩ ↦ ⟨hsub, hc⟩, fun ⟨hsub, hc⟩ ↦ ?_⟩
    exact ⟨⟨⟨Finset.card_pos.mp (by omega), Or.inl (by omega)⟩, hsub⟩, hc⟩
  rw [PreAbstractSimplicialComplex.faceCount_def, heq, Set.ncard_coe_finset,
    Finset.card_powersetCard]

/-- Triangle count `f_2((S_t)_W)` of the induced subcomplex on `W`: `\binom{|W|}{3}` when
`Fin.last t \notin W`, and `\binom{|W| - 1}{3}` when `Fin.last t \in W`. -/
theorem faceCount_two_inducedSubcomplex_exampleNiceComplex (t : ℕ)
    (W : Finset (Fin (t + 1))) :
    (inducedSubcomplex (exampleNiceComplex t) (W : Set (Fin (t + 1)))).faceCount 2 =
      (W.erase (Fin.last t)).card.choose 3 := by
  have heq : {σ : Finset (Fin (t + 1)) |
      σ ∈ inducedSubcomplex (exampleNiceComplex t) (W : Set (Fin (t + 1))) ∧ σ.card = 3} =
      ((W.erase (Fin.last t)).powersetCard 3 : Set (Finset (Fin (t + 1)))) := by
    ext σ
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_erase,
      mem_inducedSubcomplex]
    dsimp only [exampleNiceComplex]
    refine ⟨fun ⟨⟨⟨_, hσ⟩, hsub⟩, hc⟩ ↦ ?_, fun ⟨⟨hsub, hnot⟩, hc⟩ ↦ ?_⟩
    · rcases hσ with h2 | ⟨_, hnot⟩
      · omega
      · exact ⟨⟨hsub, hnot⟩, hc⟩
    · exact ⟨⟨⟨Finset.card_pos.mp (by omega), Or.inr ⟨hc, hnot⟩⟩, hsub⟩, hc⟩
  rw [PreAbstractSimplicialComplex.faceCount_def, heq, Set.ncard_coe_finset,
    Finset.card_powersetCard]

/-- The intersection point
`(\alpha_1, \alpha_2) = (1/t, 3(t+1)/(t(t-1)(t-2)))` of the two boundary lines in Example 3.9. -/
noncomputable def exampleNiceCorner (t : ℕ) : Fin 2 → ℝ :=
  ![1 / (t : ℝ), 3 * ((t : ℝ) + 1) / ((t : ℝ) * ((t : ℝ) - 1) * ((t : ℝ) - 2))]

private lemma cast_choose_two (n : ℕ) (hn : 1 ≤ n) :
    ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  rw [Nat.choose_two_right, Nat.cast_div (Nat.even_mul_pred_self n).two_dvd (by norm_num),
    Nat.cast_mul, Nat.cast_sub hn]
  push_cast
  ring

private lemma six_mul_choose_three (n : ℕ) (hn : 3 ≤ n) :
    6 * n.choose 3 = n * (n - 1) * (n - 2) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hc2 : 2 * k.choose 2 = k * (k - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
    rw [Nat.choose_succ_succ]
    change 6 * (k.choose 2 + k.choose 3) = (k + 1) * k * (k - 1)
    zify [show 1 ≤ k by omega, show 2 ≤ k by omega] at ih hc2 ⊢
    linarith

private lemma cast_choose_three (n : ℕ) (hn : 3 ≤ n) :
    ((n.choose 3 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 := by
  have hmul : (6 : ℝ) * ((n.choose 3 : ℕ) : ℝ) =
      ((n * (n - 1) * (n - 2) : ℕ) : ℝ) := by
    exact_mod_cast six_mul_choose_three n hn
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n),
    Nat.cast_sub (by omega : 2 ≤ n)] at hmul
  push_cast at hmul
  linarith

/-- For `t \ge 3`, `exampleNiceCorner t` lies on the boundary hyperplane
`\alpha_1 / \mu_1(S_{W_1}) + \alpha_2 / \mu_2(S_{W_1}) = 1` for `W_1 = \{0, \dots, t\}`. -/
theorem exampleNiceCorner_boundary_W1 {t : ℕ} (ht : 3 ≤ t) :
    let W₁ : Finset (Fin (t + 1)) := Finset.univ
    let SW₁ := inducedSubcomplex (exampleNiceComplex t) (W₁ : Set (Fin (t + 1)))
    densityRatioTerm SW₁ 1 (exampleNiceCorner t 0) +
      densityRatioTerm SW₁ 2 (exampleNiceCorner t 1) = 1 := by
  intro W₁ SW₁
  have h0 : SW₁.faceCount 0 = t + 1 := by
    rw [faceCount_zero_inducedSubcomplex_exampleNiceComplex]
    simp [W₁]
  have h1 : SW₁.faceCount 1 = (t + 1).choose 2 := by
    rw [faceCount_one_inducedSubcomplex_exampleNiceComplex]
    simp [W₁]
  have h2 : SW₁.faceCount 2 = t.choose 3 := by
    rw [faceCount_two_inducedSubcomplex_exampleNiceComplex]
    simp [W₁]
  have h1_pos : SW₁.faceCount 1 ≠ 0 := by
    rw [h1]; exact (Nat.choose_pos (by omega)).ne'
  have h2_pos : SW₁.faceCount 2 ≠ 0 := by
    rw [h2]; exact (Nat.choose_pos (by omega)).ne'
  rw [densityRatioTerm_def, densityRatioTerm_def, ite_eq_right h1_pos, ite_eq_right h2_pos,
    h0, h1, h2, cast_choose_two (t + 1) (by omega), cast_choose_three t ht]
  have ht_r : (3 : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht
  have ht0 : (t : ℝ) ≠ 0 := by linarith
  have ht1 : (t : ℝ) - 1 ≠ 0 := by linarith
  have ht2 : (t : ℝ) - 2 ≠ 0 := by linarith
  have htp1 : (t : ℝ) + 1 ≠ 0 := by linarith
  simp only [exampleNiceCorner, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  push_cast
  field_simp [ht0, ht1, ht2, htp1]
  ring

/-- For `t \ge 3`, `exampleNiceCorner t` lies on the boundary hyperplane
`\alpha_1 / \mu_1(S_{W_2}) + \alpha_2 / \mu_2(S_{W_2}) = 1` for `W_2 = \{0, \dots, t - 1\}`. -/
theorem exampleNiceCorner_boundary_W2 {t : ℕ} (ht : 3 ≤ t) :
    let W₂ : Finset (Fin (t + 1)) := Finset.univ.erase (Fin.last t)
    let SW₂ := inducedSubcomplex (exampleNiceComplex t) (W₂ : Set (Fin (t + 1)))
    densityRatioTerm SW₂ 1 (exampleNiceCorner t 0) +
      densityRatioTerm SW₂ 2 (exampleNiceCorner t 1) = 1 := by
  intro W₂ SW₂
  have h0 : SW₂.faceCount 0 = t := by
    rw [faceCount_zero_inducedSubcomplex_exampleNiceComplex]
    simp [W₂]
  have h1 : SW₂.faceCount 1 = t.choose 2 := by
    rw [faceCount_one_inducedSubcomplex_exampleNiceComplex]
    simp [W₂]
  have h2 : SW₂.faceCount 2 = t.choose 3 := by
    rw [faceCount_two_inducedSubcomplex_exampleNiceComplex]
    simp [W₂]
  have h1_pos : SW₂.faceCount 1 ≠ 0 := by
    rw [h1]; exact (Nat.choose_pos (by omega)).ne'
  have h2_pos : SW₂.faceCount 2 ≠ 0 := by
    rw [h2]; exact (Nat.choose_pos (by omega)).ne'
  rw [densityRatioTerm_def, densityRatioTerm_def, ite_eq_right h1_pos, ite_eq_right h2_pos,
    h0, h1, h2, cast_choose_two t (by omega), cast_choose_three t ht]
  have ht_r : (3 : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht
  have ht0 : (t : ℝ) ≠ 0 := by linarith
  have ht1 : (t : ℝ) - 1 ≠ 0 := by linarith
  have ht2 : (t : ℝ) - 2 ≠ 0 := by linarith
  simp only [exampleNiceCorner, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp [ht0, ht1, ht2]
  ring

private lemma densityRatioTerm_induced_exampleNiceComplex_le {t : ℕ} (ht : 3 ≤ t)
    (W : Finset (Fin (t + 1))) (hW : W.Nonempty) :
    let SW := inducedSubcomplex (exampleNiceComplex t) (W : Set (Fin (t + 1)))
    densityRatioTerm SW 1 (exampleNiceCorner t 0) +
      densityRatioTerm SW 2 (exampleNiceCorner t 1) ≤ 1 := by
  intro SW
  have ht_r : (3 : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht
  have ht0 : (0 : ℝ) < (t : ℝ) := by linarith
  have ht1 : (0 : ℝ) < (t : ℝ) - 1 := by linarith
  have ht2 : (0 : ℝ) < (t : ℝ) - 2 := by linarith
  have htp1 : (0 : ℝ) < (t : ℝ) + 1 := by linarith
  have h0 : SW.faceCount 0 = W.card := faceCount_zero_inducedSubcomplex_exampleNiceComplex t W
  have h1 : SW.faceCount 1 = W.card.choose 2 :=
    faceCount_one_inducedSubcomplex_exampleNiceComplex t W
  have h2 : SW.faceCount 2 = (W.erase (Fin.last t)).card.choose 3 :=
    faceCount_two_inducedSubcomplex_exampleNiceComplex t W
  have hW_le : W.card ≤ t + 1 := by simpa using Finset.card_le_univ W
  have hW_pos : 1 ≤ W.card := Finset.card_pos.mpr hW
  by_cases hW1 : W.card = 1
  · have hf1_0 : SW.faceCount 1 = 0 := by rw [h1, hW1]; decide
    have hf2_0 : SW.faceCount 2 = 0 := by
      have her : (W.erase (Fin.last t)).card ≤ 1 :=
        le_trans Finset.card_erase_le (by omega)
      rw [h2]; exact Nat.choose_eq_zero_iff.mpr (by omega)
    simp [densityRatioTerm_def, hf1_0, hf2_0]
  · have hW2 : 2 ≤ W.card := by omega
    have hf1_pos : SW.faceCount 1 ≠ 0 := by
      rw [h1]; exact (Nat.choose_pos hW2).ne'
    have hterm1 : densityRatioTerm SW 1 (exampleNiceCorner t 0) =
        ((W.card : ℝ) - 1) / (2 * (t : ℝ)) := by
      rw [densityRatioTerm_def, ite_eq_right hf1_pos, h0, h1, cast_choose_two W.card hW_pos]
      have hW_ne : (W.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [exampleNiceCorner, Matrix.cons_val_zero]
      field_simp [ht0, hW_ne]
    by_cases hlast : Fin.last t ∈ W
    · have herase_card : (W.erase (Fin.last t)).card = W.card - 1 :=
        Finset.card_erase_of_mem hlast
      by_cases hW4 : W.card < 4
      · have hf2_0 : SW.faceCount 2 = 0 := by
          rw [h2, herase_card]; exact Nat.choose_eq_zero_iff.mpr (by omega)
        rw [hterm1, densityRatioTerm_def, ite_eq_left hf2_0, add_zero]
        have hW_r : (W.card : ℝ) ≤ 3 := Nat.cast_le.mpr (show W.card ≤ 3 by omega)
        rw [div_le_one (by positivity)]
        linarith
      · have hW4' : 4 ≤ W.card := by omega
        by_cases hW_eq : W.card = t + 1
        · have hW_univ : W = Finset.univ := Finset.eq_univ_of_card W (by simpa using hW_eq)
          have hSW_eq : SW = inducedSubcomplex (exampleNiceComplex t)
              ((Finset.univ : Finset (Fin (t + 1))) : Set (Fin (t + 1))) := by
            simp [SW, hW_univ]
          rw [hSW_eq]
          exact le_of_eq (exampleNiceCorner_boundary_W1 ht)
        · have hW_le_t : W.card ≤ t := by omega
          have hf2_pos : SW.faceCount 2 ≠ 0 := by
            rw [h2, herase_card]; exact (Nat.choose_pos (by omega)).ne'
          have hterm2 : densityRatioTerm SW 2 (exampleNiceCorner t 1) =
              (((W.card : ℝ) - 1) * ((W.card : ℝ) - 2) * ((W.card : ℝ) - 3) * ((t : ℝ) + 1)) /
                (2 * (W.card : ℝ) * (t : ℝ) * ((t : ℝ) - 1) * ((t : ℝ) - 2)) := by
            rw [densityRatioTerm_def, ite_eq_right hf2_pos, h0, h2, herase_card,
              cast_choose_three (W.card - 1) (by omega), Nat.cast_sub hW_pos]
            have hW_ne : (W.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            simp only [exampleNiceCorner, Matrix.cons_val_one, Matrix.cons_val_fin_one]
            push_cast
            field_simp [ht0, ht1, ht2, hW_ne]
            ring
          rw [hterm1, hterm2]
          have hW_le_r : (W.card : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr hW_le_t
          have hW_ge_r : (4 : ℝ) ≤ (W.card : ℝ) := Nat.cast_le.mpr hW4'
          have hw1_nonneg : 0 ≤ (W.card : ℝ) - 1 := by linarith
          have hw2_nonneg : 0 ≤ (W.card : ℝ) - 2 := by linarith
          have hw3_nonneg : 0 ≤ (W.card : ℝ) - 3 := by linarith
          rw [div_add_div _ _ (by positivity) (by positivity), div_le_one (by positivity)]
          have hwt : ((W.card : ℝ) - 1) * ((t : ℝ) + 1) ≤ ((W.card : ℝ) + 1) * (t : ℝ) := by
            linarith
          have h23 : ((W.card : ℝ) - 2) * ((W.card : ℝ) - 3) ≤ ((t : ℝ) - 1) * ((t : ℝ) - 2) :=
            mul_le_mul (by linarith) (by linarith) hw3_nonneg ht1.le
          have hprod4 : (((W.card : ℝ) - 1) * ((t : ℝ) + 1)) *
              (((W.card : ℝ) - 2) * ((W.card : ℝ) - 3)) ≤
              (((W.card : ℝ) + 1) * (t : ℝ)) * (((t : ℝ) - 1) * ((t : ℝ) - 2)) :=
            mul_le_mul hwt h23 (mul_nonneg hw2_nonneg hw3_nonneg) (by positivity)
          have hrem : 0 ≤ 2 * (t : ℝ) * (((t : ℝ) - 1) * ((t : ℝ) - 2)) *
              ((2 * (W.card : ℝ) * (t : ℝ)) -
                ((W.card : ℝ) * ((W.card : ℝ) - 1) + ((W.card : ℝ) + 1) * (t : ℝ))) := by
            have hquad : ((W.card : ℝ) * ((W.card : ℝ) - 1) + ((W.card : ℝ) + 1) * (t : ℝ)) ≤
                2 * (W.card : ℝ) * (t : ℝ) := by
              nlinarith
            exact mul_nonneg (by positivity) (by linarith)
          nlinarith
    · have herase_eq : W.erase (Fin.last t) = W := Finset.erase_eq_of_notMem hlast
      have hW_le_t : W.card ≤ t := by
        have hsub : W ⊆ Finset.univ.erase (Fin.last t) :=
          Finset.subset_erase.mpr ⟨Finset.subset_univ W, hlast⟩
        simpa using Finset.card_le_card hsub
      by_cases hW3 : W.card < 3
      · have hf2_0 : SW.faceCount 2 = 0 := by
          rw [h2, herase_eq]; exact Nat.choose_eq_zero_iff.mpr (by omega)
        rw [hterm1, densityRatioTerm_def, ite_eq_left hf2_0, add_zero]
        have hW_r : (W.card : ℝ) ≤ 2 := Nat.cast_le.mpr (show W.card ≤ 2 by omega)
        rw [div_le_one (by positivity)]
        linarith
      · have hW3' : 3 ≤ W.card := by omega
        have hf2_pos : SW.faceCount 2 ≠ 0 := by
          rw [h2, herase_eq]; exact (Nat.choose_pos hW3').ne'
        have hterm2 : densityRatioTerm SW 2 (exampleNiceCorner t 1) =
            (((W.card : ℝ) - 1) * ((W.card : ℝ) - 2) * ((t : ℝ) + 1)) /
              (2 * (t : ℝ) * ((t : ℝ) - 1) * ((t : ℝ) - 2)) := by
          rw [densityRatioTerm_def, ite_eq_right hf2_pos, h0, h2, herase_eq,
            cast_choose_three W.card hW3']
          have hW_ne : (W.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          simp only [exampleNiceCorner, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          field_simp [ht0, ht1, ht2, hW_ne]
          ring
        rw [hterm1, hterm2]
        have hW_le_r : (W.card : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr hW_le_t
        have hW_ge_r : (3 : ℝ) ≤ (W.card : ℝ) := Nat.cast_le.mpr hW3'
        have ha : (W.card : ℝ) - 1 ≤ (t : ℝ) - 1 := by linarith
        have hb : (W.card : ℝ) - 2 ≤ (t : ℝ) - 2 := by linarith
        have hprod : ((W.card : ℝ) - 1) * ((W.card : ℝ) - 2) ≤
            ((t : ℝ) - 1) * ((t : ℝ) - 2) :=
          mul_le_mul ha hb (by linarith) ht1.le
        have h1_le : ((W.card : ℝ) - 1) / (2 * (t : ℝ)) ≤ ((t : ℝ) - 1) / (2 * (t : ℝ)) :=
          div_le_div_of_nonneg_right ha (by positivity)
        have h2_le : (((W.card : ℝ) - 1) * ((W.card : ℝ) - 2) * ((t : ℝ) + 1)) /
            (2 * (t : ℝ) * ((t : ℝ) - 1) * ((t : ℝ) - 2)) ≤
            (((t : ℝ) - 1) * ((t : ℝ) - 2) * ((t : ℝ) + 1)) /
              (2 * (t : ℝ) * ((t : ℝ) - 1) * ((t : ℝ) - 2)) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hprod htp1.le) (by positivity)
        have hsum_eq : ((t : ℝ) - 1) / (2 * (t : ℝ)) +
            (((t : ℝ) - 1) * ((t : ℝ) - 2) * ((t : ℝ) + 1)) /
              (2 * (t : ℝ) * ((t : ℝ) - 1) * ((t : ℝ) - 2)) = 1 := by
          field_simp [ht0.ne', ht1.ne', ht2.ne']
          ring
        linarith

private lemma vertexSet_exampleNiceComplex (t : ℕ) :
    vertexSet (exampleNiceComplex t) = Set.univ := by
  ext v
  simp only [Set.mem_univ, iff_true]
  change ({v} : Finset (Fin (t + 1))) ∈ exampleNiceComplex t
  refine ⟨Finset.singleton_nonempty v, Or.inl ?_⟩
  simp

/-- **Example 3.9**: For any `t \ge 3`, the reduced hereditary density domain
`\tilde{\mu}(S_t)` equals the intersection `\mu(S_{W_1}) \cap \mu(S_{W_2})` of the two reduced
density domains corresponding to `W_1 = \{0, \dots, t\}` and `W_2 = \{0, \dots, t - 1\}`. -/
theorem reducedHereditaryDomain_exampleNiceComplex {t : ℕ} (ht : 3 ≤ t) :
    let W₁ : Set (Fin (t + 1)) := Set.univ
    let W₂ : Set (Fin (t + 1)) := (Finset.univ.erase (Fin.last t) : Set (Fin (t + 1)))
    reducedHereditaryDomain 2 (exampleNiceComplex t) =
      reducedDensityDomain 2 (inducedSubcomplex (exampleNiceComplex t) W₁) ∩
        reducedDensityDomain 2 (inducedSubcomplex (exampleNiceComplex t) W₂) := by
  intro W₁ W₂
  rw [reducedHereditaryDomain_eq_iInter_inducedSubcomplex]
  ext β
  simp only [Set.mem_iInter, Set.mem_inter_iff, mem_reducedDensityDomain,
    vertexSet_exampleNiceComplex, Set.subset_univ, forall_true_left]
  have hW₁_pos : 0 < (inducedSubcomplex (exampleNiceComplex t) W₁).faceCount 0 := by
    have heq : W₁ = ((Finset.univ : Finset (Fin (t + 1))) : Set (Fin (t + 1))) := by simp [W₁]
    rw [heq, faceCount_zero_inducedSubcomplex_exampleNiceComplex]
    simp
  have hW₂_pos : 0 < (inducedSubcomplex (exampleNiceComplex t) W₂).faceCount 0 := by
    rw [faceCount_zero_inducedSubcomplex_exampleNiceComplex]
    simp
    omega
  refine ⟨fun h ↦ ⟨h W₁ hW₁_pos, h W₂ hW₂_pos⟩, ?_⟩
  rintro ⟨⟨hβ0, hsum1⟩, ⟨_, hsum2⟩⟩ W hW0
  refine ⟨hβ0, ?_⟩
  have hWfin : W.Finite := Set.toFinite W
  let Wf := hWfin.toFinset
  have hWf_coe : (Wf : Set (Fin (t + 1))) = W := hWfin.coe_toFinset
  have hWf_ne : Wf.Nonempty := by
    rw [← Finset.card_pos, ← faceCount_zero_inducedSubcomplex_exampleNiceComplex t Wf, hWf_coe]
    exact hW0
  have hWf_le : Wf.card ≤ t + 1 := by simpa using Finset.card_le_univ Wf
  have ht_r : (3 : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht
  have ht0 : (0 : ℝ) < (t : ℝ) := by linarith
  have ht1 : (0 : ℝ) < (t : ℝ) - 1 := by linarith
  have ht2 : (0 : ℝ) < (t : ℝ) - 2 := by linarith
  have htp1 : (0 : ℝ) < (t : ℝ) + 1 := by linarith
  have h0_W : (inducedSubcomplex (exampleNiceComplex t) W).faceCount 0 = Wf.card := by
    rw [← hWf_coe]; exact faceCount_zero_inducedSubcomplex_exampleNiceComplex t Wf
  have h1_W : (inducedSubcomplex (exampleNiceComplex t) W).faceCount 1 = Wf.card.choose 2 := by
    rw [← hWf_coe]; exact faceCount_one_inducedSubcomplex_exampleNiceComplex t Wf
  have h2_W : (inducedSubcomplex (exampleNiceComplex t) W).faceCount 2 =
      (Wf.erase (Fin.last t)).card.choose 3 := by
    rw [← hWf_coe]; exact faceCount_two_inducedSubcomplex_exampleNiceComplex t Wf
  have h0_W1 : (inducedSubcomplex (exampleNiceComplex t) W₁).faceCount 0 = t + 1 := by
    have heq : W₁ = ((Finset.univ : Finset (Fin (t + 1))) : Set (Fin (t + 1))) := by simp [W₁]
    rw [heq, faceCount_zero_inducedSubcomplex_exampleNiceComplex]; simp
  have h1_W1 : (inducedSubcomplex (exampleNiceComplex t) W₁).faceCount 1 = (t + 1).choose 2 := by
    have heq : W₁ = ((Finset.univ : Finset (Fin (t + 1))) : Set (Fin (t + 1))) := by simp [W₁]
    rw [heq, faceCount_one_inducedSubcomplex_exampleNiceComplex]; simp
  have h2_W1 : (inducedSubcomplex (exampleNiceComplex t) W₁).faceCount 2 = t.choose 3 := by
    have heq : W₁ = ((Finset.univ : Finset (Fin (t + 1))) : Set (Fin (t + 1))) := by simp [W₁]
    rw [heq, faceCount_two_inducedSubcomplex_exampleNiceComplex]; simp
  have h0_W2 : (inducedSubcomplex (exampleNiceComplex t) W₂).faceCount 0 = t := by
    rw [faceCount_zero_inducedSubcomplex_exampleNiceComplex]; simp
  have h1_W2 : (inducedSubcomplex (exampleNiceComplex t) W₂).faceCount 1 = t.choose 2 := by
    rw [faceCount_one_inducedSubcomplex_exampleNiceComplex]; simp
  have h2_W2 : (inducedSubcomplex (exampleNiceComplex t) W₂).faceCount 2 = t.choose 3 := by
    rw [faceCount_two_inducedSubcomplex_exampleNiceComplex]; simp
  rw [Fin.sum_univ_two] at hsum1 hsum2 ⊢
  change densityRatioTerm (inducedSubcomplex (exampleNiceComplex t) W₁) 1 (β 0) +
    densityRatioTerm (inducedSubcomplex (exampleNiceComplex t) W₁) 2 (β 1) < 1 at hsum1
  change densityRatioTerm (inducedSubcomplex (exampleNiceComplex t) W₂) 1 (β 0) +
    densityRatioTerm (inducedSubcomplex (exampleNiceComplex t) W₂) 2 (β 1) < 1 at hsum2
  change densityRatioTerm (inducedSubcomplex (exampleNiceComplex t) W) 1 (β 0) +
    densityRatioTerm (inducedSubcomplex (exampleNiceComplex t) W) 2 (β 1) < 1
  by_cases hlast : Fin.last t ∈ Wf
  · have hterm1_le : densityRatioTerm (inducedSubcomplex (exampleNiceComplex t) W) 1 (β 0) ≤
        densityRatioTerm (inducedSubcomplex (exampleNiceComplex t) W₁) 1 (β 0) := by
      rw [densityRatioTerm_def, densityRatioTerm_def, h0_W, h1_W, h0_W1, h1_W1]
      have h1_W1_ne : (t + 1).choose 2 ≠ 0 := (Nat.choose_pos (by omega)).ne'
      rw [ite_eq_right h1_W1_ne]
      by_cases hWf1 : Wf.card.choose 2 = 0
      · simp only [hWf1, ↓reduceIte]
        have := hβ0 0
        positivity
      · rw [ite_eq_right hWf1]
        have hWf2 : 2 ≤ Wf.card := by
          by_contra hlt; rw [Nat.choose_eq_zero_iff.mpr (by omega)] at hWf1; exact hWf1 rfl
        rw [cast_choose_two Wf.card (by omega), cast_choose_two (t + 1) (by omega)]
        have hWf_ne : (Wf.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hWf_le_r : (Wf.card : ℝ) ≤ (t : ℝ) + 1 := by exact_mod_cast hWf_le
        have hstep1 : β 0 * ((Wf.card : ℝ) * ((Wf.card : ℝ) - 1) / 2) / (Wf.card : ℝ) =
            β 0 * ((Wf.card : ℝ) - 1) / 2 := by field_simp [hWf_ne]
        have hstep2 : β 0 * (((t + 1 : ℕ) : ℝ) * (((t + 1 : ℕ) : ℝ) - 1) / 2) /
            ((t + 1 : ℕ) : ℝ) = β 0 * (t : ℝ) / 2 := by
          push_cast
          field_simp [htp1.ne']
          ring
        rw [hstep1, hstep2]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) (hβ0 0)) (by norm_num)
    have hterm2_le : densityRatioTerm (inducedSubcomplex (exampleNiceComplex t) W) 2 (β 1) ≤
        densityRatioTerm (inducedSubcomplex (exampleNiceComplex t) W₁) 2 (β 1) := by
      rw [densityRatioTerm_def, densityRatioTerm_def, h0_W, h2_W, h0_W1, h2_W1]
      have h2_W1_ne : t.choose 3 ≠ 0 := (Nat.choose_pos ht).ne'
      rw [ite_eq_right h2_W1_ne]
      by_cases hWf2 : (Wf.erase (Fin.last t)).card.choose 3 = 0
      · simp only [hWf2, ↓reduceIte]
        have := hβ0 1
        positivity
      · rw [ite_eq_right hWf2]
        set m := (Wf.erase (Fin.last t)).card
        have hm3 : 3 ≤ m := by
          by_contra hlt; rw [Nat.choose_eq_zero_iff.mpr (by omega)] at hWf2; exact hWf2 rfl
        have hm_le_t : m ≤ t := by
          have hsub : Wf.erase (Fin.last t) ⊆ Finset.univ.erase (Fin.last t) :=
            Finset.erase_subset_erase _ (Finset.subset_univ Wf)
          simpa [m] using Finset.card_le_card hsub
        have hWf_eq_mp1 : Wf.card = m + 1 := by
          have her := Finset.card_erase_of_mem hlast
          omega
        rw [cast_choose_three m hm3, cast_choose_three t ht, hWf_eq_mp1]
        have hm_r : (3 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm3
        have hm_le_t_r : (m : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr hm_le_t
        have hmp1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hdiv_le : ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / 6) / ((m + 1 : ℕ) : ℝ) ≤
            ((t : ℝ) * ((t : ℝ) - 1) * ((t : ℝ) - 2) / 6) / ((t + 1 : ℕ) : ℝ) := by
          rw [div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          push_cast
          have h1 : ((m : ℝ) - 1) * ((t : ℝ) + 1) ≤ ((m : ℝ) + 1) * ((t : ℝ) - 1) := by
            linarith
          have h2 : (m : ℝ) * ((m : ℝ) - 2) ≤ (t : ℝ) * ((t : ℝ) - 2) :=
            mul_le_mul hm_le_t_r (by linarith) (by linarith) ht0.le
          have hmul := mul_le_mul h1 h2 (mul_nonneg (by linarith) (by linarith))
            (mul_nonneg (by linarith) (by linarith))
          linarith
        calc
          β 1 * ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / 6) / ((m + 1 : ℕ) : ℝ)
            = β 1 * (((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / 6) / ((m + 1 : ℕ) : ℝ)) := by
                ring
          _ ≤ β 1 * (((t : ℝ) * ((t : ℝ) - 1) * ((t : ℝ) - 2) / 6) / ((t + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hdiv_le (hβ0 1)
          _ = β 1 * ((t : ℝ) * ((t : ℝ) - 1) * ((t : ℝ) - 2) / 6) / ((t + 1 : ℕ) : ℝ) := by
                ring
    linarith
  · have hWf_le_t : Wf.card ≤ t := by
      have hsub : Wf ⊆ Finset.univ.erase (Fin.last t) :=
        Finset.subset_erase.mpr ⟨Finset.subset_univ Wf, hlast⟩
      simpa using Finset.card_le_card hsub
    have hterm1_le : densityRatioTerm (inducedSubcomplex (exampleNiceComplex t) W) 1 (β 0) ≤
        densityRatioTerm (inducedSubcomplex (exampleNiceComplex t) W₂) 1 (β 0) := by
      rw [densityRatioTerm_def, densityRatioTerm_def, h0_W, h1_W, h0_W2, h1_W2]
      have h1_W2_ne : t.choose 2 ≠ 0 := (Nat.choose_pos (by omega)).ne'
      rw [ite_eq_right h1_W2_ne]
      by_cases hWf1 : Wf.card.choose 2 = 0
      · simp only [hWf1, ↓reduceIte]
        have := hβ0 0
        positivity
      · rw [ite_eq_right hWf1]
        have hWf2 : 2 ≤ Wf.card := by
          by_contra hlt; rw [Nat.choose_eq_zero_iff.mpr (by omega)] at hWf1; exact hWf1 rfl
        rw [cast_choose_two Wf.card (by omega), cast_choose_two t (by omega)]
        have hWf_ne : (Wf.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hWf_le_r : (Wf.card : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr hWf_le_t
        have hstep1 : β 0 * ((Wf.card : ℝ) * ((Wf.card : ℝ) - 1) / 2) / (Wf.card : ℝ) =
            β 0 * ((Wf.card : ℝ) - 1) / 2 := by field_simp [hWf_ne]
        have hstep2 : β 0 * ((t : ℝ) * ((t : ℝ) - 1) / 2) / (t : ℝ) =
            β 0 * ((t : ℝ) - 1) / 2 := by field_simp [ht0.ne']
        rw [hstep1, hstep2]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) (hβ0 0)) (by norm_num)
    have hterm2_le : densityRatioTerm (inducedSubcomplex (exampleNiceComplex t) W) 2 (β 1) ≤
        densityRatioTerm (inducedSubcomplex (exampleNiceComplex t) W₂) 2 (β 1) := by
      rw [densityRatioTerm_def, densityRatioTerm_def, h0_W, h2_W, h0_W2, h2_W2]
      have h2_W2_ne : t.choose 3 ≠ 0 := (Nat.choose_pos ht).ne'
      rw [ite_eq_right h2_W2_ne]
      by_cases hWf2 : (Wf.erase (Fin.last t)).card.choose 3 = 0
      · simp only [hWf2, ↓reduceIte]
        have := hβ0 1
        positivity
      · rw [ite_eq_right hWf2]
        set m := (Wf.erase (Fin.last t)).card
        have hm3 : 3 ≤ m := by
          by_contra hlt; rw [Nat.choose_eq_zero_iff.mpr (by omega)] at hWf2; exact hWf2 rfl
        have hm_le_Wf : m ≤ Wf.card := Finset.card_erase_le
        have hm_le_t : m ≤ t := by
          have hsub : Wf.erase (Fin.last t) ⊆ Finset.univ.erase (Fin.last t) :=
            Finset.erase_subset_erase _ (Finset.subset_univ Wf)
          simpa [m] using Finset.card_le_card hsub
        rw [cast_choose_three m hm3, cast_choose_three t ht]
        have hm_r : (3 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm3
        have hm_le_Wf_r : (m : ℝ) ≤ (Wf.card : ℝ) := Nat.cast_le.mpr hm_le_Wf
        have hm_le_t_r : (m : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr hm_le_t
        have hWf_pos_r : (0 : ℝ) < (Wf.card : ℝ) := by linarith
        have hstep2 : β 1 * ((t : ℝ) * ((t : ℝ) - 1) * ((t : ℝ) - 2) / 6) / (t : ℝ) =
            β 1 * (((t : ℝ) - 1) * ((t : ℝ) - 2) / 6) := by field_simp [ht0.ne']
        rw [hstep2]
        have hdiv_le : ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / 6) / (Wf.card : ℝ) ≤
            (((t : ℝ) - 1) * ((t : ℝ) - 2)) / 6 := by
          rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          have h12 : ((m : ℝ) - 1) * ((m : ℝ) - 2) ≤ ((t : ℝ) - 1) * ((t : ℝ) - 2) :=
            mul_le_mul (by linarith) (by linarith) (by linarith) ht1.le
          have hmul_m : (m : ℝ) * (((m : ℝ) - 1) * ((m : ℝ) - 2)) ≤
              (Wf.card : ℝ) * (((t : ℝ) - 1) * ((t : ℝ) - 2)) :=
            mul_le_mul hm_le_Wf_r h12 (mul_nonneg (by linarith) (by linarith)) hWf_pos_r.le
          linarith
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hdiv_le (hβ0 1)
    linarith

end ExampleNiceComplex

end

end Papers.arxiv_1412_5805
