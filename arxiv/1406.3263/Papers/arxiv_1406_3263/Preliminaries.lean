module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Baker, Karma Dajani, Kan Jiang, "On
   univoque points for self-similar sets", arXiv:1406.3263 (v2), https://arxiv.org/abs/1406.3263.
   Original paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.OpenSetCondition.Basic
public import PaperLib.Dynamics.SymbolicDynamics.Subshift

/-!
# Preliminaries on Self-Similar Sets, Univoque Points, and Dynamical Inverse Branches

This module formalizes the preliminary framework of one-dimensional contracting-similarity
iterated function systems, self-similar attractors, univoque sets, unique symbolic codings, and
expanding dynamical inverse branches for `arXiv:1406.3263v2`:
1. **One-dimensional similitude IFS and Hutchinson attractor**: similarity maps `simMap`,
   symbolic coding projection `simProj`, self-similar attractor `attractorSet`, first-level pieces
   `firstLevelSet`, homogeneity predicate `IsHomogeneousIFS`, identification with the
   Hutchinson–Barnsley attractor, compactness, nonemptiness, continuity, surjectivity, the
   Hutchinson self-similarity identity and uniqueness characterization, limit convergence from $0$,
   and nested cylinder intersection characterization.
2. **Univoque points, unique codings, shift invariance, and topological homeomorphism**:
   `univoqueSet`, `uniqueCodingSet`, forward invariance under `SymbolicDynamics.FullShift.shift`
   and `Dynamics.seqShift`, and the topological homeomorphism `uniqueCodingHomeomorph` between
   `uniqueCodingSet` and `univoqueSet`.
3. **Expanding dynamical inverse maps and coding characterizations**: inverse branches `invBranch`
   and finite-word iterates `invWordMap`, algebraic and order properties, interval escape
   permanence when `attractorSet` is a closed interval, the dynamical characterization of codings
   via forward invariance under `invWordMap`, the non-uniqueness branching criterion, and the
   first-level overlap avoidance formula for `univoqueSet`.
4. **Two-branch $\beta$-transformation benchmark**: `exampleTwoBranchR` and `exampleTwoBranchA` for
   $1 < \beta < 2$, explicit computation of the interval attractor $[0, 1 / (\beta - 1)]$ and the
   switch overlap $[1 / \beta, 1 / (\beta (\beta - 1))]$, and disjointness of the switch interval
   from the univoque set.

## Main declarations

- `Papers.arxiv_1406_3263.simMap`, `Papers.arxiv_1406_3263.simProj`,
  `Papers.arxiv_1406_3263.attractorSet`, `Papers.arxiv_1406_3263.firstLevelSet`,
  `Papers.arxiv_1406_3263.IsHomogeneousIFS`,
  `Papers.arxiv_1406_3263.attractorSet_eq_hutchinsonAttractor`,
  `Papers.arxiv_1406_3263.attractorSet_eq_iUnion_firstLevelSet`,
  `Papers.arxiv_1406_3263.eq_attractorSet_of_isCompact_nonempty_iUnion`,
  `Papers.arxiv_1406_3263.tendsto_wordMap_zero_simProj`,
  `Papers.arxiv_1406_3263.iInter_wordMap_attractorSet_eq_singleton`.
- `Papers.arxiv_1406_3263.univoqueSet`, `Papers.arxiv_1406_3263.uniqueCodingSet`,
  `Papers.arxiv_1406_3263.mapsTo_shift_uniqueCodingSet`,
  `Papers.arxiv_1406_3263.mapsTo_seqShift_uniqueCodingSet`,
  `Papers.arxiv_1406_3263.uniqueCodingHomeomorph`.
- `Papers.arxiv_1406_3263.invBranch`, `Papers.arxiv_1406_3263.invWordMap`,
  `Papers.arxiv_1406_3263.invBranch_lt_of_lt_left`,
  `Papers.arxiv_1406_3263.invBranch_gt_of_gt_right`,
  `Papers.arxiv_1406_3263.invWordMap_take_mem_of_mem`,
  `Papers.arxiv_1406_3263.simProj_eq_iff_forall_invWordMap_mem`,
  `Papers.arxiv_1406_3263.simProj_eq_iff_forall_invWordMap_mem_nat`,
  `Papers.arxiv_1406_3263.not_mem_univoqueSet_iff_exists_invWordMap`,
  `Papers.arxiv_1406_3263.univoqueSet_eq_avoid_firstLevel_inter`.
- `Papers.arxiv_1406_3263.exampleTwoBranchR`, `Papers.arxiv_1406_3263.exampleTwoBranchA`,
  `Papers.arxiv_1406_3263.attractorSet_exampleTwoBranch`,
  `Papers.arxiv_1406_3263.firstLevelSet_inter_exampleTwoBranch`,
  `Papers.arxiv_1406_3263.mapsTo_invBranch_switch_exampleTwoBranch`,
  `Papers.arxiv_1406_3263.switch_subset_diff_univoqueSet_exampleTwoBranch`.

## Source correspondence

- `univoquecoding.tex`, Section 1 (lines 92–127):
  - `\label{Hutchinson formula}` and coding setup (lines 94–111): `simMap`, `simProj`,
    `attractorSet`, `firstLevelSet`, `IsHomogeneousIFS`, `attractorSet_eq_hutchinsonAttractor`,
    `attractorSet_eq_iUnion_firstLevelSet`, `eq_attractorSet_of_isCompact_nonempty_iUnion`,
    `tendsto_wordMap_zero_simProj`, `iInter_wordMap_attractorSet_eq_singleton`
  - Univoque set $U$, unique codings $\widetilde{U}$, and homeomorphism $\pi : \widetilde{U} \to U$
    (lines 112–123): `univoqueSet`, `uniqueCodingSet`, `mapsTo_shift_uniqueCodingSet`,
    `uniqueCodingHomeomorph`
- `univoquecoding.tex`, Section 2 (lines 224–272):
  - Inverse branches $T_j$ and $T_{w_1 \dots w_n}$ (line 228): `invBranch`, `invWordMap`
  - Lemma 2.1 (`\label{Dynamical lemma}`, lines 229–239): `simProj_eq_iff_forall_invWordMap_mem`,
    `simProj_eq_iff_forall_invWordMap_mem_nat`
  - Proposition 2.2 (`\label{non unique prop}`, lines 243–246):
    `not_mem_univoqueSet_iff_exists_invWordMap`
  - Equation (2) (`\label{univoque reformulation}`, lines 247–252):
    `univoqueSet_eq_avoid_firstLevel_inter`
  - Example 2.3 (`\label{figure1}`, lines 260–272): `exampleTwoBranchR`, `exampleTwoBranchA`,
    `attractorSet_exampleTwoBranch`, `firstLevelSet_inter_exampleTwoBranch`,
    `mapsTo_invBranch_switch_exampleTwoBranch`, `switch_subset_diff_univoqueSet_exampleTwoBranch`
-/

@[expose] public section

open Filter Metric Set TopologicalSpace
open scoped Topology

namespace Papers.arxiv_1406_3263

/-! ### Section 1: 1D Similitude IFS, Coding Map, and Self-Similar Attractor -/

section SimilitudeIFS

variable {m : ℕ}

/-- The $j$-th similarity branch $f_j(x) = r_j x + a_j$ on $\mathbb{R}$. -/
def simMap (r a : Fin m → ℝ) (j : Fin m) (x : ℝ) : ℝ :=
  Dynamics.affineSimIFS r a j x

/-- Definitional unfolding of `simMap`. -/
lemma simMap_def (r a : Fin m → ℝ) (j : Fin m) (x : ℝ) :
    simMap r a j x = Dynamics.affineSimIFS r a j x := rfl

/-- Pointwise evaluation $f_j(x) = r_j x + a_j$ for `simMap`. -/
@[simp, grind =]
lemma simMap_apply (r a : Fin m → ℝ) (j : Fin m) (x : ℝ) :
    simMap r a j x = r j * x + a j := rfl

/-- Agreement of the branch family `simMap r a` with `Dynamics.affineSimIFS r a`. -/
lemma simMap_eq_affineSimIFS (r a : Fin m → ℝ) :
    simMap r a = Dynamics.affineSimIFS r a := rfl

/-- Symbolic coding projection $\pi(\omega) = \lim_{n \to \infty} f_{\omega_0} \circ \cdots \circ
f_{\omega_{n - 1}}(0)$ associated with $(r, a)$. -/
noncomputable def simProj (r a : Fin m → ℝ) (ω : ℕ → Fin m) : ℝ :=
  Dynamics.simCodingMap (Dynamics.affineSimIFS r a) ω

/-- Definitional unfolding of `simProj`. -/
lemma simProj_def (r a : Fin m → ℝ) (ω : ℕ → Fin m) :
    simProj r a ω = Dynamics.simCodingMap (Dynamics.affineSimIFS r a) ω := rfl

/-- The self-similar attractor $K = \pi(\{0, \dots, m - 1\}^{\mathbb{N}})$ as the range of the
symbolic coding projection `simProj`. -/
noncomputable def attractorSet (r a : Fin m → ℝ) : Set ℝ :=
  Set.range (simProj r a)

/-- Definitional unfolding of `attractorSet`. -/
lemma attractorSet_def (r a : Fin m → ℝ) :
    attractorSet r a = Set.range (simProj r a) := rfl

/-- Membership in `attractorSet` is existence of a symbolic coding. -/
@[simp, grind =]
lemma mem_attractorSet_iff {r a : Fin m → ℝ} {x : ℝ} :
    x ∈ attractorSet r a ↔ ∃ ω : ℕ → Fin m, simProj r a ω = x := Iff.rfl

/-- Every symbolic coding projects into `attractorSet`. -/
lemma simProj_mem_attractorSet (r a : Fin m → ℝ) (ω : ℕ → Fin m) :
    simProj r a ω ∈ attractorSet r a :=
  ⟨ω, rfl⟩

/-- The $j$-th first-level subset $I_j = f_j(K)$ of the attractor. -/
noncomputable def firstLevelSet (r a : Fin m → ℝ) (j : Fin m) : Set ℝ :=
  simMap r a j '' attractorSet r a

/-- Definitional unfolding of `firstLevelSet`. -/
lemma firstLevelSet_def (r a : Fin m → ℝ) (j : Fin m) :
    firstLevelSet r a j = simMap r a j '' attractorSet r a := rfl

/-- Membership characterization for `firstLevelSet`. -/
@[simp, grind =]
lemma mem_firstLevelSet_iff {r a : Fin m → ℝ} {j : Fin m} {x : ℝ} :
    x ∈ firstLevelSet r a j ↔ ∃ y ∈ attractorSet r a, r j * y + a j = x := by
  simp [firstLevelSet]

/-- An iterated function system is homogeneous if all similarity ratios $r_j$ are equal. -/
def IsHomogeneousIFS (r : Fin m → ℝ) : Prop :=
  ∀ i j : Fin m, r i = r j

/-- Definitional unfolding of `IsHomogeneousIFS`. -/
lemma isHomogeneousIFS_def (r : Fin m → ℝ) :
    IsHomogeneousIFS r = ∀ i j : Fin m, r i = r j := rfl

/-- Equivalence characterization for `IsHomogeneousIFS`. -/
@[simp, grind =]
lemma isHomogeneousIFS_iff {r : Fin m → ℝ} :
    IsHomogeneousIFS r ↔ ∀ i j : Fin m, r i = r j := Iff.rfl

/-- Any constant ratio vector defines a homogeneous IFS. -/
theorem isHomogeneousIFS_const (m : ℕ) (c : ℝ) :
    IsHomogeneousIFS (fun _ : Fin m ↦ c) :=
  fun _ _ ↦ rfl

/-- A two-branch IFS with distinct contraction ratios $1/3$ and $1/2$ is inhomogeneous. -/
theorem not_isHomogeneousIFS_pair :
    ¬ IsHomogeneousIFS (![(1 / 3 : ℝ), 1 / 2] : Fin 2 → ℝ) := by
  intro h
  have h01 := h 0 1
  norm_num at h01

/-- The symbolic coding projection onto `attractorSet r a` is surjective. -/
theorem surjective_simProj_attractorSet (r a : Fin m → ℝ) :
    Function.Surjective (Set.rangeFactorization (simProj r a)) :=
  Set.rangeFactorization_surjective

section Contracting

variable [NeZero m] {r a : Fin m → ℝ}

/-- Under $0 < r_j < 1$ and $m \ge 1$, `attractorSet r a` coincides with the Hutchinson–Barnsley
attractor of `Dynamics.affineSimIFS r a`. -/
theorem attractorSet_eq_hutchinsonAttractor (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1) :
    attractorSet r a =
      ((Dynamics.isHyperbolicIFSWith_affineSimIFS (t := a) hr0 hr1).attractor : Set ℝ) :=
  Dynamics.range_simCodingMap_eq_attractor
    (Dynamics.isContractingSimilarity_affineSimIFS hr0 hr1)

/-- `simProj r a` satisfies the symbolic coding map axioms for `(simMap r a, attractorSet r a)`. -/
theorem isCodingMap_simProj (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1) :
    Dynamics.IsCodingMap (simMap r a) (attractorSet r a) (simProj r a) := by
  rw [simMap_eq_affineSimIFS, attractorSet_eq_hutchinsonAttractor hr0 hr1]
  exact Dynamics.isCodingMap_simCodingMap
    (Dynamics.isContractingSimilarity_affineSimIFS hr0 hr1)

/-- Symbolic prepend equivariance $\pi(j \omega) = f_j(\pi(\omega))$. -/
theorem simProj_seqPrepend (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1) (j : Fin m)
    (ω : ℕ → Fin m) :
    simProj r a (Dynamics.seqPrepend j ω) = simMap r a j (simProj r a ω) :=
  Dynamics.simCodingMap_seqPrepend
    (Dynamics.isContractingSimilarity_affineSimIFS hr0 hr1) j ω

/-- Symbolic word equivariance $\pi(w \omega) = f_w(\pi(\omega))$. -/
theorem simProj_seqAppendWord (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1) (w : List (Fin m))
    (ω : ℕ → Fin m) :
    simProj r a (Dynamics.seqAppendWord w ω) =
      Dynamics.wordMap (Dynamics.affineSimIFS r a) w (simProj r a ω) :=
  Dynamics.simCodingMap_seqAppendWord
    (Dynamics.isContractingSimilarity_affineSimIFS hr0 hr1) w ω

/-- The attractor `attractorSet r a` is compact when $0 < r_j < 1$ and $m \ge 1$. -/
theorem isCompact_attractorSet (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1) :
    IsCompact (attractorSet r a) := by
  rw [attractorSet_eq_hutchinsonAttractor hr0 hr1]
  exact (Dynamics.isHyperbolicIFSWith_affineSimIFS hr0 hr1).attractor.isCompact

/-- The attractor `attractorSet r a` is nonempty when $m \ge 1$. -/
theorem nonempty_attractorSet (r a : Fin m → ℝ) :
    (attractorSet r a).Nonempty :=
  Set.range_nonempty (simProj r a)

/-- Continuity of the symbolic coding map `simProj r a` on the product space $\mathbb{N} \to
\mathrm{Fin}\,m$. -/
theorem continuous_simProj (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1) :
    Continuous (simProj r a) :=
  Dynamics.continuous_simCodingMap
    (Dynamics.isContractingSimilarity_affineSimIFS hr0 hr1)

/-- Hutchinson self-similarity equation $K = \bigcup_{j = 0}^{m - 1} f_j(K)$. -/
theorem attractorSet_eq_iUnion_firstLevelSet (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1) :
    attractorSet r a = ⋃ j : Fin m, firstLevelSet r a j :=
  (isCodingMap_simProj hr0 hr1).attractor_eq_iUnion

/-- Each first-level set $f_j(K)$ is a subset of $K$. -/
theorem firstLevelSet_subset_attractorSet (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1)
    (j : Fin m) :
    firstLevelSet r a j ⊆ attractorSet r a :=
  (Set.subset_iUnion (firstLevelSet r a) j).trans
    (attractorSet_eq_iUnion_firstLevelSet hr0 hr1).symm.subset

/-- Uniqueness of the self-similar attractor: any nonempty compact set $B \subseteq \mathbb{R}$
satisfying $B = \bigcup_j f_j(B)$ equals `attractorSet r a`. -/
theorem eq_attractorSet_of_isCompact_nonempty_iUnion (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1)
    {B : Set ℝ} (hB_comp : IsCompact B) (hB_ne : B.Nonempty)
    (hB_fix : B = ⋃ j : Fin m, simMap r a j '' B) :
    B = attractorSet r a := by
  let hhyp := Dynamics.isHyperbolicIFSWith_affineSimIFS (t := a) hr0 hr1
  let B' : NonemptyCompacts ℝ := ⟨⟨B, hB_comp⟩, hB_ne⟩
  have hfix' : (⋃ j : Fin m, Dynamics.affineSimIFS r a j '' (B' : Set ℝ)) = (B' : Set ℝ) :=
    hB_fix.symm
  have heq := Dynamics.eq_attractor_of_iUnion_image_eq hhyp.isHyperbolicIFS hfix'
  rw [attractorSet_eq_hutchinsonAttractor hr0 hr1, hhyp.attractor_eq]
  exact congr_arg SetLike.coe heq

/-- Finite-word iterates $f_{\omega_0} \circ \cdots \circ f_{\omega_{n - 1}}(0)$ converge to
`simProj r a ω`. -/
theorem tendsto_wordMap_zero_simProj (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1)
    (ω : ℕ → Fin m) :
    Tendsto
      (fun n : ℕ ↦ Dynamics.wordMap (Dynamics.affineSimIFS r a) (Dynamics.seqRestrict ω n) 0)
      atTop (𝓝 (simProj r a ω)) :=
  Dynamics.tendsto_wordMap_zero_simCodingMap
    (Dynamics.isContractingSimilarity_affineSimIFS hr0 hr1) ω

/-- Nested cylinder intersection identity
$\bigcap_{n \in \mathbb{N}} f_{[\omega]_n}(K) = \{\pi(\omega)\}$. -/
theorem iInter_wordMap_attractorSet_eq_singleton (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1)
    (ω : ℕ → Fin m) :
    (⋂ n : ℕ, Dynamics.wordMap (Dynamics.affineSimIFS r a) (Dynamics.seqRestrict ω n) ''
      attractorSet r a) = {simProj r a ω} :=
  (isCodingMap_simProj hr0 hr1).iInter_ifsCell_eq ω

/-- Nested cylinder intersection identity over positive prefix lengths $n \ge 1$:
$\bigcap_{n \ge 1} f_{[\omega]_n}(K) = \{\pi(\omega)\}$. -/
theorem biInter_pos_wordMap_attractorSet_eq_singleton (hr0 : ∀ j, 0 < r j)
    (hr1 : ∀ j, r j < 1) (ω : ℕ → Fin m) :
    (⋂ (n : ℕ) (_ : 1 ≤ n),
      Dynamics.wordMap (Dynamics.affineSimIFS r a) (Dynamics.seqRestrict ω n) ''
        attractorSet r a) = {simProj r a ω} := by
  rw [← iInter_wordMap_attractorSet_eq_singleton hr0 hr1 ω]
  ext x
  simp only [mem_iInter]
  refine ⟨fun h n ↦ ?_, fun h n _ ↦ h n⟩
  rcases n with _ | n
  · simpa using (Dynamics.ifsCell_subset_of_mapsTo
      (firstLevelSet_subset_attractorSet hr0 hr1) (Dynamics.seqRestrict ω 1)) (h 1 le_rfl)
  · exact h (n + 1) (Nat.succ_pos n)

end Contracting

end SimilitudeIFS

/-! ### Section 2: Univoque Set, Unique Codings, and Topological Homeomorphism -/

section UnivoqueAndUniqueCoding

variable {m : ℕ}

/-- The univoque set $U \subseteq K$ consisting of points in the attractor admitting a unique
symbolic coding. -/
noncomputable def univoqueSet (r a : Fin m → ℝ) : Set ℝ :=
  {x ∈ attractorSet r a | ∃! ω : ℕ → Fin m, simProj r a ω = x}

/-- Definitional unfolding of `univoqueSet`. -/
lemma univoqueSet_def (r a : Fin m → ℝ) :
    univoqueSet r a = {x ∈ attractorSet r a | ∃! ω : ℕ → Fin m, simProj r a ω = x} := rfl

/-- The univoque set is contained in the attractor. -/
lemma univoqueSet_subset_attractorSet (r a : Fin m → ℝ) :
    univoqueSet r a ⊆ attractorSet r a :=
  fun _ hx ↦ hx.1

/-- A real number belongs to `univoqueSet r a` if and only if it has a unique coding in
$\mathbb{N} \to \mathrm{Fin}\,m$. -/
@[simp, grind =]
theorem mem_univoqueSet_iff {r a : Fin m → ℝ} {x : ℝ} :
    x ∈ univoqueSet r a ↔ ∃! ω : ℕ → Fin m, simProj r a ω = x :=
  ⟨fun hx ↦ hx.2, fun ⟨ω, hω, huniq⟩ ↦ ⟨⟨ω, hω⟩, ω, hω, huniq⟩⟩

/-- The set $\widetilde{U} = \pi^{-1}(U)$ of unique symbolic codings in $\mathbb{N} \to
\mathrm{Fin}\,m$. -/
noncomputable def uniqueCodingSet (r a : Fin m → ℝ) : Set (ℕ → Fin m) :=
  simProj r a ⁻¹' univoqueSet r a

/-- Definitional unfolding of `uniqueCodingSet`. -/
lemma uniqueCodingSet_def (r a : Fin m → ℝ) :
    uniqueCodingSet r a = simProj r a ⁻¹' univoqueSet r a := rfl

/-- A symbolic sequence $\omega$ lies in `uniqueCodingSet r a` if and only if no distinct sequence
$\omega'$ has the same projection under `simProj r a`. -/
@[simp, grind =]
theorem mem_uniqueCodingSet_iff {r a : Fin m → ℝ} {ω : ℕ → Fin m} :
    ω ∈ uniqueCodingSet r a ↔ ∀ ω' : ℕ → Fin m, simProj r a ω' = simProj r a ω → ω' = ω := by
  rw [uniqueCodingSet_def, mem_preimage, mem_univoqueSet_iff]
  constructor
  · rintro ⟨_, _, huniq⟩ ω' hω'
    exact (huniq ω' hω').trans (huniq ω rfl).symm
  · exact fun h ↦ ⟨ω, rfl, h⟩

/-- The image of `uniqueCodingSet r a` under `simProj r a` equals `univoqueSet r a`. -/
theorem image_simProj_uniqueCodingSet (r a : Fin m → ℝ) :
    simProj r a '' uniqueCodingSet r a = univoqueSet r a := by
  ext x
  simp only [mem_image, mem_univoqueSet_iff]
  constructor
  · rintro ⟨ω, hω, rfl⟩
    exact ⟨ω, rfl, mem_uniqueCodingSet_iff.mp hω⟩
  · rintro ⟨ω, hω, huniq⟩
    exact ⟨ω, mem_uniqueCodingSet_iff.mpr (fun ω' hω' ↦ huniq ω' (hω'.trans hω)), hω⟩

section ShiftAndHomeomorph

variable [NeZero m] {r a : Fin m → ℝ}

/-- One-step shift forward-invariance of `uniqueCodingSet r a` under `Dynamics.seqShift`. -/
theorem mapsTo_seqShift_uniqueCodingSet (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1) :
    Set.MapsTo Dynamics.seqShift (uniqueCodingSet r a) (uniqueCodingSet r a) := by
  intro ω hω
  rw [mem_uniqueCodingSet_iff] at hω ⊢
  intro τ hτ
  have hprep : simProj r a (Dynamics.seqPrepend (ω 0) τ) = simProj r a ω := by
    rw [simProj_seqPrepend hr0 hr1, hτ, ← simProj_seqPrepend hr0 hr1,
      Dynamics.seqPrepend_zero_seqShift]
  have heq := hω (Dynamics.seqPrepend (ω 0) τ) hprep
  have hshift := congr_arg Dynamics.seqShift heq
  simpa using hshift

/-- Iterated shift forward-invariance of `uniqueCodingSet r a` under `Dynamics.seqShift^[k]`. -/
theorem mapsTo_iterate_seqShift_uniqueCodingSet (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1)
    (k : ℕ) :
    Set.MapsTo (Dynamics.seqShift^[k]) (uniqueCodingSet r a) (uniqueCodingSet r a) :=
  (mapsTo_seqShift_uniqueCodingSet hr0 hr1).iterate k

/-- Forward-invariance of `uniqueCodingSet r a` under `SymbolicDynamics.FullShift.shift k` for
every $k \in \mathbb{N}$. -/
theorem mapsTo_shift_uniqueCodingSet (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1) (k : ℕ) :
    Set.MapsTo (SymbolicDynamics.FullShift.shift k)
      (uniqueCodingSet r a) (uniqueCodingSet r a) := by
  have heq : SymbolicDynamics.FullShift.shift k = (Dynamics.seqShift^[k] : (ℕ → Fin m) → _) := by
    ext ω n
    simp [SymbolicDynamics.FullShift.shift_apply, Nat.add_comm]
  rw [heq]
  exact mapsTo_iterate_seqShift_uniqueCodingSet hr0 hr1 k

private lemma continuous_symm_uniqueCodingEquiv (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1)
    (e : ↥(uniqueCodingSet r a) ≃ ↥(univoqueSet r a))
    (he : ∀ ω : ↥(uniqueCodingSet r a), (e ω : ℝ) = simProj r a ω.1) :
    Continuous e.symm := by
  refine continuous_iff_isClosed.mpr fun F hF ↦ ?_
  rw [← e.image_eq_preimage_symm]
  have hK : IsCompact (closure (Subtype.val '' F : Set (ℕ → Fin m))) :=
    isClosed_closure.isCompact
  have himg_closed : IsClosed (simProj r a '' closure (Subtype.val '' F)) :=
    (hK.image (continuous_simProj hr0 hr1)).isClosed
  have heq : e '' F = Subtype.val ⁻¹' (simProj r a '' closure (Subtype.val '' F)) := by
    ext ⟨x, hx⟩
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨⟨ω, hωU⟩, hωF, hωx⟩
      have hx_eq : simProj r a ω = x := (he ⟨ω, hωU⟩).symm.trans (congr_arg Subtype.val hωx)
      exact ⟨ω, subset_closure ⟨⟨ω, hωU⟩, hωF, rfl⟩, hx_eq⟩
    · rintro ⟨ω', hω'cl, hω'x⟩
      obtain ⟨ω, hωx, huniq⟩ := mem_univoqueSet_iff.mp hx
      have hω_eq : ω' = ω := huniq ω' hω'x
      subst hω_eq
      have hωU : ω' ∈ uniqueCodingSet r a :=
        mem_uniqueCodingSet_iff.mpr fun τ hτ ↦ huniq τ (hτ.trans hω'x)
      have hmem : (⟨ω', hωU⟩ : ↥(uniqueCodingSet r a)) ∈ closure F :=
        closure_subtype.mpr hω'cl
      exact ⟨⟨ω', hωU⟩, hF.closure_eq ▸ hmem, Subtype.ext ((he ⟨ω', hωU⟩).trans hω'x)⟩
  rw [heq]
  exact himg_closed.preimage continuous_subtype_val

/-- The coding projection `simProj r a` restricts to a topological homeomorphism between the unique
coding space $\widetilde{U}$ and the univoque set $U$. -/
noncomputable def uniqueCodingHomeomorph (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1) :
    ↥(uniqueCodingSet r a) ≃ₜ ↥(univoqueSet r a) :=
  let e : ↥(uniqueCodingSet r a) ≃ ↥(univoqueSet r a) :=
    Equiv.ofBijective
      (fun ω ↦ (⟨simProj r a ω.1, ω.2⟩ : ↥(univoqueSet r a)))
      ⟨fun ⟨ω₁, _⟩ ⟨ω₂, h₂⟩ h ↦
        Subtype.ext ((mem_uniqueCodingSet_iff.mp h₂) ω₁ (congr_arg Subtype.val h)),
       fun ⟨x, hx⟩ ↦
        let ⟨ω, hω, huniq⟩ := mem_univoqueSet_iff.mp hx
        ⟨⟨ω, mem_uniqueCodingSet_iff.mpr fun ω' hω' ↦ huniq ω' (hω'.trans hω)⟩,
          Subtype.ext hω⟩⟩
  { toEquiv := e
    continuous_toFun := by
      exact ((continuous_simProj hr0 hr1).comp continuous_subtype_val).subtype_mk fun ω ↦ ω.2
    continuous_invFun := by
      exact continuous_symm_uniqueCodingEquiv hr0 hr1 e fun _ ↦ rfl }

end ShiftAndHomeomorph

/-- Evaluation of `uniqueCodingHomeomorph` agrees with `simProj r a` on underlying values. -/
@[simp, grind =]
lemma coe_uniqueCodingHomeomorph_apply [NeZero m] {r a : Fin m → ℝ}
    (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1) (ω : ↥(uniqueCodingSet r a)) :
    ((uniqueCodingHomeomorph hr0 hr1 ω : ↥(univoqueSet r a)) : ℝ) = simProj r a ω := rfl

/-- The inverse of `uniqueCodingHomeomorph` sends each univoque point to its unique coding. -/
@[simp, grind =]
lemma simProj_coe_uniqueCodingHomeomorph_symm [NeZero m] {r a : Fin m → ℝ}
    (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1) (x : ↥(univoqueSet r a)) :
    simProj r a ((uniqueCodingHomeomorph hr0 hr1).symm x : ℕ → Fin m) = (x : ℝ) := by
  have h := congr_arg Subtype.val ((uniqueCodingHomeomorph hr0 hr1).apply_symm_apply x)
  rwa [coe_uniqueCodingHomeomorph_apply] at h

end UnivoqueAndUniqueCoding

/-! ### Section 3: Dynamical Inverse Branches and Coding Characterizations -/

section DynamicalInverseBranches

variable {m : ℕ}

/-- The $j$-th expanding inverse branch $T_j(x) = (x - a_j) r_j^{-1}$. -/
noncomputable def invBranch (r a : Fin m → ℝ) (j : Fin m) (x : ℝ) : ℝ :=
  (x - a j) * (r j)⁻¹

/-- Definitional unfolding of `invBranch`. -/
lemma invBranch_def (r a : Fin m → ℝ) (j : Fin m) (x : ℝ) :
    invBranch r a j x = (x - a j) * (r j)⁻¹ := rfl

/-- Pointwise evaluation of `invBranch`. -/
@[simp, grind =]
lemma invBranch_apply (r a : Fin m → ℝ) (j : Fin m) (x : ℝ) :
    invBranch r a j x = (x - a j) * (r j)⁻¹ := rfl

/-- Finite-word inverse branch iterate $T_{w_1 \dots w_n}(x) = T_{w_n} \circ \cdots \circ
T_{w_1}(x)$. -/
noncomputable def invWordMap (r a : Fin m → ℝ) (w : List (Fin m)) (x : ℝ) : ℝ :=
  w.foldl (fun y j ↦ invBranch r a j y) x

/-- Definitional unfolding of `invWordMap`. -/
lemma invWordMap_def (r a : Fin m → ℝ) (w : List (Fin m)) (x : ℝ) :
    invWordMap r a w x = w.foldl (fun y j ↦ invBranch r a j y) x := rfl

/-- Evaluation of `invWordMap` on the empty word. -/
@[simp, grind =]
lemma invWordMap_nil (r a : Fin m → ℝ) (x : ℝ) :
    invWordMap r a [] x = x := rfl

/-- Evaluation of `invWordMap` on a `cons` word: $T_{j w}(x) = T_w(T_j(x))$. -/
@[simp, grind =]
lemma invWordMap_cons (r a : Fin m → ℝ) (j : Fin m) (w : List (Fin m)) (x : ℝ) :
    invWordMap r a (j :: w) x = invWordMap r a w (invBranch r a j x) := rfl

/-- Evaluation of `invWordMap` on a singleton word. -/
@[simp, grind =]
lemma invWordMap_singleton (r a : Fin m → ℝ) (j : Fin m) (x : ℝ) :
    invWordMap r a [j] x = invBranch r a j x := rfl

/-- Concatenation rule $T_{u v}(x) = T_v(T_u(x))$ for `invWordMap`. -/
@[simp, grind =]
lemma invWordMap_append (r a : Fin m → ℝ) (u v : List (Fin m)) (x : ℝ) :
    invWordMap r a (u ++ v) x = invWordMap r a v (invWordMap r a u x) := by
  simp [invWordMap, List.foldl_append]

/-- Right-inverse law $f_j(T_j(x)) = x$ when $r_j \ne 0$. -/
@[grind =]
lemma simMap_invBranch {r a : Fin m → ℝ} {j : Fin m} (hr : r j ≠ 0) (x : ℝ) :
    simMap r a j (invBranch r a j x) = x := by
  rw [simMap_apply, invBranch_apply, mul_comm (r j), mul_assoc, inv_mul_cancel₀ hr, mul_one,
    sub_add_cancel]

/-- Left-inverse law $T_j(f_j(x)) = x$ when $r_j \ne 0$. -/
@[grind =]
lemma invBranch_simMap {r a : Fin m → ℝ} {j : Fin m} (hr : r j ≠ 0) (x : ℝ) :
    invBranch r a j (simMap r a j x) = x := by
  rw [simMap_apply, invBranch_apply, add_sub_cancel_right, mul_right_comm, mul_inv_cancel₀ hr,
    one_mul]

/-- Word right-inverse law $f_w(T_w(x)) = x$ when all ratios are nonzero. -/
@[simp, grind =]
theorem wordMap_invWordMap {r a : Fin m → ℝ} (hr : ∀ j, r j ≠ 0) (w : List (Fin m)) (x : ℝ) :
    Dynamics.wordMap (Dynamics.affineSimIFS r a) w (invWordMap r a w x) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons j u ih =>
    rw [Dynamics.wordMap_cons, Function.comp_apply, invWordMap_cons, ih]
    exact simMap_invBranch (hr j) x

/-- Word left-inverse law $T_w(f_w(x)) = x$ when all ratios are nonzero. -/
@[simp, grind =]
theorem invWordMap_wordMap {r a : Fin m → ℝ} (hr : ∀ j, r j ≠ 0) (w : List (Fin m)) (x : ℝ) :
    invWordMap r a w (Dynamics.wordMap (Dynamics.affineSimIFS r a) w x) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons j u ih =>
    rw [Dynamics.wordMap_cons, Function.comp_apply, invWordMap_cons]
    change invWordMap r a u (invBranch r a j (simMap r a j _)) = x
    rw [invBranch_simMap (hr j), ih]

/-- Strict monotonicity of `invBranch r a j` when $r_j > 0$. -/
theorem strictMono_invBranch {r a : Fin m → ℝ} {j : Fin m} (hr : 0 < r j) :
    StrictMono (invBranch r a j) :=
  fun _ _ hxy ↦ mul_lt_mul_of_pos_right (sub_lt_sub_right hxy (a j)) (inv_pos.mpr hr)

/-- Strict monotonicity of `invWordMap r a w` when all $r_j > 0$. -/
theorem strictMono_invWordMap {r a : Fin m → ℝ} (hr0 : ∀ j, 0 < r j) (w : List (Fin m)) :
    StrictMono (invWordMap r a w) := by
  induction w with
  | nil => exact strictMono_id
  | cons j u ih => exact ih.comp (strictMono_invBranch (hr0 j))

/-- Continuity of `invBranch r a j`. -/
@[fun_prop]
theorem continuous_invBranch (r a : Fin m → ℝ) (j : Fin m) :
    Continuous (invBranch r a j) :=
  (continuous_id.sub continuous_const).mul continuous_const

/-- Continuity of `invWordMap r a w` for every finite word $w$. -/
@[fun_prop]
theorem continuous_invWordMap (r a : Fin m → ℝ) (w : List (Fin m)) :
    Continuous (invWordMap r a w) := by
  induction w with
  | nil => exact continuous_id
  | cons j u ih =>
    have heq : invWordMap r a (j :: u) = invWordMap r a u ∘ invBranch r a j := rfl
    rw [heq]
    exact ih.comp (continuous_invBranch r a j)

/-- Preimage characterization $I_j = T_j^{-1}(K)$ of the first-level pieces. -/
theorem firstLevelSet_eq_preimage_invBranch {r a : Fin m → ℝ} (hr0 : ∀ j, 0 < r j) (j : Fin m) :
    firstLevelSet r a j = invBranch r a j ⁻¹' attractorSet r a := by
  ext x
  simp only [firstLevelSet_def, mem_image, mem_preimage]
  refine ⟨fun ⟨y, hy, hxy⟩ ↦ ?_, fun hx ↦ ⟨invBranch r a j x, hx, simMap_invBranch (hr0 j).ne' x⟩⟩
  rw [← hxy, invBranch_simMap (hr0 j).ne']
  exact hy

/-- Preimage characterization $f_w(K) = T_w^{-1}(K)$ of word cylinders. -/
theorem wordMap_attractorSet_eq_preimage_invWordMap {r a : Fin m → ℝ} (hr0 : ∀ j, 0 < r j)
    (w : List (Fin m)) :
    Dynamics.wordMap (Dynamics.affineSimIFS r a) w '' attractorSet r a =
      invWordMap r a w ⁻¹' attractorSet r a := by
  have hne : ∀ j, r j ≠ 0 := fun j ↦ (hr0 j).ne'
  ext x
  simp only [mem_image, mem_preimage]
  refine ⟨fun ⟨y, hy, hxy⟩ ↦ ?_, fun hx ↦ ⟨invWordMap r a w x, hx, wordMap_invWordMap hne w x⟩⟩
  rw [← hxy, invWordMap_wordMap hne]
  exact hy

/-! #### Interval Escape Permanence -/

section IntervalEscape

variable [NeZero m] {r a : Fin m → ℝ} {c d : ℝ}

/-- Left escape bound: when $K = [c, d]$ and $0 < r_j < 1$, any point $x < c$ is mapped strictly
below $c$ by every inverse branch $T_j$. -/
theorem invBranch_lt_of_lt_left (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1)
    (hK : attractorSet r a = Set.Icc c d) (j : Fin m) {x : ℝ} (hx : x < c) :
    invBranch r a j x < c := by
  have hc_mem : c ∈ Set.Icc c d := by
    obtain ⟨z, hz⟩ := hK ▸ nonempty_attractorSet r a
    exact ⟨le_rfl, hz.1.trans hz.2⟩
  have hfc_mem : simMap r a j c ∈ Set.Icc c d :=
    hK ▸ firstLevelSet_subset_attractorSet hr0 hr1 j ⟨c, hK.symm ▸ hc_mem, rfl⟩
  have hfc_ge : c ≤ r j * c + a j := hfc_mem.1
  have hr_pos : 0 < r j := hr0 j
  have hlt : x - a j < c * r j := by linarith [hr1 j]
  calc invBranch r a j x = (x - a j) * (r j)⁻¹ := rfl
    _ < (c * r j) * (r j)⁻¹ := mul_lt_mul_of_pos_right hlt (inv_pos.mpr hr_pos)
    _ = c := by rw [mul_assoc, mul_inv_cancel₀ hr_pos.ne', mul_one]

/-- Right escape bound: when $K = [c, d]$ and $0 < r_j < 1$, any point $x > d$ is mapped strictly
above $d$ by every inverse branch $T_j$. -/
theorem invBranch_gt_of_gt_right (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1)
    (hK : attractorSet r a = Set.Icc c d) (j : Fin m) {x : ℝ} (hx : d < x) :
    d < invBranch r a j x := by
  have hd_mem : d ∈ Set.Icc c d := by
    obtain ⟨z, hz⟩ := hK ▸ nonempty_attractorSet r a
    exact ⟨hz.1.trans hz.2, le_rfl⟩
  have hfd_mem : simMap r a j d ∈ Set.Icc c d :=
    hK ▸ firstLevelSet_subset_attractorSet hr0 hr1 j ⟨d, hK.symm ▸ hd_mem, rfl⟩
  have hfd_le : r j * d + a j ≤ d := hfd_mem.2
  have hr_pos : 0 < r j := hr0 j
  have hgt : d * r j < x - a j := by linarith [hr1 j]
  calc d = (d * r j) * (r j)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hr_pos.ne', mul_one]
    _ < (x - a j) * (r j)⁻¹ := mul_lt_mul_of_pos_right hgt (inv_pos.mpr hr_pos)
    _ = invBranch r a j x := rfl

private lemma invWordMap_lt_of_lt_left (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1)
    (hK : attractorSet r a = Set.Icc c d) (w : List (Fin m)) {x : ℝ} (hx : x < c) :
    invWordMap r a w x < c := by
  induction w generalizing x with
  | nil => exact hx
  | cons j u ih => exact ih (invBranch_lt_of_lt_left hr0 hr1 hK j hx)

private lemma invWordMap_gt_of_gt_right (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1)
    (hK : attractorSet r a = Set.Icc c d) (w : List (Fin m)) {x : ℝ} (hx : d < x) :
    d < invWordMap r a w x := by
  induction w generalizing x with
  | nil => exact hx
  | cons j u ih => exact ih (invBranch_gt_of_gt_right hr0 hr1 hK j hx)

/-- Escape permanence along word prefixes: when $K = [c, d]$, if $T_w(x) \in [c, d]$ then every
intermediate prefix iterate $T_{w_1 \dots w_k}(x)$ also lies in $[c, d]$. -/
theorem invWordMap_take_mem_of_mem (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1)
    (hK : attractorSet r a = Set.Icc c d) {w : List (Fin m)} {x : ℝ}
    (hw : invWordMap r a w x ∈ Set.Icc c d) (k : ℕ) :
    invWordMap r a (w.take k) x ∈ Set.Icc c d := by
  have hsplit : invWordMap r a (w.drop k) (invWordMap r a (w.take k) x) = invWordMap r a w x := by
    rw [← invWordMap_append, List.take_append_drop]
  refine ⟨?_, ?_⟩
  · by_contra! hlt
    have hesc := invWordMap_lt_of_lt_left hr0 hr1 hK (w.drop k) hlt
    rw [hsplit] at hesc
    exact hesc.not_ge hw.1
  · by_contra! hgt
    have hesc := invWordMap_gt_of_gt_right hr0 hr1 hK (w.drop k) hgt
    rw [hsplit] at hesc
    exact hesc.not_ge hw.2

/-- If $T_w(x) \in [c, d]$ when $K = [c, d]$, then $x \in [c, d]$. -/
theorem mem_of_invWordMap_mem (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1)
    (hK : attractorSet r a = Set.Icc c d) {w : List (Fin m)} {x : ℝ}
    (hw : invWordMap r a w x ∈ Set.Icc c d) :
    x ∈ Set.Icc c d := by
  simpa using invWordMap_take_mem_of_mem hr0 hr1 hK hw 0

end IntervalEscape

/-! #### Dynamical Characterization of Codings and Univoque Points -/

section CodingAndUnivoqueCharacterizations

variable [NeZero m] {r a : Fin m → ℝ}

/-- Dynamical characterization of symbolic codings over positive prefix lengths $n \ge 1$:
$\pi(\omega) = x$ if and only if $T_{\omega_0 \dots \omega_{n - 1}}(x) \in K$ for all $n \ge 1$. -/
theorem simProj_eq_iff_forall_invWordMap_mem (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1)
    (ω : ℕ → Fin m) (x : ℝ) :
    simProj r a ω = x ↔
      ∀ n : ℕ, 1 ≤ n → invWordMap r a (Dynamics.seqRestrict ω n) x ∈ attractorSet r a := by
  have hsing := biInter_pos_wordMap_attractorSet_eq_singleton (a := a) hr0 hr1 ω
  have hmem_iff : x ∈ ({simProj r a ω} : Set ℝ) ↔
      ∀ n : ℕ, 1 ≤ n → invWordMap r a (Dynamics.seqRestrict ω n) x ∈ attractorSet r a := by
    rw [← hsing]
    simp [wordMap_attractorSet_eq_preimage_invWordMap hr0]
  rw [mem_singleton_iff, eq_comm] at hmem_iff
  exact hmem_iff

/-- Dynamical characterization of symbolic codings over all $n \in \mathbb{N}$:
$\pi(\omega) = x$ if and only if $T_{\omega_0 \dots \omega_{n - 1}}(x) \in K$ for all
$n \in \mathbb{N}$. -/
theorem simProj_eq_iff_forall_invWordMap_mem_nat (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1)
    (ω : ℕ → Fin m) (x : ℝ) :
    simProj r a ω = x ↔
      ∀ n : ℕ, invWordMap r a (Dynamics.seqRestrict ω n) x ∈ attractorSet r a := by
  have hsing := iInter_wordMap_attractorSet_eq_singleton (a := a) hr0 hr1 ω
  have hmem_iff : x ∈ ({simProj r a ω} : Set ℝ) ↔
      ∀ n : ℕ, invWordMap r a (Dynamics.seqRestrict ω n) x ∈ attractorSet r a := by
    rw [← hsing]
    simp [wordMap_attractorSet_eq_preimage_invWordMap hr0]
  rw [mem_singleton_iff, eq_comm] at hmem_iff
  exact hmem_iff

/-- When $\pi(\omega) = x$, the $n$-step inverse iterate equals the shifted coding projection:
$T_{\omega_0 \dots \omega_{n - 1}}(x) = \pi(\sigma^n(\omega))$. -/
theorem invWordMap_seqRestrict_eq_simProj_seqShift (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1)
    (ω : ℕ → Fin m) (n : ℕ) :
    invWordMap r a (Dynamics.seqRestrict ω n) (simProj r a ω) =
      simProj r a (Dynamics.seqShift^[n] ω) := by
  have hproj : simProj r a ω =
      Dynamics.wordMap (Dynamics.affineSimIFS r a) (Dynamics.seqRestrict ω n)
        (simProj r a (Dynamics.seqShift^[n] ω)) := by
    conv_lhs => rw [← Dynamics.seqAppendWord_seqRestrict_seqShift ω n]
    exact simProj_seqAppendWord hr0 hr1 _ _
  rw [hproj, invWordMap_wordMap (fun j ↦ (hr0 j).ne')]

private lemma seqAppendWord_get_length {α : Type*} (w : List α) (j : α) (ω : ℕ → α) :
    Dynamics.seqAppendWord (w ++ [j]) ω w.length = j := by
  induction w with
  | nil => rfl
  | cons i u ih => simpa [List.length_cons] using ih

private lemma exists_first_diff_of_ne {α : Type*} {ω₁ ω₂ : ℕ → α} (hne : ω₁ ≠ ω₂) :
    ∃ N : ℕ, (∀ i < N, ω₁ i = ω₂ i) ∧ ω₁ N ≠ ω₂ N := by
  classical
  have hex : ∃ n : ℕ, ω₁ n ≠ ω₂ n := Function.ne_iff.mp hne
  exact ⟨Nat.find hex, fun i hi ↦ not_not.mp (Nat.find_min hex hi), Nat.find_spec hex⟩

private lemma seqRestrict_eq_of_lt_eq {α : Type*} {ω₁ ω₂ : ℕ → α} {N : ℕ}
    (h : ∀ i < N, ω₁ i = ω₂ i) :
    Dynamics.seqRestrict ω₁ N = Dynamics.seqRestrict ω₂ N := by
  induction N generalizing ω₁ ω₂ with
  | zero => rfl
  | succ N ih =>
    rw [Dynamics.seqRestrict_succ, Dynamics.seqRestrict_succ, h 0 (Nat.zero_lt_succ N),
      ih (ω₁ := Dynamics.seqShift ω₁) (ω₂ := Dynamics.seqShift ω₂)
        (fun i hi ↦ h (i + 1) (Nat.succ_lt_succ hi))]

/-- If $T_{w k}(x) \in K$ and $T_{w l}(x) \in K$ for distinct branches $k \ne l$, then $x$ admits
two distinct symbolic codings and hence $x \notin U$. -/
theorem not_mem_univoqueSet_of_invWordMap_mem (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1)
    {w : List (Fin m)} {k l : Fin m} {x : ℝ} (hkl : k ≠ l)
    (hwk : invWordMap r a (w ++ [k]) x ∈ attractorSet r a)
    (hwl : invWordMap r a (w ++ [l]) x ∈ attractorSet r a) :
    x ∉ univoqueSet r a := by
  intro hxU
  obtain ⟨ω₁, hω₁⟩ := mem_attractorSet_iff.mp hwk
  obtain ⟨ω₂, hω₂⟩ := mem_attractorSet_iff.mp hwl
  have hne : ∀ j, r j ≠ 0 := fun j ↦ (hr0 j).ne'
  have hτ₁ : simProj r a (Dynamics.seqAppendWord (w ++ [k]) ω₁) = x := by
    rw [simProj_seqAppendWord hr0 hr1, hω₁, wordMap_invWordMap hne]
  have hτ₂ : simProj r a (Dynamics.seqAppendWord (w ++ [l]) ω₂) = x := by
    rw [simProj_seqAppendWord hr0 hr1, hω₂, wordMap_invWordMap hne]
  obtain ⟨_, _, huniq⟩ := mem_univoqueSet_iff.mp hxU
  have heq : Dynamics.seqAppendWord (w ++ [k]) ω₁ = Dynamics.seqAppendWord (w ++ [l]) ω₂ :=
    (huniq _ hτ₁).trans (huniq _ hτ₂).symm
  have hk_eq_l : k = l := by
    have hidx := congr_fun heq w.length
    rwa [seqAppendWord_get_length, seqAppendWord_get_length] at hidx
  exact hkl hk_eq_l

/-- Branching characterization of non-univoque points: for any $x \in K$, there exist a finite word
$w$ and distinct symbols $k \ne l$ satisfying $T_{w k}(x) \in K$ and $T_{w l}(x) \in K$ if and only
if $x \notin U$. -/
theorem not_mem_univoqueSet_iff_exists_invWordMap (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1)
    {x : ℝ} (hx : x ∈ attractorSet r a) :
    (∃ (w : List (Fin m)) (k l : Fin m),
      k ≠ l ∧ invWordMap r a (w ++ [k]) x ∈ attractorSet r a ∧
        invWordMap r a (w ++ [l]) x ∈ attractorSet r a) ↔
      x ∉ univoqueSet r a := by
  constructor
  · rintro ⟨w, k, l, hkl, hwk, hwl⟩
    exact not_mem_univoqueSet_of_invWordMap_mem hr0 hr1 hkl hwk hwl
  · intro hxU
    obtain ⟨ω₁, hω₁⟩ := mem_attractorSet_iff.mp hx
    have hnot_uniq : ¬ ∀ ω₂ : ℕ → Fin m, simProj r a ω₂ = x → ω₂ = ω₁ :=
      fun huniq ↦ hxU (mem_univoqueSet_iff.mpr ⟨ω₁, hω₁, huniq⟩)
    push Not at hnot_uniq
    obtain ⟨ω₂, hω₂, hne⟩ := hnot_uniq
    obtain ⟨N, hlt, hdiff⟩ := exists_first_diff_of_ne hne.symm
    refine ⟨Dynamics.seqRestrict ω₁ N, ω₁ N, ω₂ N, hdiff, ?_, ?_⟩
    · rw [← Dynamics.seqRestrict_succ_append]
      exact (simProj_eq_iff_forall_invWordMap_mem_nat hr0 hr1 ω₁ x).mp hω₁ (N + 1)
    · rw [seqRestrict_eq_of_lt_eq hlt, ← Dynamics.seqRestrict_succ_append]
      exact (simProj_eq_iff_forall_invWordMap_mem_nat hr0 hr1 ω₂ x).mp hω₂ (N + 1)

/-- Reformulation of the univoque set via avoidance of pairwise first-level intersections
$I_k \cap I_l$ ($k < l$) under all finite inverse-branch iterates $T_w$. -/
theorem univoqueSet_eq_avoid_firstLevel_inter (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1) :
    univoqueSet r a =
      {x ∈ attractorSet r a |
        ¬ ∃ (k l : Fin m) (w : List (Fin m)),
          k < l ∧ invWordMap r a w x ∈ firstLevelSet r a k ∩ firstLevelSet r a l} := by
  ext x
  simp only [Set.mem_ofPred_eq]
  by_cases hx : x ∈ attractorSet r a
  · simp only [hx, true_and]
    rw [← not_iff_not, not_not, ← not_mem_univoqueSet_iff_exists_invWordMap hr0 hr1 hx]
    constructor
    · rintro ⟨w, k, l, hkl, hwk, hwl⟩
      rw [invWordMap_append, invWordMap_singleton, ← mem_preimage,
        ← firstLevelSet_eq_preimage_invBranch hr0] at hwk hwl
      rcases lt_or_gt_of_ne hkl with hlt | hgt
      · exact ⟨k, l, w, hlt, hwk, hwl⟩
      · exact ⟨l, k, w, hgt, hwl, hwk⟩
    · rintro ⟨k, l, w, hlt, hwk, hwl⟩
      rw [firstLevelSet_eq_preimage_invBranch hr0, mem_preimage, ← invWordMap_singleton,
        ← invWordMap_append] at hwk hwl
      exact ⟨w, k, l, hlt.ne, hwk, hwl⟩
  · refine iff_of_false (fun hxU ↦ hx (univoqueSet_subset_attractorSet r a hxU)) ?_
    exact fun h ↦ hx h.1

end CodingAndUnivoqueCharacterizations

end DynamicalInverseBranches

/-! ### Section 4: Two-Branch $\beta$-Transformation Benchmark ($1 < \beta < 2$) -/

section ExampleTwoBranch

/-- Homogeneous contraction ratio vector $r_0 = r_1 = \beta^{-1}$ for the two-branch
$\beta$-IFS. -/
noncomputable def exampleTwoBranchR (β : ℝ) : Fin 2 → ℝ :=
  fun _ ↦ β⁻¹

/-- Definitional unfolding of `exampleTwoBranchR`. -/
lemma exampleTwoBranchR_def (β : ℝ) :
    exampleTwoBranchR β = fun _ ↦ β⁻¹ := rfl

/-- Pointwise evaluation of `exampleTwoBranchR`. -/
@[simp, grind =]
lemma exampleTwoBranchR_apply (β : ℝ) (j : Fin 2) :
    exampleTwoBranchR β j = β⁻¹ := rfl

/-- Translation vector $a_0 = 0$, $a_1 = \beta^{-1}$ for the two-branch $\beta$-IFS
$f_0(x) = \beta^{-1} x$, $f_1(x) = \beta^{-1}(x + 1)$. -/
noncomputable def exampleTwoBranchA (β : ℝ) : Fin 2 → ℝ :=
  ![0, β⁻¹]

/-- Definitional unfolding of `exampleTwoBranchA`. -/
lemma exampleTwoBranchA_def (β : ℝ) :
    exampleTwoBranchA β = ![0, β⁻¹] := rfl

/-- Evaluation of `exampleTwoBranchA` at branch $0$. -/
@[simp, grind =]
lemma exampleTwoBranchA_zero (β : ℝ) :
    exampleTwoBranchA β 0 = 0 := rfl

/-- Evaluation of `exampleTwoBranchA` at branch $1$. -/
@[simp, grind =]
lemma exampleTwoBranchA_one (β : ℝ) :
    exampleTwoBranchA β 1 = β⁻¹ := rfl

/-- Homogeneity of `exampleTwoBranchR β`. -/
theorem isHomogeneousIFS_exampleTwoBranchR (β : ℝ) :
    IsHomogeneousIFS (exampleTwoBranchR β) :=
  isHomogeneousIFS_const 2 β⁻¹

/-- Evaluation of the inverse branch $T_0(x) = \beta x$. -/
@[grind =]
lemma invBranch_exampleTwoBranch_zero (β x : ℝ) :
    invBranch (exampleTwoBranchR β) (exampleTwoBranchA β) 0 x = β * x := by
  simp [invBranch_apply, mul_comm]

/-- Evaluation of the inverse branch $T_1(x) = \beta x - 1$ when $\beta \ne 0$. -/
@[grind =]
lemma invBranch_exampleTwoBranch_one {β : ℝ} (hβ : β ≠ 0) (x : ℝ) :
    invBranch (exampleTwoBranchR β) (exampleTwoBranchA β) 1 x = β * x - 1 := by
  rw [invBranch_apply, exampleTwoBranchR_apply, exampleTwoBranchA_one, inv_inv]
  field_simp [hβ]

private lemma exampleTwoBranchR_pos {β : ℝ} (hβ1 : 1 < β) :
    ∀ j : Fin 2, 0 < exampleTwoBranchR β j :=
  fun _ ↦ inv_pos.mpr (zero_lt_one.trans hβ1)

private lemma exampleTwoBranchR_lt_one {β : ℝ} (hβ1 : 1 < β) :
    ∀ j : Fin 2, exampleTwoBranchR β j < 1 :=
  fun _ ↦ inv_lt_one_of_one_lt₀ hβ1

private lemma iUnion_fin_two_eq {α : Type*} (s : Fin 2 → Set α) :
    (⋃ j : Fin 2, s j) = s 0 ∪ s 1 := by
  ext x
  simp only [mem_iUnion, mem_union, Fin.exists_fin_two]

private lemma image_simMap_exampleTwoBranch_zero {β : ℝ} (hβ1 : 1 < β) :
    simMap (exampleTwoBranchR β) (exampleTwoBranchA β) 0 '' Set.Icc 0 (1 / (β - 1)) =
      Set.Icc 0 (1 / (β * (β - 1))) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ1
  have hβsub : 0 < β - 1 := sub_pos.mpr hβ1
  ext y
  simp only [mem_image, simMap_apply, exampleTwoBranchR_apply, exampleTwoBranchA_zero, add_zero,
    mem_Icc]
  constructor
  · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
    refine ⟨mul_nonneg (inv_nonneg.mpr hβ0.le) hx0, ?_⟩
    calc β⁻¹ * x ≤ β⁻¹ * (1 / (β - 1)) :=
          mul_le_mul_of_nonneg_left hx1 (inv_nonneg.mpr hβ0.le)
      _ = 1 / (β * (β - 1)) := by field_simp [hβ0.ne', hβsub.ne']
  · rintro ⟨hy0, hy1⟩
    refine ⟨β * y, ⟨mul_nonneg hβ0.le hy0, ?_⟩, by field_simp [hβ0.ne']⟩
    calc β * y ≤ β * (1 / (β * (β - 1))) := mul_le_mul_of_nonneg_left hy1 hβ0.le
      _ = 1 / (β - 1) := by field_simp [hβ0.ne', hβsub.ne']

private lemma image_simMap_exampleTwoBranch_one {β : ℝ} (hβ1 : 1 < β) :
    simMap (exampleTwoBranchR β) (exampleTwoBranchA β) 1 '' Set.Icc 0 (1 / (β - 1)) =
      Set.Icc (1 / β) (1 / (β - 1)) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ1
  have hβsub : 0 < β - 1 := sub_pos.mpr hβ1
  ext y
  simp only [mem_image, simMap_apply, exampleTwoBranchR_apply, exampleTwoBranchA_one, mem_Icc]
  constructor
  · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · have hnn : 0 ≤ β⁻¹ * x := mul_nonneg (inv_nonneg.mpr hβ0.le) hx0
      rw [one_div]
      linarith
    · calc β⁻¹ * x + β⁻¹ ≤ β⁻¹ * (1 / (β - 1)) + β⁻¹ :=
            add_le_add_left (mul_le_mul_of_nonneg_left hx1 (inv_nonneg.mpr hβ0.le)) _
        _ = 1 / (β - 1) := by field_simp [hβ0.ne', hβsub.ne']; ring
  · rintro ⟨hy0, hy1⟩
    refine ⟨β * y - 1, ⟨?_, ?_⟩, by field_simp [hβ0.ne']; ring⟩
    · have h1 : 1 ≤ β * y := by
        calc (1 : ℝ) = β * (1 / β) := by field_simp [hβ0.ne']
          _ ≤ β * y := mul_le_mul_of_nonneg_left hy0 hβ0.le
      linarith
    · have h2 : β * y ≤ β / (β - 1) := by
        calc β * y ≤ β * (1 / (β - 1)) := mul_le_mul_of_nonneg_left hy1 hβ0.le
          _ = β / (β - 1) := mul_one_div β (β - 1)
      have h3 : β / (β - 1) - 1 = 1 / (β - 1) := by field_simp [hβsub.ne']; ring
      linarith

/-- For $1 < \beta < 2$, the attractor of $\{f_0(x) = \beta^{-1} x,\; f_1(x) = \beta^{-1}(x + 1)\}$
is the closed interval $[0, 1 / (\beta - 1)]$. -/
theorem attractorSet_exampleTwoBranch {β : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2) :
    attractorSet (exampleTwoBranchR β) (exampleTwoBranchA β) = Set.Icc 0 (1 / (β - 1)) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ1
  have hβsub : 0 < β - 1 := sub_pos.mpr hβ1
  symm
  refine eq_attractorSet_of_isCompact_nonempty_iUnion
    (exampleTwoBranchR_pos hβ1) (exampleTwoBranchR_lt_one hβ1) isCompact_Icc
    (nonempty_Icc.mpr (by positivity)) ?_
  rw [iUnion_fin_two_eq, image_simMap_exampleTwoBranch_zero hβ1,
    image_simMap_exampleTwoBranch_one hβ1]
  have hmid : 1 / β ≤ 1 / (β * (β - 1)) := by
    refine one_div_le_one_div_of_le (mul_pos hβ0 hβsub) ?_
    nlinarith
  have hleft : (0 : ℝ) ≤ 1 / β := by positivity
  have hright : 1 / (β * (β - 1)) ≤ 1 / (β - 1) := by
    refine one_div_le_one_div_of_le hβsub ?_
    nlinarith
  rw [Icc_union_Icc' hmid (hleft.trans (hmid.trans hright)), min_eq_left hleft, max_eq_right hright]

/-- First-level overlap (switch region) for $1 < \beta < 2$:
$f_0([0, 1 / (\beta - 1)]) \cap f_1([0, 1 / (\beta - 1)]) =
[1 / \beta, 1 / (\beta (\beta - 1))]$. -/
theorem firstLevelSet_inter_exampleTwoBranch {β : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2) :
    firstLevelSet (exampleTwoBranchR β) (exampleTwoBranchA β) 0 ∩
        firstLevelSet (exampleTwoBranchR β) (exampleTwoBranchA β) 1 =
      Set.Icc (1 / β) (1 / (β * (β - 1))) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ1
  have hβsub : 0 < β - 1 := sub_pos.mpr hβ1
  rw [firstLevelSet_def, firstLevelSet_def, attractorSet_exampleTwoBranch hβ1 hβ2,
    image_simMap_exampleTwoBranch_zero hβ1, image_simMap_exampleTwoBranch_one hβ1,
    Icc_inter_Icc, max_eq_right (by positivity), min_eq_left]
  refine one_div_le_one_div_of_le hβsub ?_
  nlinarith

/-- For every point $x$ in the switch interval $[1 / \beta, 1 / (\beta (\beta - 1))]$, both
expanding inverse maps $T_0(x) = \beta x$ and $T_1(x) = \beta x - 1$ map $x$ into the attractor
$[0, 1 / (\beta - 1)]$. -/
theorem mapsTo_invBranch_switch_exampleTwoBranch {β : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2)
    {x : ℝ} (hx : x ∈ Set.Icc (1 / β) (1 / (β * (β - 1)))) :
    invBranch (exampleTwoBranchR β) (exampleTwoBranchA β) 0 x = β * x ∧
      invBranch (exampleTwoBranchR β) (exampleTwoBranchA β) 1 x = β * x - 1 ∧
      invBranch (exampleTwoBranchR β) (exampleTwoBranchA β) 0 x ∈ Set.Icc 0 (1 / (β - 1)) ∧
      invBranch (exampleTwoBranchR β) (exampleTwoBranchA β) 1 x ∈ Set.Icc 0 (1 / (β - 1)) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ1
  have hK := attractorSet_exampleTwoBranch hβ1 hβ2
  have hx_inter : x ∈ firstLevelSet (exampleTwoBranchR β) (exampleTwoBranchA β) 0 ∩
      firstLevelSet (exampleTwoBranchR β) (exampleTwoBranchA β) 1 := by
    rwa [firstLevelSet_inter_exampleTwoBranch hβ1 hβ2]
  rw [firstLevelSet_eq_preimage_invBranch (exampleTwoBranchR_pos hβ1),
    firstLevelSet_eq_preimage_invBranch (exampleTwoBranchR_pos hβ1), hK] at hx_inter
  exact ⟨invBranch_exampleTwoBranch_zero β x, invBranch_exampleTwoBranch_one hβ0.ne' x, hx_inter⟩

/-- Every point of the switch interval $[1 / \beta, 1 / (\beta (\beta - 1))]$ lies in the
complement $[0, 1 / (\beta - 1)] \setminus U$ of the univoque set. -/
theorem switch_subset_diff_univoqueSet_exampleTwoBranch {β : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2) :
    Set.Icc (1 / β) (1 / (β * (β - 1))) ⊆
      Set.Icc 0 (1 / (β - 1)) \ univoqueSet (exampleTwoBranchR β) (exampleTwoBranchA β) := by
  intro x hx
  have hK := attractorSet_exampleTwoBranch hβ1 hβ2
  have hx_inter : x ∈ firstLevelSet (exampleTwoBranchR β) (exampleTwoBranchA β) 0 ∩
      firstLevelSet (exampleTwoBranchR β) (exampleTwoBranchA β) 1 := by
    rwa [firstLevelSet_inter_exampleTwoBranch hβ1 hβ2]
  have hxK : x ∈ Set.Icc 0 (1 / (β - 1)) :=
    hK ▸ firstLevelSet_subset_attractorSet
      (exampleTwoBranchR_pos hβ1) (exampleTwoBranchR_lt_one hβ1) 0 hx_inter.1
  refine ⟨hxK, ?_⟩
  obtain ⟨_, _, h0, h1⟩ := mapsTo_invBranch_switch_exampleTwoBranch hβ1 hβ2 hx
  refine not_mem_univoqueSet_of_invWordMap_mem
    (exampleTwoBranchR_pos hβ1) (exampleTwoBranchR_lt_one hβ1) (w := [])
    (show (0 : Fin 2) ≠ 1 by decide) ?_ ?_
  · simpa [hK] using h0
  · simpa [hK] using h1

end ExampleTwoBranch

end Papers.arxiv_1406_3263
