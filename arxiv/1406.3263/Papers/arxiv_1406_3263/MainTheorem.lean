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

public import Papers.arxiv_1406_3263.Preliminaries

import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.Topology.Connected.Basic

/-!
# Subshift of Finite Type Structure, Universal Codings, and Closedness of the Univoque Set

This module formalizes the symbolic-dynamical finite-type presentation of unique codings, the
constructive switch-region escape criterion, Lebesgue-generic existence of universal codings, and
the topological closedness characterization of the univoque set for one-dimensional contracting
similarity iterated function systems in `arXiv:1406.3263v2`, proved under standard Lean axioms:
1. **Subshift-of-finite-type configuration sets and contiguous block avoidance**: the canonical
   set-level predicate `IsSFTSet` bridging `SymbolicDynamics.FullShift.Subshift.IsOfFiniteType`,
   equivalence with finite forbidden-pattern presentations, closedness and shift invariance, the
   length-$L$ contiguous block avoidance space `blockAvoidSet`, and mutual equivalence between
   `IsSFTSet` and `blockAvoidSet` for all sufficiently large block lengths $L \ge 2$.
2. **Switch locus, cylinder forbidden blocks, and constructive endpoint-escape theorem**: the
   pairwise first-level overlap locus `switchLocus`, the length-$L$ cylinder forbidden block set
   `ifsForbiddenBlocks`, the enlarged collar inclusion into the complement of `univoqueSet`, and
   the constructive identification of `uniqueCodingSet` with `blockAvoidSet` and `IsSFTSet` when
   every switch-interval endpoint maps under some finite inverse branch into the interior of the
   switch locus, instantiated concretely on the two-branch $\beta = 3 / 2$ system.
3. **Universal codings and generic switch-interior entry**: the universal coding predicate
   `IsUniversalCoding`, full-measure existence of universal codings on `attractorSet` via the
   Besicovitch Lebesgue density theorem, nonemptiness of `switchLocus` on nondegenerate interval
   attractors by connectedness, and almost-everywhere finite-step entry into the interior of a
   switch interval.
4. **Topological closedness characterization**: equivalence `IsClosed (univoqueSet r a) ↔
   IsSFTSet (uniqueCodingSet r a)` for arbitrary contracting similarity systems on $\mathbb{R}$.

## Main declarations

- `Papers.arxiv_1406_3263.IsSFTSet`,
  `Papers.arxiv_1406_3263.isSFTSet_iff_exists_finset_forbidden`,
  `Papers.arxiv_1406_3263.blockAvoidSet`,
  `Papers.arxiv_1406_3263.isSFTSet_blockAvoidSet`,
  `Papers.arxiv_1406_3263.IsSFTSet.exists_ge_forall_eq_blockAvoidSet`,
  `Papers.arxiv_1406_3263.isSFTSet_iff_exists_blockAvoidSet`.
- `Papers.arxiv_1406_3263.switchLocus`,
  `Papers.arxiv_1406_3263.univoqueSet_eq_avoid_switchLocus`,
  `Papers.arxiv_1406_3263.ifsForbiddenBlocks`,
  `Papers.arxiv_1406_3263.uniqueCodingSet_eq_blockAvoidSet_of_disjoint`,
  `Papers.arxiv_1406_3263.exists_enlarged_switch_subset_diff_univoqueSet`,
  `Papers.arxiv_1406_3263.exists_blockAvoidSet_uniqueCodingSet_of_switch_endpoints`,
  `Papers.arxiv_1406_3263.isSFTSet_uniqueCodingSet_of_endpoint_escape`,
  `Papers.arxiv_1406_3263.isSFTSet_uniqueCodingSet_exampleTwoBranch_three_halves`.
- `Papers.arxiv_1406_3263.IsUniversalCoding`,
  `Papers.arxiv_1406_3263.ae_exists_isUniversalCoding`,
  `Papers.arxiv_1406_3263.nonempty_switchLocus_of_attractorSet_eq_Icc`,
  `Papers.arxiv_1406_3263.ae_exists_invWordMap_mem_interior_switch`,
  `Papers.arxiv_1406_3263.ae_exists_invWordMap_mem_Ioo_switch`.
- `Papers.arxiv_1406_3263.exists_blockAvoidSet_uniqueCodingSet_of_isClosed_univoqueSet`,
  `Papers.arxiv_1406_3263.isClosed_univoqueSet_iff_isSFTSet`,
  `Papers.arxiv_1406_3263.isClosed_univoqueSet_exampleTwoBranch_three_halves`.

## Source correspondence

- `univoquecoding.tex`, Section 2 (lines 254–288):
  - Switch regions $H_k = I_{i_k} \cap I_{j_k}$ (line 256): `switchLocus`,
    `univoqueSet_eq_avoid_switchLocus`
  - Theorem 2.4 (`\label{MainTheorem}`,
    lines 276–288): `isSFTSet_uniqueCodingSet_of_endpoint_escape`
- `univoquecoding.tex`, Section 3 (lines 289–329):
  - Constructive proof via enlarged switch collar $H$, forbidden length-$L$ blocks $\mathbb{F}$,
    and block-avoidance presentation (lines 291–302): `IsSFTSet`, `blockAvoidSet`,
    `isSFTSet_blockAvoidSet`, `ifsForbiddenBlocks`,
    `exists_enlarged_switch_subset_diff_univoqueSet`,
    `exists_blockAvoidSet_uniqueCodingSet_of_switch_endpoints`
  - Universal codings and `[BS, Theorem 1.4]` (line 303): `IsUniversalCoding`,
    `ae_exists_isUniversalCoding`
  - Corollary 3.1 (`\label{Universal coding}`, lines 304–306):
    `nonempty_switchLocus_of_attractorSet_eq_Icc`, `ae_exists_invWordMap_mem_interior_switch`,
    `ae_exists_invWordMap_mem_Ioo_switch`
  - Theorem 3.5 (`\label{Closedset}`, lines 323–326): `isClosed_univoqueSet_iff_isSFTSet`
-/

@[expose] public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1406_3263

/-! ### Section 1: SFT Configuration Sets and Contiguous Block Avoidance -/

section SFTAndBlockAvoid

/-- A configuration set $X \subseteq \mathbb{N} \to A$ is a subshift of finite type if it is the
underlying carrier of some `S : SymbolicDynamics.FullShift.Subshift A ℕ` satisfying
`S.IsOfFiniteType`. -/
def IsSFTSet {A : Type*} [TopologicalSpace A] [DiscreteTopology A] [Inhabited A]
    (X : Set (ℕ → A)) : Prop :=
  ∃ S : SymbolicDynamics.FullShift.Subshift A ℕ, (S : Set (ℕ → A)) = X ∧ S.IsOfFiniteType

/-- Definitional unfolding of `IsSFTSet`. -/
lemma isSFTSet_def {A : Type*} [TopologicalSpace A] [DiscreteTopology A] [Inhabited A]
    (X : Set (ℕ → A)) :
    IsSFTSet X =
      ∃ S : SymbolicDynamics.FullShift.Subshift A ℕ, (S : Set (ℕ → A)) = X ∧ S.IsOfFiniteType :=
  rfl

/-- Equivalence characterization of `IsSFTSet`. -/
@[simp, grind =]
lemma isSFTSet_iff {A : Type*} [TopologicalSpace A] [DiscreteTopology A] [Inhabited A]
    {X : Set (ℕ → A)} :
    IsSFTSet X ↔
      ∃ S : SymbolicDynamics.FullShift.Subshift A ℕ, (S : Set (ℕ → A)) = X ∧ S.IsOfFiniteType :=
  Iff.rfl

/-- Characterization of `IsSFTSet` via avoidance of a finite `Finset` of forbidden patterns. -/
theorem isSFTSet_iff_exists_finset_forbidden {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Inhabited A] {X : Set (ℕ → A)} :
    IsSFTSet X ↔
      ∃ F : Finset (SymbolicDynamics.FullShift.Pattern A ℕ),
        X = SymbolicDynamics.FullShift.forbidden (↑F : Set _) := by
  constructor
  · rintro ⟨S, rfl, F, rfl⟩
    exact ⟨F, rfl⟩
  · rintro ⟨F, rfl⟩
    exact ⟨SymbolicDynamics.FullShift.Subshift.ofForbidden (↑F : Set _), rfl, ⟨F, rfl⟩⟩

/-- Every subshift-of-finite-type configuration set is closed in the product topology. -/
theorem IsSFTSet.isClosed {A : Type*} [TopologicalSpace A] [DiscreteTopology A] [Inhabited A]
    {X : Set (ℕ → A)} (hX : IsSFTSet X) :
    IsClosed X := by
  rcases hX with ⟨S, rfl, _⟩
  exact S.isClosed

/-- Every subshift-of-finite-type configuration set is forward-invariant under left shifts. -/
theorem IsSFTSet.mapsTo_shift {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [Inhabited A] {X : Set (ℕ → A)} (hX : IsSFTSet X) (k : ℕ) :
    Set.MapsTo (SymbolicDynamics.FullShift.shift k) X X := by
  rcases hX with ⟨S, rfl, _⟩
  exact S.mapsTo k

/-- The full configuration space `Set.univ` satisfies `IsSFTSet`. -/
theorem isSFTSet_univ {A : Type*} [TopologicalSpace A] [DiscreteTopology A] [Inhabited A] :
    IsSFTSet (Set.univ : Set (ℕ → A)) :=
  ⟨⊤, rfl, SymbolicDynamics.FullShift.Subshift.isOfFiniteType_top⟩

/-- The empty configuration set `∅` satisfies `IsSFTSet`. -/
theorem isSFTSet_empty {A : Type*} [TopologicalSpace A] [DiscreteTopology A] [Inhabited A] :
    IsSFTSet (∅ : Set (ℕ → A)) :=
  ⟨⊥, rfl, SymbolicDynamics.FullShift.Subshift.isOfFiniteType_bot⟩

/-- The set of symbolic sequences $\omega : \mathbb{N} \to \mathrm{Fin}\,m$ avoiding all
contiguous length-$L$ blocks in $F \subseteq \mathrm{Fin}\,L \to \mathrm{Fin}\,m$. -/
def blockAvoidSet {m : ℕ} (L : ℕ) (F : Set (Fin L → Fin m)) : Set (ℕ → Fin m) :=
  {ω : ℕ → Fin m | ∀ k : ℕ, (fun i : Fin L ↦ ω (k + i)) ∉ F}

/-- Definitional unfolding of `blockAvoidSet`. -/
lemma blockAvoidSet_def {m : ℕ} (L : ℕ) (F : Set (Fin L → Fin m)) :
    blockAvoidSet L F = {ω : ℕ → Fin m | ∀ k : ℕ, (fun i : Fin L ↦ ω (k + i)) ∉ F} := rfl

/-- Membership characterization for `blockAvoidSet`. -/
@[simp, grind =]
lemma mem_blockAvoidSet_iff {m L : ℕ} {F : Set (Fin L → Fin m)} {ω : ℕ → Fin m} :
    ω ∈ blockAvoidSet L F ↔ ∀ k : ℕ, (fun i : Fin L ↦ ω (k + i)) ∉ F := Iff.rfl

/-- Avoiding the empty set of length-$L$ blocks yields `Set.univ`. -/
@[simp]
lemma blockAvoidSet_empty {m : ℕ} (L : ℕ) :
    blockAvoidSet L (∅ : Set (Fin L → Fin m)) = Set.univ := by
  ext ω
  simp

/-- Avoiding `Set.univ` of length-$L$ blocks yields `∅`. -/
@[simp]
lemma blockAvoidSet_univ {m : ℕ} (L : ℕ) :
    blockAvoidSet L (Set.univ : Set (Fin L → Fin m)) = ∅ := by
  ext ω
  simp only [mem_blockAvoidSet_iff, mem_univ, not_true_eq_false, mem_empty_iff_false, iff_false,
    not_forall]
  exact ⟨0, id⟩

/-- Forward shift invariance of `blockAvoidSet` under `SymbolicDynamics.FullShift.shift`. -/
theorem mapsTo_shift_blockAvoidSet {m L : ℕ} (F : Set (Fin L → Fin m)) (n : ℕ) :
    Set.MapsTo (SymbolicDynamics.FullShift.shift n) (blockAvoidSet L F) (blockAvoidSet L F) := by
  intro ω hω k
  have hsh : (fun i : Fin L ↦ SymbolicDynamics.FullShift.shift n ω (k + i)) =
      fun i : Fin L ↦ ω ((n + k) + i) := by
    funext i
    simp [SymbolicDynamics.FullShift.shift_apply, Nat.add_assoc]
  rw [hsh]
  exact hω (n + k)

/-- Forward shift invariance of `blockAvoidSet` under `Dynamics.seqShift`. -/
theorem mapsTo_seqShift_blockAvoidSet {m L : ℕ} (F : Set (Fin L → Fin m)) :
    Set.MapsTo Dynamics.seqShift (blockAvoidSet L F) (blockAvoidSet L F) := by
  intro ω hω k
  have hsh : (fun i : Fin L ↦ Dynamics.seqShift ω (k + i)) =
      fun i : Fin L ↦ ω ((k + 1) + i) := by
    funext i
    simp [Dynamics.seqShift_apply, Nat.add_right_comm]
  rw [hsh]
  exact hω (k + 1)

private def blockPattern {m : ℕ} [NeZero m] {L : ℕ} (w : Fin L → Fin m) :
    SymbolicDynamics.FullShift.Pattern (Fin m) ℕ where
  config n := if hn : n < L then w ⟨n, hn⟩ else default
  support := Finset.range L
  condition n hn := by
    split_ifs with hlt
    · exact absurd (Finset.mem_range.mpr hlt) hn
    · rfl

private lemma occursInAt_blockPattern_iff {m : ℕ} [NeZero m] {L : ℕ} {w : Fin L → Fin m}
    {ω : ℕ → Fin m} {k : ℕ} :
    (blockPattern w).occursInAt ω k ↔ (fun i : Fin L ↦ ω (k + i)) = w := by
  rw [SymbolicDynamics.FullShift.Pattern.occursInAt_iff]
  constructor
  · intro h
    funext ⟨i, hi⟩
    have hcfg := h i (Finset.mem_range.mpr hi)
    simpa [blockPattern, hi] using hcfg
  · intro h n hn
    have hlt : n < L := Finset.mem_range.mp hn
    have hi := congr_fun h ⟨n, hlt⟩
    simpa [blockPattern, hlt] using hi

/-- Every block avoidance set `blockAvoidSet L F` over a nonempty finite alphabet `Fin m` is a
subshift of finite type. -/
theorem isSFTSet_blockAvoidSet {m : ℕ} [NeZero m] (L : ℕ) (F : Set (Fin L → Fin m)) :
    IsSFTSet (blockAvoidSet L F) := by
  let P : Set (SymbolicDynamics.FullShift.Pattern (Fin m) ℕ) := blockPattern '' F
  let S : SymbolicDynamics.FullShift.Subshift (Fin m) ℕ :=
    SymbolicDynamics.FullShift.Subshift.ofForbidden P
  have hcarrier : (S : Set (ℕ → Fin m)) = blockAvoidSet L F := by
    ext ω
    simp only [S, SymbolicDynamics.FullShift.Subshift.coe_ofForbidden,
      SymbolicDynamics.FullShift.mem_forbidden_iff, P, mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, occursInAt_blockPattern_iff, mem_blockAvoidSet_iff]
    exact ⟨fun h k hk ↦ h _ hk k rfl, fun h w hw k hwk ↦ h k (hwk.symm ▸ hw)⟩
  have hwin : S.HasWindow (Finset.range L) := by
    refine ⟨P, ?_, rfl⟩
    rintro _ ⟨w, _, rfl⟩
    exact Subset.rfl
  exact ⟨S, hcarrier, hwin.isOfFiniteType⟩

/-- Every block avoidance set `blockAvoidSet L F` is closed in `ℕ → Fin m`. -/
theorem isClosed_blockAvoidSet {m : ℕ} [NeZero m] (L : ℕ) (F : Set (Fin L → Fin m)) :
    IsClosed (blockAvoidSet L F) :=
  (isSFTSet_blockAvoidSet L F).isClosed

/-- Every `IsSFTSet` subset of `ℕ → Fin m` admits a threshold $L_0 \ge 2$ above which it can be
presented as `blockAvoidSet L F` for every window length $L \ge L_0$. -/
theorem IsSFTSet.exists_ge_forall_eq_blockAvoidSet {m : ℕ} [NeZero m] {X : Set (ℕ → Fin m)}
    (hX : IsSFTSet X) :
    ∃ L₀ ≥ 2, ∀ L ≥ L₀, ∃ F : Set (Fin L → Fin m), X = blockAvoidSet L F := by
  classical
  obtain ⟨P, rfl⟩ := isSFTSet_iff_exists_finset_forbidden.mp hX
  let W : Finset ℕ := P.biUnion SymbolicDynamics.FullShift.Pattern.support
  let L₀ : ℕ := max 2 (W.sup id + 1)
  refine ⟨L₀, le_max_left _ _, fun L hL ↦ ?_⟩
  have hsup_lt : ∀ p ∈ P, ∀ h ∈ p.support, h < L := fun p hp h hh ↦ by
    have hmem : h ∈ W := Finset.mem_biUnion.mpr ⟨p, hp, hh⟩
    have hle : h ≤ W.sup id := Finset.le_sup (f := id) hmem
    have hlt₀ : h < L₀ := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hle) (le_max_right _ _)
    exact Nat.lt_of_lt_of_le hlt₀ hL
  let F : Set (Fin L → Fin m) :=
    {w : Fin L → Fin m |
      ∃ p, ∃ (hp : p ∈ P), ∀ (h : ℕ) (hh : h ∈ p.support),
        w ⟨h, hsup_lt p hp h hh⟩ = p.config h}
  refine ⟨F, ?_⟩
  ext ω
  simp only [SymbolicDynamics.FullShift.mem_forbidden_iff, Finset.mem_coe,
    SymbolicDynamics.FullShift.Pattern.occursInAt_iff, mem_blockAvoidSet_iff, F,
    Set.mem_ofPred_eq, not_exists]
  exact ⟨fun h k p hp hall ↦ h p hp k hall, fun h p hp k hall ↦ h k p hp hall⟩

/-- Every `IsSFTSet` subset of `ℕ → Fin m` equals `blockAvoidSet L F` for some $L \ge 2$ and
some forbidden block set $F \subseteq \mathrm{Fin}\,L \to \mathrm{Fin}\,m$. -/
theorem IsSFTSet.exists_eq_blockAvoidSet {m : ℕ} [NeZero m] {X : Set (ℕ → Fin m)}
    (hX : IsSFTSet X) :
    ∃ L ≥ 2, ∃ F : Set (Fin L → Fin m), X = blockAvoidSet L F := by
  obtain ⟨L₀, hL₀, hall⟩ := hX.exists_ge_forall_eq_blockAvoidSet
  exact ⟨L₀, hL₀, hall L₀ le_rfl⟩

/-- Over `Fin m` ($m \ge 1$), `IsSFTSet X` holds if and only if $X = \mathrm{blockAvoidSet}\,L\,F$
for some block length $L \ge 2$ and forbidden block family $F$. -/
theorem isSFTSet_iff_exists_blockAvoidSet {m : ℕ} [NeZero m] {X : Set (ℕ → Fin m)} :
    IsSFTSet X ↔ ∃ L ≥ 2, ∃ F : Set (Fin L → Fin m), X = blockAvoidSet L F :=
  ⟨IsSFTSet.exists_eq_blockAvoidSet, fun ⟨L, _, F, hF⟩ ↦ hF ▸ isSFTSet_blockAvoidSet L F⟩

end SFTAndBlockAvoid

/-! ### Section 2: Switch Locus, Forbidden Cylinder Blocks, and Endpoint-Escape SFT Theorem -/

section SwitchLocusAndMainTheorem

variable {m : ℕ}

/-- The pairwise switch locus $\bigcup_{i \ne j} (I_i \cap I_j)$ of first-level overlaps. -/
noncomputable def switchLocus (r a : Fin m → ℝ) : Set ℝ :=
  ⋃ (i : Fin m) (j : Fin m) (_ : i ≠ j), firstLevelSet r a i ∩ firstLevelSet r a j

/-- Definitional unfolding of `switchLocus`. -/
lemma switchLocus_def (r a : Fin m → ℝ) :
    switchLocus r a =
      ⋃ (i : Fin m) (j : Fin m) (_ : i ≠ j), firstLevelSet r a i ∩ firstLevelSet r a j := rfl

/-- Membership characterization for `switchLocus`. -/
@[simp, grind =]
theorem mem_switchLocus_iff {r a : Fin m → ℝ} {x : ℝ} :
    x ∈ switchLocus r a ↔
      ∃ i j : Fin m, i ≠ j ∧ x ∈ firstLevelSet r a i ∧ x ∈ firstLevelSet r a j := by
  simp only [switchLocus_def, mem_iUnion, mem_inter_iff, exists_prop]

/-- Length-$L$ symbolic blocks whose cylinder image $f_w(K)$ intersects a target set $H \subseteq
\mathbb{R}$. -/
noncomputable def ifsForbiddenBlocks (r a : Fin m → ℝ) (H : Set ℝ) (L : ℕ) :
    Set (Fin L → Fin m) :=
  {w : Fin L → Fin m |
    (Dynamics.wordMap (Dynamics.affineSimIFS r a) (List.ofFn w) '' attractorSet r a ∩ H).Nonempty}

/-- Definitional unfolding of `ifsForbiddenBlocks`. -/
lemma ifsForbiddenBlocks_def (r a : Fin m → ℝ) (H : Set ℝ) (L : ℕ) :
    ifsForbiddenBlocks r a H L =
      {w : Fin L → Fin m |
        (Dynamics.wordMap (Dynamics.affineSimIFS r a) (List.ofFn w) ''
          attractorSet r a ∩ H).Nonempty} := rfl

/-- Membership characterization for `ifsForbiddenBlocks`. -/
@[simp, grind =]
lemma mem_ifsForbiddenBlocks_iff {r a : Fin m → ℝ} {H : Set ℝ} {L : ℕ} {w : Fin L → Fin m} :
    w ∈ ifsForbiddenBlocks r a H L ↔
      (Dynamics.wordMap (Dynamics.affineSimIFS r a) (List.ofFn w) ''
        attractorSet r a ∩ H).Nonempty := Iff.rfl

private lemma continuous_simMap (r a : Fin m → ℝ) (j : Fin m) :
    Continuous (simMap r a j) :=
  (continuous_const.mul continuous_id).add continuous_const

section ContractingSwitch

variable [NeZero m] {r a : Fin m → ℝ}

/-- The switch locus is contained in the attractor. -/
theorem switchLocus_subset_attractorSet (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1) :
    switchLocus r a ⊆ attractorSet r a := by
  intro x hx
  obtain ⟨i, _, _, hxi, _⟩ := mem_switchLocus_iff.mp hx
  exact firstLevelSet_subset_attractorSet hr0 hr1 i hxi

/-- The switch locus `switchLocus r a` is compact. -/
theorem isCompact_switchLocus (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1) :
    IsCompact (switchLocus r a) := by
  refine isCompact_iUnion fun i ↦ isCompact_iUnion fun j ↦ isCompact_iUnion fun _ ↦ ?_
  have hi : IsCompact (firstLevelSet r a i) :=
    (isCompact_attractorSet hr0 hr1).image (continuous_simMap r a i)
  have hj : IsCompact (firstLevelSet r a j) :=
    (isCompact_attractorSet hr0 hr1).image (continuous_simMap r a j)
  exact hi.inter hj

/-- Reformulation of `univoqueSet r a` as the set of points in `attractorSet r a` whose finite
inverse-branch iterates never enter `switchLocus r a`. -/
theorem univoqueSet_eq_avoid_switchLocus (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1) :
    univoqueSet r a =
      {x ∈ attractorSet r a | ∀ w : List (Fin m), invWordMap r a w x ∉ switchLocus r a} := by
  rw [univoqueSet_eq_avoid_firstLevel_inter hr0 hr1]
  ext x
  simp only [Set.mem_ofPred_eq, mem_switchLocus_iff, mem_inter_iff]
  refine and_congr_right fun _ ↦ ⟨fun h w ⟨i, j, hij, hi, hj⟩ ↦ ?_,
    fun h ⟨i, j, w, hij, hi, hj⟩ ↦ h w ⟨i, j, hij.ne, hi, hj⟩⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact h ⟨i, j, w, hlt, hi, hj⟩
  · exact h ⟨j, i, w, hgt, hj, hi⟩

/-- Any point mapped into `switchLocus r a` by a finite inverse word does not belong to
`univoqueSet r a`. -/
theorem not_mem_univoqueSet_of_invWordMap_mem_switchLocus (hr0 : ∀ j, 0 < r j)
    (hr1 : ∀ j, r j < 1) {w : List (Fin m)} {x : ℝ}
    (hw : invWordMap r a w x ∈ switchLocus r a) :
    x ∉ univoqueSet r a := by
  rw [univoqueSet_eq_avoid_switchLocus hr0 hr1]
  exact fun hx ↦ hx.2 w hw

/-- The switch locus and the univoque set are disjoint. -/
theorem disjoint_switchLocus_univoqueSet (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1) :
    Disjoint (switchLocus r a) (univoqueSet r a) :=
  Set.disjoint_left.mpr fun _ hx ↦
    not_mem_univoqueSet_of_invWordMap_mem_switchLocus hr0 hr1 (w := []) hx

private lemma ofFn_eq_seqRestrict {α : Type*} (τ : ℕ → α) (L : ℕ) :
    List.ofFn (fun i : Fin L ↦ τ i) = Dynamics.seqRestrict τ L := by
  induction L generalizing τ with
  | zero => rfl
  | succ L ih =>
    rw [List.ofFn_succ, Dynamics.seqRestrict_succ, ← ih (Dynamics.seqShift τ)]
    rfl

private lemma ofFn_seqShift_eq_seqRestrict {α : Type*} (ω : ℕ → α) (k L : ℕ) :
    List.ofFn (fun i : Fin L ↦ ω (k + i)) = Dynamics.seqRestrict (Dynamics.seqShift^[k] ω) L := by
  have heq : (fun i : Fin L ↦ ω (k + i)) = fun i : Fin L ↦ Dynamics.seqShift^[k] ω i := by
    funext i
    simp [Dynamics.seqShift_iterate, Nat.add_comm]
  rw [heq, ofFn_eq_seqRestrict]

private lemma simProj_seqShift_mem_wordMap_ofFn (a : Fin m → ℝ) (hr0 : ∀ j, 0 < r j)
    (hr1 : ∀ j, r j < 1) (ω : ℕ → Fin m) (k L : ℕ) :
    simProj r a (Dynamics.seqShift^[k] ω) ∈
      Dynamics.wordMap (Dynamics.affineSimIFS r a)
        (List.ofFn (fun i : Fin L ↦ ω (k + i))) '' attractorSet r a := by
  rw [ofFn_seqShift_eq_seqRestrict]
  refine ⟨simProj r a (Dynamics.seqShift^[L] (Dynamics.seqShift^[k] ω)),
    simProj_mem_attractorSet r a _, ?_⟩
  rw [← simProj_seqAppendWord hr0 hr1, Dynamics.seqAppendWord_seqRestrict_seqShift]

private lemma simProj_mem_firstLevelSet_zero (a : Fin m → ℝ) (hr0 : ∀ j, 0 < r j)
    (hr1 : ∀ j, r j < 1) (τ : ℕ → Fin m) :
    simProj r a τ ∈ firstLevelSet r a (τ 0) := by
  refine ⟨simProj r a (Dynamics.seqShift τ), simProj_mem_attractorSet r a _, ?_⟩
  rw [← simProj_seqPrepend hr0 hr1, Dynamics.seqPrepend_zero_seqShift]

private lemma exists_first_diff_seq {α : Type*} {ω₁ ω₂ : ℕ → α} (hne : ω₁ ≠ ω₂) :
    ∃ n : ℕ, (∀ i < n, ω₁ i = ω₂ i) ∧ ω₁ n ≠ ω₂ n := by
  classical
  have hex : ∃ n : ℕ, ω₁ n ≠ ω₂ n := Function.ne_iff.mp hne
  exact ⟨Nat.find hex, fun i hi ↦ not_not.mp (Nat.find_min hex hi), Nat.find_spec hex⟩

private lemma seqRestrict_congr_of_lt {α : Type*} {ω₁ ω₂ : ℕ → α} {n : ℕ}
    (h : ∀ i < n, ω₁ i = ω₂ i) :
    Dynamics.seqRestrict ω₁ n = Dynamics.seqRestrict ω₂ n := by
  induction n generalizing ω₁ ω₂ with
  | zero => rfl
  | succ n ih =>
    rw [Dynamics.seqRestrict_succ, Dynamics.seqRestrict_succ, h 0 (Nat.zero_lt_succ n),
      ih (ω₁ := Dynamics.seqShift ω₁) (ω₂ := Dynamics.seqShift ω₂)
        fun i hi ↦ h (i + 1) (Nat.succ_lt_succ hi)]

/-- Core symbolic-geometric block presentation: if every length-$L$ cylinder meeting
`switchLocus r a` is disjoint from `univoqueSet r a`, then `uniqueCodingSet r a` coincides with
`blockAvoidSet L (ifsForbiddenBlocks r a (switchLocus r a) L)`. -/
theorem uniqueCodingSet_eq_blockAvoidSet_of_disjoint (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1)
    {L : ℕ}
    (hdisj : ∀ w ∈ ifsForbiddenBlocks r a (switchLocus r a) L,
      Disjoint (Dynamics.wordMap (Dynamics.affineSimIFS r a) (List.ofFn w) '' attractorSet r a)
        (univoqueSet r a)) :
    uniqueCodingSet r a = blockAvoidSet L (ifsForbiddenBlocks r a (switchLocus r a) L) := by
  ext ω
  rw [mem_blockAvoidSet_iff]
  constructor
  · intro hω k hw
    have hshiftU : Dynamics.seqShift^[k] ω ∈ uniqueCodingSet r a :=
      mapsTo_iterate_seqShift_uniqueCodingSet hr0 hr1 k hω
    have hprojU : simProj r a (Dynamics.seqShift^[k] ω) ∈ univoqueSet r a := hshiftU
    have hprojC := simProj_seqShift_mem_wordMap_ofFn a hr0 hr1 ω k L
    exact (hdisj _ hw).le_bot ⟨hprojC, hprojU⟩
  · intro havoid
    rw [mem_uniqueCodingSet_iff]
    intro ω' hproj
    by_contra hne
    obtain ⟨n, hlt, hdiff⟩ := exists_first_diff_seq (Ne.symm hne)
    have hshift_eq :
        simProj r a (Dynamics.seqShift^[n] ω) = simProj r a (Dynamics.seqShift^[n] ω') := by
      rw [← invWordMap_seqRestrict_eq_simProj_seqShift hr0 hr1 ω n,
        ← invWordMap_seqRestrict_eq_simProj_seqShift hr0 hr1 ω' n,
        seqRestrict_congr_of_lt hlt, hproj]
    have hy_i : simProj r a (Dynamics.seqShift^[n] ω) ∈ firstLevelSet r a (ω n) := by
      simpa [Dynamics.seqShift_iterate] using
        simProj_mem_firstLevelSet_zero a hr0 hr1 (Dynamics.seqShift^[n] ω)
    have hy_j : simProj r a (Dynamics.seqShift^[n] ω) ∈ firstLevelSet r a (ω' n) := by
      rw [hshift_eq]
      simpa [Dynamics.seqShift_iterate] using
        simProj_mem_firstLevelSet_zero a hr0 hr1 (Dynamics.seqShift^[n] ω')
    have hy_sw : simProj r a (Dynamics.seqShift^[n] ω) ∈ switchLocus r a :=
      mem_switchLocus_iff.mpr ⟨ω n, ω' n, hdiff, hy_i, hy_j⟩
    have hy_cyl := simProj_seqShift_mem_wordMap_ofFn a hr0 hr1 ω n L
    exact havoid n ⟨simProj r a (Dynamics.seqShift^[n] ω), hy_cyl, hy_sw⟩

private lemma exists_length_ge_two_diam_wordMap_lt (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ L ≥ 2, ∀ u : List (Fin m), u.length = L →
      Metric.diam (Dynamics.wordMap (Dynamics.affineSimIFS r a) u '' attractorSet r a) < δ := by
  let hhyp := Dynamics.isHyperbolicIFSWith_affineSimIFS (t := a) hr0 hr1
  have hcomp : IsCompact (attractorSet r a) := isCompact_attractorSet hr0 hr1
  let ρ_val : ℝ := ((Finset.univ.sup fun i : Fin m ↦ Real.toNNReal (r i) : ℝ≥0) : ℝ)
  have hρ_lt : ρ_val < 1 := by exact_mod_cast hhyp.lt_one
  have hρ_nn : 0 ≤ ρ_val := NNReal.coe_nonneg _
  have htend : Tendsto (fun L : ℕ ↦ ρ_val ^ L * Metric.diam (attractorSet r a)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt).mul_const
      (Metric.diam (attractorSet r a))
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hδ))
  refine ⟨max 2 L₀, le_max_left _ _, fun u hu ↦ ?_⟩
  have hbd := Dynamics.diam_ifsCell_le hhyp hcomp.isBounded u
  rw [Dynamics.ifsCell_def, hu] at hbd
  exact hbd.trans_lt (hL₀ (max 2 L₀) (le_max_right _ _))

/-- Enlarged switch-collar inclusion: when `attractorSet r a = [c, d]`, `switchLocus r a` is a
finite union of interior switch intervals $[a_k, b_k] \subseteq (c, d)$, and every endpoint $a_k$
and $b_k$ maps under some finite inverse branch into $\bigcup_i (a_i, b_i)$, there exists $\delta >
0$ such that every enlarged interval $[a_k - \delta, b_k + \delta]$ lies inside $[c, d] \setminus
\mathrm{univoqueSet}\,r\,a$. -/
theorem exists_enlarged_switch_subset_diff_univoqueSet (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1)
    {c d : ℝ} {s : ℕ} {aSw bSw : Fin s → ℝ}
    (hK : attractorSet r a = Set.Icc c d)
    (hSw : switchLocus r a = ⋃ k : Fin s, Set.Icc (aSw k) (bSw k))
    (haSw : ∀ k : Fin s, c < aSw k)
    (habSw : ∀ k : Fin s, aSw k < bSw k)
    (hbSw : ∀ k : Fin s, bSw k < d)
    (hLeft : ∀ k : Fin s, ∃ η : List (Fin m),
      invWordMap r a η (aSw k) ∈ ⋃ i : Fin s, Set.Ioo (aSw i) (bSw i))
    (hRight : ∀ k : Fin s, ∃ ω : List (Fin m),
      invWordMap r a ω (bSw k) ∈ ⋃ i : Fin s, Set.Ioo (aSw i) (bSw i)) :
    ∃ δ > 0,
      (∀ k : Fin s, c ≤ aSw k - δ ∧ bSw k + δ ≤ d) ∧
        (⋃ k : Fin s, Set.Icc (aSw k - δ) (bSw k + δ)) ⊆ Set.Icc c d \ univoqueSet r a := by
  let Uopen : Set ℝ := ⋃ i : Fin s, Set.Ioo (aSw i) (bSw i)
  have hUopen : IsOpen Uopen := isOpen_iUnion fun _ ↦ isOpen_Ioo
  have hU_sub : Uopen ⊆ switchLocus r a := by
    rw [hSw]
    exact iUnion_mono fun i ↦ Ioo_subset_Icc_self
  have hloc : ∀ k : Fin s, ∃ δk > 0,
      c ≤ aSw k - δk ∧ bSw k + δk ≤ d ∧
        Set.Icc (aSw k - δk) (bSw k + δk) ⊆ Set.Icc c d \ univoqueSet r a := by
    intro k
    obtain ⟨η, hη⟩ := hLeft k
    obtain ⟨ω, hω⟩ := hRight k
    have hpreL : IsOpen (invWordMap r a η ⁻¹' Uopen) :=
      hUopen.preimage (continuous_invWordMap r a η)
    have hpreR : IsOpen (invWordMap r a ω ⁻¹' Uopen) :=
      hUopen.preimage (continuous_invWordMap r a ω)
    obtain ⟨εL, hεL_pos, hballL⟩ := Metric.isOpen_iff.mp hpreL (aSw k) hη
    obtain ⟨εR, hεR_pos, hballR⟩ := Metric.isOpen_iff.mp hpreR (bSw k) hω
    let δk : ℝ := min (min (aSw k - c) (d - bSw k)) (min (εL / 2) (εR / 2))
    have hδk_pos : 0 < δk :=
      lt_min (lt_min (sub_pos.mpr (haSw k)) (sub_pos.mpr (hbSw k)))
        (lt_min (half_pos hεL_pos) (half_pos hεR_pos))
    have hc_le : c ≤ aSw k - δk := by
      have hle : δk ≤ aSw k - c := (min_le_left _ _).trans (min_le_left _ _)
      linarith
    have hd_ge : bSw k + δk ≤ d := by
      have hle : δk ≤ d - bSw k := (min_le_left _ _).trans (min_le_right _ _)
      linarith
    have hδL : δk < εL :=
      ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hεL_pos)
    have hδR : δk < εR :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hεR_pos)
    refine ⟨δk, hδk_pos, hc_le, hd_ge, ?_⟩
    have hdecomp : Set.Icc (aSw k - δk) (bSw k + δk) =
        (Set.Icc (aSw k - δk) (aSw k) ∪ Set.Icc (aSw k) (bSw k)) ∪
          Set.Icc (bSw k) (bSw k + δk) := by
      rw [Icc_union_Icc_eq_Icc (by linarith) (habSw k).le,
        Icc_union_Icc_eq_Icc (by linarith [habSw k]) (by linarith)]
    rw [hdecomp]
    refine union_subset (union_subset ?_ ?_) ?_
    · intro x hx
      have hxK : x ∈ attractorSet r a :=
        hK.symm ▸ ⟨hc_le.trans hx.1, hx.2.trans ((habSw k).le.trans (hbSw k).le)⟩
      have hx_ball : x ∈ Metric.ball (aSw k) εL := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.2)]
        linarith [hx.1]
      refine ⟨hK ▸ hxK, ?_⟩
      exact not_mem_univoqueSet_of_invWordMap_mem_switchLocus hr0 hr1 (hU_sub (hballL hx_ball))
    · intro x hx
      have hx_sw : x ∈ switchLocus r a := hSw ▸ mem_iUnion.mpr ⟨k, hx⟩
      exact ⟨hK ▸ switchLocus_subset_attractorSet hr0 hr1 hx_sw, fun hxU ↦
        (disjoint_switchLocus_univoqueSet hr0 hr1).le_bot ⟨hx_sw, hxU⟩⟩
    · intro x hx
      have hxK : x ∈ attractorSet r a :=
        hK.symm ▸ ⟨((haSw k).le.trans (habSw k).le).trans hx.1, hx.2.trans hd_ge⟩
      have hx_ball : x ∈ Metric.ball (bSw k) εR := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
        linarith [hx.2]
      refine ⟨hK ▸ hxK, ?_⟩
      exact not_mem_univoqueSet_of_invWordMap_mem_switchLocus hr0 hr1 (hU_sub (hballR hx_ball))
  choose δf hδf_pos hc_le hd_ge hsub using hloc
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · exact ⟨1, zero_lt_one, fun k ↦ Fin.elim0 k, iUnion_subset fun k ↦ Fin.elim0 k⟩
  · have hne : (Finset.univ : Finset (Fin s)).Nonempty :=
      ⟨⟨0, hs_pos⟩, Finset.mem_univ _⟩
    let δ : ℝ := Finset.univ.inf' hne δf
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun k _ ↦ hδf_pos k
    have hδ_le : ∀ k : Fin s, δ ≤ δf k := fun k ↦ Finset.inf'_le δf (Finset.mem_univ k)
    refine ⟨δ, hδ_pos, fun k ↦ ⟨(hc_le k).trans (by linarith [hδ_le k]),
      (by linarith [hδ_le k] : bSw k + δ ≤ bSw k + δf k).trans (hd_ge k)⟩,
      iUnion_subset fun k ↦ (Icc_subset_Icc (by linarith [hδ_le k])
        (by linarith [hδ_le k])).trans (hsub k)⟩

/-- Constructive block-avoidance presentation of `uniqueCodingSet r a` under interior switch
intervals and finite-step endpoint escape into the switch interior. -/
theorem exists_blockAvoidSet_uniqueCodingSet_of_switch_endpoints
    (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1)
    {c d : ℝ} {s : ℕ} {aSw bSw : Fin s → ℝ}
    (hK : attractorSet r a = Set.Icc c d)
    (hSw : switchLocus r a = ⋃ k : Fin s, Set.Icc (aSw k) (bSw k))
    (haSw : ∀ k : Fin s, c < aSw k)
    (habSw : ∀ k : Fin s, aSw k < bSw k)
    (hbSw : ∀ k : Fin s, bSw k < d)
    (hLeft : ∀ k : Fin s, ∃ η : List (Fin m),
      invWordMap r a η (aSw k) ∈ ⋃ i : Fin s, Set.Ioo (aSw i) (bSw i))
    (hRight : ∀ k : Fin s, ∃ ω : List (Fin m),
      invWordMap r a ω (bSw k) ∈ ⋃ i : Fin s, Set.Ioo (aSw i) (bSw i)) :
    ∃ L ≥ 2,
      uniqueCodingSet r a = blockAvoidSet L (ifsForbiddenBlocks r a (switchLocus r a) L) := by
  obtain ⟨δ, hδ_pos, _, hH_sub⟩ :=
    exists_enlarged_switch_subset_diff_univoqueSet hr0 hr1 hK hSw haSw habSw hbSw hLeft hRight
  obtain ⟨L, hL2, hdiam⟩ := exists_length_ge_two_diam_wordMap_lt (a := a) hr0 hr1 hδ_pos
  refine ⟨L, hL2, uniqueCodingSet_eq_blockAvoidSet_of_disjoint hr0 hr1 fun w hw ↦ ?_⟩
  obtain ⟨y, hy_cyl, hy_sw⟩ := hw
  obtain ⟨k, hy_k⟩ := mem_iUnion.mp (hSw ▸ hy_sw)
  have hcomp_cyl : IsCompact
      (Dynamics.wordMap (Dynamics.affineSimIFS r a) (List.ofFn w) '' attractorSet r a) :=
    (isCompact_attractorSet hr0 hr1).image
      (Dynamics.continuous_wordMap
        (fun j ↦ (Dynamics.isContractingSimilarity_affineSimIFS hr0 hr1 j).continuous) _)
  refine Set.disjoint_left.mpr fun x hx_cyl hxU ↦ ?_
  have hdist : dist x y < δ :=
    (Metric.dist_le_diam_of_mem hcomp_cyl.isBounded hx_cyl hy_cyl).trans_lt
      (hdiam (List.ofFn w) (List.length_ofFn))
  rw [Real.dist_eq] at hdist
  obtain ⟨hxl, hxr⟩ := abs_lt.mp hdist
  have hx_enl : x ∈ ⋃ i : Fin s, Set.Icc (aSw i - δ) (bSw i + δ) :=
    mem_iUnion.mpr ⟨k, by linarith [hy_k.1], by linarith [hy_k.2]⟩
  exact (hH_sub hx_enl).2 hxU

/-- When the attractor is $[c, d]$, the switch locus consists of interior intervals $[a_k, b_k]
\subseteq (c, d)$, and every endpoint $a_k$ and $b_k$ maps under some finite inverse branch into
$\bigcup_i (a_i, b_i)$, the unique coding space `uniqueCodingSet r a` is a subshift of finite
type. -/
theorem isSFTSet_uniqueCodingSet_of_endpoint_escape
    (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1)
    {c d : ℝ} {s : ℕ} {aSw bSw : Fin s → ℝ}
    (hK : attractorSet r a = Set.Icc c d)
    (hSw : switchLocus r a = ⋃ k : Fin s, Set.Icc (aSw k) (bSw k))
    (haSw : ∀ k : Fin s, c < aSw k)
    (habSw : ∀ k : Fin s, aSw k < bSw k)
    (hbSw : ∀ k : Fin s, bSw k < d)
    (hLeft : ∀ k : Fin s, ∃ η : List (Fin m),
      invWordMap r a η (aSw k) ∈ ⋃ i : Fin s, Set.Ioo (aSw i) (bSw i))
    (hRight : ∀ k : Fin s, ∃ ω : List (Fin m),
      invWordMap r a ω (bSw k) ∈ ⋃ i : Fin s, Set.Ioo (aSw i) (bSw i)) :
    IsSFTSet (uniqueCodingSet r a) := by
  obtain ⟨L, _, heq⟩ :=
    exists_blockAvoidSet_uniqueCodingSet_of_switch_endpoints
      hr0 hr1 hK hSw haSw habSw hbSw hLeft hRight
  exact heq ▸ isSFTSet_blockAvoidSet L _

end ContractingSwitch

/-- Explicit switch locus for the two-branch $\beta$-IFS ($1 < \beta < 2$):
$\mathrm{switchLocus} = [1 / \beta, 1 / (\beta (\beta - 1))]$. -/
theorem switchLocus_exampleTwoBranch {β : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2) :
    switchLocus (exampleTwoBranchR β) (exampleTwoBranchA β) =
      Set.Icc (1 / β) (1 / (β * (β - 1))) := by
  rw [← firstLevelSet_inter_exampleTwoBranch hβ1 hβ2]
  ext x
  simp only [mem_switchLocus_iff, mem_inter_iff]
  constructor
  · rintro ⟨i, j, hij, hi, hj⟩
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact ⟨hi, hj⟩
    · exact ⟨hj, hi⟩
    · exact (hij rfl).elim
  · rintro ⟨h0, h1⟩
    exact ⟨0, 1, by decide, h0, h1⟩

/-- Concrete non-vacuity benchmark: for $\beta = 3 / 2$, the two-branch $\beta$-IFS satisfies all
hypotheses of `isSFTSet_uniqueCodingSet_of_endpoint_escape`, so its unique coding set is a
subshift of finite type. -/
theorem isSFTSet_uniqueCodingSet_exampleTwoBranch_three_halves :
    IsSFTSet (uniqueCodingSet (exampleTwoBranchR (3 / 2)) (exampleTwoBranchA (3 / 2))) := by
  have hβ1 : (1 : ℝ) < 3 / 2 := by norm_num
  have hβ2 : (3 / 2 : ℝ) < 2 := by norm_num
  have hr0 : ∀ j : Fin 2, 0 < exampleTwoBranchR (3 / 2) j := fun _ ↦ by norm_num
  have hr1 : ∀ j : Fin 2, exampleTwoBranchR (3 / 2) j < 1 := fun _ ↦ by norm_num
  have hK : attractorSet (exampleTwoBranchR (3 / 2)) (exampleTwoBranchA (3 / 2)) =
      Set.Icc 0 2 := by
    convert attractorSet_exampleTwoBranch hβ1 hβ2 using 2
    norm_num
  have hSw : switchLocus (exampleTwoBranchR (3 / 2)) (exampleTwoBranchA (3 / 2)) =
      ⋃ _ : Fin 1, Set.Icc (2 / 3 : ℝ) (4 / 3) := by
    rw [switchLocus_exampleTwoBranch hβ1 hβ2, iUnion_const]
    congr 1 <;> norm_num
  refine isSFTSet_uniqueCodingSet_of_endpoint_escape hr0 hr1 hK hSw
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    (fun _ ↦ ⟨[0], mem_iUnion.mpr ⟨0, ?_⟩⟩)
    (fun _ ↦ ⟨[1], mem_iUnion.mpr ⟨0, ?_⟩⟩)
  · rw [invWordMap_singleton, invBranch_exampleTwoBranch_zero]
    norm_num
  · rw [invWordMap_singleton, invBranch_exampleTwoBranch_one (by norm_num)]
    norm_num

end SwitchLocusAndMainTheorem

/-! ### Section 3: Universal Codings and Generic Switch-Interior Entry -/

section UniversalCodings

variable {m : ℕ}

/-- A symbolic coding $\omega : \mathbb{N} \to \mathrm{Fin}\,m$ is universal if every finite block
$w : \mathrm{Fin}\,k \to \mathrm{Fin}\,m$ appears at some shift offset in $\omega$. -/
def IsUniversalCoding (ω : ℕ → Fin m) : Prop :=
  ∀ (k : ℕ) (w : Fin k → Fin m), ∃ j : ℕ, ∀ i : Fin k, ω (j + i) = w i

/-- Definitional unfolding of `IsUniversalCoding`. -/
lemma isUniversalCoding_def (ω : ℕ → Fin m) :
    IsUniversalCoding ω = ∀ (k : ℕ) (w : Fin k → Fin m), ∃ j : ℕ, ∀ i : Fin k, ω (j + i) = w i :=
  rfl

/-- Equivalence characterization for `IsUniversalCoding`. -/
@[simp, grind =]
lemma isUniversalCoding_iff {ω : ℕ → Fin m} :
    IsUniversalCoding ω ↔
      ∀ (k : ℕ) (w : Fin k → Fin m), ∃ j : ℕ, ∀ i : Fin k, ω (j + i) = w i := Iff.rfl

/-- List-word characterization of `IsUniversalCoding`: every finite word $u \in
\mathrm{List}(\mathrm{Fin}\,m)$ occurs as a prefix of some shift iterate `seqShift^[j] ω`. -/
theorem isUniversalCoding_iff_forall_list {ω : ℕ → Fin m} :
    IsUniversalCoding ω ↔
      ∀ u : List (Fin m), ∃ j : ℕ, Dynamics.seqRestrict (Dynamics.seqShift^[j] ω) u.length = u := by
  constructor
  · intro huniv u
    obtain ⟨j, hj⟩ := huniv u.length (fun i : Fin u.length ↦ u[i.1])
    refine ⟨j, List.ext_getElem (Dynamics.length_seqRestrict _ _) fun n hn1 hn2 ↦ ?_⟩
    rw [Dynamics.seqRestrict_getElem hn2, Dynamics.seqShift_iterate, Nat.add_comm]
    exact hj ⟨n, hn2⟩
  · intro huniv k w
    obtain ⟨j, hj⟩ := huniv (List.ofFn w)
    refine ⟨j, fun i ↦ ?_⟩
    have hlen : i.1 < (List.ofFn w).length := by simp
    have hget := congrArg (fun l : List (Fin m) ↦ l[i.1]?) hj
    rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem hlen,
      Option.some.injEq, Dynamics.seqRestrict_getElem (by simp),
      Dynamics.seqShift_iterate, Nat.add_comm, List.getElem_ofFn] at hget
    exact hget

section LebesgueUniversal

variable [NeZero m] {r a : Fin m → ℝ}

private noncomputable def wordAvoidSet (r a : Fin m → ℝ) (w : List (Fin m)) : Set ℝ :=
  attractorSet r a \
    ⋃ u : List (Fin m),
      Dynamics.wordMap (Dynamics.affineSimIFS r a) (u ++ w) '' attractorSet r a

private lemma measurableSet_wordAvoidSet (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1)
    (w : List (Fin m)) :
    MeasurableSet (wordAvoidSet r a w) := by
  have hcomp : IsCompact (attractorSet r a) := isCompact_attractorSet hr0 hr1
  have hcont : ∀ j, Continuous (Dynamics.affineSimIFS r a j) :=
    fun j ↦ (Dynamics.isContractingSimilarity_affineSimIFS hr0 hr1 j).continuous
  refine hcomp.isClosed.measurableSet.diff (MeasurableSet.iUnion fun u ↦ ?_)
  exact (hcomp.image (Dynamics.continuous_wordMap hcont (u ++ w))).isClosed.measurableSet

private lemma diam_pos_of_volume_pos (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1)
    (hvol : MeasureTheory.volume (attractorSet r a) ≠ 0) :
    0 < Metric.diam (attractorSet r a) := by
  have hcomp : IsCompact (attractorSet r a) := isCompact_attractorSet hr0 hr1
  obtain ⟨x₀, hx₀⟩ := nonempty_attractorSet r a
  by_contra! hnonpos
  have hsub : attractorSet r a ⊆ {x₀} := fun x hx ↦
    mem_singleton_iff.mpr <| dist_le_zero.mp <|
      (Metric.dist_le_diam_of_mem hcomp.isBounded hx hx₀).trans hnonpos
  exact hvol (measure_mono_null hsub (measure_singleton x₀))

private lemma volume_wordAvoidSet_eq_zero (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1)
    (hvol : MeasureTheory.volume (attractorSet r a) ≠ 0) (w : List (Fin m)) :
    MeasureTheory.volume (wordAvoidSet r a w) = 0 := by
  let B : Set ℝ := wordAvoidSet r a w
  by_contra hB_ne
  have hB_meas : MeasurableSet B := measurableSet_wordAvoidSet hr0 hr1 w
  have hae_dens := Besicovitch.ae_tendsto_measure_inter_div MeasureTheory.volume B
  have hae_mem : ∀ᵐ x ∂MeasureTheory.volume.restrict B, x ∈ B := ae_restrict_mem hB_meas
  have hex : ∃ x ∈ B, Tendsto
      (fun δ ↦ MeasureTheory.volume (B ∩ Metric.closedBall x δ) /
        MeasureTheory.volume (Metric.closedBall x δ)) (𝓝[>] 0) (𝓝 1) := by
    have hae := hae_mem.and hae_dens
    by_contra! hall
    have hzero : (MeasureTheory.volume.restrict B) Set.univ = 0 := by
      have heq : {x : ℝ | ¬ (x ∈ B ∧ Tendsto
          (fun δ ↦ MeasureTheory.volume (B ∩ Metric.closedBall x δ) /
            MeasureTheory.volume (Metric.closedBall x δ)) (𝓝[>] 0) (𝓝 1))} = Set.univ :=
        eq_univ_of_forall fun x hx ↦ hall x hx.1 hx.2
      rw [← heq]
      exact ae_iff.mp hae
    exact hB_ne (by simpa [Measure.restrict_apply_univ] using hzero)
  obtain ⟨x, hxB, hdens⟩ := hex
  have hcomp : IsCompact (attractorSet r a) := isCompact_attractorSet hr0 hr1
  have hsim := Dynamics.isContractingSimilarity_affineSimIFS (t := a) hr0 hr1
  have hD_pos : 0 < Metric.diam (attractorSet r a) := diam_pos_of_volume_pos hr0 hr1 hvol
  obtain ⟨ω, hω⟩ := hxB.1
  let u : ℕ → List (Fin m) := fun n ↦ Dynamics.seqRestrict ω n
  let δ : ℕ → ℝ := fun n ↦ Dynamics.wordProd r (u n) * Metric.diam (attractorSet r a)
  have hδ_pos : ∀ n, 0 < δ n :=
    fun n ↦ mul_pos (Dynamics.wordProd_pos hr0 (u n)) hD_pos
  have hδ_tendsto : Tendsto δ atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hδ_pos⟩
    let ρ := Finset.univ.sup' Finset.univ_nonempty r
    have hρ0 : 0 ≤ ρ := (hr0 0).le.trans (Finset.le_sup' r (Finset.mem_univ 0))
    have htend0 : Tendsto (fun n : ℕ ↦ ρ ^ n * Metric.diam (attractorSet r a)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0
        (Dynamics.sup_r_lt_one hr1)).mul_const (Metric.diam (attractorSet r a))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend0
      (fun n ↦ (hδ_pos n).le) fun n ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ hD_pos.le
    simpa [u] using Dynamics.wordProd_le_pow_sup (fun i ↦ (hr0 i).le) (Dynamics.seqRestrict ω n)
  have hseq_dens : Tendsto
      (fun n ↦ MeasureTheory.volume (B ∩ Metric.closedBall x (δ n)) /
        MeasureTheory.volume (Metric.closedBall x (δ n))) atTop (𝓝 1) :=
    hdens.comp hδ_tendsto
  have hvol_lt_top : MeasureTheory.volume (attractorSet r a) < ⊤ := hcomp.measure_lt_top
  let vK : ℝ := (MeasureTheory.volume (attractorSet r a)).toReal
  have hvK_pos : 0 < vK := ENNReal.toReal_pos hvol hvol_lt_top.ne
  have hvK_eq : ENNReal.ofReal vK = MeasureTheory.volume (attractorSet r a) :=
    ENNReal.ofReal_toReal hvol_lt_top.ne
  let q : ℝ := Dynamics.wordProd r w * vK / (2 * Metric.diam (attractorSet r a))
  have hq_pos : 0 < q :=
    div_pos (mul_pos (Dynamics.wordProd_pos hr0 w) hvK_pos) (mul_pos zero_lt_two hD_pos)
  have hub : ∀ n : ℕ,
      MeasureTheory.volume (B ∩ Metric.closedBall x (δ n)) /
        MeasureTheory.volume (Metric.closedBall x (δ n)) ≤ ENNReal.ofReal (1 - q) := by
    intro n
    let J : Set ℝ :=
      Dynamics.wordMap (Dynamics.affineSimIFS r a) (u n ++ w) '' attractorSet r a
    have hJ_meas : MeasurableSet J :=
      (hcomp.image (Dynamics.continuous_wordMap
        (fun j ↦ (hsim j).continuous) _)).isClosed.measurableSet
    have hJ_sub : J ⊆ Metric.closedBall x (δ n) := by
      have hw_sub : Dynamics.wordMap (Dynamics.affineSimIFS r a) w '' attractorSet r a ⊆
          attractorSet r a :=
        Dynamics.ifsCell_subset_of_mapsTo (firstLevelSet_subset_attractorSet hr0 hr1) w
      rintro z ⟨y, hy, rfl⟩
      rw [Dynamics.wordMap_append, Function.comp_apply]
      have hy' : Dynamics.wordMap (Dynamics.affineSimIFS r a) w y ∈ attractorSet r a :=
        hw_sub ⟨y, hy, rfl⟩
      have hx_eq : x = Dynamics.wordMap (Dynamics.affineSimIFS r a) (u n)
          (simProj r a (Dynamics.seqShift^[n] ω)) := by
        rw [← hω, ← simProj_seqAppendWord hr0 hr1, Dynamics.seqAppendWord_seqRestrict_seqShift]
      rw [Metric.mem_closedBall, hx_eq, Dynamics.IsContractingSimilarity.dist_wordMap hsim]
      exact mul_le_mul_of_nonneg_left
        (Metric.dist_le_diam_of_mem hcomp.isBounded hy' (simProj_mem_attractorSet r a _))
        (Dynamics.wordProd_pos hr0 (u n)).le
    have hJ_disj : Disjoint (B ∩ Metric.closedBall x (δ n)) J := by
      refine Set.disjoint_left.mpr fun z hz hJz ↦ hz.1.2 ?_
      exact mem_iUnion.mpr ⟨u n, hJz⟩
    have hvol_ball : MeasureTheory.volume (Metric.closedBall x (δ n)) =
        ENNReal.ofReal (2 * δ n) := by
      rw [Real.closedBall_eq_Icc, Real.volume_Icc]
      ring_nf
    have hball_ne_zero : MeasureTheory.volume (Metric.closedBall x (δ n)) ≠ 0 := by
      rw [hvol_ball]
      exact (ENNReal.ofReal_pos.mpr (mul_pos zero_lt_two (hδ_pos n))).ne'
    have hball_ne_top : MeasureTheory.volume (Metric.closedBall x (δ n)) ≠ ⊤ := by
      rw [hvol_ball]
      exact ENNReal.ofReal_ne_top
    have hvol_J : MeasureTheory.volume J =
        ENNReal.ofReal q * MeasureTheory.volume (Metric.closedBall x (δ n)) := by
      rw [Dynamics.IsContractingSimilarity.volume_wordMap_image hsim, Dynamics.wordProd_append,
        ← hvK_eq, ← ENNReal.ofReal_mul (mul_nonneg (Dynamics.wordProd_nonneg (fun i ↦ (hr0 i).le) _)
          (Dynamics.wordProd_nonneg (fun i ↦ (hr0 i).le) _)),
        hvol_ball, ← ENNReal.ofReal_mul hq_pos.le]
      congr 1
      dsimp [q, δ]
      field_simp [hD_pos.ne']
    have hsum_le : MeasureTheory.volume (B ∩ Metric.closedBall x (δ n)) + MeasureTheory.volume J ≤
        MeasureTheory.volume (Metric.closedBall x (δ n)) := by
      rw [← measure_union hJ_disj hJ_meas]
      exact measure_mono (union_subset inter_subset_right hJ_sub)
    have hq_le_one : q ≤ 1 := by
      have hJ_le : MeasureTheory.volume J ≤ MeasureTheory.volume (Metric.closedBall x (δ n)) :=
        measure_mono hJ_sub
      rw [hvol_J, hvol_ball, ← ENNReal.ofReal_mul hq_pos.le] at hJ_le
      have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_pos zero_lt_two (hδ_pos n)).le).mp hJ_le
      nlinarith [hδ_pos n]
    have hsplit : ENNReal.ofReal (1 - q) * MeasureTheory.volume (Metric.closedBall x (δ n)) +
        MeasureTheory.volume J = MeasureTheory.volume (Metric.closedBall x (δ n)) := by
      rw [hvol_J, ← add_mul, ← ENNReal.ofReal_add (sub_nonneg.mpr hq_le_one) hq_pos.le,
        sub_add_cancel, ENNReal.ofReal_one, one_mul]
    rw [← hsplit] at hsum_le
    have hJ_ne_top : MeasureTheory.volume J ≠ ⊤ :=
      ((measure_mono hJ_sub).trans_lt hball_ne_top.lt_top).ne
    have hnum_le : MeasureTheory.volume (B ∩ Metric.closedBall x (δ n)) ≤
        ENNReal.ofReal (1 - q) * MeasureTheory.volume (Metric.closedBall x (δ n)) :=
      (ENNReal.add_le_add_iff_right hJ_ne_top).mp hsum_le
    calc MeasureTheory.volume (B ∩ Metric.closedBall x (δ n)) /
          MeasureTheory.volume (Metric.closedBall x (δ n))
        ≤ (ENNReal.ofReal (1 - q) * MeasureTheory.volume (Metric.closedBall x (δ n))) /
            MeasureTheory.volume (Metric.closedBall x (δ n)) :=
          ENNReal.div_le_div_right hnum_le _
      _ = ENNReal.ofReal (1 - q) :=
          ENNReal.mul_div_cancel_right hball_ne_zero hball_ne_top
  have hone_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 - q) := le_of_tendsto' hseq_dens hub
  have hlt_one : ENNReal.ofReal (1 - q) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith)
  exact hlt_one.not_ge hone_le

private lemma getElem_of_prefix {α : Type*} {l₁ l₂ : List α} (h : l₁ <+: l₂) {n : ℕ}
    (hn₁ : n < l₁.length) (hn₂ : n < l₂.length) :
    l₁[n]'hn₁ = l₂[n]'hn₂ := by
  obtain ⟨rest, rfl⟩ := h
  exact (List.getElem_append_left hn₁).symm

/-- For every one-dimensional contracting similarity IFS, Lebesgue almost every point in
`attractorSet r a` admits a universal symbolic coding. -/
theorem ae_exists_isUniversalCoding (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1) :
    ∀ᵐ x ∂MeasureTheory.volume,
      x ∈ attractorSet r a → ∃ ω : ℕ → Fin m, simProj r a ω = x ∧ IsUniversalCoding ω := by
  by_cases hvol : MeasureTheory.volume (attractorSet r a) = 0
  · rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hvol
    push Not at hx
    exact hx.1
  · let S := Dynamics.affineSimIFS r a
    have hsim := Dynamics.isContractingSimilarity_affineSimIFS (t := a) hr0 hr1
    let N₀ : Set ℝ := ⋃ w : List (Fin m), wordAvoidSet r a w
    have hN₀ : MeasureTheory.volume N₀ = 0 :=
      measure_iUnion_null (volume_wordAvoidSet_eq_zero hr0 hr1 hvol)
    let N : Set ℝ := ⋃ v : List (Fin m), Dynamics.wordMap S v '' N₀
    have hN : MeasureTheory.volume N = 0 := by
      refine measure_iUnion_null fun v ↦ ?_
      rw [Dynamics.IsContractingSimilarity.volume_wordMap_image hsim v N₀, hN₀, mul_zero]
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hN
    push Not at hx
    obtain ⟨hxK, hno⟩ := hx
    by_contra hxN
    have _ : Nonempty {w : List (Fin m) // w ≠ []} := ⟨⟨[0], List.cons_ne_nil _ _⟩⟩
    obtain ⟨enumW, henumW⟩ := exists_surjective_nat {w : List (Fin m) // w ≠ []}
    have hstep : ∀ (y : ↥(attractorSet r a \ N)) (t : ℕ),
        ∃ (u : List (Fin m)) (z : ↥(attractorSet r a \ N)),
          Dynamics.wordMap S (u ++ (enumW t).1) z.1 = y.1 := by
      intro ⟨y, hyK, hyN⟩ t
      have hy_not_bad : y ∉ wordAvoidSet r a (enumW t).1 := fun hbad ↦
        hyN (mem_iUnion.mpr ⟨[], ⟨y, mem_iUnion.mpr ⟨(enumW t).1, hbad⟩, rfl⟩⟩)
      have hy_mem_union : y ∈ ⋃ u : List (Fin m),
          Dynamics.wordMap S (u ++ (enumW t).1) '' attractorSet r a := by
        by_contra hnot
        exact hy_not_bad ⟨hyK, hnot⟩
      obtain ⟨u, z, hzK, hzy⟩ := mem_iUnion.mp hy_mem_union
      refine ⟨u, ⟨z, hzK, fun hzN ↦ ?_⟩, hzy⟩
      obtain ⟨v, z₀, hz₀, rfl⟩ := mem_iUnion.mp hzN
      refine hyN (mem_iUnion.mpr ⟨(u ++ (enumW t).1) ++ v, z₀, hz₀, ?_⟩)
      rwa [Dynamics.wordMap_append, Function.comp_apply]
    choose uf zf hzf using hstep
    let st : ℕ → ↥(attractorSet r a \ N) :=
      Nat.rec ⟨x, hxK, hxN⟩ fun t cur ↦ zf cur t
    let blk : ℕ → List (Fin m) := fun t ↦ uf (st t) t ++ (enumW t).1
    have hblk_pos : ∀ t : ℕ, 1 ≤ (blk t).length := fun t ↦ by
      have hne : (enumW t).1 ≠ [] := (enumW t).2
      have hpos : 1 ≤ (enumW t).1.length := Nat.succ_le_of_lt (List.length_pos_iff.mpr hne)
      rw [List.length_append]
      omega
    let pref : ℕ → List (Fin m) := Nat.rec [] fun t cur ↦ cur ++ blk t
    have hpref_len : ∀ t : ℕ, t ≤ (pref t).length := by
      intro t
      induction t with
      | zero => simp [pref]
      | succ t ih =>
        change t + 1 ≤ (pref t ++ blk t).length
        rw [List.length_append]
        have := hblk_pos t
        omega
    have hpref_prefix : ∀ {t₁ t₂ : ℕ}, t₁ ≤ t₂ → pref t₁ <+: pref t₂ := by
      intro t₁ t₂ hle
      induction hle with
      | refl => exact List.prefix_rfl
      | step _ ih => exact ih.trans (List.prefix_append _ _)
    have hpref_map : ∀ t : ℕ, Dynamics.wordMap S (pref t) (st t).1 = x := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        change Dynamics.wordMap S (pref t ++ blk t) (zf (st t) t).1 = x
        rw [Dynamics.wordMap_append, Function.comp_apply, hzf (st t) t, ih]
    let ω : ℕ → Fin m := fun n ↦
      (pref (n + 1))[n]'(Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (hpref_len (n + 1)))
    have hω_get : ∀ (t n : ℕ) (hn : n < (pref t).length), ω n = (pref t)[n]'hn := by
      intro t n hn
      rcases le_total (n + 1) t with hle | hle
      · exact getElem_of_prefix (hpref_prefix hle) _ hn
      · exact (getElem_of_prefix (hpref_prefix hle) hn _).symm
    have hseq_pref : ∀ t : ℕ, Dynamics.seqRestrict ω (pref t).length = pref t := fun t ↦
      List.ext_getElem (Dynamics.length_seqRestrict _ _) fun n hn1 hn2 ↦ by
        rw [Dynamics.seqRestrict_getElem hn2, hω_get t n hn2]
    have hproj_ω : simProj r a ω = x := by
      rw [simProj_eq_iff_forall_invWordMap_mem_nat hr0 hr1]
      intro n
      have hnp : Dynamics.seqRestrict ω n <+: pref n := by
        rw [← hseq_pref n]
        exact Dynamics.seqRestrict_prefix_of_le ω (hpref_len n)
      obtain ⟨rest, hrest⟩ := hnp
      have hx_eq : x =
          Dynamics.wordMap S (Dynamics.seqRestrict ω n) (Dynamics.wordMap S rest (st n).1) := by
        rw [← Function.comp_apply (f := Dynamics.wordMap S (Dynamics.seqRestrict ω n)),
          ← Dynamics.wordMap_append, hrest, hpref_map n]
      rw [hx_eq, invWordMap_wordMap (fun j ↦ (hr0 j).ne')]
      exact Dynamics.ifsCell_subset_of_mapsTo (firstLevelSet_subset_attractorSet hr0 hr1) rest
        ⟨(st n).1, (st n).2.1, rfl⟩
    have huniv_ω : IsUniversalCoding ω := by
      intro k w
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · exact ⟨0, fun i ↦ Fin.elim0 i⟩
      · have hne : List.ofFn w ≠ [] :=
          List.length_pos_iff.mp (by simpa using hk_pos)
        obtain ⟨t, ht⟩ := henumW ⟨List.ofFn w, hne⟩
        have ht_val : (enumW t).1 = List.ofFn w := congrArg Subtype.val ht
        let j : ℕ := (pref t).length + (uf (st t) t).length
        refine ⟨j, fun i ↦ ?_⟩
        have hlen_t1 : j + i.1 < (pref (t + 1)).length := by
          change (pref t).length + (uf (st t) t).length + i.1 <
            (pref t ++ (uf (st t) t ++ (enumW t).1)).length
          rw [List.length_append, List.length_append, ht_val, List.length_ofFn]
          omega
        rw [hω_get (t + 1) (j + i.1) hlen_t1]
        have hpref_succ : pref (t + 1) = (pref t ++ uf (st t) t) ++ List.ofFn w := by
          change pref t ++ (uf (st t) t ++ (enumW t).1) = _
          rw [ht_val, List.append_assoc]
        have hji : (pref t ++ uf (st t) t).length ≤ j + i.1 := by
          rw [List.length_append]
          exact Nat.le_add_right j i.1
        simp only [hpref_succ, List.getElem_append_right hji, List.length_append, j,
          Nat.add_sub_cancel_left, List.getElem_ofFn]
    exact hno ω hproj_ω huniv_ω

/-- For any contracting similarity IFS whose attractor is a nondegenerate closed interval $[c, d]$
($c < d$), the switch locus `switchLocus r a` is nonempty (and in particular $m \ge 2$). -/
theorem nonempty_switchLocus_of_attractorSet_eq_Icc (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1)
    {c d : ℝ} (hK : attractorSet r a = Set.Icc c d) (hcd : c < d) :
    (switchLocus r a).Nonempty := by
  by_contra h_empty
  rw [not_nonempty_iff_eq_empty] at h_empty
  have hcover : Set.Icc c d = ⋃ j : Fin m, firstLevelSet r a j :=
    hK.symm.trans (attractorSet_eq_iUnion_firstLevelSet hr0 hr1)
  have hm_ge_two : 2 ≤ m := by
    by_contra! hlt
    have hm1 : m = 1 := le_antisymm (Nat.lt_succ_iff.mp hlt) (Nat.pos_of_neZero m)
    subst hm1
    have h0_eq : Set.Icc c d = firstLevelSet r a 0 := by
      rw [hcover]
      ext x
      simp
    have hvol_eq : MeasureTheory.volume (Set.Icc c d) =
        MeasureTheory.volume (firstLevelSet r a 0) := congrArg MeasureTheory.volume h0_eq
    have hsim := Dynamics.isContractingSimilarity_affineSimIFS (t := a) hr0 hr1
    rw [firstLevelSet_def, hK] at hvol_eq
    change MeasureTheory.volume (Set.Icc c d) =
      MeasureTheory.volume (Dynamics.wordMap (Dynamics.affineSimIFS r a) [0] '' Set.Icc c d)
      at hvol_eq
    rw [Dynamics.IsContractingSimilarity.volume_wordMap_image hsim [0], Dynamics.wordProd_singleton,
      Real.volume_Icc, ← ENNReal.ofReal_mul (hr0 0).le] at hvol_eq
    have hreal := (ENNReal.ofReal_eq_ofReal_iff (sub_nonneg.mpr hcd.le)
      (mul_nonneg (hr0 0).le (sub_nonneg.mpr hcd.le))).mp hvol_eq
    nlinarith [hr1 0, hcd]
  let A : Set ℝ := firstLevelSet r a 0
  let B : Set ℝ := ⋃ (j : Fin m) (_ : j ≠ 0), firstLevelSet r a j
  have hA_closed : IsClosed A :=
    ((isCompact_attractorSet hr0 hr1).image (continuous_simMap r a 0)).isClosed
  have hB_closed : IsClosed B :=
    isClosed_iUnion_of_finite fun j ↦ isClosed_iUnion_of_finite fun _ ↦
      ((isCompact_attractorSet hr0 hr1).image (continuous_simMap r a j)).isClosed
  have hsub_AB : Set.Icc c d ⊆ A ∪ B := by
    intro x hx
    rw [hcover] at hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    by_cases hj0 : j = 0
    · subst hj0
      exact Or.inl hj
    · exact Or.inr (mem_iUnion₂.mpr ⟨j, hj0, hj⟩)
  have hA_ne : (Set.Icc c d ∩ A).Nonempty := by
    have hne : A.Nonempty := (nonempty_attractorSet r a).image _
    rwa [inter_eq_right.mpr (hK ▸ firstLevelSet_subset_attractorSet hr0 hr1 0)]
  have hB_ne : (Set.Icc c d ∩ B).Nonempty := by
    let j₁ : Fin m := ⟨1, hm_ge_two⟩
    have hj₁_ne : j₁ ≠ 0 := by intro h; exact absurd (congrArg Fin.val h) (by norm_num [j₁])
    obtain ⟨x, hx⟩ := (nonempty_attractorSet r a).image (simMap r a j₁)
    exact ⟨x, hK ▸ firstLevelSet_subset_attractorSet hr0 hr1 j₁ hx,
      mem_iUnion₂.mpr ⟨j₁, hj₁_ne, hx⟩⟩
  obtain ⟨z, _, hzA, hzB⟩ :=
    isPreconnected_closed_iff.mp isPreconnected_Icc A B hA_closed hB_closed hsub_AB hA_ne hB_ne
  obtain ⟨j, hj0, hzj⟩ := mem_iUnion₂.mp hzB
  have hz_sw : z ∈ switchLocus r a := mem_switchLocus_iff.mpr ⟨0, j, hj0.symm, hzA, hzj⟩
  rw [h_empty] at hz_sw
  exact hz_sw

/-- When `attractorSet r a = [c, d]` ($c < d$) and `switchLocus r a` is a union of nontrivial
closed intervals $[a_k, b_k]$ ($a_k < b_k$), Lebesgue almost every point of `attractorSet r a`
is mapped by some finite inverse branch into the interior of some switch interval $[a_k, b_k]$. -/
theorem ae_exists_invWordMap_mem_interior_switch
    (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1)
    {c d : ℝ} {s : ℕ} {aSw bSw : Fin s → ℝ}
    (hK : attractorSet r a = Set.Icc c d) (hcd : c < d)
    (hSw : switchLocus r a = ⋃ k : Fin s, Set.Icc (aSw k) (bSw k))
    (habSw : ∀ k : Fin s, aSw k < bSw k) :
    ∀ᵐ x ∂MeasureTheory.volume, x ∈ attractorSet r a →
      ∃ (w : List (Fin m)) (k : Fin s),
        invWordMap r a w x ∈ interior (Set.Icc (aSw k) (bSw k)) := by
  obtain ⟨y₀, hy₀⟩ := nonempty_switchLocus_of_attractorSet_eq_Icc hr0 hr1 hK hcd
  rw [hSw] at hy₀
  obtain ⟨k₀, _⟩ := mem_iUnion.mp hy₀
  have hk₀_lt : aSw k₀ < bSw k₀ := habSw k₀
  let z : ℝ := (aSw k₀ + bSw k₀) / 2
  have hz_sw : z ∈ switchLocus r a :=
    hSw ▸ mem_iUnion.mpr ⟨k₀, by dsimp [z]; linarith, by dsimp [z]; linarith⟩
  obtain ⟨τ, hτ⟩ := switchLocus_subset_attractorSet hr0 hr1 hz_sw
  let rad : ℝ := (bSw k₀ - aSw k₀) / 2
  have hrad_pos : 0 < rad := half_pos (sub_pos.mpr hk₀_lt)
  obtain ⟨L, _, hdiam⟩ := exists_length_ge_two_diam_wordMap_lt (a := a) hr0 hr1 hrad_pos
  let u : List (Fin m) := Dynamics.seqRestrict τ L
  have hcomp_u : IsCompact
      (Dynamics.wordMap (Dynamics.affineSimIFS r a) u '' attractorSet r a) :=
    (isCompact_attractorSet hr0 hr1).image
      (Dynamics.continuous_wordMap
        (fun j ↦ (Dynamics.isContractingSimilarity_affineSimIFS hr0 hr1 j).continuous) u)
  have hz_mem_u : z ∈ Dynamics.wordMap (Dynamics.affineSimIFS r a) u '' attractorSet r a := by
    refine ⟨simProj r a (Dynamics.seqShift^[L] τ), simProj_mem_attractorSet r a _, ?_⟩
    rw [← simProj_seqAppendWord hr0 hr1, Dynamics.seqAppendWord_seqRestrict_seqShift, hτ]
  have hu_sub_int : Dynamics.wordMap (Dynamics.affineSimIFS r a) u '' attractorSet r a ⊆
      interior (Set.Icc (aSw k₀) (bSw k₀)) := by
    rw [interior_Icc]
    intro y hy
    have hdist : dist y z < rad :=
      (Metric.dist_le_diam_of_mem hcomp_u.isBounded hy hz_mem_u).trans_lt
        (hdiam u (Dynamics.length_seqRestrict τ L))
    rw [Real.dist_eq] at hdist
    obtain ⟨hl, hr_lt⟩ := abs_lt.mp hdist
    exact ⟨by dsimp [z, rad] at hl; linarith, by dsimp [z, rad] at hr_lt; linarith⟩
  filter_upwards [ae_exists_isUniversalCoding hr0 hr1] with x hx hxK
  obtain ⟨ω, rfl, huniv⟩ := hx hxK
  obtain ⟨j, hj⟩ := isUniversalCoding_iff_forall_list.mp huniv u
  refine ⟨Dynamics.seqRestrict ω j, k₀, ?_⟩
  rw [invWordMap_seqRestrict_eq_simProj_seqShift hr0 hr1]
  refine hu_sub_int ⟨simProj r a (Dynamics.seqShift^[u.length] (Dynamics.seqShift^[j] ω)),
    simProj_mem_attractorSet r a _, ?_⟩
  conv_rhs =>
    rw [← Dynamics.seqAppendWord_seqRestrict_seqShift (Dynamics.seqShift^[j] ω) u.length]
  rw [hj, simProj_seqAppendWord hr0 hr1]

/-- Open-interval reformulation of `ae_exists_invWordMap_mem_interior_switch`: under the same
hypotheses, Lebesgue almost every point of `attractorSet r a` maps under some finite inverse
branch into `Set.Ioo (aSw k) (bSw k)` for some $k \in \mathrm{Fin}\,s$. -/
theorem ae_exists_invWordMap_mem_Ioo_switch
    (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1)
    {c d : ℝ} {s : ℕ} {aSw bSw : Fin s → ℝ}
    (hK : attractorSet r a = Set.Icc c d) (hcd : c < d)
    (hSw : switchLocus r a = ⋃ k : Fin s, Set.Icc (aSw k) (bSw k))
    (habSw : ∀ k : Fin s, aSw k < bSw k) :
    ∀ᵐ x ∂MeasureTheory.volume, x ∈ attractorSet r a →
      ∃ (w : List (Fin m)) (k : Fin s),
        invWordMap r a w x ∈ Set.Ioo (aSw k) (bSw k) := by
  filter_upwards [ae_exists_invWordMap_mem_interior_switch hr0 hr1 hK hcd hSw habSw] with x hx hxK
  obtain ⟨w, k, hmem⟩ := hx hxK
  rw [interior_Icc] at hmem
  exact ⟨w, k, hmem⟩

end LebesgueUniversal

end UniversalCodings

/-! ### Section 4: Closedness Characterization of SFT Unique Codings -/

section ClosedSetEquivalence

variable {m : ℕ} [NeZero m] {r a : Fin m → ℝ}

/-- If `uniqueCodingSet r a` is a subshift of finite type, then `univoqueSet r a` is closed in
$\mathbb{R}$. -/
theorem isClosed_univoqueSet_of_isSFTSet (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1)
    (hSFT : IsSFTSet (uniqueCodingSet r a)) :
    IsClosed (univoqueSet r a) := by
  rw [← image_simProj_uniqueCodingSet]
  exact (hSFT.isClosed.isCompact.image (continuous_simProj hr0 hr1)).isClosed

/-- If `univoqueSet r a` is closed in $\mathbb{R}$, then `uniqueCodingSet r a` admits an explicit
block-avoidance presentation `blockAvoidSet L (ifsForbiddenBlocks r a (switchLocus r a) L)` for
some $L \ge 2$. -/
theorem exists_blockAvoidSet_uniqueCodingSet_of_isClosed_univoqueSet
    (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1) (hcl : IsClosed (univoqueSet r a)) :
    ∃ L ≥ 2,
      uniqueCodingSet r a = blockAvoidSet L (ifsForbiddenBlocks r a (switchLocus r a) L) := by
  rcases eq_empty_or_nonempty (univoqueSet r a) with hU_emp | hU_ne
  · refine ⟨2, le_rfl, uniqueCodingSet_eq_blockAvoidSet_of_disjoint hr0 hr1 fun w _ ↦ ?_⟩
    rw [hU_emp]
    exact disjoint_empty _
  · rcases eq_empty_or_nonempty (switchLocus r a) with hSw_emp | hSw_ne
    · refine ⟨2, le_rfl, uniqueCodingSet_eq_blockAvoidSet_of_disjoint hr0 hr1 fun w hw ↦ ?_⟩
      rw [mem_ifsForbiddenBlocks_iff, hSw_emp, inter_empty] at hw
      exact (not_nonempty_empty hw).elim
    · have hcompU : IsCompact (univoqueSet r a) :=
        (isCompact_attractorSet hr0 hr1).of_isClosed_subset hcl
          (univoqueSet_subset_attractorSet r a)
      have hcompSw : IsCompact (switchLocus r a) := isCompact_switchLocus hr0 hr1
      have hprod_comp : IsCompact (switchLocus r a ×ˢ univoqueSet r a) := hcompSw.prod hcompU
      have hprod_ne : (switchLocus r a ×ˢ univoqueSet r a).Nonempty := hSw_ne.prod hU_ne
      obtain ⟨⟨y₀, x₀⟩, ⟨hy₀, hx₀⟩, hmin⟩ :=
        hprod_comp.exists_isMinOn hprod_ne continuous_dist.continuousOn
      have hne₀ : y₀ ≠ x₀ := fun heq ↦
        (disjoint_switchLocus_univoqueSet hr0 hr1).le_bot ⟨hy₀, heq ▸ hx₀⟩
      let δ : ℝ := dist y₀ x₀
      have hδ_pos : 0 < δ := dist_pos.mpr hne₀
      obtain ⟨L, hL2, hdiam⟩ := exists_length_ge_two_diam_wordMap_lt (a := a) hr0 hr1 hδ_pos
      refine ⟨L, hL2, uniqueCodingSet_eq_blockAvoidSet_of_disjoint hr0 hr1 fun w hw ↦ ?_⟩
      obtain ⟨y, hy_cyl, hy_sw⟩ := hw
      have hcomp_cyl : IsCompact
          (Dynamics.wordMap (Dynamics.affineSimIFS r a) (List.ofFn w) '' attractorSet r a) :=
        (isCompact_attractorSet hr0 hr1).image
          (Dynamics.continuous_wordMap
            (fun j ↦ (Dynamics.isContractingSimilarity_affineSimIFS hr0 hr1 j).continuous) _)
      refine Set.disjoint_left.mpr fun x hx_cyl hxU ↦ ?_
      have hge : δ ≤ dist y x := isMinOn_iff.mp hmin (y, x) ⟨hy_sw, hxU⟩
      have hlt : dist y x < δ :=
        (Metric.dist_le_diam_of_mem hcomp_cyl.isBounded hy_cyl hx_cyl).trans_lt
          (hdiam (List.ofFn w) List.length_ofFn)
      exact hlt.not_ge hge

/-- For any contracting similarity IFS on $\mathbb{R}$, the univoque set `univoqueSet r a` is
closed if and only if the unique coding space `uniqueCodingSet r a` is a subshift of finite
type. -/
theorem isClosed_univoqueSet_iff_isSFTSet (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1) :
    IsClosed (univoqueSet r a) ↔ IsSFTSet (uniqueCodingSet r a) := by
  refine ⟨fun hcl ↦ ?_, isClosed_univoqueSet_of_isSFTSet hr0 hr1⟩
  obtain ⟨L, _, heq⟩ := exists_blockAvoidSet_uniqueCodingSet_of_isClosed_univoqueSet hr0 hr1 hcl
  exact heq ▸ isSFTSet_blockAvoidSet L _

/-- Concrete consequence on the two-branch $\beta = 3 / 2$ system: its univoque set is closed in
$\mathbb{R}$. -/
theorem isClosed_univoqueSet_exampleTwoBranch_three_halves :
    IsClosed (univoqueSet (exampleTwoBranchR (3 / 2)) (exampleTwoBranchA (3 / 2))) :=
  (isClosed_univoqueSet_iff_isSFTSet (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)).mpr
    isSFTSet_uniqueCodingSet_exampleTwoBranch_three_halves

end ClosedSetEquivalence

end Papers.arxiv_1406_3263
