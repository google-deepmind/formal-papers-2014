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

public import Papers.arxiv_1406_3263.GraphDirectedDimension
import PaperLib.LinearAlgebra.Matrix.JointSpectralRadius
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# General Directed Graphs, Strongly Connected Components, and Concrete Witnesses

This module extends the strongly connected Mauldin–Williams dimension theory from
`Papers.arxiv_1406_3263.GraphDirectedDimension` to general directed graphs $(V, E)$ without sink
vertices: it decomposes $(V, E)$ into its strongly connected components $SC(G)$, proves the general
maximum-dimension formula $\dim_H(K^*) = \max_{C \in SC(G)} t_C$, deduces the homogeneous
contraction-ratio specialization $\dim_H(K^*) = \log \lambda / \log \beta$, and constructs a
concrete 3-vertex non-strongly-connected graph-directed construction in $\mathbb{R}$ with exact
Hausdorff dimension $\log 2 / \log 3$, all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1406_3263.gdSCCSet`, `Papers.arxiv_1406_3263.gdSCCFinset`,
  `Papers.arxiv_1406_3263.gdInducedEdges`, `Papers.arxiv_1406_3263.gdComponentDim`:
  strongly connected components $SC(G)$, induced subgraph edges $E|_C$, and component dimensions
  $t_C$ solving $\Phi_C(t_C) = 1$.
- `Papers.arxiv_1406_3263.dimH_gdAttractor_eq_sup_scc`,
  `Papers.arxiv_1406_3263.dimH_gdAttractor_eq_finsetSup_scc`:
  general graph-directed Hausdorff dimension formula $\dim_H(K^*) = \max_{C \in SC(G)} t_C$.
- `Papers.arxiv_1406_3263.gdZeroOneAdjMatrix`,
  `Papers.arxiv_1406_3263.dimH_gdAttractor_homogeneous`:
  homogeneous contraction-ratio specialization $\dim_H(K^*) = \log \lambda / \log \beta$ when
  $r_{u,v} = 1 / \beta$ for all $(u, v) \in E$.
- `Papers.arxiv_1406_3263.finThreeExampleJ`, `Papers.arxiv_1406_3263.finThreeExampleEdges`,
  `Papers.arxiv_1406_3263.isGraphDirectedConstruction_finThreeExample`,
  `Papers.arxiv_1406_3263.not_isStronglyConnectedGraph_finThreeExample`,
  `Papers.arxiv_1406_3263.dimH_gdAttractor_finThreeExample`:
  concrete 3-vertex non-strongly-connected witness in $\mathbb{R}$ with exact Hausdorff dimension
  $\log 2 / \log 3$.

## Source correspondence

Corresponds to Simon Baker, Karma Dajani, and Kan Jiang, *On univoque points for self-similar
sets*, `arXiv:1406.3263v2` (Section 5.1, Theorem 5.3 `\label{NSC}`, lines 464–471; Section 5.2,
lines 559–560):
- Strongly connected component decomposition and maximum-dimension formula: `gdSCCSet`,
  `gdSCCFinset`, `gdComponentDim`, `dimH_gdAttractor_eq_sup_scc`,
  `dimH_gdAttractor_eq_finsetSup_scc`.
- Homogeneous contraction-ratio specialization: `gdZeroOneAdjMatrix`,
  `dimH_gdAttractor_homogeneous`.
- Concrete non-strongly-connected witness: `finThreeExampleJ`, `finThreeExampleEdges`,
  `isGraphDirectedConstruction_finThreeExample`, `not_isStronglyConnectedGraph_finThreeExample`,
  `dimH_gdAttractor_finThreeExample`.
-/

@[expose] public section

noncomputable section

open scoped Matrix NNReal ENNReal Topology
open Filter MeasureTheory

namespace Papers.arxiv_1406_3263

/-! ### 1. Strongly connected components $SC(G)$ and component dimensions -/

section StronglyConnectedComponents

variable {V : Type*}

/-- Induced directed edge set $E|_C$ on a subset of vertices $C \subseteq V$. -/
def gdInducedEdges (E : Set (V × V)) (C : Set V) : Set (C × C) :=
  {p : C × C | (p.1.1, p.2.1) ∈ E}

theorem gdInducedEdges_def (E : Set (V × V)) (C : Set V) :
    gdInducedEdges E C = {p : C × C | (p.1.1, p.2.1) ∈ E} := rfl

@[simp, grind =]
theorem mem_gdInducedEdges_iff (E : Set (V × V)) (C : Set V) (u v : C) :
    (u, v) ∈ gdInducedEdges E C ↔ (u.1, v.1) ∈ E := Iff.rfl

/-- Restricted vertex intervals $J|_C$ on $C \subseteq V$. -/
def gdInducedBase (J : V → Set ℝ) (C : Set V) (u : C) : Set ℝ :=
  J u.1

/-- Restricted edge ratios or translations $r|_C$ on $C \subseteq V$. -/
def gdInducedParam (r : V → V → ℝ) (C : Set V) (u v : C) : ℝ :=
  r u.1 v.1

@[simp, grind =]
theorem gdInducedBase_apply (J : V → Set ℝ) (C : Set V) (u : C) :
    gdInducedBase J C u = J u.1 := rfl

@[simp, grind =]
theorem gdInducedParam_apply (r : V → V → ℝ) (C : Set V) (u v : C) :
    gdInducedParam r C u v = r u.1 v.1 := rfl

/-- Mutual positive-length reachability in $E$. -/
def GDCommunicates (E : Set (V × V)) (u v : V) : Prop :=
  HasDirectedWalkPos E u v ∧ HasDirectedWalkPos E v u

theorem gdCommunicates_def (E : Set (V × V)) (u v : V) :
    GDCommunicates E u v ↔ HasDirectedWalkPos E u v ∧ HasDirectedWalkPos E v u := Iff.rfl

/-- The family $SC(G)$ of strongly connected components of $(V, E)$ with at least one internal
directed walk (equivalently, communicating classes of the 0–1 adjacency matrix). -/
def gdSCCSet (E : Set (V × V)) : Set (Set V) :=
  {C : Set V | C.Nonempty ∧
    (∀ u ∈ C, ∀ v ∈ C, GDCommunicates E u v) ∧
    (∀ u ∈ C, ∀ w : V, w ∉ C → ¬ GDCommunicates E u w)}

theorem gdSCCSet_def (E : Set (V × V)) :
    gdSCCSet E =
      {C : Set V | C.Nonempty ∧
        (∀ u ∈ C, ∀ v ∈ C, GDCommunicates E u v) ∧
        (∀ u ∈ C, ∀ w : V, w ∉ C → ¬ GDCommunicates E u w)} := rfl

@[simp, grind =]
theorem mem_gdSCCSet_iff (E : Set (V × V)) (C : Set V) :
    C ∈ gdSCCSet E ↔
      C.Nonempty ∧
        (∀ u ∈ C, ∀ v ∈ C, GDCommunicates E u v) ∧
        (∀ u ∈ C, ∀ w : V, w ∉ C → ¬ GDCommunicates E u w) := Iff.rfl

/-- The 0–1 adjacency matrix $A_G$ of $(V, E)$, having entry $1$ if $(u, v) \in E$ and $0$
otherwise. Notice $A_G = A^{(0)}$. -/
def gdZeroOneAdjMatrix (E : Set (V × V)) : Matrix V V ℝ :=
  Matrix.of fun u v ↦ @ite ℝ ((u, v) ∈ E) (Classical.propDecidable _) 1 0

theorem gdZeroOneAdjMatrix_def (E : Set (V × V)) :
    gdZeroOneAdjMatrix E =
      Matrix.of fun u v ↦ @ite ℝ ((u, v) ∈ E) (Classical.propDecidable _) 1 0 := rfl

theorem gdZeroOneAdjMatrix_eq_gdWeightMatrix_zero (E : Set (V × V)) (r : V → V → ℝ) :
    gdZeroOneAdjMatrix E = gdWeightMatrix E r 0 := by
  ext u v
  by_cases h : (u, v) ∈ E
  · simp [gdZeroOneAdjMatrix, h]
  · simp [gdZeroOneAdjMatrix, h]

theorem hasDirectedWalkPos_trans {E : Set (V × V)} {u v w : V}
    (h1 : HasDirectedWalkPos E u v) (h2 : HasDirectedWalkPos E v w) :
    HasDirectedWalkPos E u w := by
  obtain ⟨k₁, γ₁, hk₁, h0₁, hk₁_eq, hp₁⟩ := h1
  obtain ⟨k₂, γ₂, hk₂, h0₂, hk₂_eq, hp₂⟩ := h2
  let γ : ℕ → V := fun n ↦ if n ≤ k₁ then γ₁ n else γ₂ (n - k₁)
  refine ⟨k₁ + k₂, γ, by omega, by simp [γ, h0₁], ?_, fun i hi ↦ ?_⟩
  · have hnot : ¬ (k₁ + k₂ ≤ k₁) := by omega
    simp [γ, hnot, hk₂_eq]
  · by_cases hi₁ : i < k₁
    · have hle1 : i ≤ k₁ := hi₁.le
      have hle2 : i + 1 ≤ k₁ := hi₁
      simp [γ, hle1, hle2, hp₁ i hi₁]
    · by_cases heq : i = k₁
      · subst heq
        have hnot : ¬ (i + 1 ≤ i) := by omega
        have hsub : i + 1 - i = 1 := by omega
        simp only [γ, le_rfl, ↓reduceIte, hnot, hsub, hk₁_eq]
        rw [← h0₂]
        exact hp₂ 0 hk₂
      · have hgt1 : ¬ (i ≤ k₁) := by omega
        have hgt2 : ¬ (i + 1 ≤ k₁) := by omega
        have hsub : i + 1 - k₁ = (i - k₁) + 1 := by omega
        simp only [γ, hgt1, hgt2, ↓reduceIte, hsub]
        exact hp₂ (i - k₁) (by omega)

theorem mem_gdSCCSet_iff_isCommunicatingClass [Fintype V] [DecidableEq V] {E : Set (V × V)}
    {r : V → V → ℝ} (hr : ∀ u v : V, (u, v) ∈ E → 0 < r u v) (t : ℝ) (C : Set V) :
    C ∈ gdSCCSet E ↔ Matrix.IsCommunicatingClass (gdWeightMatrix E r t) C := by
  have hcomm : ∀ u v : V,
      GDCommunicates E u v ↔ Matrix.Communicates (gdWeightMatrix E r t) u v := fun u v ↦ by
    simp only [gdCommunicates_def, Matrix.communicates_def, hasAccess_gdWeightMatrix_iff hr t]
  simp only [mem_gdSCCSet_iff, Matrix.isCommunicatingClass_def, hcomm]

/-- Finite set of strongly connected components $SC(G)$ on a `[Fintype V]`. -/
def gdSCCFinset [Fintype V] (E : Set (V × V)) : Finset (Set V) :=
  @Set.toFinset (Set V) (gdSCCSet E) (Fintype.ofFinite _)

theorem mem_gdSCCFinset_iff [Fintype V] (E : Set (V × V)) (C : Set V) :
    C ∈ gdSCCFinset E ↔ C ∈ gdSCCSet E := by
  simp [gdSCCFinset]

/-- Every strongly connected component $C \in SC(G)$ induces a strongly connected graph
$(C, E|_C)$ with no sink vertices. -/
theorem isStronglyConnectedGraph_gdInducedEdges {E : Set (V × V)} {C : Set V}
    (hC : C ∈ gdSCCSet E) : IsStronglyConnectedGraph (gdInducedEdges E C) := by
  intro u v
  obtain ⟨k, γ, hk, h0, hlast, hpath⟩ := (hC.2.1 u.1 u.2 v.1 v.2).1
  have hmem_C : ∀ i ≤ k, γ i ∈ C := fun i hi ↦ by
    rcases eq_or_lt_of_le (Nat.zero_le i) with hi0 | hi_pos
    · rw [← hi0, h0]; exact u.2
    · rcases eq_or_lt_of_le hi with rfl | hi_lt
      · rw [hlast]; exact v.2
      · have hu_to_i : HasDirectedWalkPos E u.1 (γ i) :=
          ⟨i, γ, hi_pos, h0, rfl, fun j hj ↦ hpath j (hj.trans hi_lt)⟩
        have hi_to_v : HasDirectedWalkPos E (γ i) v.1 :=
          ⟨k - i, fun n ↦ γ (n + i), by omega, by simp,
            by simp [show k - i + i = k by omega, hlast],
            fun j hj ↦ by
              change (γ (j + i), γ (j + 1 + i)) ∈ E
              rw [show j + 1 + i = (j + i) + 1 by omega]
              exact hpath (j + i) (by omega)⟩
        have hi_to_u : HasDirectedWalkPos E (γ i) u.1 :=
          hasDirectedWalkPos_trans hi_to_v (hC.2.1 u.1 u.2 v.1 v.2).2
        by_contra hnot
        exact hC.2.2 u.1 u.2 (γ i) hnot ⟨hu_to_i, hi_to_u⟩
  let γ_C : ℕ → C := fun n ↦
    if hn : n ≤ k then ⟨γ n, hmem_C n hn⟩ else v
  refine ⟨k, γ_C, hk, ?_, ?_, fun i hi ↦ ?_⟩
  · ext; simp [γ_C, h0]
  · ext; simp [γ_C, hlast]
  · rw [mem_gdInducedEdges_iff]
    have h1 : (γ_C i).1 = γ i := by
      dsimp only [γ_C]
      split_ifs with h
      · rfl
      · exact absurd hi.le h
    have h2 : (γ_C (i + 1)).1 = γ (i + 1) := by
      dsimp only [γ_C]
      split_ifs with h
      · rfl
      · exact absurd (Nat.succ_le_of_lt hi) h
    rw [h1, h2]
    exact hpath i hi

/-- Restricting a graph-directed construction $(J, E, r, a)$ to any strongly connected component
$C \in SC(G)$ yields a genuine graph-directed construction on $C$. -/
theorem isGraphDirectedConstruction_gdInduced {J : V → Set ℝ} {E : Set (V × V)}
    {r a : V → V → ℝ} (hgd : IsGraphDirectedConstruction J E r a) {C : Set V}
    (hC : C ∈ gdSCCSet E) :
    IsGraphDirectedConstruction (gdInducedBase J C) (gdInducedEdges E C)
      (gdInducedParam r C) (gdInducedParam a C) := by
  have hsc := isStronglyConnectedGraph_gdInducedEdges hC
  refine ⟨fun u ↦ hgd.1 u.1,
    fun u v huv ↦ hgd.2.1 (fun heq ↦ huv (Subtype.ext heq)),
    fun u ↦ ?_,
    fun u v huv ↦ hgd.2.2.2.1 u.1 v.1 huv,
    fun u v huv ↦ hgd.2.2.2.2.1 u.1 v.1 huv,
    fun u v₁ v₂ hne ↦ ?_⟩
  · obtain ⟨k, γ, hk, h0, _, hpath⟩ := hsc u u
    exact ⟨γ 1, by rw [← h0]; exact hpath 0 hk⟩
  · exact @hgd.2.2.2.2.2 u.1 ⟨v₁.1.1, v₁.2⟩ ⟨v₂.1.1, v₂.2⟩
      (fun h ↦ hne (Subtype.ext (Subtype.ext (Subtype.mk.inj h))))

/-- Every finite directed graph $(V, E)$ on `[Nonempty V]` without sink vertices has at least one
strongly connected component ($SC(G) \neq \emptyset$). -/
theorem gdSCCFinset_nonempty [Fintype V] [Nonempty V] {E : Set (V × V)}
    (h_out : ∀ u : V, ∃ v : V, (u, v) ∈ E) :
    (gdSCCFinset E).Nonempty := by
  classical
  let r₁ : V → V → ℝ := fun _ _ ↦ (1 : ℝ) / 2
  have hr₁ : ∀ u v : V, (u, v) ∈ E → 0 < r₁ u v := fun _ _ _ ↦ by norm_num [r₁]
  let A₀ := gdWeightMatrix E r₁ 0
  have hA₀_nn : ∀ u v : V, 0 ≤ A₀ u v := gdWeightMatrix_nonneg (fun u v h ↦ (hr₁ u v h).le) 0
  choose next hnext using h_out
  obtain ⟨u₀⟩ := ‹Nonempty V›
  let f : Fin (Fintype.card V + 1) → V := fun i ↦ next^[i.1] u₀
  obtain ⟨i, j, hij_ne, hij_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  wlog hij_lt : i.1 < j.1 generalizing i j
  · exact this j i hij_ne.symm hij_eq.symm
      (lt_of_le_of_ne (not_lt.mp hij_lt) (fun h ↦ hij_ne (Fin.ext h.symm)))
  let x := next^[i.1] u₀
  have hself : HasDirectedWalkPos E x x := by
    refine ⟨j.1 - i.1, fun n ↦ next^[n + i.1] u₀, by omega, by simp [x], ?_, fun m _ ↦ ?_⟩
    · dsimp only
      rw [show j.1 - i.1 + i.1 = j.1 by omega]
      exact hij_eq.symm
    · change (next^[m + i.1] u₀, next^[(m + 1) + i.1] u₀) ∈ E
      rw [show (m + 1) + i.1 = (m + i.1) + 1 by omega, Function.iterate_succ_apply']
      exact hnext _
  have hx_acc : Matrix.HasAccess A₀ x x := (hasAccess_gdWeightMatrix_iff hr₁ 0 x x).mpr hself
  have hcomm_C : Matrix.IsCommunicatingClass A₀ (Matrix.communicatingClass A₀ x) :=
    Matrix.isCommunicatingClass_communicatingClass hA₀_nn hx_acc
  exact ⟨Matrix.communicatingClass A₀ x,
    (mem_gdSCCFinset_iff E _).mpr ((mem_gdSCCSet_iff_isCommunicatingClass hr₁ 0 _).mpr hcomm_C)⟩

/-- The unique nonnegative root $t_C \ge 0$ of $\Phi_C(t_C) = 1$ on a strongly connected component
$C \in SC(G)$ (returning $0$ outside $SC(G)$). -/
def gdComponentDim [Fintype V] (E : Set (V × V)) (r : V → V → ℝ)
    (C : Set V) : ℝ :=
  @dite ℝ (C ∈ gdSCCSet E ∧ (∀ u v : V, (u, v) ∈ E → 0 < r u v ∧ r u v < 1))
    (Classical.propDecidable _)
    (fun hC ↦
      let _ : Fintype C := Fintype.ofFinite C
      let _ : Nonempty C := hC.1.1.to_subtype
      (existsUnique_gdPhi_eq_one_of_ratios (V := C) (E := gdInducedEdges E C)
        (r := gdInducedParam r C)
        (fun u ↦ by
          obtain ⟨k, γ, hk, h0, _, hpath⟩ := isStronglyConnectedGraph_gdInducedEdges hC.1 u u
          exact ⟨γ 1, by rw [← h0]; exact hpath 0 hk⟩)
        (fun u v huv ↦ hC.2 u.1 v.1 huv)
        (isStronglyConnectedGraph_gdInducedEdges hC.1)).exists.choose)
    (fun _ ↦ 0)

theorem gdComponentDim_nonneg_and_gdPhi_eq_one [Fintype V] {E : Set (V × V)} {r : V → V → ℝ}
    (hr : ∀ u v : V, (u, v) ∈ E → 0 < r u v ∧ r u v < 1) {C : Set V} (hC : C ∈ gdSCCSet E) :
    0 ≤ gdComponentDim E r C ∧
      ∀ [Fintype C],
        gdPhi (gdInducedEdges E C) (gdInducedParam r C) (gdComponentDim E r C) = 1 := by
  classical
  have hcond : C ∈ gdSCCSet E ∧ (∀ u v : V, (u, v) ∈ E → 0 < r u v ∧ r u v < 1) := ⟨hC, hr⟩
  let instF : Fintype C := Fintype.ofFinite C
  let _ : Nonempty C := hC.1.to_subtype
  have hex := existsUnique_gdPhi_eq_one_of_ratios (V := C) (E := gdInducedEdges E C)
    (r := gdInducedParam r C)
    (fun u ↦ by
      obtain ⟨k, γ, hk, h0, _, hpath⟩ := isStronglyConnectedGraph_gdInducedEdges hC u u
      exact ⟨γ 1, by rw [← h0]; exact hpath 0 hk⟩)
    (fun u v huv ↦ hr u.1 v.1 huv)
    (isStronglyConnectedGraph_gdInducedEdges hC)
  have hspec := hex.exists.choose_spec
  have heq_dim : gdComponentDim E r C = hex.exists.choose := by
    unfold gdComponentDim
    split_ifs
    rfl
  refine ⟨heq_dim ▸ hspec.1, fun [inst : Fintype C] ↦ ?_⟩
  rw [Subsingleton.elim inst instF, heq_dim]
  exact hspec.2

/-- On any strongly connected component $C \in SC(G)$, the Hausdorff dimension of the induced
attractor $K_C^*$ equals `ENNReal.ofReal (gdComponentDim E r C)`. -/
theorem dimH_gdInducedAttractor_eq [Fintype V] {J : V → Set ℝ} {E : Set (V × V)}
    {r a : V → V → ℝ} (hgd : IsGraphDirectedConstruction J E r a) {C : Set V}
    (hC : C ∈ gdSCCSet E) :
    dimH (gdAttractor (gdInducedEdges E C) (gdInducedParam r C) (gdInducedParam a C)) =
      ENNReal.ofReal (gdComponentDim E r C) := by
  let _ : Fintype C := Fintype.ofFinite C
  have _ : Nonempty C := hC.1.to_subtype
  have hdim := gdComponentDim_nonneg_and_gdPhi_eq_one hgd.2.2.2.1 hC
  exact dimH_gdAttractor_of_isStronglyConnected
    (isGraphDirectedConstruction_gdInduced hgd hC)
    (isStronglyConnectedGraph_gdInducedEdges hC) hdim.1 hdim.2

end StronglyConnectedComponents

/-! ### 2. General Mauldin–Williams dimension formula over $SC(G)$ -/

section GeneralDimensionFormula

variable {V : Type*}

/-- Every infinite path in a finite directed graph $(V, E)$ eventually remains inside a single
strongly connected component $C \in SC(G)$. -/
private lemma eventually_mem_scc_of_isGDPath [Finite V] {E : Set (V × V)} {γ : ℕ → V}
    (hγ : IsGDPath E γ) :
    ∃ (C : Set V) (N : ℕ), C ∈ gdSCCSet E ∧ ∀ k ≥ N, γ k ∈ C := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  let InfV : Set V := {v : V | ∀ m : ℕ, ∃ k ≥ m, γ k = v}
  have hfin_bad : ∀ v : V, v ∉ InfV → ∃ m_v : ℕ, ∀ k ≥ m_v, γ k ≠ v := fun v hv ↦ by
    simp only [InfV, Set.mem_ofPred_eq] at hv
    push Not at hv
    exact hv
  let boundV : V → ℕ := fun v ↦
    if hv : v ∉ InfV then (hfin_bad v hv).choose else 0
  let N : ℕ := Finset.univ.sup boundV
  have hN_mem : ∀ k ≥ N, γ k ∈ InfV := fun k hk ↦ by
    by_contra hnot
    have hle : boundV (γ k) ≤ N := Finset.le_sup (Finset.mem_univ (γ k))
    have hge : k ≥ (hfin_bad (γ k) hnot).choose := by
      have hb : boundV (γ k) = (hfin_bad (γ k) hnot).choose := by
        dsimp only [boundV]
        split_ifs
        rfl
      omega
    exact (hfin_bad (γ k) hnot).choose_spec k hge rfl
  have hInf_comm : ∀ u ∈ InfV, ∀ v ∈ InfV, GDCommunicates E u v := by
    have hreach : ∀ u ∈ InfV, ∀ v ∈ InfV, HasDirectedWalkPos E u v := fun u hu v hv ↦ by
      obtain ⟨k₁, _, rfl⟩ := hu 0
      obtain ⟨k₂, hk₂, rfl⟩ := hv (k₁ + 1)
      exact ⟨k₂ - k₁, fun n ↦ γ (n + k₁), by omega, by simp,
        by simp [show k₂ - k₁ + k₁ = k₂ by omega], fun i _ ↦ by
          change (γ (i + k₁), γ ((i + 1) + k₁)) ∈ E
          rw [show (i + 1) + k₁ = (i + k₁) + 1 by omega]
          exact hγ (i + k₁)⟩
    exact fun u hu v hv ↦ ⟨hreach u hu v hv, hreach v hv u hu⟩
  let r₁ : V → V → ℝ := fun _ _ ↦ (1 : ℝ) / 2
  have hr₁ : ∀ u v : V, (u, v) ∈ E → 0 < r₁ u v := fun _ _ _ ↦ by norm_num [r₁]
  let A₀ := gdWeightMatrix E r₁ 0
  have hA₀_nn : ∀ u v : V, 0 ≤ A₀ u v := gdWeightMatrix_nonneg (fun u v h ↦ (hr₁ u v h).le) 0
  have hself : HasDirectedWalkPos E (γ N) (γ N) :=
    (hInf_comm (γ N) (hN_mem N le_rfl) (γ N) (hN_mem N le_rfl)).1
  have hx_acc : Matrix.HasAccess A₀ (γ N) (γ N) :=
    (hasAccess_gdWeightMatrix_iff hr₁ 0 (γ N) (γ N)).mpr hself
  let C : Set V := Matrix.communicatingClass A₀ (γ N)
  have hC_scc : C ∈ gdSCCSet E :=
    (mem_gdSCCSet_iff_isCommunicatingClass hr₁ 0 C).mpr
      (Matrix.isCommunicatingClass_communicatingClass hA₀_nn hx_acc)
  refine ⟨C, N, hC_scc, fun k hk ↦ ?_⟩
  have hcomm := hInf_comm (γ N) (hN_mem N le_rfl) (γ k) (hN_mem k hk)
  exact ⟨(hasAccess_gdWeightMatrix_iff hr₁ 0 _ _).mpr hcomm.1,
    (hasAccess_gdWeightMatrix_iff hr₁ 0 _ _).mpr hcomm.2⟩

private lemma dimH_gdEdgeMap_image {r a : V → V → ℝ} {u v : V} (hr : 0 < r u v) (S : Set ℝ) :
    dimH (gdEdgeMap r a u v '' S) = dimH S := by
  let K : ℝ≥0 := ⟨r u v, hr.le⟩
  have hlip : LipschitzWith K (gdEdgeMap r a u v) := by
    intro x y
    rw [edist_dist, edist_dist]
    have hcoe : (K : ℝ≥0∞) = ENNReal.ofReal (r u v) :=
      (ENNReal.ofReal_eq_coe_nnreal hr.le).symm
    rw [hcoe, ← ENNReal.ofReal_mul hr.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.dist_eq, Real.dist_eq, gdEdgeMap_apply, gdEdgeMap_apply]
    have hsub : r u v * x + a u v - (r u v * y + a u v) = r u v * (x - y) := by ring
    rw [hsub, abs_mul, abs_of_pos hr]
  let K_inv : ℝ≥0 := ⟨(r u v)⁻¹, inv_nonneg.mpr hr.le⟩
  have hanti : AntilipschitzWith K_inv (gdEdgeMap r a u v) := by
    intro x y
    rw [edist_dist, edist_dist]
    have hcoe : (K_inv : ℝ≥0∞) = ENNReal.ofReal (r u v)⁻¹ :=
      (ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.mpr hr.le)).symm
    rw [hcoe, ← ENNReal.ofReal_mul (inv_nonneg.mpr hr.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.dist_eq, Real.dist_eq, gdEdgeMap_apply, gdEdgeMap_apply]
    have hsub : r u v * x + a u v - (r u v * y + a u v) = r u v * (x - y) := by ring
    rw [hsub, abs_mul, abs_of_pos hr, inv_mul_cancel_left₀ hr.ne']
  exact le_antisymm (hlip.dimH_image_le S) (hanti.le_dimH_image S)

private lemma dimH_finiteWalkMap_image {E : Set (V × V)} {r a : V → V → ℝ}
    (hr : ∀ u v : V, (u, v) ∈ E → 0 < r u v) :
    ∀ {k : ℕ} (p : Fin (k + 1) → V), (∀ i : Fin k, (p i.castSucc, p i.succ) ∈ E) →
      ∀ S : Set ℝ,
        dimH ((gdPathMap r a (fun n ↦ if h : n < k + 1 then p ⟨n, h⟩ else p 0) k) '' S) =
          dimH S
  | 0, _, _, S => by
    change dimH ((fun x ↦ x) '' S) = dimH S
    simp
  | k + 1, p, hp, S => by
    let γ : ℕ → V := fun n ↦ if h : n < k + 2 then p ⟨n, h⟩ else p 0
    let p' : Fin (k + 1) → V := fun i ↦ p i.succ
    have hp' : ∀ i : Fin k, (p' i.castSucc, p' i.succ) ∈ E := fun i ↦ by
      change (p i.castSucc.succ, p i.succ.succ) ∈ E
      rw [Fin.succ_castSucc]
      exact hp i.succ
    let γ' : ℕ → V := fun n ↦ if h : n < k + 1 then p' ⟨n, h⟩ else p' 0
    have hmap_eq : (fun x ↦ gdPathMap r a γ (k + 1) x) =
        gdEdgeMap r a (p 0) (p ((0 : Fin (k + 1)).succ)) ∘ (fun x ↦ gdPathMap r a γ' k x) := by
      ext x
      rw [Function.comp_apply, gdPathMap_shift]
      have h0 : γ 0 = p 0 := by
        dsimp only [γ]
        split_ifs with h
        · rfl
        · exact absurd (by omega) h
      have h1 : γ 1 = p ((0 : Fin (k + 1)).succ) := by
        dsimp only [γ]
        split_ifs with h
        · rfl
        · exact absurd (by omega) h
      rw [h0, h1]
      congr 1
      refine gdPathMap_congr (fun i hi ↦ ?_) x
      dsimp only [γ, γ', p']
      split_ifs with ha hb
      · rfl
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
    have he0 : (p 0, p ((0 : Fin (k + 1)).succ)) ∈ E := hp 0
    change dimH ((fun x ↦ gdPathMap r a γ (k + 1) x) '' S) = dimH S
    rw [hmap_eq, Set.image_comp, dimH_gdEdgeMap_image (hr _ _ he0)]
    exact dimH_finiteWalkMap_image hr p' hp' S

/-- For any finite graph-directed construction $(J, E, r, a)$ in $\mathbb{R}$, the Hausdorff
dimension of $K^*$ equals the supremum of `ENNReal.ofReal (gdComponentDim E r C)` over all
strongly connected components $C \in SC(G)$. -/
theorem dimH_gdAttractor_eq_sup_scc [Fintype V]
    {J : V → Set ℝ} {E : Set (V × V)} {r a : V → V → ℝ}
    (hgd : IsGraphDirectedConstruction J E r a) :
    dimH (gdAttractor E r a) =
      ⨆ C ∈ gdSCCSet E, ENNReal.ofReal (gdComponentDim E r C) := by
  classical
  have hr_pos : ∀ u v : V, (u, v) ∈ E → 0 < r u v := fun u v h ↦ (hgd.2.2.2.1 u v h).1
  have hsub_K : ∀ C ∈ gdSCCSet E,
      gdAttractor (gdInducedEdges E C) (gdInducedParam r C) (gdInducedParam a C) ⊆
        gdAttractor E r a := fun C _ x hx ↦ by
    rw [mem_gdAttractor_iff] at hx ⊢
    obtain ⟨u_C, γ_C, hu0, hγ_C, rfl⟩ := hx
    refine ⟨u_C.1, fun n ↦ (γ_C n).1, congrArg Subtype.val hu0, fun k ↦ hγ_C k, ?_⟩
    simp only [gdPathProj_def, gdPathRatio_def, gdInducedParam_apply]
  apply le_antisymm
  · let WalkFin (k : ℕ) := {p : Fin (k + 1) → V // ∀ i : Fin k, (p i.castSucc, p i.succ) ∈ E}
    let Index := Σ (k : ℕ) (_ : WalkFin k), {C : Set V // C ∈ gdSCCSet E}
    let piece : Index → Set ℝ := fun idx ↦
      let γ : ℕ → V := fun n ↦ if h : n < idx.1 + 1 then idx.2.1.1 ⟨n, h⟩ else idx.2.1.1 0
      (gdPathMap r a γ idx.1) ''
        gdAttractor (gdInducedEdges E idx.2.2.1) (gdInducedParam r idx.2.2.1)
          (gdInducedParam a idx.2.2.1)
    have hCount : Countable Index := by
      have _ : ∀ k : ℕ, Finite (WalkFin k) := fun _ ↦ Subtype.finite
      have _ : Finite {C : Set V // C ∈ gdSCCSet E} := Subtype.finite
      infer_instance
    have hcov : gdAttractor E r a ⊆ ⋃ idx : Index, piece idx := fun x hx ↦ by
      rw [mem_gdAttractor_iff] at hx
      obtain ⟨_, γ, rfl, hγ, rfl⟩ := hx
      obtain ⟨C, N, hC, hN⟩ := eventually_mem_scc_of_isGDPath hγ
      let p : Fin (N + 1) → V := fun i ↦ γ i.1
      have hp : ∀ i : Fin N, (p i.castSucc, p i.succ) ∈ E := fun i ↦ hγ i.1
      let γ_C : ℕ → C := fun m ↦ ⟨γ (m + N), hN (m + N) (by omega)⟩
      have hγ_C : IsGDPath (gdInducedEdges E C) γ_C := fun m ↦ by
        rw [mem_gdInducedEdges_iff]
        change (γ (m + N), γ ((m + 1) + N)) ∈ E
        rw [show (m + 1) + N = (m + N) + 1 by omega]
        exact hγ (m + N)
      let idx : Index := ⟨N, ⟨p, hp⟩, ⟨C, hC⟩⟩
      refine Set.mem_iUnion.mpr ⟨idx, ?_⟩
      let y_C := gdPathProj (gdInducedParam r C) (gdInducedParam a C) γ_C
      have hy_mem : y_C ∈ gdAttractor (gdInducedEdges E C) (gdInducedParam r C)
          (gdInducedParam a C) :=
        Set.mem_iUnion.mpr ⟨γ_C 0, γ_C, rfl, hγ_C, rfl⟩
      refine ⟨y_C, hy_mem, ?_⟩
      have hy_eq : y_C = gdPathProj r a (fun m ↦ γ (m + N)) := rfl
      have hcongr : gdPathMap r a
          (fun n ↦ if h : n < N + 1 then p ⟨n, h⟩ else p 0) N y_C =
          gdPathMap r a γ N y_C :=
        gdPathMap_congr (fun i hi ↦ by
          split_ifs with h
          · rfl
          · exact absurd (by omega) h) y_C
      rw [hcongr, hy_eq]
      have hshift_N : ∀ (m : ℕ) (δ : ℕ → V), IsGDPath E δ →
          gdPathMap r a δ m (gdPathProj r a (fun l ↦ δ (l + m))) = gdPathProj r a δ := by
        intro m
        induction m with
        | zero => intro _ _; simp
        | succ m ihm =>
          intro δ hδ
          rw [gdPathMap_shift, gdPathProj_shift a hgd.2.2.1 hgd.2.2.2.1 hδ]
          congr 1
          simpa only [Nat.add_assoc, Nat.add_comm 1 m] using
            ihm (fun l ↦ δ (l + 1)) (fun l ↦ hδ (l + 1))
      exact hshift_N N γ hγ
    refine (dimH_mono hcov).trans ?_
    rw [dimH_iUnion]
    refine iSup_le fun idx ↦ ?_
    dsimp only [piece]
    rw [dimH_finiteWalkMap_image hr_pos idx.2.1.1 idx.2.1.2,
      dimH_gdInducedAttractor_eq hgd idx.2.2.2]
    exact le_iSup₂ (f := fun C (_ : C ∈ gdSCCSet E) ↦
      ENNReal.ofReal (gdComponentDim E r C)) idx.2.2.1 idx.2.2.2
  · refine iSup₂_le fun C hC ↦ ?_
    rw [← dimH_gdInducedAttractor_eq hgd hC]
    exact dimH_mono (hsub_K C hC)

/-- Finite-supremum formulation over `gdSCCFinset E`: the Hausdorff dimension of $K^*$ equals the
maximum of `ENNReal.ofReal (gdComponentDim E r C)` over $C \in SC(G)$. -/
theorem dimH_gdAttractor_eq_finsetSup_scc [Fintype V]
    {J : V → Set ℝ} {E : Set (V × V)} {r a : V → V → ℝ}
    (hgd : IsGraphDirectedConstruction J E r a) :
    dimH (gdAttractor E r a) =
      (gdSCCFinset E).sup fun C ↦ ENNReal.ofReal (gdComponentDim E r C) := by
  rw [dimH_gdAttractor_eq_sup_scc hgd, Finset.sup_eq_iSup]
  congr 1
  ext C
  simp [mem_gdSCCFinset_iff]

end GeneralDimensionFormula

/-! ### 3. Homogeneous contraction-ratio specialization $\dim_H(K^*) = \log \lambda / \log \beta$ -/

section HomogeneousSpecialization

variable {V : Type*}

private lemma gdWeightMatrix_homogeneous_eq_smul {E : Set (V × V)} {r : V → V → ℝ} {β : ℝ}
    (_hβ : 1 < β) (hr : ∀ u v : V, (u, v) ∈ E → r u v = 1 / β) (t : ℝ) :
    gdWeightMatrix E r t = ((1 / β) ^ t) • gdZeroOneAdjMatrix E := by
  ext u v
  by_cases huv : (u, v) ∈ E
  · simp [gdZeroOneAdjMatrix, huv, hr u v huv]
  · simp [gdZeroOneAdjMatrix, huv]

private lemma gdPhi_homogeneous_eq [Fintype V] {E : Set (V × V)} {r : V → V → ℝ} {β : ℝ}
    (hβ : 1 < β) (hr : ∀ u v : V, (u, v) ∈ E → r u v = 1 / β) (t : ℝ) :
    gdPhi E r t = ((1 / β) ^ t) * Matrix.perronRoot (gdZeroOneAdjMatrix E) := by
  have hpos : 0 ≤ (1 / β) ^ t := Real.rpow_nonneg (by positivity) t
  rw [gdPhi_def, gdWeightMatrix_homogeneous_eq_smul hβ hr t, Matrix.perronRoot_smul,
    abs_of_nonneg hpos]

private lemma gdComponentDim_homogeneous [Fintype V] {E : Set (V × V)} {r : V → V → ℝ}
    {β : ℝ} (hβ : 1 < β) (hr : ∀ u v : V, (u, v) ∈ E → r u v = 1 / β)
    {C : Set V} (hC : C ∈ gdSCCSet E) :
    ∀ [Fintype C],
      gdComponentDim E r C =
        Real.log (Matrix.perronRoot (Matrix.submatrixClass (gdZeroOneAdjMatrix E) C)) /
          Real.log β := by
  intro instC
  have hr_bounds : ∀ u v : V, (u, v) ∈ E → 0 < r u v ∧ r u v < 1 := fun u v huv ↦ by
    rw [hr u v huv]
    exact ⟨by positivity, (div_lt_one (by linarith)).mpr hβ⟩
  have hdim := gdComponentDim_nonneg_and_gdPhi_eq_one hr_bounds hC
  have hphi_C := @hdim.2 instC
  have hr_C : ∀ u v : C, (u, v) ∈ gdInducedEdges E C → gdInducedParam r C u v = 1 / β :=
    fun u v huv ↦ hr u.1 v.1 huv
  rw [gdPhi_homogeneous_eq hβ hr_C] at hphi_C
  have hsub_adj : gdZeroOneAdjMatrix (gdInducedEdges E C) =
      Matrix.submatrixClass (gdZeroOneAdjMatrix E) C := by
    ext u v
    by_cases huv : (u.1, v.1) ∈ E <;> simp [gdZeroOneAdjMatrix, huv]
  rw [hsub_adj] at hphi_C
  set ρ_C := Matrix.perronRoot (Matrix.submatrixClass (gdZeroOneAdjMatrix E) C)
  have hρ_pos : 0 < ρ_C := by
    by_contra hle
    have h0 : ρ_C = 0 := le_antisymm (not_lt.mp hle) (Matrix.perronRoot_nonneg _)
    rw [h0, mul_zero] at hphi_C
    exact zero_ne_one hphi_C
  have hβ_rpow : β ^ gdComponentDim E r C = ρ_C := by
    have h1 : (1 / β) ^ gdComponentDim E r C = β ^ (-gdComponentDim E r C) := by
      rw [one_div, Real.inv_rpow (by linarith), Real.rpow_neg (by linarith)]
    rw [h1, Real.rpow_neg (by linarith)] at hphi_C
    have hβp_ne : β ^ gdComponentDim E r C ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
    exact (inv_mul_eq_one₀ hβp_ne).mp hphi_C
  have hlog := congrArg Real.log hβ_rpow
  rw [Real.log_rpow (by linarith)] at hlog
  have hlogβ_pos : 0 < Real.log β := Real.log_pos hβ
  exact eq_div_of_mul_eq hlogβ_pos.ne' hlog

/-- Every nonnegative matrix `A` on a nonempty finite type with positive Perron root attains its
Perron root on the principal submatrix of at least one communicating class. -/
private lemma exists_isCommunicatingClass_perronRoot_eq :
    ∀ (N : ℕ) {W : Type*} [Fintype W] [DecidableEq W],
      Fintype.card W ≤ N → [Nonempty W] →
      ∀ {A : Matrix W W ℝ}, (∀ i j : W, 0 ≤ A i j) → 0 < Matrix.perronRoot A →
      ∃ C : Set W, Matrix.IsCommunicatingClass A C ∧
        ∀ [Fintype C], Matrix.perronRoot (Matrix.submatrixClass A C) = Matrix.perronRoot A
  | 0, W, _, _, hcard, _, _, _, _ => absurd Fintype.card_pos (not_lt_of_ge hcard)
  | N + 1, W, _, _, hcard, _, A, hA_nn, hρ_pos => by
    classical
    let _ : NormedRing (Matrix W W ℂ) := Matrix.linftyOpNormedRing
    let _ : NormedAlgebra ℂ (Matrix W W ℂ) := Matrix.linftyOpNormedAlgebra
    by_cases hirr : A.IsIrreducible
    · refine ⟨Set.univ, ?_, ?_⟩
      · refine ⟨⟨Classical.arbitrary W, trivial⟩, fun i _ j _ ↦ ?_,
          fun _ _ _ hk ↦ absurd trivial hk⟩
        have hacc := (Matrix.isIrreducible_iff_forall_hasAccess hA_nn).mp hirr
        exact ⟨hacc i j, hacc j i⟩
      · intro instU
        let _ : NormedRing (Matrix (Set.univ : Set W) (Set.univ : Set W) ℂ) :=
          Matrix.linftyOpNormedRing
        let _ : NormedAlgebra ℂ (Matrix (Set.univ : Set W) (Set.univ : Set W) ℂ) :=
          Matrix.linftyOpNormedAlgebra
        let e : (Set.univ : Set W) ≃ W := Equiv.Set.univ W
        have hre : ((Matrix.submatrixClass A Set.univ).map Complex.ofReal) =
            Matrix.reindex e.symm e.symm (A.map Complex.ofReal) := by
          ext i j; simp [e, Matrix.submatrixClass_apply]
        have hchar : ((Matrix.submatrixClass A Set.univ).map Complex.ofReal).charpoly =
            (A.map Complex.ofReal).charpoly := by
          rw [hre, Matrix.charpoly_reindex]
        have hspec : spectrum ℂ ((Matrix.submatrixClass A Set.univ).map Complex.ofReal) =
            spectrum ℂ (A.map Complex.ofReal) := by
          ext z; simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, hchar]
        simp only [Matrix.perronRoot_def, spectralRadius_eq_of_unital, hspec]
    · have hnot_all : ¬ ∀ i j : W, Matrix.HasAccess A i j :=
        fun hall ↦ hirr ((Matrix.isIrreducible_iff_forall_hasAccess hA_nn).mpr hall)
      push Not at hnot_all
      obtain ⟨u₀, v₀, hnot_acc⟩ := hnot_all
      have hex_split : ∃ S : Set W,
          S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ a ∈ S, ∀ b ∈ Sᶜ, A a b = 0 := by
        by_cases huv_eq : u₀ = v₀
        · subst huv_eq
          by_cases hcard1 : Fintype.card W ≤ 1
          · exfalso
            have hA0 : A = 0 := by
              ext i j
              have hsub : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp hcard1
              rw [Subsingleton.elim i u₀, Subsingleton.elim j u₀]
              by_contra hne
              exact hnot_acc (Matrix.hasAccess_of_pos (lt_of_le_of_ne (hA_nn u₀ u₀) (Ne.symm hne)))
            subst hA0
            rw [Matrix.perronRoot_eq_gelfandRadius] at hρ_pos
            have hmap0 : ((0 : Matrix W W ℝ).map Complex.ofReal) = 0 := by ext; simp
            rw [hmap0, gelfandRadius_zero] at hρ_pos
            exact lt_irrefl 0 hρ_pos
          · by_cases hall : ∀ w : W, w = u₀ ∨ Matrix.HasAccess A u₀ w
            · have hex_other : ∃ w : W, w ≠ u₀ := by
                by_contra hno; push Not at hno
                have hsub : Subsingleton W := ⟨fun x y ↦ (hno x).trans (hno y).symm⟩
                exact hcard1 (Fintype.card_le_one_iff_subsingleton.mpr hsub)
              obtain ⟨w₁, hw₁⟩ := hex_other
              refine ⟨({u₀} : Set W)ᶜ, ⟨w₁, hw₁⟩, ⟨u₀, by simp⟩, fun a ha b hb ↦ ?_⟩
              have hb_eq : b = u₀ := by simpa using hb
              subst hb_eq
              by_contra hne
              have hab := Matrix.hasAccess_of_pos (lt_of_le_of_ne (hA_nn a b) (Ne.symm hne))
              exact hnot_acc (((hall a).resolve_left ha).trans hA_nn hab)
            · push Not at hall
              obtain ⟨w₁, hw₁_ne, hw₁_nacc⟩ := hall
              refine ⟨{w : W | w = u₀ ∨ Matrix.HasAccess A u₀ w},
                ⟨u₀, Or.inl rfl⟩, ⟨w₁, fun h ↦ h.elim hw₁_ne hw₁_nacc⟩, fun a ha b hb ↦ ?_⟩
              by_contra hne
              have hab := Matrix.hasAccess_of_pos (lt_of_le_of_ne (hA_nn a b) (Ne.symm hne))
              exact hb (Or.inr (ha.elim (fun h ↦ h ▸ hab) (fun hua ↦ hua.trans hA_nn hab)))
        · refine ⟨{w : W | w = u₀ ∨ Matrix.HasAccess A u₀ w},
            ⟨u₀, Or.inl rfl⟩, ⟨v₀, fun h ↦ h.elim (Ne.symm huv_eq) hnot_acc⟩, fun a ha b hb ↦ ?_⟩
          by_contra hne
          have hab := Matrix.hasAccess_of_pos (lt_of_le_of_ne (hA_nn a b) (Ne.symm hne))
          exact hb (Or.inr (ha.elim (fun h ↦ h ▸ hab) (fun hua ↦ hua.trans hA_nn hab)))
      obtain ⟨S, hS_ne, hSc_ne, hzero_block⟩ := hex_split
      let instFS : Fintype S := Fintype.ofFinite S
      let instFSc : Fintype (Sᶜ : Set W) := Fintype.ofFinite (Sᶜ : Set W)
      let _ : Nonempty S := hS_ne.to_subtype
      let _ : Nonempty (Sᶜ : Set W) := hSc_ne.to_subtype
      have hcard_S : @Fintype.card S instFS ≤ N := by
        obtain ⟨z, hz⟩ := hSc_ne
        have hlt : (Finset.univ.map (⟨Subtype.val, Subtype.coe_injective⟩ : S ↪ W)).card <
            (Finset.univ : Finset W).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h ↦ by
            have hz_mem : z ∈ Finset.univ.map (⟨Subtype.val, Subtype.coe_injective⟩ : S ↪ W) :=
              h ▸ Finset.mem_univ z
            obtain ⟨⟨y, hy⟩, _, rfl⟩ := Finset.mem_map.mp hz_mem
            exact hz hy⟩)
        rw [Finset.card_map, Finset.card_univ, Finset.card_univ] at hlt
        omega
      have hcard_Sc : @Fintype.card (Sᶜ : Set W) instFSc ≤ N := by
        obtain ⟨z, hz⟩ := hS_ne
        have hlt : (Finset.univ.map
              (⟨Subtype.val, Subtype.coe_injective⟩ : (Sᶜ : Set W) ↪ W)).card <
            (Finset.univ : Finset W).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h ↦ by
            have hz_mem : z ∈ Finset.univ.map
                (⟨Subtype.val, Subtype.coe_injective⟩ : (Sᶜ : Set W) ↪ W) :=
              h ▸ Finset.mem_univ z
            obtain ⟨⟨y, hy⟩, _, rfl⟩ := Finset.mem_map.mp hz_mem
            exact hy hz⟩)
        rw [Finset.card_map, Finset.card_univ, Finset.card_univ] at hlt
        omega
      have hzero_pow : ∀ (m : ℕ) (x : W), x ∈ S → ∀ z : W, z ∉ S → (A ^ m) x z = 0 := by
        intro m
        induction m with
        | zero => intro x hx z hz; simp [show x ≠ z from fun h ↦ hz (h ▸ hx)]
        | succ m ihm =>
          intro x hx z hz
          rw [pow_succ, Matrix.mul_apply]
          refine Finset.sum_eq_zero fun w _ ↦ ?_
          by_cases hw : w ∈ S
          · rw [hzero_block w hw z hz, mul_zero]
          · rw [ihm x hx w hw, zero_mul]
      have hmax_root : Matrix.perronRoot A =
          max (@Matrix.perronRoot S instFS (Matrix.submatrixClass A S))
            (@Matrix.perronRoot (Sᶜ : Set W) instFSc (Matrix.submatrixClass A Sᶜ)) := by
        apply le_antisymm
        · let _ : NormedRing (Matrix S S ℂ) := Matrix.linftyOpNormedRing
          let _ : NormedAlgebra ℂ (Matrix S S ℂ) := Matrix.linftyOpNormedAlgebra
          let _ : NormedRing (Matrix (Sᶜ : Set W) (Sᶜ : Set W) ℂ) := Matrix.linftyOpNormedRing
          let _ : NormedAlgebra ℂ (Matrix (Sᶜ : Set W) (Sᶜ : Set W) ℂ) :=
            Matrix.linftyOpNormedAlgebra
          have hchar : (A.map Complex.ofReal).charpoly =
              ((Matrix.submatrixClass A S).map Complex.ofReal).charpoly *
                ((Matrix.submatrixClass A Sᶜ).map Complex.ofReal).charpoly := by
            let e : S ⊕ (Sᶜ : Set W) ≃ W := Equiv.Set.sumCompl S
            have hblk : Matrix.reindex e.symm e.symm (A.map Complex.ofReal) =
                Matrix.fromBlocks
                  ((Matrix.submatrixClass A S).map Complex.ofReal) 0
                  (Matrix.of fun (i : (Sᶜ : Set W)) (j : S) ↦ (A i.1 j.1 : ℂ))
                  ((Matrix.submatrixClass A Sᶜ).map Complex.ofReal) := by
              ext x y
              cases x with
              | inl i =>
                cases y with
                | inl j => simp [e, Matrix.submatrixClass_apply]
                | inr j => simp [e, hzero_block i.1 i.2 j.1 j.2]
              | inr i =>
                cases y with
                | inl j => simp [e]
                | inr j => simp [e, Matrix.submatrixClass_apply]
            rw [← Matrix.charpoly_reindex e.symm (A.map Complex.ofReal), hblk,
              Matrix.charpoly_fromBlocks_zero₁₂]
          have hspec_union : spectrum ℂ (A.map Complex.ofReal) =
              spectrum ℂ ((Matrix.submatrixClass A S).map Complex.ofReal) ∪
                spectrum ℂ ((Matrix.submatrixClass A Sᶜ).map Complex.ofReal) := by
            ext z
            simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, hchar,
              Polynomial.eval_mul, mul_eq_zero, Set.mem_union]
          rw [Matrix.perronRoot_def]
          have hle_enn : spectralRadius ℂ (A.map Complex.ofReal) ≤
              ENNReal.ofReal (max (Matrix.perronRoot (Matrix.submatrixClass A S))
                (Matrix.perronRoot (Matrix.submatrixClass A Sᶜ))) := by
            rw [spectralRadius_eq_of_unital, hspec_union]
            refine iSup₂_le fun z hz ↦ ?_
            rcases hz with hzS | hzSc
            · calc (‖z‖₊ : ℝ≥0∞) ≤
                    spectralRadius ℂ ((Matrix.submatrixClass A S).map Complex.ofReal) := by
                      rw [spectralRadius_eq_of_unital]
                      exact le_iSup₂ (f := fun (w : ℂ) (_ : w ∈ _) ↦ (‖w‖₊ : ℝ≥0∞)) z hzS
                _ = ENNReal.ofReal (Matrix.perronRoot (Matrix.submatrixClass A S)) :=
                    (Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot _).symm
                _ ≤ _ := ENNReal.ofReal_le_ofReal (le_max_left _ _)
            · calc (‖z‖₊ : ℝ≥0∞) ≤
                    spectralRadius ℂ ((Matrix.submatrixClass A Sᶜ).map Complex.ofReal) := by
                      rw [spectralRadius_eq_of_unital]
                      exact le_iSup₂ (f := fun (w : ℂ) (_ : w ∈ _) ↦ (‖w‖₊ : ℝ≥0∞)) z hzSc
                _ = ENNReal.ofReal (Matrix.perronRoot (Matrix.submatrixClass A Sᶜ)) :=
                    (Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot _).symm
                _ ≤ _ := ENNReal.ofReal_le_ofReal (le_max_right _ _)
          exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn).trans_eq
            (ENNReal.toReal_ofReal (le_max_of_le_left (Matrix.perronRoot_nonneg _)))
        · exact max_le (Matrix.perronRoot_submatrixClass_le hA_nn S)
            (Matrix.perronRoot_submatrixClass_le hA_nn Sᶜ)
      rcases max_choice (@Matrix.perronRoot S instFS (Matrix.submatrixClass A S))
          (@Matrix.perronRoot (Sᶜ : Set W) instFSc (Matrix.submatrixClass A Sᶜ)) with
          hmaxS | hmaxSc
      · have hρS_eq : Matrix.perronRoot (Matrix.submatrixClass A S) = Matrix.perronRoot A :=
          (hmax_root.trans hmaxS).symm
        obtain ⟨C_sub, hC_comm, hC_root⟩ :=
          @exists_isCommunicatingClass_perronRoot_eq N S instFS _ hcard_S _
            (Matrix.submatrixClass A S) (fun i j ↦ hA_nn i.1 j.1) (hρS_eq.symm ▸ hρ_pos)
        have hpow_S : ∀ (k : ℕ) (i j : S),
            ((Matrix.submatrixClass A S) ^ k) i j = (A ^ k) i.1 j.1 := by
          intro k
          induction k with
          | zero =>
            intro i j
            by_cases hij : i = j
            · subst hij; simp
            · simp [hij, show i.1 ≠ j.1 from fun h ↦ hij (Subtype.ext h)]
          | succ k ih =>
            intro i j
            rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
            have hmap : ∑ l : S, ((Matrix.submatrixClass A S) ^ k) i l *
                Matrix.submatrixClass A S l j =
                ∑ l ∈ (Finset.univ : Finset S).map ⟨Subtype.val, Subtype.coe_injective⟩,
                  (A ^ k) i.1 l * A l j.1 := by
              rw [Finset.sum_map]
              exact Finset.sum_congr rfl fun l _ ↦ by rw [ih i l]; rfl
            rw [hmap]
            refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl ↦ ?_
            have hl_not : l ∉ S :=
              fun hlS ↦ hl (Finset.mem_map.mpr ⟨⟨l, hlS⟩, Finset.mem_univ _, rfl⟩)
            rw [hzero_pow k i.1 i.2 l hl_not, zero_mul]
        let C : Set W := Subtype.val '' C_sub
        have hC_isComm : Matrix.IsCommunicatingClass A C := by
          obtain ⟨x₀, hx₀⟩ := hC_comm.1
          refine ⟨⟨x₀.1, x₀, hx₀, rfl⟩, ?_, ?_⟩
          · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
            obtain ⟨⟨k₁, hk₁, hp₁⟩, ⟨k₂, hk₂, hp₂⟩⟩ := hC_comm.2.1 a ha b hb
            change 0 < ((Matrix.submatrixClass A S) ^ k₁) a b at hp₁
            change 0 < ((Matrix.submatrixClass A S) ^ k₂) b a at hp₂
            rw [hpow_S k₁ a b] at hp₁; rw [hpow_S k₂ b a] at hp₂
            exact ⟨⟨k₁, hk₁, hp₁⟩, ⟨k₂, hk₂, hp₂⟩⟩
          · rintro _ ⟨a, ha, rfl⟩ y hy ⟨hay, hya⟩
            by_cases hyS : y ∈ S
            · have hy_not : (⟨y, hyS⟩ : S) ∉ C_sub := fun h ↦ hy ⟨⟨y, hyS⟩, h, rfl⟩
              obtain ⟨k₁, hk₁, hp₁⟩ := hay; obtain ⟨k₂, hk₂, hp₂⟩ := hya
              rw [← hpow_S k₁ a ⟨y, hyS⟩] at hp₁; rw [← hpow_S k₂ ⟨y, hyS⟩ a] at hp₂
              exact hC_comm.2.2 a ha ⟨y, hyS⟩ hy_not ⟨⟨k₁, hk₁, hp₁⟩, ⟨k₂, hk₂, hp₂⟩⟩
            · obtain ⟨k₁, _, hp₁⟩ := hay
              rw [hzero_pow k₁ a.1 a.2 y hyS] at hp₁
              exact lt_irrefl 0 hp₁
        refine ⟨C, hC_isComm, ?_⟩
        intro instC
        let _ : NormedRing (Matrix C_sub C_sub ℂ) := Matrix.linftyOpNormedRing
        let _ : NormedAlgebra ℂ (Matrix C_sub C_sub ℂ) := Matrix.linftyOpNormedAlgebra
        let _ : NormedRing (Matrix C C ℂ) := Matrix.linftyOpNormedRing
        let _ : NormedAlgebra ℂ (Matrix C C ℂ) := Matrix.linftyOpNormedAlgebra
        let eC : C_sub ≃ C :=
          { toFun := fun x ↦ ⟨x.1.1, x.1, x.2, rfl⟩
            invFun := fun y ↦
              ⟨⟨y.1, y.2.choose_spec.2 ▸ y.2.choose.2⟩,
                Set.mem_of_eq_of_mem
                  (Subtype.ext (y.2.choose_spec.2.symm : y.1 = y.2.choose.1))
                  y.2.choose_spec.1⟩
            left_inv := fun x ↦ by ext; rfl
            right_inv := fun y ↦ by ext; rfl }
        have hre : (Matrix.submatrixClass (Matrix.submatrixClass A S) C_sub).map Complex.ofReal =
            Matrix.reindex eC.symm eC.symm ((Matrix.submatrixClass A C).map Complex.ofReal) := by
          ext x y; simp [eC, Matrix.submatrixClass_apply]
        have hchar_eq : ((Matrix.submatrixClass (Matrix.submatrixClass A S) C_sub).map
            Complex.ofReal).charpoly =
            ((Matrix.submatrixClass A C).map Complex.ofReal).charpoly := by
          rw [hre, Matrix.charpoly_reindex]
        have hspec_eq : spectrum ℂ
            ((Matrix.submatrixClass (Matrix.submatrixClass A S) C_sub).map Complex.ofReal) =
            spectrum ℂ ((Matrix.submatrixClass A C).map Complex.ofReal) := by
          ext z; simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, hchar_eq]
        have hroot_eq : Matrix.perronRoot (Matrix.submatrixClass A C) =
            Matrix.perronRoot (Matrix.submatrixClass (Matrix.submatrixClass A S) C_sub) := by
          simp only [Matrix.perronRoot_def, spectralRadius_eq_of_unital, hspec_eq]
        rw [hroot_eq, hC_root, hρS_eq]
      · have hρSc_eq : Matrix.perronRoot (Matrix.submatrixClass A Sᶜ) = Matrix.perronRoot A :=
          (hmax_root.trans hmaxSc).symm
        obtain ⟨C_sub, hC_comm, hC_root⟩ :=
          @exists_isCommunicatingClass_perronRoot_eq N (Sᶜ : Set W) instFSc _ hcard_Sc _
            (Matrix.submatrixClass A Sᶜ) (fun i j ↦ hA_nn i.1 j.1) (hρSc_eq.symm ▸ hρ_pos)
        have hpow_Sc : ∀ (k : ℕ) (i j : (Sᶜ : Set W)),
            ((Matrix.submatrixClass A Sᶜ) ^ k) i j = (A ^ k) i.1 j.1 := by
          intro k
          induction k with
          | zero =>
            intro i j
            by_cases hij : i = j
            · subst hij; simp
            · simp [hij, show i.1 ≠ j.1 from fun h ↦ hij (Subtype.ext h)]
          | succ k ih =>
            intro i j
            rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
            have hmap : ∑ l : (Sᶜ : Set W), ((Matrix.submatrixClass A Sᶜ) ^ k) i l *
                Matrix.submatrixClass A Sᶜ l j =
                ∑ l ∈ (Finset.univ : Finset (Sᶜ : Set W)).map ⟨Subtype.val, Subtype.coe_injective⟩,
                  (A ^ k) i.1 l * A l j.1 := by
              rw [Finset.sum_map]
              exact Finset.sum_congr rfl fun l _ ↦ by rw [ih i l]; rfl
            rw [hmap]
            refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl ↦ ?_
            have hlS : l ∈ S := by
              by_contra hl_not
              exact hl (Finset.mem_map.mpr ⟨⟨l, hl_not⟩, Finset.mem_univ _, rfl⟩)
            rw [hzero_block l hlS j.1 j.2, mul_zero]
        let C : Set W := Subtype.val '' C_sub
        have hC_isComm : Matrix.IsCommunicatingClass A C := by
          obtain ⟨x₀, hx₀⟩ := hC_comm.1
          refine ⟨⟨x₀.1, x₀, hx₀, rfl⟩, ?_, ?_⟩
          · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
            obtain ⟨⟨k₁, hk₁, hp₁⟩, ⟨k₂, hk₂, hp₂⟩⟩ := hC_comm.2.1 a ha b hb
            change 0 < ((Matrix.submatrixClass A Sᶜ) ^ k₁) a b at hp₁
            change 0 < ((Matrix.submatrixClass A Sᶜ) ^ k₂) b a at hp₂
            rw [hpow_Sc k₁ a b] at hp₁; rw [hpow_Sc k₂ b a] at hp₂
            exact ⟨⟨k₁, hk₁, hp₁⟩, ⟨k₂, hk₂, hp₂⟩⟩
          · rintro _ ⟨a, ha, rfl⟩ y hy ⟨hay, hya⟩
            by_cases hySc : y ∈ Sᶜ
            · have hy_not : (⟨y, hySc⟩ : (Sᶜ : Set W)) ∉ C_sub := fun h ↦ hy ⟨⟨y, hySc⟩, h, rfl⟩
              obtain ⟨k₁, hk₁, hp₁⟩ := hay; obtain ⟨k₂, hk₂, hp₂⟩ := hya
              rw [← hpow_Sc k₁ a ⟨y, hySc⟩] at hp₁; rw [← hpow_Sc k₂ ⟨y, hySc⟩ a] at hp₂
              exact hC_comm.2.2 a ha ⟨y, hySc⟩ hy_not ⟨⟨k₁, hk₁, hp₁⟩, ⟨k₂, hk₂, hp₂⟩⟩
            · obtain ⟨k₂, _, hp₂⟩ := hya
              rw [hzero_pow k₂ y (not_not.mp hySc) a.1 a.2] at hp₂
              exact lt_irrefl 0 hp₂
        refine ⟨C, hC_isComm, ?_⟩
        intro instC
        let _ : NormedRing (Matrix C_sub C_sub ℂ) := Matrix.linftyOpNormedRing
        let _ : NormedAlgebra ℂ (Matrix C_sub C_sub ℂ) := Matrix.linftyOpNormedAlgebra
        let _ : NormedRing (Matrix C C ℂ) := Matrix.linftyOpNormedRing
        let _ : NormedAlgebra ℂ (Matrix C C ℂ) := Matrix.linftyOpNormedAlgebra
        let eC : C_sub ≃ C :=
          { toFun := fun x ↦ ⟨x.1.1, x.1, x.2, rfl⟩
            invFun := fun y ↦
              ⟨⟨y.1, y.2.choose_spec.2 ▸ y.2.choose.2⟩,
                Set.mem_of_eq_of_mem
                  (Subtype.ext (y.2.choose_spec.2.symm : y.1 = y.2.choose.1))
                  y.2.choose_spec.1⟩
            left_inv := fun x ↦ by ext; rfl
            right_inv := fun y ↦ by ext; rfl }
        have hre : (Matrix.submatrixClass (Matrix.submatrixClass A Sᶜ) C_sub).map Complex.ofReal =
            Matrix.reindex eC.symm eC.symm ((Matrix.submatrixClass A C).map Complex.ofReal) := by
          ext x y; simp [eC, Matrix.submatrixClass_apply]
        have hchar_eq : ((Matrix.submatrixClass (Matrix.submatrixClass A Sᶜ) C_sub).map
            Complex.ofReal).charpoly =
            ((Matrix.submatrixClass A C).map Complex.ofReal).charpoly := by
          rw [hre, Matrix.charpoly_reindex]
        have hspec_eq : spectrum ℂ
            ((Matrix.submatrixClass (Matrix.submatrixClass A Sᶜ) C_sub).map Complex.ofReal) =
            spectrum ℂ ((Matrix.submatrixClass A C).map Complex.ofReal) := by
          ext z; simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, hchar_eq]
        have hroot_eq : Matrix.perronRoot (Matrix.submatrixClass A C) =
            Matrix.perronRoot (Matrix.submatrixClass (Matrix.submatrixClass A Sᶜ) C_sub) := by
          simp only [Matrix.perronRoot_def, spectralRadius_eq_of_unital, hspec_eq]
        rw [hroot_eq, hC_root, hρSc_eq]

/-- When every outgoing edge in a graph-directed construction has homogeneous contraction ratio
$r_{u,v} = 1 / \beta$ ($\beta > 1$), the Hausdorff dimension of $K^*$ is given by
$\dim_H(K^*) = \log \lambda / \log \beta$, where $\lambda = \mathrm{perronRoot}(A_G)$ is the
spectral radius of the 0–1 adjacency matrix $A_G$. -/
theorem dimH_gdAttractor_homogeneous [Fintype V] [Nonempty V]
    {J : V → Set ℝ} {E : Set (V × V)} {r a : V → V → ℝ} {β : ℝ}
    (hgd : IsGraphDirectedConstruction J E r a) (hβ : 1 < β)
    (hr : ∀ u v : V, (u, v) ∈ E → r u v = 1 / β) :
    dimH (gdAttractor E r a) =
      ENNReal.ofReal (Real.log (Matrix.perronRoot (gdZeroOneAdjMatrix E)) / Real.log β) := by
  classical
  let A_G := gdZeroOneAdjMatrix E
  let lamG := Matrix.perronRoot A_G
  have hr_pos : ∀ u v : V, (u, v) ∈ E → 0 < r u v := fun u v h ↦ (hgd.2.2.2.1 u v h).1
  have hA_nn : ∀ u v : V, 0 ≤ A_G u v := fun u v ↦ by
    change 0 ≤ gdZeroOneAdjMatrix E u v
    rw [gdZeroOneAdjMatrix_eq_gdWeightMatrix_zero E r]
    exact gdWeightMatrix_nonneg (fun a b h ↦ (hr_pos a b h).le) 0 u v
  have hrow_ge_one : ∀ u : V, 1 ≤ ∑ v : V, A_G u v := fun u ↦ by
    obtain ⟨v, huv⟩ := hgd.2.2.1 u
    have h1 : (1 : ℝ) ≤ A_G u v := by simp [A_G, gdZeroOneAdjMatrix, huv]
    exact h1.trans (Finset.single_le_sum (fun w _ ↦ hA_nn u w) (Finset.mem_univ v))
  have hlam_ge_one : 1 ≤ lamG := Matrix.le_perronRoot_of_le_rowSum hA_nn zero_le_one hrow_ge_one
  have hlogβ_pos : 0 < Real.log β := Real.log_pos hβ
  rw [dimH_gdAttractor_eq_sup_scc hgd]
  apply le_antisymm
  · refine iSup₂_le fun C hC ↦ ?_
    let _ : Fintype C := Fintype.ofFinite C
    have _ : Nonempty C := hC.1.to_subtype
    rw [gdComponentDim_homogeneous hβ hr hC]
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hlogβ_pos.le)
    have hsub_le : Matrix.perronRoot (Matrix.submatrixClass A_G C) ≤ lamG :=
      Matrix.perronRoot_submatrixClass_le hA_nn C
    have hcomm : Matrix.IsCommunicatingClass A_G C := by
      have hcomm0 := (mem_gdSCCSet_iff_isCommunicatingClass hr_pos 0 C).mp hC
      rwa [← gdZeroOneAdjMatrix_eq_gdWeightMatrix_zero E r] at hcomm0
    have hsub_pos : 0 < Matrix.perronRoot (Matrix.submatrixClass A_G C) :=
      Matrix.perronRoot_pos_of_isIrreducible (Matrix.isIrreducible_submatrixClass hA_nn hcomm)
    exact Real.log_le_log hsub_pos hsub_le
  · obtain ⟨C, hC_comm, hC_root⟩ :=
      exists_isCommunicatingClass_perronRoot_eq (Fintype.card V) le_rfl hA_nn
        (zero_lt_one.trans_le hlam_ge_one)
    have hC_scc : C ∈ gdSCCSet E := by
      rw [mem_gdSCCSet_iff_isCommunicatingClass hr_pos 0 C,
        ← gdZeroOneAdjMatrix_eq_gdWeightMatrix_zero E r]
      exact hC_comm
    let _ : Fintype C := Fintype.ofFinite C
    refine le_trans ?_ (le_iSup₂ (f := fun C' (_ : C' ∈ gdSCCSet E) ↦
      ENNReal.ofReal (gdComponentDim E r C')) C hC_scc)
    rw [gdComponentDim_homogeneous hβ hr hC_scc, hC_root]

end HomogeneousSpecialization

/-! ### 4. Concrete 3-vertex non-strongly-connected witness on `Fin 3` -/

section FinThreeWitness

/-- Base intervals $J_0 = [0, 1]$, $J_1 = [2, 3]$, $J_2 = [4, 5]$ on `Fin 3`. -/
def finThreeExampleJ : Fin 3 → Set ℝ
  | 0 => Set.Icc 0 1
  | 1 => Set.Icc 2 3
  | 2 => Set.Icc 4 5

/-- Directed edge set on `Fin 3`:
- vertex `0` transitions to `1` and `2` (transient feeder vertex),
- vertices `1` and `2` form a strongly connected 2-vertex component with all four edges
  $(1, 1), (1, 2), (2, 1), (2, 2)$ (spectral radius $2$). -/
def finThreeExampleEdges : Set (Fin 3 × Fin 3) :=
  {(0, 1), (0, 2), (1, 1), (1, 2), (2, 1), (2, 2)}

/-- Homogeneous contraction ratio $r_{u,v} = 1 / 3$ across all pairs on `Fin 3`. -/
def finThreeExampleR : Fin 3 → Fin 3 → ℝ :=
  fun _ _ ↦ (1 : ℝ) / 3

/-- Edge translations placing images inside $J_u = [2u, 2u + 1]$ with positive gap $1 / 3$:
- From `0` ($J_0 = [0, 1]$):
  - $f_{0,1}([2, 3]) = [0, 1/3]$ via $a_{0,1} = -2/3$,
  - $f_{0,2}([4, 5]) = [2/3, 1]$ via $a_{0,2} = -2/3$.
- From `1` ($J_1 = [2, 3]$):
  - $f_{1,1}([2, 3]) = [2, 7/3]$ via $a_{1,1} = 4/3$,
  - $f_{1,2}([4, 5]) = [8/3, 3]$ via $a_{1,2} = 4/3$.
- From `2` ($J_2 = [4, 5]$):
  - $f_{2,1}([2, 3]) = [4, 13/3]$ via $a_{2,1} = 10/3$,
  - $f_{2,2}([4, 5]) = [14/3, 5]$ via $a_{2,2} = 10/3$. -/
def finThreeExampleA : Fin 3 → Fin 3 → ℝ
  | 0, _ => -(2 : ℝ) / 3
  | 1, _ => (4 : ℝ) / 3
  | 2, _ => (10 : ℝ) / 3

private lemma mem_finThreeExampleEdges_iff (u v : Fin 3) :
    (u, v) ∈ finThreeExampleEdges ↔
      (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 1) ∨
        (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 2) := by
  simp [finThreeExampleEdges, Prod.mk.injEq]

/-- The 3-vertex example `(finThreeExampleJ, finThreeExampleEdges, finThreeExampleR,
finThreeExampleA)` is a genuine graph-directed construction in $\mathbb{R}$ satisfying the strong
separation condition. -/
theorem isGraphDirectedConstruction_finThreeExample :
    IsGraphDirectedConstruction finThreeExampleJ finThreeExampleEdges
      finThreeExampleR finThreeExampleA := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    fin_cases u
    · exact ⟨0, 1, by norm_num, rfl⟩
    · exact ⟨2, 3, by norm_num, rfl⟩
    · exact ⟨4, 5, by norm_num, rfl⟩
  · intro u v huv
    rw [Set.disjoint_left]
    intro x hxu hxv
    fin_cases u <;> fin_cases v
    all_goals first
      | exact huv rfl
      | (simp only [finThreeExampleJ, Set.mem_Icc] at hxu hxv; linarith)
  · intro u
    fin_cases u
    · exact ⟨1, by simp [finThreeExampleEdges]⟩
    · exact ⟨1, by simp [finThreeExampleEdges]⟩
    · exact ⟨1, by simp [finThreeExampleEdges]⟩
  · intro u v _
    simp only [finThreeExampleR]
    norm_num
  · intro u v huv
    rintro y ⟨x, hx, rfl⟩
    have huv' : (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 1) ∨
        (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 2) :=
      (mem_finThreeExampleEdges_iff u v).mp huv
    rcases huv' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · simp only [finThreeExampleJ, gdEdgeMap_apply, finThreeExampleR, finThreeExampleA,
          Set.mem_Icc] at hx ⊢
        constructor <;> linarith
  · intro u ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ hne
    have hv_ne : v₁ ≠ v₂ := fun h ↦ hne (Subtype.ext h)
    rw [Set.disjoint_left]
    rintro y ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
    have hv₁' := (mem_finThreeExampleEdges_iff u v₁).mp hv₁
    have hv₂' := (mem_finThreeExampleEdges_iff u v₂).mp hv₂
    rcases hv₁' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hv₂' with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    all_goals first
      | exact hv_ne rfl
      | exact (Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 1) h1).elim
      | exact (Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 2) h1).elim
      | exact (Fin.ne_of_val_ne (by decide : (1 : ℕ) ≠ 0) h1).elim
      | exact (Fin.ne_of_val_ne (by decide : (1 : ℕ) ≠ 2) h1).elim
      | exact (Fin.ne_of_val_ne (by decide : (2 : ℕ) ≠ 0) h1).elim
      | exact (Fin.ne_of_val_ne (by decide : (2 : ℕ) ≠ 1) h1).elim
      | (simp only [finThreeExampleJ, gdEdgeMap_apply, finThreeExampleR, finThreeExampleA,
          Set.mem_Icc] at hx₁ hx₂ heq
         linarith)

/-- The 3-vertex example is not strongly connected, since vertex `0` has in-degree `0` and cannot
be reached from vertex `1`. -/
theorem not_isStronglyConnectedGraph_finThreeExample :
    ¬ IsStronglyConnectedGraph finThreeExampleEdges := by
  intro hsc
  obtain ⟨k, γ, hk, _, hlast, hpath⟩ := hsc 1 0
  have he := hpath (k - 1) (by omega)
  rw [show k - 1 + 1 = k by omega, hlast] at he
  have hprev := γ (k - 1)
  fin_cases hprev <;> simp [finThreeExampleEdges] at he

/-- The Hausdorff dimension of the 3-vertex non-strongly-connected graph-directed attractor is
$\log 2 / \log 3$. -/
theorem dimH_gdAttractor_finThreeExample :
    dimH (gdAttractor finThreeExampleEdges finThreeExampleR finThreeExampleA) =
      ENNReal.ofReal (Real.log 2 / Real.log 3) := by
  have hhom := dimH_gdAttractor_homogeneous isGraphDirectedConstruction_finThreeExample
    (β := 3) (by norm_num) (fun _ _ _ ↦ rfl)
  rw [hhom]
  suffices hroot : Matrix.perronRoot (gdZeroOneAdjMatrix finThreeExampleEdges) = 2 by
    rw [hroot]
  let A_G := gdZeroOneAdjMatrix finThreeExampleEdges
  have hA_nn : ∀ u v : Fin 3, 0 ≤ A_G u v := by
    intro u v
    by_cases h : (u, v) ∈ finThreeExampleEdges <;> simp [A_G, gdZeroOneAdjMatrix, h]
  have hrow_two : ∀ u : Fin 3, ∑ v : Fin 3, A_G u v = 2 := by
    intro u
    rw [Fin.sum_univ_three]
    fin_cases u <;>
      simp [A_G, gdZeroOneAdjMatrix, finThreeExampleEdges] <;> norm_num
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hlt := Matrix.perronRoot_lt_of_pow_rowSum_lt hA_nn Nat.one_pos (M := 2 + ε) fun u ↦ by
      rw [pow_one, hrow_two u]
      linarith
    rw [pow_one] at hlt
    exact hlt.le
  · exact Matrix.le_perronRoot_of_le_rowSum hA_nn (by norm_num) fun u ↦ (hrow_two u).ge

end FinThreeWitness

end Papers.arxiv_1406_3263
