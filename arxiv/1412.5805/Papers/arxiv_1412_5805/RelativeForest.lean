module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Costa, M. Farber, "Random Simplicial
   Complexes", arXiv:1412.5805 (v2), https://arxiv.org/abs/1412.5805. Public domain dedication
   under CC Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_1412_5805.Balanced

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Connected-Component Mediant Reduction and Relative Spanning Forests

Graph-theoretic and simplicial-complex infrastructure for Section 4, Theorem 4.4 of A. Costa and
M. Farber, *Random Simplicial Complexes* (`arXiv:1412.5805v2`, 2015):

- Component-wise mediant reduction of `\mu_i(T)` to connected subcomplexes
  (`exists_connected_subcomplex_densityInvariant_le`).
- Lower bound `\mu_1(T) \ge \mu_1(S)` for connected subcomplexes with at most one edge
  (`densityInvariant_one_le_of_faceCount_one_eq_one`).
- Maximal relative spanning forests `T_U \le S^{(1)}` anchored to a nonempty vertex set `W`
  (`exists_relative_spanning_forest`) and parity lower bounds on edges of an Eulerian graph
  outside `T_U` (`even_degree_sdiff_acyclic_card_ge_three`).

## Main declarations

- `Papers.«arxiv-1412.5805».exists_connected_subcomplex_densityInvariant_le`
- `Papers.«arxiv-1412.5805».faceCount_two_eq_zero_of_faceCount_one_le_one`
- `Papers.«arxiv-1412.5805».densityInvariant_one_le_of_faceCount_one_eq_one`
- `Papers.«arxiv-1412.5805».exists_relative_spanning_forest`
- `Papers.«arxiv-1412.5805».even_degree_sdiff_acyclic_card_ge_three`
- `Papers.«arxiv-1412.5805».symToFin`, `Papers.«arxiv-1412.5805».symToFin_injective`
-/

open scoped BigOperators

namespace Papers.arxiv_1412_5805

@[expose] public section

section RelativeForest

/-! ### 1. Component-wise mediant reduction to connected subcomplexes -/

private lemma mediant_exists_ge {α : Type*} (s : Finset α) (a b : α → ℕ)
    (ha_pos : 0 < ∑ x ∈ s, a x) :
    ∃ x ∈ s, 0 < a x ∧
      (b x : ℝ) / (a x : ℝ) ≤ ((∑ y ∈ s, b y : ℕ) : ℝ) / ((∑ y ∈ s, a y : ℕ) : ℝ) := by
  by_contra hnot
  push Not at hnot
  have hsum_a_pos : (0 : ℝ) < ((∑ y ∈ s, a y : ℕ) : ℝ) := Nat.cast_pos.mpr ha_pos
  have hterm_le : ∀ x ∈ s,
      ((∑ y ∈ s, b y : ℕ) : ℝ) * (a x : ℝ) ≤ (b x : ℝ) * ((∑ y ∈ s, a y : ℕ) : ℝ) := by
    intro x hx
    by_cases hax : a x = 0
    · rw [hax]
      simp only [Nat.cast_zero, mul_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · have hax_pos : (0 : ℝ) < (a x : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hax)
      have hlt := hnot x hx (Nat.pos_of_ne_zero hax)
      rw [div_lt_div_iff₀ hsum_a_pos hax_pos] at hlt
      exact hlt.le
  obtain ⟨x₀, hx₀, hax₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha_pos.ne'
  have hax₀_pos : 0 < a x₀ := Nat.pos_of_ne_zero hax₀_ne
  have hax₀_r : (0 : ℝ) < (a x₀ : ℝ) := Nat.cast_pos.mpr hax₀_pos
  have hstrict :
      ((∑ y ∈ s, b y : ℕ) : ℝ) * (a x₀ : ℝ) < (b x₀ : ℝ) * ((∑ y ∈ s, a y : ℕ) : ℝ) := by
    have hlt := hnot x₀ hx₀ hax₀_pos
    rw [div_lt_div_iff₀ hsum_a_pos hax₀_r] at hlt
    exact hlt
  have hsum_lt :
      ∑ x ∈ s, ((∑ y ∈ s, b y : ℕ) : ℝ) * (a x : ℝ) <
        ∑ x ∈ s, (b x : ℝ) * ((∑ y ∈ s, a y : ℕ) : ℝ) :=
    Finset.sum_lt_sum hterm_le ⟨x₀, hx₀, hstrict⟩
  rw [← Finset.mul_sum, ← Finset.sum_mul] at hsum_lt
  have hcast_a : (∑ x ∈ s, (a x : ℝ)) = ((∑ y ∈ s, a y : ℕ) : ℝ) := by simp
  have hcast_b : (∑ x ∈ s, (b x : ℝ)) = ((∑ y ∈ s, b y : ℕ) : ℝ) := by simp
  rw [hcast_a, hcast_b] at hsum_lt
  linarith

/-- The connected-component subcomplex of `T` supported on
`C : T.oneSkeleton.ConnectedComponent`. -/
def componentSubcomplex {ι : Type*} (T : PreAbstractSimplicialComplex ι)
    (C : T.oneSkeleton.ConnectedComponent) : PreAbstractSimplicialComplex ι :=
  inducedSubcomplex T {v : ι | T.oneSkeleton.connectedComponentMk v = C}

/-- Each connected-component subcomplex is a subcomplex of `T`. -/
theorem componentSubcomplex_le {ι : Type*} (T : PreAbstractSimplicialComplex ι)
    (C : T.oneSkeleton.ConnectedComponent) :
    componentSubcomplex T C ≤ T :=
  fun _ hσ ↦ hσ.1

private lemma mem_componentSubcomplex_iff_unique {ι : Type*}
    {T : PreAbstractSimplicialComplex ι} {σ : Finset ι} (hσ : σ ∈ T) :
    ∃! C : T.oneSkeleton.ConnectedComponent, σ ∈ componentSubcomplex T C := by
  classical
  obtain ⟨v₀, hv₀⟩ := (T.isRelLowerSet_faces hσ).1
  refine ⟨T.oneSkeleton.connectedComponentMk v₀, ⟨hσ, fun u hu ↦ ?_⟩, fun C hC ↦ ?_⟩
  · have hu' : u ∈ σ := Finset.mem_coe.mp hu
    by_cases huv : u = v₀
    · simp [huv]
    · have hedge : ({u, v₀} : Finset ι) ∈ T :=
        (T.isRelLowerSet_faces hσ).2
          (Finset.insert_subset_iff.mpr ⟨hu', Finset.singleton_subset_iff.mpr hv₀⟩)
          (Finset.insert_nonempty u {v₀})
      have hadj : T.oneSkeleton.Adj u v₀ :=
        PreAbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨huv, hedge⟩
      exact SimpleGraph.ConnectedComponent.sound hadj.reachable
  · have hv₀_coe : v₀ ∈ (σ : Set ι) := Finset.mem_coe.mpr hv₀
    exact (hC.2 hv₀_coe).symm

/-- Each `k`-face count of `T` splits as the sum over connected components of `T.oneSkeleton`. -/
theorem faceCount_eq_sum_componentSubcomplex {ι : Type*} [Fintype ι]
    (T : PreAbstractSimplicialComplex ι) (k : ℕ) :
    T.faceCount k =
      ∑ C : T.oneSkeleton.ConnectedComponent, (componentSubcomplex T C).faceCount k := by
  classical
  let F : Finset (Finset ι) := Finset.univ.filter fun σ ↦ σ ∈ T ∧ σ.card = k + 1
  have hF : T.faceCount k = F.card := by
    rw [PreAbstractSimplicialComplex.faceCount_def, ← Set.ncard_coe_finset]
    congr 1; ext σ; simp [F]
  have hFc : ∀ C : T.oneSkeleton.ConnectedComponent,
      (componentSubcomplex T C).faceCount k =
        (F.filter fun σ ↦ σ ∈ componentSubcomplex T C).card := by
    intro C
    rw [PreAbstractSimplicialComplex.faceCount_def, ← Set.ncard_coe_finset]
    congr 1; ext σ
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, F]
    exact ⟨fun ⟨hC, hc⟩ ↦ ⟨⟨hC.1, hc⟩, hC⟩, fun ⟨⟨_, hc⟩, hC⟩ ↦ ⟨hC, hc⟩⟩
  rw [hF]
  simp_rw [hFc]
  have hpart : F = Finset.univ.biUnion fun C : T.oneSkeleton.ConnectedComponent ↦
      F.filter fun σ ↦ σ ∈ componentSubcomplex T C := by
    ext σ
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    refine ⟨fun hσ ↦ ?_, fun ⟨_, hσ, _⟩ ↦ hσ⟩
    obtain ⟨hσT, _⟩ := (Finset.mem_filter.mp hσ).2
    obtain ⟨C, hC, _⟩ := mem_componentSubcomplex_iff_unique hσT
    exact ⟨C, hσ, hC⟩
  conv_lhs => rw [hpart]
  refine Finset.card_biUnion fun C₁ _ C₂ _ hne ↦ Finset.disjoint_left.mpr fun σ h1 h2 ↦ ?_
  have h1' := Finset.mem_filter.mp h1
  have h2' := Finset.mem_filter.mp h2
  obtain ⟨_, _, huniq⟩ := mem_componentSubcomplex_iff_unique h1'.2.1
  have hm₁ : σ ∈ componentSubcomplex T C₁ := ⟨h1'.2.1, h1'.2.2⟩
  have hm₂ : σ ∈ componentSubcomplex T C₂ := ⟨h1'.2.1, h2'.2.2⟩
  exact hne ((huniq C₁ hm₁).trans (huniq C₂ hm₂).symm)

private lemma walk_in_componentSubcomplex {ι : Type*}
    {T : PreAbstractSimplicialComplex ι} {C : T.oneSkeleton.ConnectedComponent}
    {u v : ι} (hu : T.oneSkeleton.connectedComponentMk u = C) (p : T.oneSkeleton.Walk u v) :
    (componentSubcomplex T C).oneSkeleton.Reachable u v := by
  classical
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hadj p ih =>
    have hb : T.oneSkeleton.connectedComponentMk b = C :=
      (SimpleGraph.ConnectedComponent.sound hadj.reachable).symm.trans hu
    obtain ⟨hab, hedge⟩ := PreAbstractSimplicialComplex.oneSkeleton_adj.mp hadj
    have hedgeC : ({a, b} : Finset ι) ∈ componentSubcomplex T C := by
      refine ⟨hedge, fun x hx ↦ ?_⟩
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hu
      · exact hb
    have hadjC : (componentSubcomplex T C).oneSkeleton.Adj a b :=
      PreAbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨hab, hedgeC⟩
    exact hadjC.reachable.trans (ih hb)

/-- Mediant reduction: if `f_i(T) > 0` (`i \ge 1`), some connected component `T' \le T` has
`f_0(T') > 0`, `f_i(T') > 0`, and `\mu_i(T') \le \mu_i(T)`. -/
theorem exists_connected_subcomplex_densityInvariant_le {ι : Type*} [Finite ι]
    {T : PreAbstractSimplicialComplex ι} {i : ℕ} (hi : 1 ≤ i) (hTi : 0 < T.faceCount i) :
    ∃ T' : PreAbstractSimplicialComplex ι,
      T' ≤ T ∧ 0 < T'.faceCount 0 ∧ 0 < T'.faceCount i ∧
      (∀ u ∈ T'.vertices, ∀ v ∈ T'.vertices, T'.oneSkeleton.Reachable u v) ∧
      densityInvariant T' i ≤ densityInvariant T i := by
  let _ := Fintype.ofFinite ι
  classical
  have hsum_pos : 0 < ∑ C : T.oneSkeleton.ConnectedComponent,
      (componentSubcomplex T C).faceCount i := by
    rw [← faceCount_eq_sum_componentSubcomplex]; exact hTi
  obtain ⟨C, _, hCi_pos, hle⟩ := mediant_exists_ge Finset.univ
    (fun C : T.oneSkeleton.ConnectedComponent ↦ (componentSubcomplex T C).faceCount i)
    (fun C : T.oneSkeleton.ConnectedComponent ↦ (componentSubcomplex T C).faceCount 0)
    hsum_pos
  rw [← faceCount_eq_sum_componentSubcomplex, ← faceCount_eq_sum_componentSubcomplex] at hle
  have hC0_pos : 0 < (componentSubcomplex T C).faceCount 0 := by
    rw [PreAbstractSimplicialComplex.faceCount_def] at hCi_pos ⊢
    obtain ⟨σ, hσC, hcσ⟩ := Set.nonempty_of_ncard_ne_zero hCi_pos.ne'
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < σ.card)
    have hvC : ({v} : Finset ι) ∈ componentSubcomplex T C :=
      ((componentSubcomplex T C).isRelLowerSet_faces hσC).2
        (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨{v}, hvC, Finset.card_singleton v⟩
  refine ⟨componentSubcomplex T C, componentSubcomplex_le T C, hC0_pos, hCi_pos, ?_, ?_⟩
  · intro u hu v hv
    rw [PreAbstractSimplicialComplex.mem_vertices] at hu hv
    have hu_mem : u ∈ (({u} : Finset ι) : Set ι) :=
      Finset.mem_coe.mpr (Finset.mem_singleton_self u)
    have hv_mem : v ∈ (({v} : Finset ι) : Set ι) :=
      Finset.mem_coe.mpr (Finset.mem_singleton_self v)
    have hCu : T.oneSkeleton.connectedComponentMk u = C := hu.2 hu_mem
    have hCv : T.oneSkeleton.connectedComponentMk v = C := hv.2 hv_mem
    obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (hCu.trans hCv.symm)
    exact walk_in_componentSubcomplex hCu p
  · rw [densityInvariant_def, densityInvariant_def, ite_eq_right hCi_pos.ne',
      ite_eq_right hTi.ne', EReal.coe_le_coe_iff]
    exact hle

/-! ### 2. Connected subcomplexes with at most one edge -/

/-- A simplicial complex with `f_1(T) \le 1` contains no `2`-simplices (`f_2(T) = 0`). -/
theorem faceCount_two_eq_zero_of_faceCount_one_le_one {ι : Type*} [Finite ι]
    {T : PreAbstractSimplicialComplex ι} (hT1 : T.faceCount 1 ≤ 1) :
    T.faceCount 2 = 0 := by
  classical
  by_contra hne
  rw [PreAbstractSimplicialComplex.faceCount_def] at hne
  obtain ⟨τ, hτT, hcτ⟩ := Set.nonempty_of_ncard_ne_zero hne
  have hsub : ((τ.powersetCard 2 : Finset (Finset ι)) : Set (Finset ι)) ⊆
      {e : Finset ι | e ∈ T ∧ e.card = 2} := by
    intro e he
    rw [Finset.mem_coe, Finset.mem_powersetCard] at he
    exact ⟨(T.isRelLowerSet_faces hτT).2 he.1 (Finset.card_pos.mp (by omega)), he.2⟩
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_coe_finset, Finset.card_powersetCard, hcτ,
    ← PreAbstractSimplicialComplex.faceCount_def] at hle
  norm_num at hle
  omega

/-- A connected simplicial complex with a single edge (`f_1(T) = 1`) has exactly two vertices. -/
theorem faceCount_zero_eq_two_of_connected_faceCount_one_eq_one {ι : Type*} [Finite ι]
    {T : PreAbstractSimplicialComplex ι}
    (hTconn : ∀ u ∈ T.vertices, ∀ v ∈ T.vertices, T.oneSkeleton.Reachable u v)
    (hT1 : T.faceCount 1 = 1) :
    T.faceCount 0 = 2 := by
  classical
  have hT1_ne : {e : Finset ι | e ∈ T ∧ e.card = 2}.ncard ≠ 0 := by
    rw [← PreAbstractSimplicialComplex.faceCount_def]; omega
  obtain ⟨e, heT, hce⟩ := Set.nonempty_of_ncard_ne_zero hT1_ne
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hce
  have huT : u ∈ T.vertices :=
    PreAbstractSimplicialComplex.mem_vertices_of_mem heT (by simp)
  have hvT : v ∈ T.vertices :=
    PreAbstractSimplicialComplex.mem_vertices_of_mem heT (by simp)
  have hvert_eq : T.vertices = ({u, v} : Set ι) := by
    ext w
    refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
    · obtain ⟨p⟩ := hTconn u huT w hw
      have hp_mem : ∀ {x y : ι} (q : T.oneSkeleton.Walk x y),
          x ∈ ({u, v} : Finset ι) → y ∈ ({u, v} : Finset ι) := by
        intro x y q hx
        induction q with
        | nil => exact hx
        | @cons a b c hadj q ih =>
          obtain ⟨hab, habT⟩ := PreAbstractSimplicialComplex.oneSkeleton_adj.mp hadj
          have hpair_eq : ({a, b} : Finset ι) = {u, v} := by
            have hle := Set.ncard_le_ncard
              (Set.insert_subset (show ({a, b} : Finset ι) ∈ {e : Finset ι | e ∈ T ∧ e.card = 2}
                from ⟨habT, Finset.card_pair hab⟩)
                (Set.singleton_subset_iff.mpr
                  (show ({u, v} : Finset ι) ∈ {e : Finset ι | e ∈ T ∧ e.card = 2}
                    from ⟨heT, Finset.card_pair huv⟩)))
              (Set.toFinite _)
            rw [← PreAbstractSimplicialComplex.faceCount_def, hT1] at hle
            by_contra hne_pair
            rw [Set.ncard_pair hne_pair] at hle
            omega
          have hb : b ∈ ({u, v} : Finset ι) := hpair_eq ▸ by simp
          exact ih hb
      simpa using hp_mem p (by simp)
    · rcases hw with rfl | rfl
      · exact huT
      · exact hvT
  have hset0 : {σ : Finset ι | σ ∈ T ∧ σ.card = 1} =
      (({{u}, {v}} : Finset (Finset ι)) : Set (Finset ι)) := by
    ext σ
    simp only [Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    refine ⟨fun ⟨hσT, hcσ⟩ ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hcσ
      have hw : w ∈ T.vertices := PreAbstractSimplicialComplex.mem_vertices.mpr hσT
      rw [hvert_eq] at hw
      rcases hw with rfl | rfl <;> simp
    · rcases h with rfl | rfl
      · exact ⟨PreAbstractSimplicialComplex.mem_vertices.mp huT, Finset.card_singleton u⟩
      · exact ⟨PreAbstractSimplicialComplex.mem_vertices.mp hvT, Finset.card_singleton v⟩
  rw [PreAbstractSimplicialComplex.faceCount_def, hset0, Set.ncard_coe_finset,
    Finset.card_pair (by intro h; exact huv (Finset.singleton_injective h))]

/-- For any closed surface `S` and connected `T` with `f_1(T) = 1`, `\mu_1(S) \le 2/3 \le 2 =
\mu_1(T)`. -/
theorem densityInvariant_one_le_of_faceCount_one_eq_one {ι : Type*}
    {S : AbstractSimplicialComplex ι} (hS : S.IsClosedSurfaceTriangulation)
    {T : PreAbstractSimplicialComplex ι}
    (hTconn : ∀ u ∈ T.vertices, ∀ v ∈ T.vertices, T.oneSkeleton.Reachable u v)
    (hT1 : T.faceCount 1 = 1) :
    densityInvariant S.toPreAbstractSimplicialComplex 1 ≤ densityInvariant T 1 := by
  have _ : Finite ι := hS.isSurfaceTriangulation.finite
  have hT0 : T.faceCount 0 = 2 :=
    faceCount_zero_eq_two_of_connected_faceCount_one_eq_one hTconn hT1
  have h4 : 4 ≤ S.faceCount 0 := by
    rw [S.faceCount_zero_eq_natCard]; exact hS.four_le_natCard
  have hchi_le : S.eulerChar ≤ 2 := hS.eulerChar_le_two
  have hf1_eq : (S.faceCount 1 : ℤ) = 3 * (S.faceCount 0 : ℤ) - 3 * S.eulerChar :=
    hS.faceCount_one_eq
  have hf1_ge : 6 ≤ S.faceCount 1 := by omega
  rw [closedSurface_densityInvariant_one hS, densityInvariant_def, ite_eq_right (by omega),
    hT0, hT1, EReal.coe_le_coe_iff]
  have hchi_r : (S.eulerChar : ℝ) ≤ 2 := by exact_mod_cast hchi_le
  have hf1_r : (6 : ℝ) ≤ (S.faceCount 1 : ℝ) := by exact_mod_cast hf1_ge
  have hdiv : (S.eulerChar : ℝ) / (S.faceCount 1 : ℝ) ≤ 2 / 6 := by
    calc
      (S.eulerChar : ℝ) / (S.faceCount 1 : ℝ)
        ≤ 2 / (S.faceCount 1 : ℝ) := div_le_div_of_nonneg_right hchi_r (by linarith)
      _ ≤ 2 / 6 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hf1_r
  push_cast
  linarith

/-! ### 3. Relative spanning forest and graph-parity boundary lower bound -/

/-- For a closed surface triangulation `S` and nonempty vertex subset `W`, there exists an acyclic
subgraph `T_U \le S^{(1)}` with `|E(T_U)| = |V(S) \setminus W|` such that every component of `T_U`
meets `W` in a unique vertex. -/
theorem exists_relative_spanning_forest {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : AbstractSimplicialComplex ι} (hS : S.IsClosedSurfaceTriangulation)
    (W : Finset ι) (hW : W.Nonempty) :
    ∃ T_U : SimpleGraph ι,
      T_U ≤ S.oneSkeleton ∧
      T_U.IsAcyclic ∧
      (∀ u v : ι, T_U.Reachable u v → u ∈ W → v ∈ W → u = v) ∧
      T_U.edgeSet.ncard = (Finset.univ \ W).card ∧
      (∀ u v : ι, T_U.Adj u v → ¬ (u ∈ W ∧ v ∈ W)) := by
  classical
  let P : SimpleGraph ι → Prop := fun G ↦
    G ≤ S.oneSkeleton ∧ G.IsAcyclic ∧ ∀ u v : ι, G.Reachable u v → u ∈ W → v ∈ W → u = v
  let valid : Finset (SimpleGraph ι) := Finset.univ.filter P
  have hbot : (⊥ : SimpleGraph ι) ∈ valid := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, bot_le, ?_, fun u v hreach _ _ ↦ ?_⟩
    · intro v c hc
      exact absurd hc.ne_bot (by simp)
    · rw [SimpleGraph.reachable_iff_reflTransGen] at hreach
      induction hreach with
      | refl => rfl
      | tail _ hadj _ => exact False.elim hadj
  obtain ⟨T_U, hTU_mem, hTU_max⟩ :=
    Finset.exists_max_image valid (fun G ↦ G.edgeSet.ncard) ⟨⊥, hbot⟩
  obtain ⟨hTU_le, hTU_acyc, hTU_W⟩ := (Finset.mem_filter.mp hTU_mem).2
  have hreach_W : ∀ x : ι, ∃ w ∈ W, T_U.Reachable x w := by
    intro x
    by_contra hno
    push Not at hno
    let R : Set ι := {z : ι | T_U.Reachable x z}
    obtain ⟨w₀, hw₀⟩ := hW
    have hw₀_not : w₀ ∉ R := fun h ↦ hno w₀ hw₀ h
    obtain ⟨p⟩ := hS.isSurfaceTriangulation.oneSkeleton_connected x w₀
    have hstep : ∀ {a b : ι} (q : S.oneSkeleton.Walk a b),
        a ∈ R → b ∉ R → ∃ u v : ι, u ∈ R ∧ v ∉ R ∧ S.oneSkeleton.Adj u v := by
      intro a b q ha hb
      induction q with
      | nil => exact (hb ha).elim
      | @cons u v z hadj q ih =>
        by_cases hv : v ∈ R
        · exact ih hv hb
        · exact ⟨u, v, ha, hv, hadj⟩
    obtain ⟨u, v, huR, hvR, hadjS⟩ := hstep p (SimpleGraph.Reachable.refl x) hw₀_not
    have hnreach : ¬ T_U.Reachable u v := fun h ↦ hvR (huR.trans h)
    let T_U' : SimpleGraph ι := T_U ⊔ SimpleGraph.edge u v
    have hTU'_le : T_U' ≤ S.oneSkeleton := by
      refine sup_le hTU_le fun a b hab ↦ ?_
      rw [SimpleGraph.edge_adj] at hab
      rcases hab with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
      · exact hadjS
      · exact hadjS.symm
    have hTU'_acyc : T_U'.IsAcyclic := hTU_acyc.sup_edge_of_not_reachable hnreach
    have hTU'_W : ∀ a b : ι, T_U'.Reachable a b → a ∈ W → b ∈ W → a = b := by
      intro a b hreach haW hbW
      obtain ⟨q⟩ := hreach
      have hq_decomp : ∀ {c d : ι} (q' : T_U'.Walk c d),
          T_U.Reachable c d ∨ (T_U.Reachable c u ∧ T_U.Reachable v d) ∨
            (T_U.Reachable c v ∧ T_U.Reachable u d) := by
        intro c d q'
        induction q' with
        | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
        | @cons p₁ p₂ p₃ hadj' q' ih =>
          rcases hadj' with h1 | h2
          · rcases ih with h | ⟨hcu, hvd⟩ | ⟨hcv, hud⟩
            · exact Or.inl (h1.reachable.trans h)
            · exact Or.inr (Or.inl ⟨h1.reachable.trans hcu, hvd⟩)
            · exact Or.inr (Or.inr ⟨h1.reachable.trans hcv, hud⟩)
          · rw [SimpleGraph.edge_adj] at h2
            rcases h2 with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
            · rcases ih with h | ⟨hvu, _⟩ | ⟨_, hud⟩
              · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h⟩)
              · exact absurd hvu.symm hnreach
              · exact Or.inl hud
            · rcases ih with h | ⟨_, hvd⟩ | ⟨huv, _⟩
              · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h⟩)
              · exact Or.inl hvd
              · exact absurd huv hnreach
      have ha_not_u : ¬ T_U.Reachable a u := fun hau ↦ hno a haW (huR.trans hau.symm)
      have hb_not_u : ¬ T_U.Reachable u b := fun hub ↦ hno b hbW (huR.trans hub)
      have hab_TU : T_U.Reachable a b := by
        rcases hq_decomp q with h | ⟨hau, _⟩ | ⟨_, hub⟩
        · exact h
        · exact absurd hau ha_not_u
        · exact absurd hub hb_not_u
      exact hTU_W a b hab_TU haW hbW
    have hTU'_valid : T_U' ∈ valid :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTU'_le, hTU'_acyc, hTU'_W⟩
    have hedge_eq : T_U'.edgeSet = insert s(u, v) T_U.edgeSet := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        simp only [T_U', SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_edge, Set.mem_union,
          SimpleGraph.mem_edgeSet, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff,
          Sym2.mem_diagSet]
        refine ⟨?_, ?_⟩
        · rintro (h1 | ⟨h2, _⟩)
          · exact Or.inr h1
          · exact Or.inl h2
        · rintro (h | h1)
          · exact Or.inr ⟨h, h ▸ (show ¬ s(u, v).IsDiag from hadjS.ne)⟩
          · exact Or.inl h1
    have hcard_lt : T_U.edgeSet.ncard < T_U'.edgeSet.ncard := by
      rw [hedge_eq, Set.ncard_insert_of_notMem
        (fun (h : s(u, v) ∈ T_U.edgeSet) ↦ hnreach h.reachable) (Set.toFinite _)]
      exact Nat.lt_succ_self _
    have hmax := hTU_max T_U' hTU'_valid
    exact not_lt_of_ge hmax hcard_lt
  have hcomp_card : W.card = Fintype.card T_U.ConnectedComponent := by
    rw [← Fintype.card_coe W]
    refine Fintype.card_of_bijective (f := fun w : W ↦ T_U.connectedComponentMk w.1) ⟨?_, ?_⟩
    · intro w₁ w₂ heq
      exact Subtype.ext (hTU_W w₁.1 w₂.1 (SimpleGraph.ConnectedComponent.exact heq) w₁.2 w₂.2)
    · intro C
      obtain ⟨x, hxC⟩ := C.nonempty_supp
      obtain ⟨w, hwW, hx_w⟩ := hreach_W x
      refine ⟨⟨w, hwW⟩, ?_⟩
      exact (SimpleGraph.ConnectedComponent.sound hx_w.symm).trans
        ((C.mem_supp_iff x).mp hxC)
  have hacyc_card :
      T_U.edgeSet.ncard + Fintype.card T_U.ConnectedComponent = Fintype.card ι := by
    have h := hTU_acyc.ncard_edgeSet_add_card_connectedComponent
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
    exact h
  have hU_card : (Finset.univ \ W).card + W.card = Fintype.card ι := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ W), Finset.card_univ]
  refine ⟨T_U, hTU_le, hTU_acyc, hTU_W, by omega, fun u v hadj ⟨huW, hvW⟩ ↦ ?_⟩
  exact T_U.loopless.irrefl u (by have h := hTU_W u v hadj.reachable huW hvW; rwa [← h] at hadj)

private lemma acyclic_even_degree_false {ι : Type*} [Fintype ι]
    {H : SimpleGraph ι} [DecidableRel H.Adj] (hacyc : H.IsAcyclic) (hne : ∃ u v, H.Adj u v)
    (heven : ∀ v : ι, Even (H.degree v)) : False := by
  classical
  obtain ⟨u, v, huv⟩ := hne
  let C := H.connectedComponentMk u
  have huC : u ∈ C.supp := (C.mem_supp_iff u).mpr rfl
  have hvC : v ∈ C.supp :=
    (C.mem_supp_iff v).mpr (SimpleGraph.ConnectedComponent.eq.mpr huv.symm.reachable)
  have _ : Nontrivial C.supp := ⟨⟨u, huC⟩, ⟨v, hvC⟩, fun heq ↦
    H.loopless.irrefl u (by have h' : u = v := congrArg Subtype.val heq; rwa [← h'] at huv)⟩
  obtain ⟨x, hxdeg⟩ := (hacyc.isTree_connectedComponent C).exists_vert_degree_one_of_nontrivial
  have hdeg_same : C.toSimpleGraph.degree x = H.degree x.1 := by
    simp only [SimpleGraph.degree]
    refine Finset.card_bij (fun y _ ↦ y.1)
      (fun y hy ↦ (H.mem_neighborFinset x.1 y.1).mpr
        ((C.toSimpleGraph.mem_neighborFinset x y).mp hy))
      (fun _ _ _ _ heq ↦ Subtype.ext heq) (fun w hw ↦ ?_)
    have hwH : H.Adj x.1 w := (H.mem_neighborFinset x.1 w).mp hw
    have hwC : w ∈ C.supp := (C.mem_supp_iff w).mpr
      ((SimpleGraph.ConnectedComponent.eq.mpr hwH.symm.reachable).trans
        ((C.mem_supp_iff x.1).mp x.2))
    exact ⟨⟨w, hwC⟩, (C.toSimpleGraph.mem_neighborFinset x ⟨w, hwC⟩).mpr hwH, rfl⟩
  have := Nat.even_iff.mp (heven x.1)
  rw [hdeg_same] at hxdeg
  omega

private lemma exists_other_reachable_odd_degree {ι : Type*} [Fintype ι]
    (H : SimpleGraph ι) [DecidableRel H.Adj] {x : ι} (hx : Odd (H.degree x)) :
    ∃ y : ι, y ≠ x ∧ H.Reachable x y ∧ Odd (H.degree y) := by
  classical
  let C := H.connectedComponentMk x
  have hxC : x ∈ C.supp := (C.mem_supp_iff x).mpr rfl
  have hdeg_same : ∀ v : C.supp, C.toSimpleGraph.degree v = H.degree v.1 := by
    intro v
    simp only [SimpleGraph.degree]
    refine Finset.card_bij (fun y _ ↦ y.1)
      (fun y hy ↦ (H.mem_neighborFinset v.1 y.1).mpr
        ((C.toSimpleGraph.mem_neighborFinset v y).mp hy))
      (fun _ _ _ _ heq ↦ Subtype.ext heq) (fun w hw ↦ ?_)
    have hwH : H.Adj v.1 w := (H.mem_neighborFinset v.1 w).mp hw
    have hwC : w ∈ C.supp := (C.mem_supp_iff w).mpr
      ((SimpleGraph.ConnectedComponent.eq.mpr hwH.symm.reachable).trans
        ((C.mem_supp_iff v.1).mp v.2))
    exact ⟨⟨w, hwC⟩, (C.toSimpleGraph.mem_neighborFinset v ⟨w, hwC⟩).mpr hwH, rfl⟩
  have heven_sum : Even (∑ v : C.supp, H.degree v.1) := by
    simp_rw [← hdeg_same]
    have hsum2 : ∑ v : C.supp, C.toSimpleGraph.degree v = 2 * C.toSimpleGraph.edgeFinset.card :=
      C.toSimpleGraph.sum_degrees_eq_twice_card_edges
    rw [hsum2]
    exact even_two_mul _
  by_contra hno
  push Not at hno
  have hall_even : ∀ v : C.supp, v ≠ (⟨x, hxC⟩ : C.supp) → Even (H.degree v.1) := by
    intro v hv
    have hv_ne : v.1 ≠ x := fun h ↦ hv (Subtype.ext h)
    have hv_reach : H.Reachable x v.1 :=
      SimpleGraph.ConnectedComponent.exact ((C.mem_supp_iff v.1).mp v.2).symm
    exact hno v.1 hv_ne hv_reach
  have hsum_split : ∑ v : C.supp, H.degree v.1 =
      H.degree x + ∑ v ∈ Finset.univ.erase (⟨x, hxC⟩ : C.supp), H.degree v.1 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨x, hxC⟩ : C.supp))]
  have hrest_even : Even (∑ v ∈ Finset.univ.erase (⟨x, hxC⟩ : C.supp), H.degree v.1) := by
    have haux : ∀ s : Finset C.supp, (∀ v ∈ s, Even (H.degree v.1)) →
        Even (∑ v ∈ s, H.degree v.1) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s ha ih =>
        intro hall
        rw [Finset.sum_insert ha]
        exact (hall a (Finset.mem_insert_self a s)).add
          (ih fun v hv ↦ hall v (Finset.mem_insert_of_mem hv))
    exact haux _ fun v hv ↦ hall_even v (Finset.ne_of_mem_erase hv)
  rw [hsum_split] at heven_sum
  have hodd_sum : Odd (H.degree x + ∑ v ∈ Finset.univ.erase (⟨x, hxC⟩ : C.supp), H.degree v.1) :=
    hx.add_even hrest_even
  exact Nat.not_even_iff_odd.mpr hodd_sum heven_sum

private lemma degree_deleteEdges_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (E : Finset (Sym2 ι)) (v : ι) :
    (G.deleteEdges (E : Set (Sym2 ι))).degree v +
      (E.filter fun e ↦ e ∈ G.edgeFinset ∧ v ∈ e).card = G.degree v := by
  classical
  have hcard_inc : (E.filter fun e ↦ e ∈ G.edgeFinset ∧ v ∈ e).card =
      ((G.neighborFinset v).filter fun u ↦ s(v, u) ∈ E).card := by
    refine Finset.card_bij (fun e he ↦ ?_) (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ heq ↦ ?_)
      (fun u hu ↦ ?_)
    · have hv : v ∈ e := (Finset.mem_filter.mp he).2.2
      exact Sym2.Mem.other hv
    · obtain ⟨_, heG, hv⟩ := Finset.mem_filter.mp he
      have hadj : G.Adj v (Sym2.Mem.other hv) := by
        rw [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset]
        rwa [Sym2.other_spec hv]
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Sym2.other_spec hv]
      exact ⟨hadj, (Finset.mem_filter.mp he).1⟩
    · obtain ⟨_, _, hv₁⟩ := Finset.mem_filter.mp he₁
      obtain ⟨_, _, hv₂⟩ := Finset.mem_filter.mp he₂
      rw [← Sym2.other_spec hv₁, ← Sym2.other_spec hv₂, heq]
    · obtain ⟨hadj, huE⟩ := Finset.mem_filter.mp hu
      have hadj' : G.Adj v u := (G.mem_neighborFinset v u).mp hadj
      refine ⟨s(v, u), Finset.mem_filter.mpr ⟨huE, SimpleGraph.mem_edgeFinset.mpr hadj',
        Sym2.mem_mk_left v u⟩, ?_⟩
      have hother := Sym2.other_spec (Sym2.mem_mk_left v u)
      have hu_mem : u ∈ s(v, Sym2.Mem.other (Sym2.mem_mk_left v u)) := by
        rw [hother]; exact Sym2.mem_mk_right v u
      simp only [Sym2.mem_iff, hadj'.ne.symm, false_or] at hu_mem
      exact hu_mem.symm
  rw [hcard_inc, SimpleGraph.degree, SimpleGraph.degree]
  have hdel_eq : (G.deleteEdges (E : Set (Sym2 ι))).neighborFinset v =
      (G.neighborFinset v).filter fun u ↦ s(v, u) ∉ E := by
    ext u
    simp [SimpleGraph.deleteEdges_adj]
  rw [hdel_eq]
  have hsum : ∑ u ∈ G.neighborFinset v,
      ((if s(v, u) ∉ E then 1 else 0) + (if s(v, u) ∈ E then 1 else 0)) =
      (G.neighborFinset v).card := by
    trans ∑ _u ∈ G.neighborFinset v, 1
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      split_ifs <;> omega
    · simp
  rw [Finset.sum_add_distrib, ← Finset.card_filter, ← Finset.card_filter] at hsum
  exact hsum

/-- Any nonempty even-degree graph `B_K` whose edges outside an acyclic forest `T_U` have both
endpoints in `W` (where each component of `T_U` contains at most one vertex of `W`) must have at
least three edges outside `T_U`. -/
theorem even_degree_sdiff_acyclic_card_ge_three {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B_K T_U : SimpleGraph ι} [DecidableRel B_K.Adj] [DecidableRel T_U.Adj] {W : Finset ι}
    (hne : ∃ u v, B_K.Adj u v)
    (heven : ∀ v : ι, Even (B_K.degree v))
    (hacyc : T_U.IsAcyclic)
    (hTW : ∀ u v : ι, T_U.Reachable u v → u ∈ W → v ∈ W → u = v)
    (hBout_W : ∀ u v : ι, B_K.Adj u v → ¬ T_U.Adj u v → u ∈ W ∧ v ∈ W) :
    3 ≤ (B_K.edgeFinset \ T_U.edgeFinset).card := by
  let B_out : Finset (Sym2 ι) := B_K.edgeFinset \ T_U.edgeFinset
  change 3 ≤ B_out.card
  by_contra hlt3
  have hB_lt3 : B_out.card < 3 := Nat.lt_of_not_le hlt3
  have hH_le : B_K.deleteEdges (B_out : Set (Sym2 ι)) ≤ T_U := by
    intro u v hadj
    rw [SimpleGraph.deleteEdges_adj, Finset.mem_coe, Finset.mem_sdiff,
      SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset] at hadj
    by_contra hnotT
    exact hadj.2 ⟨hadj.1, hnotT⟩
  by_cases h0 : B_out.card = 0
  · have hemp : B_out = ∅ := Finset.card_eq_zero.mp h0
    have hBK_le : B_K ≤ T_U := by
      simpa [hemp] using hH_le
    exact acyclic_even_degree_false (hacyc.anti hBK_le) hne heven
  · have hpos : 0 < B_out.card := Nat.pos_of_ne_zero h0
    obtain ⟨e₁, he₁⟩ := Finset.card_pos.mp hpos
    induction e₁ using Sym2.ind with
    | _ x₁ y₁ =>
      obtain ⟨hBK1, hnotT1⟩ := Finset.mem_sdiff.mp he₁
      rw [SimpleGraph.mem_edgeFinset] at hBK1 hnotT1
      have hxy1 : x₁ ≠ y₁ := B_K.ne_of_adj hBK1
      obtain ⟨hx₁W, hy₁W⟩ := hBout_W x₁ y₁ hBK1 hnotT1
      let H : SimpleGraph ι := B_K.deleteEdges (B_out : Set (Sym2 ι))
      have hex_odd_end : ∃ a ∈ ({x₁, y₁} : Finset ι), Odd (H.degree a) := by
        by_cases h1 : B_out.card = 1
        · obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp h1
          have heq1 : B_out = {s(x₁, y₁)} := by
            have hm : s(x₁, y₁) = e₀ := Finset.mem_singleton.mp (he₀ ▸ he₁)
            rw [he₀, hm]
          have hfil : B_out.filter (fun e ↦ e ∈ B_K.edgeFinset ∧ x₁ ∈ e) = {s(x₁, y₁)} := by
            ext e
            simp only [Finset.mem_filter, heq1, Finset.mem_singleton]
            refine ⟨fun h ↦ h.1, fun h ↦ ?_⟩
            subst h
            exact ⟨rfl, SimpleGraph.mem_edgeFinset.mpr hBK1, Sym2.mem_mk_left x₁ y₁⟩
          have hdeg := degree_deleteEdges_eq B_K B_out x₁
          rw [hfil, Finset.card_singleton] at hdeg
          dsimp only [H]
          obtain ⟨k, hk⟩ := heven x₁
          have hodd_x : Odd ((B_K.deleteEdges (B_out : Set (Sym2 ι))).degree x₁) :=
            ⟨k - 1, by omega⟩
          exact ⟨x₁, by simp, hodd_x⟩
        · have h2 : B_out.card = 2 := by omega
          have herase : (B_out.erase s(x₁, y₁)).card = 1 := by
            rw [Finset.card_erase_of_mem he₁, h2]
          obtain ⟨e₂, he₂⟩ := Finset.card_eq_one.mp herase
          have he₂_mem : e₂ ∈ B_out.erase s(x₁, y₁) := by
            rw [he₂]; exact Finset.mem_singleton_self e₂
          have he₂_ne : e₂ ≠ s(x₁, y₁) := (Finset.mem_erase.mp he₂_mem).1
          have heq2 : B_out = {s(x₁, y₁), e₂} := by
            ext e
            by_cases he : e = s(x₁, y₁)
            · simp [he, he₁]
            · have hm : e ∈ B_out.erase s(x₁, y₁) ↔ e = e₂ := by
                rw [he₂, Finset.mem_singleton]
              rw [Finset.mem_erase] at hm
              simp only [Finset.mem_insert, Finset.mem_singleton, he, false_or]
              exact ⟨fun h ↦ hm.mp ⟨he, h⟩, fun h ↦ (hm.mpr h).2⟩
          by_cases hx₁_in : x₁ ∈ e₂
          · have hy₁_not : y₁ ∉ e₂ := by
              intro hy₁_in
              have hother := Sym2.other_spec hx₁_in
              have hy_eq : Sym2.Mem.other hx₁_in = y₁ := by
                have hmem : y₁ ∈ s(x₁, Sym2.Mem.other hx₁_in) := by rw [hother]; exact hy₁_in
                simp only [Sym2.mem_iff, hxy1.symm, false_or] at hmem
                exact hmem.symm
              exact he₂_ne (by rw [← hother, hy_eq, Sym2.eq_swap])
            have hfil : B_out.filter (fun e ↦ e ∈ B_K.edgeFinset ∧ y₁ ∈ e) = {s(x₁, y₁)} := by
              ext e
              simp only [Finset.mem_filter, heq2, Finset.mem_insert, Finset.mem_singleton]
              refine ⟨fun ⟨h12, _, hy_e⟩ ↦ ?_, fun h ↦ ?_⟩
              · rcases h12 with rfl | rfl
                · rfl
                · exact absurd hy_e hy₁_not
              · subst h
                exact ⟨Or.inl rfl, SimpleGraph.mem_edgeFinset.mpr hBK1,
                  Sym2.mem_mk_right x₁ y₁⟩
            have hdeg := degree_deleteEdges_eq B_K B_out y₁
            rw [hfil, Finset.card_singleton] at hdeg
            dsimp only [H]
            obtain ⟨k, hk⟩ := heven y₁
            have hodd_y : Odd ((B_K.deleteEdges (B_out : Set (Sym2 ι))).degree y₁) :=
              ⟨k - 1, by omega⟩
            exact ⟨y₁, by simp, hodd_y⟩
          · have hfil : B_out.filter (fun e ↦ e ∈ B_K.edgeFinset ∧ x₁ ∈ e) = {s(x₁, y₁)} := by
              ext e
              simp only [Finset.mem_filter, heq2, Finset.mem_insert, Finset.mem_singleton]
              refine ⟨fun ⟨h12, _, hx_e⟩ ↦ ?_, fun h ↦ ?_⟩
              · rcases h12 with rfl | rfl
                · rfl
                · exact absurd hx_e hx₁_in
              · subst h
                exact ⟨Or.inl rfl, SimpleGraph.mem_edgeFinset.mpr hBK1,
                  Sym2.mem_mk_left x₁ y₁⟩
            have hdeg := degree_deleteEdges_eq B_K B_out x₁
            rw [hfil, Finset.card_singleton] at hdeg
            dsimp only [H]
            obtain ⟨k, hk⟩ := heven x₁
            have hodd_x : Odd ((B_K.deleteEdges (B_out : Set (Sym2 ι))).degree x₁) :=
              ⟨k - 1, by omega⟩
            exact ⟨x₁, by simp, hodd_x⟩
      obtain ⟨a, ha_pair, ha_odd⟩ := hex_odd_end
      have haW : a ∈ W := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha_pair
        rcases ha_pair with rfl | rfl <;> assumption
      obtain ⟨b, hba, hab_reach, hb_odd⟩ := exists_other_reachable_odd_degree H ha_odd
      have hbW : b ∈ W := by
        have hdeg := degree_deleteEdges_eq B_K B_out b
        dsimp only [H] at hb_odd
        obtain ⟨k₁, hk₁⟩ := heven b
        obtain ⟨k₂, hk₂⟩ := hb_odd
        have hcard_pos : 0 < (B_out.filter fun e ↦ e ∈ B_K.edgeFinset ∧ b ∈ e).card := by omega
        obtain ⟨e', he'⟩ := Finset.card_pos.mp hcard_pos
        obtain ⟨he'_out, _, hb_in⟩ := Finset.mem_filter.mp he'
        induction e' using Sym2.ind with
        | _ u' v' =>
          obtain ⟨hBK', hnotT'⟩ := Finset.mem_sdiff.mp he'_out
          rw [SimpleGraph.mem_edgeFinset] at hBK' hnotT'
          obtain ⟨hu'W, hv'W⟩ := hBout_W u' v' hBK' hnotT'
          simp only [Sym2.mem_iff] at hb_in
          rcases hb_in with rfl | rfl <;> assumption
      exact hba (hTW a b (hab_reach.mono hH_le) haW hbW).symm

/-- Conversion from unordered pairs `Sym2 ι` to two-element `Finset ι`. -/
def symToFin {ι : Type*} [DecidableEq ι] : Sym2 ι → Finset ι :=
  Sym2.lift ⟨fun u v ↦ ({u, v} : Finset ι), fun _ _ ↦ Finset.pair_comm _ _⟩

/-- Evaluation of `symToFin` on an unordered pair `s(u, v)`. -/
@[simp]
theorem symToFin_mk {ι : Type*} [DecidableEq ι] (u v : ι) :
    symToFin s(u, v) = {u, v} :=
  rfl

/-- Injectivity of `symToFin`. -/
theorem symToFin_injective {ι : Type*} [DecidableEq ι] :
    Function.Injective (symToFin (ι := ι)) := by
  intro p₁ p₂ heq
  induction p₁ using Sym2.ind with
  | _ u₁ v₁ =>
    induction p₂ using Sym2.ind with
    | _ u₂ v₂ =>
      simp only [symToFin, Sym2.lift_mk] at heq
      have hu₁ : u₁ ∈ ({u₂, v₂} : Finset ι) := heq ▸ Finset.mem_insert_self u₁ {v₁}
      have hv₁ : v₁ ∈ ({u₂, v₂} : Finset ι) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁ hv₁
      rcases hu₁ with hu₁ | hu₁ <;> rcases hv₁ with hv₁ | hv₁
      · have hv₂ : v₂ ∈ ({u₁} : Finset ι) := by
          have hm : v₂ ∈ ({u₁, v₁} : Finset ι) :=
            heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₂)
          simpa [hu₁, hv₁] using hm
        rw [Finset.mem_singleton] at hv₂
        simp [hu₁, hv₁, hv₂]
      · rw [hu₁, hv₁]
      · rw [hu₁, hv₁, Sym2.eq_swap]
      · have hu₂ : u₂ ∈ ({u₁} : Finset ι) := by
          have hm : u₂ ∈ ({u₁, v₁} : Finset ι) := heq.symm ▸ Finset.mem_insert_self u₂ {v₂}
          simpa [hu₁, hv₁] using hm
        rw [Finset.mem_singleton] at hu₂
        simp [hu₁, hv₁, hu₂]

end RelativeForest

end

end Papers.arxiv_1412_5805
