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

public import PaperLib.LinearAlgebra.Matrix.PerronReducible
import PaperLib.Dynamics.IntervalMap.AffineCantorSet

/-!
# Graph-Directed Self-Similar Sets and Mauldin–Williams Dimension Formulas

The graph-directed dimension theorems and strongly connected component decomposition continue in
`Papers.arxiv_1406_3263.GraphDirectedDimension` and
`Papers.arxiv_1406_3263.GraphDirectedGeneral`.

## Main declarations

- `Papers.arxiv_1406_3263.gdEdgeMap`, `Papers.arxiv_1406_3263.IsGraphDirectedConstruction`:
  edge similitudes $f_{u,v}(x) = r_{u,v} x + a_{u,v}$ and graph-directed constructions in
  $\mathbb{R}$ under the strong separation condition.
- `Papers.arxiv_1406_3263.IsGDPath`, `Papers.arxiv_1406_3263.gdPathMap`,
  `Papers.arxiv_1406_3263.gdPathProj`, `Papers.arxiv_1406_3263.gdVertexSet`,
  `Papers.arxiv_1406_3263.gdAttractor`,
  `Papers.arxiv_1406_3263.existsUnique_gdVertexCompactFamily`: infinite directed paths, path
  projections, vertex compact sets, the graph-directed self-similar set $K^*$, and existence and
  uniqueness of the nonempty compact vertex family.
- `Papers.arxiv_1406_3263.gdWeightMatrix`, `Papers.arxiv_1406_3263.gdPhi`,
  `Papers.arxiv_1406_3263.IsStronglyConnectedGraph`,
  `Papers.arxiv_1406_3263.existsUnique_gdPhi_eq_one`: weighted incidence matrices $A^{(t)}$,
  spectral radius $\Phi(t)$, strong connectivity, and unique root $\Phi(t_0) = 1$.

## Source correspondence

Corresponds to Simon Baker, Karma Dajani, and Kan Jiang, *On univoque points for self-similar
sets*, `arXiv:1406.3263v2`, Section 5.1 (lines 441–463):
- Graph-directed construction definition (lines 445–452): `gdEdgeMap`,
  `IsGraphDirectedConstruction`.
- Existence and uniqueness of compact vertex sets (Theorem 5.1 `\label{Existence}`, line 454):
  `existsUnique_gdVertexCompactFamily`, `gdVertexSet`, `gdAttractor`.
- Weighted incidence matrix and unique root of $\Phi(t) = 1$ (Section 5.1, lines 458–463):
  `gdWeightMatrix`, `gdPhi`, `IsStronglyConnectedGraph`, `existsUnique_gdPhi_eq_one`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_1406_3263

/-! ### 1. Graph-directed constructions, paths, and existence/uniqueness (Theorem 5.1) -/

section DefinitionsAndExistence

variable {V : Type*}

/-- The affine edge similitude $f_{u,v}(x) = r_{u,v} x + a_{u,v}$ associated with a directed edge
$(u, v)$. -/
def gdEdgeMap (r a : V → V → ℝ) (u v : V) (x : ℝ) : ℝ :=
  r u v * x + a u v

theorem gdEdgeMap_def (r a : V → V → ℝ) (u v : V) (x : ℝ) :
    gdEdgeMap r a u v x = r u v * x + a u v := rfl

@[simp, grind =]
theorem gdEdgeMap_apply (r a : V → V → ℝ) (u v : V) (x : ℝ) :
    gdEdgeMap r a u v x = r u v * x + a u v := rfl

/-- A graph-directed construction in $\mathbb{R}$ on a vertex type `V`: pairwise disjoint bounded
closed intervals $J_u = [c_u, d_u]$ ($c_u \le d_u$), a directed edge set $E \subseteq V \times V$
with no sink vertices, contraction ratios $r_{u,v} \in (0, 1)$ along edges in $E$, and the strong
separation condition $f_{u,v}(J_v) \subseteq J_u$ with pairwise disjoint images across outgoing
edges from each $u \in V$. -/
def IsGraphDirectedConstruction (J : V → Set ℝ) (E : Set (V × V)) (r a : V → V → ℝ) : Prop :=
  (∀ u : V, ∃ c d : ℝ, c ≤ d ∧ J u = Set.Icc c d) ∧
  Pairwise (fun u v : V ↦ Disjoint (J u) (J v)) ∧
  (∀ u : V, ∃ v : V, (u, v) ∈ E) ∧
  (∀ u v : V, (u, v) ∈ E → 0 < r u v ∧ r u v < 1) ∧
  (∀ u v : V, (u, v) ∈ E → gdEdgeMap r a u v '' J v ⊆ J u) ∧
  (∀ u : V, Pairwise fun v₁ v₂ : {v : V // (u, v) ∈ E} ↦
    Disjoint (gdEdgeMap r a u v₁.1 '' J v₁.1) (gdEdgeMap r a u v₂.1 '' J v₂.1))

theorem isGraphDirectedConstruction_def (J : V → Set ℝ) (E : Set (V × V)) (r a : V → V → ℝ) :
    IsGraphDirectedConstruction J E r a ↔
      (∀ u : V, ∃ c d : ℝ, c ≤ d ∧ J u = Set.Icc c d) ∧
      Pairwise (fun u v : V ↦ Disjoint (J u) (J v)) ∧
      (∀ u : V, ∃ v : V, (u, v) ∈ E) ∧
      (∀ u v : V, (u, v) ∈ E → 0 < r u v ∧ r u v < 1) ∧
      (∀ u v : V, (u, v) ∈ E → gdEdgeMap r a u v '' J v ⊆ J u) ∧
      (∀ u : V, Pairwise fun v₁ v₂ : {v : V // (u, v) ∈ E} ↦
        Disjoint (gdEdgeMap r a u v₁.1 '' J v₁.1) (gdEdgeMap r a u v₂.1 '' J v₂.1)) :=
  Iff.rfl

/-- An infinite sequence $\gamma : \mathbb{N} \to V$ is an infinite directed path in $E$ if
$(\gamma_k, \gamma_{k+1}) \in E$ for all $k \in \mathbb{N}$. -/
def IsGDPath (E : Set (V × V)) (γ : ℕ → V) : Prop :=
  ∀ k : ℕ, (γ k, γ (k + 1)) ∈ E

theorem isGDPath_def (E : Set (V × V)) (γ : ℕ → V) :
    IsGDPath E γ ↔ ∀ k : ℕ, (γ k, γ (k + 1)) ∈ E := Iff.rfl

@[simp, grind =]
theorem isGDPath_iff (E : Set (V × V)) (γ : ℕ → V) :
    IsGDPath E γ ↔ ∀ k : ℕ, (γ k, γ (k + 1)) ∈ E := Iff.rfl

/-- Composition $f_{\gamma_0, \gamma_1} \circ \cdots \circ f_{\gamma_{k-1}, \gamma_k}(x)$ of edge
maps along the first $k$ edges of a vertex sequence $\gamma : \mathbb{N} \to V$. -/
def gdPathMap (r a : V → V → ℝ) (γ : ℕ → V) : ℕ → ℝ → ℝ
  | 0, x => x
  | k + 1, x => gdPathMap r a γ k (gdEdgeMap r a (γ k) (γ (k + 1)) x)

@[simp, grind =]
theorem gdPathMap_zero (r a : V → V → ℝ) (γ : ℕ → V) (x : ℝ) :
    gdPathMap r a γ 0 x = x := rfl

@[simp, grind =]
theorem gdPathMap_succ (r a : V → V → ℝ) (γ : ℕ → V) (k : ℕ) (x : ℝ) :
    gdPathMap r a γ (k + 1) x = gdPathMap r a γ k (gdEdgeMap r a (γ k) (γ (k + 1)) x) := rfl

/-- Product $r_{\gamma_0, \gamma_1} \cdots r_{\gamma_{k-1}, \gamma_k}$ of edge contraction ratios
along the first $k$ steps of $\gamma : \mathbb{N} \to V$. -/
def gdPathRatio (r : V → V → ℝ) (γ : ℕ → V) (k : ℕ) : ℝ :=
  ∏ i ∈ Finset.range k, r (γ i) (γ (i + 1))

theorem gdPathRatio_def (r : V → V → ℝ) (γ : ℕ → V) (k : ℕ) :
    gdPathRatio r γ k = ∏ i ∈ Finset.range k, r (γ i) (γ (i + 1)) := rfl

@[simp, grind =]
theorem gdPathRatio_zero (r : V → V → ℝ) (γ : ℕ → V) :
    gdPathRatio r γ 0 = 1 := by
  simp [gdPathRatio]

theorem gdPathRatio_succ (r : V → V → ℝ) (γ : ℕ → V) (k : ℕ) :
    gdPathRatio r γ (k + 1) = gdPathRatio r γ k * r (γ k) (γ (k + 1)) := by
  simp [gdPathRatio, Finset.prod_range_succ]

theorem gdPathRatio_shift (r : V → V → ℝ) (γ : ℕ → V) (k : ℕ) :
    gdPathRatio r γ (k + 1) = r (γ 0) (γ 1) * gdPathRatio r (fun n ↦ γ (n + 1)) k := by
  rw [gdPathRatio_def, Finset.prod_range_succ', mul_comm]
  rfl

/-- Coding projection $\pi(\gamma) = \sum_{k=0}^\infty r_{\gamma_0 \cdots \gamma_{k-1}}
a_{\gamma_k, \gamma_{k+1}}$ mapping an infinite vertex sequence $\gamma : \mathbb{N} \to V$ to
$\mathbb{R}$. -/
def gdPathProj (r a : V → V → ℝ) (γ : ℕ → V) : ℝ :=
  ∑' k : ℕ, gdPathRatio r γ k * a (γ k) (γ (k + 1))

theorem gdPathProj_def (r a : V → V → ℝ) (γ : ℕ → V) :
    gdPathProj r a γ = ∑' k : ℕ, gdPathRatio r γ k * a (γ k) (γ (k + 1)) := rfl

/-- The compact self-similar component $C_u$ associated with vertex $u \in V$, defined as the image
of all infinite $E$-paths starting at $u$ under `gdPathProj`. -/
def gdVertexSet (E : Set (V × V)) (r a : V → V → ℝ) (u : V) : Set ℝ :=
  {x : ℝ | ∃ γ : ℕ → V, γ 0 = u ∧ IsGDPath E γ ∧ gdPathProj r a γ = x}

theorem gdVertexSet_def (E : Set (V × V)) (r a : V → V → ℝ) (u : V) :
    gdVertexSet E r a u =
      {x : ℝ | ∃ γ : ℕ → V, γ 0 = u ∧ IsGDPath E γ ∧ gdPathProj r a γ = x} := rfl

@[simp, grind =]
theorem mem_gdVertexSet_iff (E : Set (V × V)) (r a : V → V → ℝ) (u : V) (x : ℝ) :
    x ∈ gdVertexSet E r a u ↔ ∃ γ : ℕ → V, γ 0 = u ∧ IsGDPath E γ ∧ gdPathProj r a γ = x :=
  Iff.rfl

/-- The graph-directed self-similar set $K^* = \bigcup_{u \in V} C_u$. -/
def gdAttractor (E : Set (V × V)) (r a : V → V → ℝ) : Set ℝ :=
  ⋃ u : V, gdVertexSet E r a u

theorem gdAttractor_def (E : Set (V × V)) (r a : V → V → ℝ) :
    gdAttractor E r a = ⋃ u : V, gdVertexSet E r a u := rfl

@[simp, grind =]
theorem mem_gdAttractor_iff (E : Set (V × V)) (r a : V → V → ℝ) (x : ℝ) :
    x ∈ gdAttractor E r a ↔ ∃ u : V, x ∈ gdVertexSet E r a u :=
  Set.mem_iUnion

theorem gdPathMap_eq_sum_add (r a : V → V → ℝ) (γ : ℕ → V) (k : ℕ) (x : ℝ) :
    gdPathMap r a γ k x =
      (∑ i ∈ Finset.range k, gdPathRatio r γ i * a (γ i) (γ (i + 1))) + gdPathRatio r γ k * x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [gdPathMap_succ, ih, Finset.sum_range_succ, gdPathRatio_succ, gdEdgeMap_apply]
    ring

theorem gdPathMap_sub (r a : V → V → ℝ) (γ : ℕ → V) (k : ℕ) (x y : ℝ) :
    gdPathMap r a γ k x - gdPathMap r a γ k y = gdPathRatio r γ k * (x - y) := by
  rw [gdPathMap_eq_sum_add, gdPathMap_eq_sum_add]
  ring

theorem gdPathMap_shift (r a : V → V → ℝ) (γ : ℕ → V) (k : ℕ) (x : ℝ) :
    gdPathMap r a γ (k + 1) x =
      gdEdgeMap r a (γ 0) (γ 1) (gdPathMap r a (fun n ↦ γ (n + 1)) k x) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [gdPathMap_succ, ih]
    rfl

theorem gdPathMap_congr {r a : V → V → ℝ} {γ₁ γ₂ : ℕ → V} {k : ℕ}
    (h : ∀ i ≤ k, γ₁ i = γ₂ i) (x : ℝ) :
    gdPathMap r a γ₁ k x = gdPathMap r a γ₂ k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [gdPathMap_succ, gdPathMap_succ, h k (Nat.le_succ k), h (k + 1) le_rfl]
    exact ih (fun i hi ↦ h i (Nat.le_succ_of_le hi)) _

theorem gdPathRatio_congr {r : V → V → ℝ} {γ₁ γ₂ : ℕ → V} {k : ℕ}
    (h : ∀ i ≤ k, γ₁ i = γ₂ i) :
    gdPathRatio r γ₁ k = gdPathRatio r γ₂ k := by
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [h i (by omega), h (i + 1) (by omega)]

private lemma exists_max_ratio_and_bound [Finite V] [Nonempty V] {E : Set (V × V)}
    {r : V → V → ℝ} (a : V → V → ℝ) (h_out : ∀ u : V, ∃ v : V, (u, v) ∈ E)
    (h_ratio : ∀ u v : V, (u, v) ∈ E → 0 < r u v ∧ r u v < 1) :
    ∃ ρ A : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 ≤ A ∧
      (∀ u v : V, (u, v) ∈ E → r u v ≤ ρ) ∧
      (∀ u v : V, (u, v) ∈ E → |a u v| ≤ A) := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  let EF : Finset (V × V) := Finset.univ.filter (· ∈ E)
  obtain ⟨u₀⟩ := ‹Nonempty V›
  obtain ⟨v₀, hv₀⟩ := h_out u₀
  have hEF : EF.Nonempty := ⟨(u₀, v₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₀⟩⟩
  let ρ : ℝ := EF.sup' hEF (fun p ↦ r p.1 p.2)
  let A : ℝ := EF.sup' hEF (fun p ↦ |a p.1 p.2|)
  have hρ_pos : 0 < ρ :=
    lt_of_lt_of_le (h_ratio u₀ v₀ hv₀).1
      (Finset.le_sup' (fun p : V × V ↦ r p.1 p.2)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₀⟩))
  have hρ_lt : ρ < 1 := by
    rw [Finset.sup'_lt_iff]
    intro p hp
    exact (h_ratio p.1 p.2 (Finset.mem_filter.mp hp).2).2
  have hA_nn : 0 ≤ A :=
    le_trans (abs_nonneg _)
      (Finset.le_sup' (fun p : V × V ↦ |a p.1 p.2|)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₀⟩))
  refine ⟨ρ, A, hρ_pos, hρ_lt, hA_nn, fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩
  · exact Finset.le_sup' (fun p : V × V ↦ r p.1 p.2)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (u, v), huv⟩)
  · exact Finset.le_sup' (fun p : V × V ↦ |a p.1 p.2|)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (u, v), huv⟩)

theorem gdPathRatio_pos_and_le {E : Set (V × V)} {r : V → V → ℝ}
    (h_ratio : ∀ u v : V, (u, v) ∈ E → 0 < r u v ∧ r u v < 1)
    {ρ : ℝ} (hρ_le : ∀ u v : V, (u, v) ∈ E → r u v ≤ ρ)
    {γ : ℕ → V} (hγ : IsGDPath E γ) (k : ℕ) :
    0 < gdPathRatio r γ k ∧ gdPathRatio r γ k ≤ ρ ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [gdPathRatio_succ, pow_succ]
    have hk := hγ k
    exact ⟨mul_pos ih.1 (h_ratio _ _ hk).1,
      mul_le_mul ih.2 (hρ_le _ _ hk) (h_ratio _ _ hk).1.le
        (ih.1.le.trans ih.2)⟩

private lemma summable_gdPathProj_term [Finite V] {E : Set (V × V)} {r : V → V → ℝ}
    (a : V → V → ℝ) (h_out : ∀ u : V, ∃ v : V, (u, v) ∈ E)
    (h_ratio : ∀ u v : V, (u, v) ∈ E → 0 < r u v ∧ r u v < 1)
    {γ : ℕ → V} (hγ : IsGDPath E γ) :
    Summable (fun k : ℕ ↦ gdPathRatio r γ k * a (γ k) (γ (k + 1))) := by
  have _ : Nonempty V := ⟨γ 0⟩
  obtain ⟨ρ, A, hρ_pos, hρ_lt, _, hρ_le, hA_le⟩ := exists_max_ratio_and_bound a h_out h_ratio
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one hρ_pos.le hρ_lt).mul_right A) fun k ↦ ?_
  have hrat := gdPathRatio_pos_and_le h_ratio hρ_le hγ k
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hrat.1]
  exact mul_le_mul hrat.2 (hA_le _ _ (hγ k)) (abs_nonneg _) (pow_nonneg hρ_pos.le k)

/-- Along any infinite $E$-path $\gamma$, the $k$-step compositions `gdPathMap r a γ k x` converge
to `gdPathProj r a γ` for every starting point $x \in \mathbb{R}$. -/
theorem tendsto_gdPathMap [Finite V] {E : Set (V × V)} {r : V → V → ℝ} (a : V → V → ℝ)
    (h_out : ∀ u : V, ∃ v : V, (u, v) ∈ E)
    (h_ratio : ∀ u v : V, (u, v) ∈ E → 0 < r u v ∧ r u v < 1)
    {γ : ℕ → V} (hγ : IsGDPath E γ) (x : ℝ) :
    Tendsto (fun k : ℕ ↦ gdPathMap r a γ k x) atTop (𝓝 (gdPathProj r a γ)) := by
  have _ : Nonempty V := ⟨γ 0⟩
  obtain ⟨ρ, _, hρ_pos, hρ_lt, _, hρ_le, _⟩ := exists_max_ratio_and_bound a h_out h_ratio
  have hsum := (summable_gdPathProj_term a h_out h_ratio hγ).hasSum.tendsto_sum_nat
  have hrem : Tendsto (fun k : ℕ ↦ gdPathRatio r γ k * x) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k ↦ ?_)
      (by simpa [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_pos.le hρ_lt).mul_const |x|)
    have hrat := gdPathRatio_pos_and_le h_ratio hρ_le hγ k
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hrat.1]
    exact mul_le_mul_of_nonneg_right hrat.2 (abs_nonneg x)
  have heq : (fun k : ℕ ↦ gdPathMap r a γ k x) =
      fun k : ℕ ↦ (∑ i ∈ Finset.range k, gdPathRatio r γ i * a (γ i) (γ (i + 1))) +
        gdPathRatio r γ k * x :=
    funext fun k ↦ gdPathMap_eq_sum_add r a γ k x
  rw [heq, gdPathProj_def, ← add_zero (∑' k : ℕ, _)]
  exact hsum.add hrem

/-- Shift equivariance of `gdPathProj`: projecting a path $\gamma$ equals applying the first edge
map $f_{\gamma_0, \gamma_1}$ to the projection of the shifted path $n \mapsto \gamma_{n+1}$. -/
theorem gdPathProj_shift [Finite V] {E : Set (V × V)} {r : V → V → ℝ} (a : V → V → ℝ)
    (h_out : ∀ u : V, ∃ v : V, (u, v) ∈ E)
    (h_ratio : ∀ u v : V, (u, v) ∈ E → 0 < r u v ∧ r u v < 1)
    {γ : ℕ → V} (hγ : IsGDPath E γ) :
    gdPathProj r a γ = gdEdgeMap r a (γ 0) (γ 1) (gdPathProj r a (fun n ↦ γ (n + 1))) := by
  have hγ' : IsGDPath E (fun n ↦ γ (n + 1)) := fun k ↦ hγ (k + 1)
  have h1 : Tendsto (fun k : ℕ ↦ gdPathMap r a γ (k + 1) 0) atTop (𝓝 (gdPathProj r a γ)) :=
    (tendsto_gdPathMap a h_out h_ratio hγ 0).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun k : ℕ ↦ gdEdgeMap r a (γ 0) (γ 1)
      (gdPathMap r a (fun n ↦ γ (n + 1)) k 0)) atTop
      (𝓝 (gdEdgeMap r a (γ 0) (γ 1) (gdPathProj r a (fun n ↦ γ (n + 1))))) := by
    have hcont : Continuous (gdEdgeMap r a (γ 0) (γ 1)) := by
      unfold gdEdgeMap; fun_prop
    exact (hcont.tendsto _).comp (tendsto_gdPathMap a h_out h_ratio hγ' 0)
  have heq : (fun k : ℕ ↦ gdPathMap r a γ (k + 1) 0) =
      fun k : ℕ ↦ gdEdgeMap r a (γ 0) (γ 1) (gdPathMap r a (fun n ↦ γ (n + 1)) k 0) :=
    funext fun k ↦ gdPathMap_shift r a γ k 0
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

/-- Under the strong separation forward-invariance condition, `gdPathMap r a γ k x ∈ J (γ 0)`
whenever $x \in J (\gamma_k)$ along an $E$-path $\gamma$. -/
theorem gdPathMap_mem_base {J : V → Set ℝ} {E : Set (V × V)} {r a : V → V → ℝ}
    (h_maps : ∀ u v : V, (u, v) ∈ E → gdEdgeMap r a u v '' J v ⊆ J u)
    {γ : ℕ → V} (hγ : IsGDPath E γ) :
    ∀ k : ℕ, ∀ x ∈ J (γ k), gdPathMap r a γ k x ∈ J (γ 0)
  | 0, x, hx => hx
  | k + 1, x, hx => by
    rw [gdPathMap_shift]
    exact h_maps (γ 0) (γ 1) (hγ 0)
      ⟨gdPathMap r a (fun n ↦ γ (n + 1)) k x,
        gdPathMap_mem_base h_maps (fun n ↦ hγ (n + 1)) k x hx, rfl⟩

/-- Every vertex set $C_u$ is contained in its base interval $J_u$. -/
theorem gdVertexSet_subset_base [Finite V] {J : V → Set ℝ} {E : Set (V × V)} {r a : V → V → ℝ}
    (hgd : IsGraphDirectedConstruction J E r a) (u : V) :
    gdVertexSet E r a u ⊆ J u := by
  have _ : Fintype V := Fintype.ofFinite V
  rintro x ⟨γ, rfl, hγ, rfl⟩
  have hclosed : IsClosed (J (γ 0)) := by
    obtain ⟨c, d, _, hJ⟩ := hgd.1 (γ 0)
    rw [hJ]
    exact isClosed_Icc
  have hchoose : ∀ k : ℕ, (J (γ k)).Nonempty := fun k ↦ by
    obtain ⟨c, d, hcd, hJ⟩ := hgd.1 (γ k)
    rw [hJ]
    exact Set.nonempty_Icc.mpr hcd
  choose y hy using hchoose
  have _ : Nonempty V := ⟨γ 0⟩
  obtain ⟨ρ, _, hρ_pos, hρ_lt, _, hρ_le, _⟩ :=
    exists_max_ratio_and_bound a hgd.2.2.1 hgd.2.2.2.1
  have hbd : ∃ B : ℝ, ∀ v : V, ∀ z ∈ J v, |z| ≤ B := by
    let B : ℝ := Finset.univ.sup' Finset.univ_nonempty fun v : V ↦
      max |(hgd.1 v).choose| |(hgd.1 v).choose_spec.choose|
    refine ⟨B, fun v z hz ↦ ?_⟩
    have hv := (hgd.1 v).choose_spec.choose_spec
    rw [hv.2] at hz
    have hz' : |z| ≤ max |(hgd.1 v).choose| |(hgd.1 v).choose_spec.choose| := by
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · linarith [hz.1, neg_abs_le (hgd.1 v).choose, le_max_left |(hgd.1 v).choose|
          |(hgd.1 v).choose_spec.choose|]
      · linarith [hz.2, le_abs_self (hgd.1 v).choose_spec.choose,
          le_max_right |(hgd.1 v).choose| |(hgd.1 v).choose_spec.choose|]
    exact hz'.trans (Finset.le_sup' (fun v : V ↦
      max |(hgd.1 v).choose| |(hgd.1 v).choose_spec.choose|) (Finset.mem_univ v))
  obtain ⟨B, hB⟩ := hbd
  have hdiff : Tendsto (fun k : ℕ ↦ gdPathMap r a γ k (y k) - gdPathMap r a γ k 0) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k ↦ ?_)
      (by simpa [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_pos.le hρ_lt).mul_const |B|)
    have hrat := gdPathRatio_pos_and_le hgd.2.2.2.1 hρ_le hγ k
    rw [gdPathMap_sub, sub_zero, Real.norm_eq_abs, abs_mul, abs_of_pos hrat.1]
    exact mul_le_mul hrat.2 ((hB (γ k) (y k) (hy k)).trans (le_abs_self B)) (abs_nonneg _)
      (pow_nonneg hρ_pos.le k)
  have htend : Tendsto (fun k : ℕ ↦ gdPathMap r a γ k (y k)) atTop (𝓝 (gdPathProj r a γ)) := by
    have h := (tendsto_gdPathMap a hgd.2.2.1 hgd.2.2.2.1 hγ 0).add hdiff
    simpa only [add_sub_cancel, add_zero] using h
  exact hclosed.mem_of_tendsto htend
    (Eventually.of_forall fun k ↦ gdPathMap_mem_base hgd.2.2.2.2.1 hγ k (y k) (hy k))

/-- Every vertex set $C_u$ is nonempty. -/
theorem gdVertexSet_nonempty {J : V → Set ℝ} {E : Set (V × V)} {r a : V → V → ℝ}
    (hgd : IsGraphDirectedConstruction J E r a) (u : V) :
    (gdVertexSet E r a u).Nonempty := by
  choose next hnext using hgd.2.2.1
  let γ : ℕ → V := fun k ↦ next^[k] u
  refine ⟨gdPathProj r a γ, γ, rfl, fun k ↦ ?_, rfl⟩
  change (next^[k] u, next^[k + 1] u) ∈ E
  rw [Function.iterate_succ_apply']
  exact hnext (next^[k] u)

private lemma isCompact_gdVertexSet_aux [Finite V] {J : V → Set ℝ} {E : Set (V × V)}
    {r a : V → V → ℝ} (hgd : IsGraphDirectedConstruction J E r a) (u : V) :
    IsCompact (gdVertexSet E r a u) := by
  let _ : TopologicalSpace V := ⊥
  have _ : DiscreteTopology V := ⟨rfl⟩
  have _ : CompactSpace V := Finite.compactSpace
  have _ : Nonempty V := ⟨u⟩
  obtain ⟨ρ, A, hρ_pos, hρ_lt, _, hρ_le, hA_le⟩ :=
    exists_max_ratio_and_bound a hgd.2.2.1 hgd.2.2.2.1
  let S : Set (ℕ → V) := {γ : ℕ → V | γ 0 = u ∧ IsGDPath E γ}
  have hS_closed : IsClosed S := by
    have h0 : IsClosed {γ : ℕ → V | γ 0 = u} :=
      isClosed_eq (continuous_apply 0) continuous_const
    have hE : IsClosed {γ : ℕ → V | ∀ k : ℕ, (γ k, γ (k + 1)) ∈ E} := by
      rw [Set.ofPred_forall]
      refine isClosed_iInter fun k ↦ ?_
      have hcont : Continuous (fun γ : ℕ → V ↦ (γ k, γ (k + 1))) :=
        (continuous_apply k).prodMk (continuous_apply (k + 1))
      exact (isClosed_discrete E).preimage hcont
    exact h0.inter hE
  have hS_comp : IsCompact S := hS_closed.isCompact
  have hcontOn : ContinuousOn (gdPathProj r a) S := by
    intro γ₁ hγ₁
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε hε
    have h_tend : Tendsto (fun N : ℕ ↦ 2 * A / (1 - ρ) * ρ ^ N) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        Tendsto.const_mul (2 * A / (1 - ρ)) (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_pos.le hρ_lt)
    obtain ⟨N, hN⟩ := (h_tend.eventually (gt_mem_nhds hε)).exists
    let U : Set (ℕ → V) := Set.pi (Finset.range (N + 1) : Set ℕ) fun k ↦ ({γ₁ k} : Set V)
    have hU_nhds : U ∈ 𝓝[S] γ₁ :=
      nhdsWithin_le_nhds (set_pi_mem_nhds (Finset.finite_toSet _) fun k _ ↦
        mem_nhds_discrete.mpr rfl)
    filter_upwards [hU_nhds, self_mem_nhdsWithin] with γ₂ hmemU hγ₂
    have hagree : ∀ k ≤ N, γ₂ k = γ₁ k := fun k hk ↦
      Set.mem_singleton_iff.mp (hmemU k (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))))
    have hsum1 := summable_gdPathProj_term a hgd.2.2.1 hgd.2.2.2.1 hγ₁.2
    have hsum2 := summable_gdPathProj_term a hgd.2.2.1 hgd.2.2.2.1 hγ₂.2
    rw [Real.dist_eq, gdPathProj_def, gdPathProj_def,
      ← hsum2.sum_add_tsum_nat_add N, ← hsum1.sum_add_tsum_nat_add N]
    have hpre_eq : ∑ i ∈ Finset.range N, gdPathRatio r γ₂ i * a (γ₂ i) (γ₂ (i + 1)) =
        ∑ i ∈ Finset.range N, gdPathRatio r γ₁ i * a (γ₁ i) (γ₁ (i + 1)) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [gdPathRatio_congr fun j hj ↦ hagree j (by omega),
        hagree i (by omega), hagree (i + 1) (by omega)]
    rw [hpre_eq, add_sub_add_left_eq_sub]
    have htail_bound : ∀ γ : ℕ → V, IsGDPath E γ →
        |∑' k : ℕ, gdPathRatio r γ (k + N) * a (γ (k + N)) (γ (k + N + 1))| ≤
          A / (1 - ρ) * ρ ^ N := fun γ hγ ↦ by
      have hs : Summable (fun k : ℕ ↦ gdPathRatio r γ (k + N) * a (γ (k + N)) (γ (k + N + 1))) :=
        (summable_gdPathProj_term a hgd.2.2.1 hgd.2.2.2.1 hγ).comp_injective
          (add_left_injective N)
      have hgeom : Summable (fun k : ℕ ↦ A * ρ ^ N * ρ ^ k) :=
        (summable_geometric_of_lt_one hρ_pos.le hρ_lt).mul_left (A * ρ ^ N)
      calc |∑' k : ℕ, gdPathRatio r γ (k + N) * a (γ (k + N)) (γ (k + N + 1))|
          ≤ ∑' k : ℕ, |gdPathRatio r γ (k + N) * a (γ (k + N)) (γ (k + N + 1))| := by
            simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs.norm
        _ ≤ ∑' k : ℕ, (A * ρ ^ N * ρ ^ k) := by
            refine Summable.tsum_le_tsum (fun k ↦ ?_) hs.abs hgeom
            have hrat := gdPathRatio_pos_and_le hgd.2.2.2.1 hρ_le hγ (k + N)
            rw [abs_mul, abs_of_pos hrat.1]
            have hrat2 : gdPathRatio r γ (k + N) ≤ ρ ^ k * ρ ^ N := by
              simpa only [pow_add] using hrat.2
            calc gdPathRatio r γ (k + N) * |a (γ (k + N)) (γ (k + N + 1))|
                ≤ (ρ ^ k * ρ ^ N) * A :=
                  mul_le_mul hrat2 (hA_le _ _ (hγ (k + N))) (abs_nonneg _)
                    (mul_nonneg (pow_nonneg hρ_pos.le k) (pow_nonneg hρ_pos.le N))
              _ = A * ρ ^ N * ρ ^ k := by ring
        _ = A * ρ ^ N * (1 - ρ)⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one hρ_pos.le hρ_lt]
        _ = A / (1 - ρ) * ρ ^ N := by ring
    have hb1 := htail_bound γ₁ hγ₁.2
    have hb2 := htail_bound γ₂ hγ₂.2
    have htri := abs_sub (∑' k : ℕ, gdPathRatio r γ₂ (k + N) * a (γ₂ (k + N)) (γ₂ (k + N + 1)))
      (∑' k : ℕ, gdPathRatio r γ₁ (k + N) * a (γ₁ (k + N)) (γ₁ (k + N + 1)))
    have htwo : A / (1 - ρ) * ρ ^ N + A / (1 - ρ) * ρ ^ N = 2 * A / (1 - ρ) * ρ ^ N := by ring
    linarith
  have himg : gdVertexSet E r a u = gdPathProj r a '' S := by
    ext x
    simp [gdVertexSet_def, S, and_assoc]
  rw [himg]
  exact hS_comp.image_of_continuousOn hcontOn

/-- Every vertex set $C_u$ in a graph-directed construction is compact. -/
theorem isCompact_gdVertexSet [Finite V] {J : V → Set ℝ} {E : Set (V × V)} {r a : V → V → ℝ}
    (hgd : IsGraphDirectedConstruction J E r a) (u : V) :
    IsCompact (gdVertexSet E r a u) :=
  isCompact_gdVertexSet_aux hgd u

/-- The graph-directed self-similar set $K^*$ is compact. -/
theorem isCompact_gdAttractor [Finite V] {J : V → Set ℝ} {E : Set (V × V)} {r a : V → V → ℝ}
    (hgd : IsGraphDirectedConstruction J E r a) :
    IsCompact (gdAttractor E r a) :=
  isCompact_iUnion fun u ↦ isCompact_gdVertexSet hgd u

/-- The vertex sets $(C_u)_{u \in V}$ satisfy the graph-directed self-similar invariance equation
$C_u = \bigcup_{(u, v) \in E} f_{u,v}(C_v)$. -/
theorem gdVertexSet_eq_biUnion [Finite V] {J : V → Set ℝ} {E : Set (V × V)} {r a : V → V → ℝ}
    (hgd : IsGraphDirectedConstruction J E r a) (u : V) :
    gdVertexSet E r a u = ⋃ (v : V) (_ : (u, v) ∈ E), gdEdgeMap r a u v '' gdVertexSet E r a v := by
  ext x
  simp only [mem_gdVertexSet_iff, Set.mem_iUnion, Set.mem_image, exists_prop]
  constructor
  · rintro ⟨γ, rfl, hγ, rfl⟩
    refine ⟨γ 1, hγ 0, gdPathProj r a (fun n ↦ γ (n + 1)),
      ⟨fun n ↦ γ (n + 1), rfl, fun k ↦ hγ (k + 1), rfl⟩,
      (gdPathProj_shift a hgd.2.2.1 hgd.2.2.2.1 hγ).symm⟩
  · rintro ⟨v, huv, y, ⟨δ, rfl, hδ, rfl⟩, rfl⟩
    let γ : ℕ → V := fun n ↦ match n with | 0 => u | n + 1 => δ n
    have hγ : IsGDPath E γ := fun k ↦ by
      cases k with
      | zero => exact huv
      | succ k => exact hδ k
    refine ⟨γ, rfl, hγ, ?_⟩
    exact gdPathProj_shift a hgd.2.2.1 hgd.2.2.2.1 hγ

private lemma iterate_union_gdFamily {E : Set (V × V)} {r a : V → V → ℝ} {C : V → Set ℝ}
    (hC : ∀ u : V, C u = ⋃ (v : V) (_ : (u, v) ∈ E), gdEdgeMap r a u v '' C v) :
    ∀ (k : ℕ) (u : V),
      C u = {x : ℝ | ∃ γ : ℕ → V, γ 0 = u ∧ (∀ i < k, (γ i, γ (i + 1)) ∈ E) ∧
        ∃ y ∈ C (γ k), gdPathMap r a γ k y = x}
  | 0, u => by
    ext x
    simp only [Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, gdPathMap_zero, true_and,
      Set.mem_ofPred_eq]
    refine ⟨fun hx ↦ ⟨fun _ ↦ u, rfl, x, hx, rfl⟩, ?_⟩
    rintro ⟨γ, rfl, y, hy, rfl⟩
    exact hy
  | k + 1, u => by
    ext x
    rw [hC u]
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨v, huv, z, hz, rfl⟩
      rw [iterate_union_gdFamily hC k v] at hz
      obtain ⟨δ, rfl, hδ, y, hy, rfl⟩ := hz
      let γ : ℕ → V := fun n ↦ match n with | 0 => u | n + 1 => δ n
      refine ⟨γ, rfl, fun i hi ↦ ?_, y, hy, ?_⟩
      · cases i with
        | zero => exact huv
        | succ i => exact hδ i (by omega)
      · exact gdPathMap_shift r a γ k y
    · rintro ⟨γ, rfl, hγ, y, hy, rfl⟩
      refine ⟨γ 1, hγ 0 (Nat.zero_lt_succ k), gdPathMap r a (fun n ↦ γ (n + 1)) k y, ?_,
        (gdPathMap_shift r a γ k y).symm⟩
      rw [iterate_union_gdFamily hC k (γ 1)]
      exact ⟨fun n ↦ γ (n + 1), rfl, fun i hi ↦ hγ (i + 1) (by omega), y, hy, rfl⟩

/-- Any family $(C_u)_{u \in V}$ of nonempty compact subsets of $\mathbb{R}$ satisfying
$C_u = \bigcup_{(u, v) \in E} f_{u,v}(C_v)$ coincides with `gdVertexSet E r a`. -/
theorem eq_gdVertexSet_of_eq_biUnion [Finite V] {J : V → Set ℝ} {E : Set (V × V)}
    {r a : V → V → ℝ} (hgd : IsGraphDirectedConstruction J E r a) {C : V → Set ℝ}
    (hcomp : ∀ u : V, IsCompact (C u) ∧ (C u).Nonempty)
    (heq : ∀ u : V, C u = ⋃ (v : V) (_ : (u, v) ∈ E), gdEdgeMap r a u v '' C v) :
    C = gdVertexSet E r a := by
  funext u
  have _ : Nonempty V := ⟨u⟩
  obtain ⟨ρ, _, hρ_pos, hρ_lt, _, hρ_le, _⟩ :=
    exists_max_ratio_and_bound a hgd.2.2.1 hgd.2.2.2.1
  have hbd : ∃ B : ℝ, 0 ≤ B ∧ ∀ v : V, ∀ z ∈ C v, |z| ≤ B := by
    have hcomp_all : IsCompact (⋃ v : V, C v) := isCompact_iUnion fun v ↦ (hcomp v).1
    obtain ⟨B, hB⟩ := hcomp_all.isBounded.subset_closedBall 0
    refine ⟨max B 0, le_max_right B 0, fun v z hz ↦ ?_⟩
    have hz' := hB (Set.mem_iUnion.mpr ⟨v, hz⟩)
    rw [Metric.mem_closedBall, Real.dist_0_eq_abs] at hz'
    exact hz'.trans (le_max_left B 0)
  obtain ⟨B, _, hB⟩ := hbd
  apply Set.Subset.antisymm
  · intro x hx
    let _ : TopologicalSpace V := ⊥
    have _ : DiscreteTopology V := ⟨rfl⟩
    have _ : CompactSpace V := Finite.compactSpace
    have hstep : ∀ k : ℕ, ∃ γ : ℕ → V, γ 0 = u ∧ (∀ i < k, (γ i, γ (i + 1)) ∈ E) ∧
        ∃ y ∈ C (γ k), gdPathMap r a γ k y = x := fun k ↦ by
      have hx' := hx
      rw [iterate_union_gdFamily heq k u] at hx'
      exact hx'
    choose γ_seq hγ0 hγE y_seq hy_mem hy_eq using hstep
    obtain ⟨γ, _, φ, hφ_mono, hφ_lim⟩ :=
      isCompact_univ.isSeqCompact (fun k ↦ Set.mem_univ (γ_seq k))
    have hcoord : ∀ m : ℕ, ∀ᶠ k : ℕ in atTop, γ_seq (φ k) m = γ m := fun m ↦ by
      have hm := (continuous_apply m).tendsto γ |>.comp hφ_lim
      rw [nhds_discrete, tendsto_pure] at hm
      exact hm
    have hγ_u : γ 0 = u := by
      obtain ⟨k, hk⟩ := (hcoord 0).exists
      rw [← hk, hγ0 (φ k)]
    have hγ_path : IsGDPath E γ := fun m ↦ by
      have hev := (hcoord m).and (hcoord (m + 1)) |>.and (eventually_ge_atTop (m + 1))
      obtain ⟨k, ⟨hm1, hm2⟩, hge⟩ := hev.exists
      rw [← hm1, ← hm2]
      exact hγE (φ k) m (lt_of_lt_of_le (Nat.lt_succ_self m) (hge.trans (hφ_mono.id_le _)))
    refine ⟨γ, hγ_u, hγ_path, ?_⟩
    have hconv : Tendsto (fun k : ℕ ↦ gdPathMap r a γ k 0) atTop (𝓝 x) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have h_tend : Tendsto (fun k : ℕ ↦ B * ρ ^ k) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          Tendsto.const_mul B (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_pos.le hρ_lt)
      obtain ⟨N, hN⟩ := (h_tend.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
      refine ⟨N, fun k hk ↦ ?_⟩
      have hall : ∀ᶠ j : ℕ in atTop, ∀ i ∈ Finset.Iic k, γ_seq (φ j) i = γ i :=
        (eventually_all_finset (Finset.Iic k)).mpr fun i _ ↦ hcoord i
      obtain ⟨j, hj_eq', hj_ge⟩ := (hall.and (eventually_ge_atTop k)).exists
      have hj_eq : ∀ i ≤ k, γ_seq (φ j) i = γ i := fun i hi ↦ hj_eq' i (Finset.mem_Iic.mpr hi)
      have hk_le_φ : k ≤ φ j := hj_ge.trans (hφ_mono.id_le j)
      obtain ⟨d, hφ_eq⟩ := Nat.exists_eq_add_of_le hk_le_φ
      have hx_split : ∃ z ∈ C (γ k), gdPathMap r a γ k z = x := by
        have htail_in : ∀ m : ℕ, ∀ (δ : ℕ → V), (∀ i < m, (δ i, δ (i + 1)) ∈ E) →
            ∀ w ∈ C (δ m), gdPathMap r a δ m w ∈ C (δ 0) := by
          intro m
          induction m with
          | zero => intro _ _ w hw; exact hw
          | succ m ihm =>
            intro δ hδ w hw
            rw [gdPathMap_shift, heq (δ 0)]
            exact Set.mem_iUnion₂.mpr ⟨δ 1, hδ 0 (Nat.zero_lt_succ m),
              ⟨gdPathMap r a (fun n ↦ δ (n + 1)) m w,
                ihm (fun n ↦ δ (n + 1)) (fun i hi ↦ hδ (i + 1) (by omega)) w hw, rfl⟩⟩
        have hcomp_map : ∀ (m₁ m₂ : ℕ) (δ : ℕ → V) (w : ℝ),
            gdPathMap r a δ (m₁ + m₂) w =
              gdPathMap r a δ m₁ (gdPathMap r a (fun n ↦ δ (n + m₁)) m₂ w) := by
          intro m₁ m₂
          induction m₂ with
          | zero => intro _ _; simp
          | succ m₂ ihm₂ =>
            intro δ w
            rw [Nat.add_succ, gdPathMap_succ, ihm₂, gdPathMap_succ]
            congr 2
            rw [show m₁ + m₂ = m₂ + m₁ by omega, show m₂ + m₁ + 1 = m₂ + 1 + m₁ by omega]
        let z := gdPathMap r a (fun n ↦ γ_seq (φ j) (n + k)) d (y_seq (φ j))
        have hzC : z ∈ C (γ_seq (φ j) k) := by
          simpa only [zero_add] using
            htail_in d (fun n ↦ γ_seq (φ j) (n + k)) (fun i hi ↦ by
              rw [show i + 1 + k = (i + k) + 1 by omega]
              exact hγE (φ j) (i + k) (by omega)) (y_seq (φ j)) (by
              rw [show d + k = φ j by omega]
              exact hy_mem (φ j))
        rw [hj_eq k le_rfl] at hzC
        refine ⟨z, hzC, ?_⟩
        rw [← gdPathMap_congr hj_eq z, ← hcomp_map k d (γ_seq (φ j)) (y_seq (φ j)),
          ← hφ_eq, hy_eq (φ j)]
      obtain ⟨z, hzC, hzx⟩ := hx_split
      rw [← hzx, Real.dist_eq, gdPathMap_sub, zero_sub, mul_neg, abs_neg]
      have hrat := gdPathRatio_pos_and_le hgd.2.2.2.1 hρ_le hγ_path k
      rw [abs_mul, abs_of_pos hrat.1]
      exact lt_of_le_of_lt
        ((mul_le_mul hrat.2 (hB (γ k) z hzC) (abs_nonneg _)
          (pow_nonneg hρ_pos.le k)).trans_eq (mul_comm _ _))
        (hN k hk)
    exact tendsto_nhds_unique (tendsto_gdPathMap a hgd.2.2.1 hgd.2.2.2.1 hγ_path 0) hconv
  · rintro x ⟨γ, rfl, hγ, rfl⟩
    choose c hc using fun v : V ↦ (hcomp v).2
    have hmem_k : ∀ k : ℕ, gdPathMap r a γ k (c (γ k)) ∈ C (γ 0) := fun k ↦ by
      rw [iterate_union_gdFamily heq k (γ 0)]
      exact ⟨γ, rfl, fun i _ ↦ hγ i, c (γ k), hc (γ k), rfl⟩
    have hdiff : Tendsto (fun k : ℕ ↦ gdPathMap r a γ k (c (γ k)) - gdPathMap r a γ k 0)
        atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k ↦ ?_)
        (by simpa [zero_mul] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_pos.le hρ_lt).mul_const B)
      have hrat := gdPathRatio_pos_and_le hgd.2.2.2.1 hρ_le hγ k
      rw [gdPathMap_sub, sub_zero, Real.norm_eq_abs, abs_mul, abs_of_pos hrat.1]
      exact mul_le_mul hrat.2 (hB (γ k) (c (γ k)) (hc (γ k))) (abs_nonneg _)
        (pow_nonneg hρ_pos.le k)
    have htend : Tendsto (fun k : ℕ ↦ gdPathMap r a γ k (c (γ k))) atTop
        (𝓝 (gdPathProj r a γ)) := by
      have h := (tendsto_gdPathMap a hgd.2.2.1 hgd.2.2.2.1 hγ 0).add hdiff
      simpa only [add_sub_cancel, add_zero] using h
    exact (hcomp (γ 0)).1.isClosed.mem_of_tendsto htend (Eventually.of_forall hmem_k)

/-- Existence and uniqueness of the compact vertex family for a graph-directed construction in
$\mathbb{R}$: there exists a unique tuple $(C_u)_{u \in V}$ of nonempty compact subsets of
$\mathbb{R}$ satisfying $C_u = \bigcup_{(u, v) \in E} f_{u,v}(C_v)$ for every $u \in V$, namely
`gdVertexSet E r a`. -/
theorem existsUnique_gdVertexCompactFamily [Finite V] {J : V → Set ℝ} {E : Set (V × V)}
    {r a : V → V → ℝ} (hgd : IsGraphDirectedConstruction J E r a) :
    ∃! C : V → Set ℝ, (∀ u : V, IsCompact (C u) ∧ (C u).Nonempty) ∧
      ∀ u : V, C u = ⋃ (v : V) (_ : (u, v) ∈ E), gdEdgeMap r a u v '' C v :=
  ⟨gdVertexSet E r a,
    ⟨fun u ↦ ⟨isCompact_gdVertexSet hgd u, gdVertexSet_nonempty hgd u⟩,
      gdVertexSet_eq_biUnion hgd⟩,
    fun _ ⟨hcomp, heq⟩ ↦ eq_gdVertexSet_of_eq_biUnion hgd hcomp heq⟩

end DefinitionsAndExistence

/-! ### 2. Weighted incidence matrices, strong connectivity, and unique root $\Phi(t_0) = 1$ -/

section WeightedMatrixAndRoot

variable {V : Type*}

/-- The $t$-weighted incidence matrix $A^{(t)}$ of a directed graph $(V, E)$ with contraction
ratios $r : V \to V \to \mathbb{R}$, having entry $r_{u,v}^t$ when $(u, v) \in E$ and $0$ when
$(u, v) \notin E$. -/
def gdWeightMatrix (E : Set (V × V)) (r : V → V → ℝ) (t : ℝ) : Matrix V V ℝ :=
  Matrix.of fun u v ↦ @ite ℝ ((u, v) ∈ E) (Classical.propDecidable _) ((r u v) ^ t) 0

theorem gdWeightMatrix_def (E : Set (V × V)) (r : V → V → ℝ) (t : ℝ) :
    gdWeightMatrix E r t =
      Matrix.of fun u v ↦ @ite ℝ ((u, v) ∈ E) (Classical.propDecidable _) ((r u v) ^ t) 0 := rfl

@[simp, grind =]
theorem gdWeightMatrix_apply_of_mem {E : Set (V × V)} (r : V → V → ℝ) (t : ℝ) {u v : V}
    (h : (u, v) ∈ E) : gdWeightMatrix E r t u v = (r u v) ^ t := by
  simp [gdWeightMatrix, h]

@[simp, grind =]
theorem gdWeightMatrix_apply_of_not_mem {E : Set (V × V)} (r : V → V → ℝ) (t : ℝ) {u v : V}
    (h : (u, v) ∉ E) : gdWeightMatrix E r t u v = 0 := by
  simp [gdWeightMatrix, h]

theorem gdWeightMatrix_nonneg {E : Set (V × V)} {r : V → V → ℝ}
    (hr : ∀ u v : V, (u, v) ∈ E → 0 ≤ r u v) (t : ℝ) (u v : V) :
    0 ≤ gdWeightMatrix E r t u v := by
  by_cases h : (u, v) ∈ E
  · rw [gdWeightMatrix_apply_of_mem r t h]
    exact Real.rpow_nonneg (hr u v h) t
  · rw [gdWeightMatrix_apply_of_not_mem r t h]

theorem gdWeightMatrix_pos_iff {E : Set (V × V)} {r : V → V → ℝ}
    (hr : ∀ u v : V, (u, v) ∈ E → 0 < r u v) (t : ℝ) (u v : V) :
    0 < gdWeightMatrix E r t u v ↔ (u, v) ∈ E := by
  by_cases h : (u, v) ∈ E
  · simp [h, Real.rpow_pos_of_pos (hr u v h)]
  · simp [h]

/-- The spectral radius (Perron root) $\Phi(t)$ of the $t$-weighted incidence matrix $A^{(t)}$. -/
def gdPhi [Fintype V] (E : Set (V × V)) (r : V → V → ℝ) (t : ℝ) : ℝ :=
  Matrix.perronRoot (gdWeightMatrix E r t)

theorem gdPhi_def [Fintype V] (E : Set (V × V)) (r : V → V → ℝ) (t : ℝ) :
    gdPhi E r t = Matrix.perronRoot (gdWeightMatrix E r t) := rfl

theorem gdPhi_nonneg [Fintype V] (E : Set (V × V)) (r : V → V → ℝ) (t : ℝ) :
    0 ≤ gdPhi E r t :=
  Matrix.perronRoot_nonneg _

/-- Positive-length directed walk in $E$: there exist $k \ge 1$ and $\gamma : \mathbb{N} \to V$
with $\gamma_0 = u$, $\gamma_k = v$, and $(\gamma_i, \gamma_{i+1}) \in E$ for all $i < k$. -/
def HasDirectedWalkPos (E : Set (V × V)) (u v : V) : Prop :=
  ∃ (k : ℕ) (γ : ℕ → V), 1 ≤ k ∧ γ 0 = u ∧ γ k = v ∧ ∀ i < k, (γ i, γ (i + 1)) ∈ E

theorem hasDirectedWalkPos_def (E : Set (V × V)) (u v : V) :
    HasDirectedWalkPos E u v ↔
      ∃ (k : ℕ) (γ : ℕ → V), 1 ≤ k ∧ γ 0 = u ∧ γ k = v ∧ ∀ i < k, (γ i, γ (i + 1)) ∈ E :=
  Iff.rfl

/-- A directed graph $(V, E)$ is strongly connected if every ordered pair of vertices $(u, v)$ is
joined by a positive-length directed walk in $E$. -/
def IsStronglyConnectedGraph (E : Set (V × V)) : Prop :=
  ∀ u v : V, HasDirectedWalkPos E u v

theorem isStronglyConnectedGraph_def (E : Set (V × V)) :
    IsStronglyConnectedGraph E ↔ ∀ u v : V, HasDirectedWalkPos E u v := Iff.rfl

private lemma pow_gdWeightMatrix_pos_iff [Fintype V] [DecidableEq V] {E : Set (V × V)}
    {r : V → V → ℝ} (hr : ∀ u v : V, (u, v) ∈ E → 0 < r u v) (t : ℝ) :
    ∀ (k : ℕ) (u v : V), 1 ≤ k →
      (0 < ((gdWeightMatrix E r t) ^ k) u v ↔
        ∃ γ : ℕ → V, γ 0 = u ∧ γ k = v ∧ ∀ i < k, (γ i, γ (i + 1)) ∈ E) := by
  intro k
  induction k with
  | zero => intro _ _ hk; omega
  | succ k ih =>
    intro u v _
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [pow_one, gdWeightMatrix_pos_iff hr]
      constructor
      · intro huv
        exact ⟨fun n ↦ if n = 0 then u else v, rfl, by simp, fun i hi ↦ by
          obtain rfl : i = 0 := by omega
          simpa using huv⟩
      · rintro ⟨γ, rfl, rfl, hγ⟩
        exact hγ 0 Nat.zero_lt_one
    · rw [pow_succ, Matrix.mul_apply]
      have hnn : ∀ w : V, 0 ≤ ((gdWeightMatrix E r t) ^ k) u w * gdWeightMatrix E r t w v :=
        fun w ↦ mul_nonneg
          (Matrix.pow_apply_nonneg (gdWeightMatrix_nonneg (fun a b hab ↦ (hr a b hab).le) t) k u w)
          (gdWeightMatrix_nonneg (fun a b hab ↦ (hr a b hab).le) t w v)
      constructor
      · intro hsum
        obtain ⟨w, _, hw⟩ := (Finset.sum_pos_iff_of_nonneg fun w _ ↦ hnn w).mp hsum
        have hw1 : 0 < ((gdWeightMatrix E r t) ^ k) u w :=
          lt_of_le_of_ne (Matrix.pow_apply_nonneg
            (gdWeightMatrix_nonneg (fun a b hab ↦ (hr a b hab).le) t) k u w)
            fun h0 ↦ hw.ne' (by rw [← h0, zero_mul])
        have hw2 : 0 < gdWeightMatrix E r t w v :=
          lt_of_le_of_ne (gdWeightMatrix_nonneg (fun a b hab ↦ (hr a b hab).le) t w v)
            fun h0 ↦ hw.ne' (by rw [← h0, mul_zero])
        obtain ⟨γ₀, h0, hlast, hpath⟩ := (ih u w hk).mp hw1
        have hwv : (w, v) ∈ E := (gdWeightMatrix_pos_iff hr t w v).mp hw2
        let γ : ℕ → V := fun n ↦ if n ≤ k then γ₀ n else v
        refine ⟨γ, by simp [γ, h0], by simp [γ], fun i hi ↦ ?_⟩
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
        · simp [γ, hlt.le, Nat.succ_le_of_lt hlt, hpath i hlt]
        · simp [γ, hlast, hwv]
      · rintro ⟨γ, rfl, rfl, hpath⟩
        have hw1 : 0 < ((gdWeightMatrix E r t) ^ k) (γ 0) (γ k) :=
          (ih (γ 0) (γ k) hk).mpr ⟨γ, rfl, rfl, fun i hi ↦ hpath i (by omega)⟩
        have hw2 : 0 < gdWeightMatrix E r t (γ k) (γ (k + 1)) :=
          (gdWeightMatrix_pos_iff hr t _ _).mpr (hpath k (Nat.lt_succ_self k))
        exact Finset.sum_pos' (fun w _ ↦ hnn w) ⟨γ k, Finset.mem_univ _, mul_pos hw1 hw2⟩

/-- Positive-length matrix access in $A^{(t)}$ is equivalent to a positive-length directed walk in
$E$ whenever all edge ratios in $E$ are strictly positive. -/
theorem hasAccess_gdWeightMatrix_iff [Fintype V] [DecidableEq V] {E : Set (V × V)}
    {r : V → V → ℝ} (hr : ∀ u v : V, (u, v) ∈ E → 0 < r u v) (t : ℝ) (u v : V) :
    Matrix.HasAccess (gdWeightMatrix E r t) u v ↔ HasDirectedWalkPos E u v := by
  simp only [Matrix.hasAccess_def, hasDirectedWalkPos_def]
  refine ⟨fun ⟨k, hk, hpos⟩ ↦ ?_, fun ⟨k, γ, hk, h0, hk_eq, hpath⟩ ↦
    ⟨k, hk, (pow_gdWeightMatrix_pos_iff hr t k u v hk).mpr ⟨γ, h0, hk_eq, hpath⟩⟩⟩
  obtain ⟨γ, h0, hk_eq, hpath⟩ := (pow_gdWeightMatrix_pos_iff hr t k u v hk).mp hpos
  exact ⟨k, γ, hk, h0, hk_eq, hpath⟩

/-- Irreducibility of $A^{(t)}$ is equivalent to strong connectivity of $(V, E)$ whenever all edge
ratios in $E$ are strictly positive. -/
theorem isIrreducible_gdWeightMatrix_iff [Finite V] {E : Set (V × V)} {r : V → V → ℝ}
    (hr : ∀ u v : V, (u, v) ∈ E → 0 < r u v) (t : ℝ) :
    (gdWeightMatrix E r t).IsIrreducible ↔ IsStronglyConnectedGraph E := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  rw [Matrix.isIrreducible_iff_forall_hasAccess
    (gdWeightMatrix_nonneg (fun u v huv ↦ (hr u v huv).le) t), isStronglyConnectedGraph_def]
  exact forall₂_congr fun u v ↦ hasAccess_gdWeightMatrix_iff hr t u v

theorem exists_min_max_edge_ratio [Finite V] [Nonempty V] {E : Set (V × V)}
    {r : V → V → ℝ} (h_out : ∀ u : V, ∃ v : V, (u, v) ∈ E)
    (h_ratio : ∀ u v : V, (u, v) ∈ E → 0 < r u v ∧ r u v < 1) :
    ∃ r_min r_max : ℝ, 0 < r_min ∧ r_min ≤ r_max ∧ r_max < 1 ∧
      ∀ u v : V, (u, v) ∈ E → r_min ≤ r u v ∧ r u v ≤ r_max := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  let EF : Finset (V × V) := Finset.univ.filter (· ∈ E)
  obtain ⟨u₀⟩ := ‹Nonempty V›
  obtain ⟨v₀, hv₀⟩ := h_out u₀
  have hmem₀ : (u₀, v₀) ∈ EF := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₀⟩
  have hEF : EF.Nonempty := ⟨(u₀, v₀), hmem₀⟩
  let r_min : ℝ := EF.inf' hEF (fun p ↦ r p.1 p.2)
  let r_max : ℝ := EF.sup' hEF (fun p ↦ r p.1 p.2)
  have hmin_pos : 0 < r_min := by
    rw [Finset.lt_inf'_iff]
    intro p hp
    exact (h_ratio p.1 p.2 (Finset.mem_filter.mp hp).2).1
  have hmax_lt : r_max < 1 := by
    rw [Finset.sup'_lt_iff]
    intro p hp
    exact (h_ratio p.1 p.2 (Finset.mem_filter.mp hp).2).2
  have hle : r_min ≤ r_max :=
    (Finset.inf'_le (fun p : V × V ↦ r p.1 p.2) hmem₀).trans
      (Finset.le_sup' (fun p : V × V ↦ r p.1 p.2) hmem₀)
  refine ⟨r_min, r_max, hmin_pos, hle, hmax_lt, fun u v huv ↦ ?_⟩
  have hm : (u, v) ∈ EF := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩
  exact ⟨Finset.inf'_le (fun p : V × V ↦ r p.1 p.2) hm,
    Finset.le_sup' (fun p : V × V ↦ r p.1 p.2) hm⟩

private lemma gdPhi_strictAnti_and_lipschitz [Fintype V] [Nonempty V] {E : Set (V × V)}
    {r : V → V → ℝ} (h_out : ∀ u : V, ∃ v : V, (u, v) ∈ E)
    (h_ratio : ∀ u v : V, (u, v) ∈ E → 0 < r u v ∧ r u v < 1)
    (hsc : IsStronglyConnectedGraph E) :
    StrictAnti (gdPhi E r) ∧ Continuous (gdPhi E r) ∧
      (1 ≤ gdPhi E r 0) ∧ Tendsto (gdPhi E r) atTop (𝓝 0) := by
  have hr_pos : ∀ u v : V, (u, v) ∈ E → 0 < r u v := fun u v h ↦ (h_ratio u v h).1
  obtain ⟨r_min, r_max, hrmin_pos, hrmin_le, hrmax_lt, hbounds⟩ :=
    exists_min_max_edge_ratio h_out h_ratio
  have hirr : ∀ t : ℝ, (gdWeightMatrix E r t).IsIrreducible :=
    fun t ↦ (isIrreducible_gdWeightMatrix_iff hr_pos t).mpr hsc
  have hpinch : ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ →
      r_min ^ (t₂ - t₁) * gdPhi E r t₁ ≤ gdPhi E r t₂ ∧
      gdPhi E r t₂ ≤ r_max ^ (t₂ - t₁) * gdPhi E r t₁ := fun t₁ t₂ ht ↦ by
    have hd : 0 ≤ t₂ - t₁ := sub_nonneg.mpr ht
    obtain ⟨ρ₁, hρ₁_pos, w₁, hw₁_pos, hw₁_eq⟩ := (hirr t₁).exists_mulVec_eq_smul
    have hρ₁_phi : gdPhi E r t₁ = ρ₁ :=
      Matrix.perronRoot_eq_of_isIrreducible_mulVec (hirr t₁) hρ₁_pos.le hw₁_pos hw₁_eq
    obtain ⟨ρ₂, hρ₂_pos, w₂, hw₂_pos, hw₂_eq⟩ := (hirr t₂).exists_mulVec_eq_smul
    have hρ₂_phi : gdPhi E r t₂ = ρ₂ :=
      Matrix.perronRoot_eq_of_isIrreducible_mulVec (hirr t₂) hρ₂_pos.le hw₂_pos hw₂_eq
    have hw₁_ne : w₁ ≠ 0 := by
      obtain ⟨u₀⟩ := ‹Nonempty V›
      exact fun h0 ↦ (hw₁_pos u₀).ne' (congrFun h0 u₀)
    have hw₁_nn : 0 ≤ w₁ := fun u ↦ (hw₁_pos u).le
    have hentry : ∀ u v : V,
        r_min ^ (t₂ - t₁) * gdWeightMatrix E r t₁ u v ≤ gdWeightMatrix E r t₂ u v ∧
        gdWeightMatrix E r t₂ u v ≤ r_max ^ (t₂ - t₁) * gdWeightMatrix E r t₁ u v := fun u v ↦ by
      by_cases huv : (u, v) ∈ E
      · rw [gdWeightMatrix_apply_of_mem r t₁ huv, gdWeightMatrix_apply_of_mem r t₂ huv]
        have hrpow_eq : r u v ^ t₂ = r u v ^ (t₂ - t₁) * r u v ^ t₁ := by
          rw [← Real.rpow_add (hr_pos u v huv), sub_add_cancel]
        rw [hrpow_eq]
        exact ⟨mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hrmin_pos.le (hbounds u v huv).1 hd)
            (Real.rpow_nonneg (hr_pos u v huv).le t₁),
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (hr_pos u v huv).le (hbounds u v huv).2 hd)
            (Real.rpow_nonneg (hr_pos u v huv).le t₁)⟩
      · simp [huv]
    have hlow_vec : (r_min ^ (t₂ - t₁) * ρ₁) • w₁ ≤ gdWeightMatrix E r t₂ *ᵥ w₁ := fun u ↦ by
      have hu1 := congrFun hw₁_eq u
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hu1 ⊢
      rw [mul_assoc, ← hu1, Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ ↦ ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hentry u v).1 (hw₁_pos v).le
    have hhigh_vec : gdWeightMatrix E r t₂ *ᵥ w₁ ≤ (r_max ^ (t₂ - t₁) * ρ₁) • w₁ := fun u ↦ by
      have hu1 := congrFun hw₁_eq u
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hu1 ⊢
      rw [mul_assoc, ← hu1, Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ ↦ ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hentry u v).2 (hw₁_pos v).le
    have hnn₂ := (hirr t₂).nonneg
    have hw₂_nn : 0 ≤ w₂ := fun u ↦ (hw₂_pos u).le
    have hw₂_ne : w₂ ≠ 0 := by
      obtain ⟨u₀⟩ := ‹Nonempty V›
      exact fun h0 ↦ (hw₂_pos u₀).ne' (congrFun h0 u₀)
    rw [hρ₁_phi, hρ₂_phi]
    exact ⟨Matrix.le_of_smul_le_mulVec hnn₂ hw₂_pos hw₂_eq.le hw₁_nn hw₁_ne hlow_vec,
      Matrix.le_of_smul_le_mulVec hnn₂ hw₁_pos hhigh_vec hw₂_nn hw₂_ne hw₂_eq.ge⟩
  have hanti : StrictAnti (gdPhi E r) := fun t₁ t₂ ht ↦ by
    have hpos₁ : 0 < gdPhi E r t₁ := Matrix.perronRoot_pos_of_isIrreducible (hirr t₁)
    have hpow_lt : r_max ^ (t₂ - t₁) < 1 :=
      Real.rpow_lt_one (hrmin_pos.le.trans hrmin_le) hrmax_lt (sub_pos.mpr ht)
    calc gdPhi E r t₂ ≤ r_max ^ (t₂ - t₁) * gdPhi E r t₁ := (hpinch t₁ t₂ ht.le).2
      _ < 1 * gdPhi E r t₁ := mul_lt_mul_of_pos_right hpow_lt hpos₁
      _ = gdPhi E r t₁ := one_mul _
  have hcont : Continuous (gdPhi E r) := by
    rw [continuous_iff_continuousAt]
    intro t₀
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hpos₀ : 0 < gdPhi E r t₀ := Matrix.perronRoot_pos_of_isIrreducible (hirr t₀)
    have hcont1 : Continuous (fun δ : ℝ ↦ (1 - r_min ^ δ) * gdPhi E r t₀) :=
      (continuous_const.sub (Real.continuous_const_rpow hrmin_pos.ne')).mul continuous_const
    have hcont2 : Continuous (fun δ : ℝ ↦ (r_min ^ (-δ) - 1) * gdPhi E r t₀) :=
      (((Real.continuous_const_rpow hrmin_pos.ne').comp continuous_neg).sub continuous_const).mul
        continuous_const
    have hlim1 : Tendsto (fun δ : ℝ ↦ (1 - r_min ^ δ) * gdPhi E r t₀) (𝓝 0) (𝓝 0) := by
      simpa using hcont1.tendsto 0
    have hlim2 : Tendsto (fun δ : ℝ ↦ (r_min ^ (-δ) - 1) * gdPhi E r t₀) (𝓝 0) (𝓝 0) := by
      simpa using hcont2.tendsto 0
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp hlim1 ε hε)
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp hlim2 ε hε)
    refine Metric.eventually_nhds_iff.mpr ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun t ht ↦ ?_⟩
    rw [Real.dist_eq] at ht ⊢
    rcases le_total t₀ t with hle | hle
    · have h1 := (hpinch t₀ t hle).1
      have h2 : gdPhi E r t ≤ gdPhi E r t₀ := hanti.antitone hle
      have hd_lt : dist (t - t₀) 0 < δ₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr hle)]
        have ht' : t - t₀ < min δ₁ δ₂ := by
          rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at ht
        exact ht'.trans_le (min_le_left _ _)
      have hb := hδ₁ hd_lt
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (sub_nonneg.mpr
          (Real.rpow_le_one hrmin_pos.le (hrmin_le.trans hrmax_lt.le) (sub_nonneg.mpr hle)))
          hpos₀.le)] at hb
      rw [abs_of_nonpos (sub_nonpos.mpr h2)]
      linarith
    · have h1 := (hpinch t t₀ hle).1
      have h2 : gdPhi E r t₀ ≤ gdPhi E r t := hanti.antitone hle
      have hrpow_pos : 0 < r_min ^ (t₀ - t) := Real.rpow_pos_of_pos hrmin_pos _
      have hupper : gdPhi E r t ≤ r_min ^ (-(t₀ - t)) * gdPhi E r t₀ := by
        rw [Real.rpow_neg hrmin_pos.le]
        exact (le_inv_mul_iff₀ hrpow_pos).mpr h1
      have hd_lt : dist (t₀ - t) 0 < δ₂ := by
        rw [Real.dist_eq, sub_zero, abs_sub_comm]
        exact ht.trans_le (min_le_right _ _)
      have hb := hδ₂ hd_lt
      have hge1 : 1 ≤ r_min ^ (-(t₀ - t)) := by
        rw [Real.rpow_neg hrmin_pos.le]
        exact (one_le_inv₀ hrpow_pos).mpr
          (Real.rpow_le_one hrmin_pos.le (hrmin_le.trans hrmax_lt.le) (sub_nonneg.mpr hle))
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hge1) hpos₀.le)] at hb
      rw [abs_of_nonneg (sub_nonneg.mpr h2)]
      linarith
  have hge1 : 1 ≤ gdPhi E r 0 := by
    refine Matrix.le_perronRoot_of_le_rowSum
      (gdWeightMatrix_nonneg (fun u v h ↦ (hr_pos u v h).le) 0) zero_le_one fun u ↦ ?_
    obtain ⟨v, huv⟩ := h_out u
    calc (1 : ℝ) = gdWeightMatrix E r 0 u v := by simp [huv]
      _ ≤ ∑ w : V, gdWeightMatrix E r 0 u w :=
          Finset.single_le_sum
            (fun w _ ↦ gdWeightMatrix_nonneg (fun a b h ↦ (hr_pos a b h).le) 0 u w)
            (Finset.mem_univ v)
  have htend0 : Tendsto (gdPhi E r) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ r_max ^ t * gdPhi E r 0) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (gdPhi_nonneg E r t)]
      simpa only [sub_zero] using (hpinch 0 t ht).2
    · have hr0 : Tendsto (fun t : ℝ ↦ r_max ^ t) atTop (𝓝 0) :=
        tendsto_rpow_atTop_of_base_lt_one r_max (by linarith [hrmin_pos, hrmin_le]) hrmax_lt
      simpa only [zero_mul] using hr0.mul_const (gdPhi E r 0)
  exact ⟨hanti, hcont, hge1, htend0⟩

/-- Given any strongly connected directed graph $(V, E)$ with no sink vertices and edge
contraction ratios in $(0, 1)$, there exists a unique real exponent $t_0 \ge 0$ satisfying
$\Phi(t_0) = 1$. -/
theorem existsUnique_gdPhi_eq_one_of_ratios [Fintype V] [Nonempty V] {E : Set (V × V)}
    {r : V → V → ℝ} (h_out : ∀ u : V, ∃ v : V, (u, v) ∈ E)
    (h_ratio : ∀ u v : V, (u, v) ∈ E → 0 < r u v ∧ r u v < 1)
    (hsc : IsStronglyConnectedGraph E) :
    ∃! t₀ : ℝ, 0 ≤ t₀ ∧ gdPhi E r t₀ = 1 := by
  obtain ⟨hanti, hcont, hge1, htend0⟩ :=
    gdPhi_strictAnti_and_lipschitz h_out h_ratio hsc
  obtain ⟨T, hT_lt, hT_ge⟩ :=
    ((htend0.eventually (gt_mem_nhds zero_lt_one)).and (eventually_ge_atTop (0 : ℝ))).exists
  have hivt : (1 : ℝ) ∈ Set.Icc (gdPhi E r T) (gdPhi E r 0) := ⟨hT_lt.le, hge1⟩
  have hmem := intermediate_value_Icc' hT_ge hcont.continuousOn hivt
  obtain ⟨t₀, ht₀_Icc, ht₀_eq⟩ := hmem
  refine ⟨t₀, ⟨ht₀_Icc.1, ht₀_eq⟩, fun t₁ ⟨_, ht₁_eq⟩ ↦ ?_⟩
  exact hanti.injective (ht₁_eq.trans ht₀_eq.symm)

/-- For any strongly connected graph-directed construction on a nonempty vertex set, there exists a
unique real exponent $t_0 \ge 0$ satisfying $\Phi(t_0) = 1$. -/
theorem existsUnique_gdPhi_eq_one [Fintype V] [Nonempty V] {J : V → Set ℝ} {E : Set (V × V)}
    {r a : V → V → ℝ} (hgd : IsGraphDirectedConstruction J E r a)
    (hsc : IsStronglyConnectedGraph E) :
    ∃! t₀ : ℝ, 0 ≤ t₀ ∧ gdPhi E r t₀ = 1 :=
  existsUnique_gdPhi_eq_one_of_ratios hgd.2.2.1 hgd.2.2.2.1 hsc

end WeightedMatrixAndRoot

end Papers.arxiv_1406_3263
