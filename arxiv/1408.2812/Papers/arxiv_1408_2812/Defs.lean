module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Wrochna, "Homomorphism
   Reconfiguration via Homotopy", arXiv:1408.2812 (v2), https://arxiv.org/abs/1408.2812, DOI:
   https://doi.org/10.1137/17m1122578. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.LoopGraph.Basic
public import PaperLib.Combinatorics.SimpleGraph.LoopGraph.Groupoid
public import PaperLib.Combinatorics.StructuralDecomposition.StringGraph
public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.Partition

/-!
# Homomorphism Reconfiguration: Core Definitions, Vertex Walks, and Encodings

Core mathematical definitions and uniform complexity-theoretic encodings for *Homomorphism
reconfiguration via homotopy* (`arXiv:1408.2812v2`, `homoReconf.tex`):

1. **Walk mapping & homomorphism recoloring graph (`Papers.arxiv_1408_2812.mapWalk`,
   `Papers.arxiv_1408_2812.homRecoloringGraph`, `Papers.arxiv_1408_2812.recolorAt`)**:
   maps simple-graph walks along `toLoopHom G H` and defines the solution graph $\Hom_1(G, H)$
   whose vertices are $H$-colorings and whose edges flip one vertex color.
2. **Monochromatic neighbor color & vertex walks (`stepNeighborColor`, `stepWalk`,
   `vertexWalk`)**: extracts the unique common neighbor color $h$ during a step at $v$ and
   builds the vertex walk $S(v)$ with length identity $2 |S| = \sum_{v} |S(v)|$.
3. **Realizability, topological validity, tight closed walks, and dart digraphs (`IsRealizable`,
   `IsTopologicallyValid`, `IsFrozenVertex`, `IsTightClosedWalk`, `TightDartStep`)**: backtrack
   homotopy classes, frozen vertices, $\alpha$-tight closed walks, and the oriented-edge transition
   relation.
4. **Uniform complexity instances and bitstring encodings (`TightWalkInstance`,
   `encodeTightWalkInstance`, `HomReconfInstance`, `encodeHomReconf`, `homReconfLanguage`,
   `looplessHomReconfLanguage`, `ShortestHomReconfInstance`, `encodeShortestHomReconf`,
   `shortestHomReconfLanguage`, `looplessShortestHomReconfLanguage`)**: injective finite-alphabet
   encodings where both the target graph `H` and the source graph `G` are part of the input.

## Main declarations

- `Papers.arxiv_1408_2812.mapSimpleAdj`, `Papers.arxiv_1408_2812.mapWalk`,
  `Papers.arxiv_1408_2812.homRecoloringGraph`, `Papers.arxiv_1408_2812.recolorAt`,
  `Papers.arxiv_1408_2812.stepVertex`, `Papers.arxiv_1408_2812.stepNeighborColor`,
  `Papers.arxiv_1408_2812.stepWalk`, `Papers.arxiv_1408_2812.vertexWalk`,
  `Papers.arxiv_1408_2812.two_mul_length_eq_sum_length_vertexWalk`
- `Papers.arxiv_1408_2812.IsRealizable`, `Papers.arxiv_1408_2812.IsTopologicallyValid`,
  `Papers.arxiv_1408_2812.IsFrozenVertex`,
  `Papers.arxiv_1408_2812.vertexWalk_eq_nil_of_isFrozen`,
  `Papers.arxiv_1408_2812.IsTightClosedWalk`, `Papers.arxiv_1408_2812.TightDartStep`
- `Papers.arxiv_1408_2812.TightWalkInstance`,
  `Papers.arxiv_1408_2812.encodeTightWalkInstance`,
  `Papers.arxiv_1408_2812.HomReconfInstance`, `Papers.arxiv_1408_2812.encodeHomReconf`,
  `Papers.arxiv_1408_2812.IsHomColoring`, `Papers.arxiv_1408_2812.homReconfLanguage`,
  `Papers.arxiv_1408_2812.looplessHomReconfLanguage`,
  `Papers.arxiv_1408_2812.ShortestHomReconfInstance`,
  `Papers.arxiv_1408_2812.encodeShortestHomReconf`,
  `Papers.arxiv_1408_2812.shortestHomReconfLanguage`,
  `Papers.arxiv_1408_2812.looplessShortestHomReconfLanguage`

## Source correspondence

- `homoReconf.tex` (`arXiv:1408.2812v2`, March 2017):
  - Lines 87–91, 178–180 ($\Hom_1(G, H)$, $H$-Recoloring, Shortest $H$-Recoloring, uniform in $H$)
  - Lines 182–188 (recoloring steps and unique neighbor color $h$)
  - Lines 258–280 (Section 3: vertex walk $S(v)$, `IsRealizable`, mapped walks $\alpha(W)$)
  - Lines 381–387 (Definition 4.2, `\label{def:topoValidDef}`, `IsTopologicallyValid`)
  - Lines 435–438, 486–487 (Section 5: `IsFrozenVertex`, `IsTightClosedWalk`, `TightDartStep`)
-/

public section

namespace Papers.arxiv_1408_2812

open PaperLib SimpleGraph LoopGraph Computability

section WalkMapping

variable {V W : Type*} {G : SimpleGraph V} {H : LoopGraph W}

/-- Apply an `H`-coloring `α : toLoopHom G H` to a `SimpleGraph.Adj` edge. -/
theorem mapSimpleAdj (α : toLoopHom G H) {u v : V} (h : G.Adj u v) : H.Adj (α u) (α v) :=
  α.map_adj ((toLoopGraph_adj G u v).mpr h)

/-- Image of a walk `p : G.Walk u v` in `H` under a homomorphism `α : toLoopHom G H`. -/
def mapWalk (α : toLoopHom G H) {u v : V} (p : G.Walk u v) : H.Walk (α u) (α v) :=
  (SimpleGraph.Walk.toLoopGraph p).map α

theorem mapWalk_def (α : toLoopHom G H) {u v : V} (p : G.Walk u v) :
    mapWalk α p = (SimpleGraph.Walk.toLoopGraph p).map α := by rfl

@[simp, grind =]
theorem mapWalk_nil (α : toLoopHom G H) (u : V) :
    mapWalk α (SimpleGraph.Walk.nil : G.Walk u u) = .nil := by
  simp [mapWalk_def]

@[simp, grind =]
theorem mapWalk_cons (α : toLoopHom G H) {u x v : V} (h : G.Adj u x) (p : G.Walk x v) :
    mapWalk α (SimpleGraph.Walk.cons h p) =
      .cons (mapSimpleAdj α h) (mapWalk α p) := by
  simp [mapWalk_def]

@[simp, grind =]
theorem mapWalk_append (α : toLoopHom G H) {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    mapWalk α (p.append q) = (mapWalk α p).append (mapWalk α q) := by
  simp [mapWalk_def]

@[simp, grind =]
theorem mapWalk_concat (α : toLoopHom G H) {u v w : V} (p : G.Walk u v) (h : G.Adj v w) :
    mapWalk α (p.concat h) = (mapWalk α p).concat (mapSimpleAdj α h) := by
  rw [SimpleGraph.Walk.concat_eq_append, LoopGraph.Walk.concat_eq_append, mapWalk_append,
    mapWalk_cons, mapWalk_nil]

@[simp, grind =]
theorem mapWalk_reverse (α : toLoopHom G H) {u v : V} (p : G.Walk u v) :
    mapWalk α p.reverse = (mapWalk α p).reverse := by
  simp [mapWalk_def]

@[simp, grind =]
theorem length_mapWalk (α : toLoopHom G H) {u v : V} (p : G.Walk u v) :
    (mapWalk α p).length = p.length := by
  simp [mapWalk_def]

@[simp, grind =]
theorem snd_mapWalk (α : toLoopHom G H) {u v : V} (p : G.Walk u v) :
    (mapWalk α p).snd = α p.snd := by
  cases p <;> simp [mapWalk_def]

end WalkMapping

section RecoloringGraph

variable {V W : Type*}

/-- The homomorphism reconfiguration graph $\Hom_1(G, H)$: its vertices are $H$-colorings
`toLoopHom G H`, and two $H$-colorings are adjacent iff they differ at exactly one vertex. -/
def homRecoloringGraph (G : SimpleGraph V) (H : LoopGraph W) :
    SimpleGraph (toLoopHom G H) where
  Adj σ τ := σ ≠ τ ∧ ∃ v : V, ∀ w : V, w ≠ v → σ w = τ w
  symm := ⟨fun _ _ ⟨hne, v, heq⟩ ↦ ⟨hne.symm, v, fun w hw ↦ (heq w hw).symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

theorem homRecoloringGraph_def (G : SimpleGraph V) (H : LoopGraph W) :
    homRecoloringGraph G H =
      { Adj := fun σ τ ↦ σ ≠ τ ∧ ∃ v : V, ∀ w : V, w ≠ v → σ w = τ w
        symm := ⟨fun _ _ ⟨hne, v, heq⟩ ↦ ⟨hne.symm, v, fun w hw ↦ (heq w hw).symm⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := by rfl

@[simp, grind =]
theorem homRecoloringGraph_adj {G : SimpleGraph V} {H : LoopGraph W} {σ τ : toLoopHom G H} :
    (homRecoloringGraph G H).Adj σ τ ↔ σ ≠ τ ∧ ∃ v : V, ∀ w : V, w ≠ v → σ w = τ w := by rfl

/-- Two $H$-colorings are adjacent in $\Hom_1(G, H)$ iff they differ at a unique vertex. -/
theorem homRecoloringGraph_adj_iff_existsUnique {G : SimpleGraph V} {H : LoopGraph W}
    {σ τ : toLoopHom G H} :
    (homRecoloringGraph G H).Adj σ τ ↔ ∃! v : V, σ v ≠ τ v := by
  rw [homRecoloringGraph_adj]
  refine ⟨fun ⟨hne, v, heq⟩ ↦ ?_, fun ⟨v, hne, huniq⟩ ↦ ?_⟩
  · obtain ⟨u, hu⟩ := DFunLike.ne_iff.mp hne
    obtain rfl : u = v := by_contra fun h ↦ hu (heq u h)
    exact ⟨u, hu, fun w hw ↦ by_contra fun hwu ↦ hw (heq w hwu)⟩
  · exact ⟨fun h ↦ hne (DFunLike.congr_fun h v), v,
      fun w hw ↦ by_contra fun hne' ↦ hw (huniq w hne')⟩

/-- Distinctness at `v` and agreement away from `v` imply adjacency in $\Hom_1(G, H)$. -/
theorem homRecoloringGraph_adj_of_ne {G : SimpleGraph V} {H : LoopGraph W} {σ τ : toLoopHom G H}
    (v : V) (hv : σ v ≠ τ v) (heq : ∀ w : V, w ≠ v → σ w = τ w) :
    (homRecoloringGraph G H).Adj σ τ :=
  (homRecoloringGraph_adj).mpr ⟨fun h ↦ hv (DFunLike.congr_fun h v), v, heq⟩

/-- Recolor a single vertex `v` in `σ : toLoopHom G H` to `b` when every neighbor of `v` in
`G` is adjacent to `b` in `H`. -/
noncomputable def recolorAt {G : SimpleGraph V} {H : LoopGraph W} (σ : toLoopHom G H)
    (v : V) (b : W) (hadj : ∀ w : V, G.Adj v w → H.Adj b (σ w)) : toLoopHom G H :=
  let _ := Classical.propDecidable
  ⟨fun u ↦ if u = v then b else σ u, fun {x y} hxy ↦ by
    have hxy' : G.Adj x y := (toLoopGraph_adj G x y).mp hxy
    by_cases hx : x = v <;> by_cases hy : y = v <;> simp only [hx, hy, ↓reduceIte]
    · exact (G.ne_of_adj hxy' (hx.trans hy.symm)).elim
    · subst hx; exact hadj y hxy'
    · subst hy; exact H.adj_symm (hadj x hxy'.symm)
    · exact mapSimpleAdj σ hxy'⟩

@[simp, grind =]
theorem recolorAt_apply_self {G : SimpleGraph V} {H : LoopGraph W} (σ : toLoopHom G H)
    (v : V) (b : W) (hadj : ∀ w : V, G.Adj v w → H.Adj b (σ w)) :
    recolorAt σ v b hadj v = b := by
  dsimp only [recolorAt]; exact ite_eq_left rfl

@[simp, grind =]
theorem recolorAt_apply_ne {G : SimpleGraph V} {H : LoopGraph W} (σ : toLoopHom G H)
    {v u : V} (b : W) (hadj : ∀ w : V, G.Adj v w → H.Adj b (σ w)) (huv : u ≠ v) :
    recolorAt σ v b hadj u = σ u := by
  dsimp only [recolorAt]; exact ite_eq_right huv

theorem homRecoloringGraph_adj_recolorAt {G : SimpleGraph V} {H : LoopGraph W}
    (σ : toLoopHom G H) (v : V) (b : W) (hadj : ∀ w : V, G.Adj v w → H.Adj b (σ w))
    (hne : σ v ≠ b) :
    (homRecoloringGraph G H).Adj σ (recolorAt σ v b hadj) :=
  homRecoloringGraph_adj_of_ne v (by simpa using hne) fun w hw ↦
    (recolorAt_apply_ne σ b hadj hw).symm

/-- The unique vertex at which adjacent colorings `σ` and `τ` in $\Hom_1(G, H)$ differ. -/
noncomputable def stepVertex {G : SimpleGraph V} {H : LoopGraph W} {σ τ : toLoopHom G H}
    (hstep : (homRecoloringGraph G H).Adj σ τ) : V :=
  Classical.choose (homRecoloringGraph_adj_iff_existsUnique.mp hstep)

theorem stepVertex_spec {G : SimpleGraph V} {H : LoopGraph W} {σ τ : toLoopHom G H}
    (hstep : (homRecoloringGraph G H).Adj σ τ) :
    σ (stepVertex hstep) ≠ τ (stepVertex hstep) ∧
      ∀ w : V, w ≠ stepVertex hstep → σ w = τ w := by
  have hs := Classical.choose_spec (homRecoloringGraph_adj_iff_existsUnique.mp hstep)
  refine ⟨hs.1, fun w hw ↦ by_contra fun hne ↦ hw (hs.2 w hne)⟩

theorem stepVertex_eq {G : SimpleGraph V} {H : LoopGraph W} {σ τ : toLoopHom G H}
    (hstep : (homRecoloringGraph G H).Adj σ τ) {v : V} (hv : σ v ≠ τ v) :
    stepVertex hstep = v :=
  ((Classical.choose_spec (homRecoloringGraph_adj_iff_existsUnique.mp hstep)).2 v hv).symm

theorem stepVertex_symm {G : SimpleGraph V} {H : LoopGraph W} {σ τ : toLoopHom G H}
    (hstep : (homRecoloringGraph G H).Adj σ τ) :
    stepVertex hstep.symm = stepVertex hstep :=
  stepVertex_eq hstep.symm (stepVertex_spec hstep).1.symm

end RecoloringGraph

section VertexWalk

variable {V W : Type*} {G : SimpleGraph V} {H : LoopGraph W}

/-- Whenever a vertex `v` of a connected simple graph with an edge changes color in a step of
$\Hom_1(G, H)$ into a graph `H` with the monochromatic neighborhood property, all neighbors of
`v` share a unique common color `h`. -/
theorem existsUnique_stepNeighborColor (hmnp : H.HasMonochromaticNeighborhood)
    (hconn : G.Connected) (hedge : ∃ u v : V, G.Adj u v) {σ τ : toLoopHom G H}
    (hstep : (homRecoloringGraph G H).Adj σ τ) :
    ∃! h : W, ∀ w : V, G.Adj (stepVertex hstep) w → σ w = h ∧ τ w = h := by
  obtain ⟨hdiff, hother⟩ := stepVertex_spec hstep
  obtain ⟨w₀, hw₀_ne, hw₀_adj⟩ := SimpleGraph.Connected.exists_adj_ne hconn hedge (stepVertex hstep)
  refine ⟨σ w₀, fun w hw_adj ↦ ?_, fun h' hh' ↦ ?_⟩
  · have hne : w ≠ stepVertex hstep := (G.ne_of_adj hw_adj).symm
    have hσw₀ : H.Adj (σ (stepVertex hstep)) (σ w₀) := mapSimpleAdj σ hw₀_adj
    have hτw₀ : H.Adj (τ (stepVertex hstep)) (σ w₀) := by
      rw [hother w₀ hw₀_ne]; exact mapSimpleAdj τ hw₀_adj
    have hσw : H.Adj (σ (stepVertex hstep)) (σ w) := mapSimpleAdj σ hw_adj
    have hτw : H.Adj (τ (stepVertex hstep)) (σ w) := by
      rw [hother w hne]; exact mapSimpleAdj τ hw_adj
    have heq : σ w = σ w₀ := hmnp.eq_of_adj hdiff hσw₀ hτw₀ hσw hτw
    exact ⟨heq, (hother w hne).symm.trans heq⟩
  · exact (hh' w₀ hw₀_adj).1.symm

/-- The unique color shared by all neighbors of the changing vertex during a step `σ → τ`. -/
noncomputable def stepNeighborColor (hmnp : H.HasMonochromaticNeighborhood)
    (hconn : G.Connected) (hedge : ∃ u v : V, G.Adj u v) {σ τ : toLoopHom G H}
    (hstep : (homRecoloringGraph G H).Adj σ τ) : W :=
  Classical.choose (existsUnique_stepNeighborColor hmnp hconn hedge hstep)

theorem stepNeighborColor_spec (hmnp : H.HasMonochromaticNeighborhood) (hconn : G.Connected)
    (hedge : ∃ u v : V, G.Adj u v) {σ τ : toLoopHom G H}
    (hstep : (homRecoloringGraph G H).Adj σ τ) {w : V}
    (hw : G.Adj (stepVertex hstep) w) :
    σ w = stepNeighborColor hmnp hconn hedge hstep ∧
      τ w = stepNeighborColor hmnp hconn hedge hstep :=
  (Classical.choose_spec (existsUnique_stepNeighborColor hmnp hconn hedge hstep)).1 w hw

theorem stepNeighborColor_eq (hmnp : H.HasMonochromaticNeighborhood) (hconn : G.Connected)
    (hedge : ∃ u v : V, G.Adj u v) {σ τ : toLoopHom G H}
    (hstep : (homRecoloringGraph G H).Adj σ τ) {w : V}
    (hw : G.Adj (stepVertex hstep) w) :
    σ w = stepNeighborColor hmnp hconn hedge hstep :=
  (stepNeighborColor_spec hmnp hconn hedge hstep hw).1

theorem adj_stepNeighborColor_left (hmnp : H.HasMonochromaticNeighborhood)
    (hconn : G.Connected) (hedge : ∃ u v : V, G.Adj u v) {σ τ : toLoopHom G H}
    (hstep : (homRecoloringGraph G H).Adj σ τ) :
    H.Adj (σ (stepVertex hstep)) (stepNeighborColor hmnp hconn hedge hstep) := by
  obtain ⟨w, _, hw⟩ := SimpleGraph.Connected.exists_adj_ne hconn hedge (stepVertex hstep)
  rw [← stepNeighborColor_eq hmnp hconn hedge hstep hw]
  exact mapSimpleAdj σ hw

theorem adj_stepNeighborColor_right (hmnp : H.HasMonochromaticNeighborhood)
    (hconn : G.Connected) (hedge : ∃ u v : V, G.Adj u v) {σ τ : toLoopHom G H}
    (hstep : (homRecoloringGraph G H).Adj σ τ) :
    H.Adj (stepNeighborColor hmnp hconn hedge hstep) (τ (stepVertex hstep)) := by
  obtain ⟨w, _, hw⟩ := SimpleGraph.Connected.exists_adj_ne hconn hedge (stepVertex hstep)
  rw [← (stepNeighborColor_spec hmnp hconn hedge hstep hw).2]
  exact H.adj_symm (mapSimpleAdj τ hw)

theorem stepNeighborColor_symm (hmnp : H.HasMonochromaticNeighborhood) (hconn : G.Connected)
    (hedge : ∃ u v : V, G.Adj u v) {σ τ : toLoopHom G H}
    (hstep : (homRecoloringGraph G H).Adj σ τ) :
    stepNeighborColor hmnp hconn hedge hstep.symm = stepNeighborColor hmnp hconn hedge hstep := by
  obtain ⟨w, _, hw⟩ := SimpleGraph.Connected.exists_adj_ne hconn hedge (stepVertex hstep)
  have hwa : G.Adj (stepVertex hstep.symm) w := by rw [stepVertex_symm]; exact hw
  have h1 := stepNeighborColor_spec hmnp hconn hedge hstep.symm hwa
  have h2 := stepNeighborColor_spec hmnp hconn hedge hstep hw
  exact h1.2.symm.trans h2.1

private lemma length_eqRec_nil (H : LoopGraph W) {a b : W} (h : a = b) :
    ((h ▸ (LoopGraph.Walk.nil : H.Walk a a) : H.Walk a b)).length = 0 := by
  cases h; rfl

private lemma isReduced_eqRec_nil (H : LoopGraph W) {a b : W} (h : a = b) :
    ((h ▸ (LoopGraph.Walk.nil : H.Walk a a) : H.Walk a b)).IsReduced := by
  cases h; exact LoopGraph.Walk.isReduced_nil a

private lemma eqRec_nil_eq_symm (H : LoopGraph W) {a b : W} (h : a = b) :
    (h.symm ▸ (LoopGraph.Walk.nil : H.Walk b b) : H.Walk b a) =
      ((h ▸ (LoopGraph.Walk.nil : H.Walk a a) : H.Walk a b)).reverse := by
  cases h; rfl

private lemma eqRec_nil_append_eqRec_nil (H : LoopGraph W) {a b c : W} (h₁ : a = b) (h₂ : b = c) :
    ((h₁ ▸ (LoopGraph.Walk.nil : H.Walk a a) : H.Walk a b).append
      (h₂ ▸ (LoopGraph.Walk.nil : H.Walk b b) : H.Walk b c)) =
      ((h₁.trans h₂) ▸ (LoopGraph.Walk.nil : H.Walk a a) : H.Walk a c) := by
  cases h₁; cases h₂; rfl

private lemma eqRec_step2_reverse (H : LoopGraph W) {v u : V} (hx : v = u) (f₁ f₂ : V → W)
    (c₁ c₂ : W) (hc : c₁ = c₂) (e₁ : H.Adj (f₁ u) c₁) (e₂ : H.Adj c₁ (f₂ u))
    (g₁ : H.Adj (f₂ v) c₂) (g₂ : H.Adj c₂ (f₁ v)) :
    (hx ▸ (LoopGraph.Walk.cons e₁ (.cons e₂ .nil) : H.Walk (f₁ u) (f₂ u))) =
      (LoopGraph.Walk.cons g₁ (.cons g₂ .nil)).reverse := by
  subst hx; subst hc; simp [LoopGraph.Walk.concat_eq_append]

/-- Walk $S_1(v)$ in $H$ associated to a single reconfiguration step `σ → τ`. -/
noncomputable def stepWalk (hmnp : H.HasMonochromaticNeighborhood) (hconn : G.Connected)
    (hedge : ∃ u v : V, G.Adj u v) {σ τ : toLoopHom G H}
    (hstep : (homRecoloringGraph G H).Adj σ τ) (v : V) :
    H.Walk (σ v) (τ v) :=
  let _ := Classical.propDecidable
  if hv : v = stepVertex hstep then
    hv ▸ .cons (adj_stepNeighborColor_left hmnp hconn hedge hstep)
      (.cons (adj_stepNeighborColor_right hmnp hconn hedge hstep) .nil)
  else
    have heq : σ v = τ v := (stepVertex_spec hstep).2 v hv
    heq ▸ .nil

theorem stepWalk_of_ne (hmnp : H.HasMonochromaticNeighborhood) (hconn : G.Connected)
    (hedge : ∃ u v : V, G.Adj u v) {σ τ : toLoopHom G H}
    (hstep : (homRecoloringGraph G H).Adj σ τ) {v : V} (hv : σ v = τ v) :
    stepWalk hmnp hconn hedge hstep v = hv ▸ .nil := by
  have hne : v ≠ stepVertex hstep := fun h ↦ by subst h; exact (stepVertex_spec hstep).1 hv
  dsimp only [stepWalk]; split_ifs with h
  · exact (hne h).elim
  · rfl

theorem stepWalk_of_eq_var (hmnp : H.HasMonochromaticNeighborhood) (hconn : G.Connected)
    (hedge : ∃ u v : V, G.Adj u v) {σ τ : toLoopHom G H}
    (hstep : (homRecoloringGraph G H).Adj σ τ) {v : V} (hv : v = stepVertex hstep) :
    stepWalk hmnp hconn hedge hstep v =
      hv ▸ .cons (adj_stepNeighborColor_left hmnp hconn hedge hstep)
        (.cons (adj_stepNeighborColor_right hmnp hconn hedge hstep) .nil) := by
  dsimp only [stepWalk]
  split_ifs
  rfl

theorem stepWalk_of_eq (hmnp : H.HasMonochromaticNeighborhood) (hconn : G.Connected)
    (hedge : ∃ u v : V, G.Adj u v) {σ τ : toLoopHom G H}
    (hstep : (homRecoloringGraph G H).Adj σ τ) :
    stepWalk hmnp hconn hedge hstep (stepVertex hstep) =
      .cons (adj_stepNeighborColor_left hmnp hconn hedge hstep)
        (.cons (adj_stepNeighborColor_right hmnp hconn hedge hstep) .nil) :=
  stepWalk_of_eq_var hmnp hconn hedge hstep rfl

@[simp]
theorem length_stepWalk_changed {hmnp : H.HasMonochromaticNeighborhood} {hconn : G.Connected}
    {hedge : ∃ u v : V, G.Adj u v} {σ τ : toLoopHom G H}
    (hstep : (homRecoloringGraph G H).Adj σ τ) :
    (stepWalk hmnp hconn hedge hstep (stepVertex hstep)).length = 2 := by
  rw [stepWalk_of_eq]; rfl

theorem length_stepWalk_unchanged (hmnp : H.HasMonochromaticNeighborhood) (hconn : G.Connected)
    (hedge : ∃ u v : V, G.Adj u v) {σ τ : toLoopHom G H}
    (hstep : (homRecoloringGraph G H).Adj σ τ) {v : V} (hv : σ v = τ v) :
    (stepWalk hmnp hconn hedge hstep v).length = 0 := by
  rw [stepWalk_of_ne hmnp hconn hedge hstep hv]
  exact length_eqRec_nil H hv

theorem even_length_stepWalk {hmnp : H.HasMonochromaticNeighborhood} {hconn : G.Connected}
    {hedge : ∃ u v : V, G.Adj u v} {σ τ : toLoopHom G H}
    (hstep : (homRecoloringGraph G H).Adj σ τ) (v : V) :
    Even (stepWalk hmnp hconn hedge hstep v).length := by
  by_cases hv : v = stepVertex hstep
  · subst hv; rw [length_stepWalk_changed]; exact ⟨1, rfl⟩
  · rw [length_stepWalk_unchanged hmnp hconn hedge hstep ((stepVertex_spec hstep).2 v hv)]
    exact ⟨0, rfl⟩

theorem sum_length_stepWalk [Fintype V] {hmnp : H.HasMonochromaticNeighborhood}
    {hconn : G.Connected} {hedge : ∃ u v : V, G.Adj u v} {σ τ : toLoopHom G H}
    (hstep : (homRecoloringGraph G H).Adj σ τ) :
    ∑ v : V, (stepWalk hmnp hconn hedge hstep v).length = 2 := by
  classical
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (stepVertex hstep))]
  rw [length_stepWalk_changed]
  have hzero : ∑ v ∈ Finset.univ.erase (stepVertex hstep),
      (stepWalk hmnp hconn hedge hstep v).length = 0 :=
    Finset.sum_eq_zero fun v hv ↦
      length_stepWalk_unchanged hmnp hconn hedge hstep
        ((stepVertex_spec hstep).2 v (Finset.mem_erase.mp hv).1)
  omega

theorem stepWalk_isReduced (hmnp : H.HasMonochromaticNeighborhood) (hconn : G.Connected)
    (hedge : ∃ u v : V, G.Adj u v) {σ τ : toLoopHom G H}
    (hstep : (homRecoloringGraph G H).Adj σ τ) (v : V) :
    (stepWalk hmnp hconn hedge hstep v).IsReduced := by
  by_cases hv : v = stepVertex hstep
  · subst hv; rw [stepWalk_of_eq]
    exact (LoopGraph.Walk.isReduced_cons_cons_iff _ _ _).mpr
      ⟨(stepVertex_spec hstep).1, LoopGraph.Walk.isReduced_cons_nil _⟩
  · rw [stepWalk_of_ne hmnp hconn hedge hstep ((stepVertex_spec hstep).2 v hv)]
    exact isReduced_eqRec_nil H ((stepVertex_spec hstep).2 v hv)

theorem stepWalk_symm {hmnp : H.HasMonochromaticNeighborhood} {hconn : G.Connected}
    {hedge : ∃ u v : V, G.Adj u v} {σ τ : toLoopHom G H}
    (hstep : (homRecoloringGraph G H).Adj σ τ) (v : V) :
    stepWalk hmnp hconn hedge hstep.symm v = (stepWalk hmnp hconn hedge hstep v).reverse := by
  by_cases hv : v = stepVertex hstep
  · subst hv
    have hs : stepVertex hstep = stepVertex hstep.symm := (stepVertex_symm hstep).symm
    rw [stepWalk_of_eq, stepWalk_of_eq_var hmnp hconn hedge hstep.symm hs]
    exact eqRec_step2_reverse H hs (fun x ↦ τ x) (fun x ↦ σ x)
      (stepNeighborColor hmnp hconn hedge hstep.symm)
      (stepNeighborColor hmnp hconn hedge hstep)
      (stepNeighborColor_symm hmnp hconn hedge hstep)
      (adj_stepNeighborColor_left hmnp hconn hedge hstep.symm)
      (adj_stepNeighborColor_right hmnp hconn hedge hstep.symm)
      (adj_stepNeighborColor_left hmnp hconn hedge hstep)
      (adj_stepNeighborColor_right hmnp hconn hedge hstep)
  · have h1 := (stepVertex_spec hstep).2 v hv
    rw [stepWalk_of_ne hmnp hconn hedge hstep.symm h1.symm,
      stepWalk_of_ne hmnp hconn hedge hstep h1]
    exact eqRec_nil_eq_symm H h1

/-- Vertex walk $S(v)$ tracing the colors of vertex `v` along a reconfiguration walk `S` in
$\Hom_1(G, H)$. -/
noncomputable def vertexWalk (hmnp : H.HasMonochromaticNeighborhood) (hconn : G.Connected)
    (hedge : ∃ u v : V, G.Adj u v) {α β : toLoopHom G H} :
    (homRecoloringGraph G H).Walk α β → ∀ v : V, H.Walk (α v) (β v)
  | .nil, _ => .nil
  | .cons hstep S, v => (stepWalk hmnp hconn hedge hstep v).append (vertexWalk hmnp hconn hedge S v)

@[simp]
theorem vertexWalk_nil {hmnp : H.HasMonochromaticNeighborhood} {hconn : G.Connected}
    {hedge : ∃ u v : V, G.Adj u v} (α : toLoopHom G H) (v : V) :
    vertexWalk hmnp hconn hedge (.nil : (homRecoloringGraph G H).Walk α α) v = .nil := by rfl

@[simp]
theorem vertexWalk_cons {hmnp : H.HasMonochromaticNeighborhood} {hconn : G.Connected}
    {hedge : ∃ u v : V, G.Adj u v} {α γ β : toLoopHom G H}
    (hstep : (homRecoloringGraph G H).Adj α γ) (S : (homRecoloringGraph G H).Walk γ β) (v : V) :
    vertexWalk hmnp hconn hedge (.cons hstep S) v =
      (stepWalk hmnp hconn hedge hstep v).append (vertexWalk hmnp hconn hedge S v) := by rfl

@[simp]
theorem vertexWalk_append {hmnp : H.HasMonochromaticNeighborhood} {hconn : G.Connected}
    {hedge : ∃ u v : V, G.Adj u v} {α γ β : toLoopHom G H} :
    ∀ (S₁ : (homRecoloringGraph G H).Walk α γ) (S₂ : (homRecoloringGraph G H).Walk γ β) (v : V),
      vertexWalk hmnp hconn hedge (S₁.append S₂) v =
        (vertexWalk hmnp hconn hedge S₁ v).append (vertexWalk hmnp hconn hedge S₂ v)
  | .nil, _, _ => rfl
  | .cons _ S₁, S₂, v => by
    simp [SimpleGraph.Walk.cons_append, vertexWalk_append S₁ S₂ v, LoopGraph.Walk.append_assoc]

@[simp]
theorem vertexWalk_concat {hmnp : H.HasMonochromaticNeighborhood} {hconn : G.Connected}
    {hedge : ∃ u v : V, G.Adj u v} {α γ β : toLoopHom G H}
    (S : (homRecoloringGraph G H).Walk α γ) (hstep : (homRecoloringGraph G H).Adj γ β) (v : V) :
    vertexWalk hmnp hconn hedge (S.concat hstep) v =
      (vertexWalk hmnp hconn hedge S v).append (stepWalk hmnp hconn hedge hstep v) := by
  simp [SimpleGraph.Walk.concat_eq_append]

@[simp]
theorem vertexWalk_reverse {hmnp : H.HasMonochromaticNeighborhood} {hconn : G.Connected}
    {hedge : ∃ u v : V, G.Adj u v} {α β : toLoopHom G H} :
    ∀ (S : (homRecoloringGraph G H).Walk α β) (v : V),
      vertexWalk hmnp hconn hedge S.reverse v = (vertexWalk hmnp hconn hedge S v).reverse
  | .nil, _ => rfl
  | .cons hstep S, v => by
    rw [SimpleGraph.Walk.reverse_cons, vertexWalk_append, vertexWalk_cons, vertexWalk_nil,
      LoopGraph.Walk.append_nil, vertexWalk_reverse S v, stepWalk_symm hstep v,
      vertexWalk_cons, LoopGraph.Walk.reverse_append]

theorem even_length_vertexWalk {hmnp : H.HasMonochromaticNeighborhood} {hconn : G.Connected}
    {hedge : ∃ u v : V, G.Adj u v} {α β : toLoopHom G H}
    (S : (homRecoloringGraph G H).Walk α β) (v : V) :
    Even (vertexWalk hmnp hconn hedge S v).length := by
  induction S with
  | nil => exact ⟨0, rfl⟩
  | cons hstep _ ih =>
    rw [vertexWalk_cons, LoopGraph.Walk.length_append]
    exact (even_length_stepWalk hstep v).add ih

/-- The number of reconfiguration steps equals half the sum of lengths of all vertex walks
$S(v)$. -/
theorem two_mul_length_eq_sum_length_vertexWalk [Fintype V]
    {hmnp : H.HasMonochromaticNeighborhood} {hconn : G.Connected} {hedge : ∃ u v : V, G.Adj u v}
    {α β : toLoopHom G H} (S : (homRecoloringGraph G H).Walk α β) :
    2 * S.length = ∑ v : V, (vertexWalk hmnp hconn hedge S v).length := by
  induction S with
  | nil => simp
  | cons hstep S ih =>
    simp only [SimpleGraph.Walk.length_cons, vertexWalk_cons, LoopGraph.Walk.length_append,
      Finset.sum_add_distrib]
    rw [sum_length_stepWalk hstep, ← ih]; omega

end VertexWalk

section Predicates

variable {V W : Type*} {G : SimpleGraph V} {H : LoopGraph W}

/-- `Q ∈ π(H)(α q, β q)` is *realizable* for `(α, β, q)` if it equals $\overline{S(q)}$ for
some $H$-recoloring sequence `S` from `α` to `β`. -/
def IsRealizable (hmnp : H.HasMonochromaticNeighborhood) (hconn : G.Connected)
    (hedge : ∃ u v : V, G.Adj u v) (α β : toLoopHom G H) (q : V)
    (Q : LoopGraph.ReducedWalk H (α q) (β q)) : Prop :=
  ∃ S : (homRecoloringGraph G H).Walk α β,
    LoopGraph.ReducedWalk.ofWalk (vertexWalk hmnp hconn hedge S q) = Q

theorem isRealizable_def (hmnp : H.HasMonochromaticNeighborhood) (hconn : G.Connected)
    (hedge : ∃ u v : V, G.Adj u v) (α β : toLoopHom G H) (q : V)
    (Q : LoopGraph.ReducedWalk H (α q) (β q)) :
    IsRealizable hmnp hconn hedge α β q Q =
      (∃ S : (homRecoloringGraph G H).Walk α β,
        LoopGraph.ReducedWalk.ofWalk (vertexWalk hmnp hconn hedge S q) = Q) := by rfl

@[simp, grind =]
theorem isRealizable_iff {hmnp : H.HasMonochromaticNeighborhood} {hconn : G.Connected}
    {hedge : ∃ u v : V, G.Adj u v} {α β : toLoopHom G H} {q : V}
    {Q : LoopGraph.ReducedWalk H (α q) (β q)} :
    IsRealizable hmnp hconn hedge α β q Q ↔
      ∃ S : (homRecoloringGraph G H).Walk α β,
        LoopGraph.ReducedWalk.ofWalk (vertexWalk hmnp hconn hedge S q) = Q := by rfl

theorem reachable_of_isRealizable {hmnp : H.HasMonochromaticNeighborhood} {hconn : G.Connected}
    {hedge : ∃ u v : V, G.Adj u v} {α β : toLoopHom G H} {q : V}
    {Q : LoopGraph.ReducedWalk H (α q) (β q)}
    (h : IsRealizable hmnp hconn hedge α β q Q) :
    (homRecoloringGraph G H).Reachable α β :=
  h.elim fun S _ ↦ ⟨S⟩

theorem reachable_iff_exists_isRealizable (hmnp : H.HasMonochromaticNeighborhood)
    (hconn : G.Connected) (hedge : ∃ u v : V, G.Adj u v) (α β : toLoopHom G H) (q : V) :
    (homRecoloringGraph G H).Reachable α β ↔
      ∃ Q : LoopGraph.ReducedWalk H (α q) (β q), IsRealizable hmnp hconn hedge α β q Q :=
  ⟨fun ⟨S⟩ ↦ ⟨LoopGraph.ReducedWalk.ofWalk (vertexWalk hmnp hconn hedge S q), ⟨S, rfl⟩⟩,
    fun ⟨_, h⟩ ↦ reachable_of_isRealizable h⟩

/-- Every realizable reduced walk has even length. -/
theorem even_length_of_isRealizable {hmnp : H.HasMonochromaticNeighborhood} {hconn : G.Connected}
    {hedge : ∃ u v : V, G.Adj u v} {α β : toLoopHom G H} {q : V}
    {Q : LoopGraph.ReducedWalk H (α q) (β q)} (h : IsRealizable hmnp hconn hedge α β q Q) :
    Even Q.walk.length := by
  obtain ⟨S, rfl⟩ := h
  rw [LoopGraph.ReducedWalk.walk_ofWalk, LoopGraph.Walk.even_length_reduce_iff]
  exact even_length_vertexWalk S q

/-- `Q ∈ π(H)(α q, β q)` is *topologically valid* for `(α, β, q)` if for every closed walk `C`
from `q` to `q` in `G`, $\overline{\beta(C)} = Q^{-1} \cdot \overline{\alpha(C)} \cdot Q$. -/
def IsTopologicallyValid (G : SimpleGraph V) (H : LoopGraph W) (α β : toLoopHom G H) (q : V)
    (Q : LoopGraph.ReducedWalk H (α q) (β q)) : Prop :=
  ∀ C : G.Walk q q,
    LoopGraph.ReducedWalk.ofWalk (mapWalk β C) =
      Q.inv.mul ((LoopGraph.ReducedWalk.ofWalk (mapWalk α C)).mul Q)

theorem isTopologicallyValid_def (G : SimpleGraph V) (H : LoopGraph W) (α β : toLoopHom G H)
    (q : V) (Q : LoopGraph.ReducedWalk H (α q) (β q)) :
    IsTopologicallyValid G H α β q Q =
      (∀ C : G.Walk q q,
        LoopGraph.ReducedWalk.ofWalk (mapWalk β C) =
          Q.inv.mul ((LoopGraph.ReducedWalk.ofWalk (mapWalk α C)).mul Q)) := by rfl

@[simp, grind =]
theorem isTopologicallyValid_iff {G : SimpleGraph V} {H : LoopGraph W} {α β : toLoopHom G H}
    {q : V} {Q : LoopGraph.ReducedWalk H (α q) (β q)} :
    IsTopologicallyValid G H α β q Q ↔
      ∀ C : G.Walk q q,
        LoopGraph.ReducedWalk.ofWalk (mapWalk β C) =
          Q.inv.mul ((LoopGraph.ReducedWalk.ofWalk (mapWalk α C)).mul Q) := by rfl

/-- Vertex `v` is *frozen* in `α` if no reconfiguration sequence starting from `α` ever changes
the color of `v`. -/
def IsFrozenVertex (G : SimpleGraph V) (H : LoopGraph W) (α : toLoopHom G H) (v : V) : Prop :=
  ∀ β : toLoopHom G H, (homRecoloringGraph G H).Reachable α β → β v = α v

theorem isFrozenVertex_def (G : SimpleGraph V) (H : LoopGraph W) (α : toLoopHom G H) (v : V) :
    IsFrozenVertex G H α v =
      (∀ β : toLoopHom G H, (homRecoloringGraph G H).Reachable α β → β v = α v) := by rfl

@[simp, grind =]
theorem isFrozenVertex_iff {G : SimpleGraph V} {H : LoopGraph W} {α : toLoopHom G H} {v : V} :
    IsFrozenVertex G H α v ↔
      ∀ β : toLoopHom G H, (homRecoloringGraph G H).Reachable α β → β v = α v := by rfl

theorem IsFrozenVertex.eq {G : SimpleGraph V} {H : LoopGraph W} {α : toLoopHom G H} {v : V}
    (hfroz : IsFrozenVertex G H α v) {β : toLoopHom G H}
    (hreach : (homRecoloringGraph G H).Reachable α β) : β v = α v :=
  hfroz β hreach

/-- Any recoloring sequence starting from an $H$-coloring in which `v` is frozen induces an empty
vertex walk at `v`. -/
theorem vertexWalk_eq_nil_of_isFrozen {hmnp : H.HasMonochromaticNeighborhood}
    {hconn : G.Connected} {hedge : ∃ u v : V, G.Adj u v} {α β : toLoopHom G H} {v : V}
    (hfroz : IsFrozenVertex G H α v) (S : (homRecoloringGraph G H).Walk α β) :
    vertexWalk hmnp hconn hedge S v = (hfroz.eq ⟨S⟩).symm ▸ .nil := by
  have hwalk : ∀ {σ τ : toLoopHom G H} (S' : (homRecoloringGraph G H).Walk σ τ)
      (hfr : IsFrozenVertex G H σ v),
      vertexWalk hmnp hconn hedge S' v = (hfr.eq ⟨S'⟩).symm ▸ .nil := by
    intro σ τ S'
    induction S' with
    | nil => intro _; rfl
    | @cons σ γ τ hstep S'' ih =>
      intro hfr
      have hγv : σ v = γ v := (hfr γ (SimpleGraph.Adj.reachable hstep)).symm
      have hfrγ : IsFrozenVertex G H γ v := fun δ hδ ↦
        (hfr δ ((SimpleGraph.Adj.reachable hstep).trans hδ)).trans hγv
      have hsw := stepWalk_of_ne hmnp hconn hedge hstep hγv
      have ih' := ih hfrγ
      rw [vertexWalk_cons, hsw, ih']
      exact eqRec_nil_append_eqRec_nil H hγv (hfrγ.eq ⟨S''⟩).symm
  exact hwalk S hfroz

/-- A nonempty closed walk `C : G.Walk u u` is *$\alpha$-tight* if its image $\alpha(C)$ in `H`
is cyclically reduced. -/
def IsTightClosedWalk (G : SimpleGraph V) (H : LoopGraph W) (α : toLoopHom G H) (u : V)
    (C : G.Walk u u) : Prop :=
  ¬C.Nil ∧ (mapWalk α C).IsCyclicallyReduced

theorem isTightClosedWalk_def (G : SimpleGraph V) (H : LoopGraph W) (α : toLoopHom G H) (u : V)
    (C : G.Walk u u) :
    IsTightClosedWalk G H α u C = (¬C.Nil ∧ (mapWalk α C).IsCyclicallyReduced) := by rfl

@[simp, grind =]
theorem isTightClosedWalk_iff {G : SimpleGraph V} {H : LoopGraph W} {α : toLoopHom G H} {u : V}
    {C : G.Walk u u} :
    IsTightClosedWalk G H α u C ↔ ¬C.Nil ∧ (mapWalk α C).IsCyclicallyReduced := by rfl

/-- Oriented-edge (dart) transition relation in `G` whose edges preserve non-backtracking under `α`:
`(u, v) → (v, w)` when both pairs are edges of `G` and `α u ≠ α w`. -/
def TightDartStep (G : SimpleGraph V) (H : LoopGraph W) (α : toLoopHom G H)
    (e₁ e₂ : V × V) : Prop :=
  G.Adj e₁.1 e₁.2 ∧ G.Adj e₂.1 e₂.2 ∧ e₁.2 = e₂.1 ∧ α e₁.1 ≠ α e₂.2

theorem tightDartStep_def (G : SimpleGraph V) (H : LoopGraph W) (α : toLoopHom G H)
    (e₁ e₂ : V × V) :
    TightDartStep G H α e₁ e₂ =
      (G.Adj e₁.1 e₁.2 ∧ G.Adj e₂.1 e₂.2 ∧ e₁.2 = e₂.1 ∧ α e₁.1 ≠ α e₂.2) := by rfl

@[simp, grind =]
theorem tightDartStep_iff {G : SimpleGraph V} {H : LoopGraph W} {α : toLoopHom G H}
    {e₁ e₂ : V × V} :
    TightDartStep G H α e₁ e₂ ↔
      G.Adj e₁.1 e₁.2 ∧ G.Adj e₂.1 e₂.2 ∧ e₁.2 = e₂.1 ∧ α e₁.1 ≠ α e₂.2 := by rfl

end Predicates

section ComplexityInstances

/-- Tagged sum alphabet for uniform `(H, G, ...)` bitstring encodings. -/
abbrev HomReconfAlpha : Type := Bool ⊕ (Bool ⊕ Bool)

/-- Pure-data carrier of a uniform input `(H, G, α)` to the tight-closed-walk finder
(Lemma 5.3), where both the target graph `H` and source graph `G` are given on input. -/
structure TightWalkInstance where
  /-- The target finite loops-allowed graph `⟨nH, H⟩`. -/
  target : LoopGraph.FinGraph
  /-- The source finite simple graph `⟨nG, G⟩`. -/
  graph : SimpleGraph.FinGraph
  /-- Vertex coloring `α : Fin nG → Fin nH`. -/
  alpha : Fin graph.1 → Fin target.1

@[ext]
theorem TightWalkInstance.ext {I₁ I₂ : TightWalkInstance}
    (ht : I₁.target = I₂.target) (hg : I₁.graph = I₂.graph) (hα : HEq I₁.alpha I₂.alpha) :
    I₁ = I₂ := by
  cases I₁; cases I₂; simp only at ht hg hα; subst ht; subst hg; cases hα; rfl

/-- Pure-data carrier of a uniform input instance `(H, G, α, β)` to the homomorphism
reconfiguration problem, with both target graph `H` and source graph `G` given on input. -/
structure HomReconfInstance where
  /-- The target finite loops-allowed graph `⟨nH, H⟩`. -/
  target : LoopGraph.FinGraph
  /-- The source finite simple graph `⟨nG, G⟩`. -/
  graph : SimpleGraph.FinGraph
  /-- Initial vertex coloring `α : Fin nG → Fin nH`. -/
  alpha : Fin graph.1 → Fin target.1
  /-- Target vertex coloring `β : Fin nG → Fin nH`. -/
  beta : Fin graph.1 → Fin target.1

@[ext]
theorem HomReconfInstance.ext {I₁ I₂ : HomReconfInstance}
    (ht : I₁.target = I₂.target) (hg : I₁.graph = I₂.graph)
    (hα : HEq I₁.alpha I₂.alpha) (hβ : HEq I₁.beta I₂.beta) :
    I₁ = I₂ := by
  cases I₁; cases I₂; simp only at ht hg hα hβ; subst ht; subst hg; cases hα; cases hβ; rfl

/-- Projection from a `HomReconfInstance` to its `(H, G, α)` `TightWalkInstance`. -/
def HomReconfInstance.toTightWalkInstance (I : HomReconfInstance) : TightWalkInstance :=
  ⟨I.target, I.graph, I.alpha⟩

/-- Predicate expressing that `f : Fin nV → Fin nH` is a valid graph homomorphism `G → H`. -/
def IsHomColoring {nV nH : ℕ} (G : SimpleGraph (Fin nV)) (H : LoopGraph (Fin nH))
    (f : Fin nV → Fin nH) : Prop :=
  ∀ ⦃u v : Fin nV⦄, G.Adj u v → H.Adj (f u) (f v)

theorem isHomColoring_def {nV nH : ℕ} (G : SimpleGraph (Fin nV)) (H : LoopGraph (Fin nH))
    (f : Fin nV → Fin nH) :
    IsHomColoring G H f = (∀ ⦃u v : Fin nV⦄, G.Adj u v → H.Adj (f u) (f v)) := by rfl

@[simp, grind =]
theorem isHomColoring_iff {nV nH : ℕ} {G : SimpleGraph (Fin nV)} {H : LoopGraph (Fin nH)}
    {f : Fin nV → Fin nH} :
    IsHomColoring G H f ↔ ∀ ⦃u v : Fin nV⦄, G.Adj u v → H.Adj (f u) (f v) := by rfl

/-- Convert a coloring `f` satisfying `IsHomColoring G H f` into `toLoopHom G H`. -/
def IsHomColoring.toLoopHom {nV nH : ℕ} {G : SimpleGraph (Fin nV)}
    {H : LoopGraph (Fin nH)} {f : Fin nV → Fin nH} (hf : IsHomColoring G H f) :
    toLoopHom G H :=
  ⟨f, fun _ _ hadj ↦ hf ((toLoopGraph_adj G _ _).mp hadj)⟩

@[simp, grind =]
theorem IsHomColoring.toLoopHom_apply {nV nH : ℕ} {G : SimpleGraph (Fin nV)}
    {H : LoopGraph (Fin nH)} {f : Fin nV → Fin nH} (hf : IsHomColoring G H f) (v : Fin nV) :
    hf.toLoopHom v = f v := by rfl

/-- One-hot bitstring encoding of a color map `f : Fin nV → Fin nH` (`nV * nH` bits). -/
def encodeColorMap {nV nH : ℕ} (f : Fin nV → Fin nH) : List Bool :=
  (List.finRange nV).flatMap fun u ↦ (List.finRange nH).map fun c ↦ decide (f u = c)

theorem encodeColorMap_def {nV nH : ℕ} (f : Fin nV → Fin nH) :
    encodeColorMap f =
      (List.finRange nV).flatMap fun u ↦ (List.finRange nH).map fun c ↦ decide (f u = c) := by rfl

@[simp, grind =]
theorem length_encodeColorMap {nV nH : ℕ} (f : Fin nV → Fin nH) :
    (encodeColorMap f).length = nV * nH := by
  simp [encodeColorMap_def, List.length_flatMap, List.sum_replicate]

theorem encodeColorMap_getElem {nV nH : ℕ} (f : Fin nV → Fin nH) (u : Fin nV) (c : Fin nH) :
    (encodeColorMap f)[u.1 * nH + c.1]'(by
      rw [length_encodeColorMap]
      have hu : u.1 + 1 ≤ nV := u.2
      have hmul : (u.1 + 1) * nH ≤ nV * nH := Nat.mul_le_mul_right nH hu
      rw [Nat.add_one_mul] at hmul
      omega) = decide (f u = c) := by
  let g : Fin nV → List Bool := fun a ↦ (List.finRange nH).map fun b ↦ decide (f a = b)
  have hlen : ∀ a, (g a).length = nH := fun _ ↦ by simp [g]
  have haux : ∀ (L : List (Fin nV)) (k : ℕ) (hk : k < L.length),
      (L.flatMap g)[k * nH + c.1]'(by
        have hk' : k + 1 ≤ L.length := hk
        have hmul : (k + 1) * nH ≤ L.length * nH := Nat.mul_le_mul_right nH hk'
        rw [Nat.add_one_mul] at hmul
        rw [List.length_flatMap, List.map_congr_left (fun a _ ↦ hlen a), List.map_const',
          List.sum_replicate, smul_eq_mul]
        omega) = (g (L[k]'hk))[c.1]'(by rw [hlen]; exact c.2) := by
    intro L
    induction L with
    | nil => intro _ hk; cases hk
    | cons a as ih =>
      intro k hk
      cases k with
      | zero =>
        simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
        rw [List.getElem_append_left (by rw [hlen]; exact c.2)]
      | succ k =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        rw [List.getElem_append_right (by rw [hlen, Nat.add_one_mul]; omega)]
        have hsub : (k + 1) * nH + c.1 - (g a).length = k * nH + c.1 := by
          rw [hlen, Nat.add_one_mul]; omega
        simp only [hsub]
        exact ih k (Nat.lt_of_succ_lt_succ hk)
  simpa [encodeColorMap_def, g] using haux (List.finRange nV) u.1 (by simp)

theorem encodeColorMap_injective {nV nH : ℕ} :
    Function.Injective (encodeColorMap (nV := nV) (nH := nH)) := by
  intro f g h
  ext1 u
  have hget : (encodeColorMap f)[u.1 * nH + (f u).1]'(by
      rw [length_encodeColorMap]
      have hu : u.1 + 1 ≤ nV := u.2
      have hmul : (u.1 + 1) * nH ≤ nV * nH := Nat.mul_le_mul_right nH hu
      rw [Nat.add_one_mul] at hmul
      omega) =
      (encodeColorMap g)[u.1 * nH + (f u).1]'(by
        rw [← h, length_encodeColorMap]
        have hu : u.1 + 1 ≤ nV := u.2
        have hmul : (u.1 + 1) * nH ≤ nV * nH := Nat.mul_le_mul_right nH hu
        rw [Nat.add_one_mul] at hmul
        omega) := by simp [h]
  rw [encodeColorMap_getElem f u (f u), encodeColorMap_getElem g u (f u)] at hget
  simp only [decide_true] at hget
  exact (of_decide_eq_true hget.symm).symm

/-- Canonical prefix-free tagged encoding of `TightWalkInstance` over `HomReconfAlpha`,
pairing `LoopGraph.encodeFinGraph I.target`, `SimpleGraph.encodeFinGraph I.graph`, and
`encodeColorMap I.alpha`. -/
noncomputable def encodeTightWalkInstance (I : TightWalkInstance) : List HomReconfAlpha :=
  (LoopGraph.encodeFinGraph I.target).map Sum.inl ++
    ((SimpleGraph.encodeFinGraph I.graph).map (Sum.inr ∘ Sum.inl) ++
      (encodeColorMap I.alpha).map (Sum.inr ∘ Sum.inr))

theorem encodeTightWalkInstance_def (I : TightWalkInstance) :
    encodeTightWalkInstance I =
      (LoopGraph.encodeFinGraph I.target).map Sum.inl ++
        ((SimpleGraph.encodeFinGraph I.graph).map (Sum.inr ∘ Sum.inl) ++
          (encodeColorMap I.alpha).map (Sum.inr ∘ Sum.inr)) := by rfl

@[simp, grind =]
theorem length_encodeTightWalkInstance (I : TightWalkInstance) :
    (encodeTightWalkInstance I).length =
      I.target.1 * I.target.1 + (I.graph.1 * I.graph.1 + I.graph.1 * I.target.1) := by
  simp [encodeTightWalkInstance_def]

/-- `encodeTightWalkInstance` is injective on `TightWalkInstance`. -/
theorem encodeTightWalkInstance_injective : Function.Injective encodeTightWalkInstance := by
  intro I₁ I₂ h
  have ht_enc : LoopGraph.encodeFinGraph I₁.target = LoopGraph.encodeFinGraph I₂.target := by
    have hflt := congrArg (List.filterMap Sum.getLeft?) h
    simpa [encodeTightWalkInstance_def, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using hflt
  have ht : I₁.target = I₂.target := LoopGraph.encodeFinGraph_injective ht_enc
  have hg_enc : SimpleGraph.encodeFinGraph I₁.graph = SimpleGraph.encodeFinGraph I₂.graph := by
    have hflt := congrArg (List.filterMap fun a : HomReconfAlpha ↦ a.getRight?.bind Sum.getLeft?) h
    simpa [encodeTightWalkInstance_def, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using hflt
  have hg : I₁.graph = I₂.graph := SimpleGraph.encodeFinGraph_injective hg_enc
  have hα_enc : encodeColorMap I₁.alpha = encodeColorMap I₂.alpha := by
    have hflt := congrArg (List.filterMap fun a : HomReconfAlpha ↦ a.getRight?.bind Sum.getRight?) h
    simpa [encodeTightWalkInstance_def, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using hflt
  rcases I₁ with ⟨t₁, g₁, α₁⟩
  rcases I₂ with ⟨t₂, g₂, α₂⟩
  dsimp only at ht hg hα_enc
  subst ht; subst hg
  obtain rfl : α₁ = α₂ := encodeColorMap_injective hα_enc
  rfl

/-- Canonical prefix-free tagged encoding of `HomReconfInstance` over `HomReconfAlpha`, pairing
`LoopGraph.encodeFinGraph I.target`, `SimpleGraph.encodeFinGraph I.graph`, and
`encodeColorMap I.alpha ++ encodeColorMap I.beta`. -/
noncomputable def encodeHomReconf (I : HomReconfInstance) : List HomReconfAlpha :=
  (LoopGraph.encodeFinGraph I.target).map Sum.inl ++
    ((SimpleGraph.encodeFinGraph I.graph).map (Sum.inr ∘ Sum.inl) ++
      (encodeColorMap I.alpha ++ encodeColorMap I.beta).map (Sum.inr ∘ Sum.inr))

theorem encodeHomReconf_def (I : HomReconfInstance) :
    encodeHomReconf I =
      (LoopGraph.encodeFinGraph I.target).map Sum.inl ++
        ((SimpleGraph.encodeFinGraph I.graph).map (Sum.inr ∘ Sum.inl) ++
          (encodeColorMap I.alpha ++ encodeColorMap I.beta).map (Sum.inr ∘ Sum.inr)) := by rfl

@[simp, grind =]
theorem length_encodeHomReconf (I : HomReconfInstance) :
    (encodeHomReconf I).length =
      I.target.1 * I.target.1 + I.graph.1 * I.graph.1 + 2 * (I.graph.1 * I.target.1) := by
  simp [encodeHomReconf_def]; omega

/-- `encodeHomReconf` is injective on `HomReconfInstance`. -/
theorem encodeHomReconf_injective : Function.Injective encodeHomReconf := by
  intro I₁ I₂ h
  have ht_enc : LoopGraph.encodeFinGraph I₁.target = LoopGraph.encodeFinGraph I₂.target := by
    have hflt := congrArg (List.filterMap Sum.getLeft?) h
    simpa [encodeHomReconf_def, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using hflt
  have ht : I₁.target = I₂.target := LoopGraph.encodeFinGraph_injective ht_enc
  have hg_enc : SimpleGraph.encodeFinGraph I₁.graph = SimpleGraph.encodeFinGraph I₂.graph := by
    have hflt := congrArg (List.filterMap fun a : HomReconfAlpha ↦ a.getRight?.bind Sum.getLeft?) h
    simpa [encodeHomReconf_def, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using hflt
  have hg : I₁.graph = I₂.graph := SimpleGraph.encodeFinGraph_injective hg_enc
  have hmaps : encodeColorMap I₁.alpha ++ encodeColorMap I₁.beta =
      encodeColorMap I₂.alpha ++ encodeColorMap I₂.beta := by
    have hflt := congrArg (List.filterMap fun a : HomReconfAlpha ↦ a.getRight?.bind Sum.getRight?) h
    simpa [encodeHomReconf_def, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using hflt
  rcases I₁ with ⟨t₁, g₁, α₁, β₁⟩
  rcases I₂ with ⟨t₂, g₂, α₂, β₂⟩
  dsimp only at ht hg hmaps
  subst ht; subst hg
  have hα_enc : encodeColorMap α₁ = encodeColorMap α₂ := by
    have htake := congrArg (List.take (g₁.1 * t₁.1)) hmaps
    simpa [List.take_left', length_encodeColorMap] using htake
  have hβ_enc : encodeColorMap β₁ = encodeColorMap β₂ := by
    have hdrop := congrArg (List.drop (g₁.1 * t₁.1)) hmaps
    simpa [List.drop_left', length_encodeColorMap] using hdrop
  obtain rfl : α₁ = α₂ := encodeColorMap_injective hα_enc
  obtain rfl : β₁ = β₂ := encodeColorMap_injective hβ_enc
  rfl

/-- Canonical uniform decision language for **$H$-Recoloring** (Footnote 1 MNP generality):
instances `(H, G, α, β)` where `H` has the monochromatic neighborhood property and `α, β`
are valid $H$-colorings connected by a path in $\Hom_1(G, H)$. -/
def homReconfLanguage : Set HomReconfInstance :=
  {I | I.target.2.HasMonochromaticNeighborhood ∧
    ∃ (hα : IsHomColoring I.graph.2 I.target.2 I.alpha)
      (hβ : IsHomColoring I.graph.2 I.target.2 I.beta),
      (homRecoloringGraph I.graph.2 I.target.2).Reachable hα.toLoopHom hβ.toLoopHom}

theorem homReconfLanguage_def :
    homReconfLanguage =
      {I : HomReconfInstance |
        I.target.2.HasMonochromaticNeighborhood ∧
        ∃ (hα : IsHomColoring I.graph.2 I.target.2 I.alpha)
          (hβ : IsHomColoring I.graph.2 I.target.2 I.beta),
          (homRecoloringGraph I.graph.2 I.target.2).Reachable
            hα.toLoopHom hβ.toLoopHom} := by rfl

@[simp, grind =]
theorem mem_homReconfLanguage_iff {I : HomReconfInstance} :
    I ∈ homReconfLanguage ↔
      I.target.2.HasMonochromaticNeighborhood ∧
      ∃ (hα : IsHomColoring I.graph.2 I.target.2 I.alpha)
        (hβ : IsHomColoring I.graph.2 I.target.2 I.beta),
        (homRecoloringGraph I.graph.2 I.target.2).Reachable
          hα.toLoopHom hβ.toLoopHom := by rfl

/-- Uniform decision language for **$H$-Recoloring** on loopless square-free target graphs `H`
(exact Section 2 standing hypothesis `homoReconf.tex:133, 170`). -/
def looplessHomReconfLanguage : Set HomReconfInstance :=
  {I | I.target.2.IsLoopless ∧ ¬I.target.2.HasC4Subgraph ∧
    ∃ (hα : IsHomColoring I.graph.2 I.target.2 I.alpha)
      (hβ : IsHomColoring I.graph.2 I.target.2 I.beta),
      (homRecoloringGraph I.graph.2 I.target.2).Reachable hα.toLoopHom hβ.toLoopHom}

theorem mem_looplessHomReconfLanguage_iff {I : HomReconfInstance} :
    I ∈ looplessHomReconfLanguage ↔ I.target.2.IsLoopless ∧ I ∈ homReconfLanguage := by
  constructor
  · rintro ⟨hl, hnc4, hreach⟩
    exact ⟨hl, (hl.hasMonochromaticNeighborhood_iff_not_c4).mpr hnc4, hreach⟩
  · rintro ⟨hl, hmnp, hreach⟩
    exact ⟨hl, (hl.hasMonochromaticNeighborhood_iff_not_c4).mp hmnp, hreach⟩

/-- Input carrier for uniform **Shortest $H$-Recoloring**: `(H, G, α, β)` paired with a target
step bound `ℓ : ℕ`. -/
abbrev ShortestHomReconfInstance : Type := HomReconfInstance × ℕ

/-- Canonical bitstring encoding of `ShortestHomReconfInstance`, pairing `encodeHomReconf`
with binary-encoded target bound `encodeBinaryNat`. -/
noncomputable def encodeShortestHomReconf :
    ShortestHomReconfInstance → List (HomReconfAlpha ⊕ Bool) :=
  encodeProdList encodeHomReconf encodeBinaryNat

theorem encodeShortestHomReconf_def (I : ShortestHomReconfInstance) :
    encodeShortestHomReconf I =
      (encodeHomReconf I.1).map Sum.inl ++ (encodeBinaryNat I.2).map Sum.inr :=
  encodeProdList_def _ _ _

/-- `encodeShortestHomReconf` is injective on `ShortestHomReconfInstance`. -/
theorem encodeShortestHomReconf_injective : Function.Injective encodeShortestHomReconf := by
  intro ⟨I₁, ℓ₁⟩ ⟨I₂, ℓ₂⟩ h
  have hI : encodeHomReconf I₁ = encodeHomReconf I₂ := by
    have hflt := congrArg (List.filterMap Sum.getLeft?) h
    simpa [encodeShortestHomReconf_def, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using hflt
  have hℓ : encodeBinaryNat ℓ₁ = encodeBinaryNat ℓ₂ := by
    have hflt := congrArg (List.filterMap Sum.getRight?) h
    simpa [encodeShortestHomReconf_def, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using hflt
  exact Prod.ext (encodeHomReconf_injective hI) (encodeBinaryNat_injective hℓ)

/-- Canonical uniform decision language for **Shortest $H$-Recoloring**: pairs
`((H, G, α, β), ℓ)` where `H` has the monochromatic neighborhood property and `α, β` are
$H$-colorings joined by a path of length at most `ℓ` in $\Hom_1(G, H)$. -/
def shortestHomReconfLanguage : Set ShortestHomReconfInstance :=
  {I | I.1.target.2.HasMonochromaticNeighborhood ∧
    ∃ (hα : IsHomColoring I.1.graph.2 I.1.target.2 I.1.alpha)
      (hβ : IsHomColoring I.1.graph.2 I.1.target.2 I.1.beta)
      (S : (homRecoloringGraph I.1.graph.2 I.1.target.2).Walk hα.toLoopHom hβ.toLoopHom),
      S.length ≤ I.2}

theorem shortestHomReconfLanguage_def :
    shortestHomReconfLanguage =
      {I : ShortestHomReconfInstance |
        I.1.target.2.HasMonochromaticNeighborhood ∧
        ∃ (hα : IsHomColoring I.1.graph.2 I.1.target.2 I.1.alpha)
          (hβ : IsHomColoring I.1.graph.2 I.1.target.2 I.1.beta)
          (S : (homRecoloringGraph I.1.graph.2 I.1.target.2).Walk hα.toLoopHom hβ.toLoopHom),
          S.length ≤ I.2} := by rfl

@[simp, grind =]
theorem mem_shortestHomReconfLanguage_iff {I : ShortestHomReconfInstance} :
    I ∈ shortestHomReconfLanguage ↔
      I.1.target.2.HasMonochromaticNeighborhood ∧
      ∃ (hα : IsHomColoring I.1.graph.2 I.1.target.2 I.1.alpha)
        (hβ : IsHomColoring I.1.graph.2 I.1.target.2 I.1.beta)
        (S : (homRecoloringGraph I.1.graph.2 I.1.target.2).Walk hα.toLoopHom hβ.toLoopHom),
        S.length ≤ I.2 := by rfl

/-- Uniform decision language for **Shortest $H$-Recoloring** on loopless square-free target
graphs `H` (exact Section 2 standing hypothesis `homoReconf.tex:133, 170`). -/
def looplessShortestHomReconfLanguage : Set ShortestHomReconfInstance :=
  {I | I.1.target.2.IsLoopless ∧ ¬I.1.target.2.HasC4Subgraph ∧
    ∃ (hα : IsHomColoring I.1.graph.2 I.1.target.2 I.1.alpha)
      (hβ : IsHomColoring I.1.graph.2 I.1.target.2 I.1.beta)
      (S : (homRecoloringGraph I.1.graph.2 I.1.target.2).Walk hα.toLoopHom hβ.toLoopHom),
      S.length ≤ I.2}

theorem mem_looplessShortestHomReconfLanguage_iff {I : ShortestHomReconfInstance} :
    I ∈ looplessShortestHomReconfLanguage ↔
      I.1.target.2.IsLoopless ∧ I ∈ shortestHomReconfLanguage := by
  constructor
  · rintro ⟨hl, hnc4, hreach⟩
    exact ⟨hl, (hl.hasMonochromaticNeighborhood_iff_not_c4).mpr hnc4, hreach⟩
  · rintro ⟨hl, hmnp, hreach⟩
    exact ⟨hl, (hl.hasMonochromaticNeighborhood_iff_not_c4).mp hmnp, hreach⟩

end ComplexityInstances

end Papers.arxiv_1408_2812

end
