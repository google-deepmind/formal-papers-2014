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

public import Papers.arxiv_1408_2812.Defs

/-!
# Homomorphism Reconfiguration: Topological Validity and Tight Closed Walks

Formalizes Sections 4 and 5 of *Homomorphism reconfiguration via homotopy* (`arXiv:1408.2812v2`,
`homoReconf.tex`):

1. **Walk-conjugation lemma (`mapWalk_eq_conj_of_stepWalk`, `vertexWalk_eq_conj_of_walk`,
   `mapWalk_eq_conj_of_vertexWalk`)**: fundamental groupoid rectangle identity for one-step and
   arbitrary reconfiguration sequences (Lemma 4.1).
2. **Topological validity (`isTopologicallyValid_iff_path_indep`, `vertexTarget`,
   `canonicalVertexTarget`, `isTopologicallyValid_of_isRealizable`)**: path-independence
   characterization (Lemma 4.4), canonical vertex targets with edge laws, and validity of
   realizable walks (Corollary 4.3).
3. **Tight closed walks and frozen vertices (`isFrozenVertex_of_mem_isTightClosedWalk`,
   `eq_of_isRealizable_of_isTightClosedWalk`)**: vertices on an $\alpha$-tight closed walk are
   frozen (Lemma 5.1) and uniquely determine $Q$ (Corollary 5.2).
4. **Dart digraph characterization (`TightDartPath`,
   `exists_isTightClosedWalk_iff_exists_tightDart_cycle`,
   `exists_isTightClosedWalk_iff_bounded`)**: directed-cycle characterization in `TightDartStep`
   (Lemma 5.3) and finite bound $|V|^2$.

## Main declarations

- `Papers.arxiv_1408_2812.mapWalk_eq_conj_of_stepWalk`,
  `Papers.arxiv_1408_2812.stepWalk_eq_conj_of_walk`,
  `Papers.arxiv_1408_2812.vertexWalk_eq_conj_of_walk`,
  `Papers.arxiv_1408_2812.mapWalk_eq_conj_of_vertexWalk`
- `Papers.arxiv_1408_2812.isTopologicallyValid_iff_path_indep`,
  `Papers.arxiv_1408_2812.vertexTarget`, `Papers.arxiv_1408_2812.canonicalVertexTarget`,
  `Papers.arxiv_1408_2812.isTopologicallyValid_of_isRealizable`
- `Papers.arxiv_1408_2812.exists_consecutive_darts_of_mem_support`,
  `Papers.arxiv_1408_2812.stepVertex_not_mem_support_of_isTightClosedWalk`,
  `Papers.arxiv_1408_2812.isFrozenVertex_of_mem_isTightClosedWalk`,
  `Papers.arxiv_1408_2812.eq_of_isRealizable_of_isFrozen`,
  `Papers.arxiv_1408_2812.eq_of_isRealizable_of_isTightClosedWalk`
- `Papers.arxiv_1408_2812.TightDartPath`,
  `Papers.arxiv_1408_2812.exists_isTightClosedWalk_iff_exists_tightDart_cycle`,
  `Papers.arxiv_1408_2812.exists_isTightClosedWalk_iff_bounded`

## Source correspondence

- `homoReconf.tex` (`arXiv:1408.2812v2`, March 2017):
  lines 315–363 (Lemma 4.1, `\label{lem:onePathImpliesAll}`), lines 381–387
  (Definition 4.2, `\label{def:topoValidDef}`), lines 389–394 (Corollary 4.3,
  `\label{cor:topoValid}`), lines 407–422 (Lemma 4.4, `\label{lem:oneImpliesAll}`),
  lines 439–451 (Lemma 5.1, `\label{lem:tightAreFrozen}`), lines 461–467 (Corollary 5.2,
  `\label{cor:tightDeterminesQ}`), lines 481–490 (Lemma 5.3, `\label{lem:tightAlgo}`).
-/

public section

namespace Papers.arxiv_1408_2812

open PaperLib SimpleGraph LoopGraph

section OnePathImpliesAll

variable {V U : Type*} {G : SimpleGraph V} {H : LoopGraph U}

private lemma ofWalk_nil_eq_id (u : U) :
    ReducedWalk.ofWalk (.nil : H.Walk u u) = ReducedWalk.id H u := ReducedWalk.ext (by simp)

private lemma id_inv_eq_id (u : U) : (ReducedWalk.id H u).inv = ReducedWalk.id H u :=
  ReducedWalk.ext (by simp)

private lemma mul_inv_cancel_right {a b c : U} (x : ReducedWalk H a b) (y : ReducedWalk H b c) :
    x.inv.mul (x.mul y) = y := by
  rw [← ReducedWalk.mul_assoc, ReducedWalk.inv_mul, ReducedWalk.id_mul]

private lemma mul_mul_inv_cancel_mid {a b c d : U} (w : ReducedWalk H a b)
    (x : ReducedWalk H b c) (y : ReducedWalk H b d) :
    w.mul (x.mul (x.inv.mul y)) = w.mul y := by
  rw [← ReducedWalk.mul_assoc x, ReducedWalk.mul_inv, ReducedWalk.id_mul]

private lemma reducedWalk_conj_swap {a b c d : U} {X : ReducedWalk H a b}
    {Y : ReducedWalk H c d} {P : ReducedWalk H a c} {Q : ReducedWalk H b d}
    (h : Y = P.inv.mul (X.mul Q)) : Q = X.inv.mul (P.mul Y) := by
  calc Q = (X.inv.mul X).mul Q := by rw [ReducedWalk.inv_mul, ReducedWalk.id_mul]
    _ = X.inv.mul ((P.mul P.inv).mul (X.mul Q)) := by
      simp only [ReducedWalk.mul_inv, ReducedWalk.id_mul, ReducedWalk.mul_assoc]
    _ = X.inv.mul (P.mul Y) := by simp only [ReducedWalk.mul_assoc, ← h]

private lemma stepWalk_cons_nil_ne_ne {x₁ x₂ y₁ y₂ : U} (hx : x₁ = x₂) (hy : y₁ = y₂)
    (e₁ : H.Adj x₁ y₁) (e₂ : H.Adj x₂ y₂) :
    ReducedWalk.ofWalk (.cons e₂ .nil) =
      (ReducedWalk.ofWalk (hx ▸ (.nil : H.Walk x₁ x₁))).inv.mul
        ((ReducedWalk.ofWalk (.cons e₁ .nil)).mul
          (ReducedWalk.ofWalk (hy ▸ (.nil : H.Walk y₁ y₁)))) := by
  subst hx; subst hy
  rw [ofWalk_nil_eq_id, ofWalk_nil_eq_id, id_inv_eq_id, ReducedWalk.id_mul, ReducedWalk.mul_id]

private lemma stepWalk_cons_nil_ne_eq {x₁ x₂ y₁ y₂ h₀ : U} (hx₁ : x₁ = h₀) (hx₂ : x₂ = h₀)
    (hx : x₁ = x₂) (e₁ : H.Adj x₁ y₁) (e₂ : H.Adj x₂ y₂)
    (hl : H.Adj y₁ h₀) (hr : H.Adj h₀ y₂) :
    ReducedWalk.ofWalk (.cons e₂ .nil) =
      (ReducedWalk.ofWalk (hx ▸ (.nil : H.Walk x₁ x₁))).inv.mul
        ((ReducedWalk.ofWalk (.cons e₁ .nil)).mul
          (ReducedWalk.ofWalk (.cons hl (.cons hr .nil)))) := by
  subst hx₁; subst hx₂
  rw [ofWalk_nil_eq_id, id_inv_eq_id, ReducedWalk.id_mul, ← ReducedWalk.ofWalk_append,
    ReducedWalk.ofWalk_eq_ofWalk_iff]
  simpa using (LoopGraph.Walk.Homotopic.cancel_backtrack .nil e₁ (.cons hr .nil)).symm

private lemma stepWalk_cons_nil_eq_ne {x₁ x₂ y₁ y₂ h₀ : U} (hy₁ : y₁ = h₀) (hy₂ : y₂ = h₀)
    (hy : y₁ = y₂) (e₁ : H.Adj x₁ y₁) (e₂ : H.Adj x₂ y₂)
    (hl : H.Adj x₁ h₀) (hr : H.Adj h₀ x₂) :
    ReducedWalk.ofWalk (.cons e₂ .nil) =
      (ReducedWalk.ofWalk (.cons hl (.cons hr .nil))).inv.mul
        ((ReducedWalk.ofWalk (.cons e₁ .nil)).mul
          (ReducedWalk.ofWalk (hy ▸ (.nil : H.Walk y₁ y₁)))) := by
  subst hy₁; subst hy₂
  rw [ofWalk_nil_eq_id, ReducedWalk.mul_id, ← ReducedWalk.ofWalk_reverse,
    ← ReducedWalk.ofWalk_append, ReducedWalk.ofWalk_eq_ofWalk_iff]
  have hc := LoopGraph.Walk.Homotopic.cancel_backtrack (.cons (H.adj_symm hr) .nil)
    (H.adj_symm hl) .nil
  simpa [LoopGraph.Walk.concat_eq_append] using hc.symm

private lemma mapWalk_cons_nil_stepWalk (hmnp : H.HasMonochromaticNeighborhood)
    (hconn : G.Connected) (hedge : ∃ a b : V, G.Adj a b) {σ τ : toLoopHom G H}
    (hstep : (homRecoloringGraph G H).Adj σ τ) {u v : V} (hadj : G.Adj u v) :
    ReducedWalk.ofWalk (mapWalk τ (.cons hadj .nil)) =
      (ReducedWalk.ofWalk (stepWalk hmnp hconn hedge hstep u)).inv.mul
        ((ReducedWalk.ofWalk (mapWalk σ (.cons hadj .nil))).mul
          (ReducedWalk.ofWalk (stepWalk hmnp hconn hedge hstep v))) := by
  let w := stepVertex hstep
  by_cases hu : u = w <;> by_cases hv : v = w
  · exact (G.ne_of_adj hadj (hu.trans hv.symm)).elim
  · subst hu
    have hsp := stepNeighborColor_spec hmnp hconn hedge hstep hadj
    have hv_eq : σ v = τ v := (stepVertex_spec hstep).2 v hv
    rw [stepWalk_of_eq, stepWalk_of_ne hmnp hconn hedge hstep hv_eq]
    simpa [mapWalk_cons, mapWalk_nil] using
      stepWalk_cons_nil_eq_ne hsp.1 hsp.2 hv_eq (mapSimpleAdj σ hadj) (mapSimpleAdj τ hadj)
        (adj_stepNeighborColor_left hmnp hconn hedge hstep)
        (adj_stepNeighborColor_right hmnp hconn hedge hstep)
  · subst hv
    have hsp := stepNeighborColor_spec hmnp hconn hedge hstep hadj.symm
    have hu_eq : σ u = τ u := (stepVertex_spec hstep).2 u hu
    rw [stepWalk_of_ne hmnp hconn hedge hstep hu_eq, stepWalk_of_eq]
    simpa [mapWalk_cons, mapWalk_nil] using
      stepWalk_cons_nil_ne_eq hsp.1 hsp.2 hu_eq (mapSimpleAdj σ hadj) (mapSimpleAdj τ hadj)
        (adj_stepNeighborColor_left hmnp hconn hedge hstep)
        (adj_stepNeighborColor_right hmnp hconn hedge hstep)
  · have hu_eq : σ u = τ u := (stepVertex_spec hstep).2 u hu
    have hv_eq : σ v = τ v := (stepVertex_spec hstep).2 v hv
    rw [stepWalk_of_ne hmnp hconn hedge hstep hu_eq,
      stepWalk_of_ne hmnp hconn hedge hstep hv_eq]
    simpa [mapWalk_cons, mapWalk_nil] using
      stepWalk_cons_nil_ne_ne hu_eq hv_eq (mapSimpleAdj σ hadj) (mapSimpleAdj τ hadj)

/-- One-step case of Lemma 4.1: for a single step `σ → τ` in $\Hom_1(G, H)$ and any walk
`W : G.Walk u v`, $\overline{\tau(W)} = \overline{S(u)}^{-1} \cdot \overline{\sigma(W)}
\cdot \overline{S(v)}$. -/
theorem mapWalk_eq_conj_of_stepWalk (hmnp : H.HasMonochromaticNeighborhood)
    (hconn : G.Connected) (hedge : ∃ a b : V, G.Adj a b) {σ τ : toLoopHom G H}
    (hstep : (homRecoloringGraph G H).Adj σ τ) {u v : V} (W : G.Walk u v) :
    ReducedWalk.ofWalk (mapWalk τ W) =
      (ReducedWalk.ofWalk (stepWalk hmnp hconn hedge hstep u)).inv.mul
        ((ReducedWalk.ofWalk (mapWalk σ W)).mul
          (ReducedWalk.ofWalk (stepWalk hmnp hconn hedge hstep v))) := by
  induction W with
  | @nil u => simp only [mapWalk_nil, ofWalk_nil_eq_id, ReducedWalk.id_mul, ReducedWalk.inv_mul]
  | @cons u x v hadj W' ih =>
    have hsplit : SimpleGraph.Walk.cons hadj W' = (SimpleGraph.Walk.cons hadj .nil).append W' :=
      rfl
    rw [hsplit, mapWalk_append, mapWalk_append, ReducedWalk.ofWalk_append,
      ReducedWalk.ofWalk_append, mapWalk_cons_nil_stepWalk hmnp hconn hedge hstep hadj, ih]
    simp only [ReducedWalk.mul_assoc]
    rw [mul_mul_inv_cancel_mid (ReducedWalk.ofWalk (mapWalk σ (.cons hadj .nil)))
      (ReducedWalk.ofWalk (stepWalk hmnp hconn hedge hstep x))]

/-- Dual one-step form: for a single step `σ → τ`, $\overline{S(v)} = \overline{\sigma(W)}^{-1}
\cdot \overline{S(u)} \cdot \overline{\tau(W)}$. -/
theorem stepWalk_eq_conj_of_walk (hmnp : H.HasMonochromaticNeighborhood)
    (hconn : G.Connected) (hedge : ∃ a b : V, G.Adj a b) {σ τ : toLoopHom G H}
    (hstep : (homRecoloringGraph G H).Adj σ τ) {u v : V} (W : G.Walk u v) :
    ReducedWalk.ofWalk (stepWalk hmnp hconn hedge hstep v) =
      (ReducedWalk.ofWalk (mapWalk σ W)).inv.mul
        ((ReducedWalk.ofWalk (stepWalk hmnp hconn hedge hstep u)).mul
          (ReducedWalk.ofWalk (mapWalk τ W))) :=
  reducedWalk_conj_swap (mapWalk_eq_conj_of_stepWalk hmnp hconn hedge hstep W)

/-- **Walk-conjugation lemma**: for any reconfiguration sequence `S` from `α` to `β` and any
walk `W : G.Walk u v`, $\overline{S(v)} = \overline{\alpha(W)}^{-1} \cdot \overline{S(u)} \cdot
\overline{\beta(W)}$. -/
theorem vertexWalk_eq_conj_of_walk (hmnp : H.HasMonochromaticNeighborhood)
    (hconn : G.Connected) (hedge : ∃ a b : V, G.Adj a b) {α β : toLoopHom G H}
    (S : (homRecoloringGraph G H).Walk α β) {u v : V} (W : G.Walk u v) :
    ReducedWalk.ofWalk (vertexWalk hmnp hconn hedge S v) =
      (ReducedWalk.ofWalk (mapWalk α W)).inv.mul
        ((ReducedWalk.ofWalk (vertexWalk hmnp hconn hedge S u)).mul
          (ReducedWalk.ofWalk (mapWalk β W))) := by
  induction S with
  | @nil α =>
    simp only [vertexWalk_nil, ofWalk_nil_eq_id, ReducedWalk.id_mul, ReducedWalk.inv_mul]
  | @cons α γ β hstep S' ih =>
    rw [vertexWalk_cons, vertexWalk_cons, ReducedWalk.ofWalk_append,
      ReducedWalk.ofWalk_append, stepWalk_eq_conj_of_walk hmnp hconn hedge hstep W, ih]
    simp only [ReducedWalk.mul_assoc]
    rw [mul_mul_inv_cancel_mid (ReducedWalk.ofWalk (stepWalk hmnp hconn hedge hstep u))
      (ReducedWalk.ofWalk (mapWalk γ W))]

/-- Symmetric form of the walk-conjugation lemma: $\overline{\beta(W)} = \overline{S(u)}^{-1}
\cdot \overline{\alpha(W)} \cdot \overline{S(v)}$. -/
theorem mapWalk_eq_conj_of_vertexWalk (hmnp : H.HasMonochromaticNeighborhood)
    (hconn : G.Connected) (hedge : ∃ a b : V, G.Adj a b) {α β : toLoopHom G H}
    (S : (homRecoloringGraph G H).Walk α β) {u v : V} (W : G.Walk u v) :
    ReducedWalk.ofWalk (mapWalk β W) =
      (ReducedWalk.ofWalk (vertexWalk hmnp hconn hedge S u)).inv.mul
        ((ReducedWalk.ofWalk (mapWalk α W)).mul
          (ReducedWalk.ofWalk (vertexWalk hmnp hconn hedge S v))) :=
  reducedWalk_conj_swap (vertexWalk_eq_conj_of_walk hmnp hconn hedge S W)

end OnePathImpliesAll

section TopologicalValidity

variable {V U : Type*} {G : SimpleGraph V} {H : LoopGraph U}

/-- Characterization of topological validity by path independence: `Q` is topologically valid for
`(α, β, q)` iff $\overline{\alpha(W)}^{-1} \cdot Q \cdot \overline{\beta(W)}$ depends only on
the target vertex `w` and not on the walk `W : G.Walk q w`. -/
theorem isTopologicallyValid_iff_path_indep (α β : toLoopHom G H) (q : V)
    (Q : LoopGraph.ReducedWalk H (α q) (β q)) :
    IsTopologicallyValid G H α β q Q ↔
      ∀ (w : V) (W₁ W₂ : G.Walk q w),
        (ReducedWalk.ofWalk (mapWalk α W₁)).inv.mul (Q.mul (ReducedWalk.ofWalk (mapWalk β W₁))) =
          (ReducedWalk.ofWalk (mapWalk α W₂)).inv.mul
            (Q.mul (ReducedWalk.ofWalk (mapWalk β W₂))) := by
  rw [isTopologicallyValid_iff]
  constructor
  · intro hvalid w W₁ W₂
    have hC := hvalid (W₁.append W₂.reverse)
    rw [mapWalk_append, mapWalk_append, mapWalk_reverse, mapWalk_reverse,
      ReducedWalk.ofWalk_append, ReducedWalk.ofWalk_append,
      ReducedWalk.ofWalk_reverse, ReducedWalk.ofWalk_reverse] at hC
    let a₁ := ReducedWalk.ofWalk (mapWalk α W₁)
    let a₂ := ReducedWalk.ofWalk (mapWalk α W₂)
    let b₁ := ReducedWalk.ofWalk (mapWalk β W₁)
    let b₂ := ReducedWalk.ofWalk (mapWalk β W₂)
    have hmid : a₁.inv.mul (Q.mul (b₁.mul b₂.inv)) = a₂.inv.mul Q := by
      rw [hC]; simp only [ReducedWalk.mul_assoc]
      rw [mul_mul_inv_cancel_mid a₁.inv Q, mul_inv_cancel_right]
    calc a₁.inv.mul (Q.mul b₁)
      _ = (a₁.inv.mul (Q.mul (b₁.mul b₂.inv))).mul b₂ := by
        simp only [ReducedWalk.mul_assoc, ReducedWalk.inv_mul, ReducedWalk.mul_id]
      _ = a₂.inv.mul (Q.mul b₂) := by rw [hmid, ReducedWalk.mul_assoc]
  · intro hindep C
    have hC := hindep q C .nil
    rw [mapWalk_nil, mapWalk_nil, ofWalk_nil_eq_id, ofWalk_nil_eq_id, id_inv_eq_id,
      ReducedWalk.id_mul, ReducedWalk.mul_id] at hC
    exact reducedWalk_conj_swap hC.symm

/-- Candidate reduced vertex walk at `v` induced by `Q` along a walk `W : G.Walk q v`. -/
noncomputable def vertexTarget (α β : toLoopHom G H) {q v : V} (W : G.Walk q v)
    (Q : LoopGraph.ReducedWalk H (α q) (β q)) : LoopGraph.ReducedWalk H (α v) (β v) :=
  (ReducedWalk.ofWalk (mapWalk α W)).inv.mul (Q.mul (ReducedWalk.ofWalk (mapWalk β W)))

theorem vertexTarget_def (α β : toLoopHom G H) {q v : V} (W : G.Walk q v)
    (Q : LoopGraph.ReducedWalk H (α q) (β q)) :
    vertexTarget α β W Q =
      (ReducedWalk.ofWalk (mapWalk α W)).inv.mul
        (Q.mul (ReducedWalk.ofWalk (mapWalk β W))) := by rfl

@[simp]
theorem vertexTarget_nil (α β : toLoopHom G H) (q : V)
    (Q : LoopGraph.ReducedWalk H (α q) (β q)) :
    vertexTarget α β (.nil : G.Walk q q) Q = Q := by
  rw [vertexTarget_def, mapWalk_nil, mapWalk_nil, ofWalk_nil_eq_id, ofWalk_nil_eq_id,
    id_inv_eq_id, ReducedWalk.id_mul, ReducedWalk.mul_id]

/-- Under topological validity, `vertexTarget α β W Q` is independent of the choice of `W`. -/
theorem vertexTarget_eq {α β : toLoopHom G H} {q v : V} {Q : LoopGraph.ReducedWalk H (α q) (β q)}
    (hvalid : IsTopologicallyValid G H α β q Q) (W₁ W₂ : G.Walk q v) :
    vertexTarget α β W₁ Q = vertexTarget α β W₂ Q :=
  (isTopologicallyValid_iff_path_indep α β q Q).mp hvalid v W₁ W₂

/-- Edge transition relation for `vertexTarget` when extending `W` across an edge `u ~ v`. -/
theorem vertexTarget_concat (α β : toLoopHom G H) {q u v : V} (W : G.Walk q u)
    (hadj : G.Adj u v) (Q : LoopGraph.ReducedWalk H (α q) (β q)) :
    vertexTarget α β (W.concat hadj) Q =
      (ReducedWalk.mk (Walk.isReduced_cons_nil (mapSimpleAdj α hadj.symm))).mul
        ((vertexTarget α β W Q).mul
          (ReducedWalk.mk (Walk.isReduced_cons_nil (mapSimpleAdj β hadj)))) := by
  rw [vertexTarget_def, vertexTarget_def, mapWalk_concat, mapWalk_concat,
    LoopGraph.Walk.concat_eq_append, LoopGraph.Walk.concat_eq_append,
    ReducedWalk.ofWalk_append, ReducedWalk.ofWalk_append, ReducedWalk.inv_mul_rev]
  have hα : (ReducedWalk.ofWalk (.cons (mapSimpleAdj α hadj) .nil)).inv =
      ReducedWalk.mk (Walk.isReduced_cons_nil (mapSimpleAdj α hadj.symm)) :=
    ReducedWalk.ext (by
      rw [ReducedWalk.walk_inv, ReducedWalk.walk_ofWalk, Walk.reduce_cons_nil,
        LoopGraph.Walk.reverse_cons, LoopGraph.Walk.reverse_nil, LoopGraph.Walk.concat_nil,
        ReducedWalk.walk_mk])
  have hβ : ReducedWalk.ofWalk (.cons (mapSimpleAdj β hadj) .nil) =
      ReducedWalk.mk (Walk.isReduced_cons_nil (mapSimpleAdj β hadj)) :=
    ReducedWalk.ext (by rw [ReducedWalk.walk_ofWalk, Walk.reduce_cons_nil, ReducedWalk.walk_mk])
  rw [hα, hβ]; simp only [ReducedWalk.mul_assoc]

/-- Parity preservation for `vertexTarget`: if `Q` has even length, so does `vertexTarget`. -/
theorem even_length_vertexTarget {α β : toLoopHom G H} {q v : V} (W : G.Walk q v)
    {Q : LoopGraph.ReducedWalk H (α q) (β q)} (hQ : Even Q.walk.length) :
    Even (vertexTarget α β W Q).walk.length := by
  rw [vertexTarget_def, ReducedWalk.even_length_mul_iff, ReducedWalk.even_length_mul_iff,
    ReducedWalk.walk_inv, LoopGraph.Walk.length_reverse, ReducedWalk.walk_ofWalk,
    ReducedWalk.walk_ofWalk]
  simp only [Walk.even_length_reduce_iff, length_mapWalk]; tauto

/-- Canonical vertex target $S_v$ at `v` defined via a chosen simple path from `q` to `v`. -/
noncomputable def canonicalVertexTarget (hconn : G.Connected) (α β : toLoopHom G H) (q : V)
    (Q : LoopGraph.ReducedWalk H (α q) (β q)) (v : V) :
    LoopGraph.ReducedWalk H (α v) (β v) :=
  vertexTarget α β (Classical.choose (hconn.exists_isPath q v)) Q

theorem canonicalVertexTarget_def (hconn : G.Connected) (α β : toLoopHom G H) (q : V)
    (Q : LoopGraph.ReducedWalk H (α q) (β q)) (v : V) :
    canonicalVertexTarget hconn α β q Q v =
      vertexTarget α β (Classical.choose (hconn.exists_isPath q v)) Q := by rfl

/-- Under topological validity, `canonicalVertexTarget` equals `vertexTarget α β W Q` for every
walk `W : G.Walk q v`. -/
theorem canonicalVertexTarget_eq_of_walk {hconn : G.Connected} {α β : toLoopHom G H} {q : V}
    {Q : LoopGraph.ReducedWalk H (α q) (β q)} (hvalid : IsTopologicallyValid G H α β q Q)
    {v : V} (W : G.Walk q v) :
    canonicalVertexTarget hconn α β q Q v = vertexTarget α β W Q := vertexTarget_eq hvalid _ W

/-- If `Q` has even length, then `canonicalVertexTarget` has even length at every vertex. -/
theorem even_length_canonicalVertexTarget {hconn : G.Connected} {α β : toLoopHom G H} {q : V}
    {Q : LoopGraph.ReducedWalk H (α q) (β q)} (hQ : Even Q.walk.length) (v : V) :
    Even (canonicalVertexTarget hconn α β q Q v).walk.length := even_length_vertexTarget _ hQ

@[simp]
theorem canonicalVertexTarget_self (hconn : G.Connected) (α β : toLoopHom G H) (q : V)
    (Q : LoopGraph.ReducedWalk H (α q) (β q)) :
    canonicalVertexTarget hconn α β q Q q = Q := by
  rw [canonicalVertexTarget_def]
  have hnil : (Classical.choose (hconn.exists_isPath q q)).Nil :=
    SimpleGraph.Walk.isPath_iff_nil.mp (Classical.choose_spec (hconn.exists_isPath q q))
  cases heq : Classical.choose (hconn.exists_isPath q q) with
  | nil => rw [vertexTarget_nil]
  | cons _ _ => simp [heq] at hnil

/-- Edge transition relation for `canonicalVertexTarget` under topological validity. -/
theorem canonicalVertexTarget_adj {hconn : G.Connected} {α β : toLoopHom G H} {q : V}
    {Q : LoopGraph.ReducedWalk H (α q) (β q)} (hvalid : IsTopologicallyValid G H α β q Q)
    {u v : V} (hadj : G.Adj u v) :
    canonicalVertexTarget hconn α β q Q v =
      (ReducedWalk.mk (Walk.isReduced_cons_nil (mapSimpleAdj α hadj.symm))).mul
        ((canonicalVertexTarget hconn α β q Q u).mul
          (ReducedWalk.mk (Walk.isReduced_cons_nil (mapSimpleAdj β hadj)))) := by
  let W := Classical.choose (hconn.exists_isPath q u)
  rw [canonicalVertexTarget_eq_of_walk hvalid (W.concat hadj), vertexTarget_concat,
    canonicalVertexTarget_def]

/-- **Topological validity of realizable walks**: every realizable reduced walk `Q` for
`(α, β, q)` is topologically valid. -/
theorem isTopologicallyValid_of_isRealizable {hmnp : H.HasMonochromaticNeighborhood}
    {hconn : G.Connected} {hedge : ∃ a b : V, G.Adj a b} {α β : toLoopHom G H} {q : V}
    {Q : LoopGraph.ReducedWalk H (α q) (β q)} (h : IsRealizable hmnp hconn hedge α β q Q) :
    IsTopologicallyValid G H α β q Q := by
  obtain ⟨S, rfl⟩ := isRealizable_iff.mp h
  rw [isTopologicallyValid_iff]
  exact fun C ↦ mapWalk_eq_conj_of_vertexWalk hmnp hconn hedge S C

end TopologicalValidity

section TightClosedWalks

variable {V U : Type*} {G : SimpleGraph V} {H : LoopGraph U}

private lemma exists_walk_split_of_mem_support {a b w : V} :
    ∀ p : G.Walk a b, w ∈ p.support → ∃ (P : G.Walk a w) (Q : G.Walk w b), p = P.append Q
  | .nil, hw => by simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
                   subst hw; exact ⟨.nil, .nil, rfl⟩
  | .cons hadj p', hw => by
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw'
    · exact ⟨.nil, .cons hadj p', rfl⟩
    · obtain ⟨P, Q, rfl⟩ := exists_walk_split_of_mem_support p' hw'
      exact ⟨.cons hadj P, Q, rfl⟩

/-- Every vertex `w` on a nonempty closed walk `C : G.Walk u u` sits between two consecutive
edges `(u', w)` and `(w, w')` inside `C.append C`. -/
theorem exists_consecutive_darts_of_mem_support {u w : V} {C : G.Walk u u}
    (hC : ¬C.Nil) (hw : w ∈ C.support) :
    ∃ (u' w' : V) (hu' : G.Adj u' w) (hw' : G.Adj w w')
      (L : G.Walk u u') (R : G.Walk w' u),
      C.append C = L.append (.cons hu' (.cons hw' R)) := by
  obtain ⟨P, Q, hPQ⟩ := exists_walk_split_of_mem_support C hw
  cases P with
  | nil =>
    cases Q with
    | nil => exact (hC (by simpa using hPQ)).elim
    | @cons _ w' _ hw' Q' =>
      obtain ⟨u', L, hu', hL⟩ := SimpleGraph.Walk.exists_cons_eq_concat hw' Q'
      have hC_cons : C = .cons hw' Q' := by simpa using hPQ
      refine ⟨u', w', hu', hw', L, Q', ?_⟩
      rw [show C.append C = (L.concat hu').append (.cons hw' Q') from
        congrArg₂ SimpleGraph.Walk.append (hC_cons.trans hL) hC_cons,
        SimpleGraph.Walk.concat_append]
  | @cons _ x _ hPx P' =>
    obtain ⟨u', P₀, hu', hP₀⟩ := SimpleGraph.Walk.exists_cons_eq_concat hPx P'
    cases Q with
    | nil =>
      have hC_cons : C = .cons hPx P' := by simpa using hPQ
      refine ⟨u', x, hu', hPx, P₀, P', ?_⟩
      rw [show C.append C = (P₀.concat hu').append (.cons hPx P') from
        congrArg₂ SimpleGraph.Walk.append (hC_cons.trans hP₀) hC_cons,
        SimpleGraph.Walk.concat_append]
    | @cons _ w' _ hw' Q' =>
      refine ⟨u', w', hu', hw', P₀, Q'.append C, ?_⟩
      have hC_eq : C = P₀.append (.cons hu' (.cons hw' Q')) := by
        rw [hPQ, hP₀, SimpleGraph.Walk.concat_append]
      nth_rw 1 [hC_eq]; rw [← SimpleGraph.Walk.append_assoc]
      simp only [SimpleGraph.Walk.cons_append]

private lemma isReduced_cons_cons_congr {a₁ a₂ x₁ x₂ y₁ y₂ z₁ z₂ : U}
    (ha : a₁ = a₂) (hx : x₁ = x₂) (hy : y₁ = y₂)
    (e₁ : H.Adj a₁ x₁) (e₂ : H.Adj x₁ y₁) (p : H.Walk y₁ z₁)
    (e₁' : H.Adj a₂ x₂) (e₂' : H.Adj x₂ y₂) (p' : H.Walk y₂ z₂)
    (hp : (LoopGraph.Walk.cons e₂ p).IsReduced ↔ (LoopGraph.Walk.cons e₂' p').IsReduced) :
    (LoopGraph.Walk.cons e₁ (.cons e₂ p)).IsReduced ↔
      (LoopGraph.Walk.cons e₁' (.cons e₂' p')).IsReduced := by
  subst ha; subst hx; subst hy; simp only [LoopGraph.Walk.isReduced_cons_cons_iff, hp]

private lemma isReduced_mapWalk_of_eqOn {a b : V} (P : G.Walk a b) (f g : toLoopHom G H)
    (heq : ∀ x ∈ P.support, f x = g x) :
    (mapWalk f P).IsReduced ↔ (mapWalk g P).IsReduced := by
  induction P with
  | nil => simp [mapWalk_nil]
  | @cons a x b h₁ P' ih =>
    cases P' with
    | nil => simp [mapWalk_cons, mapWalk_nil]
    | @cons _ y _ h₂ P'' =>
      simp only [mapWalk_cons]
      have ih' := ih fun z hz ↦ heq z (List.mem_cons_of_mem _ hz)
      simp only [mapWalk_cons] at ih'
      exact isReduced_cons_cons_congr (heq a (by simp)) (heq x (by simp)) (heq y (by simp))
        _ _ _ _ _ _ ih'

private lemma isTightClosedWalk_of_eqOn {u : V} {C : G.Walk u u} {f g : toLoopHom G H}
    (hC : IsTightClosedWalk G H f u C) (heq : ∀ x ∈ C.support, f x = g x) :
    IsTightClosedWalk G H g u C := by
  rw [isTightClosedWalk_iff, LoopGraph.Walk.isCyclicallyReduced_iff] at hC ⊢
  refine ⟨hC.1, (isReduced_mapWalk_of_eqOn C f g heq).mp hC.2.1, ?_⟩
  rw [← mapWalk_append] at hC ⊢
  refine (isReduced_mapWalk_of_eqOn (C.append C) f g fun x hx ↦ ?_).mp hC.2.2
  rw [SimpleGraph.Walk.support_append] at hx
  rcases List.mem_append.mp hx with hx₁ | hx₂
  · exact heq x hx₁
  · exact heq x (List.tail_subset _ hx₂)

/-- No reconfiguration step from `α` can recolor any vertex belonging to an `α`-tight closed
walk `C`. -/
theorem stepVertex_not_mem_support_of_isTightClosedWalk
    (hmnp : H.HasMonochromaticNeighborhood) (hconn : G.Connected) (hedge : ∃ a b : V, G.Adj a b)
    {α γ : toLoopHom G H} {u : V} {C : G.Walk u u} (hC : IsTightClosedWalk G H α u C)
    (hstep : (homRecoloringGraph G H).Adj α γ) :
    stepVertex hstep ∉ C.support := by
  intro hw
  rw [isTightClosedWalk_iff, LoopGraph.Walk.isCyclicallyReduced_iff] at hC
  obtain ⟨u', w', hu', hw', L, R, hCC⟩ := exists_consecutive_darts_of_mem_support hC.1 hw
  have hcol_u' := stepNeighborColor_eq hmnp hconn hedge hstep hu'.symm
  have hcol_w' := stepNeighborColor_eq hmnp hconn hedge hstep hw'
  have hred : ((mapWalk α L).append
      (.cons (mapSimpleAdj α hu') (.cons (mapSimpleAdj α hw') (mapWalk α R)))).IsReduced := by
    have hmap := congrArg (mapWalk α) hCC
    simp only [mapWalk_append, mapWalk_cons] at hmap
    rw [← hmap]; exact hC.2.2
  exact ((LoopGraph.Walk.isReduced_cons_cons_iff _ _ _).mp
    (hred.of_append_right (p := mapWalk α L))).1 (hcol_u'.trans hcol_w'.symm)

/-- **Tight closed walks freeze their vertices**: every vertex on an `α`-tight closed walk `C`
is frozen in `α`. -/
theorem isFrozenVertex_of_mem_isTightClosedWalk
    (hmnp : H.HasMonochromaticNeighborhood) (hconn : G.Connected) (hedge : ∃ a b : V, G.Adj a b)
    (α : toLoopHom G H) (u : V) (C : G.Walk u u) (hC : IsTightClosedWalk G H α u C)
    {v : V} (hv : v ∈ C.support) : IsFrozenVertex G H α v := by
  rw [isFrozenVertex_iff]
  intro β ⟨S⟩
  have hwalk : ∀ {σ τ : toLoopHom G H} (S' : (homRecoloringGraph G H).Walk σ τ),
      IsTightClosedWalk G H σ u C → ∀ x ∈ C.support, τ x = σ x := by
    intro σ τ S'
    induction S' with
    | nil => intro _ _ _; rfl
    | @cons σ γ τ hstep S'' ih =>
      intro hσ x hx
      have hagree : ∀ y ∈ C.support, σ y = γ y := fun y hy ↦
        (stepVertex_spec hstep).2 y fun heq ↦
          stepVertex_not_mem_support_of_isTightClosedWalk hmnp hconn hedge hσ hstep (heq ▸ hy)
      exact (ih (isTightClosedWalk_of_eqOn hσ hagree) x hx).trans (hagree x hx).symm
  exact hwalk S hC v hv

private lemma eq_of_conj_eqRec_nil {a b c d : U} {h₁ : a = b} (h₂ : b = a)
    {Q : ReducedWalk H c d} {A : ReducedWalk H a c} {B : ReducedWalk H b d}
    (hconj : Q = A.inv.mul ((ReducedWalk.ofWalk (h₁ ▸ (.nil : H.Walk a a))).mul B)) :
    Q = A.inv.mul (h₂ ▸ B) := by
  cases h₂; rw [ofWalk_nil_eq_id, ReducedWalk.id_mul] at hconj; exact hconj

/-- Any frozen vertex `v` pins down the unique realizable walk `Q` for `(α, β, q)`. -/
theorem eq_of_isRealizable_of_isFrozen {hmnp : H.HasMonochromaticNeighborhood}
    {hconn : G.Connected} {hedge : ∃ a b : V, G.Adj a b} {α β : toLoopHom G H} {q v : V}
    {Q : LoopGraph.ReducedWalk H (α q) (β q)} (hreal : IsRealizable hmnp hconn hedge α β q Q)
    (hfroz : IsFrozenVertex G H α v) (W : G.Walk v q) :
    ∃ h : β v = α v,
      Q = (ReducedWalk.ofWalk (mapWalk α W)).inv.mul (h ▸ ReducedWalk.ofWalk (mapWalk β W)) := by
  obtain ⟨S, rfl⟩ := isRealizable_iff.mp hreal
  have hv : β v = α v := hfroz.eq ⟨S⟩
  have hconj := vertexWalk_eq_conj_of_walk hmnp hconn hedge S W
  rw [vertexWalk_eq_nil_of_isFrozen hfroz S] at hconj
  exact ⟨hv, eq_of_conj_eqRec_nil hv hconj⟩

/-- **Tight closed walks determine `Q`**: if `Q` is realizable for `(α, β, q)` and `C` is an
`α`-tight closed walk, then for any `v ∈ C.support` and walk `W : G.Walk v q`,
`β v = α v` and $Q = \overline{\alpha(W)}^{-1} \cdot \overline{\beta(W)}$. -/
theorem eq_of_isRealizable_of_isTightClosedWalk {hmnp : H.HasMonochromaticNeighborhood}
    {hconn : G.Connected} {hedge : ∃ a b : V, G.Adj a b} {α β : toLoopHom G H} {q u v : V}
    {C : G.Walk u u} {Q : LoopGraph.ReducedWalk H (α q) (β q)}
    (hreal : IsRealizable hmnp hconn hedge α β q Q) (hC : IsTightClosedWalk G H α u C)
    (hv : v ∈ C.support) (W : G.Walk v q) :
    ∃ h : β v = α v,
      Q = (ReducedWalk.ofWalk (mapWalk α W)).inv.mul (h ▸ ReducedWalk.ofWalk (mapWalk β W)) :=
  eq_of_isRealizable_of_isFrozen hreal
    (isFrozenVertex_of_mem_isTightClosedWalk hmnp hconn hedge α u C hC hv) W

end TightClosedWalks

section DartDigraph

variable {V U : Type*} {G : SimpleGraph V} {H : LoopGraph U}

/-- Directed walk of length `n` from dart `e₁` to dart `e₂` in the `TightDartStep G H α`
digraph on `V × V`. -/
inductive TightDartPath (G : SimpleGraph V) (H : LoopGraph U) (α : toLoopHom G H) :
    V × V → V × V → ℕ → Prop
  | refl (e : V × V) : TightDartPath G H α e e 0
  | step {e₁ e₂ e₃ : V × V} {n : ℕ} :
      TightDartStep G H α e₁ e₂ → TightDartPath G H α e₂ e₃ n →
        TightDartPath G H α e₁ e₃ (n + 1)

@[simp]
theorem tightDartPath_zero_iff (α : toLoopHom G H) {e₁ e₂ : V × V} :
    TightDartPath G H α e₁ e₂ 0 ↔ e₁ = e₂ :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ .refl e₁⟩

theorem tightDartPath_succ_iff (α : toLoopHom G H) {e₁ e₃ : V × V} {n : ℕ} :
    TightDartPath G H α e₁ e₃ (n + 1) ↔
      ∃ e₂ : V × V, TightDartStep G H α e₁ e₂ ∧ TightDartPath G H α e₂ e₃ n :=
  ⟨fun h ↦ by cases h with | step hs hp => exact ⟨_, hs, hp⟩, fun ⟨_, hs, hp⟩ ↦ .step hs hp⟩

@[simp]
theorem tightDartPath_one_iff (α : toLoopHom G H) {e₁ e₂ : V × V} :
    TightDartPath G H α e₁ e₂ 1 ↔ TightDartStep G H α e₁ e₂ := by simp [tightDartPath_succ_iff]

/-- Concatenation of `TightDartPath` walks adds their lengths. -/
theorem TightDartPath.trans {α : toLoopHom G H} {e₁ e₂ e₃ : V × V} {m n : ℕ}
    (h₁ : TightDartPath G H α e₁ e₂ m) (h₂ : TightDartPath G H α e₂ e₃ n) :
    TightDartPath G H α e₁ e₃ (m + n) := by
  induction h₁ with
  | refl _ => simpa using h₂
  | step hs _ ih => simpa [Nat.succ_add] using .step hs (ih h₂)

private lemma tightDartPath_of_walk_aux (α : toLoopHom G H) {a b : V} :
    ∀ (W : G.Walk a b), ¬W.Nil → (mapWalk α W).IsReduced →
      ∀ {e_end : V × V}, b = e_end.1 → G.Adj e_end.1 e_end.2 →
      (mapWalk α W).penultimate ≠ α e_end.2 →
      ∃ (x : V) (_ : G.Adj a x), W.snd = x ∧ TightDartPath G H α (a, x) e_end W.length
  | .nil, hW, _, _, _, _, _ => (by simp at hW : False).elim
  | .cons (v := x) hadj W', _, hred, e_end, hb, hadj_end, hseam => by
    cases W' with
    | nil =>
      exact ⟨b, hadj, rfl, (tightDartPath_one_iff α).mpr
        ((tightDartStep_iff).mpr ⟨hadj, hadj_end, hb, by simpa [mapWalk_cons] using hseam⟩)⟩
    | @cons _ y _ hadj' W'' =>
      rw [mapWalk_cons, mapWalk_cons, LoopGraph.Walk.isReduced_cons_cons_iff] at hred
      have hred' : (mapWalk α (.cons hadj' W'')).IsReduced := by simpa [mapWalk_cons] using hred.2
      obtain ⟨y', _, hy', hpath⟩ := tightDartPath_of_walk_aux α (.cons hadj' W'') (by simp)
        hred' hb hadj_end (by simpa [mapWalk_cons] using hseam)
      simp only [SimpleGraph.Walk.snd_cons] at hy'; subst hy'
      exact ⟨x, hadj, rfl, .step ((tightDartStep_iff).mpr ⟨hadj, hadj', rfl, hred.1⟩) hpath⟩

private lemma walk_cons_of_length_succ {a b : V} {n : ℕ} :
    ∀ (W : G.Walk a b), W.length = n + 1 →
      ∃ (y : V) (hadj : G.Adj a y) (W' : G.Walk y b), W = .cons hadj W'
  | .nil, h => by simp at h
  | .cons hadj W', _ => ⟨_, hadj, W', rfl⟩

private lemma walk_of_tightDartPath_aux (α : toLoopHom G H) :
    ∀ (n : ℕ) {e₁ e₂ : V × V}, TightDartPath G H α e₁ e₂ (n + 1) →
      ∃ W : G.Walk e₁.1 e₂.1, W.length = n + 1 ∧ (mapWalk α W).IsReduced ∧
        (mapWalk α W).snd = α e₁.2 ∧ (mapWalk α W).penultimate ≠ α e₂.2
  | 0, e₁, e₂, h => by
    rw [tightDartPath_one_iff, tightDartStep_iff] at h
    rcases h with ⟨h1, _, heq, hne⟩
    refine ⟨.cons (heq ▸ h1) .nil, rfl, ?_, by simp [mapWalk_cons, heq], by simpa using hne⟩
    rw [mapWalk_cons, mapWalk_nil]; exact Walk.isReduced_cons_nil _
  | n + 1, e₁, e₂, h => by
    rw [tightDartPath_succ_iff] at h
    obtain ⟨e', hstep, hrest⟩ := h
    rw [tightDartStep_iff] at hstep
    rcases hstep with ⟨h1, _, heq, hne⟩
    obtain ⟨W', hlen', hred', hsnd', hpen'⟩ := walk_of_tightDartPath_aux α n hrest
    obtain ⟨y, hadj', W'', rfl⟩ := walk_cons_of_length_succ W' hlen'
    refine ⟨.cons (heq ▸ h1) (.cons hadj' W''), by simpa using congrArg Nat.succ hlen', ?_,
      by simp [mapWalk_cons, heq], by simpa [mapWalk_cons] using hpen'⟩
    rw [mapWalk_cons, mapWalk_cons, LoopGraph.Walk.isReduced_cons_cons_iff]
    simp only [mapWalk_cons, LoopGraph.Walk.snd_cons] at hsnd' hred' ⊢
    exact ⟨hsnd'.symm ▸ hne, hred'⟩

/-- **Dart digraph cycle characterization**: `G` admits an `α`-tight closed walk iff the
`TightDartStep G H α` digraph on `V × V` contains a directed cycle of length `≥ 1`. -/
theorem exists_isTightClosedWalk_iff_exists_tightDart_cycle (α : toLoopHom G H) :
    (∃ (u : V) (C : G.Walk u u), IsTightClosedWalk G H α u C) ↔
      ∃ (e : V × V) (k : ℕ), 1 ≤ k ∧ TightDartPath G H α e e k := by
  constructor
  · rintro ⟨u, C, hC⟩
    rw [isTightClosedWalk_iff] at hC
    cases C with
    | nil => exact (by simp at hC : False).elim
    | @cons _ x _ hadj C' =>
      have hcr := (LoopGraph.Walk.isCyclicallyReduced_iff_nil_or_two_le _).mp hC.2
      rcases hcr.2 with hnil | ⟨_, hne⟩
      · simp [mapWalk_cons] at hnil
      · obtain ⟨x', _, hx', hpath⟩ := tightDartPath_of_walk_aux α (.cons hadj C') (by simp)
          hcr.1 (e_end := (u, x)) rfl hadj (by simpa [mapWalk_cons] using hne.symm)
        simp only [SimpleGraph.Walk.snd_cons] at hx'; subst hx'
        exact ⟨(u, x), (SimpleGraph.Walk.cons hadj C').length, by simp, hpath⟩
  · rintro ⟨e, k, hk, hpath⟩
    cases k with
    | zero => simp at hk
    | succ n =>
      obtain ⟨W, hlen, hred, hsnd, hpen⟩ := walk_of_tightDartPath_aux α n hpath
      refine ⟨e.1, W, ?_⟩
      rw [isTightClosedWalk_iff, LoopGraph.Walk.isCyclicallyReduced_iff_nil_or_two_le]
      refine ⟨by cases W <;> simp at hlen ⊢, hred, Or.inr ⟨?_, hsnd ▸ hpen.symm⟩⟩
      cases W with
      | nil => simp at hlen
      | @cons _ y _ hadj W' =>
        cases W' with
        | nil => exact (G.ne_of_adj hadj rfl).elim
        | cons _ _ => simp [length_mapWalk]

private lemma tightDartPath_exists_seq {α : toLoopHom G H} :
    ∀ {k : ℕ} {e₁ e₂ : V × V}, TightDartPath G H α e₁ e₂ k →
      ∃ f : ℕ → V × V, f 0 = e₁ ∧ f k = e₂ ∧
        ∀ i : ℕ, i < k → TightDartStep G H α (f i) (f (i + 1))
  | 0, e₁, e₂, h => by rw [tightDartPath_zero_iff] at h; subst h
                       exact ⟨fun _ ↦ e₁, rfl, rfl, fun _ hi ↦ by cases hi⟩
  | k + 1, e₁, e₂, h => by
    rw [tightDartPath_succ_iff] at h; obtain ⟨e', hs, hrest⟩ := h
    obtain ⟨f, hf0, hfk, hfstep⟩ := tightDartPath_exists_seq hrest
    refine ⟨fun i ↦ match i with | 0 => e₁ | i + 1 => f i, rfl, hfk, fun i hi ↦ ?_⟩
    cases i with
    | zero => simpa [hf0] using hs
    | succ i' => exact hfstep i' (Nat.lt_of_succ_lt_succ hi)

private lemma tightDartPath_of_seq {α : toLoopHom G H} (f : ℕ → V × V) :
    ∀ (d a : ℕ), (∀ i : ℕ, i < d → TightDartStep G H α (f (a + i)) (f (a + i + 1))) →
      TightDartPath G H α (f a) (f (a + d)) d
  | 0, a, _ => by simp
  | d + 1, a, hf => by
    have hstep : TightDartStep G H α (f a) (f (a + 1)) := by simpa using hf 0 (Nat.succ_pos d)
    have hrest : TightDartPath G H α (f (a + 1)) (f (a + 1 + d)) d :=
      tightDartPath_of_seq f d (a + 1) fun i hi ↦ by
        have h := hf (i + 1) (Nat.succ_lt_succ hi)
        rwa [show a + (i + 1) = a + 1 + i from by omega] at h
    have hgoal := TightDartPath.step hstep hrest
    rwa [show a + 1 + d = a + (d + 1) from by omega] at hgoal

private lemma exists_bounded_tightDartPath {α : toLoopHom G H} [Fintype V] :
    ∀ (k : ℕ) (e : V × V), 1 ≤ k → TightDartPath G H α e e k →
      ∃ (e' : V × V) (k' : ℕ),
        1 ≤ k' ∧ k' ≤ Fintype.card V * Fintype.card V ∧ TightDartPath G H α e' e' k' := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro e hk hpath
    by_cases hle : k ≤ Fintype.card V * Fintype.card V
    · exact ⟨e, k, hk, hle, hpath⟩
    · push Not at hle
      obtain ⟨f, _, _, hfstep⟩ := tightDartPath_exists_seq hpath
      have hcard : Fintype.card (V × V) < Fintype.card (Fin k) := by
        simpa [Fintype.card_prod, Fintype.card_fin] using hle
      obtain ⟨i, j, hij, hfeq⟩ :=
        Fintype.exists_ne_map_eq_of_card_lt (fun m : Fin k ↦ f m.1) hcard
      have hcut : ∀ (a b : Fin k), a.1 < b.1 → f a.1 = f b.1 →
          ∃ (e' : V × V) (k' : ℕ), 1 ≤ k' ∧ k' ≤ Fintype.card V * Fintype.card V ∧
            TightDartPath G H α e' e' k' := fun a b hab hfab ↦ by
        have hsub : TightDartPath G H α (f a.1) (f (a.1 + (b.1 - a.1))) (b.1 - a.1) :=
          tightDartPath_of_seq f (b.1 - a.1) a.1 fun m hm ↦ by
            have hlt_k : a.1 + m < k := by have := b.2; omega
            simpa [Nat.add_assoc] using hfstep (a.1 + m) hlt_k
        rw [show f (a.1 + (b.1 - a.1)) = f a.1 from by
          rw [Nat.add_sub_cancel' (Nat.le_of_lt hab)]; exact hfab.symm] at hsub
        exact ih (b.1 - a.1) (by have := b.2; omega) (f a.1) (by omega) hsub
      rcases lt_or_gt_of_ne (fun h ↦ hij (Fin.ext h)) with hlt | hlt
      · exact hcut i j hlt hfeq
      · exact hcut j i hlt hfeq.symm

/-- **Bounded dart-digraph characterization**: on a finite vertex type `V`, `G` admits an
`α`-tight closed walk iff the `TightDartStep G H α` digraph contains a directed cycle of length
between `1` and `(Fintype.card V)^2`. -/
theorem exists_isTightClosedWalk_iff_bounded [Fintype V] (α : toLoopHom G H) :
    (∃ (u : V) (C : G.Walk u u), IsTightClosedWalk G H α u C) ↔
      ∃ (e : V × V) (k : ℕ),
        1 ≤ k ∧ k ≤ Fintype.card V * Fintype.card V ∧ TightDartPath G H α e e k := by
  rw [exists_isTightClosedWalk_iff_exists_tightDart_cycle]
  exact ⟨fun ⟨e, k, hk, hpath⟩ ↦ exists_bounded_tightDartPath k e hk hpath,
    fun ⟨e, k, hk, _, hpath⟩ ↦ ⟨e, k, hk, hpath⟩⟩

end DartDigraph

end Papers.arxiv_1408_2812

end
