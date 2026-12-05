module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petros A. Petrosyan and Nerses A. Khachatryan,
   "Interval Total Colorings of Complete Multipartite Graphs and Hypercubes", arXiv:1408.2317 (v1),
   https://arxiv.org/abs/1408.2317. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.TotalColoring

/-!
# Definitions and General Bridges for Interval Edge and Total Colorings

This module develops interval edge colorings, interval total colorings, minimum and maximum spans,
and general structural bridges for `arXiv:1408.2317v1` over `SimpleGraph` and
`SimpleGraph.totalGraph`.

In `arXiv:1408.2317v1`, an interval $t$-coloring of a finite simple graph $G$ is a proper edge
coloring using every color in $\{1, \ldots, t\}$ whose edge-color spectrum $S(v, \alpha)$ at every
vertex $v$ is an integer interval, with minimum and maximum spans $w(G)$ and $W(G)$. An interval
total $t$-coloring is a proper total coloring using every color in $\{1, \ldots, t\}$ whose closed
star spectrum $S[v, \alpha] = S(v, \alpha) \cup \{\alpha(v)\}$ at every vertex $v$ is an integer
interval, with minimum and maximum spans $w_\tau(G)$ and $W_\tau(G)$. Shifting colors by $-1$
identifies $\{1, \ldots, t\}$ canonically with `Fin t`.

## Main declarations

- `Papers.«arxiv-1408.2317».IsNatInterval`: predicate that a finite set of natural numbers is a
  contiguous integer interval `Finset.Icc a b` (or empty).
- `Papers.«arxiv-1408.2317».edgeSpectrum`, `Papers.«arxiv-1408.2317».IsIntervalEdgeColoring`,
  `Papers.«arxiv-1408.2317».HasIntervalEdgeColoring`,
  `Papers.«arxiv-1408.2317».IsIntervalEdgeColorable`,
  `Papers.«arxiv-1408.2317».minIntervalEdgeSpan`, `Papers.«arxiv-1408.2317».maxIntervalEdgeSpan`:
  interval edge $t$-colorings and minimum/maximum spans $w(G)$, $W(G)$.
- `Papers.«arxiv-1408.2317».closedStarSpectrum`,
  `Papers.«arxiv-1408.2317».IsIntervalTotalColoring`,
  `Papers.«arxiv-1408.2317».HasIntervalTotalColoring`,
  `Papers.«arxiv-1408.2317».IsIntervalTotalColorable`,
  `Papers.«arxiv-1408.2317».minIntervalTotalSpan`,
  `Papers.«arxiv-1408.2317».maxIntervalTotalSpan`:
  interval total $t$-colorings and minimum/maximum spans $w_\tau(G)$, $W_\tau(G)$.
- `Papers.«arxiv-1408.2317».chromaticNumber_totalGraph_le_minIntervalTotalSpan`,
  `Papers.«arxiv-1408.2317».minIntervalTotalSpan_le_maxIntervalTotalSpan`,
  `Papers.«arxiv-1408.2317».maxIntervalTotalSpan_le_card_add_card_edgeFinset`,
  `Papers.«arxiv-1408.2317».intervalTotalSpan_bounds`: the general chain of inequalities
  $\chi''(G) \le w_\tau(G) \le W_\tau(G) \le |V(G)| + |E(G)|$ for every interval total colorable
  graph $G \in \mathcal{T}$.
- `Papers.«arxiv-1408.2317».hasIntervalTotalColoring_of_isRegularOfDegree_of_colorable`,
  `Papers.«arxiv-1408.2317».minIntervalTotalSpan_eq_of_isRegularOfDegree`: every proper
  $(d + 1)$-total-coloring of a nonempty $d$-regular finite graph is an interval total
  $(d + 1)$-coloring, giving $G \in \mathcal{T}$ and $w_\tau(G) = \chi''(G) = d + 1$ whenever
  $\chi''(G) = d + 1$.

## Source correspondence

- `main.tex` (lines 93–190, 699–703): definitions of
  $S(v, \alpha)$, $S[v, \alpha]$, $\mathcal{N}$, $w(G)$, $W(G)$, $\mathcal{T}$, $w_\tau(G)$,
  $W_\tau(G)$, general span inequalities, and regular-graph minimum-span equality.
-/

@[expose] public section

namespace Papers.arxiv_1408_2317

open Finset SimpleGraph

/-! ### Contiguous natural-number intervals -/

section NatInterval

/-- A finite set `S : Finset ℕ` is a contiguous natural-number interval if for all `a, b ∈ S` and
every `x` with `a ≤ x ≤ b`, we also have `x ∈ S`. -/
def IsNatInterval (S : Finset ℕ) : Prop :=
  ∀ ⦃a b x : ℕ⦄, a ∈ S → b ∈ S → a ≤ x → x ≤ b → x ∈ S

/-- Definitional expansion of `Papers.«arxiv-1408.2317».IsNatInterval`. -/
lemma isNatInterval_def (S : Finset ℕ) :
    IsNatInterval S ↔ ∀ ⦃a b x : ℕ⦄, a ∈ S → b ∈ S → a ≤ x → x ≤ b → x ∈ S :=
  Iff.rfl

/-- The empty finset is vacuously a natural-number interval. -/
@[simp]
theorem isNatInterval_empty : IsNatInterval ∅ := by
  intro _ _ _ ha
  exact False.elim (notMem_empty _ ha)

/-- Every closed interval `Finset.Icc a b` is a natural-number interval. -/
@[simp]
theorem isNatInterval_Icc (a b : ℕ) : IsNatInterval (Icc a b) := by
  intro u v x hu hv hux hxv
  rw [mem_Icc] at hu hv ⊢
  exact ⟨le_trans hu.1 hux, le_trans hxv hv.2⟩

/-- A nonempty `S : Finset ℕ` is a natural-number interval if and only if
`S = Icc (S.min' hS) (S.max' hS)`. -/
theorem isNatInterval_iff_eq_Icc {S : Finset ℕ} (hS : S.Nonempty) :
    IsNatInterval S ↔ S = Icc (S.min' hS) (S.max' hS) := by
  constructor
  · intro h
    ext x
    rw [mem_Icc]
    exact ⟨fun hx ↦ ⟨S.min'_le x hx, S.le_max' x hx⟩,
      fun ⟨hlo, hhi⟩ ↦ h (S.min'_mem hS) (S.max'_mem hS) hlo hhi⟩
  · intro h
    rw [h]
    exact isNatInterval_Icc _ _

/-- A nonempty `S : Finset ℕ` is a natural-number interval if and only if
`S.max' hS - S.min' hS + 1 = #S`. -/
theorem isNatInterval_iff_max_sub_min_add_one_eq_card {S : Finset ℕ} (hS : S.Nonempty) :
    IsNatInterval S ↔ S.max' hS - S.min' hS + 1 = #S := by
  have hle : S.min' hS ≤ S.max' hS := S.min'_le _ (S.max'_mem hS)
  have hsub : S ⊆ Icc (S.min' hS) (S.max' hS) := fun x hx ↦
    mem_Icc.mpr ⟨S.min'_le x hx, S.le_max' x hx⟩
  have hcard_Icc : #(Icc (S.min' hS) (S.max' hS)) = S.max' hS - S.min' hS + 1 := by
    rw [Nat.card_Icc]
    omega
  rw [isNatInterval_iff_eq_Icc hS, ← hcard_Icc]
  exact ⟨fun h ↦ by rw [← h], fun h ↦ eq_of_subset_of_card_le hsub h.le⟩

/-- A `Finset ℕ` of positive cardinality `k` contained in `Icc a (a + k - 1)` equals
`Icc a (a + k - 1)`. -/
theorem eq_Icc_of_subset_of_card_eq {S : Finset ℕ} {a k : ℕ} (hk : 0 < k)
    (hsub : S ⊆ Icc a (a + k - 1)) (hcard : #S = k) :
    S = Icc a (a + k - 1) := by
  apply eq_of_subset_of_card_le hsub
  rw [Nat.card_Icc, hcard]
  omega

/-- A `Finset ℕ` of positive cardinality `k` whose elements all lie in `[a, a + k - 1]` is a
natural-number interval. -/
theorem isNatInterval_of_subset_Icc_of_card_eq {S : Finset ℕ} {a k : ℕ} (hk : 0 < k)
    (hsub : S ⊆ Icc a (a + k - 1)) (hcard : #S = k) :
    IsNatInterval S := by
  rw [eq_Icc_of_subset_of_card_eq hk hsub hcard]
  exact isNatInterval_Icc _ _

end NatInterval

/-! ### Edge spectra and interval edge colorings -/

section IntervalEdgeColoring

variable {V W : Type*}

/-- The open edge-color spectrum $S(v, c) \subseteq \mathbb{N}$ of a vertex `v` under an edge
labeling `c : G.EdgeLabeling (Fin t)` on a finite vertex type, consisting of `(c e).val` over all
edges incident to `v`. -/
noncomputable def edgeSpectrum [Finite V] (G : SimpleGraph V) {t : ℕ}
    (c : G.EdgeLabeling (Fin t)) (v : V) : Finset ℕ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  exact (G.neighborFinset v).attach.image fun w ↦
    (c ⟨s(v, w.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset v w.1).mp w.2)⟩).val

/-- Definitional expansion of `Papers.«arxiv-1408.2317».edgeSpectrum`. -/
lemma edgeSpectrum_def [Finite V] (G : SimpleGraph V) {t : ℕ}
    (c : G.EdgeLabeling (Fin t)) (v : V) :
    edgeSpectrum G c v = by
      classical
      let _ : Fintype V := Fintype.ofFinite V
      exact (G.neighborFinset v).attach.image fun w ↦
        (c ⟨s(v, w.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset v w.1).mp w.2)⟩).val :=
  rfl

/-- Membership in `Papers.«arxiv-1408.2317».edgeSpectrum` holds iff some edge incident to `v`
receives color value `k`. -/
@[simp]
theorem mem_edgeSpectrum [Finite V] {G : SimpleGraph V} {t : ℕ}
    {c : G.EdgeLabeling (Fin t)} {v : V} {k : ℕ} :
    k ∈ edgeSpectrum G c v ↔
      ∃ (w : V) (h : G.Adj v w), (c ⟨s(v, w), G.mem_edgeSet.mpr h⟩).val = k := by
  classical
  unfold edgeSpectrum
  let _ : Fintype V := Fintype.ofFinite V
  simp only [mem_image, mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, (G.mem_neighborFinset v w).mp hw, rfl⟩
  · rintro ⟨w, hadj, rfl⟩
    exact ⟨w, (G.mem_neighborFinset v w).mpr hadj, rfl⟩

/-- Under a proper edge coloring, `edgeSpectrum G c v` has cardinality `G.degree v`. -/
theorem card_edgeSpectrum_of_isProperEdgeColoring [Finite V] {G : SimpleGraph V} {t : ℕ}
    {c : G.EdgeLabeling (Fin t)} (hc : G.IsProperEdgeColoring c) (v : V)
    [Fintype (G.neighborSet v)] :
    #(edgeSpectrum G c v) = G.degree v := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hmap : edgeSpectrum G c v = (G.neighborFinset v).attach.image
      (fun w ↦ (c ⟨s(v, w.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset v w.1).mp w.2)⟩).val) := by
    ext k
    simp [mem_edgeSpectrum]
  rw [hmap, card_image_of_injective, card_attach, card_neighborFinset_eq_degree]
  intro w₁ w₂ hcol
  ext
  exact (isProperEdgeColoring_iff_forall_adj.mp hc) v w₁.1 w₂.1
    ((G.mem_neighborFinset v w₁.1).mp w₁.2) ((G.mem_neighborFinset v w₂.1).mp w₂.2) (Fin.ext hcol)

/-- An edge labeling `c : G.EdgeLabeling (Fin t)` is an *interval edge $t$-coloring* of `G` if
`0 < t`, `c` is a proper edge coloring, every color in `Fin t` is used on at least one edge, and at
every vertex `v` the incident edge colors `edgeSpectrum G c v` form a contiguous interval of
integers. -/
structure IsIntervalEdgeColoring [Finite V] (G : SimpleGraph V) {t : ℕ}
    (c : G.EdgeLabeling (Fin t)) : Prop where
  /-- The number of colors `t` is positive. -/
  pos : 0 < t
  /-- Incident distinct edges receive distinct colors. -/
  proper : G.IsProperEdgeColoring c
  /-- Every color in `Fin t` appears on some edge of `G`. -/
  surjective : Function.Surjective c
  /-- At every vertex `v`, the set of incident edge colors is an integer interval. -/
  interval : ∀ v : V, IsNatInterval (edgeSpectrum G c v)

/-- Characterization of `Papers.«arxiv-1408.2317».IsIntervalEdgeColoring`. -/
lemma isIntervalEdgeColoring_iff [Finite V] {G : SimpleGraph V} {t : ℕ}
    {c : G.EdgeLabeling (Fin t)} :
    IsIntervalEdgeColoring G c ↔
      0 < t ∧ G.IsProperEdgeColoring c ∧ Function.Surjective c ∧
        ∀ v : V, IsNatInterval (edgeSpectrum G c v) :=
  ⟨fun h ↦ ⟨h.pos, h.proper, h.surjective, h.interval⟩,
    fun ⟨hp, hpr, hs, hi⟩ ↦ ⟨hp, hpr, hs, hi⟩⟩

/-- `G` admits an interval edge `t`-coloring (`HasIntervalEdgeColoring G t`). -/
def HasIntervalEdgeColoring [Finite V] (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ c : G.EdgeLabeling (Fin t), IsIntervalEdgeColoring G c

/-- Definitional expansion of `Papers.«arxiv-1408.2317».HasIntervalEdgeColoring`. -/
lemma hasIntervalEdgeColoring_def [Finite V] (G : SimpleGraph V) (t : ℕ) :
    HasIntervalEdgeColoring G t ↔ ∃ c : G.EdgeLabeling (Fin t), IsIntervalEdgeColoring G c :=
  Iff.rfl

/-- `G` is interval edge colorable ($G \in \mathcal{N}$) if it admits an interval edge $t$-coloring
for some $t$. -/
def IsIntervalEdgeColorable [Finite V] (G : SimpleGraph V) : Prop :=
  ∃ t : ℕ, HasIntervalEdgeColoring G t

/-- Definitional expansion of `Papers.«arxiv-1408.2317».IsIntervalEdgeColorable`. -/
lemma isIntervalEdgeColorable_def [Finite V] (G : SimpleGraph V) :
    IsIntervalEdgeColorable G ↔ ∃ t : ℕ, HasIntervalEdgeColoring G t :=
  Iff.rfl

/-- Every interval edge `t`-coloring witnesses `0 < t`. -/
theorem HasIntervalEdgeColoring.pos [Finite V] {G : SimpleGraph V} {t : ℕ}
    (h : HasIntervalEdgeColoring G t) : 0 < t :=
  let ⟨_, hc⟩ := h
  hc.pos

/-- Every interval edge `t`-coloring witnesses `IsIntervalEdgeColorable G`. -/
theorem HasIntervalEdgeColoring.isIntervalEdgeColorable [Finite V] {G : SimpleGraph V} {t : ℕ}
    (h : HasIntervalEdgeColoring G t) : IsIntervalEdgeColorable G :=
  ⟨t, h⟩

/-- On a finite graph, any interval edge `t`-coloring uses at most `#G.edgeFinset` colors. -/
theorem HasIntervalEdgeColoring.le_card_edgeFinset [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {t : ℕ} (h : HasIntervalEdgeColoring G t) :
    t ≤ #G.edgeFinset := by
  classical
  obtain ⟨c, hc⟩ := h
  have hcard := Fintype.card_le_of_surjective c hc.surjective
  simpa [Fintype.card_fin, G.card_edgeSet] using hcard

/-- Transport `IsIntervalEdgeColoring` along a graph isomorphism `f : G' ≃g G`. -/
theorem IsIntervalEdgeColoring.pullback_iso [Finite V] [Finite W] {G : SimpleGraph V}
    {G' : SimpleGraph W} (f : G' ≃g G) {t : ℕ} {c : G.EdgeLabeling (Fin t)}
    (hc : IsIntervalEdgeColoring G c) :
    IsIntervalEdgeColoring G' (c.pullback f.toHom) where
  pos := hc.pos
  proper := hc.proper.pullback_of_injective f.toHom f.injective
  surjective k := by
    obtain ⟨e, rfl⟩ := hc.surjective k
    refine ⟨f.lineGraph.symm e, ?_⟩
    apply congrArg c
    ext1
    change (f.lineGraph.symm e).1.map f = e.1
    exact congrArg Subtype.val (f.lineGraph.apply_symm_apply e)
  interval v' := by
    have heq : edgeSpectrum G' (c.pullback f.toHom) v' = edgeSpectrum G c (f v') := by
      ext k
      simp only [mem_edgeSpectrum]
      constructor
      · rintro ⟨w', hadj, rfl⟩
        exact ⟨f w', f.map_rel_iff.mpr hadj, rfl⟩
      · rintro ⟨w, hadj, rfl⟩
        refine ⟨f.symm w, f.map_rel_iff.mp (by simpa using hadj), ?_⟩
        apply congrArg Fin.val (congrArg c _)
        ext1
        simp
    rw [heq]
    exact hc.interval (f v')

/-- Isomorphic graphs admit interval edge `t`-colorings for the exact same spans `t`. -/
theorem hasIntervalEdgeColoring_iff_of_iso [Finite V] [Finite W] {G : SimpleGraph V}
    {G' : SimpleGraph W} (f : G ≃g G') {t : ℕ} :
    HasIntervalEdgeColoring G t ↔ HasIntervalEdgeColoring G' t :=
  ⟨fun ⟨_, hc⟩ ↦ ⟨_, hc.pullback_iso f.symm⟩, fun ⟨_, hc⟩ ↦ ⟨_, hc.pullback_iso f⟩⟩

/-- The minimum span $w(G)$ of an interval edge colorable graph $G$. -/
noncomputable def minIntervalEdgeSpan [Finite V] (G : SimpleGraph V) : ℕ :=
  sInf {t : ℕ | HasIntervalEdgeColoring G t}

/-- Definitional expansion of `Papers.«arxiv-1408.2317».minIntervalEdgeSpan`. -/
lemma minIntervalEdgeSpan_def [Finite V] (G : SimpleGraph V) :
    minIntervalEdgeSpan G = sInf {t : ℕ | HasIntervalEdgeColoring G t} :=
  rfl

/-- The maximum span $W(G)$ of an interval edge colorable graph $G$. -/
noncomputable def maxIntervalEdgeSpan [Finite V] (G : SimpleGraph V) : ℕ :=
  sSup {t : ℕ | HasIntervalEdgeColoring G t}

/-- Definitional expansion of `Papers.«arxiv-1408.2317».maxIntervalEdgeSpan`. -/
lemma maxIntervalEdgeSpan_def [Finite V] (G : SimpleGraph V) :
    maxIntervalEdgeSpan G = sSup {t : ℕ | HasIntervalEdgeColoring G t} :=
  rfl

/-- The minimum edge span $w(G)$ is at most every valid interval edge span `t`. -/
theorem minIntervalEdgeSpan_le [Finite V] {G : SimpleGraph V} {t : ℕ}
    (h : HasIntervalEdgeColoring G t) :
    minIntervalEdgeSpan G ≤ t :=
  Nat.sInf_le h

/-- If $G \in \mathcal{N}$, then $G$ admits an interval edge $w(G)$-coloring. -/
theorem hasIntervalEdgeColoring_minIntervalEdgeSpan [Finite V] {G : SimpleGraph V}
    (hG : IsIntervalEdgeColorable G) :
    HasIntervalEdgeColoring G (minIntervalEdgeSpan G) := by
  have hne : {t : ℕ | HasIntervalEdgeColoring G t}.Nonempty := hG
  exact Nat.sInf_mem hne

/-- On a finite graph, `{t | HasIntervalEdgeColoring G t}` is bounded above. -/
theorem bddAbove_hasIntervalEdgeColoring [Finite V] (G : SimpleGraph V) :
    BddAbove {t : ℕ | HasIntervalEdgeColoring G t} := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  exact ⟨#G.edgeFinset, fun _ ht ↦ ht.le_card_edgeFinset⟩

/-- On a finite graph, every valid interval edge span `t` is at most $W(G)$. -/
theorem le_maxIntervalEdgeSpan [Finite V] {G : SimpleGraph V} {t : ℕ}
    (h : HasIntervalEdgeColoring G t) :
    t ≤ maxIntervalEdgeSpan G :=
  le_csSup (bddAbove_hasIntervalEdgeColoring G) h

/-- On a finite graph $G \in \mathcal{N}$, $G$ admits an interval edge $W(G)$-coloring. -/
theorem hasIntervalEdgeColoring_maxIntervalEdgeSpan [Finite V] {G : SimpleGraph V}
    (hG : IsIntervalEdgeColorable G) :
    HasIntervalEdgeColoring G (maxIntervalEdgeSpan G) := by
  have hne : {t : ℕ | HasIntervalEdgeColoring G t}.Nonempty := hG
  exact Nat.sSup_mem hne (bddAbove_hasIntervalEdgeColoring G)

end IntervalEdgeColoring

/-! ### Closed star spectra and interval total colorings -/

section IntervalTotalColoringDefs

variable {V W : Type*}

/-- The closed star color spectrum $S[v, C] = S(v, C) \cup \{C(v)\} \subseteq \mathbb{N}$ of a
vertex `v` under a total coloring `C : G.totalGraph.Coloring (Fin t)` on a finite vertex type. -/
noncomputable def closedStarSpectrum [Finite V] (G : SimpleGraph V) {t : ℕ}
    (C : G.totalGraph.Coloring (Fin t)) (v : V) : Finset ℕ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  exact insert (C (Sum.inl v)).val
    ((G.neighborFinset v).attach.image fun w ↦
      (C (Sum.inr ⟨s(v, w.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset v w.1).mp w.2)⟩)).val)

/-- Definitional expansion of `Papers.«arxiv-1408.2317».closedStarSpectrum`. -/
lemma closedStarSpectrum_def [Finite V] (G : SimpleGraph V) {t : ℕ}
    (C : G.totalGraph.Coloring (Fin t)) (v : V) :
    closedStarSpectrum G C v = by
      classical
      let _ : Fintype V := Fintype.ofFinite V
      exact insert (C (Sum.inl v)).val
        ((G.neighborFinset v).attach.image fun w ↦
          (C (Sum.inr ⟨s(v, w.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset v w.1).mp w.2)⟩)).val) :=
  rfl

/-- Membership in `Papers.«arxiv-1408.2317».closedStarSpectrum` holds iff `k` is the color of
`v` or the color of an edge incident to `v`. -/
@[simp]
theorem mem_closedStarSpectrum [Finite V] {G : SimpleGraph V} {t : ℕ}
    {C : G.totalGraph.Coloring (Fin t)} {v : V} {k : ℕ} :
    k ∈ closedStarSpectrum G C v ↔
      (C (Sum.inl v)).val = k ∨
        ∃ (w : V) (h : G.Adj v w), (C (Sum.inr ⟨s(v, w), G.mem_edgeSet.mpr h⟩)).val = k := by
  classical
  unfold closedStarSpectrum
  let _ : Fintype V := Fintype.ofFinite V
  simp only [mem_insert, mem_image, mem_attach, true_and, Subtype.exists]
  refine or_congr ⟨Eq.symm, Eq.symm⟩ ⟨?_, ?_⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, (G.mem_neighborFinset v w).mp hw, rfl⟩
  · rintro ⟨w, hadj, rfl⟩
    exact ⟨w, (G.mem_neighborFinset v w).mpr hadj, rfl⟩

/-- Under any proper total coloring `C` of `G.totalGraph`, `closedStarSpectrum G C v` has
cardinality `G.degree v + 1`. -/
theorem card_closedStarSpectrum [Finite V] (G : SimpleGraph V) {t : ℕ}
    (C : G.totalGraph.Coloring (Fin t)) (v : V) [Fintype (G.neighborSet v)] :
    #(closedStarSpectrum G C v) = G.degree v + 1 := by
  classical
  let f : Option (G.neighborFinset v) → ℕ := fun
    | none => (C (Sum.inl v)).val
    | some w =>
      (C (Sum.inr ⟨s(v, w.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset v w.1).mp w.2)⟩)).val
  have heq : closedStarSpectrum G C v = univ.image f := by
    ext k
    simp only [mem_closedStarSpectrum, mem_image, mem_univ, true_and, Option.exists,
      Subtype.exists, mem_neighborFinset, f]
  have hinj : Function.Injective f := by
    rintro (_ | ⟨w₁, hw₁⟩) (_ | ⟨w₂, hw₂⟩) hcol
    · rfl
    · exfalso
      have h₂ := (G.mem_neighborFinset v w₂).mp hw₂
      have hadj : G.totalGraph.Adj (Sum.inl v) (Sum.inr ⟨s(v, w₂), h₂⟩) :=
        Sym2.mem_mk_left v w₂
      exact C.valid hadj (Fin.ext hcol)
    · exfalso
      have h₁ := (G.mem_neighborFinset v w₁).mp hw₁
      have hadj : G.totalGraph.Adj (Sum.inr ⟨s(v, w₁), h₁⟩) (Sum.inl v) :=
        Sym2.mem_mk_left v w₁
      exact C.valid hadj (Fin.ext hcol)
    · congr 1
      ext1
      by_contra hne
      have h₁ := (G.mem_neighborFinset v w₁).mp hw₁
      have h₂ := (G.mem_neighborFinset v w₂).mp hw₂
      have hedge : (⟨s(v, w₁), h₁⟩ : G.edgeSet) ≠ ⟨s(v, w₂), h₂⟩ := by
        intro he
        have hsym : s(v, w₁) = s(v, w₂) := congrArg Subtype.val he
        rcases Sym2.eq_iff.mp hsym with ⟨_, rfl⟩ | ⟨_, hvw⟩
        · exact hne rfl
        · exact G.loopless.irrefl v (hvw ▸ h₁)
      have hadj : G.totalGraph.Adj (Sum.inr ⟨s(v, w₁), h₁⟩) (Sum.inr ⟨s(v, w₂), h₂⟩) :=
        ⟨hedge, v, Sym2.mem_mk_left v w₁, Sym2.mem_mk_left v w₂⟩
      exact C.valid hadj (Fin.ext hcol)
  rw [heq, card_image_of_injective _ hinj, card_univ, Fintype.card_option, Fintype.card_coe,
    card_neighborFinset_eq_degree]

/-- Every closed star spectrum is nonempty (containing at least the vertex's own color). -/
theorem closedStarSpectrum_nonempty [Finite V] (G : SimpleGraph V) {t : ℕ}
    (C : G.totalGraph.Coloring (Fin t)) (v : V) :
    (closedStarSpectrum G C v).Nonempty :=
  ⟨(C (Sum.inl v)).val, mem_closedStarSpectrum.mpr (Or.inl rfl)⟩

/-- A proper total coloring `C : G.totalGraph.Coloring (Fin t)` is an *interval total $t$-coloring*
of `G` if `0 < t`, every color in `Fin t` is used on some vertex or edge of `G`, and at every vertex
`v` the closed star spectrum `closedStarSpectrum G C v` is a contiguous interval of integers. -/
structure IsIntervalTotalColoring [Finite V] (G : SimpleGraph V) {t : ℕ}
    (C : G.totalGraph.Coloring (Fin t)) : Prop where
  /-- The number of colors `t` is positive. -/
  pos : 0 < t
  /-- Every color in `Fin t` appears on at least one vertex or edge of `G`. -/
  surjective : Function.Surjective C
  /-- At every vertex `v`, the closed star spectrum is an integer interval. -/
  interval : ∀ v : V, IsNatInterval (closedStarSpectrum G C v)

/-- Characterization of `Papers.«arxiv-1408.2317».IsIntervalTotalColoring`. -/
lemma isIntervalTotalColoring_iff [Finite V] {G : SimpleGraph V} {t : ℕ}
    {C : G.totalGraph.Coloring (Fin t)} :
    IsIntervalTotalColoring G C ↔
      0 < t ∧ Function.Surjective C ∧ ∀ v : V, IsNatInterval (closedStarSpectrum G C v) :=
  ⟨fun h ↦ ⟨h.pos, h.surjective, h.interval⟩, fun ⟨hp, hs, hi⟩ ↦ ⟨hp, hs, hi⟩⟩

/-- Under an interval total coloring `C`, `closedStarSpectrum G C v` is the exact interval
`Icc a (a + G.degree v)` where `a = (closedStarSpectrum G C v).min' ...`. -/
theorem IsIntervalTotalColoring.closedStarSpectrum_eq_Icc [Finite V] {G : SimpleGraph V} {t : ℕ}
    {C : G.totalGraph.Coloring (Fin t)} (hC : IsIntervalTotalColoring G C) (v : V)
    [Fintype (G.neighborSet v)] :
    closedStarSpectrum G C v =
      Icc ((closedStarSpectrum G C v).min' (closedStarSpectrum_nonempty G C v))
        ((closedStarSpectrum G C v).min' (closedStarSpectrum_nonempty G C v) + G.degree v) := by
  set hne := closedStarSpectrum_nonempty G C v
  have hmax : (closedStarSpectrum G C v).max' hne =
      (closedStarSpectrum G C v).min' hne + G.degree v := by
    have hcard := card_closedStarSpectrum G C v
    have hspan := (isNatInterval_iff_max_sub_min_add_one_eq_card hne).mp (hC.interval v)
    have hle := (closedStarSpectrum G C v).min'_le _ ((closedStarSpectrum G C v).max'_mem hne)
    omega
  have heq := (isNatInterval_iff_eq_Icc hne).mp (hC.interval v)
  rw [hmax] at heq
  exact heq

/-- `G` admits an interval total `t`-coloring (`HasIntervalTotalColoring G t`). -/
def HasIntervalTotalColoring [Finite V] (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ C : G.totalGraph.Coloring (Fin t), IsIntervalTotalColoring G C

/-- Definitional expansion of `Papers.«arxiv-1408.2317».HasIntervalTotalColoring`. -/
lemma hasIntervalTotalColoring_def [Finite V] (G : SimpleGraph V) (t : ℕ) :
    HasIntervalTotalColoring G t ↔
      ∃ C : G.totalGraph.Coloring (Fin t), IsIntervalTotalColoring G C :=
  Iff.rfl

/-- `G` is interval total colorable ($G \in \mathcal{T}$) if it admits an interval total
$t$-coloring for some $t$. -/
def IsIntervalTotalColorable [Finite V] (G : SimpleGraph V) : Prop :=
  ∃ t : ℕ, HasIntervalTotalColoring G t

/-- Definitional expansion of `Papers.«arxiv-1408.2317».IsIntervalTotalColorable`. -/
lemma isIntervalTotalColorable_def [Finite V] (G : SimpleGraph V) :
    IsIntervalTotalColorable G ↔ ∃ t : ℕ, HasIntervalTotalColoring G t :=
  Iff.rfl

/-- Every interval total `t`-coloring witnesses `0 < t`. -/
theorem HasIntervalTotalColoring.pos [Finite V] {G : SimpleGraph V} {t : ℕ}
    (h : HasIntervalTotalColoring G t) : 0 < t :=
  let ⟨_, hC⟩ := h
  hC.pos

/-- Every interval total `t`-coloring is a proper `t`-coloring of `G.totalGraph`. -/
theorem HasIntervalTotalColoring.colorable_totalGraph [Finite V] {G : SimpleGraph V} {t : ℕ}
    (h : HasIntervalTotalColoring G t) : G.totalGraph.Colorable t :=
  let ⟨C, _⟩ := h
  ⟨C⟩

/-- Every interval total `t`-coloring witnesses `IsIntervalTotalColorable G`. -/
theorem HasIntervalTotalColoring.isIntervalTotalColorable [Finite V] {G : SimpleGraph V} {t : ℕ}
    (h : HasIntervalTotalColoring G t) : IsIntervalTotalColorable G :=
  ⟨t, h⟩

/-- Helper constructor building a proper `G.EdgeLabeling (Fin t)` from a symmetric vertex-pair
map `ec : V → V → ℕ`. -/
def mkEdgeLabelingSymm {G : SimpleGraph V} {t : ℕ} (ec : V → V → ℕ)
    (hec_symm : ∀ ⦃u v⦄, G.Adj u v → ec u v = ec v u)
    (hec_lt : ∀ ⦃u v⦄, G.Adj u v → ec u v < t) :
    G.EdgeLabeling (Fin t) :=
  EdgeLabeling.mk (fun u v huv ↦ ⟨ec u v, hec_lt huv⟩)
    (fun _ _ huv ↦ Fin.ext (hec_symm huv).symm)

/-- Definitional expansion of `Papers.«arxiv-1408.2317».mkEdgeLabelingSymm`. -/
lemma mkEdgeLabelingSymm_def {G : SimpleGraph V} {t : ℕ} (ec : V → V → ℕ)
    (hec_symm : ∀ ⦃u v⦄, G.Adj u v → ec u v = ec v u)
    (hec_lt : ∀ ⦃u v⦄, G.Adj u v → ec u v < t) :
    mkEdgeLabelingSymm ec hec_symm hec_lt =
      EdgeLabeling.mk (fun u v huv ↦ ⟨ec u v, hec_lt huv⟩)
        (fun _ _ huv ↦ Fin.ext (hec_symm huv).symm) :=
  rfl

@[simp]
theorem mkEdgeLabelingSymm_apply {G : SimpleGraph V} {t : ℕ} (ec : V → V → ℕ)
    (hec_symm : ∀ ⦃u v⦄, G.Adj u v → ec u v = ec v u)
    (hec_lt : ∀ ⦃u v⦄, G.Adj u v → ec u v < t)
    {u v : V} (he : s(u, v) ∈ G.edgeSet) :
    (mkEdgeLabelingSymm ec hec_symm hec_lt ⟨s(u, v), he⟩).val = ec u v := by
  have hadj : G.Adj u v := G.mem_edgeSet.mp he
  change ((EdgeLabeling.mk (fun x y hxy ↦ (⟨ec x y, hec_lt hxy⟩ : Fin t)) _).get u v hadj).val =
    ec u v
  rw [EdgeLabeling.get_mk]

/-- Helper constructor building a proper `G.totalGraph.Coloring (Fin t)` from a vertex coloring
`vc : V → ℕ` and a symmetric edge coloring `ec : V → V → ℕ`. -/
def mkTotalColoringSymm {G : SimpleGraph V} {t : ℕ} (vc : V → ℕ) (ec : V → V → ℕ)
    (hec_symm : ∀ ⦃u v⦄, G.Adj u v → ec u v = ec v u)
    (hvc_lt : ∀ v, vc v < t)
    (hec_lt : ∀ ⦃u v⦄, G.Adj u v → ec u v < t)
    (hvv : ∀ ⦃u v⦄, G.Adj u v → vc u ≠ vc v)
    (hve : ∀ ⦃u v⦄, G.Adj u v → vc u ≠ ec u v)
    (hee : ∀ ⦃v w₁ w₂⦄, G.Adj v w₁ → G.Adj v w₂ → w₁ ≠ w₂ → ec v w₁ ≠ ec v w₂) :
    G.totalGraph.Coloring (Fin t) :=
  let edgeVal := mkEdgeLabelingSymm ec hec_symm hec_lt
  Coloring.mk (fun
    | Sum.inl v => ⟨vc v, hvc_lt v⟩
    | Sum.inr e => edgeVal e) (by
    rintro (u | e₁) (v | e₂) hadj hcol
    · exact hvv hadj (congrArg Fin.val hcol)
    · rcases e₂ with ⟨e₂, he₂⟩
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hadj
      have hval : vc u = (edgeVal ⟨s(u, w), he₂⟩).val := congrArg Fin.val hcol
      rw [mkEdgeLabelingSymm_apply] at hval
      exact hve (G.mem_edgeSet.mp he₂) hval
    · rcases e₁ with ⟨e₁, he₁⟩
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hadj
      have hval : vc v = (edgeVal ⟨s(v, w), he₁⟩).val := (congrArg Fin.val hcol).symm
      rw [mkEdgeLabelingSymm_apply] at hval
      exact hve (G.mem_edgeSet.mp he₁) hval
    · obtain ⟨hne, x, hx₁, hx₂⟩ := hadj
      rcases e₁ with ⟨e₁, he₁⟩
      rcases e₂ with ⟨e₂, he₂⟩
      obtain ⟨w₁, rfl⟩ := Sym2.mem_iff_exists.mp hx₁
      obtain ⟨w₂, rfl⟩ := Sym2.mem_iff_exists.mp hx₂
      have hw : w₁ ≠ w₂ := fun h ↦ hne (Subtype.ext (by simp [h]))
      have hval : (edgeVal ⟨s(x, w₁), he₁⟩).val = (edgeVal ⟨s(x, w₂), he₂⟩).val :=
        congrArg Fin.val hcol
      rw [mkEdgeLabelingSymm_apply, mkEdgeLabelingSymm_apply] at hval
      exact hee (G.mem_edgeSet.mp he₁) (G.mem_edgeSet.mp he₂) hw hval)

/-- Definitional expansion of `Papers.«arxiv-1408.2317».mkTotalColoringSymm` on vertex and edge
arguments. -/
lemma mkTotalColoringSymm_def {G : SimpleGraph V} {t : ℕ} (vc : V → ℕ) (ec : V → V → ℕ)
    (hec_symm : ∀ ⦃u v⦄, G.Adj u v → ec u v = ec v u)
    (hvc_lt : ∀ v, vc v < t) (hec_lt : ∀ ⦃u v⦄, G.Adj u v → ec u v < t)
    (hvv : ∀ ⦃u v⦄, G.Adj u v → vc u ≠ vc v)
    (hve : ∀ ⦃u v⦄, G.Adj u v → vc u ≠ ec u v)
    (hee : ∀ ⦃v w₁ w₂⦄, G.Adj v w₁ → G.Adj v w₂ → w₁ ≠ w₂ → ec v w₁ ≠ ec v w₂) :
    (∀ v, mkTotalColoringSymm vc ec hec_symm hvc_lt hec_lt hvv hve hee (Sum.inl v) =
      ⟨vc v, hvc_lt v⟩) ∧
    (∀ e, mkTotalColoringSymm vc ec hec_symm hvc_lt hec_lt hvv hve hee (Sum.inr e) =
      mkEdgeLabelingSymm ec hec_symm hec_lt e) :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp]
theorem mkTotalColoringSymm_inl {G : SimpleGraph V} {t : ℕ} (vc : V → ℕ) (ec : V → V → ℕ)
    (hec_symm : ∀ ⦃u v⦄, G.Adj u v → ec u v = ec v u)
    (hvc_lt : ∀ v, vc v < t) (hec_lt : ∀ ⦃u v⦄, G.Adj u v → ec u v < t)
    (hvv : ∀ ⦃u v⦄, G.Adj u v → vc u ≠ vc v)
    (hve : ∀ ⦃u v⦄, G.Adj u v → vc u ≠ ec u v)
    (hee : ∀ ⦃v w₁ w₂⦄, G.Adj v w₁ → G.Adj v w₂ → w₁ ≠ w₂ → ec v w₁ ≠ ec v w₂)
    (v : V) :
    (mkTotalColoringSymm vc ec hec_symm hvc_lt hec_lt hvv hve hee (Sum.inl v)).val = vc v :=
  rfl

@[simp]
theorem mkTotalColoringSymm_inr {G : SimpleGraph V} {t : ℕ} (vc : V → ℕ) (ec : V → V → ℕ)
    (hec_symm : ∀ ⦃u v⦄, G.Adj u v → ec u v = ec v u)
    (hvc_lt : ∀ v, vc v < t) (hec_lt : ∀ ⦃u v⦄, G.Adj u v → ec u v < t)
    (hvv : ∀ ⦃u v⦄, G.Adj u v → vc u ≠ vc v)
    (hve : ∀ ⦃u v⦄, G.Adj u v → vc u ≠ ec u v)
    (hee : ∀ ⦃v w₁ w₂⦄, G.Adj v w₁ → G.Adj v w₂ → w₁ ≠ w₂ → ec v w₁ ≠ ec v w₂)
    {u v : V} (he : s(u, v) ∈ G.edgeSet) :
    (mkTotalColoringSymm vc ec hec_symm hvc_lt hec_lt hvv hve hee
      (Sum.inr ⟨s(u, v), he⟩)).val = ec u v :=
  mkEdgeLabelingSymm_apply ec hec_symm hec_lt he

/-- Transport `IsIntervalTotalColoring` along a graph isomorphism `f : G' ≃g G`. -/
theorem IsIntervalTotalColoring.pullback_iso [Finite V] [Finite W] {G : SimpleGraph V}
    {G' : SimpleGraph W} (f : G' ≃g G) {t : ℕ} {C : G.totalGraph.Coloring (Fin t)}
    (hC : IsIntervalTotalColoring G C) :
    IsIntervalTotalColoring G' (C.comp f.totalGraph.toHom) where
  pos := hC.pos
  surjective k := by
    obtain ⟨x, rfl⟩ := hC.surjective k
    exact ⟨f.totalGraph.symm x, congrArg C (f.totalGraph.apply_symm_apply x)⟩
  interval v' := by
    have heq : closedStarSpectrum G' (C.comp f.totalGraph.toHom) v' =
        closedStarSpectrum G C (f v') := by
      ext k
      simp only [mem_closedStarSpectrum]
      refine or_congr Iff.rfl ⟨?_, ?_⟩
      · rintro ⟨w', hadj, rfl⟩
        exact ⟨f w', f.map_rel_iff.mpr hadj, rfl⟩
      · rintro ⟨w, hadj, rfl⟩
        refine ⟨f.symm w, f.map_rel_iff.mp (by simpa using hadj), ?_⟩
        change (C (Sum.inr (f.lineGraph ⟨s(v', f.symm w), _⟩))).val =
          (C (Sum.inr ⟨s(f v', w), hadj⟩)).val
        congr 3
        ext1
        change s(v', f.symm w).map f = s(f v', w)
        simp
    rw [heq]
    exact hC.interval (f v')

/-- Isomorphic graphs admit interval total `t`-colorings for the exact same spans `t`. -/
theorem hasIntervalTotalColoring_iff_of_iso [Finite V] [Finite W] {G : SimpleGraph V}
    {G' : SimpleGraph W} (f : G ≃g G') {t : ℕ} :
    HasIntervalTotalColoring G t ↔ HasIntervalTotalColoring G' t :=
  ⟨fun ⟨_, hC⟩ ↦ ⟨_, hC.pullback_iso f.symm⟩, fun ⟨_, hC⟩ ↦ ⟨_, hC.pullback_iso f⟩⟩

/-- Isomorphic graphs are simultaneously interval total colorable. -/
theorem isIntervalTotalColorable_iff_of_iso [Finite V] [Finite W] {G : SimpleGraph V}
    {G' : SimpleGraph W} (f : G ≃g G') :
    IsIntervalTotalColorable G ↔ IsIntervalTotalColorable G' :=
  exists_congr fun _ ↦ hasIntervalTotalColoring_iff_of_iso f

/-- The minimum span $w_\tau(G)$ of an interval total colorable graph $G$. -/
noncomputable def minIntervalTotalSpan [Finite V] (G : SimpleGraph V) : ℕ :=
  sInf {t : ℕ | HasIntervalTotalColoring G t}

/-- Definitional expansion of `Papers.«arxiv-1408.2317».minIntervalTotalSpan`. -/
lemma minIntervalTotalSpan_def [Finite V] (G : SimpleGraph V) :
    minIntervalTotalSpan G = sInf {t : ℕ | HasIntervalTotalColoring G t} :=
  rfl

/-- The maximum span $W_\tau(G)$ of an interval total colorable graph $G$. -/
noncomputable def maxIntervalTotalSpan [Finite V] (G : SimpleGraph V) : ℕ :=
  sSup {t : ℕ | HasIntervalTotalColoring G t}

/-- Definitional expansion of `Papers.«arxiv-1408.2317».maxIntervalTotalSpan`. -/
lemma maxIntervalTotalSpan_def [Finite V] (G : SimpleGraph V) :
    maxIntervalTotalSpan G = sSup {t : ℕ | HasIntervalTotalColoring G t} :=
  rfl

/-- Isomorphic graphs have equal `minIntervalTotalSpan`. -/
theorem Iso.minIntervalTotalSpan_eq [Finite V] [Finite W] {G : SimpleGraph V}
    {G' : SimpleGraph W} (f : G ≃g G') :
    minIntervalTotalSpan G = minIntervalTotalSpan G' := by
  simp_rw [minIntervalTotalSpan, hasIntervalTotalColoring_iff_of_iso f]

/-- Isomorphic graphs have equal `maxIntervalTotalSpan`. -/
theorem Iso.maxIntervalTotalSpan_eq [Finite V] [Finite W] {G : SimpleGraph V}
    {G' : SimpleGraph W} (f : G ≃g G') :
    maxIntervalTotalSpan G = maxIntervalTotalSpan G' := by
  simp_rw [maxIntervalTotalSpan, hasIntervalTotalColoring_iff_of_iso f]

/-- On a finite graph, any interval total `t`-coloring uses at most
`Fintype.card V + #G.edgeFinset` colors. -/
theorem HasIntervalTotalColoring.le_card_add_card_edgeFinset [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {t : ℕ} (h : HasIntervalTotalColoring G t) :
    t ≤ Fintype.card V + #G.edgeFinset := by
  classical
  obtain ⟨C, hC⟩ := h
  have hcard := Fintype.card_le_of_surjective C hC.surjective
  simpa [Fintype.card_sum, Fintype.card_fin, G.card_edgeSet] using hcard

/-- On a finite graph, `{t | HasIntervalTotalColoring G t}` is bounded above. -/
theorem bddAbove_hasIntervalTotalColoring [Finite V] (G : SimpleGraph V) :
    BddAbove {t : ℕ | HasIntervalTotalColoring G t} := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  exact ⟨Fintype.card V + #G.edgeFinset, fun _ ht ↦ ht.le_card_add_card_edgeFinset⟩

/-- Every valid interval total span `t` is at least `minIntervalTotalSpan G`. -/
theorem minIntervalTotalSpan_le [Finite V] {G : SimpleGraph V} {t : ℕ}
    (h : HasIntervalTotalColoring G t) :
    minIntervalTotalSpan G ≤ t :=
  Nat.sInf_le h

/-- If $G \in \mathcal{T}$, then $G$ admits an interval total $w_\tau(G)$-coloring. -/
theorem hasIntervalTotalColoring_minIntervalTotalSpan [Finite V] {G : SimpleGraph V}
    (hG : IsIntervalTotalColorable G) :
    HasIntervalTotalColoring G (minIntervalTotalSpan G) := by
  have hne : {t : ℕ | HasIntervalTotalColoring G t}.Nonempty := hG
  exact Nat.sInf_mem hne

/-- On a finite graph, every valid interval total span `t` is at most `maxIntervalTotalSpan G`. -/
theorem le_maxIntervalTotalSpan [Finite V] {G : SimpleGraph V} {t : ℕ}
    (h : HasIntervalTotalColoring G t) :
    t ≤ maxIntervalTotalSpan G :=
  le_csSup (bddAbove_hasIntervalTotalColoring G) h

/-- On a finite graph $G \in \mathcal{T}$, $G$ admits an interval total $W_\tau(G)$-coloring. -/
theorem hasIntervalTotalColoring_maxIntervalTotalSpan [Finite V] {G : SimpleGraph V}
    (hG : IsIntervalTotalColorable G) :
    HasIntervalTotalColoring G (maxIntervalTotalSpan G) := by
  have hne : {t : ℕ | HasIntervalTotalColoring G t}.Nonempty := hG
  exact Nat.sSup_mem hne (bddAbove_hasIntervalTotalColoring G)

/-- For every graph $G \in \mathcal{T}$, the total chromatic number satisfies
$\chi''(G) \le w_\tau(G)$. -/
theorem chromaticNumber_totalGraph_le_minIntervalTotalSpan [Finite V] {G : SimpleGraph V}
    (hG : IsIntervalTotalColorable G) :
    G.totalGraph.chromaticNumber ≤ (minIntervalTotalSpan G : ℕ∞) :=
  (hasIntervalTotalColoring_minIntervalTotalSpan hG).colorable_totalGraph.chromaticNumber_le

/-- For every finite graph $G \in \mathcal{T}$, $w_\tau(G) \le W_\tau(G)$. -/
theorem minIntervalTotalSpan_le_maxIntervalTotalSpan [Finite V] {G : SimpleGraph V}
    (hG : IsIntervalTotalColorable G) :
    minIntervalTotalSpan G ≤ maxIntervalTotalSpan G :=
  le_maxIntervalTotalSpan (hasIntervalTotalColoring_minIntervalTotalSpan hG)

/-- For every finite graph $G \in \mathcal{T}$, $W_\tau(G) \le |V(G)| + |E(G)|$. -/
theorem maxIntervalTotalSpan_le_card_add_card_edgeFinset [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsIntervalTotalColorable G) :
    maxIntervalTotalSpan G ≤ Fintype.card V + #G.edgeFinset :=
  (hasIntervalTotalColoring_maxIntervalTotalSpan hG).le_card_add_card_edgeFinset

/-- General inequality chain $\chi''(G) \le w_\tau(G) \le W_\tau(G) \le |V(G)| + |E(G)|$ for every
finite interval total colorable graph $G \in \mathcal{T}$. -/
theorem intervalTotalSpan_bounds [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsIntervalTotalColorable G) :
    G.totalGraph.chromaticNumber ≤ (minIntervalTotalSpan G : ℕ∞) ∧
      minIntervalTotalSpan G ≤ maxIntervalTotalSpan G ∧
      maxIntervalTotalSpan G ≤ Fintype.card V + #G.edgeFinset :=
  ⟨chromaticNumber_totalGraph_le_minIntervalTotalSpan hG,
    minIntervalTotalSpan_le_maxIntervalTotalSpan hG,
    maxIntervalTotalSpan_le_card_add_card_edgeFinset hG⟩

end IntervalTotalColoringDefs

/-! ### Regular-graph bridge and hypercube / prism lifts -/

section BridgesAndLifts

variable {V : Type*}

/-- On a nonempty finite `d`-regular graph `G`, every proper `(d + 1)`-coloring of `G.totalGraph`
is an interval total `(d + 1)`-coloring: every closed star has cardinality `d + 1`, so its spectrum
equals `Icc 0 d`. -/
theorem hasIntervalTotalColoring_of_isRegularOfDegree_of_colorable [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hcol : G.totalGraph.Colorable (d + 1)) :
    HasIntervalTotalColoring G (d + 1) := by
  obtain ⟨C⟩ := hcol
  have hspec : ∀ v : V, closedStarSpectrum G C v = Icc 0 d := fun v ↦ by
    apply eq_of_subset_of_card_le
    · intro k hk
      rw [mem_Icc]
      obtain h | ⟨w, hadj, h⟩ := mem_closedStarSpectrum.mp hk
      · exact ⟨Nat.zero_le _, by have := (C (Sum.inl v)).isLt; omega⟩
      · exact ⟨Nat.zero_le _, by have := (C (Sum.inr ⟨s(v, w), hadj⟩)).isLt; omega⟩
    · rw [card_closedStarSpectrum, hreg v, Nat.card_Icc]
      omega
  refine ⟨C, Nat.succ_pos d, ?_, fun v ↦ by rw [hspec v]; exact isNatInterval_Icc 0 d⟩
  intro c
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hc : c.val ∈ closedStarSpectrum G C v₀ := by
    rw [hspec v₀, mem_Icc]
    exact ⟨Nat.zero_le _, Nat.lt_succ_iff.mp c.isLt⟩
  obtain h | ⟨w, hadj, h⟩ := mem_closedStarSpectrum.mp hc
  · exact ⟨Sum.inl v₀, Fin.ext h⟩
  · exact ⟨Sum.inr ⟨s(v₀, w), hadj⟩, Fin.ext h⟩

/-- If a nonempty finite `d`-regular graph `G` satisfies $\chi''(G) = d + 1$, then
$G \in \mathcal{T}$ and $w_\tau(G) = d + 1$. -/
theorem minIntervalTotalSpan_eq_of_isRegularOfDegree [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hchi : G.totalGraph.chromaticNumber = (d + 1 : ℕ∞)) :
    IsIntervalTotalColorable G ∧ minIntervalTotalSpan G = d + 1 := by
  have hcol : G.totalGraph.Colorable (d + 1) :=
    (chromaticNumber_le_iff_colorable (G := G.totalGraph)).mp hchi.le
  have hhas := hasIntervalTotalColoring_of_isRegularOfDegree_of_colorable hreg hcol
  refine ⟨hhas.isIntervalTotalColorable, le_antisymm (minIntervalTotalSpan_le hhas) ?_⟩
  have hle := chromaticNumber_totalGraph_le_minIntervalTotalSpan hhas.isIntervalTotalColorable
  rw [hchi] at hle
  exact_mod_cast hle

end BridgesAndLifts

end Papers.arxiv_1408_2317
