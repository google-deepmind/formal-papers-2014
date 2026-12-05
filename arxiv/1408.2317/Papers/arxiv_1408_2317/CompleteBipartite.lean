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

public import Papers.arxiv_1408_2317.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Interval Total Colorings of Complete Bipartite Graphs

This module formalizes all complete-bipartite results in `arXiv:1408.2317v1` over
`completeBipartiteGraph` under standard Lean axioms, together with the general
regular-graph total-coloring parity lemma used for lower bounds on $\chi''$:

- `Papers.«arxiv-1408.2317».card_verts_add_two_mul_card_edges_of_isRegularOfDegree`: in any
  $(d + 1)$-total-coloring of a finite $d$-regular graph $G$, the number of vertices of color $c$
  plus twice the number of edges of color $c$ equals $|V(G)|$.
- Theorem 2 (Behzad–Chartrand–Cooper 1967):
  $\chi''(K_{m, n}) = \max(m, n) + 1$ if $m \ne n$ and $n + 2$ if $m = n$.
- Theorem 4 (Petrosyan–Torosyan 2009):
  $W_\tau(K_{m, n}) = m + n + 1$ if $m = n = 1$ and $m + n + 2$ otherwise.
- Theorem 5 (Petrosyan–Torosyan 2009):
  $K_{n, n} \in \mathcal{T}$, $w_\tau(K_{n, n}) = \chi''(K_{n, n}) = n + 2$,
  $W_\tau(K_{n, n}) = 2n + 1$ ($n = 1$) or $2n + 2$ ($n \ge 2$), and existence of interval total
  $t$-colorings for every $w_\tau(K_{n, n}) \le t \le W_\tau(K_{n, n})$.
- Theorem 8 (`main.tex` lines 311–400):
  $w_\tau(K_{n, n \cdot l}) = \chi''(K_{n, n \cdot l})$ for all $n, l \ge 1$.
- Theorem 9 (`main.tex` lines 406–433):
  for every $l \ge 1$, there exists a finite graph $G \in \mathcal{T}$ (specifically
  $K_{2l + 3, 2l + 6}$) satisfying $w_\tau(G) - \chi''(G) \ge l$.

## Main declarations

- `Papers.«arxiv-1408.2317».card_verts_add_two_mul_card_edges_of_isRegularOfDegree`
- `Papers.«arxiv-1408.2317».chromaticNumber_totalGraph_completeBipartiteGraph`
- `Papers.«arxiv-1408.2317».isIntervalTotalColorable_completeBipartiteGraph`,
  `Papers.«arxiv-1408.2317».maxIntervalTotalSpan_completeBipartiteGraph`
- `Papers.«arxiv-1408.2317».isIntervalTotalColorable_completeBipartiteGraph_same`,
  `Papers.«arxiv-1408.2317».minIntervalTotalSpan_completeBipartiteGraph_same`,
  `Papers.«arxiv-1408.2317».maxIntervalTotalSpan_completeBipartiteGraph_same`,
  `Papers.«arxiv-1408.2317».hasIntervalTotalColoring_completeBipartiteGraph_same_of_le`
- `Papers.«arxiv-1408.2317».minIntervalTotalSpan_completeBipartiteGraph_mul`
- `Papers.«arxiv-1408.2317».le_sub_chromaticNumber_completeBipartiteGraph_family`,
  `Papers.«arxiv-1408.2317».exists_isIntervalTotalColorable_sub_chromaticNumber_ge`
- `Papers.«arxiv-1408.2317».completeBipartiteGraph_three_six_spans`

## Source correspondence

- Theorem 2 (`main.tex` lines 146–156):
  `chromaticNumber_totalGraph_completeBipartiteGraph`.
- Theorem 4 (`main.tex` lines 198–208):
  `maxIntervalTotalSpan_completeBipartiteGraph`.
- Theorem 5 (`main.tex` lines 210–227):
  `isIntervalTotalColorable_completeBipartiteGraph_same`,
  `minIntervalTotalSpan_completeBipartiteGraph_same`,
  `maxIntervalTotalSpan_completeBipartiteGraph_same`,
  `hasIntervalTotalColoring_completeBipartiteGraph_same_of_le`.
- Theorem 8 (`main.tex` lines 311–400):
  `minIntervalTotalSpan_completeBipartiteGraph_mul`.
- Theorem 9 (`main.tex` lines 406–433):
  `le_sub_chromaticNumber_completeBipartiteGraph_family`,
  `exists_isIntervalTotalColorable_sub_chromaticNumber_ge`.
-/

@[expose] public section

namespace Papers.arxiv_1408_2317

open Finset SimpleGraph

/-! ### Parity lemma for $(\Delta + 1)$-total-colorings of regular graphs -/

section RegularParity

/-- In any $(d + 1)$-coloring $C$ of the total graph of a finite $d$-regular graph $G$, every color
$c \in \mathrm{Fin}(d + 1)$ appears in the closed star of every vertex, so the number of vertices of
color $c$ plus twice the number of edges of color $c$ equals $|V(G)|$. -/
theorem card_verts_add_two_mul_card_edges_of_isRegularOfDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (C : G.totalGraph.Coloring (Fin (d + 1))) (c : Fin (d + 1)) :
    #(univ.filter fun v : V ↦ C (Sum.inl v) = c) +
      2 * #(G.edgeFinset.attach.filter fun e ↦ C (Sum.inr ⟨e.1, G.mem_edgeFinset.mp e.2⟩) = c) =
      Fintype.card V := by
  classical
  have hstar : ∀ v : V,
      (if C (Sum.inl v) = c then 1 else 0) +
        #((G.neighborFinset v).attach.filter fun w ↦
          C (Sum.inr ⟨s(v, w.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset v w.1).mp w.2)⟩) = c) =
          1 := by
    intro v
    have hspec : closedStarSpectrum G C v = Icc 0 d := by
      apply eq_of_subset_of_card_le
      · intro k hk; rw [mem_Icc]
        obtain rfl | ⟨w, hadj, rfl⟩ := mem_closedStarSpectrum.mp hk
        · exact ⟨Nat.zero_le _, Nat.lt_succ_iff.mp (C (Sum.inl v)).isLt⟩
        · exact ⟨Nat.zero_le _,
            Nat.lt_succ_iff.mp (C (Sum.inr ⟨s(v, w), G.mem_edgeSet.mpr hadj⟩)).isLt⟩
      · rw [card_closedStarSpectrum, hreg v, Nat.card_Icc]; omega
    have hmem : c.val ∈ closedStarSpectrum G C v := by
      rw [hspec, mem_Icc]
      exact ⟨Nat.zero_le _, Nat.lt_succ_iff.mp c.isLt⟩
    by_cases hv : C (Sum.inl v) = c
    · rw [ite_eq_left hv]
      suffices h0 : #((G.neighborFinset v).attach.filter fun w ↦
          C (Sum.inr ⟨s(v, w.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset v w.1).mp w.2)⟩) = c) =
          0 by omega
      rw [card_eq_zero, filter_eq_empty_iff]
      intro w _ hcw
      exact C.valid (totalGraph_adj_inl_inr.mpr (Sym2.mem_mk_left v w.1)) (hv.trans hcw.symm)
    · rw [ite_eq_right hv, Nat.zero_add, card_eq_one]
      obtain hvc | ⟨w₀, hadj₀, hw₀⟩ := mem_closedStarSpectrum.mp hmem
      · exact False.elim (hv (Fin.ext hvc))
      · refine ⟨⟨w₀, (G.mem_neighborFinset v w₀).mpr hadj₀⟩, ?_⟩
        ext ⟨w, hw⟩
        simp only [mem_filter, mem_attach, true_and, mem_singleton, Subtype.mk.injEq]
        constructor
        · intro hcw
          by_contra hne
          have hadjw : G.Adj v w := (G.mem_neighborFinset v w).mp hw
          have hedge : (⟨s(v, w), G.mem_edgeSet.mpr hadjw⟩ : G.edgeSet) ≠
              ⟨s(v, w₀), G.mem_edgeSet.mpr hadj₀⟩ := by
            intro he
            rcases Sym2.eq_iff.mp (congrArg Subtype.val he) with ⟨_, hww⟩ | ⟨hvw, _⟩
            · exact hne hww
            · exact G.loopless.irrefl v (hvw ▸ hadj₀)
          exact C.valid (totalGraph_adj_inr_inr.mpr
            ⟨hedge, v, Sym2.mem_mk_left v w, Sym2.mem_mk_left v w₀⟩)
            (hcw.trans (Fin.ext hw₀).symm)
        · rintro rfl
          exact Fin.ext hw₀
  have hsum := sum_congr (s₁ := (univ : Finset V)) rfl fun v _ ↦ hstar v
  rw [sum_const, card_univ, smul_eq_mul, mul_one, sum_add_distrib] at hsum
  have hv_sum : (∑ v : V, if C (Sum.inl v) = c then 1 else 0) =
      #(univ.filter fun v : V ↦ C (Sum.inl v) = c) := by
    rw [card_filter]
  have he_sum : (∑ v : V, #((G.neighborFinset v).attach.filter fun w ↦
      C (Sum.inr ⟨s(v, w.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset v w.1).mp w.2)⟩) = c)) =
      2 * #(G.edgeFinset.attach.filter fun e ↦
        C (Sum.inr ⟨e.1, G.mem_edgeFinset.mp e.2⟩) = c) := by
    let E_c := G.edgeFinset.attach.filter fun e ↦
      C (Sum.inr ⟨e.1, G.mem_edgeFinset.mp e.2⟩) = c
    have hfiber : ∀ e ∈ E_c,
        #(univ.filter fun v : V ↦ v ∈ (e.1 : Sym2 V)) = 2 := by
      intro ⟨e, he⟩ _
      induction e using Sym2.ind with | _ u w =>
      have hadj : G.Adj u w := G.mem_edgeFinset.mp he
      have hset : (univ.filter fun v : V ↦ v ∈ s(u, w)) = {u, w} := by
        ext v; simp [Sym2.mem_iff]
      rw [hset, card_pair hadj.ne]
    have hswap_sum : ∑ e ∈ E_c, #(univ.filter fun v : V ↦ v ∈ (e.1 : Sym2 V)) = 2 * #E_c := by
      rw [sum_congr rfl hfiber, sum_const, smul_eq_mul, mul_comm]
    rw [← hswap_sum]
    simp only [card_filter]
    trans ∑ v : V, ∑ e ∈ G.edgeFinset.attach,
        if v ∈ (e.1 : Sym2 V) ∧ C (Sum.inr ⟨e.1, G.mem_edgeFinset.mp e.2⟩) = c then 1 else 0
    · refine sum_congr rfl fun v _ ↦ ?_
      let φ : {w // w ∈ G.neighborFinset v} → {e // e ∈ G.edgeFinset} := fun w ↦
        ⟨s(v, w.1), G.mem_edgeFinset.mpr ((G.mem_neighborFinset v w.1).mp w.2)⟩
      have hφ_inj : ∀ a b, φ a = φ b → a = b := by
        intro ⟨w₁, hw₁⟩ ⟨w₂, _⟩ h
        ext1
        rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, rfl⟩ | ⟨_, hvw⟩
        · rfl
        · exact False.elim (G.loopless.irrefl v (hvw ▸ (G.mem_neighborFinset v w₁).mp hw₁))
      rw [← sum_image (f := fun e : {e // e ∈ G.edgeFinset} ↦
          if C (Sum.inr ⟨e.1, G.mem_edgeFinset.mp e.2⟩) = c then 1 else 0)
        (fun a _ b _ h ↦ hφ_inj a b h)]
      have himg : (G.neighborFinset v).attach.image φ =
          G.edgeFinset.attach.filter (fun e ↦ v ∈ (e.1 : Sym2 V)) := by
        ext ⟨e, he⟩
        simp only [mem_image, mem_attach, true_and, Subtype.exists, mem_neighborFinset,
          Subtype.mk.injEq, mem_filter, φ]
        constructor
        · rintro ⟨w, _, rfl⟩; exact Sym2.mem_mk_left v w
        · intro hv; obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv
          exact ⟨w, G.mem_edgeFinset.mp he, rfl⟩
      rw [himg, sum_filter]
      refine sum_congr rfl fun e _ ↦ ?_
      by_cases hv : v ∈ (e.1 : Sym2 V) <;> simp [hv]
    · rw [sum_comm]
      dsimp [E_c]
      rw [sum_filter]
      refine sum_congr rfl fun e _ ↦ ?_
      by_cases hc_eq : C (Sum.inr ⟨e.1, G.mem_edgeFinset.mp e.2⟩) = c <;> simp [hc_eq]
  rw [hv_sum, he_sum] at hsum
  exact hsum

end RegularParity

/-! ### Basic structural lemmas on `completeBipartiteGraph (Fin m) (Fin n)` -/

section BipartiteBasics

private instance instDecidableRelCompleteBipartiteGraphAdj (V W : Type*) :
    DecidableRel (completeBipartiteGraph V W).Adj :=
  fun v w ↦ inferInstanceAs (Decidable (v.isLeft ∧ w.isRight ∨ v.isRight ∧ w.isLeft))

private lemma bipAdj_inl_inr {V W : Type*} (v : V) (w : W) :
    (completeBipartiteGraph V W).Adj (Sum.inl v) (Sum.inr w) :=
  Or.inl ⟨rfl, rfl⟩

private lemma bipAdj_inr_inl {V W : Type*} (w : W) (v : V) :
    (completeBipartiteGraph V W).Adj (Sum.inr w) (Sum.inl v) :=
  Or.inr ⟨rfl, rfl⟩

private def completeBipartiteGraphCommIso (V W : Type*) :
    completeBipartiteGraph V W ≃g completeBipartiteGraph W V where
  toEquiv := Equiv.sumComm V W
  map_rel_iff' := by rintro (v₁ | w₁) (v₂ | w₂) <;> simp [completeBipartiteGraph_adj]

private lemma degree_completeBipartiteGraph_inl {m n : ℕ} (i : Fin m) :
    (completeBipartiteGraph (Fin m) (Fin n)).degree (Sum.inl i) = n := by
  have hnb : (completeBipartiteGraph (Fin m) (Fin n)).neighborFinset (Sum.inl i) =
      univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext x; cases x <;> simp [completeBipartiteGraph_adj]
  rw [← card_neighborFinset_eq_degree, hnb, card_map, card_univ, Fintype.card_fin]

private lemma degree_completeBipartiteGraph_inr {m n : ℕ} (j : Fin n) :
    (completeBipartiteGraph (Fin m) (Fin n)).degree (Sum.inr j) = m := by
  have hnb : (completeBipartiteGraph (Fin m) (Fin n)).neighborFinset (Sum.inr j) =
      univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext x; cases x <;> simp [completeBipartiteGraph_adj]
  rw [← card_neighborFinset_eq_degree, hnb, card_map, card_univ, Fintype.card_fin]

private lemma isRegularOfDegree_completeBipartiteGraph_same (n : ℕ) :
    (completeBipartiteGraph (Fin n) (Fin n)).IsRegularOfDegree n := by
  rintro (i | j)
  · exact degree_completeBipartiteGraph_inl i
  · exact degree_completeBipartiteGraph_inr j

private lemma maxDegree_completeBipartiteGraph {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (completeBipartiteGraph (Fin m) (Fin n)).maxDegree = max m n := by
  apply le_antisymm
  · refine maxDegree_le_of_forall_degree_le _ _ fun v ↦ ?_
    rcases v with i | j
    · rw [degree_completeBipartiteGraph_inl]; exact le_max_right m n
    · rw [degree_completeBipartiteGraph_inr]; exact le_max_left m n
  · rw [max_le_iff]
    refine ⟨?_, ?_⟩
    · have h := (completeBipartiteGraph (Fin m) (Fin n)).degree_le_maxDegree (Sum.inr ⟨0, hn⟩)
      rwa [degree_completeBipartiteGraph_inr] at h
    · have h := (completeBipartiteGraph (Fin m) (Fin n)).degree_le_maxDegree (Sum.inl ⟨0, hm⟩)
      rwa [degree_completeBipartiteGraph_inl] at h

/-- Construct a proper total coloring of `completeBipartiteGraph (Fin m) (Fin n)` from left/right
vertex colorings `vcL`, `vcR` and a cross-edge coloring `ec : Fin m → Fin n → ℕ`. -/
private def mkBipartiteTotalColoring {m n t : ℕ}
    (vcL : Fin m → ℕ) (vcR : Fin n → ℕ) (ec : Fin m → Fin n → ℕ)
    (hvcL_lt : ∀ i, vcL i < t) (hvcR_lt : ∀ j, vcR j < t)
    (hec_lt : ∀ i j, ec i j < t)
    (hvv : ∀ i j, vcL i ≠ vcR j)
    (hveL : ∀ i j, vcL i ≠ ec i j) (hveR : ∀ i j, vcR j ≠ ec i j)
    (heeL : ∀ i j₁ j₂, j₁ ≠ j₂ → ec i j₁ ≠ ec i j₂)
    (heeR : ∀ i₁ i₂ j, i₁ ≠ i₂ → ec i₁ j ≠ ec i₂ j) :
    (completeBipartiteGraph (Fin m) (Fin n)).totalGraph.Coloring (Fin t) :=
  let vc : Fin m ⊕ Fin n → ℕ
    | Sum.inl i => vcL i
    | Sum.inr j => vcR j
  let ecFull : Fin m ⊕ Fin n → Fin m ⊕ Fin n → ℕ
    | Sum.inl i, Sum.inr j => ec i j
    | Sum.inr j, Sum.inl i => ec i j
    | _, _ => 0
  mkTotalColoringSymm (G := completeBipartiteGraph (Fin m) (Fin n)) vc ecFull
    (by rintro (i₁ | j₁) (i₂ | j₂) hadj <;> simp [completeBipartiteGraph_adj] at hadj <;> rfl)
    (by rintro (i | j); exacts [hvcL_lt i, hvcR_lt j])
    (by rintro (i₁ | j₁) (i₂ | j₂) hadj <;> simp [completeBipartiteGraph_adj] at hadj
        · exact hec_lt i₁ j₂
        · exact hec_lt i₂ j₁)
    (by rintro (i₁ | j₁) (i₂ | j₂) hadj <;> simp [completeBipartiteGraph_adj] at hadj
        · exact hvv i₁ j₂
        · exact (hvv i₂ j₁).symm)
    (by rintro (i₁ | j₁) (i₂ | j₂) hadj <;> simp [completeBipartiteGraph_adj] at hadj
        · exact hveL i₁ j₂
        · exact hveR i₂ j₁)
    (by rintro (i | j) (i₁ | j₁) (i₂ | j₂) ha₁ ha₂ hne <;>
          simp [completeBipartiteGraph_adj] at ha₁ ha₂
        · exact heeL i j₁ j₂ (fun h ↦ hne (congrArg Sum.inr h))
        · exact heeR i₁ i₂ j (fun h ↦ hne (congrArg Sum.inl h)))

private lemma mkBipartiteTotalColoring_edge {m n t : ℕ}
    (vcL : Fin m → ℕ) (vcR : Fin n → ℕ) (ec : Fin m → Fin n → ℕ)
    (hvcL_lt : ∀ i, vcL i < t) (hvcR_lt : ∀ j, vcR j < t) (hec_lt : ∀ i j, ec i j < t)
    (hvv : ∀ i j, vcL i ≠ vcR j) (hveL : ∀ i j, vcL i ≠ ec i j) (hveR : ∀ i j, vcR j ≠ ec i j)
    (heeL : ∀ i j₁ j₂, j₁ ≠ j₂ → ec i j₁ ≠ ec i j₂)
    (heeR : ∀ i₁ i₂ j, i₁ ≠ i₂ → ec i₁ j ≠ ec i₂ j) (i : Fin m) (j : Fin n) :
    (mkBipartiteTotalColoring vcL vcR ec hvcL_lt hvcR_lt hec_lt hvv hveL hveR heeL heeR
      (Sum.inr ⟨s(Sum.inl i, Sum.inr j),
        (completeBipartiteGraph (Fin m) (Fin n)).mem_edgeSet.mpr (bipAdj_inl_inr _ _)⟩)).val =
      ec i j := by
  dsimp [mkBipartiteTotalColoring]
  rw [mkTotalColoringSymm_inr]

private lemma closedStarSpectrum_mkBipartite_inl {m n t : ℕ}
    (vcL : Fin m → ℕ) (vcR : Fin n → ℕ) (ec : Fin m → Fin n → ℕ)
    (hvcL_lt : ∀ i, vcL i < t) (hvcR_lt : ∀ j, vcR j < t) (hec_lt : ∀ i j, ec i j < t)
    (hvv : ∀ i j, vcL i ≠ vcR j) (hveL : ∀ i j, vcL i ≠ ec i j) (hveR : ∀ i j, vcR j ≠ ec i j)
    (heeL : ∀ i j₁ j₂, j₁ ≠ j₂ → ec i j₁ ≠ ec i j₂)
    (heeR : ∀ i₁ i₂ j, i₁ ≠ i₂ → ec i₁ j ≠ ec i₂ j) (i : Fin m) (k : ℕ) :
    k ∈ closedStarSpectrum (completeBipartiteGraph (Fin m) (Fin n))
      (mkBipartiteTotalColoring vcL vcR ec hvcL_lt hvcR_lt hec_lt hvv hveL hveR heeL heeR)
      (Sum.inl i) ↔ k = vcL i ∨ ∃ j : Fin n, k = ec i j := by
  rw [mem_closedStarSpectrum]
  constructor
  · rintro (h | ⟨w, hadj, h⟩)
    · exact Or.inl h.symm
    · rcases w with i' | j
      · simp [completeBipartiteGraph_adj] at hadj
      · exact Or.inr ⟨j, h.symm.trans (mkBipartiteTotalColoring_edge _ _ _ _ _ _ _ _ _ _ _ i j)⟩
  · rintro (rfl | ⟨j, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨Sum.inr j, bipAdj_inl_inr _ _,
        mkBipartiteTotalColoring_edge _ _ _ _ _ _ _ _ _ _ _ i j⟩

private lemma closedStarSpectrum_mkBipartite_inr {m n t : ℕ}
    (vcL : Fin m → ℕ) (vcR : Fin n → ℕ) (ec : Fin m → Fin n → ℕ)
    (hvcL_lt : ∀ i, vcL i < t) (hvcR_lt : ∀ j, vcR j < t) (hec_lt : ∀ i j, ec i j < t)
    (hvv : ∀ i j, vcL i ≠ vcR j) (hveL : ∀ i j, vcL i ≠ ec i j) (hveR : ∀ i j, vcR j ≠ ec i j)
    (heeL : ∀ i j₁ j₂, j₁ ≠ j₂ → ec i j₁ ≠ ec i j₂)
    (heeR : ∀ i₁ i₂ j, i₁ ≠ i₂ → ec i₁ j ≠ ec i₂ j) (j : Fin n) (k : ℕ) :
    k ∈ closedStarSpectrum (completeBipartiteGraph (Fin m) (Fin n))
      (mkBipartiteTotalColoring vcL vcR ec hvcL_lt hvcR_lt hec_lt hvv hveL hveR heeL heeR)
      (Sum.inr j) ↔ k = vcR j ∨ ∃ i : Fin m, k = ec i j := by
  rw [mem_closedStarSpectrum]
  have hswap : ∀ (i : Fin m) (hadj : (completeBipartiteGraph (Fin m) (Fin n)).Adj
      (Sum.inr j) (Sum.inl i)),
      (⟨s(Sum.inr j, Sum.inl i),
        (completeBipartiteGraph (Fin m) (Fin n)).mem_edgeSet.mpr hadj⟩ :
        (completeBipartiteGraph (Fin m) (Fin n)).edgeSet) =
        ⟨s(Sum.inl i, Sum.inr j),
          (completeBipartiteGraph (Fin m) (Fin n)).mem_edgeSet.mpr (bipAdj_inl_inr _ _)⟩ :=
    fun _ _ ↦ Subtype.ext Sym2.eq_swap
  constructor
  · rintro (h | ⟨w, hadj, h⟩)
    · exact Or.inl h.symm
    · rcases w with i | j'
      · rw [hswap i hadj] at h
        exact Or.inr ⟨i, h.symm.trans (mkBipartiteTotalColoring_edge _ _ _ _ _ _ _ _ _ _ _ i j)⟩
      · simp [completeBipartiteGraph_adj] at hadj
  · rintro (rfl | ⟨i, rfl⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨Sum.inl i, bipAdj_inr_inl _ _, ?_⟩
      rw [hswap i (bipAdj_inr_inl j i)]
      exact mkBipartiteTotalColoring_edge _ _ _ _ _ _ _ _ _ _ _ i j

private lemma exists_preimage_of_mem_closedStarSpectrum {V : Type*} [Finite V]
    {G : SimpleGraph V} {t : ℕ} (C : G.totalGraph.Coloring (Fin t))
    {v : V} {c : Fin t} (hmem : c.val ∈ closedStarSpectrum G C v) :
    ∃ z : V ⊕ G.edgeSet, C z = c := by
  obtain h | ⟨w, hadj, h⟩ := mem_closedStarSpectrum.mp hmem
  · exact ⟨Sum.inl v, Fin.ext h⟩
  · exact ⟨Sum.inr ⟨s(v, w), G.mem_edgeSet.mpr hadj⟩, Fin.ext h⟩

private lemma mod_add_cancel_lt {n a b c : ℕ} (ha : a < n) (hb : b < n) (hc : c < n)
    (heq : (a + c) % n = (b + c) % n) : a = b := by
  have hsub : ∀ {x : ℕ}, x < n → ¬(x + c < n) → (x + c) % n = x + c - n := by
    intro x hx hge
    have hrw : x + c = (x + c - n) + n := by omega
    conv_lhs => rw [hrw]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  by_cases h1 : a + c < n <;> by_cases h2 : b + c < n
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at heq; omega
  · rw [Nat.mod_eq_of_lt h1, hsub hb h2] at heq; omega
  · rw [hsub ha h1, Nat.mod_eq_of_lt h2] at heq; omega
  · rw [hsub ha h1, hsub hb h2] at heq; omega

end BipartiteBasics

/-! ### Theorems 2, 4, and 5: Total chromatic number, $W_\tau(K_{m, n})$, and $K_{n, n}$ -/

section Theorem2And4And5

private theorem hasIntervalTotalColoring_completeBipartiteGraph_one_one_three :
    HasIntervalTotalColoring (completeBipartiteGraph (Fin 1) (Fin 1)) 3 := by
  let C := mkBipartiteTotalColoring (m := 1) (n := 1) (t := 3)
    (fun _ ↦ 0) (fun _ ↦ 2) (fun _ _ ↦ 1)
    (fun _ ↦ by decide) (fun _ ↦ by decide) (fun _ _ ↦ by decide)
    (fun _ _ ↦ by decide) (fun _ _ ↦ by decide) (fun _ _ ↦ by decide)
    (fun _ j₁ j₂ h ↦ False.elim (h (Subsingleton.elim j₁ j₂)))
    (fun i₁ i₂ _ h ↦ False.elim (h (Subsingleton.elim i₁ i₂)))
  have hspecL : ∀ i : Fin 1,
      closedStarSpectrum (completeBipartiteGraph (Fin 1) (Fin 1)) C (Sum.inl i) = Icc 0 1 := by
    intro i; apply eq_of_subset_of_card_le
    · intro k hk; rw [closedStarSpectrum_mkBipartite_inl] at hk; rw [mem_Icc]
      rcases hk with rfl | ⟨_, rfl⟩ <;> omega
    · rw [card_closedStarSpectrum, degree_completeBipartiteGraph_inl, Nat.card_Icc]
  have hspecR : ∀ j : Fin 1,
      closedStarSpectrum (completeBipartiteGraph (Fin 1) (Fin 1)) C (Sum.inr j) = Icc 1 2 := by
    intro j; apply eq_of_subset_of_card_le
    · intro k hk; rw [closedStarSpectrum_mkBipartite_inr] at hk; rw [mem_Icc]
      rcases hk with rfl | ⟨_, rfl⟩ <;> omega
    · rw [card_closedStarSpectrum, degree_completeBipartiteGraph_inr, Nat.card_Icc]
  refine ⟨C, by decide, ?_, ?_⟩
  · intro c; fin_cases c
    · exact ⟨Sum.inl (Sum.inl 0), rfl⟩
    · exact ⟨Sum.inr ⟨s(Sum.inl 0, Sum.inr 0),
        (completeBipartiteGraph (Fin 1) (Fin 1)).mem_edgeSet.mpr (bipAdj_inl_inr _ _)⟩,
        Fin.ext (mkBipartiteTotalColoring_edge _ _ _ _ _ _ _ _ _ _ _ 0 0)⟩
    · exact ⟨Sum.inl (Sum.inr 0), rfl⟩
  · rintro (i | j)
    · rw [hspecL i]; exact isNatInterval_Icc 0 1
    · rw [hspecR j]; exact isNatInterval_Icc 1 2

/-- Explicit interval total $(n + 2 + s)$-coloring of $K_{n, n}$ for $0 \le s < n$ ($n \ge 1$). -/
private theorem hasIntervalTotalColoring_completeBipartiteGraph_same_shift {n s : ℕ}
    (hn : 0 < n) (hs : s < n) :
    HasIntervalTotalColoring (completeBipartiteGraph (Fin n) (Fin n)) (n + 2 + s) := by
  let vcL (i : Fin n) : ℕ := min i.val s
  let vcR (j : Fin n) : ℕ := min j.val s + n + 1
  let ec (i j : Fin n) : ℕ :=
    (if i.val + j.val < n + s then i.val + j.val else i.val + j.val - n) + 1
  let C := mkBipartiteTotalColoring (t := n + 2 + s) vcL vcR ec
    (fun i ↦ by dsimp [vcL]; omega)
    (fun j ↦ by dsimp [vcR]; omega)
    (fun i j ↦ by dsimp [ec]; have := i.isLt; have := j.isLt; split_ifs <;> omega)
    (fun i j ↦ by dsimp [vcL, vcR]; omega)
    (fun i j ↦ by dsimp [vcL, ec]; have := i.isLt; have := j.isLt; split_ifs <;> omega)
    (fun i j ↦ by dsimp [vcR, ec]; have := i.isLt; have := j.isLt; split_ifs <;> omega)
    (fun i j₁ j₂ hne hcol ↦ hne (Fin.ext (by
      dsimp [ec] at hcol; have := i.isLt; have := j₁.isLt; have := j₂.isLt
      split_ifs at hcol <;> omega)))
    (fun i₁ i₂ j hne hcol ↦ hne (Fin.ext (by
      dsimp [ec] at hcol; have := i₁.isLt; have := i₂.isLt; have := j.isLt
      split_ifs at hcol <;> omega)))
  have hspecL : ∀ i : Fin n,
      closedStarSpectrum (completeBipartiteGraph (Fin n) (Fin n)) C (Sum.inl i) =
        Icc (min i.val s) (min i.val s + n) := by
    intro i; apply eq_of_subset_of_card_le
    · intro k hk; rw [closedStarSpectrum_mkBipartite_inl] at hk; rw [mem_Icc]
      rcases hk with rfl | ⟨j, rfl⟩
      · dsimp [vcL]; omega
      · dsimp [ec]; have := i.isLt; have := j.isLt; split_ifs <;> omega
    · rw [card_closedStarSpectrum, degree_completeBipartiteGraph_inl, Nat.card_Icc]; omega
  have hspecR : ∀ j : Fin n,
      closedStarSpectrum (completeBipartiteGraph (Fin n) (Fin n)) C (Sum.inr j) =
        Icc (min j.val s + 1) (min j.val s + n + 1) := by
    intro j; apply eq_of_subset_of_card_le
    · intro k hk; rw [closedStarSpectrum_mkBipartite_inr] at hk; rw [mem_Icc]
      rcases hk with rfl | ⟨i, rfl⟩
      · dsimp [vcR]; omega
      · dsimp [ec]; have := i.isLt; have := j.isLt; split_ifs <;> omega
    · rw [card_closedStarSpectrum, degree_completeBipartiteGraph_inr, Nat.card_Icc]; omega
  refine ⟨C, by omega, ?_, ?_⟩
  · intro c; have hc_lt := c.isLt
    by_cases hcn : c.val ≤ n
    · exact exists_preimage_of_mem_closedStarSpectrum C (v := Sum.inl ⟨0, hn⟩)
        (by rw [hspecL, mem_Icc]; dsimp; omega)
    · exact exists_preimage_of_mem_closedStarSpectrum C (v := Sum.inr ⟨s, hs⟩)
        (by rw [hspecR, mem_Icc]; dsimp; omega)
  · rintro (i | j)
    · rw [hspecL i]; exact isNatInterval_Icc _ _
    · rw [hspecR j]; exact isNatInterval_Icc _ _

/-- Explicit interval total $(m + n + 2)$-coloring of $K_{m, n}$ when $2 \le m$ and $1 \le n$. -/
private theorem hasIntervalTotalColoring_completeBipartiteGraph_max_of_two_le_left {m n : ℕ}
    (hm : 2 ≤ m) (hn : 0 < n) :
    HasIntervalTotalColoring (completeBipartiteGraph (Fin m) (Fin n)) (m + n + 2) := by
  let vcL (i : Fin m) : ℕ := if i.val = 0 then 0 else i.val + n + 2
  let vcR (j : Fin n) : ℕ := j.val + 2
  let ec (i : Fin m) (j : Fin n) : ℕ := if i.val = 0 then j.val + 1 else i.val + j.val + 2
  let C := mkBipartiteTotalColoring (t := m + n + 2) vcL vcR ec
    (fun i ↦ by dsimp [vcL]; have := i.isLt; split_ifs <;> omega)
    (fun j ↦ by dsimp [vcR]; have := j.isLt; omega)
    (fun i j ↦ by dsimp [ec]; have := i.isLt; have := j.isLt; split_ifs <;> omega)
    (fun i j hcol ↦ by dsimp [vcL, vcR] at hcol; have := j.isLt; split_ifs at hcol; omega)
    (fun i j hcol ↦ by dsimp [vcL, ec] at hcol; have := j.isLt; split_ifs at hcol; omega)
    (fun i j hcol ↦ by dsimp [vcR, ec] at hcol; split_ifs at hcol <;> omega)
    (fun i j₁ j₂ hne hcol ↦ hne (Fin.ext (by dsimp [ec] at hcol; split_ifs at hcol <;> omega)))
    (fun i₁ i₂ j hne hcol ↦ hne (Fin.ext (by dsimp [ec] at hcol; split_ifs at hcol <;> omega)))
  have hspecL : ∀ i : Fin m,
      closedStarSpectrum (completeBipartiteGraph (Fin m) (Fin n)) C (Sum.inl i) =
        if i.val = 0 then Icc 0 n else Icc (i.val + 2) (i.val + n + 2) := by
    intro i; apply eq_of_subset_of_card_le
    · intro k hk; rw [closedStarSpectrum_mkBipartite_inl] at hk
      rcases hk with rfl | ⟨j, rfl⟩
      · dsimp [vcL]; split_ifs <;> rw [mem_Icc] <;> omega
      · dsimp [ec]; have := j.isLt; split_ifs <;> rw [mem_Icc] <;> omega
    · rw [card_closedStarSpectrum, degree_completeBipartiteGraph_inl]
      split_ifs <;> rw [Nat.card_Icc] <;> omega
  have hspecR : ∀ j : Fin n,
      closedStarSpectrum (completeBipartiteGraph (Fin m) (Fin n)) C (Sum.inr j) =
        Icc (j.val + 1) (j.val + m + 1) := by
    intro j; apply eq_of_subset_of_card_le
    · intro k hk; rw [closedStarSpectrum_mkBipartite_inr] at hk; rw [mem_Icc]
      rcases hk with rfl | ⟨i, rfl⟩
      · dsimp [vcR]; omega
      · dsimp [ec]; have := i.isLt; split_ifs <;> omega
    · rw [card_closedStarSpectrum, degree_completeBipartiteGraph_inr, Nat.card_Icc]; omega
  refine ⟨C, by omega, ?_, ?_⟩
  · intro c; have hc_lt := c.isLt
    by_cases hc0 : c.val ≤ n
    · exact exists_preimage_of_mem_closedStarSpectrum C (v := Sum.inl ⟨0, by omega⟩)
        (by rw [hspecL]; simp [mem_Icc, hc0])
    · by_cases hc1 : c.val ≤ m + 1
      · exact exists_preimage_of_mem_closedStarSpectrum C (v := Sum.inr ⟨0, hn⟩)
          (by rw [hspecR, mem_Icc]; dsimp; omega)
      · let imax : Fin m := ⟨m - 1, by omega⟩
        have himax_ne : imax.val ≠ 0 := by dsimp [imax]; omega
        exact exists_preimage_of_mem_closedStarSpectrum C (v := Sum.inl imax)
          (by rw [hspecL, ite_eq_right himax_ne, mem_Icc]; dsimp [imax]; omega)
  · rintro (i | j)
    · rw [hspecL i]; split_ifs <;> exact isNatInterval_Icc _ _
    · rw [hspecR j]; exact isNatInterval_Icc _ _

/-- Proper $(n + 1)$-total-coloring of $K_{m, n}$ when $m < n$. -/
private theorem colorable_totalGraph_completeBipartiteGraph_of_lt {m n : ℕ} (hlt : m < n) :
    (completeBipartiteGraph (Fin m) (Fin n)).totalGraph.Colorable (n + 1) := by
  have hn : 0 < n := by omega
  let vcL (_ : Fin m) : ℕ := n
  let vcR (j : Fin n) : ℕ := j.val
  let ec (i : Fin m) (j : Fin n) : ℕ := (i.val + j.val + 1) % n
  refine ⟨mkBipartiteTotalColoring vcL vcR ec
    (fun _ ↦ Nat.lt_succ_self n) (fun j ↦ Nat.lt_succ_of_lt j.isLt)
    (fun _ _ ↦ Nat.lt_succ_of_lt (Nat.mod_lt _ hn))
    (fun _ j ↦ (j.isLt).ne') (fun _ _ ↦ (Nat.mod_lt _ hn).ne')
    (fun i j hcol ↦ ?_)
    (fun i j₁ j₂ hne hcol ↦ hne (Fin.ext ?_))
    (fun i₁ i₂ j hne hcol ↦ hne (Fin.ext ?_))⟩
  · dsimp [vcR, ec] at hcol
    have hi1 : i.val + 1 < n := by have := i.isLt; omega
    have hmod : ((0 + j.val) % n) = (((i.val + 1) + j.val) % n) := by
      rw [Nat.zero_add, Nat.mod_eq_of_lt j.isLt]
      have hrw : (i.val + 1) + j.val = i.val + j.val + 1 := by omega
      rw [hrw]; exact hcol
    have h0 := mod_add_cancel_lt hn hi1 j.isLt hmod
    omega
  · dsimp [ec] at hcol
    have hmod : (j₁.val + (i.val + 1) % n) % n = (j₂.val + (i.val + 1) % n) % n := by
      rw [← Nat.add_mod_mod, ← Nat.add_mod_mod j₂.val]
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcol
    exact mod_add_cancel_lt j₁.isLt j₂.isLt (Nat.mod_lt _ hn) hmod
  · dsimp [ec] at hcol
    have hmod : (i₁.val + (j.val + 1) % n) % n = (i₂.val + (j.val + 1) % n) % n := by
      rw [← Nat.add_mod_mod, ← Nat.add_mod_mod i₂.val]
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcol
    exact mod_add_cancel_lt (lt_trans i₁.isLt hlt) (lt_trans i₂.isLt hlt) (Nat.mod_lt _ hn) hmod

/-- Lower bound $\chi''(K_{n, n}) \ge n + 2$ ($n \ge 1$). -/
private theorem add_two_le_chromaticNumber_totalGraph_completeBipartiteGraph_same {n : ℕ}
    (hn : 0 < n) :
    (n + 2 : ℕ∞) ≤ (completeBipartiteGraph (Fin n) (Fin n)).totalGraph.chromaticNumber := by
  by_contra hlt
  push Not at hlt
  have hcol : (completeBipartiteGraph (Fin n) (Fin n)).totalGraph.Colorable (n + 1) := by
    apply (chromaticNumber_le_iff_colorable (G := _)).mp
    cases h : (completeBipartiteGraph (Fin n) (Fin n)).totalGraph.chromaticNumber with
    | top => simp [h] at hlt
    | coe k =>
      rw [h] at hlt
      have hk : k < n + 2 := by exact_mod_cast hlt
      exact_mod_cast (by omega : k ≤ n + 1)
  obtain ⟨C⟩ := hcol
  let v₀ : Fin n ⊕ Fin n := Sum.inl ⟨0, hn⟩
  let c₀ := C (Sum.inl v₀)
  have hpar := card_verts_add_two_mul_card_edges_of_isRegularOfDegree
    (isRegularOfDegree_completeBipartiteGraph_same n) C c₀
  rw [Fintype.card_sum, Fintype.card_fin] at hpar
  have hright_edge : ∀ j : Fin n, ∃ i : Fin n,
      C (Sum.inr ⟨s(Sum.inl i, Sum.inr j),
        (completeBipartiteGraph (Fin n) (Fin n)).mem_edgeSet.mpr (bipAdj_inl_inr _ _)⟩) = c₀ := by
    intro j
    have hspec : closedStarSpectrum (completeBipartiteGraph (Fin n) (Fin n)) C (Sum.inr j) =
        Icc 0 n := by
      apply eq_of_subset_of_card_le
      · intro k hk; rw [mem_Icc]
        obtain rfl | ⟨w, _, rfl⟩ := mem_closedStarSpectrum.mp hk <;>
          exact ⟨Nat.zero_le _, Nat.lt_succ_iff.mp (C _).isLt⟩
      · rw [card_closedStarSpectrum, degree_completeBipartiteGraph_inr, Nat.card_Icc]; omega
    have hmem : c₀.val ∈
        closedStarSpectrum (completeBipartiteGraph (Fin n) (Fin n)) C (Sum.inr j) := by
      rw [hspec, mem_Icc]; exact ⟨Nat.zero_le _, Nat.lt_succ_iff.mp c₀.isLt⟩
    obtain hvc | ⟨w, hadj, hw⟩ := mem_closedStarSpectrum.mp hmem
    · exact False.elim (C.valid (totalGraph_adj_inl_inl.mpr (bipAdj_inr_inl j ⟨0, hn⟩))
        (Fin.ext hvc))
    · rcases w with i | j'
      · refine ⟨i, ?_⟩
        have hswap : (⟨s(Sum.inr j, Sum.inl i),
            (completeBipartiteGraph (Fin n) (Fin n)).mem_edgeSet.mpr hadj⟩ :
            (completeBipartiteGraph (Fin n) (Fin n)).edgeSet) =
            ⟨s(Sum.inl i, Sum.inr j),
              (completeBipartiteGraph (Fin n) (Fin n)).mem_edgeSet.mpr (bipAdj_inl_inr _ _)⟩ :=
          Subtype.ext Sym2.eq_swap
        rw [← hswap]; exact Fin.ext hw
      · simp [completeBipartiteGraph_adj] at hadj
  choose f hf using hright_edge
  let E_c := (completeBipartiteGraph (Fin n) (Fin n)).edgeFinset.attach.filter fun e ↦
    C (Sum.inr ⟨e.1, (completeBipartiteGraph (Fin n) (Fin n)).mem_edgeFinset.mp e.2⟩) = c₀
  let ψ : Fin n → {e // e ∈ (completeBipartiteGraph (Fin n) (Fin n)).edgeFinset} := fun j ↦
    ⟨s(Sum.inl (f j), Sum.inr j),
      (completeBipartiteGraph (Fin n) (Fin n)).mem_edgeFinset.mpr (bipAdj_inl_inr _ _)⟩
  have hψ_inj : Function.Injective ψ := by
    intro j₁ j₂ h
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, hj⟩ | ⟨hi, _⟩
    · exact Sum.inr.inj hj
    · exact False.elim (Sum.inl_ne_inr hi)
  have hψ_sub : univ.image ψ ⊆ E_c := by
    intro e he; obtain ⟨j, _, rfl⟩ := mem_image.mp he; simp [E_c, ψ, hf j]
  have he_ge : n ≤ #E_c := by
    have hcard := card_le_card hψ_sub
    rwa [card_image_of_injective _ hψ_inj, card_univ, Fintype.card_fin] at hcard
  have hv_pos : 1 ≤ #(univ.filter fun v : Fin n ⊕ Fin n ↦ C (Sum.inl v) = c₀) :=
    card_pos.mpr ⟨v₀, by simp [c₀]⟩
  dsimp [E_c] at he_ge
  omega

/-- For any $m, n \ge 1$, the total chromatic number of the complete bipartite graph $K_{m, n}$ is
$\max(m, n) + 1$ if $m \ne n$ and $n + 2$ if $m = n$. -/
theorem chromaticNumber_totalGraph_completeBipartiteGraph {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (completeBipartiteGraph (Fin m) (Fin n)).totalGraph.chromaticNumber =
      if m = n then (n + 2 : ℕ∞) else (max m n + 1 : ℕ∞) := by
  by_cases hmn : m = n
  · subst hmn
    rw [ite_eq_left rfl]
    have h0 := hasIntervalTotalColoring_completeBipartiteGraph_same_shift (s := 0) hm hm
    rw [Nat.add_zero] at h0
    exact le_antisymm h0.colorable_totalGraph.chromaticNumber_le
      (add_two_le_chromaticNumber_totalGraph_completeBipartiteGraph_same hm)
  · rw [ite_eq_right hmn]
    have : Nonempty (Fin m ⊕ Fin n) := ⟨Sum.inl ⟨0, hm⟩⟩
    apply le_antisymm
    · rcases lt_or_gt_of_ne hmn with hlt | hgt
      · rw [max_eq_right (le_of_lt hlt)]
        exact (colorable_totalGraph_completeBipartiteGraph_of_lt hlt).chromaticNumber_le
      · rw [max_eq_left (le_of_lt hgt)]
        exact ((colorable_totalGraph_completeBipartiteGraph_of_lt hgt).of_hom
          (completeBipartiteGraphCommIso (Fin m) (Fin n)).totalGraph.toHom).chromaticNumber_le
    · have hlo :=
        (completeBipartiteGraph (Fin m) (Fin n)).maxDegree_add_one_le_chromaticNumber_totalGraph
      rw [maxDegree_completeBipartiteGraph hm hn] at hlo
      exact_mod_cast hlo

/-- Every complete bipartite graph $K_{m, n}$ ($m, n \ge 1$) is interval total colorable
($K_{m, n} \in \mathcal{T}$). -/
theorem isIntervalTotalColorable_completeBipartiteGraph {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    IsIntervalTotalColorable (completeBipartiteGraph (Fin m) (Fin n)) := by
  by_cases hm2 : 2 ≤ m
  · exact (hasIntervalTotalColoring_completeBipartiteGraph_max_of_two_le_left
      hm2 hn).isIntervalTotalColorable
  · by_cases hn2 : 2 ≤ n
    · exact (isIntervalTotalColorable_iff_of_iso
        (completeBipartiteGraphCommIso (Fin n) (Fin m))).mp
        (hasIntervalTotalColoring_completeBipartiteGraph_max_of_two_le_left
          hn2 hm).isIntervalTotalColorable
    · have hm1 : m = 1 := by omega
      have hn1 : n = 1 := by omega
      subst hm1 hn1
      exact hasIntervalTotalColoring_completeBipartiteGraph_one_one_three.isIntervalTotalColorable

private lemma sum_subset_Icc_bounds {a n : ℕ} {S : Finset ℕ}
    (hsub : S ⊆ Icc a (a + n)) (hcard : #S = n) :
    n * a + n * (n - 1) / 2 ≤ ∑ x ∈ S, x ∧ ∑ x ∈ S, x ≤ n * a + n * (n + 1) / 2 := by
  have hsdiff_card : #(Icc a (a + n) \ S) = 1 := by
    rw [card_sdiff_of_subset hsub, Nat.card_Icc, hcard]; omega
  obtain ⟨z, hz⟩ := card_eq_one.mp hsdiff_card
  have hz_mem : z ∈ Icc a (a + n) :=
    (mem_sdiff.mp (hz ▸ mem_singleton_self z)).1
  have hz_bounds := mem_Icc.mp hz_mem
  have hpart : ∑ x ∈ S, x + z = ∑ x ∈ Icc a (a + n), x := by
    have h := sum_sdiff hsub (f := id)
    rw [hz, sum_singleton] at h; dsimp at h; omega
  have hsum_Icc : ∀ k : ℕ, 2 * ∑ x ∈ Icc a (a + k), x = (k + 1) * (2 * a + k) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have hinsert : Icc a (a + (k + 1)) = insert (a + k + 1) (Icc a (a + k)) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hinsert, sum_insert (by simp [mem_Icc]), Nat.mul_add, ih]; ring
  have h2S : 2 * (∑ x ∈ S, x) + 2 * z = (n + 1) * (2 * a + n) := by have := hsum_Icc n; omega
  have hmul1 : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  have hmul2 : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
    Nat.mul_div_cancel' (by simpa [Nat.mul_comm] using (Nat.even_mul_pred_self (n + 1)).two_dvd)
  refine ⟨?_, ?_⟩
  · have hlin : 2 * (n * a) + n * (n - 1) + 2 * z ≤ (n + 1) * (2 * a + n) := by
      cases n with
      | zero => simp; omega
      | succ k => simp only [Nat.add_sub_cancel]; nlinarith [hz_bounds.2]
    omega
  · have hlin : (n + 1) * (2 * a + n) ≤ 2 * (n * a) + n * (n + 1) + 2 * z := by
      nlinarith [hz_bounds.1]
    omega

private lemma left_edge_color_inj {m n t : ℕ}
    (C : (completeBipartiteGraph (Fin m) (Fin n)).totalGraph.Coloring (Fin t)) (i : Fin m) :
    Function.Injective (fun j : Fin n ↦
      (C (Sum.inr ⟨s(Sum.inl i, Sum.inr j),
        (completeBipartiteGraph (Fin m) (Fin n)).mem_edgeSet.mpr (bipAdj_inl_inr _ _)⟩)).val) := by
  intro j₁ j₂ heq; by_contra hne
  have hedge : (⟨s(Sum.inl i, Sum.inr j₁),
      (completeBipartiteGraph (Fin m) (Fin n)).mem_edgeSet.mpr (bipAdj_inl_inr _ _)⟩ :
      (completeBipartiteGraph (Fin m) (Fin n)).edgeSet) ≠
      ⟨s(Sum.inl i, Sum.inr j₂),
        (completeBipartiteGraph (Fin m) (Fin n)).mem_edgeSet.mpr (bipAdj_inl_inr _ _)⟩ := by
    intro h; rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, hj⟩ | ⟨hi, _⟩
    · exact hne (Sum.inr.inj hj)
    · exact Sum.inl_ne_inr hi
  exact C.valid (totalGraph_adj_inr_inr.mpr
    ⟨hedge, Sum.inl i, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩) (Fin.ext heq)

private theorem le_add_two_of_hasIntervalTotalColoring_completeBipartiteGraph_left
    {m' n' t : ℕ} (hn' : 0 < n')
    {C' : (completeBipartiteGraph (Fin m') (Fin n')).totalGraph.Coloring (Fin t)}
    (hC' : IsIntervalTotalColoring (completeBipartiteGraph (Fin m') (Fin n')) C')
    (i₀ i₁ : Fin m')
    (h0 : 0 ∈ closedStarSpectrum (completeBipartiteGraph (Fin m') (Fin n')) C' (Sum.inl i₀))
    (ht1 : t - 1 ∈ closedStarSpectrum (completeBipartiteGraph (Fin m') (Fin n')) C' (Sum.inl i₁)) :
    t ≤ m' + n' + 2 := by
  have hs0 := hC'.closedStarSpectrum_eq_Icc (Sum.inl i₀)
  have hs1 := hC'.closedStarSpectrum_eq_Icc (Sum.inl i₁)
  rw [degree_completeBipartiteGraph_inl] at hs0 hs1
  set a₀ := (closedStarSpectrum _ C' (Sum.inl i₀)).min' (closedStarSpectrum_nonempty _ C' _)
  set a₁ := (closedStarSpectrum _ C' (Sum.inl i₁)).min' (closedStarSpectrum_nonempty _ C' _)
  have ha0_eq : a₀ = 0 := by rw [hs0, mem_Icc] at h0; omega
  have ha1_hi : a₁ + n' < t := by
    have hmem : a₁ + n' ∈ closedStarSpectrum _ C' (Sum.inl i₁) := by rw [hs1, mem_Icc]; omega
    obtain hc | ⟨_, _, hc⟩ := mem_closedStarSpectrum.mp hmem <;> (rw [← hc]; exact (C' _).isLt)
  have ha1_ge : t - 1 ≤ a₁ + n' := by rw [hs1, mem_Icc] at ht1; exact ht1.2
  by_cases hsmall : t ≤ n' + 2
  · omega
  have ha1_eq : a₁ = t - 1 - n' := by omega
  let f₀ : Fin n' → ℕ := fun j ↦
    (C' (Sum.inr ⟨s(Sum.inl i₀, Sum.inr j),
      (completeBipartiteGraph (Fin m') (Fin n')).mem_edgeSet.mpr (bipAdj_inl_inr _ _)⟩)).val
  let f₁ : Fin n' → ℕ := fun j ↦
    (C' (Sum.inr ⟨s(Sum.inl i₁, Sum.inr j),
      (completeBipartiteGraph (Fin m') (Fin n')).mem_edgeSet.mpr (bipAdj_inl_inr _ _)⟩)).val
  have hf0_inj := left_edge_color_inj C' i₀
  have hf1_inj := left_edge_color_inj C' i₁
  have hf0_sub : univ.image f₀ ⊆ Icc 0 (0 + n') := by
    intro k hk; obtain ⟨j, _, rfl⟩ := mem_image.mp hk
    have hm0 : f₀ j ∈ closedStarSpectrum _ C' (Sum.inl i₀) :=
      mem_closedStarSpectrum.mpr (Or.inr ⟨Sum.inr j, bipAdj_inl_inr _ _, rfl⟩)
    rwa [hs0, ha0_eq] at hm0
  have hf1_sub : univ.image f₁ ⊆ Icc a₁ (a₁ + n') := by
    intro k hk; obtain ⟨j, _, rfl⟩ := mem_image.mp hk
    have hm1 : f₁ j ∈ closedStarSpectrum _ C' (Sum.inl i₁) :=
      mem_closedStarSpectrum.mpr (Or.inr ⟨Sum.inr j, bipAdj_inl_inr _ _, rfl⟩)
    rwa [hs1] at hm1
  have hb0 := (sum_subset_Icc_bounds hf0_sub
    (by rw [card_image_of_injective _ hf0_inj, card_univ, Fintype.card_fin])).2
  have hb1 := (sum_subset_Icc_bounds hf1_sub
    (by rw [card_image_of_injective _ hf1_inj, card_univ, Fintype.card_fin])).1
  rw [sum_image (fun x _ y _ h ↦ hf0_inj h)] at hb0
  rw [sum_image (fun x _ y _ h ↦ hf1_inj h)] at hb1
  have hstep : ∀ j : Fin n', f₁ j ≤ f₀ j + m' := by
    intro j
    have hsj := hC'.closedStarSpectrum_eq_Icc (Sum.inr j)
    rw [degree_completeBipartiteGraph_inr] at hsj
    have hm_0 : f₀ j ∈ closedStarSpectrum _ C' (Sum.inr j) :=
      mem_closedStarSpectrum.mpr (Or.inr ⟨Sum.inl i₀, bipAdj_inr_inl _ _,
        congrArg Fin.val (congrArg C' (congrArg Sum.inr (Subtype.ext Sym2.eq_swap)))⟩)
    have hm_1 : f₁ j ∈ closedStarSpectrum _ C' (Sum.inr j) :=
      mem_closedStarSpectrum.mpr (Or.inr ⟨Sum.inl i₁, bipAdj_inr_inl _ _,
        congrArg Fin.val (congrArg C' (congrArg Sum.inr (Subtype.ext Sym2.eq_swap)))⟩)
    rw [hsj, mem_Icc] at hm_0 hm_1
    omega
  have hsum_step : ∑ j : Fin n', f₁ j ≤ ∑ j : Fin n', (f₀ j + m') :=
    sum_le_sum fun j _ ↦ hstep j
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsum_step
  have htri : n' * (n' - 1) / 2 + n' = n' * (n' + 1) / 2 := by
    have h1 : 2 * (n' * (n' - 1) / 2) = n' * (n' - 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_pred_self n').two_dvd
    have h2 : 2 * (n' * (n' + 1) / 2) = n' * (n' + 1) :=
      Nat.mul_div_cancel'
        (by simpa [Nat.mul_comm] using (Nat.even_mul_pred_self (n' + 1)).two_dvd)
    have h3 : n' * (n' - 1) + 2 * n' = n' * (n' + 1) := by
      cases n' with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel]; ring
    omega
  have hmul_le : n' * a₁ ≤ n' * (m' + 1) := by
    rw [Nat.mul_zero, Nat.zero_add] at hb0
    change ∑ x, f₀ x ≤ _ at hb0
    change _ ≤ ∑ j, f₁ j at hb1
    have hrw : n' + n' * m' = n' * (m' + 1) := by ring
    omega
  have ha1_le : a₁ ≤ m' + 1 := Nat.le_of_mul_le_mul_left hmul_le hn'
  omega

private theorem le_add_two_of_hasIntervalTotalColoring_completeBipartiteGraph {m n t : ℕ}
    (hm : 0 < m) (hn : 0 < n)
    (h : HasIntervalTotalColoring (completeBipartiteGraph (Fin m) (Fin n)) t) :
    t ≤ m + n + 2 := by
  obtain ⟨C, hC⟩ := h
  have ht_pos := hC.pos
  have hopposite : ∀ (i : Fin m) (j : Fin n) {cL cR : ℕ}
      (hL : cL ∈ closedStarSpectrum (completeBipartiteGraph (Fin m) (Fin n)) C (Sum.inl i))
      (hR : cR ∈ closedStarSpectrum (completeBipartiteGraph (Fin m) (Fin n)) C (Sum.inr j)),
      cL ≤ m + n + cR ∧ cR ≤ m + n + cL := by
    intro i j cL cR hL hR
    have hsL := hC.closedStarSpectrum_eq_Icc (Sum.inl i)
    have hsR := hC.closedStarSpectrum_eq_Icc (Sum.inr j)
    rw [degree_completeBipartiteGraph_inl] at hsL
    rw [degree_completeBipartiteGraph_inr] at hsR
    let e : (completeBipartiteGraph (Fin m) (Fin n)).edgeSet :=
      ⟨s(Sum.inl i, Sum.inr j), (completeBipartiteGraph _ _).mem_edgeSet.mpr (bipAdj_inl_inr _ _)⟩
    have heL : (C (Sum.inr e)).val ∈ closedStarSpectrum _ C (Sum.inl i) :=
      mem_closedStarSpectrum.mpr (Or.inr ⟨Sum.inr j, bipAdj_inl_inr _ _, rfl⟩)
    have heR : (C (Sum.inr e)).val ∈ closedStarSpectrum _ C (Sum.inr j) :=
      mem_closedStarSpectrum.mpr (Or.inr ⟨Sum.inl i, bipAdj_inr_inl _ _,
        congrArg Fin.val (congrArg C (congrArg Sum.inr (Subtype.ext Sym2.eq_swap)))⟩)
    have hL' := hL; have heL' := heL; have hR' := hR; have heR' := heR
    rw [hsL, mem_Icc] at hL' heL'
    rw [hsR, mem_Icc] at hR' heR'
    omega
  obtain ⟨z₀, hz₀⟩ := hC.surjective ⟨0, ht_pos⟩
  have hex₀ : ∃ u : Fin m ⊕ Fin n,
      0 ∈ closedStarSpectrum (completeBipartiteGraph (Fin m) (Fin n)) C u := by
    rcases z₀ with u | ⟨e, he⟩
    · exact ⟨u, mem_closedStarSpectrum.mpr (Or.inl (congrArg Fin.val hz₀))⟩
    · induction e using Sym2.ind with | _ u w =>
      exact ⟨u, mem_closedStarSpectrum.mpr
        (Or.inr ⟨w, (completeBipartiteGraph _ _).mem_edgeSet.mp he, congrArg Fin.val hz₀⟩)⟩
  obtain ⟨z₁, hz₁⟩ := hC.surjective ⟨t - 1, Nat.sub_lt ht_pos Nat.one_pos⟩
  have hex₁ : ∃ v : Fin m ⊕ Fin n,
      t - 1 ∈ closedStarSpectrum (completeBipartiteGraph (Fin m) (Fin n)) C v := by
    rcases z₁ with v | ⟨e, he⟩
    · exact ⟨v, mem_closedStarSpectrum.mpr (Or.inl (congrArg Fin.val hz₁))⟩
    · induction e using Sym2.ind with | _ v w =>
      exact ⟨v, mem_closedStarSpectrum.mpr
        (Or.inr ⟨w, (completeBipartiteGraph _ _).mem_edgeSet.mp he, congrArg Fin.val hz₁⟩)⟩
  obtain ⟨i₀ | j₀, hu₀⟩ := hex₀ <;> obtain ⟨i₁ | j₁, hv₁⟩ := hex₁
  · exact le_add_two_of_hasIntervalTotalColoring_completeBipartiteGraph_left hn hC i₀ i₁ hu₀ hv₁
  · have := hopposite i₀ j₁ hu₀ hv₁; omega
  · have := hopposite i₁ j₀ hv₁ hu₀; omega
  · let f := completeBipartiteGraphCommIso (Fin n) (Fin m)
    have hC_comm := hC.pullback_iso f
    have hspec_eq : ∀ j : Fin n,
        closedStarSpectrum (completeBipartiteGraph (Fin n) (Fin m))
          (C.comp f.totalGraph.toHom) (Sum.inl j) =
        closedStarSpectrum (completeBipartiteGraph (Fin m) (Fin n)) C (Sum.inr j) := by
      intro j; ext k; simp only [mem_closedStarSpectrum]
      constructor
      · rintro (rfl | ⟨w, hadj, rfl⟩)
        · exact Or.inl rfl
        · refine Or.inr ⟨f w, f.map_rel_iff.mpr hadj, ?_⟩
          exact congrArg Fin.val (congrArg C (congrArg Sum.inr (Subtype.ext (by
            change s(Sum.inr j, f w) = s(Sum.inl j, w).map f
            simp [f, completeBipartiteGraphCommIso]))))
      · rintro (rfl | ⟨w, hadj, rfl⟩)
        · exact Or.inl rfl
        · refine Or.inr ⟨f.symm w, ?_, ?_⟩
          · have h := f.symm.map_rel_iff.mpr hadj
            simpa [f, completeBipartiteGraphCommIso] using h
          · exact congrArg Fin.val (congrArg C (congrArg Sum.inr (Subtype.ext (by
              change s(Sum.inl j, f.symm w).map f = s(Sum.inr j, w)
              simp [f, completeBipartiteGraphCommIso]))))
    rw [← hspec_eq j₀] at hu₀
    rw [← hspec_eq j₁] at hv₁
    have hle := le_add_two_of_hasIntervalTotalColoring_completeBipartiteGraph_left
      hm hC_comm j₀ j₁ hu₀ hv₁
    omega

/-- For any $m, n \ge 1$, the maximum interval total span of $K_{m, n}$ is $m + n + 1$ if
$m = n = 1$ and $m + n + 2$ otherwise. -/
theorem maxIntervalTotalSpan_completeBipartiteGraph {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    maxIntervalTotalSpan (completeBipartiteGraph (Fin m) (Fin n)) =
      if m = 1 ∧ n = 1 then m + n + 1 else m + n + 2 := by
  by_cases h11 : m = 1 ∧ n = 1
  · rcases h11 with ⟨rfl, rfl⟩
    rw [ite_eq_left ⟨rfl, rfl⟩]
    apply le_antisymm
    · have hmax := maxIntervalTotalSpan_le_card_add_card_edgeFinset
        hasIntervalTotalColoring_completeBipartiteGraph_one_one_three.isIntervalTotalColorable
      have hedge : #(completeBipartiteGraph (Fin 1) (Fin 1)).edgeFinset ≤ 1 := by
        have hsub : (completeBipartiteGraph (Fin 1) (Fin 1)).edgeFinset ⊆
            {s(Sum.inl 0, Sum.inr 0)} := by
          intro e he
          induction e using Sym2.ind with | _ u v =>
          have hadj := (completeBipartiteGraph (Fin 1) (Fin 1)).mem_edgeFinset.mp he
          rcases u with i | j <;> rcases v with i' | j' <;>
            simp [completeBipartiteGraph_adj] at hadj
          · rw [Subsingleton.elim i 0, Subsingleton.elim j' 0]; simp
          · rw [Subsingleton.elim j 0, Subsingleton.elim i' 0, Sym2.eq_swap]; simp
        exact le_trans (card_le_card hsub) (by simp)
      rw [Fintype.card_sum, Fintype.card_fin] at hmax
      omega
    · exact le_maxIntervalTotalSpan hasIntervalTotalColoring_completeBipartiteGraph_one_one_three
  · rw [ite_eq_right h11]
    apply le_antisymm
    · exact le_add_two_of_hasIntervalTotalColoring_completeBipartiteGraph hm hn
        (hasIntervalTotalColoring_maxIntervalTotalSpan
          (isIntervalTotalColorable_completeBipartiteGraph hm hn))
    · by_cases hm2 : 2 ≤ m
      · exact le_maxIntervalTotalSpan
          (hasIntervalTotalColoring_completeBipartiteGraph_max_of_two_le_left hm2 hn)
      · have hn2 : 2 ≤ n := by omega
        rw [Iso.maxIntervalTotalSpan_eq (completeBipartiteGraphCommIso (Fin m) (Fin n))]
        have hle := le_maxIntervalTotalSpan
          (hasIntervalTotalColoring_completeBipartiteGraph_max_of_two_le_left hn2 hm)
        omega

/-- For any $n \ge 1$, the complete balanced bipartite graph $K_{n, n}$ is interval total
colorable ($K_{n, n} \in \mathcal{T}$). -/
theorem isIntervalTotalColorable_completeBipartiteGraph_same {n : ℕ} (hn : 0 < n) :
    IsIntervalTotalColorable (completeBipartiteGraph (Fin n) (Fin n)) :=
  isIntervalTotalColorable_completeBipartiteGraph hn hn

/-- For any $n \ge 1$, the minimum interval total span of $K_{n, n}$ equals $n + 2$
(matching $\chi''(K_{n, n}) = n + 2$). -/
theorem minIntervalTotalSpan_completeBipartiteGraph_same {n : ℕ} (hn : 0 < n) :
    minIntervalTotalSpan (completeBipartiteGraph (Fin n) (Fin n)) = n + 2 := by
  apply le_antisymm
  · have h0 := hasIntervalTotalColoring_completeBipartiteGraph_same_shift (s := 0) hn hn
    rw [Nat.add_zero] at h0
    exact minIntervalTotalSpan_le h0
  · have hchi := chromaticNumber_totalGraph_le_minIntervalTotalSpan
      (isIntervalTotalColorable_completeBipartiteGraph_same hn)
    rw [chromaticNumber_totalGraph_completeBipartiteGraph hn hn, ite_eq_left rfl] at hchi
    exact_mod_cast hchi

/-- For any $n \ge 1$, $W_\tau(K_{n, n}) = 2n + 1$ if $n = 1$ and $2n + 2$ if $n \ge 2$. -/
theorem maxIntervalTotalSpan_completeBipartiteGraph_same {n : ℕ} (hn : 0 < n) :
    maxIntervalTotalSpan (completeBipartiteGraph (Fin n) (Fin n)) =
      if n = 1 then 2 * n + 1 else 2 * n + 2 := by
  rw [maxIntervalTotalSpan_completeBipartiteGraph hn hn]
  by_cases hn1 : n = 1
  · subst hn1; simp
  · rw [ite_eq_right (by omega), ite_eq_right hn1]; omega

/-- For any $n \ge 1$ and $t$ with $w_\tau(K_{n, n}) \le t \le W_\tau(K_{n, n})$, the complete
balanced bipartite graph $K_{n, n}$ admits an interval total $t$-coloring. -/
theorem hasIntervalTotalColoring_completeBipartiteGraph_same_of_le {n t : ℕ} (hn : 0 < n)
    (hlo : minIntervalTotalSpan (completeBipartiteGraph (Fin n) (Fin n)) ≤ t)
    (hhi : t ≤ maxIntervalTotalSpan (completeBipartiteGraph (Fin n) (Fin n))) :
    HasIntervalTotalColoring (completeBipartiteGraph (Fin n) (Fin n)) t := by
  rw [minIntervalTotalSpan_completeBipartiteGraph_same hn] at hlo
  rw [maxIntervalTotalSpan_completeBipartiteGraph_same hn] at hhi
  by_cases hn1 : n = 1
  · subst hn1
    have ht : t = 3 := by simp at hlo hhi; omega
    subst ht
    exact hasIntervalTotalColoring_completeBipartiteGraph_one_one_three
  · rw [ite_eq_right hn1] at hhi
    by_cases ht_top : t = 2 * n + 2
    · subst ht_top
      have hmax := hasIntervalTotalColoring_completeBipartiteGraph_max_of_two_le_left
        (m := n) (n := n) (by omega) hn
      have hrw : n + n + 2 = 2 * n + 2 := by ring
      rwa [hrw] at hmax
    · have hs_lt : t - (n + 2) < n := by omega
      have hsh := hasIntervalTotalColoring_completeBipartiteGraph_same_shift hn hs_lt
      have hrw : n + 2 + (t - (n + 2)) = t := by omega
      rwa [hrw] at hsh

end Theorem2And4And5

/-! ### Theorems 8 and 9: Minimum span of $K_{n, n \cdot l}$ and unbounded $w_\tau - \chi''$ -/

section Theorem8And9

/-- Explicit interval total $(n \cdot l + 1)$-coloring of $K_{n, n \cdot l}$ for $n \ge 1$ and
$l \ge 2$. -/
private theorem hasIntervalTotalColoring_completeBipartiteGraph_mul {n l : ℕ}
    (hn : 0 < n) (hl : 2 ≤ l) :
    HasIntervalTotalColoring (completeBipartiteGraph (Fin n) (Fin (n * l))) (n * l + 1) := by
  let vcL (_ : Fin n) : ℕ := n * l
  let vcR (j : Fin (n * l)) : ℕ := if j.val < n then n else n * (j.val / n) - 1
  let ec (i : Fin n) (j : Fin (n * l)) : ℕ := (i.val + j.val % n) % n + n * (j.val / n)
  have hdiv_lt : ∀ j : Fin (n * l), j.val / n < l := fun j ↦
    Nat.div_lt_of_lt_mul (by have hj : j.val < n * l := j.isLt; nlinarith)
  have hec_lt_nl : ∀ i j, ec i j < n * l := fun i j ↦ by
    dsimp [ec]
    have hrem := Nat.mod_lt (i.val + j.val % n) hn
    have hq := hdiv_lt j
    have hle : n * (j.val / n + 1) ≤ n * l := Nat.mul_le_mul_left n hq
    nlinarith
  let C := mkBipartiteTotalColoring (t := n * l + 1) vcL vcR ec
    (fun _ ↦ Nat.lt_succ_self _)
    (fun j ↦ by
      dsimp [vcR]; split_ifs with hj
      · nlinarith
      · have hq := hdiv_lt j; have hle : n * (j.val / n) ≤ n * l := Nat.mul_le_mul_left n hq.le
        omega)
    (fun i j ↦ Nat.lt_succ_of_lt (hec_lt_nl i j))
    (fun _ j ↦ by
      dsimp [vcL, vcR]; split_ifs with hj
      · nlinarith
      · have hq := hdiv_lt j
        have hpos : 1 ≤ j.val / n := (Nat.le_div_iff_mul_le hn).mpr (by omega)
        have hle : n * (j.val / n) ≤ n * l := Nat.mul_le_mul_left n hq.le
        have hn_pos : 1 ≤ n * (j.val / n) := Nat.mul_pos hn hpos
        omega)
    (fun i j ↦ (hec_lt_nl i j).ne')
    (fun i j ↦ by
      dsimp [vcR, ec]
      have hrem := Nat.mod_lt (i.val + j.val % n) hn
      split_ifs with hj
      · have hq0 : j.val / n = 0 := Nat.div_eq_of_lt hj
        rw [hq0, Nat.mul_zero, Nat.add_zero]; omega
      · have hpos : 1 ≤ j.val / n := (Nat.le_div_iff_mul_le hn).mpr (by omega)
        have hn_pos : 1 ≤ n * (j.val / n) := Nat.mul_pos hn hpos
        omega)
    (fun i j₁ j₂ hne hcol ↦ hne (Fin.ext (by
      dsimp [ec] at hcol
      have hr1 := Nat.mod_lt (i.val + j₁.val % n) hn
      have hr2 := Nat.mod_lt (i.val + j₂.val % n) hn
      -- `a₁ + n * q₁ = a₂ + n * q₂` with `a₁, a₂ < n` forces `q₁ = q₂` and `a₁ = a₂`:
      have hq_eq : j₁.val / n = j₂.val / n := by
        by_contra hq_ne
        rcases lt_or_gt_of_ne hq_ne with hlt | hgt
        · have hle : n * (j₁.val / n) + n ≤ n * (j₂.val / n) := by
            simpa [Nat.mul_add, Nat.mul_one] using Nat.mul_le_mul_left n hlt
          omega
        · have hle : n * (j₂.val / n) + n ≤ n * (j₁.val / n) := by
            simpa [Nat.mul_add, Nat.mul_one] using Nat.mul_le_mul_left n hgt
          omega
      have hrem_eq : (j₁.val % n + i.val) % n = (j₂.val % n + i.val) % n := by
        rw [hq_eq] at hcol
        simpa [Nat.add_comm] using Nat.add_right_cancel hcol
      have hmod_eq := mod_add_cancel_lt (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) i.isLt hrem_eq
      rw [← Nat.div_add_mod j₁.val n, ← Nat.div_add_mod j₂.val n, hq_eq, hmod_eq])))
    (fun i₁ i₂ j hne hcol ↦ hne (Fin.ext (by
      dsimp [ec] at hcol
      have hrem_eq := Nat.add_right_cancel hcol
      exact mod_add_cancel_lt i₁.isLt i₂.isLt (Nat.mod_lt _ hn) hrem_eq)))
  have hspecL : ∀ i : Fin n,
      closedStarSpectrum (completeBipartiteGraph (Fin n) (Fin (n * l))) C (Sum.inl i) =
        Icc 0 (n * l) := by
    intro i; apply eq_of_subset_of_card_le
    · intro k hk; rw [closedStarSpectrum_mkBipartite_inl] at hk; rw [mem_Icc]
      rcases hk with rfl | ⟨j, rfl⟩
      · exact ⟨Nat.zero_le _, le_rfl⟩
      · exact ⟨Nat.zero_le _, (hec_lt_nl i j).le⟩
    · rw [card_closedStarSpectrum, degree_completeBipartiteGraph_inl, Nat.card_Icc]; omega
  have hspecR : ∀ j : Fin (n * l),
      closedStarSpectrum (completeBipartiteGraph (Fin n) (Fin (n * l))) C (Sum.inr j) =
        if j.val < n then Icc 0 n else Icc (n * (j.val / n) - 1) (n * (j.val / n) + n - 1) := by
    intro j; apply eq_of_subset_of_card_le
    · intro k hk; rw [closedStarSpectrum_mkBipartite_inr] at hk
      rcases hk with rfl | ⟨i, rfl⟩
      · dsimp [vcR]; split_ifs with hj
        · rw [mem_Icc]; omega
        · have hpos : 1 ≤ j.val / n := (Nat.le_div_iff_mul_le hn).mpr (by omega)
          have hn_pos : 1 ≤ n * (j.val / n) := Nat.mul_pos hn hpos
          rw [mem_Icc]; omega
      · dsimp [ec]
        have hrem := Nat.mod_lt (i.val + j.val % n) hn
        split_ifs with hj
        · have hq0 : j.val / n = 0 := Nat.div_eq_of_lt hj
          rw [hq0, Nat.mul_zero, Nat.add_zero, mem_Icc]; omega
        · have hpos : 1 ≤ j.val / n := (Nat.le_div_iff_mul_le hn).mpr (by omega)
          have hn_pos : 1 ≤ n * (j.val / n) := Nat.mul_pos hn hpos
          rw [mem_Icc]; omega
    · rw [card_closedStarSpectrum, degree_completeBipartiteGraph_inr]
      split_ifs with hj
      · rw [Nat.card_Icc]; omega
      · have hpos : 1 ≤ j.val / n := (Nat.le_div_iff_mul_le hn).mpr (by omega)
        have hn_pos : 1 ≤ n * (j.val / n) := Nat.mul_pos hn hpos
        rw [Nat.card_Icc]; omega
  refine ⟨C, Nat.succ_pos _, ?_, ?_⟩
  · intro c
    exact exists_preimage_of_mem_closedStarSpectrum C (v := Sum.inl ⟨0, hn⟩)
      (by rw [hspecL, mem_Icc]; exact ⟨Nat.zero_le _, Nat.lt_succ_iff.mp c.isLt⟩)
  · rintro (i | j)
    · rw [hspecL i]; exact isNatInterval_Icc _ _
    · rw [hspecR j]; split_ifs <;> exact isNatInterval_Icc _ _

/-- For any $n, l \ge 1$, the minimum interval total span of $K_{n, n \cdot l}$ equals its total
chromatic number $\chi''(K_{n, n \cdot l})$ (in `ℕ∞`, and in `ℕ` as $n + 2$ if $l = 1$ and
$n \cdot l + 1$ if $l \ge 2$). -/
theorem minIntervalTotalSpan_completeBipartiteGraph_mul {n l : ℕ} (hn : 0 < n) (hl : 0 < l) :
    (minIntervalTotalSpan (completeBipartiteGraph (Fin n) (Fin (n * l))) : ℕ∞) =
      (completeBipartiteGraph (Fin n) (Fin (n * l))).totalGraph.chromaticNumber := by
  have hnl : 0 < n * l := Nat.mul_pos hn hl
  by_cases hl1 : l = 1
  · subst hl1
    -- `n * 1 = n`!
    have heq : n * 1 = n := Nat.mul_one n
    rw [heq, minIntervalTotalSpan_completeBipartiteGraph_same hn,
      chromaticNumber_totalGraph_completeBipartiteGraph hn hn, ite_eq_left rfl]
    norm_cast
  · have hl2 : 2 ≤ l := by omega
    have hne : n ≠ n * l := by nlinarith
    have hchi : (completeBipartiteGraph (Fin n) (Fin (n * l))).totalGraph.chromaticNumber =
        (n * l + 1 : ℕ∞) := by
      rw [chromaticNumber_totalGraph_completeBipartiteGraph hn hnl, ite_eq_right hne,
        max_eq_right (Nat.le_mul_of_pos_right n hl)]
      norm_cast
    rw [hchi]
    apply le_antisymm
    · exact_mod_cast minIntervalTotalSpan_le
        (hasIntervalTotalColoring_completeBipartiteGraph_mul hn hl2)
    · rw [← hchi]
      exact chromaticNumber_totalGraph_le_minIntervalTotalSpan
        (isIntervalTotalColorable_completeBipartiteGraph hn hnl)

/-- Explicit interval total colorable family $K_{n + l, 2n}$ with $n = l + 3$: for every $l \ge 1$,
$K_{2l + 3, 2l + 6} \in \mathcal{T}$, $\chi''(K_{2l + 3, 2l + 6}) = 2l + 7$, and
$w_\tau(K_{2l + 3, 2l + 6}) \ge 3l + 7$. -/
theorem le_sub_chromaticNumber_completeBipartiteGraph_family {l : ℕ} (hl : 0 < l) :
    let n := l + 3
    let G := completeBipartiteGraph (Fin (n + l)) (Fin (2 * n))
    IsIntervalTotalColorable G ∧
      G.totalGraph.chromaticNumber = (2 * n + 1 : ℕ∞) ∧
      2 * n + 1 + l ≤ minIntervalTotalSpan G := by
  intro n G
  have hnl_pos : 0 < n + l := by dsimp [n]; omega
  have h2n_pos : 0 < 2 * n := by dsimp [n]; omega
  have hlt_parts : n + l < 2 * n := by dsimp [n]; omega
  have hG_col : IsIntervalTotalColorable G :=
    isIntervalTotalColorable_completeBipartiteGraph hnl_pos h2n_pos
  have hchi : G.totalGraph.chromaticNumber = (2 * n + 1 : ℕ∞) := by
    rw [chromaticNumber_totalGraph_completeBipartiteGraph hnl_pos h2n_pos,
      ite_eq_right hlt_parts.ne, max_eq_right hlt_parts.le]
    norm_cast
  refine ⟨hG_col, hchi, ?_⟩
  -- Suppose `minIntervalTotalSpan G < 2 * n + 1 + l`, so `G` has an interval total `t`-coloring
  -- with `t ≤ 2 * n + l`:
  by_contra hlt_span
  push Not at hlt_span
  set t := minIntervalTotalSpan G
  obtain ⟨C, hC⟩ := hasIntervalTotalColoring_minIntervalTotalSpan hG_col
  have ht_ge : 2 * n + 1 ≤ t := by
    have hle := chromaticNumber_totalGraph_le_minIntervalTotalSpan hG_col
    rw [hchi] at hle
    exact_mod_cast hle
  have ht_le : t ≤ 2 * n + l := by omega
  -- Every vertex `v` of `G` has `Icc (n - 1) (n + l) ⊆ closedStarSpectrum G C v`
  -- (0-indexed version of `[n, n + l + 1]` in `main.tex` L424):
  -- Left vertices have degree `2 * n` (`|S[u]| = 2*n + 1`), right vertices have degree `n + l`
  -- (`|S[v]| = n + l + 1`)!
  have hmid_in_left : ∀ (i : Fin (n + l)) (c : ℕ), c ∈ Icc (n - 1) (n + l) →
      c ∈ closedStarSpectrum G C (Sum.inl i) := by
    intro i c hc
    have hsi := hC.closedStarSpectrum_eq_Icc (Sum.inl i)
    rw [degree_completeBipartiteGraph_inl] at hsi
    set aL := (closedStarSpectrum G C (Sum.inl i)).min' (closedStarSpectrum_nonempty G C _)
    have hmax_lt : aL + 2 * n < t := by
      have hm : aL + 2 * n ∈ closedStarSpectrum G C (Sum.inl i) := by rw [hsi, mem_Icc]; omega
      obtain h | ⟨_, _, h⟩ := mem_closedStarSpectrum.mp hm <;> (rw [← h]; exact (C _).isLt)
    rw [hsi, mem_Icc]
    rw [mem_Icc] at hc
    dsimp [n] at hc hmax_lt ht_le ⊢
    omega
  have hmid_in_right : ∀ (j : Fin (2 * n)) (c : ℕ), c ∈ Icc (n - 1) (n + l) →
      c ∈ closedStarSpectrum G C (Sum.inr j) := by
    intro j c hc
    have hsj := hC.closedStarSpectrum_eq_Icc (Sum.inr j)
    rw [degree_completeBipartiteGraph_inr] at hsj
    set aR := (closedStarSpectrum G C (Sum.inr j)).min' (closedStarSpectrum_nonempty G C _)
    have hmax_lt : aR + (n + l) < t := by
      have hm : aR + (n + l) ∈ closedStarSpectrum G C (Sum.inr j) := by rw [hsj, mem_Icc]; omega
      obtain h | ⟨_, _, h⟩ := mem_closedStarSpectrum.mp hm <;> (rw [← h]; exact (C _).isLt)
    rw [hsj, mem_Icc]
    rw [mem_Icc] at hc
    dsimp [n] at hc hmax_lt ht_le ⊢
    omega
  -- For each color `c ∈ Icc (n - 1) (n + l)` (`l + 2` colors total), how many right vertices
  -- `j : Fin (2 * n)` have vertex color `c`?
  -- Every left vertex `i : Fin (n + l)` has `c ∈ S[Sum.inl i]`, so at most `n + l` edges of `G`
  -- can have color `c`!
  -- Meanwhile, at each of the `2 * n` right vertices `j`, `c ∈ S[Sum.inr j]` means either
  -- `C (Sum.inl (Sum.inr j)).val = c` OR `j` is incident to an edge of color `c` (and each edge of
  -- color `c` has a UNIQUE right endpoint!).
  -- Hence at least `2 * n - (n + l) = n - l = 3` right vertices receive color `c`:
  have hright_count : ∀ c ∈ Icc (n - 1) (n + l),
      n - l ≤ #(univ.filter fun j : Fin (2 * n) ↦ (C (Sum.inl (Sum.inr j))).val = c) := by
    intro c hc
    let V_c := univ.filter fun j : Fin (2 * n) ↦ (C (Sum.inl (Sum.inr j))).val = c
    let N_c := univ.filter fun j : Fin (2 * n) ↦ (C (Sum.inl (Sum.inr j))).val ≠ c
    have hpart : #V_c + #N_c = 2 * n := by
      have hunion : V_c ∪ N_c = univ := by
        ext j; simp only [V_c, N_c, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact em _
      have hdisj : Disjoint V_c N_c :=
        disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
      have hcu := card_union_of_disjoint hdisj
      rw [hunion, card_univ, Fintype.card_fin] at hcu
      omega
    have hNc_map : ∀ j : {j // j ∈ N_c}, ∃ i : Fin (n + l),
        (C (Sum.inr ⟨s(Sum.inl i, Sum.inr j.1),
          G.mem_edgeSet.mpr (bipAdj_inl_inr _ _)⟩)).val = c := by
      intro ⟨j, hj⟩
      have hj_ne : (C (Sum.inl (Sum.inr j))).val ≠ c := (mem_filter.mp hj).2
      obtain hvc | ⟨w, hadj, hw⟩ := mem_closedStarSpectrum.mp (hmid_in_right j c hc)
      · exact False.elim (hj_ne hvc)
      · rcases w with i | j'
        · refine ⟨i, ?_⟩
          have hswap : (⟨s(Sum.inr j, Sum.inl i), G.mem_edgeSet.mpr hadj⟩ : G.edgeSet) =
              ⟨s(Sum.inl i, Sum.inr j), G.mem_edgeSet.mpr (bipAdj_inl_inr _ _)⟩ :=
            Subtype.ext Sym2.eq_swap
          rw [← hswap]; exact hw
        · simp [G, completeBipartiteGraph_adj] at hadj
    choose φ hφ using hNc_map
    have hφ_inj : Function.Injective φ := by
      intro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ heq
      ext1
      by_contra hne
      have hedge : (⟨s(Sum.inl (φ ⟨j₁, hj₁⟩), Sum.inr j₁), G.mem_edgeSet.mpr (bipAdj_inl_inr _ _)⟩ :
          G.edgeSet) ≠
          ⟨s(Sum.inl (φ ⟨j₁, hj₁⟩), Sum.inr j₂), G.mem_edgeSet.mpr (bipAdj_inl_inr _ _)⟩ := by
        intro h; rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, hj⟩ | ⟨hi, _⟩
        · exact hne (Sum.inr.inj hj)
        · exact Sum.inl_ne_inr hi
      have hc1 := hφ ⟨j₁, hj₁⟩
      have hc2 := hφ ⟨j₂, hj₂⟩
      rw [← heq] at hc2
      exact C.valid (totalGraph_adj_inr_inr.mpr
        ⟨hedge, Sum.inl (φ ⟨j₁, hj₁⟩), Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩)
        (Fin.ext (hc1.trans hc2.symm))
    have hNc_le : #N_c ≤ n + l := by
      have hcard := Fintype.card_le_of_injective φ hφ_inj
      simpa [Fintype.card_coe, Fintype.card_fin] using hcard
    change n - l ≤ #V_c
    omega
  have hsum_lo : ∑ c ∈ Icc (n - 1) (n + l), (n - l) ≤
      ∑ c ∈ Icc (n - 1) (n + l),
        #(univ.filter fun j : Fin (2 * n) ↦ (C (Sum.inl (Sum.inr j))).val = c) :=
    sum_le_sum fun c hc ↦ hright_count c hc
  rw [sum_const, Nat.card_Icc, smul_eq_mul] at hsum_lo
  have hsum_hi : (∑ c ∈ Icc (n - 1) (n + l),
      #(univ.filter fun j : Fin (2 * n) ↦ (C (Sum.inl (Sum.inr j))).val = c)) ≤ 2 * n := by
    rw [← card_biUnion
      (fun c₁ _ c₂ _ hne ↦ disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2))]
    exact le_trans (card_le_card (subset_univ _)) (by rw [card_univ, Fintype.card_fin])
  have hn_def : n = l + 3 := rfl
  have h1 : n + l + 1 - (n - 1) = l + 2 := by omega
  have h2 : n - l = 3 := by omega
  rw [h1, h2] at hsum_lo
  omega

/-- For any $l \ge 1$, there exists a finite graph $G \in \mathcal{T}$ whose minimum interval total
span exceeds its total chromatic number by at least $l$. -/
theorem exists_isIntervalTotalColorable_sub_chromaticNumber_ge {l : ℕ} (hl : 0 < l) :
    ∃ (m n : ℕ), 0 < m ∧ 0 < n ∧
      IsIntervalTotalColorable (completeBipartiteGraph (Fin m) (Fin n)) ∧
      (completeBipartiteGraph (Fin m) (Fin n)).totalGraph.chromaticNumber + (l : ℕ∞) ≤
        (minIntervalTotalSpan (completeBipartiteGraph (Fin m) (Fin n)) : ℕ∞) := by
  obtain ⟨hcol, hchi, hspan⟩ := le_sub_chromaticNumber_completeBipartiteGraph_family hl
  refine ⟨(l + 3) + l, 2 * (l + 3), by omega, by omega, hcol, ?_⟩
  rw [hchi]
  exact_mod_cast hspan

/-- Concrete intended-domain evaluation on $K_{3, 6}$ ($n = 3, l = 2$):
$\chi''(K_{3, 6}) = 7$, $w_\tau(K_{3, 6}) = 7$, and $W_\tau(K_{3, 6}) = 11$. -/
theorem completeBipartiteGraph_three_six_spans :
    (completeBipartiteGraph (Fin 3) (Fin 6)).totalGraph.chromaticNumber = 7 ∧
      minIntervalTotalSpan (completeBipartiteGraph (Fin 3) (Fin 6)) = 7 ∧
      maxIntervalTotalSpan (completeBipartiteGraph (Fin 3) (Fin 6)) = 11 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [chromaticNumber_totalGraph_completeBipartiteGraph (by decide) (by decide)]
    decide
  · have hmul := minIntervalTotalSpan_completeBipartiteGraph_mul (n := 3) (l := 2)
      (by decide) (by decide)
    have hchi : (completeBipartiteGraph (Fin 3) (Fin (3 * 2))).totalGraph.chromaticNumber = 7 := by
      rw [chromaticNumber_totalGraph_completeBipartiteGraph (by decide) (by decide)]
      decide
    rw [hchi] at hmul
    exact_mod_cast hmul
  · rw [maxIntervalTotalSpan_completeBipartiteGraph (by decide) (by decide)]
    decide

end Theorem8And9

end Papers.arxiv_1408_2317
