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
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph

/-!
# Coordinate Lifts and Edge-Span Upper Bound on Hypercubes

This module develops the inductive coordinate-step coloring lifts on `SimpleGraph.hypercubeGraph`
and the Petrosyan–Khachatrian–Tananyan interval edge-coloring span bound
$W(Q_m) \le m(m + 1) / 2$ used in Section 3 of `arXiv:1408.2317v1`.

## Main declarations

- `Papers.«arxiv-1408.2317».colorable_totalGraph_hypercubeGraph_succ`: lifts a $k$-total-coloring of
  $Q_n$ ($2 \le k$) to a $(k + 1)$-total-coloring of $Q_{n + 1}$.
- `Papers.«arxiv-1408.2317».hasIntervalEdgeColoring_hypercubeGraph_succ_of_total`: lifts an interval
  total $t$-coloring of $Q_n$ to an interval edge $t$-coloring of $Q_{n + 1}$
  (`main.tex` lines 1156–1179).
- `Papers.«arxiv-1408.2317».hasIntervalTotalColoring_hypercubeGraph_succ_add_deg_add_two`: lifts an
  interval total $t$-coloring of $Q_n$ to an interval total $(t + n + 2)$-coloring of $Q_{n + 1}$.
- `Papers.«arxiv-1408.2317».hasIntervalTotalColoring_hypercubeGraph_succ_add_two`: lifts an interval
  total $t$-coloring of $Q_n$ to an interval total $(t + 2)$-coloring of $Q_{n + 1}$.
- `Papers.«arxiv-1408.2317».le_div_two_of_hasIntervalEdgeColoring_hypercubeGraph`: proves that every
  interval edge $t$-coloring of $Q_m$ satisfies $t \le m(m + 1) / 2$
  (Petrosyan–Khachatrian–Tananyan 2013, cited at `main.tex` lines 1134–1135, 1180).

## Source correspondence

- Coordinate total-to-edge lift (`main.tex` lines 1156–1180):
  `hasIntervalEdgeColoring_hypercubeGraph_succ_of_total`,
  `le_div_two_of_hasIntervalEdgeColoring_hypercubeGraph`.
- Inductive hypercube interval-total spectrum lifts (Theorem 7 prerequisites):
  `colorable_totalGraph_hypercubeGraph_succ`,
  `hasIntervalTotalColoring_hypercubeGraph_succ_add_deg_add_two`,
  `hasIntervalTotalColoring_hypercubeGraph_succ_add_two`.
-/

@[expose] public section

namespace Papers.arxiv_1408_2317

open Finset SimpleGraph

section BridgesAndLifts

private lemma adj_finCons_tail {n : ℕ} {x y : Fin (n + 1) → Bool}
    (hadj : (hypercubeGraph (n + 1)).Adj x y) (h0 : x 0 = y 0) :
    (hypercubeGraph n).Adj (Fin.tail x) (Fin.tail y) := by
  obtain ⟨i, hne, heq⟩ := hadj
  have hi0 : i ≠ 0 := fun h ↦ hne (h ▸ h0)
  refine ⟨i.pred hi0, ?_, fun j hj ↦ ?_⟩
  · simpa [Fin.tail, Fin.succ_pred] using hne
  · exact heq j.succ fun h ↦ hj (Fin.succ_injective _ (h.trans (Fin.succ_pred i hi0).symm))

private lemma tail_eq_of_adj_ne_zero {n : ℕ} {x y : Fin (n + 1) → Bool}
    (hadj : (hypercubeGraph (n + 1)).Adj x y) (h0 : x 0 ≠ y 0) :
    Fin.tail x = Fin.tail y := by
  obtain ⟨i, _, heq⟩ := hadj
  by_cases hi : i = 0
  · subst hi
    ext j
    exact heq j.succ (Fin.succ_ne_zero j)
  · exact False.elim (h0 (heq 0 (Ne.symm hi)))

private lemma adj_hypercubeGraph_succ_iff {n : ℕ} {x y : Fin (n + 1) → Bool} :
    (hypercubeGraph (n + 1)).Adj x y ↔
      (x 0 = y 0 ∧ (hypercubeGraph n).Adj (Fin.tail x) (Fin.tail y)) ∨
        (x 0 ≠ y 0 ∧ Fin.tail x = Fin.tail y) := by
  constructor
  · intro hadj
    by_cases h0 : x 0 = y 0
    · exact Or.inl ⟨h0, adj_finCons_tail hadj h0⟩
    · exact Or.inr ⟨h0, tail_eq_of_adj_ne_zero hadj h0⟩
  · rintro (⟨h0, i, hne, heq⟩ | ⟨h0, htail⟩)
    · refine ⟨i.succ, hne, ?_⟩
      refine Fin.cases (fun _ ↦ h0) (fun j hj ↦ heq j fun h ↦ hj (congrArg Fin.succ h))
    · refine ⟨0, h0, ?_⟩
      refine Fin.cases (fun h ↦ False.elim (h rfl)) (fun j _ ↦ congrFun htail j)

private lemma tail_edge_ne_of_head_eq {n : ℕ} {x y₁ y₂ : Fin (n + 1) → Bool}
    (hne : y₁ ≠ y₂) (h0 : y₁ 0 = y₂ 0)
    (ha₁ : (hypercubeGraph n).Adj (Fin.tail x) (Fin.tail y₁))
    (ha₂ : (hypercubeGraph n).Adj (Fin.tail x) (Fin.tail y₂)) :
    (⟨s(Fin.tail x, Fin.tail y₁), (hypercubeGraph n).mem_edgeSet.mpr ha₁⟩ :
      (hypercubeGraph n).edgeSet) ≠
      ⟨s(Fin.tail x, Fin.tail y₂), (hypercubeGraph n).mem_edgeSet.mpr ha₂⟩ := by
  have hne_tail : Fin.tail y₁ ≠ Fin.tail y₂ := fun ht ↦ hne (by
    ext i; refine Fin.cases h0 (fun j ↦ congrFun ht j) i)
  intro he
  rcases Sym2.eq_iff.mp (congrArg Subtype.val he) with ⟨_, hty⟩ | ⟨_, htx⟩
  · exact hne_tail hty
  · exact (hypercubeGraph n).loopless.irrefl _ (htx ▸ ha₁)

private lemma hypercube_lift_dite_symm {n : ℕ} {α : Type*}
    (f : Bool → (hypercubeGraph n).edgeSet → α) (g : (Fin n → Bool) → α)
    {x y : Fin (n + 1) → Bool} (hadj : (hypercubeGraph (n + 1)).Adj x y) :
    (if h0 : x 0 = y 0 ∧ (hypercubeGraph n).Adj (Fin.tail x) (Fin.tail y) then
      f (x 0) ⟨s(Fin.tail x, Fin.tail y), (hypercubeGraph n).mem_edgeSet.mpr h0.2⟩
    else g (Fin.tail x)) =
    (if h0 : y 0 = x 0 ∧ (hypercubeGraph n).Adj (Fin.tail y) (Fin.tail x) then
      f (y 0) ⟨s(Fin.tail y, Fin.tail x), (hypercubeGraph n).mem_edgeSet.mpr h0.2⟩
    else g (Fin.tail y)) := by
  rcases adj_hypercubeGraph_succ_iff.mp hadj with h1 | h1
  · have hyx : y 0 = x 0 ∧ (hypercubeGraph n).Adj (Fin.tail y) (Fin.tail x) :=
      ⟨h1.1.symm, h1.2.symm⟩
    rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true hyx)]
    have he : (⟨s(Fin.tail x, Fin.tail y), (hypercubeGraph n).mem_edgeSet.mpr h1.2⟩ :
        (hypercubeGraph n).edgeSet) =
        ⟨s(Fin.tail y, Fin.tail x), (hypercubeGraph n).mem_edgeSet.mpr hyx.2⟩ :=
      Subtype.ext Sym2.eq_swap
    exact congr_arg₂ f h1.1 he
  · have hn1 : ¬(x 0 = y 0 ∧ (hypercubeGraph n).Adj (Fin.tail x) (Fin.tail y)) :=
      fun hc ↦ h1.1 hc.1
    have hn2 : ¬(y 0 = x 0 ∧ (hypercubeGraph n).Adj (Fin.tail y) (Fin.tail x)) :=
      fun hc ↦ h1.1 hc.1.symm
    rw [dite_eq_right_of_eq_false (eq_false hn1), dite_eq_right_of_eq_false (eq_false hn2), h1.2]

private lemma adj_finCons_same {n : ℕ} (b : Bool) {u w : Fin n → Bool}
    (h : (hypercubeGraph n).Adj u w) :
    (hypercubeGraph (n + 1)).Adj
      (Fin.cons (α := fun _ ↦ Bool) b u) (Fin.cons (α := fun _ ↦ Bool) b w) :=
  adj_hypercubeGraph_succ_iff.mpr (Or.inl ⟨rfl, by
    have htu : Fin.tail (Fin.cons (α := fun _ ↦ Bool) b u) = u := by ext j; simp
    have htw : Fin.tail (Fin.cons (α := fun _ ↦ Bool) b w) = w := by ext j; simp
    rwa [htu, htw]⟩)

private lemma hypercube_lift_dite_finCons_same {n : ℕ} {α : Type*}
    (f : Bool → (hypercubeGraph n).edgeSet → α) (g : (Fin n → Bool) → α)
    (b : Bool) {u w : Fin n → Bool} (h : (hypercubeGraph n).Adj u w) :
    (if h0 : (Fin.cons (α := fun _ ↦ Bool) b u) 0 = (Fin.cons (α := fun _ ↦ Bool) b w) 0 ∧
        (hypercubeGraph n).Adj
          (Fin.tail (Fin.cons (α := fun _ ↦ Bool) b u))
          (Fin.tail (Fin.cons (α := fun _ ↦ Bool) b w)) then
      f ((Fin.cons (α := fun _ ↦ Bool) b u) 0)
        ⟨s(Fin.tail (Fin.cons (α := fun _ ↦ Bool) b u),
            Fin.tail (Fin.cons (α := fun _ ↦ Bool) b w)),
          (hypercubeGraph n).mem_edgeSet.mpr h0.2⟩
    else g (Fin.tail (Fin.cons (α := fun _ ↦ Bool) b u))) =
      f b ⟨s(u, w), (hypercubeGraph n).mem_edgeSet.mpr h⟩ := by
  have htu : Fin.tail (Fin.cons (α := fun _ ↦ Bool) b u) = u := by ext j; simp
  have htw : Fin.tail (Fin.cons (α := fun _ ↦ Bool) b w) = w := by ext j; simp
  have hp : (Fin.cons (α := fun _ ↦ Bool) b u) 0 = (Fin.cons (α := fun _ ↦ Bool) b w) 0 ∧
      (hypercubeGraph n).Adj
        (Fin.tail (Fin.cons (α := fun _ ↦ Bool) b u))
        (Fin.tail (Fin.cons (α := fun _ ↦ Bool) b w)) :=
    ⟨rfl, by rwa [htu, htw]⟩
  rw [dite_eq_left_of_eq_true (eq_true hp)]
  exact congrArg (f b) (Subtype.ext (by simp [htu, htw]))

/-- Coordinate-step proper total-coloring lift on hypercubes: if $Q_n$ is $k$-total-colorable with
$2 \le k$, then $Q_{n + 1}$ is $(k + 1)$-total-colorable. -/
theorem colorable_totalGraph_hypercubeGraph_succ {n k : ℕ} (hk : 2 ≤ k)
    (hcol : (hypercubeGraph n).totalGraph.Colorable k) :
    (hypercubeGraph (n + 1)).totalGraph.Colorable (k + 1) := by
  obtain ⟨C⟩ := hcol
  let sh (b : Bool) (c : Fin k) : ℕ := if b = false then c.val else (c.val + 1) % k
  have hsh_lt (b : Bool) (c : Fin k) : sh b c < k := by
    dsimp [sh]
    split_ifs
    · exact c.isLt
    · exact Nat.mod_lt _ (by omega)
  have hsh_inj (b : Bool) {c₁ c₂ : Fin k} (heq : sh b c₁ = sh b c₂) : c₁ = c₂ := by
    dsimp [sh] at heq
    split_ifs at heq
    · exact Fin.ext heq
    · ext
      have h1 := c₁.isLt
      have h2 := c₂.isLt
      by_cases ht1 : c₁.val + 1 = k <;> by_cases ht2 : c₂.val + 1 = k
      · omega
      · rw [ht1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
      · rw [ht2, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
  have hsh_ne {b₁ b₂ : Bool} (hb : b₁ ≠ b₂) (c : Fin k) : sh b₁ c ≠ sh b₂ c := by
    dsimp [sh]
    have hlt := c.isLt
    cases b₁ <;> cases b₂
    · exact False.elim (hb rfl)
    · simp only [↓reduceIte, Bool.true_eq_false]
      by_cases ht : c.val + 1 = k
      · rw [ht, Nat.mod_self]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · simp only [Bool.true_eq_false, ↓reduceIte]
      by_cases ht : c.val + 1 = k
      · rw [ht, Nat.mod_self]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · exact False.elim (hb rfl)
  let vc (x : Fin (n + 1) → Bool) : ℕ := sh (x 0) (C (Sum.inl (Fin.tail x)))
  let ec (x y : Fin (n + 1) → Bool) : ℕ :=
    if h : x 0 = y 0 ∧ (hypercubeGraph n).Adj (Fin.tail x) (Fin.tail y) then
      sh (x 0) (C (Sum.inr ⟨s(Fin.tail x, Fin.tail y), (hypercubeGraph n).mem_edgeSet.mpr h.2⟩))
    else k
  refine ⟨mkTotalColoringSymm vc ec ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro x y _
    dsimp [ec]
    by_cases h : x 0 = y 0 ∧ (hypercubeGraph n).Adj (Fin.tail x) (Fin.tail y)
    · have hyx : y 0 = x 0 ∧ (hypercubeGraph n).Adj (Fin.tail y) (Fin.tail x) :=
        ⟨h.1.symm, h.2.symm⟩
      rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true hyx)]
      have hce : C (Sum.inr ⟨s(Fin.tail x, Fin.tail y), (hypercubeGraph n).mem_edgeSet.mpr h.2⟩) =
          C (Sum.inr ⟨s(Fin.tail y, Fin.tail x), (hypercubeGraph n).mem_edgeSet.mpr hyx.2⟩) := by
        apply congrArg C (congrArg Sum.inr _)
        ext1; exact Sym2.eq_swap
      rw [hce]
      exact congrArg (sh · _) h.1
    · have hyx : ¬(y 0 = x 0 ∧ (hypercubeGraph n).Adj (Fin.tail y) (Fin.tail x)) :=
        fun ⟨h1, h2⟩ ↦ h ⟨h1.symm, h2.symm⟩
      rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false hyx)]
  · intro x
    exact Nat.lt_succ_of_lt (hsh_lt _ _)
  · intro x y _
    dsimp [ec]
    split_ifs
    · exact Nat.lt_succ_of_lt (hsh_lt _ _)
    · omega
  · intro x y hadj hcol
    rcases adj_hypercubeGraph_succ_iff.mp hadj with ⟨h0, htail⟩ | ⟨h0, htail⟩
    · dsimp [vc] at hcol
      rw [h0] at hcol
      exact C.valid (totalGraph_adj_inl_inl.mpr htail) (hsh_inj (y 0) hcol)
    · dsimp [vc] at hcol
      rw [htail] at hcol
      exact hsh_ne h0 _ hcol
  · intro x y _ hcol
    dsimp [vc, ec] at hcol
    split_ifs at hcol with h
    · have hinj := hsh_inj (x 0) hcol
      exact C.valid (totalGraph_adj_inl_inr.mpr (Sym2.mem_mk_left (Fin.tail x) (Fin.tail y))) hinj
    · have hlt := hsh_lt (x 0) (C (Sum.inl (Fin.tail x)))
      omega
  · intro x y₁ y₂ hadj₁ hadj₂ hne hcol
    dsimp [ec] at hcol
    rcases adj_hypercubeGraph_succ_iff.mp hadj₁ with h1 | h1 <;>
      rcases adj_hypercubeGraph_succ_iff.mp hadj₂ with h2 | h2
    · rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)] at hcol
      have hinj := hsh_inj (x 0) hcol
      exact C.valid (totalGraph_adj_inr_inr.mpr
        ⟨tail_edge_ne_of_head_eq hne (h1.1.symm.trans h2.1) h1.2 h2.2, Fin.tail x,
          Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩) hinj
    · have hn2 : ¬(x 0 = y₂ 0 ∧ (hypercubeGraph n).Adj (Fin.tail x) (Fin.tail y₂)) :=
        fun hc ↦ h2.1 hc.1
      rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_right_of_eq_false (eq_false hn2)] at hcol
      have := hsh_lt (x 0) (C (Sum.inr ⟨s(Fin.tail x, Fin.tail y₁),
        (hypercubeGraph n).mem_edgeSet.mpr h1.2⟩)); omega
    · have hn1 : ¬(x 0 = y₁ 0 ∧ (hypercubeGraph n).Adj (Fin.tail x) (Fin.tail y₁)) :=
        fun hc ↦ h1.1 hc.1
      rw [dite_eq_right_of_eq_false (eq_false hn1), dite_eq_left_of_eq_true (eq_true h2)] at hcol
      have := hsh_lt (x 0) (C (Sum.inr ⟨s(Fin.tail x, Fin.tail y₂),
        (hypercubeGraph n).mem_edgeSet.mpr h2.2⟩)); omega
    · exfalso
      apply hne
      ext i
      refine Fin.cases ?_ (fun j ↦ (congrFun h1.2 j).symm.trans (congrFun h2.2 j)) i
      cases hx : x 0 <;> cases hy1 : y₁ 0 <;> cases hy2 : y₂ 0 <;> simp_all

/-- Total-to-edge lift from $Q_n$ to $Q_{n + 1}$: every interval total $t$-coloring $\varphi$ of
$Q_n$ induces an interval edge $t$-coloring $\psi$ of $Q_{n + 1}$ by copying edge colors inside each
facet $Q_{n + 1}^{(i)}$ and coloring each cross-edge $(0, \bar{\alpha})(1, \bar{\alpha})$ by
$\varphi(\bar{\alpha})$. -/
theorem hasIntervalEdgeColoring_hypercubeGraph_succ_of_total {n t : ℕ}
    (h : HasIntervalTotalColoring (hypercubeGraph n) t) :
    HasIntervalEdgeColoring (hypercubeGraph (n + 1)) t := by
  obtain ⟨C, hC⟩ := h
  let ec (x y : Fin (n + 1) → Bool) : ℕ :=
    if h0 : x 0 = y 0 ∧ (hypercubeGraph n).Adj (Fin.tail x) (Fin.tail y) then
      (C (Sum.inr ⟨s(Fin.tail x, Fin.tail y), (hypercubeGraph n).mem_edgeSet.mpr h0.2⟩)).val
    else
      (C (Sum.inl (Fin.tail x))).val
  have hec_symm : ∀ ⦃x y⦄, (hypercubeGraph (n + 1)).Adj x y → ec x y = ec y x := fun _ _ hadj ↦
    hypercube_lift_dite_symm (fun _ e' ↦ (C (Sum.inr e')).val) (fun u ↦ (C (Sum.inl u)).val) hadj
  have hec_lt : ∀ ⦃x y⦄, (hypercubeGraph (n + 1)).Adj x y → ec x y < t := by
    intro x y _
    dsimp [ec]
    split_ifs <;> exact (C _).isLt
  let ψ := mkEdgeLabelingSymm (G := hypercubeGraph (n + 1)) ec hec_symm hec_lt
  have hspec : ∀ x : Fin (n + 1) → Bool,
      edgeSpectrum (hypercubeGraph (n + 1)) ψ x =
        closedStarSpectrum (hypercubeGraph n) C (Fin.tail x) := by
    intro x
    ext k
    rw [mem_edgeSpectrum, mem_closedStarSpectrum]
    constructor
    · rintro ⟨y, hadj, rfl⟩
      rw [mkEdgeLabelingSymm_apply]
      rcases adj_hypercubeGraph_succ_iff.mp hadj with h1 | h1
      · right
        refine ⟨Fin.tail y, h1.2, ?_⟩
        dsimp [ec]; rw [dite_eq_left_of_eq_true (eq_true h1)]
      · left
        have hn1 : ¬(x 0 = y 0 ∧ (hypercubeGraph n).Adj (Fin.tail x) (Fin.tail y)) :=
          fun hc ↦ h1.1 hc.1
        dsimp [ec]; rw [dite_eq_right_of_eq_false (eq_false hn1)]
    · rintro (rfl | ⟨w, hadj_w, rfl⟩)
      · let y : Fin (n + 1) → Bool := Fin.cons (!x 0) (Fin.tail x)
        have hadj : (hypercubeGraph (n + 1)).Adj x y :=
          adj_hypercubeGraph_succ_iff.mpr (Or.inr ⟨by simp [y], by ext j; simp [y]⟩)
        refine ⟨y, hadj, ?_⟩
        rw [mkEdgeLabelingSymm_apply]
        have hn1 : ¬(x 0 = y 0 ∧ (hypercubeGraph n).Adj (Fin.tail x) (Fin.tail y)) :=
          fun hc ↦ by simp [y] at hc
        dsimp [ec]; rw [dite_eq_right_of_eq_false (eq_false hn1)]
      · let y : Fin (n + 1) → Bool := Fin.cons (x 0) w
        have htail_y : Fin.tail y = w := by ext j; simp [y]
        have hp : x 0 = y 0 ∧ (hypercubeGraph n).Adj (Fin.tail x) (Fin.tail y) :=
          ⟨rfl, htail_y ▸ hadj_w⟩
        have hadj : (hypercubeGraph (n + 1)).Adj x y :=
          adj_hypercubeGraph_succ_iff.mpr (Or.inl hp)
        refine ⟨y, hadj, ?_⟩
        rw [mkEdgeLabelingSymm_apply]
        dsimp [ec]; rw [dite_eq_left_of_eq_true (eq_true hp)]
        apply congrArg Fin.val (congrArg C (congrArg Sum.inr _))
        ext1; dsimp; rw [htail_y]
  refine ⟨ψ, hC.pos, ?_, ?_, fun x ↦ by rw [hspec x]; exact hC.interval (Fin.tail x)⟩
  · rw [isProperEdgeColoring_iff_forall_adj]
    intro x y₁ y₂ hadj₁ hadj₂ hcol
    have hval : (ψ ⟨s(x, y₁), (hypercubeGraph (n + 1)).mem_edgeSet.mpr hadj₁⟩).val =
        (ψ ⟨s(x, y₂), (hypercubeGraph (n + 1)).mem_edgeSet.mpr hadj₂⟩).val := congrArg Fin.val hcol
    rw [mkEdgeLabelingSymm_apply, mkEdgeLabelingSymm_apply] at hval
    dsimp [ec] at hval
    rcases adj_hypercubeGraph_succ_iff.mp hadj₁ with h1 | h1 <;>
      rcases adj_hypercubeGraph_succ_iff.mp hadj₂ with h2 | h2
    · rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)] at hval
      by_contra hne
      exact C.valid (totalGraph_adj_inr_inr.mpr
        ⟨tail_edge_ne_of_head_eq hne (h1.1.symm.trans h2.1) h1.2 h2.2, Fin.tail x,
          Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩) (Fin.ext hval)
    · have hn2 : ¬(x 0 = y₂ 0 ∧ (hypercubeGraph n).Adj (Fin.tail x) (Fin.tail y₂)) :=
        fun hc ↦ h2.1 hc.1
      rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_right_of_eq_false (eq_false hn2)] at hval
      exact False.elim (C.valid (totalGraph_adj_inl_inr.mpr
        (Sym2.mem_mk_left (Fin.tail x) (Fin.tail y₁))) (Fin.ext hval.symm))
    · have hn1 : ¬(x 0 = y₁ 0 ∧ (hypercubeGraph n).Adj (Fin.tail x) (Fin.tail y₁)) :=
        fun hc ↦ h1.1 hc.1
      rw [dite_eq_right_of_eq_false (eq_false hn1), dite_eq_left_of_eq_true (eq_true h2)] at hval
      exact False.elim (C.valid (totalGraph_adj_inl_inr.mpr
        (Sym2.mem_mk_left (Fin.tail x) (Fin.tail y₂))) (Fin.ext hval))
    · ext i
      refine Fin.cases ?_ (fun j ↦ (congrFun h1.2 j).symm.trans (congrFun h2.2 j)) i
      cases hx : x 0 <;> cases hy1 : y₁ 0 <;> cases hy2 : y₂ 0 <;> simp_all
  · intro c
    obtain ⟨v | ⟨e, he⟩, hce⟩ := hC.surjective c
    · let x : Fin (n + 1) → Bool := Fin.cons false v
      let y : Fin (n + 1) → Bool := Fin.cons true v
      have hadj : (hypercubeGraph (n + 1)).Adj x y :=
        adj_hypercubeGraph_succ_iff.mpr (Or.inr ⟨by simp [x, y], by ext j; simp [x, y]⟩)
      refine ⟨⟨s(x, y), (hypercubeGraph (n + 1)).mem_edgeSet.mpr hadj⟩, Fin.ext ?_⟩
      rw [mkEdgeLabelingSymm_apply]
      have hn1 : ¬(x 0 = y 0 ∧ (hypercubeGraph n).Adj (Fin.tail x) (Fin.tail y)) :=
        fun hc ↦ by simp [x, y] at hc
      dsimp [ec]; rw [dite_eq_right_of_eq_false (eq_false hn1)]
      have htx : Fin.tail x = v := by ext j; simp [x]
      rw [htx, hce]
    · induction e using Sym2.ind with | _ u w =>
      have hadj_uw : (hypercubeGraph n).Adj u w := (hypercubeGraph n).mem_edgeSet.mp he
      have hadj := adj_finCons_same false hadj_uw
      refine ⟨⟨s(Fin.cons false u, Fin.cons false w),
        (hypercubeGraph (n + 1)).mem_edgeSet.mpr hadj⟩, Fin.ext ?_⟩
      rw [mkEdgeLabelingSymm_apply]
      exact (hypercube_lift_dite_finCons_same (fun _ e' ↦ (C (Sum.inr e')).val)
        (fun x ↦ (C (Sum.inl x)).val) false hadj_uw).trans (congrArg Fin.val hce)

/-- Shared coloring-surjectivity witness lookup from `closedStarSpectrum`: any color appearing in
the closed star of some vertex is realized by a vertex or edge of `G`, and under
`IsIntervalTotalColoring` on `Q_n` any interval coloring has `n + 1 ≤ t` and bounded `lo`. -/
private lemma hypercube_total_lo_bounds {n t : ℕ}
    {C : (hypercubeGraph n).totalGraph.Coloring (Fin t)}
    (hC : IsIntervalTotalColoring (hypercubeGraph n) C) :
    n + 1 ≤ t ∧
      ∀ v : Fin n → Bool,
        let lo := (closedStarSpectrum (hypercubeGraph n) C v).min'
          (closedStarSpectrum_nonempty _ C v)
        closedStarSpectrum (hypercubeGraph n) C v = Icc lo (lo + n) ∧ lo + n < t := by
  have ht_ge : n + 1 ≤ t := by
    let v₀ : Fin n → Bool := fun _ ↦ false
    have hcard := card_closedStarSpectrum (hypercubeGraph n) C v₀
    rw [degree_hypercubeGraph] at hcard
    have hmax_mem := (closedStarSpectrum (hypercubeGraph n) C v₀).max'_mem
      (closedStarSpectrum_nonempty _ C v₀)
    have hmax_lt : (closedStarSpectrum (hypercubeGraph n) C v₀).max'
        (closedStarSpectrum_nonempty _ C v₀) < t := by
      obtain hc | ⟨w, hadj, hc⟩ := mem_closedStarSpectrum.mp hmax_mem
      · rw [← hc]; exact (C _).isLt
      · rw [← hc]; exact (C _).isLt
    have hspan := (isNatInterval_iff_max_sub_min_add_one_eq_card
      (closedStarSpectrum_nonempty _ C v₀)).mp (hC.interval v₀)
    omega
  refine ⟨ht_ge, fun v ↦ ?_⟩
  have hspec : closedStarSpectrum (hypercubeGraph n) C v =
      Icc ((closedStarSpectrum (hypercubeGraph n) C v).min' (closedStarSpectrum_nonempty _ C v))
        ((closedStarSpectrum (hypercubeGraph n) C v).min'
          (closedStarSpectrum_nonempty _ C v) + n) := by
    simpa [degree_hypercubeGraph] using hC.closedStarSpectrum_eq_Icc v
  have hmem : (closedStarSpectrum (hypercubeGraph n) C v).min'
      (closedStarSpectrum_nonempty _ C v) + n ∈ closedStarSpectrum (hypercubeGraph n) C v := by
    let lo := (closedStarSpectrum (hypercubeGraph n) C v).min' (closedStarSpectrum_nonempty _ C v)
    change lo + n ∈ closedStarSpectrum (hypercubeGraph n) C v
    rw [hspec, mem_Icc]
    exact ⟨Nat.le_add_right lo n, le_rfl⟩
  have hlt : (closedStarSpectrum (hypercubeGraph n) C v).min'
      (closedStarSpectrum_nonempty _ C v) + n < t := by
    obtain hc | ⟨_, _, hc⟩ := mem_closedStarSpectrum.mp hmem
    · rw [← hc]; exact (C _).isLt
    · rw [← hc]; exact (C _).isLt
  exact ⟨hspec, hlt⟩

private lemma hypercube_exists_closedStar_eq {n t : ℕ}
    {C : (hypercubeGraph n).totalGraph.Coloring (Fin t)}
    (hC : IsIntervalTotalColoring (hypercubeGraph n) C) (k : ℕ) (hk : k < t) :
    ∃ v : Fin n → Bool, k ∈ closedStarSpectrum (hypercubeGraph n) C v := by
  obtain ⟨z, hz⟩ := hC.surjective ⟨k, hk⟩
  rcases z with v | ⟨e, he⟩
  · exact ⟨v, mem_closedStarSpectrum.mpr (Or.inl (congrArg Fin.val hz))⟩
  · induction e using Sym2.ind with | _ u w =>
    exact ⟨u, mem_closedStarSpectrum.mpr (Or.inr ⟨w, (hypercubeGraph n).mem_edgeSet.mp he,
      congrArg Fin.val hz⟩)⟩

private lemma hypercube_tail_edge_mem_closedStar {n t : ℕ}
    (C : (hypercubeGraph n).totalGraph.Coloring (Fin t))
    {x y : Fin (n + 1) → Bool} (h1 : x 0 = y 0 ∧ (hypercubeGraph n).Adj (Fin.tail x) (Fin.tail y)) :
    (C (Sum.inr ⟨s(Fin.tail x, Fin.tail y),
      (hypercubeGraph n).mem_edgeSet.mpr h1.2⟩)).val ∈
        closedStarSpectrum (hypercubeGraph n) C (Fin.tail x) :=
  mem_closedStarSpectrum.mpr (Or.inr ⟨Fin.tail y, h1.2, rfl⟩)

private lemma hypercube_succ_add_deg_add_two_spec {n t : ℕ}
    {C : (hypercubeGraph n).totalGraph.Coloring (Fin t)}
    (hC : IsIntervalTotalColoring (hypercubeGraph n) C) :
    let lo (v : Fin n → Bool) : ℕ :=
      (closedStarSpectrum (hypercubeGraph n) C v).min' (closedStarSpectrum_nonempty _ C v)
    let vc (x : Fin (n + 1) → Bool) : ℕ :=
      (C (Sum.inl (Fin.tail x))).val + (if x 0 = false then 0 else n + 2)
    let ec (x y : Fin (n + 1) → Bool) : ℕ :=
      if h0 : x 0 = y 0 ∧ (hypercubeGraph n).Adj (Fin.tail x) (Fin.tail y) then
        (C (Sum.inr ⟨s(Fin.tail x, Fin.tail y), (hypercubeGraph n).mem_edgeSet.mpr h0.2⟩)).val +
          (if x 0 = false then 0 else n + 2)
      else lo (Fin.tail x) + n + 1
    (∀ x, vc x < t + n + 2) ∧
    (∀ ⦃x y⦄, (hypercubeGraph (n + 1)).Adj x y → ec x y < t + n + 2) ∧
    (∀ ⦃x y⦄, (hypercubeGraph (n + 1)).Adj x y → vc x ≠ vc y) ∧
    (∀ ⦃x y⦄, (hypercubeGraph (n + 1)).Adj x y → vc x ≠ ec x y) ∧
    (∀ ⦃x y₁ y₂⦄, (hypercubeGraph (n + 1)).Adj x y₁ → (hypercubeGraph (n + 1)).Adj x y₂ →
      y₁ ≠ y₂ → ec x y₁ ≠ ec x y₂) := by
  have hbounds := (hypercube_total_lo_bounds hC).2
  intro lo vc ec
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x; dsimp [vc]; have := (C (Sum.inl (Fin.tail x))).isLt; split_ifs <;> omega
  · intro x y _; dsimp [ec]; split_ifs with h0
    · have := (C (Sum.inr ⟨s(Fin.tail x, Fin.tail y),
        (hypercubeGraph n).mem_edgeSet.mpr h0.2⟩)).isLt; omega
    · have := (C (Sum.inr ⟨s(Fin.tail x, Fin.tail y),
        (hypercubeGraph n).mem_edgeSet.mpr h0.2⟩)).isLt; omega
    · have := (hbounds (Fin.tail x)).2; dsimp [lo]; omega
  · intro x y hadj hcol; dsimp [vc] at hcol
    rcases adj_hypercubeGraph_succ_iff.mp hadj with ⟨h0, htail⟩ | ⟨h0, htail⟩
    · rw [h0] at hcol
      exact C.valid (totalGraph_adj_inl_inl.mpr htail) (Fin.ext (by split_ifs at hcol <;> omega))
    · rw [htail] at hcol
      have hmem : (C (Sum.inl (Fin.tail y))).val ∈ closedStarSpectrum (hypercubeGraph n) C
          (Fin.tail y) := mem_closedStarSpectrum.mpr (Or.inl rfl)
      rw [(hbounds (Fin.tail y)).1, mem_Icc] at hmem
      cases hx : x 0 <;> cases hy : y 0 <;> simp_all
  · intro x y hadj hcol; dsimp [vc, ec] at hcol
    rcases adj_hypercubeGraph_succ_iff.mp hadj with h1 | h1
    · rw [dite_eq_left_of_eq_true (eq_true h1)] at hcol
      have heq : (C (Sum.inl (Fin.tail x))).val = (C (Sum.inr ⟨s(Fin.tail x, Fin.tail y),
          (hypercubeGraph n).mem_edgeSet.mpr h1.2⟩)).val := by split_ifs at hcol <;> omega
      exact C.valid (totalGraph_adj_inl_inr.mpr (Sym2.mem_mk_left (Fin.tail x) (Fin.tail y)))
        (Fin.ext heq)
    · have hn1 : ¬(x 0 = y 0 ∧ (hypercubeGraph n).Adj (Fin.tail x) (Fin.tail y)) :=
        fun hc ↦ h1.1 hc.1
      rw [dite_eq_right_of_eq_false (eq_false hn1)] at hcol
      have hmem : (C (Sum.inl (Fin.tail x))).val ∈ closedStarSpectrum (hypercubeGraph n) C
          (Fin.tail x) := mem_closedStarSpectrum.mpr (Or.inl rfl)
      rw [(hbounds (Fin.tail x)).1, mem_Icc] at hmem
      dsimp [lo] at hcol; split_ifs at hcol <;> omega
  · intro x y₁ y₂ hadj₁ hadj₂ hne hcol; dsimp [ec] at hcol
    rcases adj_hypercubeGraph_succ_iff.mp hadj₁ with h1 | h1 <;>
      rcases adj_hypercubeGraph_succ_iff.mp hadj₂ with h2 | h2
    · rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)] at hcol
      have heq : (C (Sum.inr ⟨s(Fin.tail x, Fin.tail y₁),
          (hypercubeGraph n).mem_edgeSet.mpr h1.2⟩)).val = (C (Sum.inr ⟨s(Fin.tail x, Fin.tail y₂),
            (hypercubeGraph n).mem_edgeSet.mpr h2.2⟩)).val := by split_ifs at hcol <;> omega
      exact C.valid (totalGraph_adj_inr_inr.mpr
        ⟨tail_edge_ne_of_head_eq hne (h1.1.symm.trans h2.1) h1.2 h2.2, Fin.tail x,
          Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩) (Fin.ext heq)
    · have hn2 : ¬(x 0 = y₂ 0 ∧ (hypercubeGraph n).Adj (Fin.tail x) (Fin.tail y₂)) :=
        fun hc ↦ h2.1 hc.1
      rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_right_of_eq_false (eq_false hn2)] at hcol
      have hmem : (C (Sum.inr ⟨s(Fin.tail x, Fin.tail y₁),
          (hypercubeGraph n).mem_edgeSet.mpr h1.2⟩)).val ∈ closedStarSpectrum (hypercubeGraph n) C
          (Fin.tail x) := mem_closedStarSpectrum.mpr (Or.inr ⟨Fin.tail y₁, h1.2, rfl⟩)
      rw [(hbounds (Fin.tail x)).1, mem_Icc] at hmem
      dsimp [lo] at hcol; split_ifs at hcol <;> omega
    · have hn1 : ¬(x 0 = y₁ 0 ∧ (hypercubeGraph n).Adj (Fin.tail x) (Fin.tail y₁)) :=
        fun hc ↦ h1.1 hc.1
      rw [dite_eq_right_of_eq_false (eq_false hn1), dite_eq_left_of_eq_true (eq_true h2)] at hcol
      have hmem : (C (Sum.inr ⟨s(Fin.tail x, Fin.tail y₂),
          (hypercubeGraph n).mem_edgeSet.mpr h2.2⟩)).val ∈ closedStarSpectrum (hypercubeGraph n) C
          (Fin.tail x) := mem_closedStarSpectrum.mpr (Or.inr ⟨Fin.tail y₂, h2.2, rfl⟩)
      rw [(hbounds (Fin.tail x)).1, mem_Icc] at hmem
      dsimp [lo] at hcol; split_ifs at hcol <;> omega
    · apply hne; ext i
      refine Fin.cases ?_ (fun j ↦ (congrFun h1.2 j).symm.trans (congrFun h2.2 j)) i
      cases hx : x 0 <;> cases hy1 : y₁ 0 <;> cases hy2 : y₂ 0 <;> simp_all

/-- General `+(n + 2)` interval total lift from $Q_n$ to $Q_{n + 1}$: if $Q_n$ has an interval total
$t$-coloring, then $Q_{n + 1}$ has an interval total $(t + n + 2)$-coloring by keeping copy `false`
unchanged, shifting copy `true` by `+(n + 2)`, and coloring each cross-edge by `a(v) + n + 1`. -/
theorem hasIntervalTotalColoring_hypercubeGraph_succ_add_deg_add_two {n t : ℕ}
    (h : HasIntervalTotalColoring (hypercubeGraph n) t) :
    HasIntervalTotalColoring (hypercubeGraph (n + 1)) (t + n + 2) := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨ht_ge, hbounds⟩ := hypercube_total_lo_bounds hC
  let lo (v : Fin n → Bool) : ℕ :=
    (closedStarSpectrum (hypercubeGraph n) C v).min' (closedStarSpectrum_nonempty _ C v)
  let vc (x : Fin (n + 1) → Bool) : ℕ :=
    (C (Sum.inl (Fin.tail x))).val + (if x 0 = false then 0 else n + 2)
  let ec (x y : Fin (n + 1) → Bool) : ℕ :=
    if h0 : x 0 = y 0 ∧ (hypercubeGraph n).Adj (Fin.tail x) (Fin.tail y) then
      (C (Sum.inr ⟨s(Fin.tail x, Fin.tail y), (hypercubeGraph n).mem_edgeSet.mpr h0.2⟩)).val +
        (if x 0 = false then 0 else n + 2)
    else lo (Fin.tail x) + n + 1
  have hec_symm : ∀ ⦃x y⦄, (hypercubeGraph (n + 1)).Adj x y → ec x y = ec y x := fun _ _ hadj ↦
    hypercube_lift_dite_symm
      (fun b e' ↦ (C (Sum.inr e')).val + (if b = false then 0 else n + 2))
      (fun u ↦ lo u + n + 1) hadj
  obtain ⟨hvc_lt, hec_lt, hvv, hve, hee⟩ := hypercube_succ_add_deg_add_two_spec hC
  let C' := mkTotalColoringSymm vc ec hec_symm hvc_lt hec_lt hvv hve hee
  have hspec_C' : ∀ x : Fin (n + 1) → Bool,
      closedStarSpectrum (hypercubeGraph (n + 1)) C' x =
        if x 0 = false then Icc (lo (Fin.tail x)) (lo (Fin.tail x) + n + 1)
        else Icc (lo (Fin.tail x) + n + 1) (lo (Fin.tail x) + 2 * n + 2) := by
    intro x; apply eq_of_subset_of_card_le
    · intro k hk
      obtain rfl | ⟨y, hadj, rfl⟩ := mem_closedStarSpectrum.mp hk
      · rw [mkTotalColoringSymm_inl]
        have hmem : (C (Sum.inl (Fin.tail x))).val ∈
            closedStarSpectrum (hypercubeGraph n) C (Fin.tail x) :=
          mem_closedStarSpectrum.mpr (Or.inl rfl)
        rw [(hbounds (Fin.tail x)).1, mem_Icc] at hmem
        dsimp [vc, lo] at hmem ⊢; split_ifs <;> rw [mem_Icc] <;> omega
      · rw [mkTotalColoringSymm_inr]; dsimp [ec]
        rcases adj_hypercubeGraph_succ_iff.mp hadj with h1 | h1
        · rw [dite_eq_left_of_eq_true (eq_true h1)]
          have hmem := hypercube_tail_edge_mem_closedStar C h1
          rw [(hbounds (Fin.tail x)).1, mem_Icc] at hmem
          dsimp [lo] at hmem ⊢; split_ifs <;> rw [mem_Icc] <;> omega
        · have hn1 : ¬(x 0 = y 0 ∧ (hypercubeGraph n).Adj (Fin.tail x) (Fin.tail y)) :=
            fun hc ↦ h1.1 hc.1
          rw [dite_eq_right_of_eq_false (eq_false hn1)]; split_ifs <;> rw [mem_Icc] <;> omega
    · rw [card_closedStarSpectrum, degree_hypercubeGraph]
      split_ifs <;> rw [Nat.card_Icc] <;> omega
  refine ⟨C', by omega, ?_, fun x ↦ by
    rw [hspec_C' x]; split_ifs <;> exact isNatInterval_Icc _ _⟩
  intro c
  have hpos := hC.pos
  by_cases hlt : c.val < t
  · obtain ⟨v | ⟨e, he⟩, hce⟩ := hC.surjective ⟨c.val, hlt⟩
    · refine ⟨Sum.inl (Fin.cons (α := fun _ ↦ Bool) false v), Fin.ext ?_⟩
      rw [mkTotalColoringSymm_inl]; dsimp [vc]
      have htv : Fin.tail (Fin.cons (α := fun _ ↦ Bool) false v) = v := by ext j; simp
      rw [htv]; simpa using congrArg Fin.val hce
    · induction e using Sym2.ind with | _ u w =>
      have hadj_uw : (hypercubeGraph n).Adj u w := (hypercubeGraph n).mem_edgeSet.mp he
      refine ⟨Sum.inr ⟨s(Fin.cons false u, Fin.cons false w),
        (hypercubeGraph (n + 1)).mem_edgeSet.mpr (adj_finCons_same false hadj_uw)⟩, Fin.ext ?_⟩
      rw [mkTotalColoringSymm_inr]
      exact (hypercube_lift_dite_finCons_same
        (fun b e' ↦ (C (Sum.inr e')).val + if b = false then 0 else n + 2)
        (fun x ↦ lo x + n + 1) false hadj_uw).trans (by simpa using congrArg Fin.val hce)
  · have hc_ge : n + 2 ≤ c.val ∨ c.val = t := by omega
    rcases hc_ge with hc_hi | hc_eq
    · obtain ⟨v | ⟨e, he⟩, hce⟩ := hC.surjective ⟨c.val - (n + 2), by omega⟩
      · refine ⟨Sum.inl (Fin.cons (α := fun _ ↦ Bool) true v), Fin.ext ?_⟩
        rw [mkTotalColoringSymm_inl]; dsimp [vc]
        have htv : Fin.tail (Fin.cons (α := fun _ ↦ Bool) true v) = v := by ext j; simp
        rw [htv]; have hv := congrArg Fin.val hce; dsimp at hv; omega
      · induction e using Sym2.ind with | _ u w =>
        have hadj_uw : (hypercubeGraph n).Adj u w := (hypercubeGraph n).mem_edgeSet.mp he
        refine ⟨Sum.inr ⟨s(Fin.cons true u, Fin.cons true w),
          (hypercubeGraph (n + 1)).mem_edgeSet.mpr (adj_finCons_same true hadj_uw)⟩, Fin.ext ?_⟩
        rw [mkTotalColoringSymm_inr]
        refine (hypercube_lift_dite_finCons_same
          (fun b e' ↦ (C (Sum.inr e')).val + if b = false then 0 else n + 2)
          (fun x ↦ lo x + n + 1) true hadj_uw).trans ?_
        have hv := congrArg Fin.val hce; dsimp at hv ⊢; omega
    · obtain ⟨v, hv_mem⟩ := hypercube_exists_closedStar_eq hC (t - 1) (by omega)
      rw [(hbounds v).1, mem_Icc] at hv_mem
      have hlo_eq : lo v + n = t - 1 := by have := (hbounds v).2; dsimp [lo] at hv_mem ⊢; omega
      let x : Fin (n + 1) → Bool := Fin.cons false v
      let y : Fin (n + 1) → Bool := Fin.cons true v
      have hadj : (hypercubeGraph (n + 1)).Adj x y :=
        adj_hypercubeGraph_succ_iff.mpr (Or.inr ⟨by simp [x, y], by ext j; simp [x, y]⟩)
      refine ⟨Sum.inr ⟨s(x, y), (hypercubeGraph (n + 1)).mem_edgeSet.mpr hadj⟩, Fin.ext ?_⟩
      rw [mkTotalColoringSymm_inr]
      have hn1 : ¬(x 0 = y 0 ∧ (hypercubeGraph n).Adj (Fin.tail x) (Fin.tail y)) :=
        fun hc ↦ by simp [x, y] at hc
      dsimp [ec]; rw [dite_eq_right_of_eq_false (eq_false hn1)]
      have htx : Fin.tail x = v := by ext j; simp [x]
      rw [htx]; omega

private lemma hypercube_par_ne {n : ℕ} {x y : Fin (n + 1) → Bool}
    (hadj : (hypercubeGraph (n + 1)).Adj x y) :
    #(univ.filter fun j ↦ x j = true) % 2 ≠ #(univ.filter fun j ↦ y j = true) % 2 := by
  obtain ⟨i, rfl⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hadj
  by_cases hxi : x i = false
  · have hins : (univ.filter fun j ↦ Function.update x i (!x i) j = true) =
        insert i (univ.filter fun j ↦ x j = true) := by
      ext j; by_cases hji : j = i <;> simp_all
    have hnotmem : i ∉ univ.filter fun j ↦ x j = true := by simp [hxi]
    rw [hins, card_insert_of_notMem hnotmem]; omega
  · have hxit : x i = true := Bool.eq_true_of_not_eq_false hxi
    have herase : (univ.filter fun j ↦ Function.update x i (!x i) j = true) =
        (univ.filter fun j ↦ x j = true).erase i := by
      ext j; by_cases hji : j = i <;> simp_all
    have hcard := card_erase_add_one (by simp [hxit] : i ∈ univ.filter fun j ↦ x j = true)
    rw [herase]; omega

private lemma hypercube_succ_add_two_spec {n t : ℕ}
    {C : (hypercubeGraph n).totalGraph.Coloring (Fin t)}
    (hC : IsIntervalTotalColoring (hypercubeGraph n) C) :
    let lo (v : Fin n → Bool) : ℕ :=
      (closedStarSpectrum (hypercubeGraph n) C v).min' (closedStarSpectrum_nonempty _ C v)
    let par (x : Fin (n + 1) → Bool) : ℕ := #(univ.filter fun j ↦ x j = true) % 2
    let vc (x : Fin (n + 1) → Bool) : ℕ :=
      if par x = 0 then lo (Fin.tail x) else lo (Fin.tail x) + n + 2
    let ec (x y : Fin (n + 1) → Bool) : ℕ :=
      if h0 : x 0 = y 0 ∧ (hypercubeGraph n).Adj (Fin.tail x) (Fin.tail y) then
        (C (Sum.inr ⟨s(Fin.tail x, Fin.tail y), (hypercubeGraph n).mem_edgeSet.mpr h0.2⟩)).val + 1
      else (C (Sum.inl (Fin.tail x))).val + 1
    (∀ x, vc x < t + 2) ∧
    (∀ ⦃x y⦄, (hypercubeGraph (n + 1)).Adj x y → ec x y < t + 2) ∧
    (∀ ⦃x y⦄, (hypercubeGraph (n + 1)).Adj x y → vc x ≠ vc y) ∧
    (∀ ⦃x y⦄, (hypercubeGraph (n + 1)).Adj x y → vc x ≠ ec x y) ∧
    (∀ ⦃x y₁ y₂⦄, (hypercubeGraph (n + 1)).Adj x y₁ → (hypercubeGraph (n + 1)).Adj x y₂ →
      y₁ ≠ y₂ → ec x y₁ ≠ ec x y₂) := by
  have hbounds := (hypercube_total_lo_bounds hC).2
  intro lo par vc ec
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x; dsimp [vc]; have := (hbounds (Fin.tail x)).2; dsimp [lo]; split_ifs <;> omega
  · intro x y _; dsimp [ec]; split_ifs with h0
    · have := (C (Sum.inr ⟨s(Fin.tail x, Fin.tail y),
        (hypercubeGraph n).mem_edgeSet.mpr h0.2⟩)).isLt; omega
    · have := (C (Sum.inl (Fin.tail x))).isLt; omega
  · intro x y hadj hcol
    have hpne := hypercube_par_ne hadj
    have hp_lt_x := Nat.mod_lt #(univ.filter fun j ↦ x j = true) (by decide : 0 < 2)
    have hp_lt_y := Nat.mod_lt #(univ.filter fun j ↦ y j = true) (by decide : 0 < 2)
    dsimp [vc, par] at hcol hpne ⊢
    rcases adj_hypercubeGraph_succ_iff.mp hadj with ⟨_, htail⟩ | ⟨_, htail⟩
    · have he_x : (C (Sum.inr ⟨s(Fin.tail x, Fin.tail y),
          (hypercubeGraph n).mem_edgeSet.mpr htail⟩)).val ∈
          closedStarSpectrum (hypercubeGraph n) C (Fin.tail x) :=
        mem_closedStarSpectrum.mpr (Or.inr ⟨Fin.tail y, htail, rfl⟩)
      have he_y : (C (Sum.inr ⟨s(Fin.tail x, Fin.tail y),
          (hypercubeGraph n).mem_edgeSet.mpr htail⟩)).val ∈
          closedStarSpectrum (hypercubeGraph n) C (Fin.tail y) := by
        rw [mem_closedStarSpectrum]
        refine Or.inr ⟨Fin.tail x, htail.symm, ?_⟩
        apply congrArg Fin.val (congrArg C (congrArg Sum.inr _)); ext1; exact Sym2.eq_swap
      rw [(hbounds (Fin.tail x)).1, mem_Icc] at he_x
      rw [(hbounds (Fin.tail y)).1, mem_Icc] at he_y
      dsimp [lo] at hcol; split_ifs at hcol <;> omega
    · rw [htail] at hcol; split_ifs at hcol <;> omega
  · intro x y hadj hcol; dsimp [vc, ec] at hcol
    rcases adj_hypercubeGraph_succ_iff.mp hadj with h1 | h1
    · rw [dite_eq_left_of_eq_true (eq_true h1)] at hcol
      have hmem := hypercube_tail_edge_mem_closedStar C h1
      rw [(hbounds (Fin.tail x)).1, mem_Icc] at hmem
      dsimp [lo] at hcol; split_ifs at hcol <;> omega
    · have hn1 : ¬(x 0 = y 0 ∧ (hypercubeGraph n).Adj (Fin.tail x) (Fin.tail y)) :=
        fun hc ↦ h1.1 hc.1
      rw [dite_eq_right_of_eq_false (eq_false hn1)] at hcol
      have hmem : (C (Sum.inl (Fin.tail x))).val ∈
          closedStarSpectrum (hypercubeGraph n) C (Fin.tail x) :=
        mem_closedStarSpectrum.mpr (Or.inl rfl)
      rw [(hbounds (Fin.tail x)).1, mem_Icc] at hmem
      dsimp [lo] at hcol; split_ifs at hcol <;> omega
  · intro x y₁ y₂ hadj₁ hadj₂ hne hcol; dsimp [ec] at hcol
    rcases adj_hypercubeGraph_succ_iff.mp hadj₁ with h1 | h1 <;>
      rcases adj_hypercubeGraph_succ_iff.mp hadj₂ with h2 | h2
    · rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)] at hcol
      exact C.valid (totalGraph_adj_inr_inr.mpr
        ⟨tail_edge_ne_of_head_eq hne (h1.1.symm.trans h2.1) h1.2 h2.2, Fin.tail x,
          Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩) (Fin.ext (by omega))
    · have hn2 : ¬(x 0 = y₂ 0 ∧ (hypercubeGraph n).Adj (Fin.tail x) (Fin.tail y₂)) :=
        fun hc ↦ h2.1 hc.1
      rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_right_of_eq_false (eq_false hn2)] at hcol
      exact C.valid (totalGraph_adj_inl_inr.mpr
        (Sym2.mem_mk_left (Fin.tail x) (Fin.tail y₁))) (Fin.ext (Nat.add_right_cancel hcol)).symm
    · have hn1 : ¬(x 0 = y₁ 0 ∧ (hypercubeGraph n).Adj (Fin.tail x) (Fin.tail y₁)) :=
        fun hc ↦ h1.1 hc.1
      rw [dite_eq_right_of_eq_false (eq_false hn1), dite_eq_left_of_eq_true (eq_true h2)] at hcol
      exact C.valid (totalGraph_adj_inl_inr.mpr
        (Sym2.mem_mk_left (Fin.tail x) (Fin.tail y₂))) (Fin.ext (Nat.add_right_cancel hcol))
    · apply hne; ext i
      refine Fin.cases ?_ (fun j ↦ (congrFun h1.2 j).symm.trans (congrFun h2.2 j)) i
      cases hx : x 0 <;> cases hy1 : y₁ 0 <;> cases hy2 : y₂ 0 <;> simp_all

/-- Bipartite `+2` interval total lift from $Q_n$ to $Q_{n + 1}$: if $Q_n$ has an interval total
$t$-coloring, then $Q_{n + 1}$ has an interval total $(t + 2)$-coloring by shifting all edge colors
and cross-edges to `C(...) + 1` and placing vertex colors at `lo(v)` or `lo(v) + n + 2` according to
Hamming parity. -/
theorem hasIntervalTotalColoring_hypercubeGraph_succ_add_two {n t : ℕ}
    (h : HasIntervalTotalColoring (hypercubeGraph n) t) :
    HasIntervalTotalColoring (hypercubeGraph (n + 1)) (t + 2) := by
  obtain ⟨C, hC⟩ := h
  have hbounds := (hypercube_total_lo_bounds hC).2
  let lo (v : Fin n → Bool) : ℕ :=
    (closedStarSpectrum (hypercubeGraph n) C v).min' (closedStarSpectrum_nonempty _ C v)
  let par (x : Fin (n + 1) → Bool) : ℕ := #(univ.filter fun j ↦ x j = true) % 2
  let vc (x : Fin (n + 1) → Bool) : ℕ :=
    if par x = 0 then lo (Fin.tail x) else lo (Fin.tail x) + n + 2
  let ec (x y : Fin (n + 1) → Bool) : ℕ :=
    if h0 : x 0 = y 0 ∧ (hypercubeGraph n).Adj (Fin.tail x) (Fin.tail y) then
      (C (Sum.inr ⟨s(Fin.tail x, Fin.tail y), (hypercubeGraph n).mem_edgeSet.mpr h0.2⟩)).val + 1
    else (C (Sum.inl (Fin.tail x))).val + 1
  have hec_symm : ∀ ⦃x y⦄, (hypercubeGraph (n + 1)).Adj x y → ec x y = ec y x := fun _ _ hadj ↦
    hypercube_lift_dite_symm
      (fun _ e' ↦ (C (Sum.inr e')).val + 1) (fun u ↦ (C (Sum.inl u)).val + 1) hadj
  obtain ⟨hvc_lt, hec_lt, hvv, hve, hee⟩ := hypercube_succ_add_two_spec hC
  let C' := mkTotalColoringSymm vc ec hec_symm hvc_lt hec_lt hvv hve hee
  have hspec_C' : ∀ x : Fin (n + 1) → Bool,
      closedStarSpectrum (hypercubeGraph (n + 1)) C' x =
        if par x = 0 then Icc (lo (Fin.tail x)) (lo (Fin.tail x) + n + 1)
        else Icc (lo (Fin.tail x) + 1) (lo (Fin.tail x) + n + 2) := by
    intro x; apply eq_of_subset_of_card_le
    · intro k hk
      obtain rfl | ⟨y, hadj, rfl⟩ := mem_closedStarSpectrum.mp hk
      · rw [mkTotalColoringSymm_inl]; dsimp [vc]; split_ifs <;> rw [mem_Icc] <;> omega
      · rw [mkTotalColoringSymm_inr]; dsimp [ec]
        rcases adj_hypercubeGraph_succ_iff.mp hadj with h1 | h1
        · rw [dite_eq_left_of_eq_true (eq_true h1)]
          have hmem := hypercube_tail_edge_mem_closedStar C h1
          rw [(hbounds (Fin.tail x)).1, mem_Icc] at hmem
          dsimp [lo] at hmem ⊢; split_ifs <;> rw [mem_Icc] <;> omega
        · have hn1 : ¬(x 0 = y 0 ∧ (hypercubeGraph n).Adj (Fin.tail x) (Fin.tail y)) :=
            fun hc ↦ h1.1 hc.1
          rw [dite_eq_right_of_eq_false (eq_false hn1)]
          have hmem : (C (Sum.inl (Fin.tail x))).val ∈
              closedStarSpectrum (hypercubeGraph n) C (Fin.tail x) :=
            mem_closedStarSpectrum.mpr (Or.inl rfl)
          rw [(hbounds (Fin.tail x)).1, mem_Icc] at hmem
          dsimp [lo] at hmem ⊢; split_ifs <;> rw [mem_Icc] <;> omega
    · rw [card_closedStarSpectrum, degree_hypercubeGraph]
      split_ifs <;> rw [Nat.card_Icc] <;> omega
  have hpos := hC.pos
  refine ⟨C', by omega, ?_, fun x ↦ by
    rw [hspec_C' x]; split_ifs <;> exact isNatInterval_Icc _ _⟩
  intro c
  by_cases hc0 : c.val = 0
  · obtain ⟨v, hv_mem⟩ := hypercube_exists_closedStar_eq hC 0 hpos
    rw [(hbounds v).1, mem_Icc] at hv_mem
    have hlo0 : lo v = 0 := by dsimp [lo] at hv_mem ⊢; omega
    let x0 : Fin (n + 1) → Bool := Fin.cons false v
    let x1 : Fin (n + 1) → Bool := Fin.cons true v
    have hadj : (hypercubeGraph (n + 1)).Adj x0 x1 :=
      adj_hypercubeGraph_succ_iff.mpr (Or.inr ⟨by simp [x0, x1], by ext j; simp [x0, x1]⟩)
    by_cases hp : par x0 = 0
    · refine ⟨Sum.inl x0, Fin.ext ?_⟩
      rw [mkTotalColoringSymm_inl]; dsimp [vc]
      have htx : Fin.tail x0 = v := by ext j; simp [x0]
      rw [ite_eq_left hp, htx, hlo0, hc0]
    · have hp1 : par x1 = 0 := by
        have hne := hypercube_par_ne hadj
        have := Nat.mod_lt #(univ.filter fun j ↦ x0 j = true) (by decide : 0 < 2)
        have := Nat.mod_lt #(univ.filter fun j ↦ x1 j = true) (by decide : 0 < 2)
        dsimp [par] at hp hne ⊢; omega
      refine ⟨Sum.inl x1, Fin.ext ?_⟩
      rw [mkTotalColoringSymm_inl]; dsimp [vc]
      have htx : Fin.tail x1 = v := by ext j; simp [x1]
      rw [ite_eq_left hp1, htx, hlo0, hc0]
  · by_cases hct : c.val ≤ t
    · obtain ⟨v | ⟨e, he⟩, hce⟩ := hC.surjective ⟨c.val - 1, by omega⟩
      · let x0 : Fin (n + 1) → Bool := Fin.cons false v
        let x1 : Fin (n + 1) → Bool := Fin.cons true v
        have hadj : (hypercubeGraph (n + 1)).Adj x0 x1 :=
          adj_hypercubeGraph_succ_iff.mpr (Or.inr ⟨by simp [x0, x1], by ext j; simp [x0, x1]⟩)
        refine ⟨Sum.inr ⟨s(x0, x1), (hypercubeGraph (n + 1)).mem_edgeSet.mpr hadj⟩, Fin.ext ?_⟩
        rw [mkTotalColoringSymm_inr]
        have hn1 : ¬(x0 0 = x1 0 ∧ (hypercubeGraph n).Adj (Fin.tail x0) (Fin.tail x1)) :=
          fun hc ↦ by simp [x0, x1] at hc
        dsimp [ec]; rw [dite_eq_right_of_eq_false (eq_false hn1)]
        have htx : Fin.tail x0 = v := by ext j; simp [x0]
        rw [htx]; have hv := congrArg Fin.val hce; dsimp at hv; omega
      · induction e using Sym2.ind with | _ u w =>
        have hadj_uw : (hypercubeGraph n).Adj u w := (hypercubeGraph n).mem_edgeSet.mp he
        refine ⟨Sum.inr ⟨s(Fin.cons false u, Fin.cons false w),
          (hypercubeGraph (n + 1)).mem_edgeSet.mpr (adj_finCons_same false hadj_uw)⟩, Fin.ext ?_⟩
        rw [mkTotalColoringSymm_inr]
        refine (hypercube_lift_dite_finCons_same
          (fun _ e' ↦ (C (Sum.inr e')).val + 1)
          (fun x ↦ (C (Sum.inl x)).val + 1) false hadj_uw).trans ?_
        have hv := congrArg Fin.val hce; dsimp at hv; omega
    · obtain ⟨v, hv_mem⟩ := hypercube_exists_closedStar_eq hC (t - 1) (by omega)
      rw [(hbounds v).1, mem_Icc] at hv_mem
      have hlo_eq : lo v + n = t - 1 := by have := (hbounds v).2; dsimp [lo] at hv_mem ⊢; omega
      let x0 : Fin (n + 1) → Bool := Fin.cons false v
      let x1 : Fin (n + 1) → Bool := Fin.cons true v
      have hadj : (hypercubeGraph (n + 1)).Adj x0 x1 :=
        adj_hypercubeGraph_succ_iff.mpr (Or.inr ⟨by simp [x0, x1], by ext j; simp [x0, x1]⟩)
      by_cases hp : par x0 = 0
      · have hp1 : par x1 ≠ 0 := fun h10 ↦ hypercube_par_ne hadj (hp.trans h10.symm)
        refine ⟨Sum.inl x1, Fin.ext ?_⟩
        rw [mkTotalColoringSymm_inl]; dsimp [vc]
        have htx : Fin.tail x1 = v := by ext j; simp [x1]
        rw [ite_eq_right hp1, htx]; omega
      · refine ⟨Sum.inl x0, Fin.ext ?_⟩
        rw [mkTotalColoringSymm_inl]; dsimp [vc]
        have htx : Fin.tail x0 = v := by ext j; simp [x0]
        rw [ite_eq_right hp, htx]; omega

/-! ### Petrosyan–Khachatrian–Tananyan hypercube edge-span upper bound -/

private lemma hypercube_edge_layer_bound {m t : ℕ} {c : (hypercubeGraph m).EdgeLabeling (Fin t)}
    (hc : IsIntervalEdgeColoring (hypercubeGraph m) c) {u₀ : Fin m → Bool}
    (hmem₀ : 0 ∈ edgeSpectrum (hypercubeGraph m) c u₀) :
    ∀ (k : ℕ) (x y : Fin m → Bool) (hadj : (hypercubeGraph m).Adj x y),
      hammingDist u₀ x = k → hammingDist u₀ y = k + 1 →
      (c ⟨s(x, y), (hypercubeGraph m).mem_edgeSet.mpr hadj⟩).val <
        ∑ j ∈ range (k + 1), (m - j) := by
  have hspan_spec : ∀ x : Fin m → Bool, ∀ a b : ℕ,
      a ∈ edgeSpectrum (hypercubeGraph m) c x →
      b ∈ edgeSpectrum (hypercubeGraph m) c x →
      b ≤ a + (m - 1) := by
    intro x a b ha hb
    have hne : (edgeSpectrum (hypercubeGraph m) c x).Nonempty := ⟨a, ha⟩
    have hcard : #(edgeSpectrum (hypercubeGraph m) c x) = m := by
      rw [card_edgeSpectrum_of_isProperEdgeColoring hc.proper, degree_hypercubeGraph]
    have hint := (isNatInterval_iff_max_sub_min_add_one_eq_card hne).mp (hc.interval x)
    have hmin := (edgeSpectrum (hypercubeGraph m) c x).min'_le a ha
    have hmax := (edgeSpectrum (hypercubeGraph m) c x).le_max' b hb
    have hle := (edgeSpectrum (hypercubeGraph m) c x).min'_le _
      ((edgeSpectrum (hypercubeGraph m) c x).max'_mem hne)
    omega
  intro k
  induction k with
  | zero =>
    intro x y hadj hx _
    obtain rfl : u₀ = x := hammingDist_eq_zero.mp hx
    have hxy : (c ⟨s(u₀, y), (hypercubeGraph m).mem_edgeSet.mpr hadj⟩).val ∈
        edgeSpectrum (hypercubeGraph m) c u₀ := mem_edgeSpectrum.mpr ⟨y, hadj, rfl⟩
    have hle := hspan_spec u₀ 0 _ hmem₀ hxy
    have hm_pos : 0 < m := by
      have := hammingDist_le_card_fintype (x := u₀) (y := y)
      rw [Fintype.card_fin] at this
      have hne_uy : u₀ ≠ y := hadj.ne
      have hdist_pos : 0 < hammingDist u₀ y := hammingDist_pos.mpr hne_uy
      omega
    have hb0 : ∑ j ∈ range 1, (m - j) = m := by simp
    rw [hb0]; omega
  | succ k ih =>
    intro x y hadj hx _
    have hkx_le : k + 1 ≤ m := by
      simpa [hx] using hammingDist_le_card_fintype (x := u₀) (y := x)
    let D : Finset (Fin m) := univ.filter fun i ↦ u₀ i ≠ x i
    have hD_card : #D = k + 1 := by simpa [D, hammingDist] using hx
    have hadj_upd : ∀ i ∈ D, (hypercubeGraph m).Adj (Function.update x i (u₀ i)) x :=
      fun i hi ↦ (adj_hypercubeGraph_update x i (mem_filter.mp hi).2).symm
    have hdist_upd : ∀ i ∈ D, hammingDist u₀ (Function.update x i (u₀ i)) = k := by
      intro i hi
      have herase : (univ.filter fun j ↦ u₀ j ≠ Function.update x i (u₀ i) j) = D.erase i := by
        ext j; by_cases hji : j = i
        · subst hji; simp [D]
        · simp [D, hji]
      have hcard_er := card_erase_add_one hi
      rw [hammingDist, herase]; omega
    let backColors : Finset ℕ := D.attach.image fun i ↦
      (c ⟨s(Function.update x i.1 (u₀ i.1), x),
        (hypercubeGraph m).mem_edgeSet.mpr (hadj_upd i.1 i.2)⟩).val
    have hback_sub : backColors ⊆ edgeSpectrum (hypercubeGraph m) c x := by
      intro v hv
      obtain ⟨⟨i, hi⟩, _, rfl⟩ := mem_image.mp hv
      rw [mem_edgeSpectrum]
      refine ⟨Function.update x i (u₀ i), (hadj_upd i hi).symm, ?_⟩
      congr 2; ext1; exact Sym2.eq_swap
    have hback_card : #backColors = k + 1 := by
      rw [card_image_of_injective, card_attach, hD_card]
      intro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ hcol
      apply Subtype.ext; by_contra hne
      have heq_upd := (isProperEdgeColoring_iff_forall_adj.mp hc.proper) x
        (Function.update x i₁ (u₀ i₁)) (Function.update x i₂ (u₀ i₂))
        (hadj_upd i₁ hi₁).symm (hadj_upd i₂ hi₂).symm (by
          apply Fin.ext
          have h1 : (⟨s(x, Function.update x i₁ (u₀ i₁)),
              (hypercubeGraph m).mem_edgeSet.mpr (hadj_upd i₁ hi₁).symm⟩ :
              (hypercubeGraph m).edgeSet) =
              ⟨s(Function.update x i₁ (u₀ i₁), x),
                (hypercubeGraph m).mem_edgeSet.mpr (hadj_upd i₁ hi₁)⟩ := by
            ext1; exact Sym2.eq_swap
          have h2 : (⟨s(x, Function.update x i₂ (u₀ i₂)),
              (hypercubeGraph m).mem_edgeSet.mpr (hadj_upd i₂ hi₂).symm⟩ :
              (hypercubeGraph m).edgeSet) =
              ⟨s(Function.update x i₂ (u₀ i₂), x),
                (hypercubeGraph m).mem_edgeSet.mpr (hadj_upd i₂ hi₂)⟩ := by
            ext1; exact Sym2.eq_swap
          rw [h1, h2]; exact hcol)
      have hval := congrFun heq_upd i₁
      rw [Function.update_self, Function.update_of_ne hne] at hval
      exact (mem_filter.mp hi₁).2 hval
    have hback_ne : backColors.Nonempty := card_pos.mp (by omega)
    have hback_max_lt : backColors.max' hback_ne < ∑ j ∈ range (k + 1), (m - j) := by
      obtain ⟨⟨i, hi⟩, _, hmax_eq⟩ := mem_image.mp (backColors.max'_mem hback_ne)
      rw [← hmax_eq]
      exact ih (Function.update x i (u₀ i)) x (hadj_upd i hi) (hdist_upd i hi) hx
    have hback_diff : k ≤ backColors.max' hback_ne - backColors.min' hback_ne := by
      have hsub_Icc : backColors ⊆ Icc (backColors.min' hback_ne) (backColors.max' hback_ne) :=
        fun z hz ↦ mem_Icc.mpr ⟨backColors.min'_le z hz, backColors.le_max' z hz⟩
      have hle_card := card_le_card hsub_Icc
      rw [Nat.card_Icc, hback_card] at hle_card; omega
    have hle_xy := hspan_spec x (backColors.min' hback_ne) _
      (hback_sub (backColors.min'_mem hback_ne)) (mem_edgeSpectrum.mpr ⟨y, hadj, rfl⟩)
    have hmin_le_max : backColors.min' hback_ne ≤ backColors.max' hback_ne :=
      backColors.min'_le _ (backColors.max'_mem hback_ne)
    rw [sum_range_succ]; omega

/-- For every $m$ and every interval edge $t$-coloring of the hypercube $Q_m$, $t \le m(m + 1) / 2$.

Proof via Hamming-weight layers relative to a minimum-color vertex $u_0$: if $u_0$ is incident to
color $0$, then by induction on the Hamming distance $k = d(u_0, x)$ every edge between layer $L_k$
and layer $L_{k + 1}$ has color value strictly less than $\sum_{j = 0}^k (m - j)$. At $k = 0$ all
edges incident to $u_0$ lie in $[0, m - 1]$; for $k \ge 1$, any vertex $x \in L_k$ has $k$ distinct
neighbors in $L_{k - 1}$, so the smallest of its $k$ backward edge colors is at most
$(\text{max backward color}) - (k - 1)$, bounding its entire degree-$m$ interval spectrum by
$(\text{max backward color}) + (m - k)$. -/
theorem le_div_two_of_hasIntervalEdgeColoring_hypercubeGraph {m t : ℕ}
    (h : HasIntervalEdgeColoring (hypercubeGraph m) t) :
    t ≤ m * (m + 1) / 2 := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨⟨e₀, he₀⟩, hce₀⟩ := hc.surjective ⟨0, hc.pos⟩
  induction e₀ using Sym2.ind with | _ u₀ w₀ =>
  have hadj₀ : (hypercubeGraph m).Adj u₀ w₀ := (hypercubeGraph m).mem_edgeSet.mp he₀
  have hmem₀ : 0 ∈ edgeSpectrum (hypercubeGraph m) c u₀ :=
    mem_edgeSpectrum.mpr ⟨w₀, hadj₀, congrArg Fin.val hce₀⟩
  have hstep := hypercube_edge_layer_bound hc hmem₀
  obtain ⟨⟨e_top, he_top⟩, hc_top⟩ := hc.surjective ⟨t - 1, Nat.sub_lt hc.pos Nat.one_pos⟩
  induction e_top using Sym2.ind with | _ p q =>
  have hadj_pq : (hypercubeGraph m).Adj p q := (hypercubeGraph m).mem_edgeSet.mp he_top
  obtain ⟨i₀, rfl⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hadj_pq
  have hsum_bound : ∀ k < m, ∑ j ∈ range (k + 1), (m - j) ≤ m * (m + 1) / 2 := by
    intro k hk
    have hle1 : ∑ j ∈ range (k + 1), (m - j) ≤ ∑ j ∈ range m, (m - j) :=
      sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_of_lt hk)) fun _ _ _ ↦ Nat.zero_le _
    have hsum_m : 2 * ∑ j ∈ range m, (m - j) = m * (m + 1) := by
      clear * -
      induction m with
      | zero => simp
      | succ n ih =>
        have hsplit : ∑ j ∈ range (n + 1), (n + 1 - j) = (n + 1) + ∑ j ∈ range n, (n - j) := by
          rw [sum_range_succ']; simp [Nat.succ_sub_succ_eq_sub, add_comm]
        rw [hsplit, Nat.mul_add, ih]; ring
    omega
  by_cases hp : u₀ i₀ = p i₀
  · let k := hammingDist u₀ p
    have hdist_q : hammingDist u₀ (Function.update p i₀ (!p i₀)) = k + 1 := by
      have hins : (univ.filter fun j ↦ u₀ j ≠ Function.update p i₀ (!p i₀) j) =
          insert i₀ (univ.filter fun j ↦ u₀ j ≠ p j) := by
        ext j; simp only [mem_filter, mem_univ, true_and, mem_insert]
        by_cases hji : j = i₀
        · subst hji; rw [Function.update_self, hp]
          exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ by cases p j <;> decide⟩
        · simp only [hji, false_or, Function.update_of_ne hji]
      have hnotmem : i₀ ∉ univ.filter fun j ↦ u₀ j ≠ p j := by simp [hp]
      rw [hammingDist, hins, card_insert_of_notMem hnotmem]; rfl
    have hk_lt : k < m := by
      have := hammingDist_le_card_fintype (x := u₀) (y := Function.update p i₀ (!p i₀))
      rw [Fintype.card_fin, hdist_q] at this; omega
    have hlt := hstep k p (Function.update p i₀ (!p i₀)) hadj_pq rfl hdist_q
    have hval := congrArg Fin.val hc_top; dsimp at hval
    have hle_b := hsum_bound k hk_lt; omega
  · let q := Function.update p i₀ (!p i₀)
    let k := hammingDist u₀ q
    have huq : u₀ i₀ = q i₀ := by
      simp only [q, Function.update_self]; cases hu : u₀ i₀ <;> cases hpj : p i₀ <;> simp_all
    have hdist_p : hammingDist u₀ p = k + 1 := by
      have hins : (univ.filter fun j ↦ u₀ j ≠ p j) =
          insert i₀ (univ.filter fun j ↦ u₀ j ≠ q j) := by
        ext j; simp only [mem_filter, mem_univ, true_and, mem_insert]
        by_cases hji : j = i₀
        · subst hji; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hp⟩
        · simp only [hji, false_or, q, Function.update_of_ne hji]
      have hnotmem : i₀ ∉ univ.filter fun j ↦ u₀ j ≠ q j := by simp [huq]
      rw [hammingDist, hins, card_insert_of_notMem hnotmem]; rfl
    have hk_lt : k < m := by
      have := hammingDist_le_card_fintype (x := u₀) (y := p)
      rw [Fintype.card_fin, hdist_p] at this; omega
    have hlt := hstep k q p hadj_pq.symm rfl hdist_p
    have hswap : (⟨s(q, p), (hypercubeGraph m).mem_edgeSet.mpr hadj_pq.symm⟩ :
        (hypercubeGraph m).edgeSet) = ⟨s(p, q), he_top⟩ := by ext1; exact Sym2.eq_swap
    rw [hswap] at hlt
    have hval : (c ⟨s(p, q), he_top⟩).val = t - 1 := congrArg Fin.val hc_top
    have hle_b := hsum_bound k hk_lt; omega

end BridgesAndLifts

end Papers.arxiv_1408_2317
