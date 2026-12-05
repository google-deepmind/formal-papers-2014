module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Deák, "Limits of Random Trees",
   arXiv:1401.2521 (v1), https://arxiv.org/abs/1401.2521, DOI:
   https://doi.org/10.1007/s10474-013-0321-0. Original paper copyright (c) 2014 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LocalGraphTopology.Completeness
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_1401_2521.Defs

import PaperLib.Combinatorics.SimpleGraph.RootedTree
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Limit Ball Probabilities and Projective Consistency

Formalizes the Section 5 closed-ball limit probability formula `limitBallProb` (Eq. (32),
`\label{negdens}`) and its projective consistency across consecutive ball radii (Eq. (33),
`\label{prob_meas}`) from Attila Deák, *Limits of Random Trees* (`arXiv:1401.2521v1`, Acta Math.
Hungar. 141 (2013), 185–201), together with a concrete counterexample to the intermediate
automorphism product formula stated in the proof of Lemma 8 (`main.tex` lines 796–797).

## Main declarations

- `Papers.«arxiv-1401.2521».depthLayer`, `Papers.«arxiv-1401.2521».treeBallLimitProbRaw`,
  `Papers.«arxiv-1401.2521».limitBallProb`
- `Papers.«arxiv-1401.2521».limitBallProb_nonneg`, `Papers.«arxiv-1401.2521».limitBallProb_zero`,
  `Papers.«arxiv-1401.2521».limitBallProb_mk_eq_raw`,
  `Papers.«arxiv-1401.2521».limitBallProb_eq_zero_of_not_finiteTree`,
  `Papers.«arxiv-1401.2521».limitBallProb_eq_zero_of_depthLayer_empty`
- `Papers.«arxiv-1401.2521».tsum_limitBallProb_one`,
  `Papers.«arxiv-1401.2521».tsum_limitBallProb_succ_eq`,
  `Papers.«arxiv-1401.2521».tsum_limitBallProb`
- `Papers.«arxiv-1401.2521».exists_depthTwo_autCard_ne_parent_mul_fact`

## Formalization notes

In `main.tex` line 791 Eq. (33), the summation condition `B_{T_x^l}(x, l) ≅ T_x^{l-1}` is a
minor radius-index typo for `B_{T_x^l}(x, l - 1) ≅ T_x^{l-1}` (captured cleanly by
`F'.ballClass l = F` in `tsum_limitBallProb_succ_eq`). In the proof of Lemma 8
(`\label{mu_prob_measure}`, `main.tex` lines 796–797, `arXiv:1401.2521v1`),
`|Aut(T_x^l)| = |Aut(T_x^l \ T_l)| * ∏_{i ∈ T_l} (d_i - 1)!` has two issues: the product index
should be `T_{l-1}` (not `T_l`), and an automorphism of `T_x^{l-1}` extends to `T_x^l` iff it
stabilizes the child-count tuple `c` on `T_{l-1}` (`exists_depthTwo_autCard_ne_parent_mul_fact`).
Replacing `|Aut(T_x^{l-1})|` by `|Stab(c)|` cancels with the orbit size
`|Aut(T_x^{l-1})| / |Stab(c)|` upon summing over isomorphism classes, so Eq. (33) holds.
-/

@[expose] public section
noncomputable section

open scoped BigOperators ENNReal MeasureTheory Topology
open MeasureTheory SimpleGraph

namespace Papers.arxiv_1401_2521

/-! ### 1. Depth layers and the ball probability formula -/

/-- The finset of vertices at graph distance `i` from `r` in a finite simple graph `G`. -/
def depthLayer {V : Type*} [Fintype V] (G : SimpleGraph V) (r : V) (i : ℕ) : Finset V :=
  @Finset.filter V (fun v ↦ G.dist r v = i) (Classical.decPred _) Finset.univ

theorem depthLayer_def {V : Type*} [Fintype V] (G : SimpleGraph V) (r : V) (i : ℕ) :
    depthLayer G r i = @Finset.filter V (fun v ↦ G.dist r v = i) (Classical.decPred _)
      Finset.univ := rfl

@[simp, grind =]
theorem mem_depthLayer_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {r v : V} {i : ℕ} :
    v ∈ depthLayer G r i ↔ G.dist r v = i := by simp [depthLayer]

/-- The raw limit probability formula (Eq. (32)) for a finite rooted graph `(G, r)` at `l ≥ 1`. -/
def treeBallLimitProbRaw {V : Type*} [Fintype V] (G : SimpleGraph V) (r : V) (l : ℕ) : ℝ :=
  9 * (4 / 27 : ℝ) ^ (∑ j ∈ Finset.range l, (depthLayer G r j).card) *
    (((depthLayer G r l).card : ℝ) / (3 : ℝ) ^ (depthLayer G r l).card) *
    (1 / (Nat.card (PointedIso G r G r) : ℝ)) *
    ∏ v ∈ @Finset.filter V (fun v ↦ G.dist r v < l) (Classical.decPred _) Finset.univ,
      ((Nat.factorial (G.neighborSet v).ncard) : ℝ)

theorem treeBallLimitProbRaw_def {V : Type*} [Fintype V] (G : SimpleGraph V) (r : V) (l : ℕ) :
    treeBallLimitProbRaw G r l =
      9 * (4 / 27 : ℝ) ^ (∑ j ∈ Finset.range l, (depthLayer G r j).card) *
        (((depthLayer G r l).card : ℝ) / (3 : ℝ) ^ (depthLayer G r l).card) *
        (1 / (Nat.card (PointedIso G r G r) : ℝ)) *
        ∏ v ∈ @Finset.filter V (fun v ↦ G.dist r v < l) (Classical.decPred _) Finset.univ,
          ((Nat.factorial (G.neighborSet v).ncard) : ℝ) := rfl

private lemma mem_closedBallSet_iff_dist_le {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {r v : V} {l : ℕ} : v ∈ G.closedBallSet r l ↔ G.dist r v ≤ l := by
  rw [mem_closedBallSet, ← (hconn r v).coe_dist_eq_edist, Nat.cast_le]
private lemma pointedIso_dist {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {r₁ : V} {r₂ : W} (e : PointedIso G r₁ H r₂) (u v : V) : H.dist (e u) (e v) = G.dist u v := by
  have he : H.edist (e u) (e v) = G.edist u v := le_antisymm (e.toIso.toHom.edist_le u v)
    (by simpa using e.symm.toIso.toHom.edist_le (e u) (e v))
  simp only [SimpleGraph.dist, he]
private lemma pointedIso_dist_root {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {r₁ : V} {r₂ : W} (e : PointedIso G r₁ H r₂) (v : V) : H.dist r₂ (e v) = G.dist r₁ v := by
  have h := pointedIso_dist e r₁ v; rwa [e.map_root] at h
private lemma pointedIso_neighborSet_ncard {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {r₁ : V} {r₂ : W} (e : PointedIso G r₁ H r₂) (v : V) :
    (H.neighborSet (e v)).ncard = (G.neighborSet v).ncard := by
  have himg : e.toIso '' G.neighborSet v = H.neighborSet (e v) := by
    ext w; exact ⟨by rintro ⟨u, hu, rfl⟩; exact e.map_adj_iff.mpr hu, fun hw ↦
      ⟨e.symm w, by rw [mem_neighborSet, ← e.map_adj_iff, e.apply_symm_apply]; exact hw,
        e.apply_symm_apply w⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ e.toIso.injective]
private lemma pointedIso_aut_card {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {r₁ : V} {r₂ : W} (e : PointedIso G r₁ H r₂) :
    Nat.card (PointedIso G r₁ G r₁) = Nat.card (PointedIso H r₂ H r₂) :=
  Nat.card_congr ⟨fun f ↦ (e.symm.trans f).trans e, fun g ↦ (e.trans g).trans e.symm,
    fun f ↦ by ext x; simp, fun g ↦ by ext y; simp⟩
private lemma pointedIso_depthLayer_card {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {r₁ : V} {r₂ : W}
    (e : PointedIso G r₁ H r₂) (i : ℕ) : (depthLayer G r₁ i).card = (depthLayer H r₂ i).card := by
  refine Finset.card_bij (fun v _ ↦ e v) (fun v hv ↦ by simp_all [pointedIso_dist_root])
    (fun _ _ _ _ h ↦ e.toIso.injective h) (fun w hw ↦ ⟨e.symm w, ?_, e.apply_symm_apply w⟩)
  rw [mem_depthLayer_iff] at hw ⊢; rwa [← pointedIso_dist_root e (e.symm w), e.apply_symm_apply]

/-- `treeBallLimitProbRaw` is invariant under root-preserving graph isomorphisms. -/
theorem treeBallLimitProbRaw_congr {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {r₁ : V} {r₂ : W}
    (e : PointedIso G r₁ H r₂) (l : ℕ) :
    treeBallLimitProbRaw G r₁ l = treeBallLimitProbRaw H r₂ l := by
  simp only [treeBallLimitProbRaw]
  have hsum := Finset.sum_congr (s₁ := Finset.range l) rfl fun j _ ↦ pointedIso_depthLayer_card e j
  have hprod : ∏ v ∈ @Finset.filter V (fun v ↦ G.dist r₁ v < l) (Classical.decPred _) Finset.univ,
      ((Nat.factorial (G.neighborSet v).ncard) : ℝ) =
      ∏ w ∈ @Finset.filter W (fun w ↦ H.dist r₂ w < l) (Classical.decPred _) Finset.univ,
        ((Nat.factorial (H.neighborSet w).ncard) : ℝ) :=
    Finset.prod_bij (fun v _ ↦ e v)
      (fun v hv ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
                     rwa [pointedIso_dist_root e v])
      (fun _ _ _ _ h ↦ e.toIso.injective h)
      (fun w hw ↦ ⟨e.symm w, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        rwa [← pointedIso_dist_root e (e.symm w), e.apply_symm_apply], e.apply_symm_apply w⟩)
      (fun v _ ↦ by rw [pointedIso_neighborSet_ncard e v])
  rw [hsum, pointedIso_depthLayer_card e l, pointedIso_aut_card e, hprod]

/-- Characterization of `IsFiniteRootedTree` on `RootedCountableClass.mk x`. -/
theorem isFiniteRootedTree_mk_iff (x : RootedCountableGraph) :
    IsFiniteRootedTree (RootedCountableClass.mk x) ↔ x.verts.Finite ∧ x.graph.IsTree := by
  refine ⟨fun ⟨y, hy, hfin, hT⟩ ↦ ?_, fun ⟨hfin, hT⟩ ↦ ⟨x, rfl, hfin, hT⟩⟩
  obtain ⟨e⟩ := RootedCountableClass.mk_eq_iff.mp hy; have _ : Finite y.verts := hfin.to_subtype
  have _ : Finite x.verts := Finite.of_equiv _ e.toIso.toEquiv
  exact ⟨Set.toFinite _, (pointedIso_isTree_iff e).mp hT⟩

/-- Characterization of `IsRootedTree` on `RootedCountableClass.mk x`. -/
theorem isRootedTree_mk_iff (x : RootedCountableGraph) :
    IsRootedTree (RootedCountableClass.mk x) ↔ x.graph.IsTree :=
  ⟨fun ⟨_, hy, hT⟩ ↦ (pointedIso_isTree_iff (RootedCountableClass.mk_eq_iff.mp hy).some).mp hT,
   fun hT ↦ ⟨x, rfl, hT⟩⟩

/-- Characterization of `IsInfiniteRooted` on `RootedCountableClass.mk x`. -/
theorem isInfiniteRooted_mk_iff (x : RootedCountableGraph) :
    IsInfiniteRooted (RootedCountableClass.mk x) ↔ x.verts.Infinite := by
  refine ⟨fun ⟨y, hy, hinf⟩ hfin ↦ ?_, fun hinf ↦ ⟨x, rfl, hinf⟩⟩
  obtain ⟨e⟩ := RootedCountableClass.mk_eq_iff.mp hy; have _ : Finite x.verts := hfin.to_subtype
  have _ : Finite y.verts := Finite.of_equiv _ e.toIso.toEquiv.symm; exact hinf (Set.toFinite _)

/-- Distances from the root inside the closed `l`-ball agree with distances in `x.graph`. -/
theorem ballGraph_dist_eq (x : RootedCountableGraph) (l : ℕ)
    (u : x.graph.closedBallSet x.root l) :
    (x.ballGraph l).dist (x.ballRoot l) u = x.graph.dist x.root u.1 := by
  have h1 := ((x.graph.connected_closedBallGraph x.root l) (x.ballRoot l) u).coe_dist_eq_edist
  exact_mod_cast h1.trans ((edist_closedBallGraph_root x.graph x.root l u).trans
    (x.connected x.root u.1).coe_dist_eq_edist.symm)

/-- If `(RootedCountableClass.mk x).ballClass l = RootedCountableClass.mk x`, every vertex has
distance at most `l` from the root. -/
theorem dist_le_of_ballClass_eq {x : RootedCountableGraph} {l : ℕ}
    (hball : (RootedCountableClass.mk x).ballClass l = RootedCountableClass.mk x)
    (v : x.verts) : x.graph.dist x.root v ≤ l := by
  rw [RootedCountableClass.ballClass_mk, RootedCountableClass.mk_eq_iff] at hball
  obtain ⟨e⟩ := hball; let f := (x.closedBallPointedIso l).symm.trans e
  have h := pointedIso_dist_root f.symm v; rw [ballGraph_dist_eq x l (f.symm v)] at h
  exact h ▸ (mem_closedBallSet_iff_dist_le x.connected).mp (f.symm v).2
private lemma ballClass_eq_self_of_dist_le {x : RootedCountableGraph} {l : ℕ}
    (hdist : ∀ v : x.verts, x.graph.dist x.root v ≤ l) :
    (RootedCountableClass.mk x).ballClass l = RootedCountableClass.mk x := by
  rw [RootedCountableClass.ballClass_mk, RootedCountableClass.mk_eq_iff]
  exact ⟨(x.closedBallPointedIso l).trans ⟨⟨⟨fun u ↦ u.1,
    fun v ↦ ⟨v, (mem_closedBallSet_iff_dist_le x.connected).mpr (hdist v)⟩,
    fun _ ↦ Subtype.ext rfl, fun _ ↦ rfl⟩, Iff.rfl⟩, rfl⟩⟩

/-- The limit probability `p(T_x^l)` (Eq. (32)) assigned to a rooted isomorphism class `F`. -/
def limitBallProb (l : ℕ) (F : RootedCountableClass) : ℝ :=
  match l with
  | 0 => @ite ℝ (F = RootedCountableClass.rootBallClass) (Classical.propDecidable _) 1 0
  | l + 1 =>
    @dite ℝ (IsFiniteRootedTree F ∧ F.ballClass (l + 1) = F) (Classical.propDecidable _)
      (fun h ↦ let x := h.1.choose; let _ : Fintype x.verts := h.1.choose_spec.2.1.fintype
        treeBallLimitProbRaw x.graph x.root (l + 1)) (fun _ ↦ 0)

theorem limitBallProb_zero (F : RootedCountableClass) :
    limitBallProb 0 F =
      @ite ℝ (F = RootedCountableClass.rootBallClass) (Classical.propDecidable _) 1 0 := rfl

/-- Evaluation of `limitBallProb` at `l ≥ 1` on any finite rooted tree of depth `≤ l`. -/
theorem limitBallProb_mk_eq_raw {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    (r : V) {l : ℕ} (hl : 1 ≤ l) (hdepth : ∀ v : V, G.dist r v ≤ l) :
    limitBallProb l (RootedCountableClass.mk
      (RootedCountableGraph.ofCountable G hG.connected r)) = treeBallLimitProbRaw G r l := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  let x₀ := RootedCountableGraph.ofCountable G hG.connected r
  let e₀ := RootedCountableGraph.ofCountablePointedIso G hG.connected r
  have _ : Finite x₀.verts := Finite.of_equiv V e₀.toIso.toEquiv
  have hcond : IsFiniteRootedTree (RootedCountableClass.mk x₀) ∧
      (RootedCountableClass.mk x₀).ballClass (m + 1) = RootedCountableClass.mk x₀ :=
    ⟨⟨x₀, rfl, Set.toFinite _, (pointedIso_isTree_iff e₀).mp hG⟩,
      ballClass_eq_self_of_dist_le fun v ↦ by
        rw [← e₀.apply_symm_apply v, pointedIso_dist_root e₀ (e₀.symm v)]; exact hdepth (e₀.symm v)⟩
  change (@dite ℝ (IsFiniteRootedTree (RootedCountableClass.mk x₀) ∧
      (RootedCountableClass.mk x₀).ballClass (m + 1) = RootedCountableClass.mk x₀)
      (Classical.propDecidable _) _ _) = treeBallLimitProbRaw G r (m + 1)
  rw [dite_eq_left hcond]; obtain ⟨e₁⟩ := RootedCountableClass.mk_eq_iff.mp hcond.1.choose_spec.1
  let _ : Fintype hcond.1.choose.verts := hcond.1.choose_spec.2.1.fintype
  exact treeBallLimitProbRaw_congr (e₁.trans e₀.symm) (m + 1)

theorem limitBallProb_nonneg (l : ℕ) (F : RootedCountableClass) : 0 ≤ limitBallProb l F := by
  cases l with
  | zero => rw [limitBallProb_zero]; split_ifs <;> norm_num
  | succ m =>
    simp only [limitBallProb]; split_ifs with h
    · simp only [treeBallLimitProbRaw]; positivity
    · exact le_rfl

theorem limitBallProb_eq_zero_of_not_finiteTree {l : ℕ} (hl : 1 ≤ l) {F : RootedCountableClass}
    (h : ¬ (IsFiniteRootedTree F ∧ F.ballClass l = F)) : limitBallProb l F = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  simp only [limitBallProb]; exact dite_eq_right h

theorem limitBallProb_eq_zero_of_depthLayer_empty {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) (r : V) {l : ℕ} (hl : 1 ≤ l) (hdepth : ∀ v : V, G.dist r v ≤ l)
    (hempty : depthLayer G r l = ∅) :
    limitBallProb l (RootedCountableClass.mk
      (RootedCountableGraph.ofCountable G hG.connected r)) = 0 := by
  rw [limitBallProb_mk_eq_raw hG r hl hdepth]; simp [treeBallLimitProbRaw, hempty]

/-! ### 2. Analytic series identities -/

private lemma tsum_ennreal_eq_tsum_of_ne_zero_bij {α β : Type*} (f : α → ℝ≥0∞) (g : β → ℝ≥0∞)
    (i : Function.support g → α) (hi : Function.Injective i)
    (hf : Function.support f ⊆ Set.range i) (hfg : ∀ x, f (i x) = g x) :
    ∑' a, f a = ∑' b, g b := by
  rw [← tsum_subtype_support g, ← hi.tsum_eq hf]; simp only [hfg]
private lemma hasSum_nat_add_one_div_three_pow :
    HasSum (fun c : ℕ ↦ ((c + 1 : ℕ) : ℝ) / (3 : ℝ) ^ c) (9 / 4 : ℝ) := by
  have h13 : ‖(1 / 3 : ℝ)‖ < 1 := by norm_num
  have h0 : HasSum (fun c : ℕ ↦ (1 / 3 : ℝ) ^ c) (3 / 2 : ℝ) := by
    have h := hasSum_geometric_of_norm_lt_one h13; norm_num at h; exact h
  have h1 : HasSum (fun c : ℕ ↦ (c : ℝ) * (1 / 3 : ℝ) ^ c) (3 / 4 : ℝ) := by
    have h := hasSum_coe_mul_geometric_of_norm_lt_one h13; norm_num at h; exact h
  convert h1.add h0 using 1
  · ext c; push_cast; rw [one_div, inv_pow, div_eq_mul_inv]; ring
  · norm_num
private lemma hasSum_nat_mul_add_one_div_three_pow :
    HasSum (fun c : ℕ ↦ (c : ℝ) * ((c + 1 : ℕ) : ℝ) / (3 : ℝ) ^ c) (9 / 4 : ℝ) := by
  have hshift : HasSum (fun c : ℕ ↦ ((c + 1 : ℕ) : ℝ) / (3 : ℝ) ^ (c + 1)) (3 / 4 : ℝ) := by
    convert hasSum_nat_add_one_div_three_pow.mul_left (1 / 3 : ℝ) using 1
    · ext c; rw [pow_succ']; ring
    · norm_num
  have h13 : ‖(1 / 3 : ℝ)‖ < 1 := by norm_num
  have hS : HasSum (fun c : ℕ ↦ (c : ℝ) * ((c + 1 : ℕ) : ℝ) / (3 : ℝ) ^ c)
      (∑' c : ℕ, (c : ℝ) * ((c + 1 : ℕ) : ℝ) / (3 : ℝ) ^ c) :=
    (((summable_pow_mul_geometric_of_norm_lt_one 2 h13).add
      (hasSum_coe_mul_geometric_of_norm_lt_one h13).summable).congr fun c ↦ by
        push_cast; rw [one_div, inv_pow, div_eq_mul_inv]; ring).hasSum
  have hS_shift : HasSum (fun c : ℕ ↦ ((c + 1 : ℕ) : ℝ) * ((c + 2 : ℕ) : ℝ) / (3 : ℝ) ^ (c + 1))
      (∑' c : ℕ, (c : ℝ) * ((c + 1 : ℕ) : ℝ) / (3 : ℝ) ^ c) := by
    have h := (hasSum_nat_add_iff'
      (f := fun c : ℕ ↦ (c : ℝ) * ((c + 1 : ℕ) : ℝ) / (3 : ℝ) ^ c) 1).mpr hS
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, pow_zero, div_one, zero_mul,
      sub_zero] at h
    exact h.congr_fun fun c ↦ by push_cast; ring
  have hS_mul : HasSum (fun c : ℕ ↦ (c : ℝ) * ((c + 1 : ℕ) : ℝ) / (3 : ℝ) ^ (c + 1))
      ((1 / 3 : ℝ) * ∑' c : ℕ, (c : ℝ) * ((c + 1 : ℕ) : ℝ) / (3 : ℝ) ^ c) := by
    convert hS.mul_left (1 / 3 : ℝ) using 1; ext c; rw [pow_succ']; ring
  have hdiff : HasSum (fun c : ℕ ↦ 2 * (((c + 1 : ℕ) : ℝ) / (3 : ℝ) ^ (c + 1)))
      ((∑' c : ℕ, (c : ℝ) * ((c + 1 : ℕ) : ℝ) / (3 : ℝ) ^ c) -
        (1 / 3 : ℝ) * ∑' c : ℕ, (c : ℝ) * ((c + 1 : ℕ) : ℝ) / (3 : ℝ) ^ c) :=
    (hS_shift.sub hS_mul).congr_fun fun c ↦ by push_cast; ring
  have hval := hdiff.unique (hshift.mul_left 2)
  have htsum : (∑' c : ℕ, (c : ℝ) * ((c + 1 : ℕ) : ℝ) / (3 : ℝ) ^ c) = 9 / 4 := by linarith
  rwa [htsum] at hS
private lemma hasSum_root_degree_prob :
    HasSum (fun d : ℕ ↦ (4 / 3 : ℝ) * ((d + 1 : ℕ) : ℝ) / (3 : ℝ) ^ (d + 1)) 1 := by
  convert hasSum_nat_add_one_div_three_pow.mul_left (4 / 9 : ℝ) using 1
  · ext d; rw [pow_succ']; ring
  · norm_num
private def finSuccEquiv (n : ℕ) : (ℕ × (Fin n → ℕ)) ≃ (Fin (n + 1) → ℕ) :=
  ⟨fun p i ↦ Fin.cases p.1 p.2 i, fun c ↦ (c 0, fun j ↦ c j.succ), fun ⟨_, _⟩ ↦ rfl,
   fun _ ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i⟩
private lemma tsum_ennreal_fin_three_pow (n : ℕ) :
    (∑' c : Fin n → ℕ, ENNReal.ofReal (∏ i : Fin n, (((c i + 1 : ℕ) : ℝ) / (3 : ℝ) ^ c i))) =
      ENNReal.ofReal ((9 / 4 : ℝ) ^ n) := by
  have h0 : ∑' k : ℕ, ENNReal.ofReal (((k + 1 : ℕ) : ℝ) / (3 : ℝ) ^ k) = ENNReal.ofReal (9 / 4) :=
    by rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
         hasSum_nat_add_one_div_three_pow.summable, hasSum_nat_add_one_div_three_pow.tsum_eq]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Equiv.tsum_eq (finSuccEquiv n)]
    simp_rw [show ∀ p : ℕ × (Fin n → ℕ), ENNReal.ofReal (∏ i : Fin (n + 1),
        (((finSuccEquiv n p i + 1 : ℕ) : ℝ) / (3 : ℝ) ^ finSuccEquiv n p i)) =
        ENNReal.ofReal (((p.1 + 1 : ℕ) : ℝ) / (3 : ℝ) ^ p.1) *
          ENNReal.ofReal (∏ j : Fin n, (((p.2 j + 1 : ℕ) : ℝ) / (3 : ℝ) ^ p.2 j))
      from fun p ↦ by rw [Fin.prod_univ_succ, ENNReal.ofReal_mul (by positivity)]; rfl]
    rw [tsum_prod']; simp_rw [ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right, h0, ih, ← ENNReal.ofReal_mul (by norm_num), pow_succ']
private lemma tsum_ennreal_sum_mul_prod_fin (n : ℕ) :
    ∑' c : Fin n → ℕ, ENNReal.ofReal ((∑ i : Fin n, (c i : ℝ)) *
        ∏ i : Fin n, (((c i + 1 : ℕ) : ℝ) / (3 : ℝ) ^ c i)) =
      ENNReal.ofReal ((n : ℝ) * (9 / 4 : ℝ) ^ n) := by
  have h0 : ∑' k : ℕ, ENNReal.ofReal (((k + 1 : ℕ) : ℝ) / (3 : ℝ) ^ k) = ENNReal.ofReal (9 / 4) :=
    by rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
         hasSum_nat_add_one_div_three_pow.summable, hasSum_nat_add_one_div_three_pow.tsum_eq]
  have h1 : ∑' k : ℕ, ENNReal.ofReal ((k : ℝ) * ((k + 1 : ℕ) : ℝ) / (3 : ℝ) ^ k) =
      ENNReal.ofReal (9 / 4 : ℝ) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      hasSum_nat_mul_add_one_div_three_pow.summable, hasSum_nat_mul_add_one_div_three_pow.tsum_eq]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Equiv.tsum_eq (finSuccEquiv n)]
    have hsplit : ∀ p : ℕ × (Fin n → ℕ),
        ENNReal.ofReal ((∑ i : Fin (n + 1), (finSuccEquiv n p i : ℝ)) *
          ∏ i : Fin (n + 1), (((finSuccEquiv n p i + 1 : ℕ) : ℝ) /
            (3 : ℝ) ^ finSuccEquiv n p i)) =
        ENNReal.ofReal ((p.1 : ℝ) * ((p.1 + 1 : ℕ) : ℝ) / (3 : ℝ) ^ p.1) *
          ENNReal.ofReal (∏ j : Fin n, (((p.2 j + 1 : ℕ) : ℝ) / (3 : ℝ) ^ p.2 j)) +
        ENNReal.ofReal (((p.1 + 1 : ℕ) : ℝ) / (3 : ℝ) ^ p.1) *
          ENNReal.ofReal ((∑ j : Fin n, (p.2 j : ℝ)) *
            ∏ j : Fin n, (((p.2 j + 1 : ℕ) : ℝ) / (3 : ℝ) ^ p.2 j)) := fun p ↦ by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
      simp only [finSuccEquiv, Equiv.coe_fn_mk, Fin.cases_zero, Fin.cases_succ]; ring
    simp_rw [hsplit]; rw [tsum_add, tsum_prod', tsum_prod']; simp_rw [ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, h1, h0, tsum_ennreal_fin_three_pow n, ih,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; push_cast; rw [pow_succ']; ring
private lemma tsum_ennreal_sum_mul_prod {ι : Type*} [Fintype ι] :
    ∑' c : ι → ℕ, ENNReal.ofReal ((∑ v : ι, (c v : ℝ)) *
        ∏ v : ι, (((c v + 1 : ℕ) : ℝ) / (3 : ℝ) ^ c v)) =
      ENNReal.ofReal ((Fintype.card ι : ℝ) * (9 / 4 : ℝ) ^ Fintype.card ι) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let eqv : (Fin (Fintype.card ι) → ℕ) ≃ (ι → ℕ) := Equiv.piCongrLeft' (fun _ ↦ ℕ) e.symm
  rw [← Equiv.tsum_eq eqv]
  simp_rw [show ∀ c : Fin (Fintype.card ι) → ℕ,
      ENNReal.ofReal ((∑ v : ι, (eqv c v : ℝ)) *
        ∏ v : ι, (((eqv c v + 1 : ℕ) : ℝ) / (3 : ℝ) ^ eqv c v)) =
      ENNReal.ofReal ((∑ i : Fin (Fintype.card ι), (c i : ℝ)) *
        ∏ i : Fin (Fintype.card ι), (((c i + 1 : ℕ) : ℝ) / (3 : ℝ) ^ c i))
    from fun c ↦ by
      congr 1
      rw [Fintype.sum_equiv e (fun v ↦ (eqv c v : ℝ)) (fun i ↦ (c i : ℝ)) (fun v ↦ by simp [eqv]),
        Fintype.prod_equiv e (fun v ↦ (((eqv c v + 1 : ℕ) : ℝ) / (3 : ℝ) ^ eqv c v))
          (fun i ↦ (((c i + 1 : ℕ) : ℝ) / (3 : ℝ) ^ c i)) (fun v ↦ by simp [eqv])]]
  exact tsum_ennreal_sum_mul_prod_fin (Fintype.card ι)

/-! ### 3. Leaf-extension construction, orbit–stabilizer identity, and projective consistency -/

private abbrev ExtVert {V : Type*} [Fintype V] (G : SimpleGraph V) (r : V) (l : ℕ)
    (c : depthLayer G r l → ℕ) : Type _ := V ⊕ (Σ u : depthLayer G r l, Fin (c u))
private def extGraph {V : Type*} [Fintype V] (G : SimpleGraph V) (r : V) (l : ℕ)
    (c : depthLayer G r l → ℕ) : SimpleGraph (ExtVert G r l c) where
  Adj a b := match a, b with
    | Sum.inl u, Sum.inl v => G.Adj u v | Sum.inl u, Sum.inr p => u = p.1.1
    | Sum.inr p, Sum.inl v => p.1.1 = v | Sum.inr _, Sum.inr _ => False
  symm := ⟨by rintro (u | p) (v | q) h; exacts [h.symm, h.symm, h.symm, h]⟩
  loopless := ⟨by rintro (u | p) h; exacts [G.loopless.irrefl u h, h]⟩
private lemma extGraph_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (r : V) (l : ℕ) (c : depthLayer G r l → ℕ) :
    (extGraph G r l c).Connected := by
  let ι : G →g extGraph G r l c := ⟨Sum.inl, fun h ↦ h⟩
  have hreach : ∀ x : ExtVert G r l c, (extGraph G r l c).Reachable (Sum.inl r) x := by
    rintro (v | ⟨u, _⟩); exacts [(hconn r v).map ι, ((hconn r u.1).map ι).trans (Adj.reachable rfl)]
  exact { preconnected := fun a b ↦ (hreach a).symm.trans (hreach b), nonempty := ⟨Sum.inl r⟩ }
private lemma extGraph_isTree {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) (r : V) (l : ℕ) (c : depthLayer G r l → ℕ) :
    (extGraph G r l c).IsTree := by
  classical
  refine ⟨extGraph_connected hG.connected r l c, fun v p hp ↦ ?_⟩
  have hno_inr : ∀ w ∈ p.support, ∃ u : V, w = Sum.inl u := fun w hw ↦ by
    cases w with
    | inl u => exact ⟨u, rfl⟩
    | inr q =>
      have hadj_q : ∀ z, (extGraph G r l c).Adj (Sum.inr q) z → z = Sum.inl q.1.1 := by
        rintro (u | _) h; exacts [congrArg Sum.inl h.symm, h.elim]
      let p' := p.rotate (Sum.inr q) hw; have hp' : p'.IsCycle := hp.rotate hw
      exact absurd ((hadj_q _ (p'.adj_snd hp'.not_nil)).trans
        (hadj_q _ (p'.adj_penultimate hp'.not_nil).symm).symm) hp'.snd_ne_penultimate
  let ι : G →g extGraph G r l c := ⟨Sum.inl, fun h ↦ h⟩
  let liftGen : ∀ {x y : ExtVert G r l c} (w : (extGraph G r l c).Walk x y),
      (∀ z ∈ w.support, ∃ u : V, z = Sum.inl u) →
      ∀ (a b : V) (ha : x = Sum.inl a) (hb : y = Sum.inl b),
      ∃ w₀ : G.Walk a b, w₀.map ι = w.copy ha hb := by
    intro x y w; induction w with
    | nil => intro _ a b ha hb; subst ha; obtain rfl := Sum.inl.inj hb; exact ⟨Walk.nil, rfl⟩
    | @cons _ x₂ _ hadj q ih =>
      intro hw a b ha hb; subst ha
      obtain ⟨u, hu⟩ := hw x₂ (List.mem_cons_of_mem _ q.start_mem_support)
      obtain ⟨q₀, hq₀⟩ := ih (fun z hz ↦ hw z (List.mem_cons_of_mem _ hz)) u b hu hb
      have hadj' : G.Adj a u := by rw [hu] at hadj; exact hadj
      have hcopy : (Walk.cons hadj q).copy rfl hb =
          Walk.cons (hu ▸ hadj) (q.copy hu hb) := by subst hb; subst hu; rfl
      refine ⟨Walk.cons hadj' q₀, ?_⟩; rw [hcopy, Walk.map_cons, hq₀]
  obtain ⟨v₀, rfl⟩ := hno_inr v p.start_mem_support
  obtain ⟨p₀, hp₀⟩ := liftGen p hno_inr v₀ v₀ rfl rfl
  exact hG.isAcyclic p₀ (by change p₀.map ι = p at hp₀; rw [← hp₀] at hp; exact hp.of_map)
private lemma extGraph_dist_inl {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) (r : V) (l : ℕ) (c : depthLayer G r l → ℕ) (u : V) :
    (extGraph G r l c).dist (Sum.inl r) (Sum.inl u) = G.dist r u := by
  let ι : G ↪g extGraph G r l c := ⟨⟨Sum.inl, Sum.inl_injective⟩, Iff.rfl⟩
  have htree := extGraph_isTree hG r l c
  have huniq : (hG.uniquePath r u).map ι.toHom = htree.uniquePath (Sum.inl r) (Sum.inl u) :=
    htree.uniquePath_eq_of_isPath ((hG.uniquePath_isPath r u).map (f := ι.toHom) ι.injective)
  rw [← htree.uniquePath_length_eq_dist, ← huniq, Walk.length_map, hG.uniquePath_length_eq_dist]
private lemma extGraph_dist_inr {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) (r : V) (l : ℕ) (c : depthLayer G r l → ℕ)
    (p : Σ u : depthLayer G r l, Fin (c u)) :
    (extGraph G r l c).dist (Sum.inl r) (Sum.inr p) = l + 1 := by
  let ι : G ↪g extGraph G r l c := ⟨⟨Sum.inl, Sum.inl_injective⟩, Iff.rfl⟩
  have htree := extGraph_isTree hG r l c
  have hadj : (extGraph G r l c).Adj (Sum.inl p.1.1) (Sum.inr p) := rfl
  have hnotmem : Sum.inr p ∉ ((hG.uniquePath r p.1.1).map ι.toHom).support := by
    rw [Walk.support_map]; simp [ι]
  have huniq : ((hG.uniquePath r p.1.1).map ι.toHom).concat hadj =
      htree.uniquePath (Sum.inl r) (Sum.inr p) := htree.uniquePath_eq_of_isPath
    (((hG.uniquePath_isPath r p.1.1).map (f := ι.toHom) ι.injective).concat hnotmem hadj)
  rw [← htree.uniquePath_length_eq_dist, ← huniq, Walk.length_concat, Walk.length_map,
    hG.uniquePath_length_eq_dist, mem_depthLayer_iff.mp p.1.2]
private lemma extGraph_depth_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) (r : V) (l : ℕ) (hdepth : ∀ v : V, G.dist r v ≤ l)
    (c : depthLayer G r l → ℕ) (x : ExtVert G r l c) :
    (extGraph G r l c).dist (Sum.inl r) x ≤ l + 1 := by
  cases x with
  | inl u => rw [extGraph_dist_inl hG r l c u]; exact (hdepth u).trans (Nat.le_succ l)
  | inr p => rw [extGraph_dist_inr hG r l c p]
private lemma extGraph_depthLayer_le_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) (r : V) {l j : ℕ} (hj : j ≤ l) (c : depthLayer G r l → ℕ) :
    (depthLayer (extGraph G r l c) (Sum.inl r) j).card = (depthLayer G r j).card := by
  classical
  have hset : depthLayer (extGraph G r l c) (Sum.inl r) j =
      (depthLayer G r j).image (Sum.inl : V → ExtVert G r l c) := by
    ext x; cases x with
    | inl v => simp [extGraph_dist_inl hG r l c v]
    | inr p => simp only [mem_depthLayer_iff, extGraph_dist_inr hG r l c p, Finset.mem_image,
        reduceCtorEq, and_false, exists_false, iff_false]; omega
  rw [hset, Finset.card_image_of_injective _ Sum.inl_injective]
private lemma extGraph_depthLayer_succ_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) (r : V) (l : ℕ) (hdepth : ∀ v : V, G.dist r v ≤ l)
    (c : depthLayer G r l → ℕ) :
    (depthLayer (extGraph G r l c) (Sum.inl r) (l + 1)).card = ∑ u : depthLayer G r l, c u := by
  classical
  have hset : depthLayer (extGraph G r l c) (Sum.inl r) (l + 1) =
      Finset.univ.image (Sum.inr : (Σ u : depthLayer G r l, Fin (c u)) → ExtVert G r l c) := by
    ext x; cases x with
    | inl v => simp only [mem_depthLayer_iff, extGraph_dist_inl hG r l c v, Finset.mem_image,
        Finset.mem_univ, reduceCtorEq, and_false, exists_false, iff_false]; have := hdepth v; omega
    | inr p => simp [extGraph_dist_inr hG r l c p]
  rw [hset, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
    Fintype.card_sigma]; simp
private lemma extGraph_prod_lt_succ {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) (r : V) (l : ℕ) (hdepth : ∀ v : V, G.dist r v ≤ l)
    (c : depthLayer G r l → ℕ) (f : ExtVert G r l c → ℝ) :
    (∏ x ∈ @Finset.filter (ExtVert G r l c)
        (fun x ↦ (extGraph G r l c).dist (Sum.inl r) x < l + 1)
        (Classical.decPred _) Finset.univ, f x) = ∏ v : V, f (Sum.inl v) := by
  classical
  have hset : @Finset.filter (ExtVert G r l c)
      (fun x ↦ (extGraph G r l c).dist (Sum.inl r) x < l + 1) (Classical.decPred _) Finset.univ =
      Finset.univ.image (Sum.inl : V → ExtVert G r l c) := by
    ext x; cases x with
    | inl v => simp [extGraph_dist_inl hG r l c v, hdepth v]
    | inr p => simp [extGraph_dist_inr hG r l c p]
  rw [hset, Finset.prod_image (fun _ _ _ _ h ↦ Sum.inl_injective h)]
private def extGraphClosedBallToBase {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) (r : V) (l : ℕ) (c : depthLayer G r l → ℕ)
    (x : (extGraph G r l c).closedBallSet (Sum.inl r) l) : V :=
  match h : x.1 with
  | Sum.inl u => u
  | Sum.inr p => absurd (by
      have h1 := (mem_closedBallSet_iff_dist_le (extGraph_connected hG.connected r l c)).mp x.2
      rw [h, extGraph_dist_inr hG r l c p] at h1; exact h1) (by omega)
private lemma extGraphClosedBallToBase_inl {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) (r : V) (l : ℕ) (c : depthLayer G r l → ℕ)
    (x : (extGraph G r l c).closedBallSet (Sum.inl r) l) (u : V) (hx : x.1 = Sum.inl u) :
    extGraphClosedBallToBase hG r l c x = u := by
  rcases x with ⟨xv, hxv⟩; dsimp only at hx; subst hx; rfl
private def extGraph_closedBall_iso {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) (r : V) (l : ℕ) (hdepth : ∀ v : V, G.dist r v ≤ l)
    (c : depthLayer G r l → ℕ) :
    PointedIso ((extGraph G r l c).closedBallGraph (Sum.inl r) l)
      ((extGraph G r l c).closedBallRoot (Sum.inl r) l) G r :=
  have hnot_inr : ∀ p : Σ u : depthLayer G r l, Fin (c u),
      Sum.inr p ∉ (extGraph G r l c).closedBallSet (Sum.inl r) l := fun p hp ↦ by
    have h1 := (mem_closedBallSet_iff_dist_le (extGraph_connected hG.connected r l c)).mp hp
    rw [extGraph_dist_inr hG r l c p] at h1; omega
  ⟨⟨⟨extGraphClosedBallToBase hG r l c,
     fun u ↦ ⟨Sum.inl u, (mem_closedBallSet_iff_dist_le (extGraph_connected hG.connected r l c)).mpr
       (by rw [extGraph_dist_inl hG r l c u]; exact hdepth u)⟩,
     fun x ↦ by
       cases hx : x.1 with
       | inl u =>
         apply Subtype.ext; change Sum.inl (extGraphClosedBallToBase hG r l c x) = x.1
         rw [extGraphClosedBallToBase_inl hG r l c x u hx, hx]
       | inr p => exact absurd (hx ▸ x.2) (hnot_inr p), fun _ ↦ rfl⟩, fun {x y} ↦ by
    cases hx : x.1 with
    | inr p => exact absurd (hx ▸ x.2) (hnot_inr p)
    | inl u => cases hy : y.1 with
      | inr q => exact absurd (hy ▸ y.2) (hnot_inr q)
      | inl v =>
        change G.Adj (extGraphClosedBallToBase hG r l c x)
          (extGraphClosedBallToBase hG r l c y) ↔ (extGraph G r l c).Adj x.1 y.1
        rw [extGraphClosedBallToBase_inl hG r l c x u hx,
          extGraphClosedBallToBase_inl hG r l c y v hy, hx, hy]; rfl⟩, rfl⟩
private noncomputable def extClass {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) (r : V) (l : ℕ) (c : depthLayer G r l → ℕ) : RootedCountableClass :=
  RootedCountableClass.mk
    (RootedCountableGraph.ofCountable (extGraph G r l c)
      (extGraph_connected hG.connected r l c) (Sum.inl r))
private lemma extClass_ballClass {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) (r : V) (l : ℕ) (hdepth : ∀ v : V, G.dist r v ≤ l)
    (c : depthLayer G r l → ℕ) :
    (extClass hG r l c).ballClass l =
      RootedCountableClass.mk (RootedCountableGraph.ofCountable G hG.connected r) := by
  rw [extClass, RootedCountableClass.ballClass_mk, RootedCountableClass.mk_eq_iff]
  let x := RootedCountableGraph.ofCountable (extGraph G r l c)
    (extGraph_connected hG.connected r l c) (Sum.inl r)
  let e := RootedCountableGraph.ofCountablePointedIso (extGraph G r l c)
    (extGraph_connected hG.connected r l c) (Sum.inl r)
  exact ⟨(x.closedBallPointedIso l).trans ((e.symm.restrictClosedBall l).trans
    ((extGraph_closedBall_iso hG r l hdepth c).trans
      (RootedCountableGraph.ofCountablePointedIso G hG.connected r)))⟩
private abbrev autGroup {V : Type*} (G : SimpleGraph V) (r : V) : Type _ := PointedIso G r G r
private instance instGroupAutGroup {V : Type*} (G : SimpleGraph V) (r : V) :
    Group (autGroup G r) where
  mul f g := g.trans f; one := PointedIso.refl G r; inv f := f.symm
  mul_assoc _ _ _ := PointedIso.ext (RelIso.ext fun _ ↦ rfl)
  one_mul _ := PointedIso.ext (RelIso.ext fun _ ↦ rfl)
  mul_one _ := PointedIso.ext (RelIso.ext fun _ ↦ rfl)
  inv_mul_cancel f := PointedIso.ext (RelIso.ext fun x ↦ f.symm_apply_apply x)
private lemma autGroup_action_mem_depthLayer {V : Type*} [Fintype V] {G : SimpleGraph V} {r : V}
    {l : ℕ} (σ : autGroup G r) (u : depthLayer G r l) : σ u.1 ∈ depthLayer G r l := by
  rw [mem_depthLayer_iff, pointedIso_dist_root σ u.1, mem_depthLayer_iff.mp u.2]
private instance instMulActionAutGroup {V : Type*} [Fintype V] (G : SimpleGraph V) (r : V)
    (l : ℕ) : MulAction (autGroup G r) (depthLayer G r l → ℕ) where
  smul σ c := fun u ↦ c ⟨σ.symm u.1, autGroup_action_mem_depthLayer σ.symm u⟩
  one_smul _ := rfl; mul_smul _ _ _ := rfl
private abbrev LeafEquiv {V : Type*} [Fintype V] {G : SimpleGraph V} {r : V} {l : ℕ}
    (c₁ c₂ : depthLayer G r l → ℕ) (σ : autGroup G r) : Type _ :=
  ∀ u : depthLayer G r l, Fin (c₁ u) ≃ Fin (c₂ ⟨σ u.1, autGroup_action_mem_depthLayer σ u⟩)
private def restrictExtIso {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) (r : V) (l : ℕ) (hdepth : ∀ v : V, G.dist r v ≤ l)
    {c₁ c₂ : depthLayer G r l → ℕ}
    (f : PointedIso (extGraph G r l c₁) (Sum.inl r) (extGraph G r l c₂) (Sum.inl r)) :
    autGroup G r :=
  ((extGraph_closedBall_iso hG r l hdepth c₁).symm.trans (f.restrictClosedBall l)).trans
    (extGraph_closedBall_iso hG r l hdepth c₂)
private lemma extIso_map_inl {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) (r : V) (l : ℕ) (hdepth : ∀ v : V, G.dist r v ≤ l)
    {c₁ c₂ : depthLayer G r l → ℕ}
    (f : PointedIso (extGraph G r l c₁) (Sum.inl r) (extGraph G r l c₂) (Sum.inl r)) (u : V) :
    f (Sum.inl u) = Sum.inl (restrictExtIso hG r l hdepth f u) := by
  have hdist : (extGraph G r l c₂).dist (Sum.inl r) (f (Sum.inl u)) ≤ l := by
    rw [pointedIso_dist_root f (Sum.inl u), extGraph_dist_inl hG r l c₁ u]; exact hdepth u
  cases h : f (Sum.inl u) with
  | inr q => rw [h, extGraph_dist_inr hG r l c₂ q] at hdist; omega
  | inl v =>
    suffices restrictExtIso hG r l hdepth f u = v by rw [this]
    have hval : (f.restrictClosedBall l ((extGraph_closedBall_iso hG r l hdepth c₁).symm u)).1 =
        Sum.inl v := by rw [PointedIso.restrictClosedBall_apply_val]; exact h
    exact extGraphClosedBallToBase_inl hG r l c₂ _ v hval
private lemma extIso_map_inr_exists {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) (r : V) (l : ℕ) (hdepth : ∀ v : V, G.dist r v ≤ l)
    {c₁ c₂ : depthLayer G r l → ℕ}
    (f : PointedIso (extGraph G r l c₁) (Sum.inl r) (extGraph G r l c₂) (Sum.inl r))
    (u : depthLayer G r l) (i : Fin (c₁ u)) :
    ∃ j : Fin (c₂ ⟨restrictExtIso hG r l hdepth f u.1,
      autGroup_action_mem_depthLayer (restrictExtIso hG r l hdepth f) u⟩),
      f (Sum.inr ⟨u, i⟩) = Sum.inr ⟨⟨restrictExtIso hG r l hdepth f u.1,
        autGroup_action_mem_depthLayer (restrictExtIso hG r l hdepth f) u⟩, j⟩ := by
  cases h : f (Sum.inr ⟨u, i⟩) with
  | inl v =>
    have hd := pointedIso_dist_root f (Sum.inr ⟨u, i⟩)
    rw [h, extGraph_dist_inl hG r l c₂ v, extGraph_dist_inr hG r l c₁ ⟨u, i⟩] at hd
    have := hdepth v; omega
  | inr q =>
    have hq : q.1 = ⟨restrictExtIso hG r l hdepth f u.1,
        autGroup_action_mem_depthLayer (restrictExtIso hG r l hdepth f) u⟩ := by
      have hadj : (extGraph G r l c₂).Adj (f (Sum.inl u.1)) (f (Sum.inr ⟨u, i⟩)) :=
        f.map_adj_iff.mpr rfl
      rw [extIso_map_inl hG r l hdepth f u.1, h] at hadj; exact Subtype.ext hadj.symm
    rcases q with ⟨a, b⟩; dsimp only at hq; subst hq; exact ⟨b, rfl⟩
private def extIso_leafEquiv {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) (r : V) (l : ℕ) (hdepth : ∀ v : V, G.dist r v ≤ l)
    {c₁ c₂ : depthLayer G r l → ℕ}
    (f : PointedIso (extGraph G r l c₁) (Sum.inl r) (extGraph G r l c₂) (Sum.inl r)) :
    LeafEquiv c₁ c₂ (restrictExtIso hG r l hdepth f) := fun u ↦
  let σ := restrictExtIso hG r l hdepth f
  let w : depthLayer G r l := ⟨σ u.1, autGroup_action_mem_depthLayer σ u⟩
  have hsymm : restrictExtIso hG r l hdepth f.symm = σ.symm :=
    PointedIso.ext (RelIso.ext fun v ↦ Sum.inl.inj (by
      change Sum.inl (restrictExtIso hG r l hdepth f.symm v) = Sum.inl (σ.symm v)
      rw [← extIso_map_inl hG r l hdepth f.symm v]
      have h := extIso_map_inl hG r l hdepth f (σ.symm v)
      rw [σ.apply_symm_apply] at h; rw [← h, f.symm_apply_apply]))
  have hbwd_ex : ∀ j : Fin (c₂ w), ∃ i : Fin (c₁ u), f.symm (Sum.inr ⟨w, j⟩) = Sum.inr ⟨u, i⟩ :=
    fun j ↦ by
      obtain ⟨i, hi⟩ := extIso_map_inr_exists hG r l hdepth f.symm w j
      have hu : (⟨restrictExtIso hG r l hdepth f.symm w.1,
          autGroup_action_mem_depthLayer (restrictExtIso hG r l hdepth f.symm) w⟩ :
          depthLayer G r l) = u := Subtype.ext (by rw [hsymm]; exact σ.symm_apply_apply u.1)
      have hcast : ∀ {a b : depthLayer G r l} (h : a = b) (i : Fin (c₁ a)),
          (Sum.inr ⟨a, i⟩ : ExtVert G r l c₁) = Sum.inr ⟨b, Fin.cast (congrArg c₁ h) i⟩ := by
        rintro a _ rfl _; rfl
      exact ⟨Fin.cast (congrArg c₁ hu) i, hi.trans (hcast hu i)⟩
  ⟨fun i ↦ (extIso_map_inr_exists hG r l hdepth f u i).choose, fun j ↦ (hbwd_ex j).choose,
   fun i ↦ eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj (show (Sum.inr ⟨u, _⟩ :
     ExtVert G r l c₁) = Sum.inr ⟨u, i⟩ by
       rw [← (hbwd_ex _).choose_spec, ← (extIso_map_inr_exists hG r l hdepth f u i).choose_spec,
         f.symm_apply_apply]))).2,
   fun j ↦ eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj (show (Sum.inr ⟨w, _⟩ :
     ExtVert G r l c₂) = Sum.inr ⟨w, j⟩ by
       rw [← (extIso_map_inr_exists hG r l hdepth f u _).choose_spec, ← (hbwd_ex j).choose_spec,
         f.apply_symm_apply]))).2⟩
private lemma extIso_smul_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    {r : V} {l : ℕ} {c₁ c₂ : depthLayer G r l → ℕ} {σ : autGroup G r}
    (π : LeafEquiv c₁ c₂ σ) : σ • c₁ = c₂ := by
  ext w; let u : depthLayer G r l := ⟨σ.symm w.1, autGroup_action_mem_depthLayer σ.symm w⟩
  have hcard := Fintype.card_congr (π u); simp only [Fintype.card_fin] at hcard
  rwa [show (⟨σ u.1, autGroup_action_mem_depthLayer σ u⟩ : depthLayer G r l) = w from
    Subtype.ext (σ.apply_symm_apply w.1)] at hcard
private def liftExtIso {V : Type*} [Fintype V] {G : SimpleGraph V} (r : V) (l : ℕ)
    {c₁ c₂ : depthLayer G r l → ℕ} (σ : autGroup G r) (π : LeafEquiv c₁ c₂ σ) :
    PointedIso (extGraph G r l c₁) (Sum.inl r) (extGraph G r l c₂) (Sum.inl r) :=
  let σL : depthLayer G r l ≃ depthLayer G r l :=
    ⟨fun u ↦ ⟨σ u.1, autGroup_action_mem_depthLayer σ u⟩,
     fun w ↦ ⟨σ.symm w.1, autGroup_action_mem_depthLayer σ.symm w⟩,
     fun u ↦ Subtype.ext (σ.symm_apply_apply u.1), fun w ↦ Subtype.ext (σ.apply_symm_apply w.1)⟩
  ⟨⟨⟨fun x ↦ match x with | Sum.inl v => Sum.inl (σ v) | Sum.inr ⟨u, i⟩ => Sum.inr ⟨σL u, π u i⟩,
     fun y ↦ match y with
       | Sum.inl v => Sum.inl (σ.symm v)
       | Sum.inr ⟨w, j⟩ => Sum.inr ⟨σL.symm w, (π (σL.symm w)).symm
           (Fin.cast (congrArg c₂ (σL.apply_symm_apply w).symm) j)⟩,
     fun x ↦ by
       cases x with
       | inl v => exact congrArg Sum.inl (σ.symm_apply_apply v)
       | inr p =>
         rcases p with ⟨u, i⟩; refine congrArg Sum.inr (Sigma.ext (σL.symm_apply_apply u) ?_)
         have haux : ∀ {a b : depthLayer G r l} (hab : a = b) (j : Fin (c₂ (σL b))),
             HEq ((π a).symm (Fin.cast (congrArg (fun z ↦ c₂ (σL z)) hab.symm) j))
               ((π b).symm j) := by rintro a _ rfl _; rfl
         exact (haux (σL.symm_apply_apply u) (π u i)).trans (by rw [(π u).symm_apply_apply]),
     fun y ↦ by
       cases y with
       | inl v => exact congrArg Sum.inl (σ.apply_symm_apply v)
       | inr q =>
         rcases q with ⟨w, j⟩; refine congrArg Sum.inr (Sigma.ext (σL.apply_symm_apply w) ?_)
         rw [(π (σL.symm w)).apply_symm_apply]
         exact (Fin.heq_ext_iff (congrArg c₂ (σL.apply_symm_apply w))).mpr rfl⟩, fun {a b} ↦ by
     cases a with
     | inl u => cases b with
       | inl v => exact σ.map_adj_iff
       | inr q => change σ u = σ q.1.1 ↔ u = q.1.1; exact σ.toIso.injective.eq_iff
     | inr p => cases b with
       | inl v => change σ p.1.1 = σ v ↔ p.1.1 = v; exact σ.toIso.injective.eq_iff
       | inr q => exact Iff.rfl⟩, congrArg Sum.inl σ.map_root⟩
private lemma extClass_eq_iff_orbit {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) (r : V) (l : ℕ) (hdepth : ∀ v : V, G.dist r v ≤ l)
    (c₁ c₂ : depthLayer G r l → ℕ) :
    extClass hG r l c₁ = extClass hG r l c₂ ↔ c₂ ∈ MulAction.orbit (autGroup G r) c₁ := by
  rw [extClass, extClass, RootedCountableClass.mk_eq_iff]; constructor
  · rintro ⟨e⟩
    let f := ((RootedCountableGraph.ofCountablePointedIso (extGraph G r l c₁)
      (extGraph_connected hG.connected r l c₁) (Sum.inl r)).trans e).trans
      (RootedCountableGraph.ofCountablePointedIso (extGraph G r l c₂)
        (extGraph_connected hG.connected r l c₂) (Sum.inl r)).symm
    exact ⟨restrictExtIso hG r l hdepth f, extIso_smul_eq (extIso_leafEquiv hG r l hdepth f)⟩
  · rintro ⟨σ, rfl⟩
    let π : LeafEquiv c₁ (σ • c₁) σ := fun u ↦ (Fin.castOrderIso (by
      change c₁ u = c₁ ⟨σ.symm (σ u.1), _⟩
      congr 1; exact Subtype.ext (σ.symm_apply_apply u.1).symm)).toEquiv
    exact ⟨((RootedCountableGraph.ofCountablePointedIso (extGraph G r l c₁)
      (extGraph_connected hG.connected r l c₁) (Sum.inl r)).symm.trans (liftExtIso r l σ π)).trans
      (RootedCountableGraph.ofCountablePointedIso (extGraph G r l (σ • c₁))
        (extGraph_connected hG.connected r l (σ • c₁)) (Sum.inl r))⟩
private lemma extGraph_aut_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) (r : V) (l : ℕ) (hdepth : ∀ v : V, G.dist r v ≤ l)
    (c : depthLayer G r l → ℕ) :
    Nat.card (PointedIso (extGraph G r l c) (Sum.inl r) (extGraph G r l c) (Sum.inl r)) =
      Nat.card (MulAction.stabilizer (autGroup G r) c) *
        ∏ u : depthLayer G r l, Nat.factorial (c u) := by
  classical
  let eqv : PointedIso (extGraph G r l c) (Sum.inl r) (extGraph G r l c) (Sum.inl r) ≃
      (Σ σ : autGroup G r, LeafEquiv c c σ) :=
    ⟨fun f ↦ ⟨restrictExtIso hG r l hdepth f, extIso_leafEquiv hG r l hdepth f⟩,
     fun ⟨σ, π⟩ ↦ liftExtIso r l σ π,
     fun f ↦ PointedIso.ext (RelIso.ext fun x ↦ by
       cases x with
       | inl v => exact (extIso_map_inl hG r l hdepth f v).symm
       | inr p =>
         rcases p with ⟨u, i⟩
         change Sum.inr ⟨⟨restrictExtIso hG r l hdepth f u.1, _⟩,
           (extIso_map_inr_exists hG r l hdepth f u i).choose⟩ = f (Sum.inr ⟨u, i⟩)
         exact (extIso_map_inr_exists hG r l hdepth f u i).choose_spec.symm),
     fun ⟨σ, π⟩ ↦ by
       have hσ : restrictExtIso hG r l hdepth (liftExtIso r l σ π) = σ :=
         PointedIso.ext (RelIso.ext fun v ↦
           Sum.inl.inj (extIso_map_inl hG r l hdepth (liftExtIso r l σ π) v).symm)
       refine Sigma.ext hσ ?_
       have haux : ∀ {σ' : autGroup G r} (h : σ' = σ) (π' : LeafEquiv c c σ'),
           (∀ u i, (Sum.inr ⟨⟨σ' u.1, autGroup_action_mem_depthLayer σ' u⟩, π' u i⟩ :
             ExtVert G r l c) = Sum.inr ⟨⟨σ u.1, autGroup_action_mem_depthLayer σ u⟩, π u i⟩) →
           HEq π' π := fun h π' heq ↦ by
         subst h; exact heq_of_eq (funext fun u ↦ Equiv.ext fun i ↦
           eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj (heq u i))).2)
       exact haux hσ _ fun u i ↦ by
         change Sum.inr ⟨⟨restrictExtIso hG r l hdepth (liftExtIso r l σ π) u.1, _⟩,
           (extIso_map_inr_exists hG r l hdepth (liftExtIso r l σ π) u i).choose⟩ =
           (liftExtIso r l σ π) (Sum.inr ⟨u, i⟩)
         exact (extIso_map_inr_exists hG r l hdepth (liftExtIso r l σ π) u i).choose_spec.symm⟩
  have _ : Finite (autGroup G r) :=
    Finite.of_injective (fun f : autGroup G r ↦ (f : V → V)) DFunLike.coe_injective
  let _ : Fintype (autGroup G r) := Fintype.ofFinite _
  rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hterm : ∀ σ : autGroup G r, Fintype.card (LeafEquiv c c σ) =
      if σ ∈ MulAction.stabilizer (autGroup G r) c then
        ∏ u : depthLayer G r l, Nat.factorial (c u) else 0 := fun σ ↦ by
    by_cases hσ : σ ∈ MulAction.stabilizer (autGroup G r) c
    · rw [ite_eq_left hσ, Fintype.card_pi]; refine Finset.prod_congr rfl fun u _ ↦ ?_
      have hc : c u = c ⟨σ u.1, autGroup_action_mem_depthLayer σ u⟩ := by
        have h := congrFun (MulAction.mem_stabilizer_iff.mp hσ)
          ⟨σ u.1, autGroup_action_mem_depthLayer σ u⟩
        change c ⟨σ.symm (σ u.1), _⟩ = c ⟨σ u.1, _⟩ at h
        rwa [show (⟨σ.symm (σ u.1), autGroup_action_mem_depthLayer σ.symm
          ⟨σ u.1, autGroup_action_mem_depthLayer σ u⟩⟩ : depthLayer G r l) = u from
          Subtype.ext (σ.symm_apply_apply u.1)] at h
      rw [Fintype.card_equiv (Fin.castOrderIso hc).toEquiv, Fintype.card_fin]
    · rw [ite_eq_right hσ]
      have _ : IsEmpty (LeafEquiv c c σ) :=
        ⟨fun π ↦ hσ (MulAction.mem_stabilizer_iff.mpr (extIso_smul_eq π))⟩
      exact Fintype.card_eq_zero
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  congr 1; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
private lemma extGraph_neighborSet_ncard_inl {V : Type*} [Fintype V] {G : SimpleGraph V}
    (r : V) (l : ℕ) (c : depthLayer G r l → ℕ) (v : V) :
    ((extGraph G r l c).neighborSet (Sum.inl v)).ncard =
      @dite ℕ (v ∈ depthLayer G r l) (Classical.decPred _ v)
        (fun hv ↦ (G.neighborSet v).ncard + c ⟨v, hv⟩) (fun _ ↦ (G.neighborSet v).ncard) := by
  classical
  let R : Set (ExtVert G r l c) :=
    {x | ∃ p : Σ u : depthLayer G r l, Fin (c u), x = Sum.inr p ∧ p.1.1 = v}
  have h1 : (extGraph G r l c).neighborSet (Sum.inl v) = (Sum.inl '' G.neighborSet v) ∪ R := by
    ext x; cases x with
    | inl w => simp [extGraph, R]
    | inr p =>
      simp only [mem_neighborSet, extGraph, Set.mem_union, Set.mem_image, reduceCtorEq, and_false,
        exists_false, false_or, R, Set.mem_ofPred_eq, Sum.inr.injEq, exists_eq_left']; exact eq_comm
  have hdisj : Disjoint (Sum.inl '' G.neighborSet v) R := by
    rw [Set.disjoint_left]; rintro _ ⟨_, _, rfl⟩ ⟨_, h, _⟩; exact Sum.inl_ne_inr h
  rw [h1, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ Sum.inl_injective]
  by_cases hv : v ∈ depthLayer G r l
  · rw [dite_eq_left hv]; congr 1
    let g : Fin (c ⟨v, hv⟩) → ExtVert G r l c := fun i ↦ Sum.inr ⟨⟨v, hv⟩, i⟩
    have hginj : Function.Injective g := fun _ _ h ↦
      eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2
    have hset : R = Set.range g := by
      ext x; exact ⟨by rintro ⟨⟨u, i⟩, rfl, rfl⟩; exact ⟨i, rfl⟩,
        by rintro ⟨i, rfl⟩; exact ⟨⟨⟨v, hv⟩, i⟩, rfl, rfl⟩⟩
    rw [hset, Set.ncard_range_of_injective hginj, Nat.card_fin]
  · rw [dite_eq_right hv]
    have hemp : R = ∅ := by
      ext x; simp only [R, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
        not_and]; rintro ⟨u, _⟩ _ rfl; exact hv u.2
    rw [hemp, Set.ncard_empty, add_zero]
private lemma leaf_neighborSet_ncard_eq_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) (r : V) {l : ℕ} (hl : 1 ≤ l) (hdepth : ∀ v : V, G.dist r v ≤ l)
    {v : V} (hv : v ∈ depthLayer G r l) : (G.neighborSet v).ncard = 1 := by
  have hv_ne : v ≠ r := by
    rintro rfl; have := mem_depthLayer_iff.mp hv; rw [dist_self] at this; omega
  have hset : G.neighborSet v = {hG.treeParent r v} := by
    ext w; rw [mem_neighborSet, Set.mem_singleton_iff]
    refine ⟨fun hadj ↦ ?_, fun h ↦ h ▸ (hG.isChild_treeParent hv_ne).adj.symm⟩
    rcases (hG.adj_iff_isChild_or_isChild (o := r)).mp hadj with hchild | hup
    · have hd := hchild.vertexLength_eq
      rw [vertexLength_def, vertexLength_def, mem_depthLayer_iff.mp hv] at hd
      have := hdepth w; omega
    · exact ((hG.treeParent_eq_iff hv_ne).mpr hup).symm
  rw [hset, Set.ncard_singleton]
private lemma extGraph_limitBallProb_formula {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) (r : V) {l : ℕ} (hl : 1 ≤ l) (hdepth : ∀ v : V, G.dist r v ≤ l)
    (c : depthLayer G r l → ℕ) :
    limitBallProb (l + 1) (extClass hG r l c) =
      9 * (4 / 27 : ℝ) ^ (∑ j ∈ Finset.range l, (depthLayer G r j).card) *
        (4 / 27 : ℝ) ^ (depthLayer G r l).card *
        ((∑ u : depthLayer G r l, (c u : ℝ)) *
          ∏ u : depthLayer G r l, (((c u + 1 : ℕ) : ℝ) / (3 : ℝ) ^ c u)) *
        (1 / (Nat.card (MulAction.stabilizer (autGroup G r) c) : ℝ)) *
        ∏ v ∈ @Finset.filter V (fun v ↦ G.dist r v < l) (Classical.decPred _) Finset.univ,
          ((Nat.factorial (G.neighborSet v).ncard) : ℝ) := by
  classical
  rw [extClass, limitBallProb_mk_eq_raw (extGraph_isTree hG r l c) (Sum.inl r) (by omega)
    (extGraph_depth_le hG r l hdepth c)]; simp only [treeBallLimitProbRaw]
  have hsum_range : ∑ j ∈ Finset.range (l + 1),
      (depthLayer (extGraph G r l c) (Sum.inl r) j).card =
      (∑ j ∈ Finset.range l, (depthLayer G r j).card) + (depthLayer G r l).card := by
    rw [Finset.sum_range_succ, extGraph_depthLayer_le_card hG r le_rfl c]; congr 1
    exact Finset.sum_congr rfl fun j hj ↦
      extGraph_depthLayer_le_card hG r (Nat.le_of_lt (Finset.mem_range.mp hj)) c
  have hdeg_prod : ∏ v : V, ((Nat.factorial ((extGraph G r l c).neighborSet (Sum.inl v)).ncard) :
      ℝ) = (∏ v ∈ @Finset.filter V (fun v ↦ G.dist r v < l) (Classical.decPred _) Finset.univ,
        ((Nat.factorial (G.neighborSet v).ncard) : ℝ)) *
        (∏ u : depthLayer G r l, ((Nat.factorial (c u + 1)) : ℝ)) := by
    let F_lt := @Finset.filter V (fun v ↦ G.dist r v < l) (Classical.decPred _) Finset.univ
    have hsplit : (Finset.univ : Finset V) = F_lt ∪ depthLayer G r l := by
      ext v; simp only [F_lt, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
        mem_depthLayer_iff, true_iff]; have := hdepth v; omega
    have hdisj : Disjoint F_lt (depthLayer G r l) := Finset.disjoint_left.mpr fun v h1 h2 ↦ by
      simp only [F_lt, Finset.mem_filter, Finset.mem_univ, true_and] at h1
      rw [mem_depthLayer_iff] at h2; omega
    have hps : ∏ v : V, ((Nat.factorial ((extGraph G r l c).neighborSet (Sum.inl v)).ncard) : ℝ) =
        (∏ v ∈ F_lt, ((Nat.factorial ((extGraph G r l c).neighborSet (Sum.inl v)).ncard) : ℝ)) *
        (∏ v ∈ depthLayer G r l,
          ((Nat.factorial ((extGraph G r l c).neighborSet (Sum.inl v)).ncard) : ℝ)) := by
      rw [← Finset.prod_union hdisj, ← hsplit]
    rw [hps]; congr 1
    · exact Finset.prod_congr rfl fun v hv ↦ by
        rw [extGraph_neighborSet_ncard_inl r l c v,
          dite_eq_right (Finset.disjoint_left.mp hdisj hv)]
    · rw [← Finset.prod_coe_sort (depthLayer G r l)]
      exact Finset.prod_congr rfl fun u _ ↦ by
        rw [extGraph_neighborSet_ncard_inl r l c u.1, dite_eq_left u.2,
          leaf_neighborSet_ncard_eq_one hG r hl hdepth u.2, add_comm]
  rw [hsum_range, pow_add, extGraph_depthLayer_succ_card hG r l hdepth c,
    extGraph_aut_card hG r l hdepth c, extGraph_prod_lt_succ hG r l hdepth c, hdeg_prod]
  have hpow3 : (3 : ℝ) ^ (∑ u : depthLayer G r l, c u) = ∏ u : depthLayer G r l, (3 : ℝ) ^ c u :=
    (Finset.prod_pow_eq_pow_sum _ _ _).symm
  have hfact_div : (∏ u : depthLayer G r l, ((Nat.factorial (c u + 1)) : ℝ)) /
        ((∏ u : depthLayer G r l, (3 : ℝ) ^ c u) *
          (∏ u : depthLayer G r l, ((Nat.factorial (c u)) : ℝ))) =
      ∏ u : depthLayer G r l, (((c u + 1 : ℕ) : ℝ) / (3 : ℝ) ^ c u) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun u _ ↦ by
      rw [Nat.factorial_succ]; push_cast
      have hf : ((Nat.factorial (c u)) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h3 : (3 : ℝ) ^ c u ≠ 0 := by positivity
      field_simp [hf, h3]
  have h3p : (∏ u : depthLayer G r l, (3 : ℝ) ^ c u) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by positivity
  have hfp : (∏ u : depthLayer G r l, ((Nat.factorial (c u)) : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hstab_pos : (Nat.card (MulAction.stabilizer (autGroup G r) c) : ℝ) ≠ 0 := by
    have _ : Finite (autGroup G r) :=
      Finite.of_injective (fun f : autGroup G r ↦ (f : V → V)) DFunLike.coe_injective
    have _ : Nonempty (MulAction.stabilizer (autGroup G r) c) := ⟨1⟩
    exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [hpow3, ← hfact_div, Nat.cast_sum, Nat.cast_mul, Nat.cast_prod]
  field_simp [h3p, hfp, hstab_pos]
private lemma exists_extClass_of_ballClass_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) (r : V) (l : ℕ) {F' : RootedCountableClass} (hFT' : IsFiniteRootedTree F')
    (hball_self : F'.ballClass (l + 1) = F')
    (hball_l : F'.ballClass l =
      RootedCountableClass.mk (RootedCountableGraph.ofCountable G hG.connected r)) :
    ∃ c : depthLayer G r l → ℕ, F' = extClass hG r l c := by
  classical
  obtain ⟨y, rfl, hyfin, hytree⟩ := hFT'; let _ : Fintype y.verts := hyfin.fintype
  have hydist : ∀ w : y.verts, y.graph.dist y.root w ≤ l + 1 := dist_le_of_ballClass_eq hball_self
  rw [RootedCountableClass.ballClass_mk, RootedCountableClass.mk_eq_iff] at hball_l
  obtain ⟨e₀⟩ := hball_l
  let e : PointedIso (y.ballGraph l) (y.ballRoot l) G r :=
    ((y.closedBallPointedIso l).symm.trans e₀).trans
      (RootedCountableGraph.ofCountablePointedIso G hG.connected r).symm
  have hmem_l : ∀ w : y.verts, y.graph.dist y.root w ≤ l → w ∈ y.graph.closedBallSet y.root l :=
    fun _ hw ↦ (mem_closedBallSet_iff_dist_le y.connected).mpr hw
  have hpar_dist : ∀ w : y.verts, y.graph.dist y.root w = l + 1 →
      y.graph.dist y.root (hytree.treeParent y.root w) = l := fun w hw ↦ by
    have hne : w ≠ y.root := by rintro rfl; simp at hw
    have hlen := hytree.vertexLength_treeParent_add_one hne
    rw [vertexLength_def, vertexLength_def, hw] at hlen; omega
  have hpar_layer : ∀ w : y.verts, (hw : y.graph.dist y.root w = l + 1) →
      e ⟨hytree.treeParent y.root w, hmem_l _ (hpar_dist w hw).le⟩ ∈ depthLayer G r l := fun w hw ↦
    by rw [mem_depthLayer_iff, pointedIso_dist_root e, ballGraph_dist_eq y l, hpar_dist w hw]
  let leafFinset (u : depthLayer G r l) : Finset y.verts :=
    Finset.univ.filter fun w ↦ y.graph.dist y.root w = l + 1 ∧
      hytree.treeParent y.root w = (e.symm u.1).1
  let c : depthLayer G r l → ℕ := fun u ↦ (leafFinset u).card
  let eLeaf (u : depthLayer G r l) : leafFinset u ≃ Fin (c u) :=
    Fintype.equivFinOfCardEq (Fintype.card_coe (leafFinset u))
  have hno_leaf_leaf : ∀ (w₁ w₂ : y.verts), y.graph.dist y.root w₁ = l + 1 →
      y.graph.dist y.root w₂ = l + 1 → ¬ y.graph.Adj w₁ w₂ := fun _ _ _ _ hadj ↦ by
    rcases (hytree.adj_iff_isChild_or_isChild (o := y.root)).mp hadj with hc | hc <;>
      · have := hc.vertexLength_eq; rw [vertexLength_def, vertexLength_def] at this; omega
  have hleaf_adj_ball : ∀ (v : V) (u : depthLayer G r l) (w : leafFinset u),
      y.graph.Adj (e.symm v).1 w.1 ↔ v = u.1 := fun v u w ↦ by
    have hw := (Finset.mem_filter.mp w.2).2
    have hne : w.1 ≠ y.root := fun h ↦ by rw [h, dist_self] at hw; omega
    refine ⟨fun hadj ↦ ?_, fun h ↦ h ▸ by rw [← hw.2]; exact hytree.adj_treeParent hne⟩
    rcases (hytree.adj_iff_isChild_or_isChild (o := y.root)).mp hadj with hc | hc
    · exact e.symm.toIso.injective
        (Subtype.ext (((hytree.treeParent_eq_iff hne).mpr hc).symm.trans hw.2))
    · have := hc.vertexLength_eq; rw [vertexLength_def, vertexLength_def, hw.1] at this
      have := (mem_closedBallSet_iff_dist_le y.connected).mp (e.symm v).2; omega
  let toY : ExtVert G r l c → y.verts
    | Sum.inl v => (e.symm v).1 | Sum.inr ⟨u, i⟩ => ((eLeaf u).symm i).1
  let fromY : y.verts → ExtVert G r l c := fun w ↦
    if hw : y.graph.dist y.root w ≤ l then Sum.inl (e ⟨w, hmem_l w hw⟩)
    else
      have hw1 : y.graph.dist y.root w = l + 1 := by have := hydist w; omega
      let bPar : y.graph.closedBallSet y.root l :=
        ⟨hytree.treeParent y.root w, hmem_l _ (hpar_dist w hw1).le⟩
      let u : depthLayer G r l := ⟨e bPar, hpar_layer w hw1⟩
      have hmem : w ∈ leafFinset u := by
        simp only [leafFinset, Finset.mem_filter, Finset.mem_univ, true_and, u]
        exact ⟨hw1, congrArg Subtype.val (e.symm_apply_apply bPar).symm⟩
      Sum.inr ⟨u, eLeaf u ⟨w, hmem⟩⟩
  have hleft : Function.LeftInverse fromY toY := fun x ↦ by
    cases x with
    | inl v =>
      have hv_le := (mem_closedBallSet_iff_dist_le y.connected).mp (e.symm v).2
      simp only [toY, fromY, hv_le, ↓reduceDIte]
      exact congrArg Sum.inl (by
        rw [show (⟨(e.symm v).1, hmem_l _ hv_le⟩ : y.graph.closedBallSet y.root l) = e.symm v from
          Subtype.ext rfl, e.apply_symm_apply])
    | inr p =>
      rcases p with ⟨u, i⟩; have hw := (Finset.mem_filter.mp ((eLeaf u).symm i).2).2
      have hnot : ¬ y.graph.dist y.root ((eLeaf u).symm i).1 ≤ l := by omega
      simp only [toY, fromY, hnot, ↓reduceDIte]
      have hu_eq : (⟨e ⟨hytree.treeParent y.root ((eLeaf u).symm i).1,
          hmem_l _ (hpar_dist _ hw.1).le⟩, hpar_layer _ hw.1⟩ : depthLayer G r l) = u :=
        Subtype.ext (by
          change e ⟨hytree.treeParent y.root ((eLeaf u).symm i).1, _⟩ = u.1
          rw [show (⟨hytree.treeParent y.root ((eLeaf u).symm i).1,
            hmem_l _ (hpar_dist _ hw.1).le⟩ : y.graph.closedBallSet y.root l) = e.symm u.1 from
            Subtype.ext hw.2, e.apply_symm_apply])
      refine congrArg Sum.inr (Sigma.ext hu_eq ?_)
      have h1 : ∀ {u₁ u₂ : depthLayer G r l} (hu : u₁ = u₂) (w : leafFinset u₁)
          (hw₂ : w.1 ∈ leafFinset u₂), HEq (eLeaf u₁ w) (eLeaf u₂ ⟨w.1, hw₂⟩) := by
        rintro u₁ _ rfl w _; rfl
      exact (h1 hu_eq _ ((eLeaf u).symm i).2).trans (by rw [(eLeaf u).apply_symm_apply i])
  have hright : Function.RightInverse fromY toY := fun w ↦ by
    by_cases hw : y.graph.dist y.root w ≤ l
    · simp only [fromY, hw, ↓reduceDIte, toY, e.symm_apply_apply]
    · simp only [fromY, hw, ↓reduceDIte, toY]
      exact congrArg Subtype.val ((eLeaf _).symm_apply_apply _)
  let piso : PointedIso (extGraph G r l c) (Sum.inl r) y.graph y.root :=
    ⟨⟨⟨toY, fromY, hleft, hright⟩, fun {a b} ↦ by
       cases a with
       | inl u => cases b with
         | inl v => exact e.symm.map_adj_iff
         | inr q => exact hleaf_adj_ball u q.1 ((eLeaf q.1).symm q.2)
       | inr p => cases b with
         | inl v =>
           rw [SimpleGraph.adj_comm]
           exact (hleaf_adj_ball v p.1 ((eLeaf p.1).symm p.2)).trans eq_comm
         | inr q =>
           simp only [toY, extGraph, iff_false]
           exact hno_leaf_leaf _ _ (Finset.mem_filter.mp ((eLeaf p.1).symm p.2).2).2.1
             (Finset.mem_filter.mp ((eLeaf q.1).symm q.2).2).2.1⟩,
      by change (e.symm r).1 = y.root; rw [e.symm.map_root]; rfl⟩
  refine ⟨c, ?_⟩; rw [extClass, RootedCountableClass.mk_eq_iff]
  exact ⟨piso.symm.trans (RootedCountableGraph.ofCountablePointedIso (extGraph G r l c)
    (extGraph_connected hG.connected r l c) (Sum.inl r))⟩
private lemma unitBot_isTree : (⊥ : SimpleGraph Unit).IsTree :=
  ⟨⟨fun _ _ ↦ Reachable.refl _⟩, fun _ p hp ↦ by
    cases p with | nil => exact hp.ne_nil rfl | cons h _ => exact h⟩
private lemma unitBot_depth_zero (v : Unit) : (⊥ : SimpleGraph Unit).dist () v ≤ 0 := by simp
private abbrev starExt (d : ℕ) := extGraph (⊥ : SimpleGraph Unit) () 0 (fun _ ↦ d)
private noncomputable def starCls (d : ℕ) : RootedCountableClass :=
  extClass unitBot_isTree () 0 (fun _ ↦ d)
private lemma starExt_aut_card (d : ℕ) :
    Nat.card (PointedIso (starExt d) (Sum.inl ()) (starExt d) (Sum.inl ())) = Nat.factorial d := by
  rw [extGraph_aut_card unitBot_isTree () 0 unitBot_depth_zero (fun _ ↦ d)]
  have h1 : Nat.card (MulAction.stabilizer (autGroup (⊥ : SimpleGraph Unit) ())
      (fun _ : depthLayer (⊥ : SimpleGraph Unit) () 0 ↦ d)) = 1 :=
    Nat.card_eq_one_iff_exists.mpr ⟨1, fun _ ↦
      Subtype.ext (PointedIso.ext (RelIso.ext fun _ ↦ Subsingleton.elim _ _))⟩
  have h2 : (depthLayer (⊥ : SimpleGraph Unit) () 0).card = 1 := by
    rw [show depthLayer (⊥ : SimpleGraph Unit) () 0 = {()} by ext u; simp, Finset.card_singleton]
  rw [h1, one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_coe, h2, pow_one]

/-- Total probability at radius `1`: `∑' F, ENNReal.ofReal (limitBallProb 1 F) = 1`. -/
theorem tsum_limitBallProb_one :
    ∑' F : RootedCountableClass, ENNReal.ofReal (limitBallProb 1 F) = 1 := by
  have hmem0 : (() : Unit) ∈ depthLayer (⊥ : SimpleGraph Unit) () 0 := by simp
  have hcard0 : (depthLayer (⊥ : SimpleGraph Unit) () 0).card = 1 := by
    rw [show depthLayer (⊥ : SimpleGraph Unit) () 0 = {()} by ext u; simp, Finset.card_singleton]
  have hstar_inj : Function.Injective starCls := fun d₁ d₂ h ↦ by
    obtain ⟨σ, hσ⟩ := (extClass_eq_iff_orbit unitBot_isTree () 0 unitBot_depth_zero _ _).mp h
    exact congrFun hσ ⟨(), hmem0⟩
  have hstar_prob : ∀ d : ℕ, limitBallProb 1 (starCls d) = (4 / 3 : ℝ) * (d : ℝ) / (3 : ℝ) ^ d :=
    fun d ↦ by
      rw [starCls, extClass, limitBallProb_mk_eq_raw (extGraph_isTree unitBot_isTree () 0 _)
        (Sum.inl ()) le_rfl (extGraph_depth_le unitBot_isTree () 0 unitBot_depth_zero _)]
      simp only [treeBallLimitProbRaw, Finset.range_one, Finset.sum_singleton]
      have h0 := (extGraph_depthLayer_le_card unitBot_isTree () le_rfl (fun _ ↦ d)).trans hcard0
      have h1 : (depthLayer (starExt d) (Sum.inl ()) 1).card = d := by
        rw [extGraph_depthLayer_succ_card unitBot_isTree () 0 unitBot_depth_zero,
          Finset.sum_const, Finset.card_univ, Fintype.card_coe, hcard0, one_smul]
      have hdeg : ((starExt d).neighborSet (Sum.inl ())).ncard = d := by
        rw [extGraph_neighborSet_ncard_inl () 0 (fun _ ↦ d) (), dite_eq_left hmem0]
        simp [Set.ncard_empty]
      rw [h0, h1, starExt_aut_card d, extGraph_prod_lt_succ unitBot_isTree () 0 unitBot_depth_zero,
        Finset.univ_unique, Finset.prod_singleton, hdeg]
      have hfac : ((Nat.factorial d : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
      field_simp [hfac]; ring
  have hsupp : ∀ F : RootedCountableClass, F ∉ Set.range starCls →
      ENNReal.ofReal (limitBallProb 1 F) = 0 := fun F hF ↦ by
    have hnot : ¬ (IsFiniteRootedTree F ∧ F.ballClass 1 = F) := fun ⟨hFT, hball⟩ ↦ by
      have h0 : F.ballClass 0 = RootedCountableClass.mk
          (RootedCountableGraph.ofCountable (⊥ : SimpleGraph Unit) unitBot_isTree.connected ()) :=
        by rw [RootedCountableClass.ballClass_zero, ← RootedCountableClass.ballClass_zero
             (RootedCountableClass.mk (RootedCountableGraph.ofCountable (⊥ : SimpleGraph Unit)
               unitBot_isTree.connected ()))]
           exact ballClass_eq_self_of_dist_le fun v ↦ by
             have e := RootedCountableGraph.ofCountablePointedIso (⊥ : SimpleGraph Unit)
               unitBot_isTree.connected ()
             rw [← e.apply_symm_apply v, pointedIso_dist_root e]; simp
      obtain ⟨c, rfl⟩ := exists_extClass_of_ballClass_eq unitBot_isTree () 0 hFT hball h0
      have hc : c = fun _ ↦ c ⟨(), hmem0⟩ := funext fun u ↦ congrArg c (Subtype.ext rfl)
      exact hF ⟨c ⟨(), hmem0⟩, by rw [starCls, ← hc]⟩
    rw [limitBallProb_eq_zero_of_not_finiteTree le_rfl hnot, ENNReal.ofReal_zero]
  rw [tsum_ennreal_eq_tsum_of_ne_zero_bij (fun F ↦ ENNReal.ofReal (limitBallProb 1 F))
    (fun d : ℕ ↦ ENNReal.ofReal (limitBallProb 1 (starCls (d + 1))))
    (fun d ↦ starCls (d.1 + 1)) (fun _ _ h ↦ Subtype.ext (Nat.succ.inj (hstar_inj h)))
    (fun F hF ↦ by
      rw [Function.mem_support] at hF
      have hmem : F ∈ Set.range starCls := by by_contra hnot; exact hF (hsupp F hnot)
      obtain ⟨d, rfl⟩ := hmem
      cases d with
      | zero => rw [hstar_prob] at hF; simp at hF
      | succ k => exact ⟨⟨k, by rw [Function.mem_support]; exact hF⟩, rfl⟩) (fun _ ↦ rfl)]
  simp_rw [hstar_prob]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hasSum_root_degree_prob.summable,
    hasSum_root_degree_prob.tsum_eq, ENNReal.ofReal_one]

/-- **Projective consistency (Eq. (33), `\label{prob_meas}`)** across consecutive ball radii
(repairing the `B_{T_x^l}(x, l)` typo in `main.tex:791` to radius `l`, i.e., `F'.ballClass l = F`
for `(l + 1)`-balls). -/
theorem tsum_limitBallProb_succ_eq {l : ℕ} (hl : 1 ≤ l) (F : RootedCountableClass) :
    ∑' F' : {F' : RootedCountableClass // F'.ballClass l = F},
      ENNReal.ofReal (limitBallProb (l + 1) F'.1) =
    ENNReal.ofReal (limitBallProb l F) := by
  classical
  by_cases hF : IsFiniteRootedTree F ∧ F.ballClass l = F
  · obtain ⟨⟨x, rfl, hxfin, hxtree⟩, hball⟩ := hF; let _ : Fintype x.verts := hxfin.fintype
    have hdepth : ∀ v : x.verts, x.graph.dist x.root v ≤ l := dist_le_of_ballClass_eq hball
    let G := x.graph; let r := x.root
    have hmk_eq : RootedCountableClass.mk
        (RootedCountableGraph.ofCountable G hxtree.connected r) = RootedCountableClass.mk x :=
      RootedCountableClass.mk_eq_iff.mpr
        ⟨(RootedCountableGraph.ofCountablePointedIso G hxtree.connected r).symm⟩
    have hF_val : limitBallProb l (RootedCountableClass.mk x) = treeBallLimitProbRaw G r l := by
      rw [← hmk_eq]; exact limitBallProb_mk_eq_raw hxtree r hl hdepth
    let g : (depthLayer G r l → ℕ) → {F' : RootedCountableClass //
        F'.ballClass l = RootedCountableClass.mk x} := fun c ↦
      ⟨extClass hxtree r l c, (extClass_ballClass hxtree r l hdepth c).trans hmk_eq⟩
    let C : ℝ := 9 * (4 / 27 : ℝ) ^ (∑ j ∈ Finset.range l, (depthLayer G r j).card) *
      (4 / 27 : ℝ) ^ (depthLayer G r l).card * (1 / (Nat.card (autGroup G r) : ℝ)) *
      ∏ v ∈ @Finset.filter x.verts (fun v ↦ G.dist r v < l) (Classical.decPred _) Finset.univ,
        ((Nat.factorial (G.neighborSet v).ncard) : ℝ)
    let w : (depthLayer G r l → ℕ) → ℝ≥0∞ := fun c ↦
      ENNReal.ofReal C * ENNReal.ofReal ((∑ u : depthLayer G r l, (c u : ℝ)) *
        ∏ u : depthLayer G r l, (((c u + 1 : ℕ) : ℝ) / (3 : ℝ) ^ c u))
    have hC_nonneg : 0 ≤ C := by positivity
    have _ : Finite (autGroup G r) :=
      Finite.of_injective (fun f : autGroup G r ↦ (f : x.verts → x.verts)) DFunLike.coe_injective
    let _ : Fintype (autGroup G r) := Fintype.ofFinite _
    have haut_pos : (0 : ℝ) < (Nat.card (autGroup G r) : ℝ) := by
      have _ : Nonempty (autGroup G r) := ⟨1⟩; exact Nat.cast_pos.mpr Nat.card_pos
    have hfiber : ∀ F' : {F' : RootedCountableClass // F'.ballClass l = RootedCountableClass.mk x},
        (∑' c : g ⁻¹' {F'}, w c.1) = ENNReal.ofReal (limitBallProb (l + 1) F'.1) := fun F' ↦ by
      by_cases hF' : IsFiniteRootedTree F'.1 ∧ F'.1.ballClass (l + 1) = F'.1
      · obtain ⟨c₀, hc₀⟩ := exists_extClass_of_ballClass_eq hxtree r l hF'.1 hF'.2
          (F'.2.trans hmk_eq.symm)
        have hstab_pos : (0 : ℝ) < (Nat.card (MulAction.stabilizer (autGroup G r) c₀) : ℝ) := by
          have _ : Nonempty (MulAction.stabilizer (autGroup G r) c₀) := ⟨1⟩
          exact Nat.cast_pos.mpr Nat.card_pos
        have hg_eq : ∀ c : depthLayer G r l → ℕ,
            g c = F' ↔ c ∈ MulAction.orbit (autGroup G r) c₀ := fun c ↦ by
          rw [Subtype.ext_iff, hc₀]; change extClass hxtree r l c = extClass hxtree r l c₀ ↔ _
          rw [extClass_eq_iff_orbit hxtree r l hdepth c c₀]; exact MulAction.mem_orbit_symm
        have hconst : ∀ c ∈ MulAction.orbit (autGroup G r) c₀,
            w c = ENNReal.ofReal (limitBallProb (l + 1) (extClass hxtree r l c₀)) /
              ENNReal.ofReal ((Nat.card (autGroup G r) : ℝ) /
                (Nat.card (MulAction.stabilizer (autGroup G r) c₀) : ℝ)) := by
          rintro c ⟨σ, rfl⟩
          have hprob := extGraph_limitBallProb_formula hxtree r hl hdepth (σ • c₀)
          rw [(extClass_eq_iff_orbit hxtree r l hdepth (σ • c₀) c₀).mpr
            (MulAction.mem_orbit_symm.mp ⟨σ, rfl⟩)] at hprob
          have hstab_eq : Nat.card (MulAction.stabilizer (autGroup G r) (σ • c₀)) =
              Nat.card (MulAction.stabilizer (autGroup G r) c₀) :=
            Nat.card_congr ⟨fun ⟨τ, hτ⟩ ↦ ⟨σ⁻¹ * τ * σ, by
                rw [MulAction.mem_stabilizer_iff] at hτ ⊢
                rw [mul_smul, mul_smul, hτ, inv_smul_smul]⟩,
              fun ⟨τ, hτ⟩ ↦ ⟨σ * τ * σ⁻¹, by
                rw [MulAction.mem_stabilizer_iff] at hτ ⊢
                rw [mul_smul, mul_smul, inv_smul_smul, hτ]⟩,
              fun ⟨_, _⟩ ↦ Subtype.ext (by group), fun ⟨_, _⟩ ↦ Subtype.ext (by group)⟩
          rw [← ENNReal.ofReal_div_of_pos (div_pos haut_pos hstab_pos),
            show w (σ • c₀) = ENNReal.ofReal (C * ((∑ u : depthLayer G r l, ((σ • c₀) u : ℝ)) *
              ∏ u : depthLayer G r l, ((((σ • c₀) u + 1 : ℕ) : ℝ) / (3 : ℝ) ^ (σ • c₀) u)))
              from (ENNReal.ofReal_mul hC_nonneg).symm]
          congr 1; rw [hprob, hstab_eq]; simp only [C, G, r]
          have hsp : (Nat.card (MulAction.stabilizer (autGroup x.graph x.root) c₀) : ℝ) ≠ 0 :=
            hstab_pos.ne'
          field_simp [haut_pos.ne', hsp]
        let eOrb : (g ⁻¹' {F'}) ≃ MulAction.orbit (autGroup G r) c₀ :=
          Equiv.subtypeEquivRight hg_eq
        rw [← Equiv.tsum_eq eOrb.symm]
        simp_rw [show ∀ o : MulAction.orbit (autGroup G r) c₀, w (eOrb.symm o).1 =
            ENNReal.ofReal (limitBallProb (l + 1) (extClass hxtree r l c₀)) /
              ENNReal.ofReal ((Nat.card (autGroup G r) : ℝ) /
                (Nat.card (MulAction.stabilizer (autGroup G r) c₀) : ℝ))
          from fun o ↦ hconst o.1 o.2]
        have _ : Finite (MulAction.orbit (autGroup G r) c₀) :=
          Finite.of_surjective (fun σ : autGroup G r ↦ (⟨σ • c₀, ⟨σ, rfl⟩⟩ :
            MulAction.orbit (autGroup G r) c₀)) (fun ⟨_, σ, hσ⟩ ↦ ⟨σ, Subtype.ext hσ⟩)
        let _ : Fintype (MulAction.orbit (autGroup G r) c₀) := Fintype.ofFinite _
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hc₀]
        have horb_real : (Fintype.card (MulAction.orbit (autGroup G r) c₀) : ℝ) =
            (Nat.card (autGroup G r) : ℝ) /
              (Nat.card (MulAction.stabilizer (autGroup G r) c₀) : ℝ) := by
          rw [eq_div_iff hstab_pos.ne']
          have h1 : (Fintype.card (MulAction.orbit (autGroup G r) c₀) : ℝ) *
              (Fintype.card (MulAction.stabilizer (autGroup G r) c₀) : ℝ) =
              (Fintype.card (autGroup G r) : ℝ) := by
            exact_mod_cast MulAction.card_orbit_mul_card_stabilizer_eq_card_group (autGroup G r) c₀
          simpa only [Nat.card_eq_fintype_card] using h1
        rw [← ENNReal.ofReal_natCast, horb_real,
          ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr (div_pos haut_pos hstab_pos)).ne'
            ENNReal.ofReal_ne_top]
      · rw [limitBallProb_eq_zero_of_not_finiteTree (by omega) hF', ENNReal.ofReal_zero]
        have _ : IsEmpty (g ⁻¹' {F'}) := ⟨fun ⟨c, hc⟩ ↦ hF' (by
          rw [show F'.1 = extClass hxtree r l c from (congrArg Subtype.val hc).symm]
          let e := RootedCountableGraph.ofCountablePointedIso (extGraph G r l c)
            (extGraph_connected hxtree.connected r l c) (Sum.inl r)
          have _ : Finite (RootedCountableGraph.ofCountable (extGraph G r l c)
              (extGraph_connected hxtree.connected r l c) (Sum.inl r)).verts :=
            Finite.of_equiv _ e.toIso.toEquiv
          refine ⟨(isFiniteRootedTree_mk_iff _).mpr
            ⟨Set.toFinite _, (pointedIso_isTree_iff e).mp (extGraph_isTree hxtree r l c)⟩,
            ballClass_eq_self_of_dist_le fun v ↦ ?_⟩
          rw [← e.apply_symm_apply v, pointedIso_dist_root e (e.symm v)]
          exact extGraph_depth_le hxtree r l hdepth c (e.symm v))⟩
        exact tsum_empty
    simp_rw [← hfiber]; rw [tsum_fiberwise w g]; simp only [w]
    rw [ENNReal.tsum_mul_left, tsum_ennreal_sum_mul_prod, ← ENNReal.ofReal_mul hC_nonneg, hF_val]
    congr 1; simp only [C, treeBallLimitProbRaw, Fintype.card_coe]
    have hdiv : ((depthLayer G r l).card : ℝ) / (3 : ℝ) ^ (depthLayer G r l).card =
        ((depthLayer G r l).card : ℝ) *
          ((4 / 27 : ℝ) ^ (depthLayer G r l).card * (9 / 4 : ℝ) ^ (depthLayer G r l).card) := by
      rw [← mul_pow, show (4 / 27 : ℝ) * (9 / 4 : ℝ) = (3 : ℝ)⁻¹ by norm_num, inv_pow,
        div_eq_mul_inv]
    rw [hdiv]; ring
  · rw [limitBallProb_eq_zero_of_not_finiteTree hl hF, ENNReal.ofReal_zero, tsum_eq_zero_iff]
    intro F'
    have hnot : ¬ (IsFiniteRootedTree F'.1 ∧ F'.1.ballClass (l + 1) = F'.1) := by
      rintro ⟨⟨y, hy, hyfin, hytree⟩, _⟩; apply hF
      refine ⟨?_, by rw [← F'.2, RootedCountableClass.ballClass_ballClass _ le_rfl]⟩
      rw [← F'.2, ← hy, RootedCountableClass.ballClass_mk, isFiniteRootedTree_mk_iff]
      let e := y.closedBallPointedIso l; have _ : Finite y.verts := hyfin.to_subtype
      have _ : Finite (y.closedBall l).verts := Finite.of_equiv _ e.toIso.toEquiv.symm
      exact ⟨Set.toFinite _, (pointedIso_isTree_iff e.symm).mp
        ⟨y.graph.connected_closedBallGraph y.root l, fun _ p hp ↦
          hytree.isAcyclic (p.map (Embedding.induce _).toHom)
            (hp.map (Embedding.induce (G := y.graph) _).injective)⟩⟩
    rw [limitBallProb_eq_zero_of_not_finiteTree (by omega) hnot, ENNReal.ofReal_zero]

/-- Total probability at every radius `l : ℕ`: `∑' F, ENNReal.ofReal (limitBallProb l F) = 1`. -/
theorem tsum_limitBallProb (l : ℕ) :
    ∑' F : RootedCountableClass, ENNReal.ofReal (limitBallProb l F) = 1 := by
  induction l with
  | zero =>
    simp_rw [limitBallProb_zero]; rw [tsum_eq_single RootedCountableClass.rootBallClass]
    · simp
    · intro F hF; simp [hF]
  | succ m ih =>
    cases m with
    | zero => exact tsum_limitBallProb_one
    | succ k =>
      rw [← tsum_fiberwise (fun F' : RootedCountableClass ↦
          ENNReal.ofReal (limitBallProb (k + 2) F')) (fun F' ↦ F'.ballClass (k + 1))]
      simp_rw [show ∀ F : RootedCountableClass,
          (∑' F' : (fun x : RootedCountableClass ↦ x.ballClass (k + 1)) ⁻¹' {F},
            ENNReal.ofReal (limitBallProb (k + 2) F'.1)) =
          ENNReal.ofReal (limitBallProb (k + 1) F)
        from fun F ↦ tsum_limitBallProb_succ_eq (Nat.succ_pos k) F]
      exact ih

/-! ### 4. Counterexample to the intermediate automorphism product formula in Lemma 8 -/

/-- Concrete counterexample to `|Aut(T_x^l)| = |Aut(T_x^{l-1})| * ∏_{i ∈ T_{l-1}} (d_i - 1)!`
(`main.tex` line 797, `arXiv:1401.2521v1`). -/
theorem exists_depthTwo_autCard_ne_parent_mul_fact :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : G.IsTree) (r : V),
      (∀ v : V, G.dist r v ≤ 2) ∧ (depthLayer G r 2).Nonempty ∧
      Nat.card (PointedIso G r G r) = 1 ∧
      Nat.card (PointedIso (G.closedBallGraph r 1) (G.closedBallRoot r 1)
        (G.closedBallGraph r 1) (G.closedBallRoot r 1)) *
        ∏ v ∈ depthLayer G r 1, Nat.factorial ((G.neighborSet v).ncard - 1) = 2 := by
  let G0 := starExt 2; have hG0 : G0.IsTree := extGraph_isTree unitBot_isTree () 0 (fun _ ↦ 2)
  have hdepth0 : ∀ v, G0.dist (Sum.inl ()) v ≤ 1 :=
    extGraph_depth_le unitBot_isTree () 0 unitBot_depth_zero (fun _ ↦ 2)
  let r0 : ExtVert (⊥ : SimpleGraph Unit) () 0 (fun _ ↦ 2) := Sum.inl ()
  have hmemU : (() : Unit) ∈ depthLayer (⊥ : SimpleGraph Unit) () 0 := by simp
  let v0 : ExtVert (⊥ : SimpleGraph Unit) () 0 (fun _ ↦ 2) := Sum.inr ⟨⟨(), hmemU⟩, 0⟩
  let v1 : ExtVert (⊥ : SimpleGraph Unit) () 0 (fun _ ↦ 2) := Sum.inr ⟨⟨(), hmemU⟩, 1⟩
  let c : depthLayer G0 r0 1 → ℕ := fun u ↦ match u.1 with | Sum.inr ⟨_, 0⟩ => 1 | _ => 0
  let G := extGraph G0 r0 1 c
  have hv0_mem : v0 ∈ depthLayer G0 r0 1 := by
    rw [mem_depthLayer_iff]; exact extGraph_dist_inr unitBot_isTree () 0 (fun _ ↦ 2) _
  have hfac_u : ∀ u : depthLayer G0 r0 1, Nat.factorial (c u) = 1 := fun u ↦ by
    cases h : u.1 with
    | inl _ => simp [c, h]
    | inr p => rcases p with ⟨_, i⟩; fin_cases i <;> simp [c, h]
  have hstab1 : Nat.card (MulAction.stabilizer (autGroup G0 r0) c) = 1 := by
    rw [Nat.card_eq_one_iff_exists]
    refine ⟨1, fun σ ↦ Subtype.ext (PointedIso.ext (RelIso.ext fun x ↦ ?_))⟩
    have hact := congrFun (MulAction.mem_stabilizer_iff.mp σ.2) ⟨v0, hv0_mem⟩
    change c ⟨σ.1.symm v0, autGroup_action_mem_depthLayer σ.1.symm ⟨v0, hv0_mem⟩⟩ =
      c ⟨v0, hv0_mem⟩ at hact
    have hfix0 : σ.1.symm v0 = v0 := by
      cases h : σ.1.symm v0 with
      | inl u =>
        cases u; exact absurd (σ.1.symm.toIso.injective (h.trans σ.1.symm.map_root.symm))
          (by simp [v0])
      | inr p =>
        rcases p with ⟨⟨u, _⟩, i⟩; cases u; fin_cases i
        · rfl
        · simp [c, v0, h] at hact
    have hfix0' : σ.1 v0 = v0 := by
      have h := congrArg σ.1 hfix0; rw [σ.1.apply_symm_apply] at h; exact h.symm
    have hfix1 : σ.1 v1 = v1 := by
      cases h : σ.1 v1 with
      | inl u =>
        cases u; exact absurd (σ.1.toIso.injective (h.trans σ.1.map_root.symm)) (by simp [v1])
      | inr p =>
        rcases p with ⟨⟨u, _⟩, i⟩; cases u; fin_cases i
        · have heq := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj
            (σ.1.toIso.injective (h.trans hfix0'.symm)))).2); simp at heq
        · rfl
    cases x with
    | inl u => cases u; exact σ.1.map_root
    | inr p => rcases p with ⟨⟨u, _⟩, i⟩; cases u; fin_cases i; exacts [hfix0', hfix1]
  have hautG : Nat.card (PointedIso G (Sum.inl r0) G (Sum.inl r0)) = 1 := by
    rw [extGraph_aut_card hG0 r0 1 hdepth0 c, hstab1, Finset.prod_eq_one (fun u _ ↦ hfac_u u),
      mul_one]
  have hprod1 : ∏ v ∈ depthLayer G (Sum.inl r0) 1,
      Nat.factorial ((G.neighborSet v).ncard - 1) = 1 := by
    refine Finset.prod_eq_one fun v hv ↦ ?_; rw [mem_depthLayer_iff] at hv
    cases v with
    | inr p => rw [extGraph_dist_inr hG0 r0 1 c p] at hv; omega
    | inl w =>
      rw [extGraph_dist_inl hG0 r0 1 c w] at hv
      have hw : w ∈ depthLayer G0 r0 1 := mem_depthLayer_iff.mpr hv
      rw [extGraph_neighborSet_ncard_inl r0 1 c w, dite_eq_left hw,
        leaf_neighborSet_ncard_eq_one hG0 r0 le_rfl hdepth0 hw, Nat.add_sub_cancel_left]
      exact hfac_u ⟨w, hw⟩
  refine ⟨ExtVert G0 r0 1 c, inferInstance, G, extGraph_isTree hG0 r0 1 c, Sum.inl r0,
    extGraph_depth_le hG0 r0 1 hdepth0 c,
    ⟨Sum.inr ⟨⟨v0, hv0_mem⟩, ⟨0, by simp [c, v0]⟩⟩, by
      rw [mem_depthLayer_iff, extGraph_dist_inr hG0 r0 1 c]⟩, hautG, ?_⟩
  rw [pointedIso_aut_card (extGraph_closedBall_iso hG0 r0 1 hdepth0 c), starExt_aut_card 2,
    hprod1, mul_one]; rfl

end Papers.arxiv_1401_2521
