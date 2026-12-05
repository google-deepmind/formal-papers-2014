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

public import Papers.arxiv_1406_3263.DimensionAlgorithm
public import Papers.arxiv_1406_3263.BetaExpansions

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Perturbation Stability of SFT Presentations and Local Decreasing Dimension (Theorem 5.8)

This module formalizes Theorem 5.8 (`\label{KongLi}`, lines 550–560 of
`univoquecoding.tex`) under standard Lean axioms:
1. **Switch-locus characterization and perturbation stability**: proves that near any non-integer
   base $\beta_0 > 1$, a length-$L$ forbidden-block presentation of $\widetilde{U}_{\beta_0}$
   witnessed by cylinder disjointness outside $F$ and finite-step inverse-branch entry into the
   interior of the switch regions on $F$ persists on an open interval $(\beta_0 - \delta,
   \beta_0 + \delta)$ with constant alphabet size $\lceil \beta \rceil_+ = \lceil \beta_0 \rceil_+$
   and invariant forbidden block set $F$.
2. **Local dimension formula and strict antitonicity**: combines perturbation stability with
   `dimH_univoqueSet_homogeneous` to deduce $\dim_H(U_\beta) = \log \lambda / \log \beta$ with
   constant Perron root $\lambda > 1$ on $(\beta_0 - \delta, \beta_0 + \delta)$, establishing
   strict antitonicity of $\beta \mapsto \dim_H(U_\beta)$ on $(\beta_0 - \delta, \beta_0 + \delta)$.
3. **Concrete instantiation and existence of a decreasing interval**: verifies finite-step
   switch-endpoint escape at $\beta_0 = 13 / 7$, constructs two distinct closed walks in the
   resulting $(L - 1)$-block SFT directed graph via block sequences avoiding `000` and `111`,
   proves $1 < \lambda$, and establishes `exists_Ioo_strictAntiOn_dimH_betaUnivoqueSet`.

## Main declarations

- `Papers.arxiv_1406_3263.switchLocus_betaIFS_eq_biUnion`:
  identification of `switchLocus (betaRatio β) (betaTrans β)` with the union of
  `betaSwitchRegion β l` for $1 \le l \le \lceil \beta \rceil_+ - 1$.
- `Papers.arxiv_1406_3263.exists_delta_uniqueCodingSet_eq_blockAvoidSet`:
  open-neighborhood stability of the length-$L$ forbidden-block presentation of
  $\widetilde{U}_\beta$ near any non-integer $\beta_0 > 1$.
- `Papers.arxiv_1406_3263.exists_blockAvoidSet_beta_of_switch_endpoints`:
  derivation of a cylinder-separated forbidden-block family $F$ from finite-step switch-endpoint
  escape at a non-integer $\beta_0 > 1$.
- `Papers.arxiv_1406_3263.exists_Ioo_dimH_betaUnivoqueSet_eq_and_strictAntiOn`:
  constant-$\lambda$ Hausdorff dimension formula and strict antitonicity on
  $(\beta_0 - \delta, \beta_0 + \delta)$ whenever $1 < \lambda$.
- `Papers.arxiv_1406_3263.invWordMap_betaIFS_thirteen_sevenths_endpoints`,
  `Papers.arxiv_1406_3263.exists_Ioo_strictAntiOn_dimH_betaUnivoqueSet`:
  concrete rational instantiation at $\beta_0 = 13 / 7$ and existence of a nondegenerate open
  interval on which $\beta \mapsto \dim_H(U_\beta)$ is strictly decreasing.

## Source correspondence

- `univoquecoding.tex`, Section 5.2, Theorem 5.8 (`\label{KongLi}`,
  lines 550–560 of `arXiv:1406.3263v2`): `exists_delta_uniqueCodingSet_eq_blockAvoidSet`,
  `exists_Ioo_dimH_betaUnivoqueSet_eq_and_strictAntiOn`, and
  `exists_Ioo_strictAntiOn_dimH_betaUnivoqueSet`.
-/

public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Matrix ENNReal NNReal Topology

namespace Papers.arxiv_1406_3263

/-! ### 1. Switch Locus of the $\beta$-IFS and Fixed-Alphabet Continuity -/

section BetaPerturbation

private lemma two_le_ceil_beta {β : ℝ} (hβ : 1 < β) : 2 ≤ ⌈β⌉₊ :=
  Nat.lt_ceil.mpr (by exact_mod_cast hβ)

private lemma ceil_eq_of_Ioo {β₀ β : ℝ} (hβ₀ : 0 < β₀)
    (hlo : (⌈β₀⌉₊ : ℝ) - 1 < β) (hhi : β ≤ (⌈β₀⌉₊ : ℝ)) :
    ⌈β⌉₊ = ⌈β₀⌉₊ := by
  have hpos : 0 < ⌈β₀⌉₊ := Nat.ceil_pos.mpr hβ₀
  refine (Nat.ceil_eq_iff hpos.ne').mpr ⟨?_, hhi⟩
  rw [Nat.cast_sub (Nat.succ_le_of_lt hpos), Nat.cast_one]
  exact hlo

/-- For every $\beta > 1$, the switch locus of the $\beta$-IFS equals the union of the adjacent
switch intervals `betaSwitchRegion β l` for $1 \le l \le \lceil \beta \rceil_+ - 1$. -/
theorem switchLocus_betaIFS_eq_biUnion {β : ℝ} (hβ : 1 < β) :
    switchLocus (betaRatio β) (betaTrans β) =
      ⋃ l ∈ Finset.Icc 1 (⌈β⌉₊ - 1), betaSwitchRegion β l := by
  have h2 := two_le_ceil_beta hβ
  ext x
  simp only [mem_switchLocus_iff, mem_iUnion, Finset.mem_Icc, exists_prop]
  constructor
  · rintro ⟨i, j, hij, hxi, hxj⟩
    have habs := (firstLevelSet_betaIFS_inter_nonempty_iff hβ i j).mp ⟨x, hxi, hxj⟩
    rw [abs_le] at habs
    have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hj_eq : i.1 = j.1 - 1 := by omega
      refine ⟨j.1, ⟨by omega, by have := j.2; omega⟩, ?_⟩
      rw [← firstLevelSet_inter_succ_eq_betaSwitchRegion hβ (by omega) j.2]
      exact ⟨by convert hxi using 2; ext; exact hj_eq.symm, hxj⟩
    · have hi_eq : j.1 = i.1 - 1 := by omega
      refine ⟨i.1, ⟨by omega, by have := i.2; omega⟩, ?_⟩
      rw [← firstLevelSet_inter_succ_eq_betaSwitchRegion hβ (by omega) i.2]
      exact ⟨by convert hxj using 2; ext; exact hi_eq.symm, hxi⟩
  · rintro ⟨l, ⟨hl1, hlle⟩, hxl⟩
    have hl2 : l < ⌈β⌉₊ := by omega
    rw [← firstLevelSet_inter_succ_eq_betaSwitchRegion hβ hl1 hl2] at hxl
    refine ⟨⟨l - 1, by omega⟩, ⟨l, hl2⟩, ?_, hxl.1, hxl.2⟩
    intro h
    have hv := congrArg Fin.val h
    dsimp only at hv
    omega

private noncomputable def betaRatioFixed (m : ℕ) (β : ℝ) : Fin m → ℝ := fun _ ↦ β⁻¹

private noncomputable def betaTransFixed (m : ℕ) (β : ℝ) : Fin m → ℝ := fun j ↦ (j : ℝ) / β

private lemma continuousAt_wordMap_betaFixed {m : ℕ} {β₀ : ℝ} (hβ₀ : β₀ ≠ 0) :
    ∀ (w : List (Fin m)) {x : ℝ → ℝ}, ContinuousAt x β₀ →
      ContinuousAt
        (fun β ↦ Dynamics.wordMap
          (Dynamics.affineSimIFS (betaRatioFixed m β) (betaTransFixed m β)) w (x β)) β₀
  | [], _, hx => hx
  | j :: w, x, hx => by
    have ih := continuousAt_wordMap_betaFixed hβ₀ w hx
    have heq : (fun β ↦ Dynamics.wordMap
          (Dynamics.affineSimIFS (betaRatioFixed m β) (betaTransFixed m β)) (j :: w) (x β)) =
        fun β ↦ (Dynamics.wordMap
          (Dynamics.affineSimIFS (betaRatioFixed m β) (betaTransFixed m β)) w (x β) +
            (j : ℝ)) / β := by
      ext β
      rw [Dynamics.wordMap_cons, Function.comp_apply, Dynamics.affineSimIFS_apply]
      dsimp only [betaRatioFixed, betaTransFixed]
      rw [inv_mul_eq_div, ← add_div]
    rw [heq]
    exact (ih.add continuousAt_const).div continuousAt_id hβ₀

private lemma continuousAt_invWordMap_betaFixed {m : ℕ} {β₀ : ℝ} (hβ₀ : β₀ ≠ 0) :
    ∀ (η : List (Fin m)) {x : ℝ → ℝ}, ContinuousAt x β₀ →
      ContinuousAt
        (fun β ↦ invWordMap (betaRatioFixed m β) (betaTransFixed m β) η (x β)) β₀
  | [], _, hx => hx
  | j :: η, x, hx => by
    have hstep : ContinuousAt (fun β ↦ β * x β - (j : ℝ)) β₀ :=
      (continuousAt_id.mul hx).sub continuousAt_const
    refine (continuousAt_invWordMap_betaFixed hβ₀ η hstep).congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hβ₀] with β hβ
    rw [invWordMap_cons, invBranch_apply]
    dsimp only [betaRatioFixed, betaTransFixed]
    congr 1
    field_simp

private lemma wordMap_beta_eq_fixed {β : ℝ} {m : ℕ} (hceil : ⌈β⌉₊ = m) :
    ∀ (w : List (Fin m)) (x : ℝ),
      Dynamics.wordMap (Dynamics.affineSimIFS (betaRatio β) (betaTrans β))
        (w.map (Fin.cast hceil.symm)) x =
      Dynamics.wordMap (Dynamics.affineSimIFS (betaRatioFixed m β) (betaTransFixed m β)) w x
  | [], _ => rfl
  | j :: w, x => by
    rw [List.map_cons]
    conv_lhs =>
      rw [Dynamics.wordMap_cons, Function.comp_apply]
      rw (occs := .pos [1]) [← simMap_eq_affineSimIFS]
      rw [simMap_betaIFS_apply]
    conv_rhs =>
      rw [Dynamics.wordMap_cons, Function.comp_apply, Dynamics.affineSimIFS_apply]
    dsimp only [betaRatioFixed, betaTransFixed]
    rw [Fin.val_cast, inv_mul_eq_div, add_div, wordMap_beta_eq_fixed hceil w]

private lemma invWordMap_beta_eq_fixed {β : ℝ} {m : ℕ} (hceil : ⌈β⌉₊ = m) :
    ∀ (η : List (Fin m)) (x : ℝ),
      invWordMap (betaRatio β) (betaTrans β) (η.map (Fin.cast hceil.symm)) x =
        invWordMap (betaRatioFixed m β) (betaTransFixed m β) η x
  | [], _ => rfl
  | j :: η, x => by
    rw [List.map_cons, invWordMap_cons, invWordMap_cons, invBranch_apply, invBranch_apply]
    dsimp only [betaRatio, betaTrans, betaRatioFixed, betaTransFixed]
    rw [Fin.val_cast, invWordMap_beta_eq_fixed hceil η]

private lemma wordMap_beta_mono {β : ℝ} (hβ : 1 < β) :
    ∀ (w : List (Fin ⌈β⌉₊)),
      Monotone (Dynamics.wordMap (Dynamics.affineSimIFS (betaRatio β) (betaTrans β)) w)
  | [] => monotone_id
  | j :: w => by
      rw [Dynamics.wordMap_cons]
      refine Monotone.comp (fun (x y : ℝ) (hxy : x ≤ y) ↦ ?_) (wordMap_beta_mono hβ w)
      rw [← simMap_eq_affineSimIFS, simMap_betaIFS_apply, simMap_betaIFS_apply]
      have hpos : 0 ≤ β := (zero_lt_one.trans hβ).le
      gcongr

private lemma wordMap_beta_zero_mem_image {β : ℝ} (hβ : 1 < β) (w : List (Fin ⌈β⌉₊)) :
    Dynamics.wordMap (Dynamics.affineSimIFS (betaRatio β) (betaTrans β)) w 0 ∈
      Dynamics.wordMap (Dynamics.affineSimIFS (betaRatio β) (betaTrans β)) w '' betaInterval β :=
  ⟨0, ⟨le_rfl, zero_le_one.trans (one_le_betaMax hβ)⟩, rfl⟩

private lemma wordMap_beta_max_mem_image {β : ℝ} (hβ : 1 < β) (w : List (Fin ⌈β⌉₊)) :
    Dynamics.wordMap (Dynamics.affineSimIFS (betaRatio β) (betaTrans β)) w (betaMax β) ∈
      Dynamics.wordMap (Dynamics.affineSimIFS (betaRatio β) (betaTrans β)) w '' betaInterval β :=
  ⟨betaMax β, ⟨zero_le_one.trans (one_le_betaMax hβ), le_rfl⟩, rfl⟩

private lemma wordMap_beta_mem_Icc_endpoints {β : ℝ} (hβ : 1 < β) (w : List (Fin ⌈β⌉₊))
    {x : ℝ} (hx : x ∈ betaInterval β) :
    Dynamics.wordMap (Dynamics.affineSimIFS (betaRatio β) (betaTrans β)) w x ∈
      Set.Icc
        (Dynamics.wordMap (Dynamics.affineSimIFS (betaRatio β) (betaTrans β)) w 0)
        (Dynamics.wordMap (Dynamics.affineSimIFS (betaRatio β) (betaTrans β)) w (betaMax β)) :=
  ⟨wordMap_beta_mono hβ w hx.1, wordMap_beta_mono hβ w hx.2⟩

private lemma list_ofFn_map_cast {m n L : ℕ} (h : m = n) (w : Fin L → Fin m) :
    (List.ofFn w).map (Fin.cast h) = List.ofFn (fun i : Fin L ↦ Fin.cast h (w i)) := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
  have hilt : i < L := by simpa using hi1
  simp

private lemma word_outside_nhds {β₀ : ℝ} (hβ₀ : 1 < β₀)
    {L : ℕ} (w : Fin L → Fin ⌈β₀⌉₊)
    (hdisj : Disjoint
      (Dynamics.wordMap (Dynamics.affineSimIFS (betaRatio β₀) (betaTrans β₀))
        (List.ofFn w) '' betaInterval β₀)
      (⋃ l ∈ Finset.Icc 1 (⌈β₀⌉₊ - 1), betaSwitchRegion β₀ l)) :
    ∃ δ > 0, ∀ β : ℝ, |β - β₀| < δ → 1 < β → ∀ hceil : ⌈β⌉₊ = ⌈β₀⌉₊,
      Disjoint
        (Dynamics.wordMap (Dynamics.affineSimIFS (betaRatio β) (betaTrans β))
          (List.ofFn fun i : Fin L ↦ Fin.cast hceil.symm (w i)) '' betaInterval β)
        (⋃ l ∈ Finset.Icc 1 (⌈β⌉₊ - 1), betaSwitchRegion β l) := by
  classical
  let m := ⌈β₀⌉₊
  have hβ₀_pos : 0 < β₀ := zero_lt_one.trans hβ₀
  have hβ₀_sub : β₀ - 1 ≠ 0 := (sub_pos.mpr hβ₀).ne'
  let dFun : ℝ → ℝ := fun β ↦ ((m : ℝ) - 1) / (β - 1)
  let c0 : ℝ → ℝ := fun β ↦
    Dynamics.wordMap (Dynamics.affineSimIFS (betaRatioFixed m β) (betaTransFixed m β))
      (List.ofFn w) 0
  let c1 : ℝ → ℝ := fun β ↦
    Dynamics.wordMap (Dynamics.affineSimIFS (betaRatioFixed m β) (betaTransFixed m β))
      (List.ofFn w) (dFun β)
  have hd_cont : ContinuousAt dFun β₀ :=
    continuousAt_const.div (continuousAt_id.sub continuousAt_const) hβ₀_sub
  have hc0_cont : ContinuousAt c0 β₀ :=
    continuousAt_wordMap_betaFixed hβ₀_pos.ne' _ continuousAt_const
  have hc1_cont : ContinuousAt c1 β₀ :=
    continuousAt_wordMap_betaFixed hβ₀_pos.ne' _ hd_cont
  have hloc_l : ∀ l ∈ Finset.Icc 1 (m - 1), ∃ δl > 0, ∀ β : ℝ, |β - β₀| < δl →
      c1 β < (l : ℝ) / β ∨ dFun β / β + ((l : ℝ) - 1) / β < c0 β := by
    intro l hl
    let aFun : ℝ → ℝ := fun β ↦ (l : ℝ) / β
    let bFun : ℝ → ℝ := fun β ↦ dFun β / β + ((l : ℝ) - 1) / β
    have ha_cont : ContinuousAt aFun β₀ := continuousAt_const.div continuousAt_id hβ₀_pos.ne'
    have hb_cont : ContinuousAt bFun β₀ :=
      (hd_cont.div continuousAt_id hβ₀_pos.ne').add
        (continuousAt_const.div continuousAt_id hβ₀_pos.ne')
    have hc0_val : c0 β₀ =
        Dynamics.wordMap (Dynamics.affineSimIFS (betaRatio β₀) (betaTrans β₀)) (List.ofFn w) 0 :=
      (wordMap_beta_eq_fixed rfl (List.ofFn w) 0).symm.trans (by simp)
    have hc1_val : c1 β₀ =
        Dynamics.wordMap (Dynamics.affineSimIFS (betaRatio β₀) (betaTrans β₀))
          (List.ofFn w) (betaMax β₀) :=
      (wordMap_beta_eq_fixed rfl (List.ofFn w) (betaMax β₀)).symm.trans (by simp)
    have hdisj_l : Disjoint
        (Dynamics.wordMap (Dynamics.affineSimIFS (betaRatio β₀) (betaTrans β₀))
          (List.ofFn w) '' betaInterval β₀)
        (betaSwitchRegion β₀ l) :=
      hdisj.mono_right (subset_biUnion_of_mem hl)
    have h0_le_1 : c0 β₀ ≤ c1 β₀ := by
      rw [hc0_val, hc1_val]
      exact wordMap_beta_mono hβ₀ _ (zero_le_one.trans (one_le_betaMax hβ₀))
    have hsub_iv : Set.Icc (c0 β₀) (c1 β₀) ⊆
        Dynamics.wordMap (Dynamics.affineSimIFS (betaRatio β₀) (betaTrans β₀))
          (List.ofFn w) '' betaInterval β₀ := by
      rw [hc0_val, hc1_val, betaInterval_def]
      exact intermediate_value_Icc (zero_le_one.trans (one_le_betaMax hβ₀))
        (Dynamics.continuous_wordMap
          (fun j ↦ (Dynamics.isContractingSimilarity_affineSimIFS
            (betaRatio_pos hβ₀) (betaRatio_lt_one hβ₀) j).continuous) _).continuousOn
    have hsplit0 : c1 β₀ < aFun β₀ ∨ bFun β₀ < c0 β₀ := by
      by_contra hnot
      push Not at hnot
      have hmid_cyl : max (c0 β₀) (aFun β₀) ∈ Set.Icc (c0 β₀) (c1 β₀) :=
        ⟨le_max_left _ _, max_le h0_le_1 hnot.1⟩
      have hab_le : aFun β₀ ≤ bFun β₀ := by
        dsimp only [aFun, bFun, dFun]
        have hd1 : 1 ≤ ((m : ℝ) - 1) / (β₀ - 1) := one_le_betaMax hβ₀
        have hd_div := div_le_div_of_nonneg_right hd1 hβ₀_pos.le
        have hsplit_a : (l : ℝ) / β₀ = 1 / β₀ + ((l : ℝ) - 1) / β₀ := by ring
        linarith
      have hmid_sw : max (c0 β₀) (aFun β₀) ∈ betaSwitchRegion β₀ l := by
        rw [betaSwitchRegion_def]
        exact ⟨le_max_right _ _, max_le hnot.2 hab_le⟩
      exact Set.disjoint_left.mp hdisj_l (hsub_iv hmid_cyl) hmid_sw
    rcases hsplit0 with hlt_l | hlt_r
    · obtain ⟨δl, hδl, hball⟩ :=
        Metric.eventually_nhds_iff.mp (hc1_cont.eventually_lt ha_cont hlt_l)
      exact ⟨δl, hδl, fun β hβ ↦ Or.inl (hball (by simpa [Real.dist_eq] using hβ))⟩
    · obtain ⟨δl, hδl, hball⟩ :=
        Metric.eventually_nhds_iff.mp (hb_cont.eventually_lt hc0_cont hlt_r)
      exact ⟨δl, hδl, fun β hβ ↦ Or.inr (hball (by simpa [Real.dist_eq] using hβ))⟩
  choose δf hδf_pos hδf_spec using hloc_l
  let S : Finset ℕ := Finset.Icc 1 (m - 1)
  have hS_ne : S.Nonempty :=
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by have := two_le_ceil_beta hβ₀; omega⟩⟩
  let δ : ℝ := S.inf' hS_ne fun l ↦ if hl : l ∈ S then δf l hl else 1
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_inf'_iff]; intro l hl; rw [dite_eq_left hl]; exact hδf_pos l hl
  refine ⟨δ, hδ_pos, fun β hβ_dist hβ hceil ↦ ?_⟩
  rw [Set.disjoint_left]
  rintro y ⟨x, hx, rfl⟩ hy_sw
  simp only [mem_iUnion, exists_prop] at hy_sw
  obtain ⟨l, hl, hy_l⟩ := hy_sw
  rw [hceil] at hl
  have hβ_lt_l : |β - β₀| < δf l hl := by
    have hle : δ ≤ δf l hl := by
      have := Finset.inf'_le (f := fun l ↦ if hl : l ∈ S then δf l hl else 1) hl
      rwa [dite_eq_left hl] at this
    exact hβ_dist.trans_le hle
  have hpts := wordMap_beta_mem_Icc_endpoints hβ
    (List.ofFn fun i : Fin L ↦ Fin.cast hceil.symm (w i)) hx
  have hc0_eq :
      Dynamics.wordMap (Dynamics.affineSimIFS (betaRatio β) (betaTrans β))
        (List.ofFn fun i : Fin L ↦ Fin.cast hceil.symm (w i)) 0 = c0 β := by
    rw [← list_ofFn_map_cast, wordMap_beta_eq_fixed hceil]
  have hc1_eq :
      Dynamics.wordMap (Dynamics.affineSimIFS (betaRatio β) (betaTrans β))
        (List.ofFn fun i : Fin L ↦ Fin.cast hceil.symm (w i)) (betaMax β) = c1 β := by
    rw [← list_ofFn_map_cast, wordMap_beta_eq_fixed hceil]
    dsimp only [c1, dFun]; rw [betaMax_def, hceil]
  rw [hc0_eq, hc1_eq] at hpts
  have hceil_r : (⌈β⌉₊ : ℝ) = (m : ℝ) := by exact_mod_cast hceil
  rw [betaSwitchRegion_def, betaMax_def, hceil_r] at hy_l
  rcases hδf_spec l hl β hβ_lt_l with hlt_l | hlt_r <;> linarith [hpts.1, hpts.2, hy_l.1, hy_l.2]

private lemma word_inside_nhds {β₀ : ℝ} (hβ₀ : 1 < β₀)
    {L : ℕ} (w : Fin L → Fin ⌈β₀⌉₊)
    (hmap : ∃ (η : List (Fin ⌈β₀⌉₊)) (l : ℕ), l ∈ Finset.Icc 1 (⌈β₀⌉₊ - 1) ∧
      Dynamics.wordMap (Dynamics.affineSimIFS (betaRatio β₀) (betaTrans β₀))
        (List.ofFn w) '' betaInterval β₀ ⊆
          invWordMap (betaRatio β₀) (betaTrans β₀) η ⁻¹'
            Set.Ioo ((l : ℝ) / β₀) (betaMax β₀ / β₀ + ((l : ℝ) - 1) / β₀)) :
    ∃ δ > 0, ∀ β : ℝ, |β - β₀| < δ → 1 < β → ∀ hceil : ⌈β⌉₊ = ⌈β₀⌉₊,
      Disjoint
        (Dynamics.wordMap (Dynamics.affineSimIFS (betaRatio β) (betaTrans β))
          (List.ofFn fun i : Fin L ↦ Fin.cast hceil.symm (w i)) '' betaInterval β)
        (univoqueSet (betaRatio β) (betaTrans β)) := by
  obtain ⟨η, l, hl, hsub⟩ := hmap
  let m := ⌈β₀⌉₊
  have hβ₀_pos : 0 < β₀ := zero_lt_one.trans hβ₀
  have hβ₀_sub : β₀ - 1 ≠ 0 := (sub_pos.mpr hβ₀).ne'
  let dFun : ℝ → ℝ := fun β ↦ ((m : ℝ) - 1) / (β - 1)
  let c0 : ℝ → ℝ := fun β ↦
    Dynamics.wordMap (Dynamics.affineSimIFS (betaRatioFixed m β) (betaTransFixed m β))
      (List.ofFn w) 0
  let c1 : ℝ → ℝ := fun β ↦
    Dynamics.wordMap (Dynamics.affineSimIFS (betaRatioFixed m β) (betaTransFixed m β))
      (List.ofFn w) (dFun β)
  let g0 : ℝ → ℝ := fun β ↦ invWordMap (betaRatioFixed m β) (betaTransFixed m β) η (c0 β)
  let g1 : ℝ → ℝ := fun β ↦ invWordMap (betaRatioFixed m β) (betaTransFixed m β) η (c1 β)
  let aFun : ℝ → ℝ := fun β ↦ (l : ℝ) / β
  let bFun : ℝ → ℝ := fun β ↦ dFun β / β + ((l : ℝ) - 1) / β
  have hd_cont : ContinuousAt dFun β₀ :=
    continuousAt_const.div (continuousAt_id.sub continuousAt_const) hβ₀_sub
  have hg0_cont : ContinuousAt g0 β₀ :=
    continuousAt_invWordMap_betaFixed hβ₀_pos.ne' η
      (continuousAt_wordMap_betaFixed hβ₀_pos.ne' _ continuousAt_const)
  have hg1_cont : ContinuousAt g1 β₀ :=
    continuousAt_invWordMap_betaFixed hβ₀_pos.ne' η
      (continuousAt_wordMap_betaFixed hβ₀_pos.ne' _ hd_cont)
  have ha_cont : ContinuousAt aFun β₀ := continuousAt_const.div continuousAt_id hβ₀_pos.ne'
  have hb_cont : ContinuousAt bFun β₀ :=
    (hd_cont.div continuousAt_id hβ₀_pos.ne').add
      (continuousAt_const.div continuousAt_id hβ₀_pos.ne')
  have hg0_val : g0 β₀ =
      invWordMap (betaRatio β₀) (betaTrans β₀) η
        (Dynamics.wordMap (Dynamics.affineSimIFS (betaRatio β₀) (betaTrans β₀))
          (List.ofFn w) 0) := by
    dsimp only [g0, c0]; rw [← wordMap_beta_eq_fixed rfl, ← invWordMap_beta_eq_fixed rfl]; simp
  have hg1_val : g1 β₀ =
      invWordMap (betaRatio β₀) (betaTrans β₀) η
        (Dynamics.wordMap (Dynamics.affineSimIFS (betaRatio β₀) (betaTrans β₀))
          (List.ofFn w) (betaMax β₀)) := by
    dsimp only [g1, c1, dFun]
    rw [← betaMax_def, ← wordMap_beta_eq_fixed rfl, ← invWordMap_beta_eq_fixed rfl]; simp
  have hmem0 := hsub (wordMap_beta_zero_mem_image hβ₀ (List.ofFn w))
  have hmem1 := hsub (wordMap_beta_max_mem_image hβ₀ (List.ofFn w))
  rw [mem_preimage, ← hg0_val] at hmem0
  rw [mem_preimage, ← hg1_val] at hmem1
  have hev_lo : ∀ᶠ β in 𝓝 β₀, aFun β < g0 β := ha_cont.eventually_lt hg0_cont hmem0.1
  have hev_hi : ∀ᶠ β in 𝓝 β₀, g1 β < bFun β := hg1_cont.eventually_lt hb_cont hmem1.2
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hev_lo.and hev_hi)
  refine ⟨δ, hδ, fun β hβ_dist hβ hceil ↦ ?_⟩
  have _ : NeZero ⌈β⌉₊ := neZero_ceil_of_one_lt hβ
  obtain ⟨hlo_β, hhi_β⟩ := hball (by simpa [Real.dist_eq] using hβ_dist)
  rw [Set.disjoint_left]
  rintro y ⟨x, hx, rfl⟩ hyU
  have hpts := wordMap_beta_mem_Icc_endpoints hβ
    (List.ofFn fun i : Fin L ↦ Fin.cast hceil.symm (w i)) hx
  have hc0_eq :
      Dynamics.wordMap (Dynamics.affineSimIFS (betaRatio β) (betaTrans β))
        (List.ofFn fun i : Fin L ↦ Fin.cast hceil.symm (w i)) 0 = c0 β := by
    rw [← list_ofFn_map_cast, wordMap_beta_eq_fixed hceil]
  have hc1_eq :
      Dynamics.wordMap (Dynamics.affineSimIFS (betaRatio β) (betaTrans β))
        (List.ofFn fun i : Fin L ↦ Fin.cast hceil.symm (w i)) (betaMax β) = c1 β := by
    rw [← list_ofFn_map_cast, wordMap_beta_eq_fixed hceil]
    dsimp only [c1, dFun]; rw [betaMax_def, hceil]
  rw [hc0_eq, hc1_eq] at hpts
  let η_β : List (Fin ⌈β⌉₊) := η.map (Fin.cast hceil.symm)
  have hmono_inv := strictMono_invWordMap (a := betaTrans β) (betaRatio_pos hβ) η_β
  have hinv_c0 : invWordMap (betaRatio β) (betaTrans β) η_β (c0 β) = g0 β :=
    invWordMap_beta_eq_fixed hceil η (c0 β)
  have hinv_c1 : invWordMap (betaRatio β) (betaTrans β) η_β (c1 β) = g1 β :=
    invWordMap_beta_eq_fixed hceil η (c1 β)
  have hinv_lo : aFun β < invWordMap (betaRatio β) (betaTrans β) η_β
      (Dynamics.wordMap (Dynamics.affineSimIFS (betaRatio β) (betaTrans β))
        (List.ofFn fun i : Fin L ↦ Fin.cast hceil.symm (w i)) x) :=
    hlo_β.trans_le (hinv_c0 ▸ hmono_inv.monotone hpts.1)
  have hinv_hi : invWordMap (betaRatio β) (betaTrans β) η_β
      (Dynamics.wordMap (Dynamics.affineSimIFS (betaRatio β) (betaTrans β))
        (List.ofFn fun i : Fin L ↦ Fin.cast hceil.symm (w i)) x) < bFun β :=
    (hinv_c1 ▸ hmono_inv.monotone hpts.2).trans_lt hhi_β
  have hinv_sw : invWordMap (betaRatio β) (betaTrans β) η_β
      (Dynamics.wordMap (Dynamics.affineSimIFS (betaRatio β) (betaTrans β))
        (List.ofFn fun i : Fin L ↦ Fin.cast hceil.symm (w i)) x) ∈
      switchLocus (betaRatio β) (betaTrans β) := by
    rw [switchLocus_betaIFS_eq_biUnion hβ]
    refine mem_iUnion₂.mpr ⟨l, hceil ▸ hl, ?_⟩
    have hceil_r : (⌈β⌉₊ : ℝ) = (m : ℝ) := by exact_mod_cast hceil
    rw [betaSwitchRegion_def, betaMax_def, hceil_r]
    exact ⟨hinv_lo.le, hinv_hi.le⟩
  exact not_mem_univoqueSet_of_invWordMap_mem_switchLocus
    (betaRatio_pos hβ) (betaRatio_lt_one hβ) hinv_sw hyU

/-- **Perturbation stability of the SFT forbidden-block presentation**: near any non-integer
$\beta_0 > 1$ satisfying $(\lceil \beta_0 \rceil_+ - 1, \lceil \beta_0 \rceil_+)$ bounds, if
there exist $L \ge 2$ and $F \subseteq \mathrm{Fin}\,L \to \mathrm{Fin}\,\lceil \beta_0 \rceil_+$
such that every $w \notin F$ has its cylinder image disjoint from the switch regions and every
$w \in F$ maps under some finite inverse branch into the interior of a switch region, then there
exists $\delta > 0$ such that on $(\beta_0 - \delta, \beta_0 + \delta)$ the alphabet size
$\lceil \beta \rceil_+ = \lceil \beta_0 \rceil_+$ is constant and
$\widetilde{U}_\beta = \mathrm{blockAvoidSet}\,L\,F_\beta$. -/
theorem exists_delta_uniqueCodingSet_eq_blockAvoidSet
    {β₀ : ℝ} (hβ₀ : 1 < β₀) (hβ₀_lo : (⌈β₀⌉₊ : ℝ) - 1 < β₀) (hβ₀_hi : β₀ < (⌈β₀⌉₊ : ℝ))
    {L : ℕ} {F : Set (Fin L → Fin ⌈β₀⌉₊)}
    (hout : ∀ w : Fin L → Fin ⌈β₀⌉₊, w ∉ F →
      Disjoint
        (Dynamics.wordMap (Dynamics.affineSimIFS (betaRatio β₀) (betaTrans β₀))
          (List.ofFn w) '' betaInterval β₀)
        (⋃ l ∈ Finset.Icc 1 (⌈β₀⌉₊ - 1), betaSwitchRegion β₀ l))
    (hin : ∀ w : Fin L → Fin ⌈β₀⌉₊, w ∈ F →
      ∃ (η : List (Fin ⌈β₀⌉₊)) (l : ℕ), l ∈ Finset.Icc 1 (⌈β₀⌉₊ - 1) ∧
        Dynamics.wordMap (Dynamics.affineSimIFS (betaRatio β₀) (betaTrans β₀))
          (List.ofFn w) '' betaInterval β₀ ⊆
            invWordMap (betaRatio β₀) (betaTrans β₀) η ⁻¹'
              Set.Ioo ((l : ℝ) / β₀) (betaMax β₀ / β₀ + ((l : ℝ) - 1) / β₀)) :
    ∃ δ > 0, ∀ β ∈ Set.Ioo (β₀ - δ) (β₀ + δ),
      1 < β ∧ ∃ hceil : ⌈β⌉₊ = ⌈β₀⌉₊,
        uniqueCodingSet (betaRatio β) (betaTrans β) =
          blockAvoidSet L
            ((fun (w : Fin L → Fin ⌈β₀⌉₊) (i : Fin L) ↦ Fin.cast hceil.symm (w i)) '' F) := by
  classical
  have _ : NeZero ⌈β₀⌉₊ := neZero_ceil_of_one_lt hβ₀
  have hw_nhd : ∀ w : Fin L → Fin ⌈β₀⌉₊, ∃ δw > 0,
      ∀ β : ℝ, |β - β₀| < δw → 1 < β → ∀ hceil : ⌈β⌉₊ = ⌈β₀⌉₊,
        (w ∉ F → Disjoint
          (Dynamics.wordMap (Dynamics.affineSimIFS (betaRatio β) (betaTrans β))
            (List.ofFn fun i : Fin L ↦ Fin.cast hceil.symm (w i)) '' betaInterval β)
          (⋃ l ∈ Finset.Icc 1 (⌈β⌉₊ - 1), betaSwitchRegion β l)) ∧
        (w ∈ F → Disjoint
          (Dynamics.wordMap (Dynamics.affineSimIFS (betaRatio β) (betaTrans β))
            (List.ofFn fun i : Fin L ↦ Fin.cast hceil.symm (w i)) '' betaInterval β)
          (univoqueSet (betaRatio β) (betaTrans β))) := by
    intro w
    by_cases hw : w ∈ F
    · obtain ⟨δw, hδw, hspec⟩ := word_inside_nhds hβ₀ w (hin w hw)
      exact ⟨δw, hδw, fun β hdist hβ hceil ↦
        ⟨fun hnot ↦ absurd hw hnot, fun _ ↦ hspec β hdist hβ hceil⟩⟩
    · obtain ⟨δw, hδw, hspec⟩ := word_outside_nhds hβ₀ w (hout w hw)
      exact ⟨δw, hδw, fun β hdist hβ hceil ↦
        ⟨fun _ ↦ hspec β hdist hβ hceil, fun hmem ↦ absurd hmem hw⟩⟩
  choose δw hδw_pos hδw_spec using hw_nhd
  let δ_base : ℝ := min (min (β₀ - 1) (β₀ - ((⌈β₀⌉₊ : ℝ) - 1))) ((⌈β₀⌉₊ : ℝ) - β₀)
  have hδ_base_pos : 0 < δ_base :=
    lt_min (lt_min (sub_pos.mpr hβ₀) (sub_pos.mpr hβ₀_lo)) (sub_pos.mpr hβ₀_hi)
  let δ : ℝ := min δ_base (Finset.univ.inf' Finset.univ_nonempty δw)
  have hδ_pos : 0 < δ :=
    lt_min hδ_base_pos ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun w _ ↦ hδw_pos w)
  refine ⟨δ, hδ_pos, fun β hβ_Ioo ↦ ?_⟩
  have hβ_dist : |β - β₀| < δ := abs_lt.mpr ⟨by linarith [hβ_Ioo.1], by linarith [hβ_Ioo.2]⟩
  have hβ_base : |β - β₀| < δ_base := hβ_dist.trans_le (min_le_left _ _)
  obtain ⟨hβ_lo_b, hβ_hi_b⟩ := abs_lt.mp hβ_base
  have hβ_gt1 : 1 < β := by
    have : δ_base ≤ β₀ - 1 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hβ_gt_ceil : (⌈β₀⌉₊ : ℝ) - 1 < β := by
    have : δ_base ≤ β₀ - ((⌈β₀⌉₊ : ℝ) - 1) := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hβ_lt_ceil : β < (⌈β₀⌉₊ : ℝ) := by
    have : δ_base ≤ (⌈β₀⌉₊ : ℝ) - β₀ := min_le_right _ _
    linarith
  have hceil : ⌈β⌉₊ = ⌈β₀⌉₊ := ceil_eq_of_Ioo (zero_lt_one.trans hβ₀) hβ_gt_ceil hβ_lt_ceil.le
  refine ⟨hβ_gt1, hceil, ?_⟩
  have _ : NeZero ⌈β⌉₊ := neZero_ceil_of_one_lt hβ_gt1
  let F_β : Set (Fin L → Fin ⌈β⌉₊) :=
    (fun (w : Fin L → Fin ⌈β₀⌉₊) (i : Fin L) ↦ Fin.cast hceil.symm (w i)) '' F
  have hcast_bij : ∀ u : Fin L → Fin ⌈β⌉₊,
      u ∈ F_β ↔ (fun i : Fin L ↦ Fin.cast hceil (u i)) ∈ F := by
    intro u
    constructor
    · rintro ⟨w, hw, rfl⟩
      convert hw using 1
      ext i
      simp
    · intro hu
      refine ⟨fun i ↦ Fin.cast hceil (u i), hu, ?_⟩
      ext i
      simp
  have hw_β : ∀ u : Fin L → Fin ⌈β⌉₊,
      (u ∉ F_β → Disjoint
        (Dynamics.wordMap (Dynamics.affineSimIFS (betaRatio β) (betaTrans β))
          (List.ofFn u) '' attractorSet (betaRatio β) (betaTrans β))
        (switchLocus (betaRatio β) (betaTrans β))) ∧
      (u ∈ F_β → Disjoint
        (Dynamics.wordMap (Dynamics.affineSimIFS (betaRatio β) (betaTrans β))
          (List.ofFn u) '' attractorSet (betaRatio β) (betaTrans β))
        (univoqueSet (betaRatio β) (betaTrans β))) := by
    intro u
    let w₀ : Fin L → Fin ⌈β₀⌉₊ := fun i ↦ Fin.cast hceil (u i)
    have hu_eq : (fun i : Fin L ↦ Fin.cast hceil.symm (w₀ i)) = u := by
      ext i; simp [w₀]
    have hdist_w : |β - β₀| < δw w₀ :=
      hβ_dist.trans_le ((min_le_right _ _).trans (Finset.inf'_le δw (Finset.mem_univ w₀)))
    obtain ⟨hout_w, hin_w⟩ := hδw_spec w₀ β hdist_w hβ_gt1 hceil
    rw [hu_eq, ← attractorSet_betaIFS hβ_gt1] at hout_w hin_w
    rw [← switchLocus_betaIFS_eq_biUnion hβ_gt1] at hout_w
    exact ⟨fun hu ↦ hout_w (fun hw₀ ↦ hu ((hcast_bij u).mpr hw₀)),
      fun hu ↦ hin_w ((hcast_bij u).mp hu)⟩
  let F_sw := ifsForbiddenBlocks (betaRatio β) (betaTrans β)
    (switchLocus (betaRatio β) (betaTrans β)) L
  have hF_sw_sub : F_sw ⊆ F_β := by
    intro u hu
    by_contra hunot
    rw [mem_ifsForbiddenBlocks_iff] at hu
    exact Set.not_disjoint_iff_nonempty_inter.mpr hu ((hw_β u).1 hunot)
  have heq_sw : uniqueCodingSet (betaRatio β) (betaTrans β) = blockAvoidSet L F_sw :=
    uniqueCodingSet_eq_blockAvoidSet_of_disjoint (betaRatio_pos hβ_gt1) (betaRatio_lt_one hβ_gt1)
      fun u hu ↦ (hw_β u).2 (hF_sw_sub hu)
  apply Subset.antisymm
  · intro ω hω k hu_mem
    have hshiftU : Dynamics.seqShift^[k] ω ∈ uniqueCodingSet (betaRatio β) (betaTrans β) :=
      mapsTo_iterate_seqShift_uniqueCodingSet (betaRatio_pos hβ_gt1) (betaRatio_lt_one hβ_gt1) k hω
    have hcyl : simProj (betaRatio β) (betaTrans β) (Dynamics.seqShift^[k] ω) ∈
        Dynamics.wordMap (Dynamics.affineSimIFS (betaRatio β) (betaTrans β))
          (List.ofFn fun i : Fin L ↦ ω (k + i.1)) '' attractorSet (betaRatio β) (betaTrans β) := by
      refine ⟨simProj (betaRatio β) (betaTrans β) (Dynamics.seqShift^[L] (Dynamics.seqShift^[k] ω)),
        simProj_mem_attractorSet _ _ _, ?_⟩
      have hof : List.ofFn (fun i : Fin L ↦ ω (k + i.1)) =
          Dynamics.seqRestrict (Dynamics.seqShift^[k] ω) L := by
        refine List.ext_getElem (by simp) fun n hn1 hn2 ↦ ?_
        have hn_lt : n < L := by simpa using hn1
        rw [List.getElem_ofFn, Dynamics.seqRestrict_getElem hn_lt, Dynamics.seqShift_iterate,
          Nat.add_comm]
      rw [hof, ← simProj_seqAppendWord (betaRatio_pos hβ_gt1) (betaRatio_lt_one hβ_gt1),
        Dynamics.seqAppendWord_seqRestrict_seqShift]
    exact Set.disjoint_left.mp ((hw_β _).2 hu_mem) hcyl hshiftU
  · rw [heq_sw]
    intro ω hω k hk
    exact hω k (hF_sw_sub hk)

private lemma betaSwitchRegion_pairwise_disjoint {β₀ : ℝ}
    (hβ₀ : 1 < β₀) (hβ₀_lo : (⌈β₀⌉₊ : ℝ) - 1 < β₀) :
    ∀ {l₁ l₂ : ℕ}, l₁ ∈ Finset.Icc 1 (⌈β₀⌉₊ - 1) → l₂ ∈ Finset.Icc 1 (⌈β₀⌉₊ - 1) →
      l₁ ≠ l₂ → Disjoint (betaSwitchRegion β₀ l₁) (betaSwitchRegion β₀ l₂) := by
  have hβ₀_pos : 0 < β₀ := zero_lt_one.trans hβ₀
  have h2 := two_le_ceil_beta hβ₀
  intro l₁ l₂ hl₁ hl₂ hne
  obtain ⟨hl₁_1, hl₁_le⟩ := Finset.mem_Icc.mp hl₁
  obtain ⟨hl₂_1, hl₂_le⟩ := Finset.mem_Icc.mp hl₂
  rcases eq_or_lt_of_le h2 with hm2 | hm3
  · omega
  · have hd_lt2 : betaMax β₀ < 2 := by
      rw [betaMax_def, div_lt_iff₀ (sub_pos.mpr hβ₀)]
      have hm3r : (3 : ℝ) ≤ (⌈β₀⌉₊ : ℝ) := by exact_mod_cast hm3
      linarith
    have hstep : ∀ {a b : ℕ}, a < b →
        betaMax β₀ / β₀ + ((a : ℝ) - 1) / β₀ < (b : ℝ) / β₀ := by
      intro a b hab
      have hab_r : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hab
      have hnum : betaMax β₀ + ((a : ℝ) - 1) < (b : ℝ) := by linarith
      simpa [add_div] using div_lt_div_of_pos_right hnum hβ₀_pos
    rw [betaSwitchRegion_def, betaSwitchRegion_def, Set.disjoint_left]
    intro x hx₁ hx₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [hx₁.2, hx₂.1, hstep hlt]
    · linarith [hx₂.2, hx₁.1, hstep hgt]

/-- Constructive cylinder-separated forbidden-block family from finite-step endpoint escape at
a non-integer $\beta_0 > 1$. -/
theorem exists_blockAvoidSet_beta_of_switch_endpoints
    {β₀ : ℝ} (hβ₀ : 1 < β₀) (hβ₀_lo : (⌈β₀⌉₊ : ℝ) - 1 < β₀) (hβ₀_hi : β₀ < (⌈β₀⌉₊ : ℝ))
    (hLeft : ∀ l ∈ Finset.Icc 1 (⌈β₀⌉₊ - 1), ∃ η : List (Fin ⌈β₀⌉₊),
      invWordMap (betaRatio β₀) (betaTrans β₀) η ((l : ℝ) / β₀) ∈
        ⋃ i ∈ Finset.Icc 1 (⌈β₀⌉₊ - 1),
          Set.Ioo ((i : ℝ) / β₀) (betaMax β₀ / β₀ + ((i : ℝ) - 1) / β₀))
    (hRight : ∀ l ∈ Finset.Icc 1 (⌈β₀⌉₊ - 1), ∃ ω : List (Fin ⌈β₀⌉₊),
      invWordMap (betaRatio β₀) (betaTrans β₀) ω
          (betaMax β₀ / β₀ + ((l : ℝ) - 1) / β₀) ∈
        ⋃ i ∈ Finset.Icc 1 (⌈β₀⌉₊ - 1),
          Set.Ioo ((i : ℝ) / β₀) (betaMax β₀ / β₀ + ((i : ℝ) - 1) / β₀)) :
    ∃ (L : ℕ) (F : Set (Fin L → Fin ⌈β₀⌉₊)), 2 ≤ L ∧
      (∀ w : Fin L → Fin ⌈β₀⌉₊, w ∉ F →
        Disjoint
          (Dynamics.wordMap (Dynamics.affineSimIFS (betaRatio β₀) (betaTrans β₀))
            (List.ofFn w) '' betaInterval β₀)
          (⋃ l ∈ Finset.Icc 1 (⌈β₀⌉₊ - 1), betaSwitchRegion β₀ l)) ∧
      (∀ w : Fin L → Fin ⌈β₀⌉₊, w ∈ F →
        ∃ (η : List (Fin ⌈β₀⌉₊)) (l : ℕ), l ∈ Finset.Icc 1 (⌈β₀⌉₊ - 1) ∧
          Dynamics.wordMap (Dynamics.affineSimIFS (betaRatio β₀) (betaTrans β₀))
            (List.ofFn w) '' betaInterval β₀ ⊆
              invWordMap (betaRatio β₀) (betaTrans β₀) η ⁻¹'
                Set.Ioo ((l : ℝ) / β₀) (betaMax β₀ / β₀ + ((l : ℝ) - 1) / β₀)) := by
  classical
  have _ := hβ₀_hi
  have _ : NeZero ⌈β₀⌉₊ := neZero_ceil_of_one_lt hβ₀
  have hβ₀_pos : 0 < β₀ := zero_lt_one.trans hβ₀
  let S : Finset ℕ := Finset.Icc 1 (⌈β₀⌉₊ - 1)
  have hS_ne : S.Nonempty :=
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by have := two_le_ceil_beta hβ₀; omega⟩⟩
  let Uopen : Set ℝ := ⋃ i ∈ S, Set.Ioo ((i : ℝ) / β₀) (betaMax β₀ / β₀ + ((i : ℝ) - 1) / β₀)
  have hUopen : IsOpen Uopen := isOpen_biUnion fun _ _ ↦ isOpen_Ioo
  have hloc : ∀ l ∈ S, ∃ (εL εR : ℝ) (ηL ηR : List (Fin ⌈β₀⌉₊)),
      0 < εL ∧ 0 < εR ∧
      (∀ x ∈ Metric.ball ((l : ℝ) / β₀) εL, invWordMap (betaRatio β₀) (betaTrans β₀) ηL x ∈ Uopen) ∧
      (∀ x ∈ Metric.ball (betaMax β₀ / β₀ + ((l : ℝ) - 1) / β₀) εR,
        invWordMap (betaRatio β₀) (betaTrans β₀) ηR x ∈ Uopen) := by
    intro l hl
    obtain ⟨ηL, hηL⟩ := hLeft l hl
    obtain ⟨ηR, hηR⟩ := hRight l hl
    obtain ⟨εL, hεL, hbL⟩ := Metric.isOpen_iff.mp
      (hUopen.preimage (continuous_invWordMap _ _ ηL)) _ hηL
    obtain ⟨εR, hεR, hbR⟩ := Metric.isOpen_iff.mp
      (hUopen.preimage (continuous_invWordMap _ _ ηR)) _ hηR
    exact ⟨εL, εR, ηL, ηR, hεL, hεR, hbL, hbR⟩
  choose εL εR ηL ηR hεL_pos hεR_pos hbL hbR using hloc
  let δ : ℝ := S.inf' hS_ne fun l ↦
    if hl : l ∈ S then min (εL l hl / 2) (εR l hl / 2) else 1
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_inf'_iff]; intro l hl; rw [dite_eq_left hl]
    exact lt_min (half_pos (hεL_pos l hl)) (half_pos (hεR_pos l hl))
  let hhyp := Dynamics.isHyperbolicIFSWith_affineSimIFS (t := betaTrans β₀)
    (betaRatio_pos hβ₀) (betaRatio_lt_one hβ₀)
  have hcomp : IsCompact (attractorSet (betaRatio β₀) (betaTrans β₀)) :=
    isCompact_attractorSet (betaRatio_pos hβ₀) (betaRatio_lt_one hβ₀)
  let ρ : ℝ := ((Finset.univ.sup fun i : Fin ⌈β₀⌉₊ ↦ Real.toNNReal (betaRatio β₀ i) : ℝ≥0) : ℝ)
  have hρ_lt : ρ < 1 := by exact_mod_cast hhyp.lt_one
  have htend :
      Tendsto (fun L : ℕ ↦ ρ ^ L * Metric.diam (attractorSet (betaRatio β₀) (betaTrans β₀)))
        atTop (𝓝 0) := by
    dsimp only [ρ]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (NNReal.coe_nonneg _) hρ_lt).mul_const _
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hδ_pos))
  let L : ℕ := max 2 L₀
  let F := ifsForbiddenBlocks (betaRatio β₀) (betaTrans β₀)
    (switchLocus (betaRatio β₀) (betaTrans β₀)) L
  refine ⟨L, F, le_max_left _ _, ?_, ?_⟩
  · intro w hw
    rw [← attractorSet_betaIFS hβ₀, ← switchLocus_betaIFS_eq_biUnion hβ₀, Set.disjoint_left]
    exact fun y hy_cyl hy_sw ↦ hw ⟨y, hy_cyl, hy_sw⟩
  · intro w hw
    obtain ⟨y, hy_cyl, hy_sw⟩ := hw
    rw [switchLocus_betaIFS_eq_biUnion hβ₀] at hy_sw
    obtain ⟨l, hl, hy_l⟩ := mem_iUnion₂.mp hy_sw
    rw [betaSwitchRegion_def] at hy_l
    have hy_cyl' : y ∈ Dynamics.wordMap (Dynamics.affineSimIFS (betaRatio β₀) (betaTrans β₀))
        (List.ofFn w) '' betaInterval β₀ := by rwa [← attractorSet_betaIFS hβ₀]
    have hdiam : Metric.diam
        (Dynamics.wordMap (Dynamics.affineSimIFS (betaRatio β₀) (betaTrans β₀))
          (List.ofFn w) '' betaInterval β₀) < δ := by
      rw [← attractorSet_betaIFS hβ₀]
      have hbd := Dynamics.diam_ifsCell_le hhyp hcomp.isBounded (List.ofFn w)
      rw [Dynamics.ifsCell_def, List.length_ofFn] at hbd
      exact hbd.trans_lt (hL₀ L (le_max_right _ _))
    have hcomp_cyl : IsCompact
        (Dynamics.wordMap (Dynamics.affineSimIFS (betaRatio β₀) (betaTrans β₀))
          (List.ofFn w) '' betaInterval β₀) := by
      rw [← attractorSet_betaIFS hβ₀]
      exact hcomp.image (Dynamics.continuous_wordMap
        (fun j ↦ (Dynamics.isContractingSimilarity_affineSimIFS
          (betaRatio_pos hβ₀) (betaRatio_lt_one hβ₀) j).continuous) _)
    have hδ_le : δ ≤ min (εL l hl / 2) (εR l hl / 2) := by
      have := Finset.inf'_le (f := fun l ↦
        if hl : l ∈ S then min (εL l hl / 2) (εR l hl / 2) else 1) hl
      rwa [dite_eq_left hl] at this
    have hleL : δ ≤ εL l hl / 2 := hδ_le.trans (min_le_left _ _)
    have hleR : δ ≤ εR l hl / 2 := hδ_le.trans (min_le_right _ _)
    have hsub_U : ∃ η : List (Fin ⌈β₀⌉₊),
        Dynamics.wordMap (Dynamics.affineSimIFS (betaRatio β₀) (betaTrans β₀))
          (List.ofFn w) '' betaInterval β₀ ⊆
            invWordMap (betaRatio β₀) (betaTrans β₀) η ⁻¹' Uopen := by
      by_cases hy_left : y < (l : ℝ) / β₀ + εL l hl / 2
      · refine ⟨ηL l hl, fun x hx ↦ hbL l hl x ?_⟩
        have hxy := (Metric.dist_le_diam_of_mem hcomp_cyl.isBounded hx hy_cyl').trans_lt hdiam
        rw [Real.dist_eq] at hxy; rw [Metric.mem_ball, Real.dist_eq]
        obtain ⟨h1, h2⟩ := abs_lt.mp hxy
        exact abs_lt.mpr ⟨by linarith [hy_l.1], by linarith⟩
      · by_cases hy_right : betaMax β₀ / β₀ + ((l : ℝ) - 1) / β₀ - εR l hl / 2 < y
        · refine ⟨ηR l hl, fun x hx ↦ hbR l hl x ?_⟩
          have hxy := (Metric.dist_le_diam_of_mem hcomp_cyl.isBounded hx hy_cyl').trans_lt hdiam
          rw [Real.dist_eq] at hxy; rw [Metric.mem_ball, Real.dist_eq]
          obtain ⟨h1, h2⟩ := abs_lt.mp hxy
          exact abs_lt.mpr ⟨by linarith, by linarith [hy_l.2]⟩
        · refine ⟨[], fun x hx ↦ ?_⟩
          have hxy := (Metric.dist_le_diam_of_mem hcomp_cyl.isBounded hx hy_cyl').trans_lt hdiam
          rw [Real.dist_eq] at hxy
          obtain ⟨h1, h2⟩ := abs_lt.mp hxy
          rw [mem_preimage, invWordMap_nil]
          exact mem_iUnion₂.mpr ⟨l, hl, by linarith, by linarith⟩
    obtain ⟨η, hη_sub⟩ := hsub_U
    have h0_mem := hη_sub (wordMap_beta_zero_mem_image hβ₀ (List.ofFn w))
    rw [mem_preimage] at h0_mem
    obtain ⟨i₀, hi₀, h0_Ioo⟩ := mem_iUnion₂.mp h0_mem
    refine ⟨η, i₀, hi₀, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hx_U := hη_sub ⟨x, hx, rfl⟩
    rw [mem_preimage] at hx_U
    obtain ⟨i, hi, hx_Ioo⟩ := mem_iUnion₂.mp hx_U
    by_cases hi_eq : i = i₀
    · subst hi_eq; exact hx_Ioo
    · exfalso
      have hpts := wordMap_beta_mem_Icc_endpoints hβ₀ (List.ofFn w) hx
      have hconn : Set.Icc
          (invWordMap (betaRatio β₀) (betaTrans β₀) η
            (Dynamics.wordMap (Dynamics.affineSimIFS (betaRatio β₀) (betaTrans β₀))
              (List.ofFn w) 0))
          (invWordMap (betaRatio β₀) (betaTrans β₀) η
            (Dynamics.wordMap (Dynamics.affineSimIFS (betaRatio β₀) (betaTrans β₀))
              (List.ofFn w) x)) ⊆ Uopen := by
        intro z hz
        have hcyl_sub : Set.Icc
            (Dynamics.wordMap (Dynamics.affineSimIFS (betaRatio β₀) (betaTrans β₀))
              (List.ofFn w) 0)
            (Dynamics.wordMap (Dynamics.affineSimIFS (betaRatio β₀) (betaTrans β₀))
              (List.ofFn w) x) ⊆
            Dynamics.wordMap (Dynamics.affineSimIFS (betaRatio β₀) (betaTrans β₀))
              (List.ofFn w) '' betaInterval β₀ := by
          rw [betaInterval_def]
          exact (intermediate_value_Icc hx.1
            (Dynamics.continuous_wordMap
              (fun j ↦ (Dynamics.isContractingSimilarity_affineSimIFS
                (betaRatio_pos hβ₀) (betaRatio_lt_one hβ₀) j).continuous) _).continuousOn).trans
            (Set.image_mono (Set.Icc_subset_Icc_right hx.2))
        obtain ⟨t, ht, rfl⟩ :=
          intermediate_value_Icc (wordMap_beta_mono hβ₀ _ hx.1)
            (continuous_invWordMap _ _ η).continuousOn hz
        exact hη_sub (hcyl_sub ht)
      have h0_le_x :
          invWordMap (betaRatio β₀) (betaTrans β₀) η
            (Dynamics.wordMap (Dynamics.affineSimIFS (betaRatio β₀) (betaTrans β₀))
              (List.ofFn w) 0) ≤
          invWordMap (betaRatio β₀) (betaTrans β₀) η
            (Dynamics.wordMap (Dynamics.affineSimIFS (betaRatio β₀) (betaTrans β₀))
              (List.ofFn w) x) :=
        (strictMono_invWordMap (a := betaTrans β₀) (betaRatio_pos hβ₀) η).monotone
          (wordMap_beta_mono hβ₀ _ hx.1)
      have hsep_contra : ∀ {a b : ℕ}, a ∈ S → b ∈ S → a < b →
          betaMax β₀ / β₀ + ((a : ℝ) - 1) / β₀ ∈ Uopen → False := by
        intro a b ha hb hab hmid_in
        obtain ⟨j, hj, hj_mem⟩ := mem_iUnion₂.mp hmid_in
        have hnot_disj : ¬ Disjoint (betaSwitchRegion β₀ a) (betaSwitchRegion β₀ j) := by
          rw [Set.not_disjoint_iff]
          refine ⟨betaMax β₀ / β₀ + ((a : ℝ) - 1) / β₀, ?_, Ioo_subset_Icc_self hj_mem⟩
          rw [betaSwitchRegion_def]
          refine ⟨?_, le_rfl⟩
          have hd1 := div_le_div_of_nonneg_right (one_le_betaMax hβ₀) hβ₀_pos.le
          have : (a : ℝ) / β₀ = 1 / β₀ + ((a : ℝ) - 1) / β₀ := by ring
          linarith
        have haj : a = j := by
          by_contra hne_aj
          exact hnot_disj
            (betaSwitchRegion_pairwise_disjoint hβ₀ hβ₀_lo ha hj hne_aj)
        subst haj
        exact lt_irrefl _ hj_mem.2
      have hgap : ∀ {a b : ℕ}, a ∈ S → b ∈ S → a < b →
          betaMax β₀ / β₀ + ((a : ℝ) - 1) / β₀ < (b : ℝ) / β₀ := by
        intro a b ha hb hab
        obtain ⟨ha1, hale⟩ := Finset.mem_Icc.mp ha
        obtain ⟨hb1, hble⟩ := Finset.mem_Icc.mp hb
        have hm3 : (3 : ℝ) ≤ (⌈β₀⌉₊ : ℝ) := by exact_mod_cast (show 3 ≤ ⌈β₀⌉₊ by omega)
        have hd_lt2 : betaMax β₀ < 2 := by
          rw [betaMax_def, div_lt_iff₀ (sub_pos.mpr hβ₀)]; linarith
        have hab_r : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hab
        have hnum : betaMax β₀ + ((a : ℝ) - 1) < (b : ℝ) := by linarith
        simpa [add_div] using div_lt_div_of_pos_right hnum hβ₀_pos
      rcases lt_or_gt_of_ne hi_eq with hlt | hgt
      · linarith [hx_Ioo.2, hgap hi hi₀ hlt, h0_Ioo.1, h0_le_x]
      · exact hsep_contra hi₀ hi hgt
          (hconn ⟨h0_Ioo.2.le, (hgap hi₀ hi hgt).le.trans hx_Ioo.1.le⟩)

end BetaPerturbation

/-! ### 2. Local Dimension Formula and Strict Antitonicity -/

section LocalStrictAntitonicity

private lemma perronRoot_reindex {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) (A : Matrix W W ℝ) :
    Matrix.perronRoot (Matrix.reindex e.symm e.symm A) = Matrix.perronRoot A := by
  classical
  let _ : NormedRing (Matrix V V ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix V V ℂ) := Matrix.linftyOpNormedAlgebra
  let _ : NormedRing (Matrix W W ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix W W ℂ) := Matrix.linftyOpNormedAlgebra
  have hre : (Matrix.reindex e.symm e.symm A).map Complex.ofReal =
      Matrix.reindex e.symm e.symm (A.map Complex.ofReal) := by
    ext i j; simp
  have hchar : ((Matrix.reindex e.symm e.symm A).map Complex.ofReal).charpoly =
      (A.map Complex.ofReal).charpoly := by
    rw [hre, Matrix.charpoly_reindex]
  have hspec : spectrum ℂ ((Matrix.reindex e.symm e.symm A).map Complex.ofReal) =
      spectrum ℂ (A.map Complex.ofReal) := by
    ext z; simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, hchar]
  simp only [Matrix.perronRoot_def, spectralRadius_eq_of_unital, hspec]

private lemma perronRoot_sftGraphEdges_cast {m n L : ℕ} (h : m = n) (F : Set (Fin L → Fin n)) :
    Matrix.perronRoot
      (gdZeroOneAdjMatrix (sftGraphEdges L
        ((fun (w : Fin L → Fin n) (i : Fin L) ↦ Fin.cast h.symm (w i)) '' F))) =
    Matrix.perronRoot (gdZeroOneAdjMatrix (sftGraphEdges L F)) := by
  classical
  let F' : Set (Fin L → Fin m) :=
    (fun (w : Fin L → Fin n) (i : Fin L) ↦ Fin.cast h.symm (w i)) '' F
  have hnotF : ∀ w : Fin L → Fin m, w ∉ F' ↔ (fun i : Fin L ↦ Fin.cast h (w i)) ∉ F := by
    intro w
    constructor
    · intro hnot hmem
      refine hnot ⟨_, hmem, ?_⟩
      ext i; simp
    · rintro hnot ⟨u, hu, heq⟩
      apply hnot
      convert hu using 1
      ext i
      have hi := congr_arg Fin.val (congr_fun heq i)
      simpa using hi.symm
  have hraw_iff : ∀ u : Fin (L - 1) → Fin m,
      u ∈ sftRawVertices L F' ↔ (fun i ↦ Fin.cast h (u i)) ∈ sftRawVertices L F := by
    intro u
    simp only [mem_sftRawVertices_iff, hnotF]
    constructor
    · rintro ⟨d, hd⟩
      refine ⟨Fin.cast h d, ?_⟩
      convert hd using 2
      ext ⟨i, hi⟩
      rw [sftExtendBlock_def, sftExtendBlock_def]; dsimp only
      split_ifs <;> rfl
    · rintro ⟨d, hd⟩
      refine ⟨Fin.cast h.symm d, ?_⟩
      convert hd using 2
      ext ⟨i, hi⟩
      rw [sftExtendBlock_def, sftExtendBlock_def]; dsimp only
      split_ifs <;> simp
  have hess_iff : ∀ u : Fin (L - 1) → Fin m,
      u ∈ sftEssentialVertices L F' ↔ (fun i ↦ Fin.cast h (u i)) ∈ sftEssentialVertices L F := by
    intro u
    constructor
    · rintro ⟨d, hd, hu⟩
      refine ⟨fun k ↦ Fin.cast h (d k), fun k ↦ (hnotF _).mp (hd k), fun i ↦ by simp [hu i]⟩
    · rintro ⟨d, hd, hu⟩
      refine ⟨fun k ↦ Fin.cast h.symm (d k), fun k ↦ (hnotF _).mpr ?_, fun i ↦ ?_⟩
      · convert hd k using 2; ext j; simp
      · simp [hu i]
  let e : SFTVertex L F' ≃ SFTVertex L F :=
    { toFun := fun u ↦ ⟨fun i ↦ Fin.cast h (u.1 i), (hess_iff u.1).mp u.2⟩
      invFun := fun v ↦ ⟨fun i ↦ Fin.cast h.symm (v.1 i),
        (hess_iff _).mpr (by convert v.2 using 2; ext; simp)⟩
      left_inv := fun u ↦ by ext; simp
      right_inv := fun v ↦ by ext; simp }
  have hedge : ∀ u v : SFTVertex L F',
      (u, v) ∈ sftGraphEdges L F' ↔ (e u, e v) ∈ sftGraphEdges L F := by
    intro u v
    simp only [mem_sftGraphEdges_iff, mem_sftRawEdges_iff, hraw_iff, hnotF]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr ?_ ?_
    · refine ⟨fun hov i ↦ congr_arg (Fin.cast h) (hov i), fun hov i ↦ ?_⟩
      have hi := congr_arg (Fin.cast h.symm) (hov i)
      simpa [e] using hi
    · refine forall_congr' fun hL ↦ ?_
      have hext : (fun i : Fin L ↦ Fin.cast h (sftExtendBlock u.1 (v.1 ⟨L - 2, by omega⟩) i)) =
          sftExtendBlock (e u).1 ((e v).1 ⟨L - 2, by omega⟩) := by
        ext ⟨i, hi⟩; rw [sftExtendBlock_def, sftExtendBlock_def]; dsimp only [e]; split_ifs <;> rfl
      rw [hext]
  have hmat : gdZeroOneAdjMatrix (sftGraphEdges L F') =
      Matrix.reindex e.symm e.symm (gdZeroOneAdjMatrix (sftGraphEdges L F)) := by
    ext u v
    rw [Matrix.reindex_apply, Equiv.symm_symm]
    by_cases huv : (u, v) ∈ sftGraphEdges L F'
    · have huv' : (e u, e v) ∈ sftGraphEdges L F := (hedge u v).mp huv
      simp only [gdZeroOneAdjMatrix_def, Matrix.of_apply, Matrix.submatrix_apply,
        huv, huv', ↓reduceIte]
    · have huv' : (e u, e v) ∉ sftGraphEdges L F := fun h ↦ huv ((hedge u v).mpr h)
      simp only [gdZeroOneAdjMatrix_def, Matrix.of_apply, Matrix.submatrix_apply,
        huv, huv', ↓reduceIte]
  rw [hmat, perronRoot_reindex]

/-- **Local dimension formula and strict antitonicity**: under the perturbation-stability
hypotheses at a non-integer $\beta_0 > 1$, if the SFT transition matrix has Perron root
$\lambda > 1$, then there exists $\delta > 0$ such that on $(\beta_0 - \delta, \beta_0 + \delta)$
we have $\dim_H(U_\beta) = \log \lambda / \log \beta$ and $\beta \mapsto \dim_H(U_\beta)$ is
strictly decreasing. -/
theorem exists_Ioo_dimH_betaUnivoqueSet_eq_and_strictAntiOn
    {β₀ : ℝ} (hβ₀ : 1 < β₀) (hβ₀_lo : (⌈β₀⌉₊ : ℝ) - 1 < β₀) (hβ₀_hi : β₀ < (⌈β₀⌉₊ : ℝ))
    {L : ℕ} (hL : 2 ≤ L) {F : Set (Fin L → Fin ⌈β₀⌉₊)}
    (hout : ∀ w : Fin L → Fin ⌈β₀⌉₊, w ∉ F →
      Disjoint
        (Dynamics.wordMap (Dynamics.affineSimIFS (betaRatio β₀) (betaTrans β₀))
          (List.ofFn w) '' betaInterval β₀)
        (⋃ l ∈ Finset.Icc 1 (⌈β₀⌉₊ - 1), betaSwitchRegion β₀ l))
    (hin : ∀ w : Fin L → Fin ⌈β₀⌉₊, w ∈ F →
      ∃ (η : List (Fin ⌈β₀⌉₊)) (l : ℕ), l ∈ Finset.Icc 1 (⌈β₀⌉₊ - 1) ∧
        Dynamics.wordMap (Dynamics.affineSimIFS (betaRatio β₀) (betaTrans β₀))
          (List.ofFn w) '' betaInterval β₀ ⊆
            invWordMap (betaRatio β₀) (betaTrans β₀) η ⁻¹'
              Set.Ioo ((l : ℝ) / β₀) (betaMax β₀ / β₀ + ((l : ℝ) - 1) / β₀))
    (hlam : 1 < Matrix.perronRoot (gdZeroOneAdjMatrix (sftGraphEdges L F))) :
    ∃ δ > 0,
      (∀ β ∈ Set.Ioo (β₀ - δ) (β₀ + δ),
        dimH (betaUnivoqueSet β) =
          ENNReal.ofReal
            (Real.log (Matrix.perronRoot (gdZeroOneAdjMatrix (sftGraphEdges L F))) / Real.log β)) ∧
      StrictAntiOn (fun β ↦ dimH (betaUnivoqueSet β)) (Set.Ioo (β₀ - δ) (β₀ + δ)) := by
  obtain ⟨δ, hδ, hstab⟩ :=
    exists_delta_uniqueCodingSet_eq_blockAvoidSet hβ₀ hβ₀_lo hβ₀_hi hout hin
  let lam := Matrix.perronRoot (gdZeroOneAdjMatrix (sftGraphEdges L F))
  have hdim : ∀ β ∈ Set.Ioo (β₀ - δ) (β₀ + δ),
      dimH (betaUnivoqueSet β) = ENNReal.ofReal (Real.log lam / Real.log β) := by
    intro β hβ_Ioo
    obtain ⟨hβ, hceil, hU⟩ := hstab β hβ_Ioo
    have _ : NeZero ⌈β⌉₊ := neZero_ceil_of_one_lt hβ
    let F_β : Set (Fin L → Fin ⌈β⌉₊) :=
      (fun (w : Fin L → Fin ⌈β₀⌉₊) (i : Fin L) ↦ Fin.cast hceil.symm (w i)) '' F
    have hlam_β : Matrix.perronRoot (gdZeroOneAdjMatrix (sftGraphEdges L F_β)) = lam :=
      perronRoot_sftGraphEdges_cast hceil F
    have hne_V : Nonempty (SFTVertex L F_β) := by
      by_contra hno
      have hemp : IsEmpty (SFTVertex L F_β) := not_nonempty_iff.mp hno
      let _ : NormedRing (Matrix (SFTVertex L F_β) (SFTVertex L F_β) ℂ) :=
        Matrix.linftyOpNormedRing
      let _ : NormedAlgebra ℂ (Matrix (SFTVertex L F_β) (SFTVertex L F_β) ℂ) :=
        Matrix.linftyOpNormedAlgebra
      have hmat0 : gdZeroOneAdjMatrix (sftGraphEdges L F_β) = 0 := Subsingleton.elim _ _
      rw [hmat0, Matrix.perronRoot_eq_gelfandRadius] at hlam_β
      have hmap0 :
          ((0 : Matrix (SFTVertex L F_β) (SFTVertex L F_β) ℝ).map Complex.ofReal) = 0 := by
        ext i; exact hemp.elim i
      rw [hmap0, gelfandRadius_zero] at hlam_β
      linarith
    obtain ⟨d, hd⟩ := (nonempty_sftVertex_iff F_β).mp hne_V
    have hne_U : (univoqueSet (betaRatio β) (betaTrans β)).Nonempty := by
      rw [← image_simProj_uniqueCodingSet, hU]
      exact ⟨simProj (betaRatio β) (betaTrans β) d, d, hd, rfl⟩
    rw [betaUnivoqueSet_def,
      dimH_univoqueSet_homogeneous hβ (fun _ ↦ by rw [betaRatio_apply, one_div])
        (by rw [attractorSet_betaIFS hβ, betaInterval_def]) hL hU hne_U, hlam_β]
  refine ⟨δ, hδ, hdim, fun β₁ hβ₁ β₂ hβ₂ hlt ↦ ?_⟩
  dsimp only
  rw [hdim β₁ hβ₁, hdim β₂ hβ₂]
  have hβ₁_gt1 : 1 < β₁ := (hstab β₁ hβ₁).1
  have hlog_lam : 0 < Real.log lam := Real.log_pos hlam
  have hlog_β₁ : 0 < Real.log β₁ := Real.log_pos hβ₁_gt1
  have hlog_lt : Real.log β₁ < Real.log β₂ := Real.log_lt_log (zero_lt_one.trans hβ₁_gt1) hlt
  have hdiv_lt : Real.log lam / Real.log β₂ < Real.log lam / Real.log β₁ :=
    div_lt_div_of_pos_left hlog_lam hlog_β₁ hlog_lt
  exact (ENNReal.ofReal_lt_ofReal_iff (div_pos hlog_lam hlog_β₁)).mpr hdiv_lt

end LocalStrictAntitonicity

/-! ### 3. Concrete Instantiation at $\beta_0 = 13 / 7$ and Theorem 5.8 -/

section ThirteenSeventhsConcreteWitness

private lemma map_ofReal_pow_mat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (k : ℕ) :
    (A.map Complex.ofReal) ^ k = (A ^ k).map Complex.ofReal := by
  induction k with
  | zero => ext i j; by_cases h : i = j <;> simp [h]
  | succ k ih => rw [pow_succ, pow_succ, ih]; ext i j; simp [Matrix.mul_apply]

private lemma perronRoot_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {k : ℕ} (hk : 1 ≤ k) :
    Matrix.perronRoot (A ^ k) = Matrix.perronRoot A ^ k := by
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  rw [Matrix.perronRoot_eq_gelfandRadius, Matrix.perronRoot_eq_gelfandRadius, ← map_ofReal_pow_mat]
  set x : Matrix ι ι ℂ := A.map Complex.ofReal
  have hk_pos : 0 < k := by omega
  have ht1 : Tendsto (fun n : ℕ ↦ ‖(x ^ k) ^ n‖ ^ (n : ℝ)⁻¹) atTop (𝓝 (gelfandRadius (x ^ k))) :=
    tendsto_gelfandRadius (x ^ k)
  have hmul_tend : Tendsto (fun n : ℕ ↦ n * k) atTop atTop :=
    Filter.tendsto_atTop_atTop_of_monotone (fun a b hab ↦ Nat.mul_le_mul_right k hab)
      fun b ↦ ⟨b, Nat.le_mul_of_pos_right b hk_pos⟩
  have ht2 : Tendsto (fun n : ℕ ↦ (‖x ^ (n * k)‖ ^ ((n * k : ℕ) : ℝ)⁻¹) ^ (k : ℝ))
      atTop (𝓝 ((gelfandRadius x) ^ (k : ℝ))) :=
    ((tendsto_gelfandRadius x).comp hmul_tend).rpow_const (Or.inr (Nat.cast_nonneg k))
  have hev : ∀ᶠ n : ℕ in atTop,
      ‖(x ^ k) ^ n‖ ^ (n : ℝ)⁻¹ = (‖x ^ (n * k)‖ ^ ((n * k : ℕ) : ℝ)⁻¹) ^ (k : ℝ) := by
    filter_upwards [eventually_ne_atTop 0] with n _
    rw [← pow_mul, mul_comm k n, ← Real.rpow_mul (norm_nonneg _), Nat.cast_mul, mul_inv,
      mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hk_pos.ne'), mul_one]
  have heq := tendsto_nhds_unique (ht1.congr' hev) ht2
  rwa [Real.rpow_natCast] at heq

private def IsFiniteWalk {V : Type*} (E : Set (V × V)) (M : ℕ) (u v : V)
    (p : Fin (M + 1) → V) : Prop :=
  p 0 = u ∧ p ⟨M, Nat.lt_succ_self M⟩ = v ∧ ∀ i : Fin M, (p i.castSucc, p i.succ) ∈ E

private lemma gdZeroOneAdjMatrix_nonneg {V : Type*} (E : Set (V × V)) (a b : V) :
    0 ≤ gdZeroOneAdjMatrix E a b := by
  classical
  by_cases h : (a, b) ∈ E <;> simp [gdZeroOneAdjMatrix_def, h]

private lemma one_le_pow_gdZeroOneAdjMatrix_of_walk {V : Type*} [Fintype V] [DecidableEq V]
    (E : Set (V × V)) :
    ∀ {M : ℕ} {u v : V} {p : Fin (M + 1) → V},
      IsFiniteWalk E M u v p → 1 ≤ ((gdZeroOneAdjMatrix E) ^ M) u v
  | 0, u, v, p, ⟨hp0, hpM, _⟩ => by
    have huv : u = v := hp0.symm.trans hpM; subst huv; simp
  | M + 1, u, v, p, ⟨hp0, hpM, hstep⟩ => by
    classical
    let w : V := p ⟨M, by omega⟩
    have hind := one_le_pow_gdZeroOneAdjMatrix_of_walk E (u := u) (v := w)
      (p := fun i : Fin (M + 1) ↦ p i.castSucc) ⟨hp0, rfl, fun i ↦ hstep i.castSucc⟩
    have hedge : (w, v) ∈ E := by simpa [w, hpM] using hstep ⟨M, Nat.lt_succ_self M⟩
    have hAw : gdZeroOneAdjMatrix E w v = 1 := by simp [gdZeroOneAdjMatrix_def, hedge]
    rw [pow_succ, Matrix.mul_apply]
    have hterm : (1 : ℝ) ≤ ((gdZeroOneAdjMatrix E) ^ M) u w * gdZeroOneAdjMatrix E w v := by
      rw [hAw, mul_one]; exact hind
    exact hterm.trans (Finset.single_le_sum (fun x _ ↦
      mul_nonneg (Matrix.pow_apply_nonneg (gdZeroOneAdjMatrix_nonneg E) M u x)
        (gdZeroOneAdjMatrix_nonneg E x v)) (Finset.mem_univ w))

private lemma two_le_pow_gdZeroOneAdjMatrix_of_two_walks {V : Type*} [Fintype V] [DecidableEq V]
    (E : Set (V × V)) :
    ∀ {M : ℕ} {u v : V} {p₁ p₂ : Fin (M + 1) → V},
      IsFiniteWalk E M u v p₁ → IsFiniteWalk E M u v p₂ → p₁ ≠ p₂ →
        2 ≤ ((gdZeroOneAdjMatrix E) ^ M) u v
  | 0, u, v, p₁, p₂, ⟨h10, _, _⟩, ⟨h20, _, _⟩, hne => by
    exfalso; apply hne; ext ⟨i, hi⟩
    have hi0 : i = 0 := by omega
    subst hi0; exact h10.trans h20.symm
  | M + 1, u, v, p₁, p₂, ⟨h10, h1M, hs1⟩, ⟨h20, h2M, hs2⟩, hne => by
    classical
    let w₁ : V := p₁ ⟨M, by omega⟩
    let w₂ : V := p₂ ⟨M, by omega⟩
    have hinit₁ : IsFiniteWalk E M u w₁ (fun i : Fin (M + 1) ↦ p₁ i.castSucc) :=
      ⟨h10, rfl, fun i ↦ hs1 i.castSucc⟩
    have hinit₂ : IsFiniteWalk E M u w₂ (fun i : Fin (M + 1) ↦ p₂ i.castSucc) :=
      ⟨h20, rfl, fun i ↦ hs2 i.castSucc⟩
    have hAw₁ : gdZeroOneAdjMatrix E w₁ v = 1 := by
      have : (w₁, v) ∈ E := by simpa [w₁, h1M] using hs1 ⟨M, Nat.lt_succ_self M⟩
      simp [gdZeroOneAdjMatrix_def, this]
    have hAw₂ : gdZeroOneAdjMatrix E w₂ v = 1 := by
      have : (w₂, v) ∈ E := by simpa [w₂, h2M] using hs2 ⟨M, Nat.lt_succ_self M⟩
      simp [gdZeroOneAdjMatrix_def, this]
    rw [pow_succ, Matrix.mul_apply]
    by_cases hw : w₁ = w₂
    · have hinit_ne : (fun i : Fin (M + 1) ↦ p₁ i.castSucc) ≠
          (fun i : Fin (M + 1) ↦ p₂ i.castSucc) := by
        intro heq; apply hne; ext ⟨i, hi⟩
        by_cases hilt : i < M + 1
        · exact congr_fun heq ⟨i, hilt⟩
        · have hi_eq : i = M + 1 := by omega
          subst hi_eq; exact h1M.trans h2M.symm
      have hind := two_le_pow_gdZeroOneAdjMatrix_of_two_walks E hinit₁ (hw ▸ hinit₂) hinit_ne
      have hterm : (2 : ℝ) ≤ ((gdZeroOneAdjMatrix E) ^ M) u w₁ * gdZeroOneAdjMatrix E w₁ v := by
        rw [hAw₁, mul_one]; exact hind
      exact hterm.trans (Finset.single_le_sum (fun x _ ↦
        mul_nonneg (Matrix.pow_apply_nonneg (gdZeroOneAdjMatrix_nonneg E) M u x)
          (gdZeroOneAdjMatrix_nonneg E x v)) (Finset.mem_univ w₁))
    · have h1 := one_le_pow_gdZeroOneAdjMatrix_of_walk E hinit₁
      have h2 := one_le_pow_gdZeroOneAdjMatrix_of_walk E hinit₂
      have hsum2 : ((gdZeroOneAdjMatrix E) ^ M) u w₁ * gdZeroOneAdjMatrix E w₁ v +
          ((gdZeroOneAdjMatrix E) ^ M) u w₂ * gdZeroOneAdjMatrix E w₂ v ≤
          ∑ x : V, ((gdZeroOneAdjMatrix E) ^ M) u x * gdZeroOneAdjMatrix E x v :=
        Finset.add_le_sum (fun x _ ↦
          mul_nonneg (Matrix.pow_apply_nonneg (gdZeroOneAdjMatrix_nonneg E) M u x)
            (gdZeroOneAdjMatrix_nonneg E x v))
          (Finset.mem_univ w₁) (Finset.mem_univ w₂) hw
      rw [hAw₁, hAw₂, mul_one, mul_one] at hsum2
      linarith

private lemma one_lt_perronRoot_of_two_closed_walks {V : Type*} [Fintype V]
    (E : Set (V × V)) {M : ℕ} (hM : 1 ≤ M) {u₀ : V} {p₁ p₂ : Fin (M + 1) → V}
    (hw₁ : IsFiniteWalk E M u₀ u₀ p₁) (hw₂ : IsFiniteWalk E M u₀ u₀ p₂) (hne : p₁ ≠ p₂) :
    1 < Matrix.perronRoot (gdZeroOneAdjMatrix E) := by
  classical
  let A := gdZeroOneAdjMatrix E
  have hA_nn : ∀ a b : V, 0 ≤ A a b := gdZeroOneAdjMatrix_nonneg E
  have h2 : 2 ≤ (A ^ M) u₀ u₀ := two_le_pow_gdZeroOneAdjMatrix_of_two_walks E hw₁ hw₂ hne
  let J : Set V := {u₀}
  have hsub_le : Matrix.perronRoot (Matrix.submatrixClass (A ^ M) J) ≤
      Matrix.perronRoot (A ^ M) :=
    Matrix.perronRoot_submatrixClass_le (Matrix.pow_apply_nonneg hA_nn M) J
  have h2_le_sub : (2 : ℝ) ≤ Matrix.perronRoot (Matrix.submatrixClass (A ^ M) J) := by
    refine Matrix.le_perronRoot_of_le_rowSum
      (A := Matrix.submatrixClass (A ^ M) J) (fun a b ↦ Matrix.pow_apply_nonneg hA_nn M a.1 b.1)
      (by norm_num) fun a ↦ ?_
    have ha : a.1 = u₀ := a.2
    have hmem : (⟨u₀, rfl⟩ : J) ∈ Finset.univ := Finset.mem_univ _
    have hle := Finset.single_le_sum
      (f := fun b : J ↦ Matrix.submatrixClass (A ^ M) J a b)
      (a := (⟨u₀, rfl⟩ : J))
      (fun b _ ↦ Matrix.pow_apply_nonneg hA_nn M a.1 b.1) hmem
    have heq_entry : Matrix.submatrixClass (A ^ M) J a ⟨u₀, rfl⟩ = (A ^ M) u₀ u₀ := by
      rw [Matrix.submatrixClass_apply, ha]
    rw [heq_entry] at hle
    exact h2.trans hle
  rw [perronRoot_pow A hM] at hsub_le
  have hpow2 : (2 : ℝ) ≤ Matrix.perronRoot A ^ M := h2_le_sub.trans hsub_le
  by_contra! hle1
  have hpow_le1 : Matrix.perronRoot A ^ M ≤ 1 :=
    pow_le_one₀ (Matrix.perronRoot_nonneg A) hle1
  linarith

/-- Explicit rational endpoint escape at $\beta_0 = 13 / 7$:
$T_{0, 1, 1}(7 / 13) = 29 / 49 \in (7 / 13, 49 / 78)$ and
$T_{1, 0, 0}(49 / 78) = 169 / 294 \in (7 / 13, 49 / 78)$. -/
theorem invWordMap_betaIFS_thirteen_sevenths_endpoints :
    let β₀ : ℝ := 13 / 7
    have hceil : ⌈β₀⌉₊ = 2 := by
      refine (Nat.ceil_eq_iff (by decide)).mpr ⟨by norm_num [β₀], by norm_num [β₀]⟩
    let d0 : Fin ⌈β₀⌉₊ := ⟨0, by omega⟩
    let d1 : Fin ⌈β₀⌉₊ := ⟨1, by omega⟩
    invWordMap (betaRatio β₀) (betaTrans β₀) [d0, d1, d1] (7 / 13) = 29 / 49 ∧
    (29 / 49 : ℝ) ∈ Set.Ioo (7 / 13) (49 / 78) ∧
    invWordMap (betaRatio β₀) (betaTrans β₀) [d1, d0, d0] (49 / 78) = 169 / 294 ∧
    (169 / 294 : ℝ) ∈ Set.Ioo (7 / 13) (49 / 78) := by
  intro β₀ hceil d0 d1
  have hβ₀ : β₀ ≠ 0 := by norm_num [β₀]
  refine ⟨?_, ⟨by norm_num, by norm_num⟩, ?_, ⟨by norm_num, by norm_num⟩⟩
  · simp only [invWordMap_cons, invWordMap_nil, invBranch_betaIFS_apply hβ₀, d0, d1, β₀]
    norm_num
  · simp only [invWordMap_cons, invWordMap_nil, invBranch_betaIFS_apply hβ₀, d0, d1, β₀]
    norm_num

private def NoTripleEqual (ω : ℕ → Fin 2) : Prop :=
  ∀ k : ℕ, ¬ (ω k = ω (k + 1) ∧ ω (k + 1) = ω (k + 2))

private lemma ceil_thirteen_sevenths : ⌈(13 / 7 : ℝ)⌉₊ = 2 :=
  (Nat.ceil_eq_iff (by decide)).mpr ⟨by norm_num, by norm_num⟩

private lemma simProj_thirteen_sevenths_le_of_noTripleEqual {ω : ℕ → Fin 2}
    (hno : NoTripleEqual ω) :
    simProj (betaRatio (13 / 7)) (betaTrans (13 / 7))
      (fun n ↦ Fin.cast ceil_thirteen_sevenths.symm (ω n)) ≤ 910 / 927 := by
  have hβ : (1 : ℝ) < 13 / 7 := by norm_num
  let ω' : ℕ → Fin ⌈(13 / 7 : ℝ)⌉₊ := fun n ↦ Fin.cast ceil_thirteen_sevenths.symm (ω n)
  rw [simProj_betaIFS_eq_tsum hβ ω']
  let f : ℕ → ℝ := fun n ↦ (ω n : ℝ) / (13 / 7 : ℝ) ^ (n + 1)
  have hf_eq : (fun n : ℕ ↦ (ω' n : ℝ) / (13 / 7 : ℝ) ^ (n + 1)) = f := by
    ext n; simp [ω', f]
  rw [hf_eq]
  have hf_sum : Summable f := by
    rw [← hf_eq]; exact summable_betaIFS_series hβ ω'
  let g : ℕ → ℝ := fun k ↦ f (3 * k) + f (3 * k + 1) + f (3 * k + 2)
  have hg_sum : Summable g := by
    have h0 := hf_sum.comp_injective (fun a b (h : 3 * a = 3 * b) ↦ by omega)
    have h1 := hf_sum.comp_injective (fun a b (h : 3 * a + 1 = 3 * b + 1) ↦ by omega)
    have h2 := hf_sum.comp_injective (fun a b (h : 3 * a + 2 = 3 * b + 2) ↦ by omega)
    exact (h0.add h1).add h2
  have hpart : ∀ K : ℕ, ∑ k ∈ Finset.range K, g k = ∑ n ∈ Finset.range (3 * K), f n := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih, show 3 * (K + 1) = (3 * K + 2) + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      dsimp only [g]; ring
  have htsum_eq : ∑' n : ℕ, f n = ∑' k : ℕ, g k := by
    have ht1 : Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K, g k) atTop (𝓝 (∑' k : ℕ, g k)) :=
      hg_sum.hasSum.tendsto_sum_nat
    have ht3 : Tendsto (fun K : ℕ ↦ 3 * K) atTop atTop :=
      Filter.tendsto_atTop_atTop_of_monotone (fun a b hab ↦ by omega) fun b ↦ ⟨b, by omega⟩
    have ht2 : Tendsto (fun K : ℕ ↦ ∑ n ∈ Finset.range (3 * K), f n) atTop (𝓝 (∑' n : ℕ, f n)) :=
      hf_sum.hasSum.tendsto_sum_nat.comp ht3
    simp_rw [hpart] at ht1
    exact tendsto_nhds_unique ht2 ht1
  let bound : ℕ → ℝ := fun k ↦ (140 / 169 : ℝ) * ((343 / 2197 : ℝ) ^ k)
  have hb_sum : Summable bound :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hg_le : ∀ k : ℕ, g k ≤ bound k := by
    intro k
    have hk := hno (3 * k)
    have hpow_eq : (13 / 7 : ℝ) ^ (3 * k + 1) = (13 / 7 : ℝ) * ((2197 / 343 : ℝ) ^ k) := by
      rw [pow_add, pow_mul]; norm_num; ring
    have hpow_eq2 : (13 / 7 : ℝ) ^ (3 * k + 2) = (169 / 49 : ℝ) * ((2197 / 343 : ℝ) ^ k) := by
      rw [pow_add, pow_mul]; norm_num; ring
    have hpow_eq3 : (13 / 7 : ℝ) ^ (3 * k + 3) = (2197 / 343 : ℝ) * ((2197 / 343 : ℝ) ^ k) := by
      rw [pow_add, pow_mul]; norm_num; ring
    dsimp only [g, f, bound]
    rw [show 3 * k + 1 + 1 = 3 * k + 2 by omega, show 3 * k + 2 + 1 = 3 * k + 3 by omega,
      hpow_eq, hpow_eq2, hpow_eq3]
    have hval0 : (ω (3 * k) : ℕ) = 0 ∨ (ω (3 * k) : ℕ) = 1 := by omega
    have hval1 : (ω (3 * k + 1) : ℕ) = 0 ∨ (ω (3 * k + 1) : ℕ) = 1 := by omega
    have hval2 : (ω (3 * k + 2) : ℕ) = 0 ∨ (ω (3 * k + 2) : ℕ) = 1 := by omega
    have hnn : 0 ≤ (343 / 2197 : ℝ) ^ k := by positivity
    rcases hval0 with h0 | h0 <;> rcases hval1 with h1 | h1 <;> rcases hval2 with h2 | h2
    case inr.inr.inr => exfalso; apply hk; constructor <;> ext <;> omega
    all_goals
      simp only [h0, h1, h2, Nat.cast_zero, Nat.cast_one, div_eq_mul_inv]
      ring_nf; nlinarith
  have hb_val : ∑' k : ℕ, bound k = 910 / 927 := by
    dsimp only [bound]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  rw [htsum_eq]
  exact (hg_sum.tsum_le_tsum hg_le hb_sum).trans_eq hb_val

private lemma simProj_thirteen_sevenths_ge_of_noTripleEqual {ω : ℕ → Fin 2}
    (hno : NoTripleEqual ω) :
    343 / 1854 ≤ simProj (betaRatio (13 / 7)) (betaTrans (13 / 7))
      (fun n ↦ Fin.cast ceil_thirteen_sevenths.symm (ω n)) := by
  have hβ : (1 : ℝ) < 13 / 7 := by norm_num
  have hno_comp : NoTripleEqual (fun n ↦ betaCompDigit (ω n)) := by
    intro k ⟨h1, h2⟩
    apply hno k
    exact ⟨by simpa using congr_arg betaCompDigit h1, by simpa using congr_arg betaCompDigit h2⟩
  have hcomp_eq : (fun n ↦ Fin.cast ceil_thirteen_sevenths.symm (betaCompDigit (ω n))) =
      fun n ↦ betaCompDigit (Fin.cast ceil_thirteen_sevenths.symm (ω n)) := by
    ext n; simp [coe_betaCompDigit, ceil_thirteen_sevenths]
  have hle := simProj_thirteen_sevenths_le_of_noTripleEqual hno_comp
  rw [hcomp_eq, simProj_comp_betaCompDigit hβ] at hle
  have hd : betaMax (13 / 7) = 7 / 6 := by
    rw [betaMax_def, ceil_thirteen_sevenths]; norm_num
  linarith

private lemma mem_blockAvoidSet_thirteen_sevenths_of_noTripleEqual
    {L : ℕ} {F : Set (Fin L → Fin ⌈(13 / 7 : ℝ)⌉₊)}
    (hU : uniqueCodingSet (betaRatio (13 / 7)) (betaTrans (13 / 7)) = blockAvoidSet L F)
    {ω : ℕ → Fin 2} (hno : NoTripleEqual ω) :
    (fun n ↦ Fin.cast ceil_thirteen_sevenths.symm (ω n)) ∈ blockAvoidSet L F := by
  have hβ : (1 : ℝ) < 13 / 7 := by norm_num
  have _ : NeZero ⌈(13 / 7 : ℝ)⌉₊ := neZero_ceil_of_one_lt hβ
  have hnot_sw : ∀ τ : ℕ → Fin 2, NoTripleEqual τ →
      simProj (betaRatio (13 / 7)) (betaTrans (13 / 7))
        (fun n ↦ Fin.cast ceil_thirteen_sevenths.symm (τ n)) ∉
          switchLocus (betaRatio (13 / 7)) (betaTrans (13 / 7)) := by
    intro τ hτ hmem
    rw [switchLocus_betaIFS_eq_biUnion hβ] at hmem
    obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.mp hmem
    have hl1 : l = 1 := by
      rw [ceil_thirteen_sevenths, Finset.mem_Icc] at hl; omega
    subst hl1
    rw [betaSwitchRegion_def, betaMax_def] at hxl
    have hc : (⌈(13 / 7 : ℝ)⌉₊ : ℝ) = 2 := by exact_mod_cast ceil_thirteen_sevenths
    rw [hc] at hxl
    have hprep : (fun n ↦ Fin.cast ceil_thirteen_sevenths.symm (τ n)) =
        Dynamics.seqPrepend (Fin.cast ceil_thirteen_sevenths.symm (τ 0))
          (fun n ↦ Fin.cast ceil_thirteen_sevenths.symm (Dynamics.seqShift τ n)) := by
      ext n; cases n <;> rfl
    rw [hprep, simProj_seqPrepend (betaRatio_pos hβ) (betaRatio_lt_one hβ),
      simMap_betaIFS_apply] at hxl
    have hτ_shift : NoTripleEqual (Dynamics.seqShift τ) := fun k ↦ hτ (k + 1)
    have hle := simProj_thirteen_sevenths_le_of_noTripleEqual hτ_shift
    have hge := simProj_thirteen_sevenths_ge_of_noTripleEqual hτ_shift
    have h0_cases : τ 0 = 0 ∨ τ 0 = 1 := by
      have hv : (τ 0).1 = 0 ∨ (τ 0).1 = 1 := by omega
      rcases hv with hv | hv
      · exact Or.inl (Fin.ext hv)
      · exact Or.inr (Fin.ext hv)
    rcases h0_cases with h0 | h0
    · simp only [h0, Fin.val_cast, Fin.val_zero, Nat.cast_zero, add_zero] at hxl
      linarith [hxl.1]
    · simp only [h0, Fin.val_cast, Fin.val_one, Nat.cast_one] at hxl
      linarith [hxl.2]
  rw [← hU, mem_uniqueCodingSet_iff]
  intro τ' hproj
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let ω' : ℕ → Fin ⌈(13 / 7 : ℝ)⌉₊ := fun k ↦ Fin.cast ceil_thirteen_sevenths.symm (ω k)
    have hres_eq : ∀ (m : ℕ) (σ₁ σ₂ : ℕ → Fin ⌈(13 / 7 : ℝ)⌉₊),
        (∀ j < m, (σ₁ j).1 = (σ₂ j).1) →
        Dynamics.seqRestrict σ₁ m = Dynamics.seqRestrict σ₂ m := by
      intro m
      induction m with
      | zero => intro _ _ _; rfl
      | succ m ih0 =>
        intro σ₁ σ₂ hagree
        rw [Dynamics.seqRestrict_succ, Dynamics.seqRestrict_succ]
        exact congrArg₂ List.cons (Fin.ext (hagree 0 (Nat.zero_lt_succ m)))
          (ih0 _ _ fun j hj ↦ hagree (j + 1) (Nat.succ_lt_succ hj))
    have hshift_proj : simProj (betaRatio (13 / 7)) (betaTrans (13 / 7))
        (Dynamics.seqShift^[n] τ') =
        simProj (betaRatio (13 / 7)) (betaTrans (13 / 7)) (Dynamics.seqShift^[n] ω') := by
      rw [← invWordMap_seqRestrict_eq_simProj_seqShift (betaRatio_pos hβ) (betaRatio_lt_one hβ),
        ← invWordMap_seqRestrict_eq_simProj_seqShift (betaRatio_pos hβ) (betaRatio_lt_one hβ),
        hres_eq n τ' ω' ih, hproj]
    by_contra hne
    have hmem_tau : simProj (betaRatio (13 / 7)) (betaTrans (13 / 7))
        (Dynamics.seqShift^[n] τ') ∈
        firstLevelSet (betaRatio (13 / 7)) (betaTrans (13 / 7)) (τ' n) := by
      refine ⟨simProj (betaRatio (13 / 7)) (betaTrans (13 / 7))
        (Dynamics.seqShift (Dynamics.seqShift^[n] τ')), simProj_mem_attractorSet _ _ _, ?_⟩
      rw [← simProj_seqPrepend (betaRatio_pos hβ) (betaRatio_lt_one hβ)]
      congr 1; ext k; cases k <;> simp [Dynamics.seqShift_iterate, Nat.add_comm]
    have hmem_om : simProj (betaRatio (13 / 7)) (betaTrans (13 / 7))
        (Dynamics.seqShift^[n] ω') ∈
        firstLevelSet (betaRatio (13 / 7)) (betaTrans (13 / 7)) (ω' n) := by
      refine ⟨simProj (betaRatio (13 / 7)) (betaTrans (13 / 7))
        (Dynamics.seqShift (Dynamics.seqShift^[n] ω')), simProj_mem_attractorSet _ _ _, ?_⟩
      rw [← simProj_seqPrepend (betaRatio_pos hβ) (betaRatio_lt_one hβ)]
      congr 1; ext k; cases k <;> simp [Dynamics.seqShift_iterate, Nat.add_comm]
    have hsw : simProj (betaRatio (13 / 7)) (betaTrans (13 / 7)) (Dynamics.seqShift^[n] ω') ∈
        switchLocus (betaRatio (13 / 7)) (betaTrans (13 / 7)) :=
      mem_switchLocus_iff.mpr
        ⟨τ' n, ω' n, fun h ↦ hne (congrArg Fin.val h), hshift_proj ▸ hmem_tau, hmem_om⟩
    have hshift_om : Dynamics.seqShift^[n] ω' =
        fun k ↦ Fin.cast ceil_thirteen_sevenths.symm (Dynamics.seqShift^[n] ω k) := by
      ext k; simp [ω', Dynamics.seqShift_iterate]
    rw [hshift_om] at hsw
    refine hnot_sw (Dynamics.seqShift^[n] ω) (fun k ↦ ?_) hsw
    simp only [Dynamics.seqShift_iterate]
    have hk := hno (n + k)
    rwa [show k + n = n + k by omega,
      show k + 1 + n = n + k + 1 by omega, show k + 2 + n = n + k + 2 by omega]

private def pairDigit (n : ℕ) : Fin 2 := if n % 2 = 0 then 0 else 1

private def quadDigit (n : ℕ) : Fin 2 := if n % 4 < 2 then 0 else 1

private lemma noTripleEqual_pairDigit_mod {M : ℕ} (h2 : 2 ∣ M) :
    NoTripleEqual (fun n ↦ pairDigit (n % M)) := by
  intro k ⟨h1, _⟩
  obtain ⟨q, rfl⟩ := h2
  have hmod1 : (k + 1) % (2 * q) % 2 = (k + 1) % 2 := Nat.mod_mod_of_dvd _ (dvd_mul_right 2 q)
  have hmod0 : k % (2 * q) % 2 = k % 2 := Nat.mod_mod_of_dvd _ (dvd_mul_right 2 q)
  have hval := congrArg Fin.val h1
  dsimp only [pairDigit] at hval
  rw [hmod0, hmod1] at hval
  split_ifs at hval <;> omega

private lemma noTripleEqual_hybrid_mod {L : ℕ} (hL : 2 ≤ L) :
    NoTripleEqual (fun n ↦
      if n % (24 * L) < 12 * L then pairDigit (n % (24 * L))
      else quadDigit (n % (24 * L) - 12 * L)) := by
  intro k ⟨h1, h2⟩
  have hM_pos : 0 < 24 * L := by omega
  set r := k % (24 * L)
  have hr_lt : r < 24 * L := Nat.mod_lt k hM_pos
  have hr1 : (k + 1) % (24 * L) = (r + 1) % (24 * L) := by
    rw [Nat.add_mod]; simp [r, Nat.mod_eq_of_lt (by omega : 1 < 24 * L)]
  have hr2 : (k + 2) % (24 * L) = (r + 2) % (24 * L) := by
    rw [Nat.add_mod]; simp [r, Nat.mod_eq_of_lt (by omega : 2 < 24 * L)]
  have hv1 := congrArg Fin.val h1
  have hv2 := congrArg Fin.val h2
  dsimp only [pairDigit, quadDigit] at hv1 hv2
  simp only [hr1] at hv1 hv2
  simp only [hr2] at hv2
  by_cases h_seam : r + 2 < 12 * L
  · rw [Nat.mod_eq_of_lt (by omega : r + 1 < 24 * L)] at hv1
    simp only [show r + 1 < 12 * L by omega, ↓reduceIte] at hv1
    split_ifs at hv1 <;> omega
  · by_cases h_end1 : r = 24 * L - 2
    · have h24 : r + 2 = 24 * L := by omega
      have hmod_r1 : (r + 1) % (24 * L) = r + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hmod_r1] at hv1 hv2
      simp only [h24, Nat.mod_self] at hv2
      simp only [show ¬ (r + 1 < 12 * L) by omega,
        show (0 : ℕ) < 12 * L by omega, ↓reduceIte] at hv2
      have hm2 : (r + 1 - 12 * L) % 4 = 3 := by
        rw [show r + 1 - 12 * L = 4 * (3 * L - 1) + 3 by omega]; omega
      simp only [hm2, show ¬ ((3 : ℕ) < 2) by decide, ↓reduceIte] at hv2; omega
    · by_cases h_end2 : r = 24 * L - 1
      · have h24_1 : r + 1 = 24 * L := by omega
        have h24_2 : r + 2 = 24 * L + 1 := by omega
        rw [h24_1, Nat.mod_self] at hv1 hv2
        rw [h24_2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : 1 < 24 * L)] at hv2
        simp only [show (0 : ℕ) < 12 * L by omega, show (1 : ℕ) < 12 * L by omega,
          show 0 % 2 = 0 by decide, show ¬ (1 % 2 = 0) by decide, ↓reduceIte] at hv2; omega
      · rw [Nat.mod_eq_of_lt (by omega : r + 1 < 24 * L)] at hv1 hv2
        rw [Nat.mod_eq_of_lt (by omega : r + 2 < 24 * L)] at hv2
        split_ifs at hv1 hv2 <;> omega

/-- **Theorem 5.8**: there exists a nondegenerate open interval $(a, b)$ on
which $\beta \mapsto \dim_H(U_\beta)$ is strictly decreasing. -/
theorem exists_Ioo_strictAntiOn_dimH_betaUnivoqueSet :
    ∃ a b : ℝ, a < b ∧ StrictAntiOn (fun β ↦ dimH (betaUnivoqueSet β)) (Set.Ioo a b) := by
  have hc := ceil_thirteen_sevenths
  have hcr : (⌈(13 / 7 : ℝ)⌉₊ : ℝ) = 2 := by exact_mod_cast hc
  have hβ₀ : (1 : ℝ) < 13 / 7 := by norm_num
  have hβ₀_lo : (⌈(13 / 7 : ℝ)⌉₊ : ℝ) - 1 < 13 / 7 := by rw [hcr]; norm_num
  have hβ₀_hi : (13 / 7 : ℝ) < (⌈(13 / 7 : ℝ)⌉₊ : ℝ) := by rw [hcr]; norm_num
  have hleft_pt : (1 : ℝ) / (13 / 7) = 7 / 13 := by norm_num
  have hright_pt : ((2 : ℝ) - 1) / (13 / 7 - 1) / (13 / 7) = 49 / 78 := by norm_num
  have hend := invWordMap_betaIFS_thirteen_sevenths_endpoints
  dsimp only at hend
  obtain ⟨L, F, hL, hout, hin⟩ := exists_blockAvoidSet_beta_of_switch_endpoints hβ₀ hβ₀_lo hβ₀_hi
    (fun l hl ↦ by
      have hl1 : l = 1 := by rw [hc, Finset.mem_Icc] at hl; omega
      subst hl1
      refine ⟨[⟨0, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩], mem_iUnion₂.mpr ⟨1, hl, ?_⟩⟩
      rw [Nat.cast_one, sub_self (1 : ℝ), zero_div, add_zero, betaMax_def, hcr,
        hleft_pt, hright_pt, hend.1]
      exact hend.2.1)
    (fun l hl ↦ by
      have hl1 : l = 1 := by rw [hc, Finset.mem_Icc] at hl; omega
      subst hl1
      refine ⟨[⟨1, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩], mem_iUnion₂.mpr ⟨1, hl, ?_⟩⟩
      rw [Nat.cast_one, sub_self (1 : ℝ), zero_div, add_zero, betaMax_def, hcr,
        hleft_pt, hright_pt, hend.2.2.1]
      exact hend.2.2.2)
  obtain ⟨δ₀, hδ₀, hstab₀⟩ :=
    exists_delta_uniqueCodingSet_eq_blockAvoidSet hβ₀ hβ₀_lo hβ₀_hi hout hin
  obtain ⟨_, _, hU₀⟩ := hstab₀ (13 / 7) ⟨by linarith, by linarith⟩
  have hU : uniqueCodingSet (betaRatio (13 / 7)) (betaTrans (13 / 7)) = blockAvoidSet L F := by
    rw [hU₀]; congr 1; ext w; simp
  let M := 24 * L
  let ω₁ : ℕ → Fin 2 := fun n ↦ pairDigit (n % M)
  let ω₂ : ℕ → Fin 2 := fun n ↦
    if n % M < 12 * L then pairDigit (n % M) else quadDigit (n % M - 12 * L)
  let ω₁' : ℕ → Fin ⌈(13 / 7 : ℝ)⌉₊ := fun n ↦ Fin.cast hc.symm (ω₁ n)
  let ω₂' : ℕ → Fin ⌈(13 / 7 : ℝ)⌉₊ := fun n ↦ Fin.cast hc.symm (ω₂ n)
  have hω₁_avoid : ω₁' ∈ blockAvoidSet L F :=
    mem_blockAvoidSet_thirteen_sevenths_of_noTripleEqual hU
      (noTripleEqual_pairDigit_mod ⟨12 * L, by omega⟩)
  have hω₂_avoid : ω₂' ∈ blockAvoidSet L F :=
    mem_blockAvoidSet_thirteen_sevenths_of_noTripleEqual hU (noTripleEqual_hybrid_mod hL)
  have mkWalk : ∀ {ω' : ℕ → Fin ⌈(13 / 7 : ℝ)⌉₊}, ω' ∈ blockAvoidSet L F →
      (∀ n : ℕ, ω' (M + n) = ω' n) →
      ∃ p : Fin (M + 1) → SFTVertex L F,
        (∀ t : Fin (M + 1), (p t).1 = fun i : Fin (L - 1) ↦ ω' (t.1 + i.1)) ∧
        IsFiniteWalk (sftGraphEdges L F) M (p 0) (p 0) p := by
    intro ω' hω'_av hper
    let p : Fin (M + 1) → SFTVertex L F := fun t ↦
      ⟨fun i : Fin (L - 1) ↦ ω' (t.1 + i.1),
        ⟨Dynamics.seqShift^[t.1] ω', (mapsTo_seqShift_blockAvoidSet F).iterate t.1 hω'_av,
          fun i ↦ by simp [Dynamics.seqShift_iterate, Nat.add_comm]⟩⟩
    refine ⟨p, fun _ ↦ rfl, rfl, ?_, fun t ↦ ?_⟩
    · ext i; simpa [p] using congrArg Fin.val (hper i.1)
    · rw [mem_sftGraphEdges_iff_of_two_le hL]
      refine ⟨fun i ↦ ?_, ?_⟩
      · dsimp only [p]; simp only [Fin.val_castSucc, Fin.val_succ]; congr 1; omega
      · have hblk : sftExtendBlock (p t.castSucc).1 ((p t.succ).1 ⟨L - 2, by omega⟩) =
            fun i : Fin L ↦ ω' (t.1 + i.1) := by
          ext ⟨i, hi⟩; rw [sftExtendBlock_def]
          dsimp only [p]; simp only [Fin.val_castSucc, Fin.val_succ]
          split_ifs with hlt
          · rfl
          · have heq : i = L - 1 := by omega
            subst heq; exact congrArg (fun m ↦ (ω' m : ℕ)) (by omega)
        rw [hblk]; exact hω'_av t.1
  obtain ⟨p₁, hp₁_eq, hw₁⟩ :=
    mkWalk hω₁_avoid fun n ↦ by simp [ω₁', ω₁, M, Nat.add_mod_left]
  obtain ⟨p₂, hp₂_eq, hw₂_raw⟩ :=
    mkWalk hω₂_avoid fun n ↦ by simp [ω₂', ω₂, M, Nat.add_mod_left]
  have hp0 : p₁ 0 = p₂ 0 := by
    ext i; rw [hp₁_eq, hp₂_eq]
    have hi_lt : i.1 < 12 * L := by have := i.2; omega
    have hmod : i.1 % M = i.1 := Nat.mod_eq_of_lt (by have := i.2; omega)
    simp [ω₁', ω₂', ω₁, ω₂, hmod, hi_lt]
  have hw₂ : IsFiniteWalk (sftGraphEdges L F) M (p₁ 0) (p₁ 0) p₂ := by rwa [hp0]
  have hp_ne : p₁ ≠ p₂ := by
    intro heq
    have hidx := congrArg (fun p : Fin (M + 1) → SFTVertex L F ↦
      ((p ⟨12 * L + 1, by omega⟩).1 ⟨0, by omega⟩ : ℕ)) heq
    rw [hp₁_eq, hp₂_eq] at hidx
    dsimp only [ω₁', ω₂', ω₁, ω₂] at hidx
    have hmod : (12 * L + 1 + 0) % M = 12 * L + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod] at hidx
    have hnot_lt : ¬ (12 * L + 1 < 12 * L) := by omega
    simp only [hnot_lt, ↓reduceIte, Fin.val_cast, pairDigit, quadDigit,
      show 12 * L + 1 - 12 * L = 1 by omega] at hidx
    have hm1 : (12 * L + 1) % 2 = 1 := by omega
    simp only [hm1, show ¬ ((1 : ℕ) = 0) by omega, ↓reduceIte,
      show (1 : ℕ) % 4 < 2 by omega] at hidx
    norm_num at hidx
  have hlam : 1 < Matrix.perronRoot (gdZeroOneAdjMatrix (sftGraphEdges L F)) :=
    one_lt_perronRoot_of_two_closed_walks (sftGraphEdges L F) (by omega) hw₁ hw₂ hp_ne
  obtain ⟨δ, hδ, _, hstrict⟩ :=
    exists_Ioo_dimH_betaUnivoqueSet_eq_and_strictAntiOn hβ₀ hβ₀_lo hβ₀_hi hL hout hin hlam
  exact ⟨13 / 7 - δ, 13 / 7 + δ, by linarith, hstrict⟩

end ThirteenSeventhsConcreteWitness

end Papers.arxiv_1406_3263
