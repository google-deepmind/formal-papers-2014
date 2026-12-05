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

public import PaperLib.Combinatorics.LocalGraphTopology.LocalWeakConvergence
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_1401_2521.Defs
public import Papers.arxiv_1401_2521.LimitBallProb

import PaperLib.Combinatorics.SimpleGraph.RootedTree
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import TauCeti.MeasureTheory.Measure.ProjectiveLimit.Nat

/-!
# Limit Probability Measure on Infinite Rooted Trees

Constructs and characterizes the Deák limit probability distribution `deakLimitMeasure` (`μ`,
Lemma 8, `\label{mu_prob_measure}`) on `SimpleGraph.LocallyFiniteRootedClass` from Section 5 of
Attila Deák, *Limits of Random Trees* (`arXiv:1401.2521v1`, Acta Math. Hungar. 141 (2013),
185–201):
- Existence (`exists_deakLimitMeasure`) via Kolmogorov extension
  (`TauCeti.Measure.exists_map_frestrictLe_eq`) applied to the projective family of `l`-ball
  probability measures `limitBallProb l` and the projective-limit map `coherentLimit` using
  `SimpleGraph.existsUnique_locallyFiniteRootedClass_of_coherent`.
- Exact evaluation on closed `l`-ball cylinders (Eq. (32), `\label{negdens}`):
  `deakLimitMeasure_ballClass`, `deakLimitMeasure_real_ballClass`, `ballProb_deakLimitMeasure`.
- Support on infinite rooted trees: `deakLimitMeasure_compl_infinite_tree_eq_zero`,
  `deakLimitMeasure_compl_isInfiniteTree_eq_zero`.
- Uniqueness (`deakLimitMeasure_eq_of_ballClass`) via
  `SimpleGraph.tendsto_probabilityMeasure_iff_forall_ballCylinder`.
-/

@[expose] public section
noncomputable section

open scoped BigOperators ENNReal MeasureTheory Topology
open MeasureTheory SimpleGraph

namespace Papers.arxiv_1401_2521

private lemma tsum_ennreal_eq_tsum_of_ne_zero_bij {α β : Type*} (f : α → ℝ≥0∞) (g : β → ℝ≥0∞)
    (i : Function.support g → α) (hi : Function.Injective i)
    (hf : Function.support f ⊆ Set.range i) (hfg : ∀ x, f (i x) = g x) :
    ∑' a, f a = ∑' b, g b := by
  rw [← tsum_subtype_support g, ← hi.tsum_eq hf]; simp only [hfg]

private abbrev FinRootedClass : Type :=
  {c : RootedCountableClass //
    ∃ x : RootedCountableGraph, RootedCountableClass.mk x = c ∧ x.verts.Finite}
private instance instCountableFinRootedClass : Countable FinRootedClass :=
  countable_finite_rootedCountableClass.to_subtype
private instance instMeasurableSpaceFinRootedClass : MeasurableSpace FinRootedClass := ⊤
private instance instDiscreteMeasurableSpaceFinRootedClass :
    DiscreteMeasurableSpace FinRootedClass := ⟨fun _ ↦ trivial⟩
private instance instStandardBorelSpaceFinRootedClass : StandardBorelSpace FinRootedClass :=
  inferInstance

private def finBallClass (r : ℕ) (c : FinRootedClass) : FinRootedClass :=
  ⟨c.1.ballClass r, by
    obtain ⟨y, hy, hyfin⟩ := c.2; have _ : Finite y.verts := hyfin.to_subtype
    have hlf : c.1.IsLocallyFinite := by
      rw [← hy, RootedCountableClass.isLocallyFinite_mk]; exact IsLocallyFinite.of_finite y.graph
    exact RootedCountableClass.ballClass_finite_rep hlf r⟩

private lemma finBallClass_finBallClass (c : FinRootedClass) {k r : ℕ} (hkr : k ≤ r) :
    finBallClass k (finBallClass r c) = finBallClass k c :=
  Subtype.ext (RootedCountableClass.ballClass_ballClass c.1 hkr)

private lemma rootBallClass_finite_rep :
    ∃ x : RootedCountableGraph,
      RootedCountableClass.mk x = RootedCountableClass.rootBallClass ∧ x.verts.Finite := by
  let x₀ := SimpleGraph.componentRootedClass (⊥ : SimpleGraph Unit) (IsLocallyFinite.of_finite _) ()
  rw [← RootedCountableClass.ballClass_zero x₀.1]
  exact RootedCountableClass.ballClass_finite_rep x₀.2 0

private def rootFinClass : FinRootedClass :=
  ⟨RootedCountableClass.rootBallClass, rootBallClass_finite_rep⟩

private lemma finBallClass_zero (c : FinRootedClass) : finBallClass 0 c = rootFinClass :=
  Subtype.ext (RootedCountableClass.ballClass_zero c.1)

private lemma limitBallProb_eq_zero_of_not_fin (l : ℕ) {F : RootedCountableClass}
    (h : ¬ ∃ x : RootedCountableGraph, RootedCountableClass.mk x = F ∧ x.verts.Finite) :
    limitBallProb l F = 0 := by
  cases l with
  | zero =>
    rw [limitBallProb_zero]; split_ifs with hc
    · exact absurd (hc ▸ rootBallClass_finite_rep) h
    · rfl
  | succ m =>
    exact limitBallProb_eq_zero_of_not_finiteTree (Nat.succ_pos m) fun ⟨⟨x, hx, hxfin, _⟩, _⟩ ↦
      h ⟨x, hx, hxfin⟩

private lemma tsum_finRootedClass_limitBallProb (l : ℕ) :
    ∑' c : FinRootedClass, ENNReal.ofReal (limitBallProb l c.1) = 1 := by
  rw [← tsum_limitBallProb l]
  refine (tsum_ennreal_eq_tsum_of_ne_zero_bij (fun F ↦ ENNReal.ofReal (limitBallProb l F))
    (fun c : FinRootedClass ↦ ENNReal.ofReal (limitBallProb l c.1))
    (fun c ↦ c.1.1) (fun _ _ h ↦ Subtype.ext (Subtype.ext h)) ?_ (fun _ ↦ rfl)).symm
  intro F hF; rw [Function.mem_support] at hF
  have hfin : ∃ x : RootedCountableGraph, RootedCountableClass.mk x = F ∧ x.verts.Finite := by
    by_contra hnot; exact hF (by rw [limitBallProb_eq_zero_of_not_fin l hnot, ENNReal.ofReal_zero])
  exact ⟨⟨⟨F, hfin⟩, hF⟩, rfl⟩

private def levelMeasure (l : ℕ) : Measure FinRootedClass :=
  Measure.sum fun c : FinRootedClass ↦ ENNReal.ofReal (limitBallProb l c.1) • Measure.dirac c

private lemma levelMeasure_apply (l : ℕ) (s : Set FinRootedClass) :
    levelMeasure l s = ∑' c : FinRootedClass,
      s.indicator (fun c ↦ ENNReal.ofReal (limitBallProb l c.1)) c := by
  rw [levelMeasure, Measure.sum_apply _ MeasurableSpace.measurableSet_top]
  refine tsum_congr fun c ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSpace.measurableSet_top]
  by_cases hc : c ∈ s <;> simp [hc]

private instance instIsProbabilityMeasureLevelMeasure (l : ℕ) :
    IsProbabilityMeasure (levelMeasure l) :=
  ⟨by rw [levelMeasure_apply]; simp only [Set.indicator_univ]
      exact tsum_finRootedClass_limitBallProb l⟩

private lemma levelMeasure_map_finBallClass (l : ℕ) :
    (levelMeasure (l + 1)).map (finBallClass l) = levelMeasure l := by
  classical
  ext s _
  rw [Measure.map_apply (measurable_of_countable _) MeasurableSpace.measurableSet_top,
    levelMeasure_apply, levelMeasure_apply,
    ← tsum_fiberwise (fun c' : FinRootedClass ↦
      (finBallClass l ⁻¹' s).indicator (fun c' ↦ ENNReal.ofReal (limitBallProb (l + 1) c'.1)) c')
      (finBallClass l)]
  refine tsum_congr fun c ↦ ?_
  by_cases hc : c ∈ s
  · rw [Set.indicator_of_mem hc]
    have hcond : ∀ c' : (finBallClass l ⁻¹' {c}),
        (finBallClass l ⁻¹' s).indicator
          (fun c' ↦ ENNReal.ofReal (limitBallProb (l + 1) c'.1)) c'.1 =
          ENNReal.ofReal (limitBallProb (l + 1) c'.1.1) := fun c' ↦
      Set.indicator_of_mem (show c'.1 ∈ finBallClass l ⁻¹' s by
        change finBallClass l c'.1 ∈ s
        have hc' : finBallClass l c'.1 = c := c'.2; rw [hc']; exact hc) _
    simp_rw [hcond]
    cases l with
    | zero =>
      by_cases hcr : c = rootFinClass
      · subst hcr
        have hreq : rootFinClass.1 = RootedCountableClass.rootBallClass := rfl
        rw [limitBallProb_zero, ite_eq_left hreq, ENNReal.ofReal_one,
          ← tsum_finRootedClass_limitBallProb 1]
        exact (tsum_ennreal_eq_tsum_of_ne_zero_bij
          (fun d : FinRootedClass ↦ ENNReal.ofReal (limitBallProb 1 d.1))
          (fun c' : (finBallClass 0 ⁻¹' {rootFinClass}) ↦ ENNReal.ofReal (limitBallProb 1 c'.1.1))
          (fun c' ↦ c'.1.1) (fun _ _ h ↦ Subtype.ext (Subtype.ext h))
          (fun d hd ↦ ⟨⟨⟨d, finBallClass_zero d⟩, hd⟩, rfl⟩) (fun _ ↦ rfl)).symm
      · have hne : c.1 ≠ RootedCountableClass.rootBallClass := fun h ↦ hcr (Subtype.ext h)
        rw [limitBallProb_zero, ite_eq_right hne, ENNReal.ofReal_zero]
        have _ : IsEmpty (finBallClass 0 ⁻¹' {c}) :=
          ⟨fun ⟨c', hc'⟩ ↦ hcr ((show finBallClass 0 c' = c from hc').symm.trans
            (finBallClass_zero c'))⟩
        exact tsum_empty
    | succ k =>
      rw [← tsum_limitBallProb_succ_eq (Nat.succ_pos k) c.1]
      refine (tsum_ennreal_eq_tsum_of_ne_zero_bij
        (fun q : {F' : RootedCountableClass // F'.ballClass (k + 1) = c.1} ↦
          ENNReal.ofReal (limitBallProb (k + 2) q.1))
        (fun p : (finBallClass (k + 1) ⁻¹' {c}) ↦ ENNReal.ofReal (limitBallProb (k + 2) p.1.1))
        (fun p ↦ ⟨p.1.1.1, congrArg Subtype.val p.1.2⟩)
        (fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.ext
          (by simpa using congrArg Subtype.val h)))) ?_ (fun _ ↦ rfl)).symm
      intro q hq; rw [Function.mem_support] at hq
      have hfin : ∃ x : RootedCountableGraph, RootedCountableClass.mk x = q.1 ∧ x.verts.Finite := by
        by_contra hnot
        exact hq (by rw [limitBallProb_eq_zero_of_not_fin (k + 2) hnot, ENNReal.ofReal_zero])
      exact ⟨⟨⟨⟨q.1, hfin⟩, Subtype.ext q.2⟩, hq⟩, rfl⟩
  · rw [Set.indicator_of_notMem hc, tsum_eq_zero_iff]
    exact fun c' ↦ Set.indicator_of_notMem (show c'.1 ∉ finBallClass l ⁻¹' s by
      change finBallClass l c'.1 ∉ s
      have hc' : finBallClass l c'.1 = c := c'.2; rw [hc']; exact hc) _

private def prefixLift (n : ℕ) (c : FinRootedClass) :
    ∀ _i : Finset.Iic n, (fun _ : ℕ ↦ FinRootedClass) _i.1 := fun i ↦ finBallClass i.1 c

private def prefixMeasure (n : ℕ) :
    Measure (∀ i : Finset.Iic n, (fun _ : ℕ ↦ FinRootedClass) i.1) :=
  (levelMeasure n).map (prefixLift n)

private lemma exists_seqMeasure :
    ∃ μ : Measure (ℕ → FinRootedClass), IsProbabilityMeasure μ ∧
      ∀ n : ℕ, μ.map (Preorder.frestrictLe (π := fun _ : ℕ ↦ FinRootedClass) n) =
        prefixMeasure n := by
  have _ : ∀ n : ℕ, IsProbabilityMeasure (prefixMeasure n) := fun n ↦ by
    rw [prefixMeasure]; infer_instance
  refine TauCeti.Measure.exists_map_frestrictLe_eq (X := fun _ : ℕ ↦ FinRootedClass)
    prefixMeasure fun n ↦ ?_
  rw [prefixMeasure, prefixMeasure,
    Measure.map_map (Preorder.measurable_frestrictLe₂ (X := fun _ : ℕ ↦ FinRootedClass) n.le_succ)
      (measurable_of_countable _)]
  have hcomp : Preorder.frestrictLe₂ (π := fun _ : ℕ ↦ FinRootedClass) n.le_succ ∘
      prefixLift (n + 1) = prefixLift n ∘ finBallClass n := by
    funext c; funext ⟨i, hi⟩; exact (finBallClass_finBallClass c (Finset.mem_Iic.mp hi)).symm
  rw [hcomp, ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    levelMeasure_map_finBallClass n]

private lemma levelMeasure_ae_ballClass_self (n : ℕ) :
    ∀ᵐ c ∂levelMeasure n, finBallClass n c = c := by
  rw [ae_iff, levelMeasure_apply, tsum_eq_zero_iff]; intro c
  by_cases hc : c ∈ {c : FinRootedClass | ¬ finBallClass n c = c}
  · rw [Set.indicator_of_mem hc]; simp only [Set.mem_ofPred_eq] at hc
    cases n with
    | zero =>
      rw [finBallClass_zero] at hc
      have hne : c.1 ≠ RootedCountableClass.rootBallClass := fun h ↦ hc (Subtype.ext h).symm
      rw [limitBallProb_zero, ite_eq_right hne, ENNReal.ofReal_zero]
    | succ m =>
      rw [limitBallProb_eq_zero_of_not_finiteTree (Nat.succ_pos m)
        (fun h ↦ hc (Subtype.ext h.2)), ENNReal.ofReal_zero]
  · exact Set.indicator_of_notMem hc _

private def IsCoherentSeq (f : ℕ → FinRootedClass) : Prop :=
  (∀ r : ℕ, finBallClass r (f r) = f r) ∧ ∀ r : ℕ, finBallClass r (f (r + 1)) = f r

private def rootLocallyFinite : LocallyFiniteRootedClass :=
  SimpleGraph.componentRootedClass (⊥ : SimpleGraph Unit) (IsLocallyFinite.of_finite _) ()

private def finLocallyFinite (c : FinRootedClass) : LocallyFiniteRootedClass :=
  ⟨c.1, by
    obtain ⟨y, hy, hyfin⟩ := c.2
    have _ : Finite y.verts := hyfin.to_subtype
    rw [← hy, RootedCountableClass.isLocallyFinite_mk]
    exact IsLocallyFinite.of_finite y.graph⟩

private def coherentLimit (f : ℕ → FinRootedClass) : LocallyFiniteRootedClass := by
  classical
  exact if h : IsCoherentSeq f then
    (existsUnique_locallyFiniteRootedClass_of_coherent (fun r ↦ (f r).1) (fun r ↦ (f r).2)
      (fun r ↦ congrArg Subtype.val (h.1 r)) (fun r ↦ congrArg Subtype.val (h.2 r))).choose
  else rootLocallyFinite

private lemma coherentLimit_ballClass {f : ℕ → FinRootedClass} (hf : IsCoherentSeq f) (r : ℕ) :
    (coherentLimit f).1.ballClass r = (f r).1 := by
  classical
  simp only [coherentLimit, hf, ↓reduceDIte]
  exact (existsUnique_locallyFiniteRootedClass_of_coherent (fun r ↦ (f r).1) (fun r ↦ (f r).2)
    (fun r ↦ congrArg Subtype.val (hf.1 r)) (fun r ↦ congrArg Subtype.val (hf.2 r))).choose_spec.1 r

private lemma isCoherentSeq_ballClass_of_le {f : ℕ → FinRootedClass} (hf : IsCoherentSeq f)
    {R r : ℕ} (hRr : R ≤ r) : (f r).1.ballClass R = (f R).1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hRr
  induction d with
  | zero => exact congrArg Subtype.val (hf.1 R)
  | succ d ih =>
    have h1 : (f (R + d + 1)).1.ballClass (R + d) = (f (R + d)).1 :=
      congrArg Subtype.val (hf.2 (R + d))
    rw [← add_assoc,
      ← RootedCountableClass.ballClass_ballClass (f (R + d + 1)).1 (Nat.le_add_right R d),
      h1, ih (Nat.le_add_right R d)]

private lemma measurable_coherentLimit : Measurable coherentLimit := by
  classical
  have hcoh_meas : MeasurableSet {f : ℕ → FinRootedClass | IsCoherentSeq f} := by
    rw [show {f : ℕ → FinRootedClass | IsCoherentSeq f} =
        (⋂ r : ℕ, {f : ℕ → FinRootedClass | finBallClass r (f r) = f r}) ∩
        (⋂ r : ℕ, {f : ℕ → FinRootedClass | finBallClass r (f (r + 1)) = f r}) by
      ext; simp [IsCoherentSeq]]
    exact (MeasurableSet.iInter fun r ↦ measurableSet_eq_fun
      ((measurable_of_countable (finBallClass r)).comp (measurable_pi_apply r))
      (measurable_pi_apply r)).inter (MeasurableSet.iInter fun r ↦ measurableSet_eq_fun
      ((measurable_of_countable (finBallClass r)).comp (measurable_pi_apply (r + 1)))
      (measurable_pi_apply r))
  let g : ℕ → (ℕ → FinRootedClass) → LocallyFiniteRootedClass := fun r f ↦
    if IsCoherentSeq f then finLocallyFinite (f r) else rootLocallyFinite
  have hg_meas : ∀ r : ℕ, Measurable (g r) := fun r ↦
    Measurable.ite hcoh_meas
      ((measurable_of_countable finLocallyFinite).comp (measurable_pi_apply r)) measurable_const
  refine measurable_of_tendsto_metrizable hg_meas (tendsto_pi_nhds.mpr fun f ↦ ?_)
  by_cases hf : IsCoherentSeq f
  · rw [LocallyFiniteRootedClass.tendsto_atTop_iff]
    intro R
    refine ⟨R, fun r hRr ↦ ?_⟩
    change (if IsCoherentSeq f then finLocallyFinite (f r) else rootLocallyFinite).1.ballClass R =
      (coherentLimit f).1.ballClass R
    simp only [hf, ↓reduceIte, coherentLimit_ballClass hf R]
    exact isCoherentSeq_ballClass_of_le hf hRr
  · refine tendsto_const_nhds.congr fun r ↦ ?_
    change coherentLimit f =
      if IsCoherentSeq f then finLocallyFinite (f r) else rootLocallyFinite
    simp only [coherentLimit, hf, ↓reduceDIte, ↓reduceIte]

/-- Existence of the limit probability measure `μ` on `SimpleGraph.LocallyFiniteRootedClass`
matching Eq. (32) and supported on infinite rooted trees (Lemma 8, `\label{mu_prob_measure}`). -/
theorem exists_deakLimitMeasure :
    ∃ μ : Measure LocallyFiniteRootedClass, IsProbabilityMeasure μ ∧
      (∀ (l : ℕ) (F : RootedCountableClass),
        μ {x : LocallyFiniteRootedClass | x.1.ballClass l = F} =
          ENNReal.ofReal (limitBallProb l F)) ∧
      μ {x : LocallyFiniteRootedClass | ¬ (IsRootedTree x.1 ∧ IsInfiniteRooted x.1)} = 0 := by
  obtain ⟨seqM, hseqProb, hseqPre⟩ := exists_seqMeasure
  have hseq_eval : ∀ n : ℕ, seqM.map (fun f : ℕ → FinRootedClass ↦ f n) = levelMeasure n := fun n ↦
    by
      let ev : (∀ i : Finset.Iic n, (fun _ : ℕ ↦ FinRootedClass) i.1) → FinRootedClass :=
        fun g ↦ g ⟨n, Finset.mem_Iic.mpr le_rfl⟩
      have hev : Measurable ev :=
        measurable_pi_apply (⟨n, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic n)
      rw [show (fun f : ℕ → FinRootedClass ↦ f n) =
        ev ∘ Preorder.frestrictLe (π := fun _ : ℕ ↦ FinRootedClass) n from rfl,
        ← Measure.map_map hev (Preorder.measurable_frestrictLe n), hseqPre n, prefixMeasure,
        Measure.map_map hev (measurable_of_countable _),
        show ev ∘ prefixLift n = finBallClass n from rfl,
        Measure.map_congr (levelMeasure_ae_ballClass_self n)]
      exact Measure.map_id
  have hseq_coh : ∀ᵐ f ∂seqM, IsCoherentSeq f := by
    refine (ae_all_iff.mpr fun r ↦ ?_).and (ae_all_iff.mpr fun r ↦ ?_)
    · rw [ae_iff, show {f : ℕ → FinRootedClass | ¬ finBallClass r (f r) = f r} =
        (fun f : ℕ → FinRootedClass ↦ f r) ⁻¹' {c : FinRootedClass | finBallClass r c ≠ c} from rfl,
        ← Measure.map_apply (measurable_pi_apply r) MeasurableSpace.measurableSet_top, hseq_eval r]
      exact ae_iff.mp (levelMeasure_ae_ballClass_self r)
    · rw [ae_iff]
      let S : Set (∀ i : Finset.Iic (r + 1), (fun _ : ℕ ↦ FinRootedClass) i.1) :=
        {g | finBallClass r (g ⟨r + 1, Finset.mem_Iic.mpr le_rfl⟩) ≠
          g ⟨r, Finset.mem_Iic.mpr (Nat.le_succ r)⟩}
      have hS : MeasurableSet S :=
        (measurableSet_eq_fun ((measurable_of_countable (finBallClass r)).comp
          (measurable_pi_apply (⟨r + 1, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic (r + 1))))
          (measurable_pi_apply (⟨r, Finset.mem_Iic.mpr (Nat.le_succ r)⟩ :
            Finset.Iic (r + 1)))).compl
      rw [show {f : ℕ → FinRootedClass | ¬ finBallClass r (f (r + 1)) = f r} =
        Preorder.frestrictLe (π := fun _ : ℕ ↦ FinRootedClass) (r + 1) ⁻¹' S from rfl,
        ← Measure.map_apply (Preorder.measurable_frestrictLe (r + 1)) hS, hseqPre (r + 1),
        prefixMeasure, Measure.map_apply (measurable_of_countable _) hS,
        show prefixLift (r + 1) ⁻¹' S = ∅ by
          ext c; simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, prefixLift,
            Set.mem_empty_iff_false, iff_false, not_not]
          exact finBallClass_finBallClass c (Nat.le_succ r), measure_empty]
  refine ⟨seqM.map coherentLimit, inferInstance, ?_, ?_⟩
  · intro l F
    change (seqM.map coherentLimit) (LocallyFiniteRootedClass.ballCylinder l F) =
      ENNReal.ofReal (limitBallProb l F)
    rw [Measure.map_apply measurable_coherentLimit (measurableSet_ballCylinder l F),
      measure_congr (by
        filter_upwards [hseq_coh] with f hf
        simp [coherentLimit_ballClass hf l, LocallyFiniteRootedClass.mem_ballCylinder] :
          coherentLimit ⁻¹' LocallyFiniteRootedClass.ballCylinder l F =ᵐ[seqM]
            {f : ℕ → FinRootedClass | (f l).1 = F}),
      show {f : ℕ → FinRootedClass | (f l).1 = F} =
        (fun f : ℕ → FinRootedClass ↦ f l) ⁻¹' {c : FinRootedClass | c.1 = F} from rfl,
      ← Measure.map_apply (measurable_pi_apply l) MeasurableSpace.measurableSet_top,
      hseq_eval l, levelMeasure_apply]
    by_cases hfin : ∃ x : RootedCountableGraph, RootedCountableClass.mk x = F ∧ x.verts.Finite
    · rw [tsum_eq_single (⟨F, hfin⟩ : FinRootedClass)]; · simp
      · exact fun c hc ↦ Set.indicator_of_notMem (fun h ↦ hc (Subtype.ext h)) _
    · rw [limitBallProb_eq_zero_of_not_fin l hfin, ENNReal.ofReal_zero, tsum_eq_zero_iff]
      exact fun c ↦ Set.indicator_of_notMem
        (show c ∉ {c : FinRootedClass | c.1 = F} from fun h ↦ hfin ((show c.1 = F from h) ▸ c.2)) _
  · let GoodFin := fun l : ℕ ↦ {c : FinRootedClass // IsFiniteRootedTree c.1 ∧
      ∃ x : RootedCountableGraph, RootedCountableClass.mk x = c.1 ∧
        ∃ v : x.verts, x.graph.dist x.root v = l + 1}
    let T_good (l : ℕ) : Set LocallyFiniteRootedClass :=
      ⋃ c : GoodFin l, LocallyFiniteRootedClass.ballCylinder (l + 1) c.1.1
    have hT_meas : MeasurableSet (⋂ l : ℕ, T_good l)ᶜ :=
      (MeasurableSet.iInter fun l ↦ MeasurableSet.iUnion fun c : GoodFin l ↦
        measurableSet_ballCylinder (l + 1) c.1.1).compl
    have hT_sub : {x : LocallyFiniteRootedClass | ¬ (IsRootedTree x.1 ∧ IsInfiniteRooted x.1)} ⊆
        (⋂ l : ℕ, T_good l)ᶜ := fun x hx hmem ↦ by
      simp only [Set.mem_iInter, T_good, Set.mem_iUnion,
        LocallyFiniteRootedClass.mem_ballCylinder] at hmem
      apply hx; obtain ⟨y, hy⟩ := RootedCountableClass.exists_rep x.1
      refine ⟨?_, ?_⟩
      · rw [← hy, isRootedTree_mk_iff]; refine ⟨y.connected, fun v p hp ↦ ?_⟩
        let r : ℕ := p.support.foldr (fun u m ↦ max (y.graph.dist y.root u) m) 0
        have hmem_ball : ∀ u ∈ p.support, u ∈ y.graph.closedBallSet y.root (r + 1) := fun u hu ↦ by
          rw [mem_closedBallSet, ← (y.connected y.root u).coe_dist_eq_edist, Nat.cast_le]
          have hs : ∀ (ls : List y.verts) (u : y.verts), u ∈ ls →
              y.graph.dist y.root u ≤ ls.foldr (fun z m ↦ max (y.graph.dist y.root z) m) 0 := by
            intro ls u hu; induction ls with
            | nil => cases hu
            | cons a tl ih =>
              rcases List.mem_cons.mp hu with rfl | htl
              · exact le_max_left _ _
              · exact (ih htl).trans (le_max_right _ _)
          have := hs p.support u hu; omega
        have liftW : ∀ {a b : y.verts} (w : y.graph.Walk a b)
            (hw : ∀ u ∈ w.support, u ∈ y.graph.closedBallSet y.root (r + 1)),
            ∃ w' : (y.ballGraph (r + 1)).Walk
              ⟨a, hw a w.start_mem_support⟩ ⟨b, hw b w.end_mem_support⟩,
              w'.map (Embedding.induce (G := y.graph) _).toHom = w := by
          intro a b w; induction w with
          | nil => intro _; exact ⟨Walk.nil, rfl⟩
          | @cons a c b hadj q ih =>
            intro hq
            have hq_sub : ∀ u ∈ q.support, u ∈ y.graph.closedBallSet y.root (r + 1) :=
              fun u hu ↦ hq u (List.mem_cons_of_mem _ hu)
            obtain ⟨q', hq'⟩ := ih hq_sub
            exact ⟨Walk.cons (show (y.ballGraph (r + 1)).Adj ⟨a, hq a (Walk.start_mem_support _)⟩
              ⟨c, hq_sub c q.start_mem_support⟩ from hadj) q', congrArg (Walk.cons hadj) hq'⟩
        obtain ⟨p', hp'⟩ := liftW p hmem_ball
        have hp'_cyc : p'.IsCycle := by rw [← hp'] at hp; exact hp.of_map
        obtain ⟨⟨c, hcFT, _⟩, hcball⟩ := hmem r
        rw [← hy, RootedCountableClass.ballClass_mk] at hcball
        rw [← hcball, isFiniteRootedTree_mk_iff] at hcFT
        exact ((pointedIso_isTree_iff (y.closedBallPointedIso (r + 1))).mp hcFT.2).isAcyclic
          p' hp'_cyc
      · rw [← hy, isInfiniteRooted_mk_iff]; intro hfin; let _ : Fintype y.verts := hfin.fintype
        let M : ℕ := Finset.univ.sup (fun u : y.verts ↦ y.graph.dist y.root u)
        obtain ⟨⟨_, _, z, hz, v, hv⟩, hcball⟩ := hmem M
        rw [← hy, RootedCountableClass.ballClass_mk] at hcball
        obtain ⟨e⟩ := RootedCountableClass.mk_eq_iff.mp (hcball.trans hz.symm)
        let g := (y.closedBallPointedIso (M + 1)).symm.trans e
        have hd : (y.ballGraph (M + 1)).dist (y.ballRoot (M + 1)) (g.symm v) =
            z.graph.dist z.root v := by
          have he : (y.ballGraph (M + 1)).edist (y.ballRoot (M + 1)) (g.symm v) =
              z.graph.edist z.root v := le_antisymm
            (by simpa [g.symm.map_root] using g.symm.toIso.toHom.edist_le z.root v)
            (by simpa [g.map_root] using g.toIso.toHom.edist_le (y.ballRoot (M + 1)) (g.symm v))
          simp only [SimpleGraph.dist, he]
        rw [ballGraph_dist_eq y (M + 1), hv] at hd
        have := Finset.le_sup (f := fun u : y.verts ↦ y.graph.dist y.root u)
          (Finset.mem_univ (g.symm v).1)
        omega
    have htree_ae : ∀ l : ℕ, ∀ᵐ f ∂seqM, IsFiniteRootedTree (f (l + 1)).1 ∧
        ∃ x : RootedCountableGraph, RootedCountableClass.mk x = (f (l + 1)).1 ∧
          ∃ v : x.verts, x.graph.dist x.root v = l + 1 := fun l ↦ by
      rw [ae_iff]
      let Bad : Set FinRootedClass := {c | ¬ (IsFiniteRootedTree c.1 ∧
        ∃ x : RootedCountableGraph, RootedCountableClass.mk x = c.1 ∧
          ∃ v : x.verts, x.graph.dist x.root v = l + 1)}
      rw [show {f : ℕ → FinRootedClass | ¬ (IsFiniteRootedTree (f (l + 1)).1 ∧
            ∃ x : RootedCountableGraph, RootedCountableClass.mk x = (f (l + 1)).1 ∧
              ∃ v : x.verts, x.graph.dist x.root v = l + 1)} =
          (fun f : ℕ → FinRootedClass ↦ f (l + 1)) ⁻¹' Bad from rfl,
        ← Measure.map_apply (measurable_pi_apply (l + 1)) MeasurableSpace.measurableSet_top,
        hseq_eval (l + 1), levelMeasure_apply, tsum_eq_zero_iff]
      intro c; by_cases hc : c ∈ Bad
      · rw [Set.indicator_of_mem hc]
        by_cases hFT : IsFiniteRootedTree c.1 ∧ c.1.ballClass (l + 1) = c.1
        · obtain ⟨⟨x, hx, hxfin, hxtree⟩, hball⟩ := hFT; let _ : Fintype x.verts := hxfin.fintype
          have hemp : depthLayer x.graph x.root (l + 1) = ∅ := by
            ext v; simp only [mem_depthLayer_iff, Finset.notMem_empty, iff_false]
            exact fun hv ↦ hc ⟨⟨x, hx, hxfin, hxtree⟩, x, hx, v, hv⟩
          have hmk : c.1 = RootedCountableClass.mk
              (RootedCountableGraph.ofCountable x.graph hxtree.connected x.root) := by
            rw [← hx, RootedCountableClass.mk_eq_iff]
            exact ⟨RootedCountableGraph.ofCountablePointedIso x.graph hxtree.connected x.root⟩
          rw [hmk, limitBallProb_eq_zero_of_depthLayer_empty hxtree x.root (Nat.succ_pos l)
            (dist_le_of_ballClass_eq (hx ▸ hball)) hemp, ENNReal.ofReal_zero]
        · rw [limitBallProb_eq_zero_of_not_finiteTree (Nat.succ_pos l) hFT, ENNReal.ofReal_zero]
      · exact Set.indicator_of_notMem hc _
    have hnull : (seqM.map coherentLimit) (⋂ l : ℕ, T_good l)ᶜ = 0 := by
      rw [Measure.map_apply measurable_coherentLimit hT_meas,
        show coherentLimit ⁻¹' (⋂ l : ℕ, T_good l)ᶜ =
          {f : ℕ → FinRootedClass | ¬ coherentLimit f ∈ ⋂ l : ℕ, T_good l} from rfl, ← ae_iff]
      filter_upwards [hseq_coh, ae_all_iff.mpr htree_ae] with f hcoh htr
      simp only [Set.mem_iInter, T_good, Set.mem_iUnion, LocallyFiniteRootedClass.mem_ballCylinder]
      exact fun l ↦ ⟨⟨f (l + 1), htr l⟩, coherentLimit_ballClass hcoh (l + 1)⟩
    exact measure_mono_null hT_sub hnull

/-- The Deák limit probability distribution `μ` on `SimpleGraph.LocallyFiniteRootedClass`. -/
def deakLimitMeasure : Measure LocallyFiniteRootedClass := exists_deakLimitMeasure.choose

/-- **Lemma 8 (`\label{mu_prob_measure}`)**: `deakLimitMeasure` is a Borel probability measure. -/
theorem isProbabilityMeasure_deakLimitMeasure : IsProbabilityMeasure deakLimitMeasure :=
  exists_deakLimitMeasure.choose_spec.1

/-- The `deakLimitMeasure`-measure of `{x | x.1.ballClass l = F}` equals
`ENNReal.ofReal (limitBallProb l F)` (Eq. (32), `\label{negdens}`). -/
theorem deakLimitMeasure_ballClass (l : ℕ) (F : RootedCountableClass) :
    deakLimitMeasure {x : LocallyFiniteRootedClass | x.1.ballClass l = F} =
      ENNReal.ofReal (limitBallProb l F) := exists_deakLimitMeasure.choose_spec.2.1 l F

/-- Real-valued version of Eq. (32) (`\label{negdens}`). -/
theorem deakLimitMeasure_real_ballClass (l : ℕ) (F : RootedCountableClass) :
    deakLimitMeasure.real {x : LocallyFiniteRootedClass | x.1.ballClass l = F} =
      limitBallProb l F := by
  rw [Measure.real, deakLimitMeasure_ballClass l F,
    ENNReal.toReal_ofReal (limitBallProb_nonneg l F)]

/-- Cylinder-probability evaluation `ballProb l F deakLimitMeasure = limitBallProb l F`. -/
theorem ballProb_deakLimitMeasure (l : ℕ) (F : RootedCountableClass) :
    ballProb l F deakLimitMeasure = limitBallProb l F := deakLimitMeasure_real_ballClass l F

/-- `deakLimitMeasure` is supported on infinite rooted trees (`IsRootedTree ∧ IsInfiniteRooted`). -/
theorem deakLimitMeasure_compl_infinite_tree_eq_zero :
    deakLimitMeasure {x : LocallyFiniteRootedClass |
      ¬ (IsRootedTree x.1 ∧ IsInfiniteRooted x.1)} = 0 := exists_deakLimitMeasure.choose_spec.2.2

/-- `deakLimitMeasure` is supported on `IsInfiniteTreeClass`. -/
theorem deakLimitMeasure_compl_isInfiniteTree_eq_zero :
    deakLimitMeasure {x : LocallyFiniteRootedClass | ¬ IsInfiniteTreeClass x} = 0 := by
  have hset : {x : LocallyFiniteRootedClass | ¬ IsInfiniteTreeClass x} =
      {x : LocallyFiniteRootedClass | ¬ (IsRootedTree x.1 ∧ IsInfiniteRooted x.1)} := by
    ext x
    simp only [Set.mem_ofPred_eq, isInfiniteTreeClass_def, isTreeClass_def,
      mem_infiniteLocallyFiniteRootedClass_iff_isInfiniteRooted]
  rw [hset]
  exact deakLimitMeasure_compl_infinite_tree_eq_zero

/-- Uniqueness of the limit measure on `SimpleGraph.LocallyFiniteRootedClass`. -/
theorem deakLimitMeasure_eq_of_ballClass
    (ν : Measure LocallyFiniteRootedClass) [IsProbabilityMeasure ν]
    (hν : ∀ (l : ℕ) (F : RootedCountableClass),
      ν {x : LocallyFiniteRootedClass | x.1.ballClass l = F} =
        ENNReal.ofReal (limitBallProb l F)) :
    ν = deakLimitMeasure := by
  have _ : IsProbabilityMeasure deakLimitMeasure := isProbabilityMeasure_deakLimitMeasure
  let pν : ProbabilityMeasure LocallyFiniteRootedClass := ⟨ν, ‹_›⟩
  let pμ : ProbabilityMeasure LocallyFiniteRootedClass :=
    ⟨deakLimitMeasure, isProbabilityMeasure_deakLimitMeasure⟩
  have heq : pν = pμ := by
    refine tendsto_nhds_unique (l := Filter.atTop) (f := fun _ : ℕ ↦ pν) tendsto_const_nhds ?_
    refine SimpleGraph.tendsto_probabilityMeasure_iff_forall_ballCylinder.mpr fun R b ↦ ?_
    have hcoeff : pν (LocallyFiniteRootedClass.ballCylinder R b) =
        pμ (LocallyFiniteRootedClass.ballCylinder R b) := by
      apply NNReal.coe_injective
      rw [← ProbabilityMeasure.measureReal_eq_coe_coeFn,
        ← ProbabilityMeasure.measureReal_eq_coe_coeFn]
      change ν.real (LocallyFiniteRootedClass.ballCylinder R b) =
        deakLimitMeasure.real (LocallyFiniteRootedClass.ballCylinder R b)
      rw [LocallyFiniteRootedClass.ballCylinder_def, Measure.real, Measure.real,
        hν R b, deakLimitMeasure_ballClass R b]
    simpa only [hcoeff] using (tendsto_const_nhds : Filter.Tendsto
      (fun _ : ℕ ↦ pμ (LocallyFiniteRootedClass.ballCylinder R b)) Filter.atTop
      (nhds (pμ (LocallyFiniteRootedClass.ballCylinder R b))))
  exact congrArg (fun p : ProbabilityMeasure LocallyFiniteRootedClass ↦
    (p : Measure LocallyFiniteRootedClass)) heq

end Papers.arxiv_1401_2521
