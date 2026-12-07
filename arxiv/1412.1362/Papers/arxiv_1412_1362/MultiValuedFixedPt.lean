module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Collins Amburo Agyingi, Yaé Ulrich Gaba,
   "Common Coupled Fixed Point Theorems for Maps in a $T_0$-ultra-quasi-metric Space",
   arXiv:1412.1362, https://arxiv.org/abs/1412.1362. Original paper copyright (c) 2014 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1412_1362.Defs

/-!
# Multi-Valued Agyingi Fixed Point Theorem without Radius Attainment (`arXiv:1412.1362v1`)

This module proves `multivalued_agyingi_fixedPt_repaired`: every joincompact-valued
`IsMultiAgyingiContraction` on a $q$-spherically complete $T_0$-ultra-quasi-metric space admits
a fixed point $x \in T x$, without assuming `IsSymmAttainableRadius`.

## Main declarations

- `multivalued_agyingi_fixedPt_repaired`: existence of $x \in T x$ for $T : X \to 2^X_j$ under
  `IsQSphericallyComplete d` and `IsMultiAgyingiContraction d T`.

## Source correspondence

- `main.tex` (`arXiv:1412.1362v1`): Theorem 4.2 (L237–239) and
  Remark 4.5 (the $f = \mathrm{id}$ case of Theorem 4.4, L364).

## Formalization Notes

See `README.md` (`## Formalization Notes`) for non-uniqueness in
Theorem 4.2 and the failure of the intermediate symmetrized radius-attainment inequality in
`main.tex:277, 312`.
-/

public section

open Filter Function Set Metric PaperLib.Metric
open scoped Topology

namespace Papers.arxiv_1412_1362

section MultiValuedFixedPt

universe u

variable {X : Type u}

private noncomputable def rRad (d : X → X → ℝ) (T : X → Set X) (x : X) : ℝ :=
  distPtSet d x (T x)

private noncomputable def sRad (d : X → X → ℝ) (T : X → Set X) (x : X) : ℝ :=
  distSetPt d (T x) x

private noncomputable def betaRad (d : X → X → ℝ) (T : X → Set X) (x : X) : ℝ :=
  max (rRad d T x) (sRad d T x)

private noncomputable def doubleBall (d : X → X → ℝ) (T : X → Set X) (a : X) : Set X :=
  closedForwardBall d a (betaRad d T a) ∩ closedBackwardBall d a (betaRad d T a)

private lemma mem_doubleBall_iff (d : X → X → ℝ) (T : X → Set X) (a y : X) :
    y ∈ doubleBall d T a ↔ d a y ≤ betaRad d T a ∧ d y a ≤ betaRad d T a := by
  simp only [doubleBall, Set.mem_inter_iff, mem_closedForwardBall, mem_closedBackwardBall]

private lemma mem_doubleBall_iff_symm (d : X → X → ℝ) (T : X → Set X) (a y : X) :
    y ∈ doubleBall d T a ↔ symmetrizeDist d a y ≤ betaRad d T a := by
  rw [mem_doubleBall_iff, symmetrizeDist_apply, max_le_iff]

private lemma self_mem_doubleBall {d : X → X → ℝ} [hd : IsT0UltraQuasiMetric d]
    (T : X → Set X) (a : X) : a ∈ doubleBall d T a := by
  rw [mem_doubleBall_iff, IsT0QuasiMetric.self d a]
  have hr : 0 ≤ betaRad d T a := le_max_of_le_left (distPtSet_nonneg hd.isPremetric _ _)
  exact ⟨hr, hr⟩

private lemma rRad_lt_of_mem {d : X → X → ℝ} [hd : IsT0UltraQuasiMetric d]
    {T : X → JoinCompacts d}
    (hcontr : IsMultiAgyingiContraction d (fun x ↦ (T x : Set X)))
    {x y : X} (hy : y ∈ (T x : Set X)) (hne : y ≠ x) :
    rRad d (fun z ↦ (T z : Set X)) y < max (d x y) (sRad d (fun z ↦ (T z : Set X)) x) := by
  have hle : rRad d (fun z ↦ (T z : Set X)) y ≤
      quasiHausdorffDist d (T x : Set X) (T y : Set X) :=
    distPtSet_le_quasiHausdorffDist (T x).isBounded (T y).nonempty hy
  have hc := hcontr hne.symm
  have hlt := hle.trans_lt hc
  by_contra! hge
  have hmax : max (d x y) (max (sRad d (fun z ↦ (T z : Set X)) x)
      (rRad d (fun z ↦ (T z : Set X)) y)) = rRad d (fun z ↦ (T z : Set X)) y := by
    rw [max_eq_right (le_trans (le_max_right _ _) hge),
      max_eq_right (le_trans (le_max_left _ _) hge)]
  change rRad d (fun z ↦ (T z : Set X)) y <
      max (d x y) (max (sRad d (fun z ↦ (T z : Set X)) x)
        (rRad d (fun z ↦ (T z : Set X)) y)) at hlt
  rw [hmax] at hlt
  exact (lt_irrefl _) hlt

private lemma sRad_lt_of_mem {d : X → X → ℝ} [hd : IsT0UltraQuasiMetric d]
    {T : X → JoinCompacts d}
    (hcontr : IsMultiAgyingiContraction d (fun x ↦ (T x : Set X)))
    {x y : X} (hy : y ∈ (T x : Set X)) (hne : y ≠ x) :
    sRad d (fun z ↦ (T z : Set X)) y < max (d y x) (rRad d (fun z ↦ (T z : Set X)) x) := by
  have hle : sRad d (fun z ↦ (T z : Set X)) y ≤
      quasiHausdorffDist d (T y : Set X) (T x : Set X) :=
    distSetPt_le_quasiHausdorffDist (T y).nonempty (T x).isBounded hy
  have hc := hcontr hne
  have hlt := hle.trans_lt hc
  by_contra! hge
  have hmax : max (d y x) (max (sRad d (fun z ↦ (T z : Set X)) y)
      (rRad d (fun z ↦ (T z : Set X)) x)) = sRad d (fun z ↦ (T z : Set X)) y := by
    rw [max_eq_left (le_trans (le_max_right _ _) hge),
      max_eq_right (le_trans (le_max_left _ _) hge)]
  change sRad d (fun z ↦ (T z : Set X)) y <
      max (d y x) (max (sRad d (fun z ↦ (T z : Set X)) y)
        (rRad d (fun z ↦ (T z : Set X)) x)) at hlt
  rw [hmax] at hlt
  exact (lt_irrefl _) hlt

private lemma betaRad_pos_of_forall_not_mem {d : X → X → ℝ} [hd : IsT0UltraQuasiMetric d]
    {T : X → JoinCompacts d}
    (hcontr : IsMultiAgyingiContraction d (fun x ↦ (T x : Set X)))
    (hno : ∀ x : X, x ∉ (T x : Set X)) (x : X) :
    0 < betaRad d (fun z ↦ (T z : Set X)) x := by
  by_contra! hle
  have hr0 : rRad d (fun z ↦ (T z : Set X)) x = 0 :=
    le_antisymm ((le_max_left _ _).trans hle) (distPtSet_nonneg hd.isPremetric _ _)
  have hs0 : sRad d (fun z ↦ (T z : Set X)) x = 0 :=
    le_antisymm ((le_max_right _ _).trans hle) (distSetPt_nonneg hd.isPremetric _ _)
  obtain ⟨u, hu, hdu⟩ := (T x).isJoinCompact.exists_distPtSet_eq x
  have hne : u ≠ x := fun h ↦ hno x (h ▸ hu)
  have hdxu : d x u = 0 := hdu.trans hr0
  have hlt := rRad_lt_of_mem hcontr hu hne
  rw [hdxu, hs0, max_self] at hlt
  exact hlt.not_ge (distPtSet_nonneg hd.isPremetric _ _)

private lemma betaRad_le_of_le {d : X → X → ℝ} [hd : IsT0UltraQuasiMetric d]
    {T : X → JoinCompacts d}
    (hcontr : IsMultiAgyingiContraction d (fun x ↦ (T x : Set X)))
    {x y : X} {R : ℝ} (hRx : betaRad d (fun z ↦ (T z : Set X)) x ≤ R)
    (hsym : symmetrizeDist d x y ≤ R) :
    betaRad d (fun z ↦ (T z : Set X)) y ≤ R := by
  by_cases hxy : x = y
  · subst hxy; exact hRx
  · set TS : X → Set X := fun z ↦ (T z : Set X)
    have hxy1 : d x y ≤ R := (le_symmetrizeDist_left d x y).trans hsym
    have hxy2 : d y x ≤ R := (le_symmetrizeDist_right d x y).trans hsym
    have hr_x : rRad d TS x ≤ R := (le_max_left _ _).trans hRx
    have hs_x : sRad d TS x ≤ R := (le_max_right _ _).trans hRx
    have hry : rRad d TS y ≤ R := by
      by_contra! hlt
      obtain ⟨u, hu, hdu⟩ := (T x).isJoinCompact.exists_distPtSet_eq x
      obtain ⟨c, hc, hduc⟩ := (T y).isJoinCompact.exists_distPtSet_eq u
      have hxu : d x u ≤ R := hdu.trans_le hr_x
      have hcH : d u c ≤ quasiHausdorffDist d (TS x) (TS y) := by
        rw [hduc]
        exact distPtSet_le_quasiHausdorffDist (T x).isBounded (T y).nonempty hu
      have hcontr_xy := hcontr hxy
      have hmax : max (d x y) (max (sRad d TS x) (rRad d TS y)) = rRad d TS y := by
        rw [max_eq_right (hs_x.trans hlt.le), max_eq_right (hxy1.trans hlt.le)]
      change quasiHausdorffDist d (TS x) (TS y) <
          max (d x y) (max (sRad d TS x) (rRad d TS y)) at hcontr_xy
      rw [hmax] at hcontr_xy
      have htri : rRad d TS y ≤ max (d y x) (max (d x u) (d u c)) :=
        (distPtSet_le_of_mem hd.isPremetric hc).trans
          ((hd.triangle_max y x c).trans (max_le_max_left _ (hd.triangle_max x u c)))
      have hrhs : max (d y x) (max (d x u) (d u c)) < rRad d TS y :=
        max_lt (hxy2.trans_lt hlt) (max_lt (hxu.trans_lt hlt) (hcH.trans_lt hcontr_xy))
      exact hrhs.not_ge htri
    have hsy : sRad d TS y ≤ R := by
      by_contra! hlt
      obtain ⟨u, hu, hdu⟩ := (T x).isJoinCompact.exists_distSetPt_eq x
      obtain ⟨c, hc, hdcu⟩ := (T y).isJoinCompact.exists_distSetPt_eq u
      have hux : d u x ≤ R := hdu.trans_le hs_x
      have hcH : d c u ≤ quasiHausdorffDist d (TS y) (TS x) := by
        rw [hdcu]
        exact distSetPt_le_quasiHausdorffDist (T y).nonempty (T x).isBounded hu
      have hcontr_yx := hcontr (Ne.symm hxy)
      have hmax : max (d y x) (max (sRad d TS y) (rRad d TS x)) = sRad d TS y := by
        rw [max_eq_left (hr_x.trans hlt.le), max_eq_right (hxy2.trans hlt.le)]
      change quasiHausdorffDist d (TS y) (TS x) <
          max (d y x) (max (sRad d TS y) (rRad d TS x)) at hcontr_yx
      rw [hmax] at hcontr_yx
      have htri : sRad d TS y ≤ max (d c u) (max (d u x) (d x y)) :=
        (distSetPt_le_of_mem hd.isPremetric hc).trans
          ((hd.triangle_max c u y).trans (max_le_max_left _ (hd.triangle_max u x y)))
      have hrhs : max (d c u) (max (d u x) (d x y)) < sRad d TS y :=
        max_lt (hcH.trans_lt hcontr_yx) (max_lt (hux.trans_lt hlt) (hxy1.trans_lt hlt))
      exact hrhs.not_ge htri
    exact max_le hry hsy

private lemma doubleBall_subset_of_mem {d : X → X → ℝ} [hd : IsT0UltraQuasiMetric d]
    {T : X → JoinCompacts d}
    (hcontr : IsMultiAgyingiContraction d (fun x ↦ (T x : Set X)))
    {a b : X} (hb : b ∈ doubleBall d (fun z ↦ (T z : Set X)) a) :
    doubleBall d (fun z ↦ (T z : Set X)) b ⊆ doubleBall d (fun z ↦ (T z : Set X)) a := by
  rw [mem_doubleBall_iff] at hb
  have hβb : betaRad d (fun z ↦ (T z : Set X)) b ≤ betaRad d (fun z ↦ (T z : Set X)) a :=
    betaRad_le_of_le hcontr le_rfl (max_le hb.1 hb.2)
  intro y hy
  rw [mem_doubleBall_iff] at hy ⊢
  exact ⟨(hd.triangle_max a b y).trans (max_le hb.1 (hy.1.trans hβb)),
    (hd.triangle_max y b a).trans (max_le (hy.2.trans hβb) hb.2)⟩

private lemma betaRad_eq_of_symm_lt {d : X → X → ℝ} [hd : IsT0UltraQuasiMetric d]
    {T : X → JoinCompacts d}
    (hcontr : IsMultiAgyingiContraction d (fun x ↦ (T x : Set X)))
    {x y : X} (hlt : symmetrizeDist d x y < betaRad d (fun z ↦ (T z : Set X)) x) :
    betaRad d (fun z ↦ (T z : Set X)) y = betaRad d (fun z ↦ (T z : Set X)) x := by
  set TS : X → Set X := fun z ↦ (T z : Set X)
  have hle : betaRad d TS y ≤ betaRad d TS x := betaRad_le_of_le hcontr le_rfl hlt.le
  refine le_antisymm hle ?_
  by_contra! hlt_yx
  set R := max (symmetrizeDist d x y) (betaRad d TS y)
  have hR : R < betaRad d TS x := max_lt hlt hlt_yx
  have hle_x : betaRad d TS x ≤ R :=
    betaRad_le_of_le hcontr (le_max_right _ _) (by rw [symmetrizeDist_comm]; exact le_max_left _ _)
  exact hR.not_ge hle_x

private def IsMinimalBall (d : X → X → ℝ) (T : X → Set X) (z : X) : Prop :=
  Minimal (· ∈ Set.range (doubleBall d T)) (doubleBall d T z)

private lemma exists_isMinimalBall_in {d : X → X → ℝ} [hd : IsT0UltraQuasiMetric d]
    (hq : IsQSphericallyComplete d) {T : X → JoinCompacts d}
    (hcontr : IsMultiAgyingiContraction d (fun x ↦ (T x : Set X))) (a₀ : X) :
    ∃ z : X, IsMinimalBall d (fun x ↦ (T x : Set X)) z ∧
      z ∈ doubleBall d (fun x ↦ (T x : Set X)) a₀ := by
  set TS : X → Set X := fun x ↦ (T x : Set X)
  let 𝒜 : Set (Set X) := {B | B ∈ Set.range (doubleBall d TS) ∧ B ⊆ doubleBall d TS a₀}
  have hzorn : ∃ M, Minimal (· ∈ 𝒜) M := by
    refine (zorn_superset_nonempty 𝒜 ?_ (doubleBall d TS a₀) ⟨⟨a₀, rfl⟩, Subset.rfl⟩).imp
      fun M ⟨_, hM⟩ ↦ hM
    intro c hc𝒜 hchain hcne
    let cSub : Type u := {A : Set X // A ∈ c}
    have hidx : ∀ A : cSub, ∃ a : X, doubleBall d TS a = A.1 := fun A ↦ (hc𝒜 A.2).1
    choose a_of ha_of using hidx
    have hcompat : IsMixedBinaryIntersection d a_of
        (fun A ↦ betaRad d TS (a_of A)) (fun A ↦ betaRad d TS (a_of A)) := by
      refine ⟨fun A ↦ le_max_of_le_left (distPtSet_nonneg hd.isPremetric _ _),
        fun A ↦ le_max_of_le_left (distPtSet_nonneg hd.isPremetric _ _), fun A B ↦ ?_⟩
      rcases hchain.total A.2 B.2 with hAB | hBA
      · have hmem : a_of A ∈ doubleBall d TS (a_of B) := by
          rw [ha_of B]; apply hAB; rw [← ha_of A]; exact self_mem_doubleBall TS (a_of A)
        rw [mem_doubleBall_iff] at hmem
        exact hmem.2.trans (le_max_right _ _)
      · have hmem : a_of B ∈ doubleBall d TS (a_of A) := by
          rw [ha_of A]; apply hBA; rw [← ha_of B]; exact self_mem_doubleBall TS (a_of B)
        rw [mem_doubleBall_iff] at hmem
        exact hmem.1.trans (le_max_left _ _)
    obtain ⟨b, hb⟩ := hq.iInter_nonempty a_of _ _ hcompat.1 hcompat.2.1 hcompat.2.2
    have hsub_all : ∀ A ∈ c, doubleBall d TS b ⊆ A := by
      intro A hAc
      have hmemA : b ∈ doubleBall d TS (a_of ⟨A, hAc⟩) := by
        simpa [doubleBall] using Set.mem_iInter.mp hb ⟨A, hAc⟩
      have hsub := doubleBall_subset_of_mem hcontr hmemA
      rwa [ha_of ⟨A, hAc⟩] at hsub
    obtain ⟨A₀, hA₀⟩ := hcne
    refine ⟨doubleBall d TS b, ⟨⟨b, rfl⟩, (hsub_all A₀ hA₀).trans (hc𝒜 hA₀).2⟩, hsub_all⟩
  obtain ⟨M, ⟨⟨z, rfl⟩, hsub⟩, hmin⟩ := hzorn
  refine ⟨z, ⟨⟨z, rfl⟩, fun B hB hBsub ↦ hmin ⟨hB, hBsub.trans hsub⟩ hBsub⟩,
    hsub (self_mem_doubleBall TS z)⟩

private lemma betaRad_eq_of_isMinimalBall {d : X → X → ℝ} [hd : IsT0UltraQuasiMetric d]
    {T : X → JoinCompacts d}
    (hcontr : IsMultiAgyingiContraction d (fun x ↦ (T x : Set X)))
    {z y : X} (hz : IsMinimalBall d (fun x ↦ (T x : Set X)) z)
    (hy : y ∈ doubleBall d (fun x ↦ (T x : Set X)) z) :
    betaRad d (fun x ↦ (T x : Set X)) y = betaRad d (fun x ↦ (T x : Set X)) z := by
  set TS : X → Set X := fun x ↦ (T x : Set X)
  have hsub : doubleBall d TS y ⊆ doubleBall d TS z := doubleBall_subset_of_mem hcontr hy
  have hrev : doubleBall d TS z ⊆ doubleBall d TS y := hz.2 ⟨y, rfl⟩ hsub
  have hzy : z ∈ doubleBall d TS y := hrev (self_mem_doubleBall TS z)
  rw [mem_doubleBall_iff_symm] at hzy
  have hle : betaRad d TS y ≤ betaRad d TS z :=
    betaRad_le_of_le hcontr le_rfl ((mem_doubleBall_iff_symm d TS z y).mp hy)
  refine le_antisymm hle ?_
  by_contra! hlt
  have hsym_lt : symmetrizeDist d z y < betaRad d TS z := by
    rw [symmetrizeDist_comm]
    exact hzy.trans_lt hlt
  have heq := betaRad_eq_of_symm_lt hcontr hsym_lt
  exact hlt.ne heq

private noncomputable def ltChain (d : X → X → ℝ) (T : X → Set X) (x y : X) : Prop :=
  max (d x y) (max (betaRad d T x) (betaRad d T y)) < d y x

private lemma ltChain_irrefl (d : X → X → ℝ) (T : X → Set X) (x : X) : ¬ ltChain d T x x := by
  intro h
  exact (lt_irrefl (d x x)) (lt_of_le_of_lt (le_max_left _ _) h)

private lemma ltChain_back_mono {d : X → X → ℝ} [hd : IsT0UltraQuasiMetric d]
    {T : X → Set X} {x y z : X} (hxy : ltChain d T x y) (hyz : ltChain d T y z) :
    max (d z y) (d y x) ≤ d z x := by
  have hdxy : d x y < d y x := lt_of_le_of_lt (le_max_left _ _) hxy
  have hdyz : d y z < d z y := lt_of_le_of_lt (le_max_left _ _) hyz
  rcases le_total (d y x) (d z y) with hle | hlt
  · have hdzx : d z y ≤ d z x := by
      rcases le_max_iff.mp (hd.triangle_max z x y) with h | h
      · exact h
      · exact False.elim ((hdxy.trans_le hle).not_ge h)
    exact max_le hdzx (hle.trans hdzx)
  · have hdyx : d y x ≤ d z x := by
      rcases le_max_iff.mp (hd.triangle_max y z x) with h | h
      · exact False.elim ((hdyz.trans_le hlt).not_ge h)
      · exact h
    exact max_le (hlt.trans hdyx) hdyx

private lemma ltChain_trans {d : X → X → ℝ} [hd : IsT0UltraQuasiMetric d]
    {T : X → Set X} {x y z : X} (hxy : ltChain d T x y) (hyz : ltChain d T y z) :
    ltChain d T x z := by
  have hbm := ltChain_back_mono hxy hyz
  have hdz : d x z ≤ max (d x y) (d y z) := hd.triangle_max x y z
  have hx1 : d x y < d z x :=
    (lt_of_le_of_lt (le_max_left _ _) hxy).trans_le (le_trans (le_max_right _ _) hbm)
  have hy1 : d y z < d z x :=
    (lt_of_le_of_lt (le_max_left _ _) hyz).trans_le (le_trans (le_max_left _ _) hbm)
  have hbx : betaRad d T x < d z x :=
    (lt_of_le_of_lt (le_max_left _ _ |>.trans (le_max_right _ _)) hxy).trans_le
      (le_trans (le_max_right _ _) hbm)
  have hbz : betaRad d T z < d z x :=
    (lt_of_le_of_lt (le_max_right _ _ |>.trans (le_max_right _ _)) hyz).trans_le
      (le_trans (le_max_left _ _) hbm)
  exact max_lt (hdz.trans_lt (max_lt hx1 hy1)) (max_lt hbx hbz)

private lemma exists_ltChain_of_isMinimalBall {d : X → X → ℝ} [hd : IsT0UltraQuasiMetric d]
    (hq : IsQSphericallyComplete d) {T : X → JoinCompacts d}
    (hcontr : IsMultiAgyingiContraction d (fun x ↦ (T x : Set X)))
    (hno : ∀ x : X, x ∉ (T x : Set X)) {z : X}
    (hz : IsMinimalBall d (fun x ↦ (T x : Set X)) z) :
    ∃ z' : X, IsMinimalBall d (fun x ↦ (T x : Set X)) z' ∧
      ltChain d (fun x ↦ (T x : Set X)) z z' := by
  set TS : X → Set X := fun x ↦ (T x : Set X)
  obtain ⟨u, hu, hdu⟩ := (T z).isJoinCompact.exists_distPtSet_eq z
  have hne : u ≠ z := fun h ↦ hno z (h ▸ hu)
  have hr_u : rRad d TS u < betaRad d TS z := by
    have hlt := rRad_lt_of_mem hcontr hu hne
    rw [hdu] at hlt
    exact hlt.trans_le (max_le (le_max_left _ _) (le_max_right _ _))
  have hduz_gt : betaRad d TS z < d u z := by
    by_contra! hle
    have hu_mem : u ∈ doubleBall d TS z := by
      rw [mem_doubleBall_iff]
      exact ⟨hdu.symm ▸ (le_max_left _ _), hle⟩
    have heq := betaRad_eq_of_isMinimalBall hcontr hz hu_mem
    change betaRad d TS u = betaRad d TS z at heq
    have hs_uz : sRad d TS u < betaRad d TS z :=
      (sRad_lt_of_mem hcontr hu hne).trans_le (max_le hle (le_max_left _ _))
    exact (max_lt hr_u hs_uz).ne heq
  have hs_u : sRad d TS u < d u z :=
    (sRad_lt_of_mem hcontr hu hne).trans_le
      (max_le le_rfl ((le_max_left _ _).trans hduz_gt.le))
  have hβu : betaRad d TS u < d u z := max_lt (hr_u.trans hduz_gt) hs_u
  obtain ⟨z', hz', hz'u⟩ := exists_isMinimalBall_in hq hcontr u
  have hdz'u : d z' u ≤ betaRad d TS u := ((mem_doubleBall_iff d TS u z').mp hz'u).2
  have hduz' : d u z' ≤ betaRad d TS u := ((mem_doubleBall_iff d TS u z').mp hz'u).1
  have hβz' : betaRad d TS z' ≤ betaRad d TS u :=
    betaRad_le_of_le hcontr le_rfl ((mem_doubleBall_iff_symm d TS u z').mp hz'u)
  have hdz'z : d z' z = d u z := by
    refine le_antisymm ((hd.triangle_max z' u z).trans (max_le (hdz'u.trans hβu.le) le_rfl)) ?_
    rcases le_max_iff.mp (hd.triangle_max u z' z) with h | h
    · exact False.elim ((hduz'.trans_lt hβu).not_ge h)
    · exact h
  have hdzz' : d z z' < d z' z := by
    rw [hdz'z]
    refine (hd.triangle_max z u z').trans_lt (max_lt ?_ (hduz'.trans_lt hβu))
    exact hdu.symm ▸ (le_max_left _ _ |>.trans_lt hduz_gt)
  refine ⟨z', hz', max_lt hdzz' (max_lt (hdz'z ▸ hduz_gt) (hdz'z ▸ hβz'.trans_lt hβu))⟩

private lemma exists_maximal_ltChain {d : X → X → ℝ} [hd : IsT0UltraQuasiMetric d]
    (hq : IsQSphericallyComplete d) {T : X → JoinCompacts d}
    (hcontr : IsMultiAgyingiContraction d (fun x ↦ (T x : Set X)))
    (hno : ∀ x : X, x ∉ (T x : Set X)) (a₀ : X) :
    ∃ S : Set X, S.Nonempty ∧
      (∀ z ∈ S, IsMinimalBall d (fun x ↦ (T x : Set X)) z) ∧
      S.Pairwise (fun a b ↦ ltChain d (fun x ↦ (T x : Set X)) a b ∨
        ltChain d (fun x ↦ (T x : Set X)) b a) ∧
      (∀ x ∈ S, ∃ y ∈ S, ltChain d (fun x ↦ (T x : Set X)) x y) ∧
      (∀ z : X, IsMinimalBall d (fun x ↦ (T x : Set X)) z →
        (∀ x ∈ S, ltChain d (fun x ↦ (T x : Set X)) x z) → False) := by
  set TS : X → Set X := fun x ↦ (T x : Set X)
  obtain ⟨z₀, hz₀, -⟩ := exists_isMinimalBall_in hq hcontr a₀
  let 𝒞 : Set (Set X) :=
    {S | {z₀} ⊆ S ∧ (∀ z ∈ S, IsMinimalBall d TS z) ∧
      S.Pairwise (fun a b ↦ ltChain d TS a b ∨ ltChain d TS b a)}
  have hmax : ∃ S, Maximal (· ∈ 𝒞) S := by
    refine (zorn_subset_nonempty 𝒞 ?_ {z₀}
      ⟨Subset.rfl, fun z hz ↦ (Set.mem_singleton_iff.mp hz) ▸ (hz₀ : IsMinimalBall d TS z₀),
        Set.pairwise_singleton _ _⟩).imp fun S ⟨_, hS⟩ ↦ hS
    intro c hc𝒞 hchain hcne
    obtain ⟨S₀, hS₀⟩ := hcne
    refine ⟨⋃₀ c, ⟨(hc𝒞 hS₀).1.trans (Set.subset_sUnion_of_mem hS₀), ?_, ?_⟩,
      fun A hAc ↦ Set.subset_sUnion_of_mem hAc⟩
    · rintro z ⟨A, hAc, hzA⟩
      exact (hc𝒞 hAc).2.1 z hzA
    · rintro a ⟨A, hAc, haA⟩ b ⟨B, hBc, hbB⟩ hab
      rcases hchain.total hAc hBc with hAB | hBA
      · exact (hc𝒞 hBc).2.2 (hAB haA) hbB hab
      · exact (hc𝒞 hAc).2.2 haA (hBA hbB) hab
  obtain ⟨S, ⟨hz₀S, hSmin, hSpair⟩, hSmax⟩ := hmax
  have hnot_ext : ∀ z : X, IsMinimalBall d TS z → (∀ x ∈ S, ltChain d TS x z) → False := by
    intro z hz hlt
    have hmem : insert z S ∈ 𝒞 := by
      refine ⟨hz₀S.trans (Set.subset_insert z S), ?_, ?_⟩
      · rintro a (rfl | haS)
        · exact hz
        · exact hSmin a haS
      · exact hSpair.insert fun a haS _ ↦ ⟨Or.inr (hlt a haS), Or.inl (hlt a haS)⟩
    have hsub := hSmax hmem (Set.subset_insert z S)
    have hzS : z ∈ S := hsub (Set.mem_insert z S)
    exact ltChain_irrefl d TS z (hlt z hzS)
  have hSnomax : ∀ x ∈ S, ∃ y ∈ S, ltChain d TS x y := by
    intro x hxS
    by_contra! hnone
    obtain ⟨y, hy_min, hxy⟩ := exists_ltChain_of_isMinimalBall hq hcontr hno (hSmin x hxS)
    refine hnot_ext y hy_min fun a haS ↦ ?_
    by_cases hax : a = x
    · subst hax; exact hxy
    · rcases hSpair haS hxS hax with h | h
      · exact ltChain_trans h hxy
      · exact False.elim (hnone a haS h)
  exact ⟨S, ⟨z₀, hz₀S (Set.mem_singleton z₀)⟩, hSmin, hSpair, hSnomax, hnot_ext⟩

private noncomputable def rSupS (d : X → X → ℝ) (T : X → Set X) (S : Set X) (x : X) : ℝ :=
  sSup {r : ℝ | ∃ y ∈ S, ltChain d T x y ∧ d x y = r}

private noncomputable def sSupS (d : X → X → ℝ) (T : X → Set X) (S : Set X) (x : X) : ℝ :=
  sSup {r : ℝ | ∃ y ∈ S, ltChain d T x y ∧ d y x = r}

private lemma isClosed_symm_dist_lt {d : X → X → ℝ} [hd : IsT0UltraQuasiMetric d]
    (p : X) (θ : ℝ) :
    IsClosed {q : Symmetrized d | d p (ofSymm d q) < θ} := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro q hq
  rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hq
  by_cases hθ : θ ≤ 0
  · refine ⟨1, zero_lt_one, fun r _ hrmem ↦ ?_⟩
    rw [Set.mem_ofPred_eq] at hrmem
    exact hrmem.not_ge (hθ.trans (hd.isPremetric.nonneg p (ofSymm d r)))
  · push Not at hθ
    refine ⟨θ, hθ, fun r hr hrmem ↦ ?_⟩
    rw [Set.mem_ofPred_eq] at hrmem
    have hdist : d (ofSymm d r) (ofSymm d q) < θ := by
      rw [Metric.mem_ball, dist_symmetrized_def] at hr
      exact (le_symmetrizeDist_left d (ofSymm d r) (ofSymm d q)).trans_lt hr
    have htri := (hd.triangle_max p (ofSymm d r) (ofSymm d q)).trans_lt (max_lt hrmem hdist)
    exact hq.not_gt htri

private lemma isClosed_symm_le_dist {d : X → X → ℝ} [hd : IsT0UltraQuasiMetric d]
    (c : X) (r : ℝ) :
    IsClosed {q : Symmetrized d | r ≤ d (ofSymm d q) c} := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro q hq
  rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hq
  have hr : 0 < r := (hd.isPremetric.nonneg (ofSymm d q) c).trans_lt hq
  refine ⟨r, hr, fun q' hq' hmem ↦ ?_⟩
  rw [Set.mem_ofPred_eq] at hmem
  have hdist : d (ofSymm d q') (ofSymm d q) < r := by
    rw [Metric.mem_ball, dist_symmetrized_def] at hq'
    exact (le_symmetrizeDist_left d (ofSymm d q') (ofSymm d q)).trans_lt hq'
  have htri := (hd.triangle_max (ofSymm d q') (ofSymm d q) c).trans_lt (max_lt hdist hq)
  exact hmem.not_gt htri

private lemma finset_ltChain_max {α : Type*} {d : X → X → ℝ} [IsT0UltraQuasiMetric d]
    {TS : X → Set X} {S : Set X}
    (hSpair : S.Pairwise (fun a b ↦ ltChain d TS a b ∨ ltChain d TS b a))
    (g : α → X) (hg : ∀ a, g a ∈ S) (t : Finset α) (ht : t.Nonempty) :
    ∃ xmax ∈ t, ∀ x ∈ t, g x = g xmax ∨ ltChain d TS (g x) (g xmax) := by
  classical
  revert ht
  refine Finset.induction_on' t ?_ ?_
  · intro h
    exact False.elim (Finset.not_nonempty_empty h)
  · intro a s _ _ _ ih _
    by_cases hs : s.Nonempty
    · obtain ⟨m, hm, hmall⟩ := ih hs
      by_cases ham : g a = g m
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun x hx ↦ ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact Or.inl ham
        · exact hmall x hxs
      · rcases hSpair (hg a) (hg m) ham with hlt | hlt
        · refine ⟨m, Finset.mem_insert_of_mem hm, fun x hx ↦ ?_⟩
          rcases Finset.mem_insert.mp hx with rfl | hxs
          · exact Or.inr hlt
          · exact hmall x hxs
        · refine ⟨a, Finset.mem_insert_self a s, fun x hx ↦ ?_⟩
          rcases Finset.mem_insert.mp hx with rfl | hxs
          · exact Or.inl rfl
          · rcases hmall x hxs with heq | hxm
            · exact Or.inr (heq ▸ hlt)
            · exact Or.inr (ltChain_trans hxm hlt)
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      exact ⟨a, Finset.mem_singleton_self a, fun x hx ↦ by
        rw [Finset.mem_singleton.mp hx]; exact Or.inl rfl⟩

private lemma exists_fixedPt_of_bdd {d : X → X → ℝ} [hd : IsT0UltraQuasiMetric d]
    (hq : IsQSphericallyComplete d) {T : X → JoinCompacts d}
    (hbdd : ∃ D : ℝ, ∀ x y : X, d x y ≤ D)
    (hcontr : IsMultiAgyingiContraction d (fun x ↦ (T x : Set X))) :
    ∃ x : X, x ∈ (T x : Set X) := by
  by_contra hno
  push Not at hno
  set TS : X → Set X := fun x ↦ (T x : Set X)
  obtain ⟨D, hD⟩ := hbdd
  obtain ⟨a₀⟩ := hq.nonempty
  obtain ⟨S, hSne, hSmin, hSpair, hSnomax, hnot_ext⟩ :=
    exists_maximal_ltChain hq hcontr hno a₀
  have hsSup_bdd : ∀ x, BddAbove {r : ℝ | ∃ y ∈ S, ltChain d TS x y ∧ d y x = r} := fun _ ↦
    ⟨D, by rintro _ ⟨_, _, _, rfl⟩; exact hD _ _⟩
  have hrSup_bdd : ∀ x, BddAbove {r : ℝ | ∃ y ∈ S, ltChain d TS x y ∧ d x y = r} := fun _ ↦
    ⟨D, by rintro _ ⟨_, _, _, rfl⟩; exact hD _ _⟩
  have hr_le_s : ∀ {x}, x ∈ S → rSupS d TS S x ≤ sSupS d TS S x := by
    intro x hx
    obtain ⟨y₀, hy₀, hxy₀⟩ := hSnomax x hx
    refine csSup_le ⟨d x y₀, y₀, hy₀, hxy₀, rfl⟩ ?_
    rintro _ ⟨y, hy, hxy, rfl⟩
    have hdxy : d x y < d y x := lt_of_le_of_lt (le_max_left _ _) hxy
    exact hdxy.le.trans (le_csSup (hsSup_bdd x) ⟨y, hy, hxy, rfl⟩)
  have hs_le_of_lt : ∀ {x y}, x ∈ S → y ∈ S → ltChain d TS x y →
      sSupS d TS S y ≤ sSupS d TS S x := by
    intro x y hx hy hxy
    obtain ⟨z₀, hz₀, hyz₀⟩ := hSnomax y hy
    refine csSup_le ⟨d z₀ y, z₀, hz₀, hyz₀, rfl⟩ ?_
    rintro _ ⟨z, hz, hyz, rfl⟩
    have hle : d z y ≤ d z x := (le_max_left _ _).trans (ltChain_back_mono hxy hyz)
    exact hle.trans (le_csSup (hsSup_bdd x) ⟨z, hz, ltChain_trans hxy hyz, rfl⟩)
  have hs_pos : ∀ {x}, x ∈ S → 0 < sSupS d TS S x := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hSnomax x hx
    have hβpos := betaRad_pos_of_forall_not_mem hcontr hno x
    have hβlt : betaRad d TS x < d y x :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hxy
    exact (hβpos.trans hβlt).trans_le (le_csSup (hsSup_bdd x) ⟨y, hy, hxy, rfl⟩)
  have hbeta_lt_sSup : ∀ {x}, x ∈ S → betaRad d TS x < sSupS d TS S x := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hSnomax x hx
    have hβlt : betaRad d TS x < d y x :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hxy
    exact hβlt.trans_le (le_csSup (hsSup_bdd x) ⟨y, hy, hxy, rfl⟩)
  let sVals : Set ℝ := {t : ℝ | ∃ x ∈ S, sSupS d TS S x = t}
  have hsVals_ne : sVals.Nonempty := by
    obtain ⟨x, hx⟩ := hSne; exact ⟨sSupS d TS S x, x, hx, rfl⟩
  have hsVals_bdd : BddBelow sVals := ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact (hs_pos hx).le⟩
  set θ := sInf sVals
  have hθ_nonneg : 0 ≤ θ := le_csInf hsVals_ne fun _ ⟨x, hx, h⟩ ↦ h ▸ (hs_pos hx).le
  have hθ_pos : 0 < θ := by
    by_contra! hθ0
    have hθ_eq : θ = 0 := le_antisymm hθ0 hθ_nonneg
    have hstep : ∀ x ∈ S, ∀ ε : ℝ, 0 < ε → ∃ y ∈ S, ltChain d TS x y ∧ sSupS d TS S y < ε := by
      intro x hx ε hε
      have hex : ∃ t ∈ sVals, t < ε := by
        rw [← hθ_eq] at hε
        exact exists_lt_of_csInf_lt hsVals_ne hε
      obtain ⟨_, ⟨z, hz, rfl⟩, hzε⟩ := hex
      by_cases hxz : x = z
      · subst hxz
        obtain ⟨y, hy, hxy⟩ := hSnomax x hx
        exact ⟨y, hy, hxy, (hs_le_of_lt hx hy hxy).trans_lt hzε⟩
      · rcases hSpair hx hz hxz with hlt | hlt
        · exact ⟨z, hz, hlt, hzε⟩
        · obtain ⟨y, hy, hxy⟩ := hSnomax x hx
          exact ⟨y, hy, hxy,
            (hs_le_of_lt hx hy hxy).trans_lt ((hs_le_of_lt hz hx hlt).trans_lt hzε)⟩
    obtain ⟨x₀, hx₀⟩ := hSne
    have hchoose : ∀ p : {x : X // x ∈ S} × ℕ,
        ∃ y ∈ S, ltChain d TS p.1.1 y ∧ sSupS d TS S y < 1 / (p.2 + 2 : ℝ) :=
      fun ⟨⟨x, hx⟩, n⟩ ↦ hstep x hx (1 / (n + 2 : ℝ)) (by positivity)
    choose next_x hnext_mem hnext_lt hnext_rad using hchoose
    let seq : ℕ → {x : X // x ∈ S} :=
      Nat.rec ⟨x₀, hx₀⟩ fun n xn ↦ ⟨next_x (xn, n), hnext_mem (xn, n)⟩
    have hseq_lt : ∀ n m : ℕ, n < m → ltChain d TS (seq n).1 (seq m).1 := by
      intro n m hnm
      induction m with
      | zero => omega
      | succ k ih =>
        by_cases hnk : n = k
        · subst hnk; exact hnext_lt (seq n, n)
        · exact ltChain_trans (ih (by omega)) (hnext_lt (seq k, k))
    have hseq_rad : ∀ n : ℕ, sSupS d TS S (seq (n + 1)).1 < 1 / (n + 2 : ℝ) := fun n ↦
      hnext_rad (seq n, n)
    have hseq_cauchy : CauchySeq (fun n ↦ toSymm d (seq n).1) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N + 1, fun m hm n hn ↦ ?_⟩
      have hsub : ∀ p q : ℕ, N + 1 ≤ p → p ≤ q →
          dist (toSymm d (seq p).1) (toSymm d (seq q).1) < ε := by
        intro p q hp hpq
        rcases eq_or_lt_of_le hpq with rfl | hlt
        · simpa using hε
        · have hltc := hseq_lt p q hlt
          have hd1 : d (seq p).1 (seq q).1 < sSupS d TS S (seq p).1 :=
            (lt_of_le_of_lt (le_max_left _ _) hltc).trans_le
              (le_csSup (hsSup_bdd _) ⟨(seq q).1, (seq q).2, hltc, rfl⟩)
          have hd2 : d (seq q).1 (seq p).1 ≤ sSupS d TS S (seq p).1 :=
            le_csSup (hsSup_bdd _) ⟨(seq q).1, (seq q).2, hltc, rfl⟩
          have hp1 : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
          obtain ⟨k, rfl⟩ := hp1
          have hrad : sSupS d TS S (seq (k + 1)).1 < 1 / (N + 1 : ℝ) := by
            have hk := hseq_rad k
            have hnk : (N : ℝ) + 1 ≤ (k : ℝ) + 2 := by exact_mod_cast (by omega : N + 1 ≤ k + 2)
            exact hk.trans_le (one_div_le_one_div_of_le (by positivity) hnk)
          rw [dist_toSymm, symmetrizeDist_apply]
          exact (max_le hd1.le hd2).trans_lt (hrad.trans hN)
      rcases le_total m n with hmn | hnm
      · exact hsub m n hm hmn
      · rw [dist_comm]; exact hsub n m hn hnm
    have hbic : IsBicomplete d := hq.isBicomplete
    rw [isBicomplete_iff] at hbic
    obtain ⟨w_sym, hw⟩ := cauchySeq_tendsto_of_complete hseq_cauchy
    set w := ofSymm d w_sym
    have hβw : 0 < betaRad d TS w := betaRad_pos_of_forall_not_mem hcontr hno w
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hw (betaRad d TS w) hβw
    obtain ⟨K2, hK2⟩ := exists_nat_one_div_lt hβw
    set n := max (K + 1) (K2 + 1)
    have hdist_w : symmetrizeDist d (seq n).1 w < betaRad d TS w := by
      have h1 := hK n (by omega)
      rwa [dist_symmetrized_def, ofSymm_toSymm] at h1
    have heq_β : betaRad d TS (seq n).1 = betaRad d TS w := by
      rw [symmetrizeDist_comm] at hdist_w
      exact betaRad_eq_of_symm_lt hcontr hdist_w
    have hn1 : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    obtain ⟨k, hk⟩ := hn1
    have hrad_n : betaRad d TS (seq n).1 < 1 / (K2 + 1 : ℝ) := by
      have h1 := hbeta_lt_sSup (seq n).2
      have h2 := hseq_rad k
      rw [← hk] at h2
      have hnk : (K2 : ℝ) + 1 ≤ (k : ℝ) + 2 := by exact_mod_cast (by omega : K2 + 1 ≤ k + 2)
      exact (h1.trans h2).trans_le (one_div_le_one_div_of_le (by positivity) hnk)
    rw [heq_β] at hrad_n
    linarith [hK2]
  have hw_ex : ∃ w : X, ∀ x ∈ S, d x w ≤ rSupS d TS S x ∧ d w x ≤ sSupS d TS S x := by
    have hr0 : ∀ x : ↥S, 0 ≤ rSupS d TS S x.1 := fun x ↦ by
      obtain ⟨y, hy, hxy⟩ := hSnomax x.1 x.2
      exact (hd.isPremetric.nonneg x.1 y).trans (le_csSup (hrSup_bdd x.1) ⟨y, hy, hxy, rfl⟩)
    have hs0 : ∀ x : ↥S, 0 ≤ sSupS d TS S x.1 := fun x ↦ (hs_pos x.2).le
    have hcompat : ∀ x y : ↥S, d x.1 y.1 ≤ max (rSupS d TS S x.1) (sSupS d TS S y.1) := by
      intro x y
      by_cases hxy : x.1 = y.1
      · rw [hxy, hd.isPremetric.self]; exact le_max_of_le_left (hr0 y)
      · rcases hSpair x.2 y.2 hxy with hlt | hlt
        · exact (le_csSup (hrSup_bdd x.1) ⟨y.1, y.2, hlt, rfl⟩).trans (le_max_left _ _)
        · exact (le_csSup (hsSup_bdd y.1) ⟨x.1, x.2, hlt, rfl⟩).trans (le_max_right _ _)
    obtain ⟨w, hw⟩ := hq.iInter_nonempty (fun x : ↥S ↦ x.1)
      (fun x ↦ rSupS d TS S x.1) (fun x ↦ sSupS d TS S x.1) hr0 hs0 hcompat
    refine ⟨w, fun x hx ↦ ?_⟩
    have hwx := Set.mem_iInter.mp hw ⟨x, hx⟩
    rwa [Set.mem_inter_iff, mem_closedForwardBall, mem_closedBackwardBall] at hwx
  obtain ⟨w, hw⟩ := hw_ex
  have hs_w : sRad d TS w ≤ θ := by
    by_contra! hlt
    obtain ⟨_, ⟨x, hx, rfl⟩, hxlt⟩ := exists_lt_of_csInf_lt hsVals_ne hlt
    have hxw : d x w ≤ sSupS d TS S x := (hw x hx).1.trans (hr_le_s hx)
    have hwx : d w x ≤ sSupS d TS S x := (hw x hx).2
    have hβx : betaRad d TS x < sSupS d TS S x := hbeta_lt_sSup hx
    have hne_wx : w ≠ x := fun h ↦ by
      subst h
      have : sRad d TS w ≤ betaRad d TS w := le_max_right _ _
      linarith
    have hH : quasiHausdorffDist d (TS w) (TS x) < sRad d TS w := by
      have hc := hcontr hne_wx
      have hmax : max (d w x) (max (sRad d TS w) (rRad d TS x)) = sRad d TS w := by
        rw [max_eq_left ((le_max_left _ _ |>.trans hβx.le).trans hxlt.le),
          max_eq_right (hwx.trans hxlt.le)]
      change quasiHausdorffDist d (TS w) (TS x) <
          max (d w x) (max (sRad d TS w) (rRad d TS x)) at hc
      rwa [hmax] at hc
    obtain ⟨u, hu, hdu⟩ := (T x).isJoinCompact.exists_distSetPt_eq x
    have hux : d u x < sRad d TS w := (hdu.trans_le (le_max_right _ _)).trans_lt (hβx.trans hxlt)
    have hwu : distSetPt d (TS w) u ≤ quasiHausdorffDist d (TS w) (TS x) :=
      distSetPt_le_quasiHausdorffDist (T w).nonempty (T x).isBounded hu
    obtain ⟨b, hb, hdbu⟩ := (T w).isJoinCompact.exists_distSetPt_eq u
    have hbu : d b u < sRad d TS w := hdbu.symm ▸ hwu.trans_lt hH
    have htri : sRad d TS w ≤ max (d b u) (max (d u x) (d x w)) :=
      (distSetPt_le_of_mem hd.isPremetric hb).trans
        ((hd.triangle_max b u w).trans (max_le_max_left _ (hd.triangle_max u x w)))
    have hrhs : max (d b u) (max (d u x) (d x w)) < sRad d TS w :=
      max_lt hbu (max_lt hux (hxw.trans_lt hxlt))
    exact hrhs.not_ge htri
  have hr_w : rRad d TS w ≤ θ := by
    by_contra! hlt
    obtain ⟨_, ⟨x, hx, rfl⟩, hxlt⟩ := exists_lt_of_csInf_lt hsVals_ne hlt
    have hxw : d x w ≤ sSupS d TS S x := (hw x hx).1.trans (hr_le_s hx)
    have hwx : d w x ≤ sSupS d TS S x := (hw x hx).2
    have hβx : betaRad d TS x < sSupS d TS S x := hbeta_lt_sSup hx
    have hne_xw : x ≠ w := fun h ↦ by
      subst h
      have : rRad d TS x ≤ betaRad d TS x := le_max_left _ _
      linarith
    have hH : quasiHausdorffDist d (TS x) (TS w) < rRad d TS w := by
      have hc := hcontr hne_xw
      have hmax : max (d x w) (max (sRad d TS x) (rRad d TS w)) = rRad d TS w := by
        rw [max_eq_right ((le_max_right _ _ |>.trans hβx.le).trans hxlt.le),
          max_eq_right (hxw.trans hxlt.le)]
      change quasiHausdorffDist d (TS x) (TS w) <
          max (d x w) (max (sRad d TS x) (rRad d TS w)) at hc
      rwa [hmax] at hc
    obtain ⟨u, hu, hdu⟩ := (T x).isJoinCompact.exists_distPtSet_eq x
    have hxu : d x u < rRad d TS w := (hdu.trans_le (le_max_left _ _)).trans_lt (hβx.trans hxlt)
    have huw : distPtSet d u (TS w) ≤ quasiHausdorffDist d (TS x) (TS w) :=
      distPtSet_le_quasiHausdorffDist (T x).isBounded (T w).nonempty hu
    obtain ⟨b, hb, hdub⟩ := (T w).isJoinCompact.exists_distPtSet_eq u
    have hub : d u b < rRad d TS w := hdub.symm ▸ huw.trans_lt hH
    have htri : rRad d TS w ≤ max (d w x) (max (d x u) (d u b)) :=
      (distPtSet_le_of_mem hd.isPremetric hb).trans
        ((hd.triangle_max w x b).trans (max_le_max_left _ (hd.triangle_max x u b)))
    have hrhs : max (d w x) (max (d x u) (d u b)) < rRad d TS w :=
      max_lt (hwx.trans_lt hxlt) (max_lt hxu hub)
    exact hrhs.not_ge htri
  have hβw : betaRad d TS w ≤ θ := max_le hr_w hs_w
  by_cases hstab : ∃ x₀ ∈ S, sSupS d TS S x₀ = θ
  · -- Case 2: stabilized tail at θ
    obtain ⟨x₀, hx₀, hsx₀⟩ := hstab
    let S₀ : Set X := {x ∈ S | x = x₀ ∨ ltChain d TS x₀ x}
    have hx₀S₀ : x₀ ∈ S₀ := ⟨hx₀, Or.inl rfl⟩
    have hS₀_rad : ∀ x ∈ S₀, sSupS d TS S x = θ := by
      intro x ⟨hx, h⟩
      refine le_antisymm ?_ (csInf_le hsVals_bdd ⟨x, hx, rfl⟩)
      rcases h with rfl | hlt
      · exact hsx₀.le
      · exact (hs_le_of_lt hx₀ hx hlt).trans_eq hsx₀
    have hS₀_beta : ∀ x ∈ S₀, betaRad d TS x < θ := fun x hx ↦
      (hS₀_rad x hx) ▸ hbeta_lt_sSup hx.1
    have hS₀_dist_w : ∀ x ∈ S₀, d x w ≤ θ ∧ d w x ≤ θ := fun x hx ↦ by
      have hwx := hw x hx.1
      rw [hS₀_rad x hx] at hwx
      exact ⟨hwx.1.trans (by rw [← hS₀_rad x hx]; exact hr_le_s hx.1), hwx.2⟩
    -- Obtain c_* ∈ T w with ∀ x ∈ S₀, d x c_* < θ
    have hcw_ex : ∀ x ∈ S₀, ∃ c ∈ (T w : Set X), d x c < θ := by
      intro x hx
      by_cases hxw : x = w
      · obtain ⟨c, hc, hdc⟩ := (T w).isJoinCompact.exists_distPtSet_eq w
        have hwc : d w c < θ := hdc.symm ▸ (le_max_left _ _).trans_lt (hxw ▸ hS₀_beta x hx)
        exact ⟨c, hc, hxw.symm ▸ hwc⟩
      · have hH : quasiHausdorffDist d (TS x) (TS w) < θ := by
          have hc := hcontr hxw
          have hrhs : max (d x w) (max (sRad d TS x) (rRad d TS w)) ≤ θ :=
            max_le (hS₀_dist_w x hx).1 (max_le ((le_max_right _ _).trans (hS₀_beta x hx).le)
              ((le_max_left _ _).trans hβw))
          exact hc.trans_le hrhs
        obtain ⟨u, hu, hdu⟩ := (T x).isJoinCompact.exists_distPtSet_eq x
        have hxu : d x u < θ := hdu.symm ▸ (le_max_left _ _).trans_lt (hS₀_beta x hx)
        have huw : distPtSet d u (TS w) < θ :=
          (distPtSet_le_quasiHausdorffDist (T x).isBounded (T w).nonempty hu).trans_lt hH
        obtain ⟨c, hc, hduc⟩ := exists_lt_of_distPtSet_lt (T w).nonempty huw
        exact ⟨c, hc, (hd.triangle_max x u c).trans_lt (max_lt hxu hduc)⟩
    have hc_star_ex : ∃ c_star ∈ (T w : Set X), ∀ x ∈ S₀, d x c_star < θ := by
      let F : ↥S₀ → Set (Symmetrized d) := fun x ↦ {q | d x.1 (ofSymm d q) < θ}
      have hclosed : ∀ x : ↥S₀, IsClosed (F x) := fun x ↦ isClosed_symm_dist_lt x.1 θ
      have hfip : ∀ t : Finset ↥S₀, (toSymm d '' (T w : Set X) ∩ ⋂ x ∈ t, F x).Nonempty := by
        intro t
        by_cases ht : t.Nonempty
        · obtain ⟨xmax, _, hxmax⟩ := finset_ltChain_max hSpair (fun x : ↥S₀ ↦ x.1)
            (fun x ↦ x.2.1) t ht
          obtain ⟨c, hc, hxc⟩ := hcw_ex xmax.1 xmax.2
          refine ⟨toSymm d c, mem_image_of_mem (toSymm d) hc, Set.mem_iInter.mpr fun x ↦
            Set.mem_iInter.mpr fun hx ↦ ?_⟩
          simp only [F, Set.mem_ofPred_eq, ofSymm_toSymm]
          rcases hxmax x hx with heq | hlt
          · exact heq ▸ hxc
          · have hdxm : d x.1 xmax.1 < θ := by
              have h1 := lt_of_le_of_lt (le_max_left _ _) hlt
              have h2 : d xmax.1 x.1 ≤ sSupS d TS S x.1 :=
                le_csSup (hsSup_bdd x.1) ⟨xmax.1, xmax.2.1, hlt, rfl⟩
              rw [hS₀_rad x.1 x.2] at h2
              exact h1.trans_le h2
            exact (hd.triangle_max x.1 xmax.1 c).trans_lt (max_lt hdxm hxc)
        · rw [Finset.not_nonempty_iff_eq_empty] at ht
          subst ht
          obtain ⟨c, hc⟩ := (T w).nonempty
          exact ⟨toSymm d c, mem_image_of_mem (toSymm d) hc, by simp⟩
      by_contra! hdisj
      have hdisj' : Disjoint (toSymm d '' (T w : Set X)) (⋂ x : ↥S₀, F x) := by
        rw [Set.disjoint_left]
        intro q hq hqi
        obtain ⟨c, hc, rfl⟩ := hq
        obtain ⟨x, hx, hxc⟩ := hdisj c hc
        exact (not_lt.mpr hxc) (Set.mem_iInter.mp hqi ⟨x, hx⟩)
      obtain ⟨t, ht⟩ := (T w).isCompact.elim_finite_subfamily_closed F hclosed hdisj'
      obtain ⟨q, hq1, hq2⟩ := hfip t
      exact Set.disjoint_left.mp ht hq1 hq2
    obtain ⟨c_star, hc_star, hc_star_lt⟩ := hc_star_ex
    have hwc : d w c_star ≤ θ :=
      (hd.triangle_max w x₀ c_star).trans (max_le (hS₀_dist_w x₀ hx₀S₀).2 (hc_star_lt x₀ hx₀S₀).le)
    have hc_star_ne_w : c_star ≠ w := fun h ↦ hno w (h ▸ hc_star)
    have hr_c : rRad d TS c_star < θ :=
      (rRad_lt_of_mem hcontr hc_star hc_star_ne_w).trans_le
        (max_le hwc ((le_max_right _ _).trans hβw))
    have hcw : d c_star w ≤ θ := by
      by_contra! hlt
      have hs_c : sRad d TS c_star < d c_star w :=
        (sRad_lt_of_mem hcontr hc_star hc_star_ne_w).trans_le
          (max_le le_rfl (((le_max_left _ _).trans hβw).trans hlt.le))
      have hβc : betaRad d TS c_star < d c_star w := max_lt (hr_c.trans hlt) hs_c
      obtain ⟨c', hc'_min, hc'c⟩ := exists_isMinimalBall_in hq hcontr c_star
      have hdc'c : d c' c_star ≤ betaRad d TS c_star :=
        ((mem_doubleBall_iff d TS c_star c').mp hc'c).2
      have hdcc' : d c_star c' ≤ betaRad d TS c_star :=
        ((mem_doubleBall_iff d TS c_star c').mp hc'c).1
      have hβc' : betaRad d TS c' ≤ betaRad d TS c_star :=
        betaRad_le_of_le hcontr le_rfl ((mem_doubleBall_iff_symm d TS c_star c').mp hc'c)
      have hdc'w : d c' w = d c_star w := by
        refine le_antisymm
          ((hd.triangle_max c' c_star w).trans (max_le (hdc'c.trans hβc.le) le_rfl)) ?_
        rcases le_max_iff.mp (hd.triangle_max c_star c' w) with h | h
        · exact False.elim ((hdcc'.trans_lt hβc).not_ge h)
        · exact h
      have hc'x_eq : ∀ x ∈ S₀, d c' x = d c_star w := fun x hx ↦ by
        have h1 : d c' x ≤ max (d c' w) (d w x) := hd.triangle_max c' w x
        have h2 : d c' w ≤ max (d c' x) (d x w) := hd.triangle_max c' x w
        rw [hdc'w] at h1 h2
        refine le_antisymm (h1.trans (max_le le_rfl ((hS₀_dist_w x hx).2.trans hlt.le))) ?_
        rcases le_max_iff.mp h2 with h | h
        · exact h
        · exact False.elim (((hS₀_dist_w x hx).1.trans_lt hlt).not_ge h)
      have h_all_S₀ : ∀ x ∈ S₀, ltChain d TS x c' := fun x hx ↦ by
        have hdx_c' : d x c' < d c' x := by
          rw [hc'x_eq x hx]
          exact (hd.triangle_max x c_star c').trans_lt
            (max_lt ((hc_star_lt x hx).trans hlt) (hdcc'.trans_lt hβc))
        exact max_lt hdx_c' (max_lt ((hS₀_beta x hx).trans hlt |>.trans_eq (hc'x_eq x hx).symm)
          ((hβc'.trans_lt hβc).trans_eq (hc'x_eq x hx).symm))
      refine hnot_ext c' hc'_min fun a ha ↦ ?_
      by_cases ha0 : a = x₀
      · rw [ha0]; exact h_all_S₀ x₀ hx₀S₀
      · rcases hSpair ha hx₀ ha0 with hax₀ | hx₀a
        · exact ltChain_trans hax₀ (h_all_S₀ x₀ hx₀S₀)
        · exact h_all_S₀ a ⟨ha, Or.inr hx₀a⟩
    have hs_c : sRad d TS c_star < θ :=
      (sRad_lt_of_mem hcontr hc_star hc_star_ne_w).trans_le
        (max_le hcw ((le_max_left _ _).trans hβw))
    have hβc : betaRad d TS c_star < θ := max_lt hr_c hs_c
    obtain ⟨c', hc'_min, hc'c⟩ := exists_isMinimalBall_in hq hcontr c_star
    have hc_back_cof : ∃ x₁ ∈ S₀, ∀ y ∈ S₀, ltChain d TS x₁ y → d c_star y < θ := by
      by_contra! hnot
      have h_all_S₀ : ∀ x ∈ S₀, ltChain d TS x c' := by
        intro x hx
        obtain ⟨y, hy, hxy, hcy⟩ := hnot x hx
        have hβc' : betaRad d TS c' ≤ betaRad d TS c_star :=
          betaRad_le_of_le hcontr le_rfl ((mem_doubleBall_iff_symm d TS c_star c').mp hc'c)
        have hdc'c : d c' c_star ≤ betaRad d TS c_star :=
          ((mem_doubleBall_iff d TS c_star c').mp hc'c).2
        have hdcc' : d c_star c' ≤ betaRad d TS c_star :=
          ((mem_doubleBall_iff d TS c_star c').mp hc'c).1
        have hdc'y : θ ≤ d c' y := by
          rcases le_max_iff.mp (hd.triangle_max c_star c' y) with h | h
          · exact False.elim ((hdcc'.trans_lt hβc).not_ge (hcy.trans h))
          · exact hcy.trans h
        have hdyc' : d y c' < d c' y :=
          ((hd.triangle_max y c_star c').trans_lt
            (max_lt (hc_star_lt y hy) (hdcc'.trans_lt hβc))).trans_le hdc'y
        have hyc' : ltChain d TS y c' :=
          max_lt hdyc' (max_lt ((hS₀_beta y hy).trans_le hdc'y)
            ((hβc'.trans_lt hβc).trans_le hdc'y))
        exact ltChain_trans hxy hyc'
      refine hnot_ext c' hc'_min fun a ha ↦ ?_
      by_cases ha0 : a = x₀
      · rw [ha0]; exact h_all_S₀ x₀ hx₀S₀
      · rcases hSpair ha hx₀ ha0 with hax₀ | hx₀a
        · exact ltChain_trans hax₀ (h_all_S₀ x₀ hx₀S₀)
        · exact h_all_S₀ a ⟨ha, Or.inr hx₀a⟩
    obtain ⟨x₁, hx₁, hx₁_lt⟩ := hc_back_cof
    let S₁ : Set X := {y ∈ S₀ | ltChain d TS x₁ y}
    have hx₂_ex : ∃ x₂ ∈ S₁, ∀ y ∈ S₁, ltChain d TS x₂ y → ¬ ltChain d TS y c' := by
      by_contra! hnot
      have h_all_S₀ : ∀ x ∈ S₀, ltChain d TS x c' := by
        intro x hx
        by_cases hxx₁ : x = x₁
        · rw [hxx₁]
          obtain ⟨z, hz, hxz⟩ := hSnomax x₁ hx₁.1
          have hzS₁ : z ∈ S₁ := ⟨⟨hz, Or.inr (by
            rcases hx₁.2 with rfl | h01
            · exact hxz
            · exact ltChain_trans h01 hxz)⟩, hxz⟩
          obtain ⟨y, _, hzy, hyc'⟩ := hnot z hzS₁
          exact ltChain_trans (ltChain_trans hxz hzy) hyc'
        · rcases hSpair hx.1 hx₁.1 hxx₁ with hlt | hlt
          · obtain ⟨z, hz, hxz⟩ := hSnomax x₁ hx₁.1
            have hzS₁ : z ∈ S₁ := ⟨⟨hz, Or.inr (by
              rcases hx₁.2 with rfl | h01
              · exact hxz
              · exact ltChain_trans h01 hxz)⟩, hxz⟩
            obtain ⟨y, _, hzy, hyc'⟩ := hnot z hzS₁
            exact ltChain_trans (ltChain_trans (ltChain_trans hlt hxz) hzy) hyc'
          · obtain ⟨y, _, hxy, hyc'⟩ := hnot x ⟨hx, hlt⟩
            exact ltChain_trans hxy hyc'
      refine hnot_ext c' hc'_min fun a ha ↦ ?_
      by_cases ha0 : a = x₀
      · rw [ha0]; exact h_all_S₀ x₀ hx₀S₀
      · rcases hSpair ha hx₀ ha0 with hax₀ | hx₀a
        · exact ltChain_trans hax₀ (h_all_S₀ x₀ hx₀S₀)
        · exact h_all_S₀ a ⟨ha, Or.inr hx₀a⟩
    obtain ⟨x₂, hx₂, hx₂_not⟩ := hx₂_ex
    let S₂ : Set X := {y ∈ S₁ | ltChain d TS x₂ y}
    have hS₂_sub : S₂ ⊆ S₀ := fun y hy ↦ hy.1.1
    obtain ⟨z_top, hz_top_S, hz_top_lt⟩ := hSnomax x₂ hx₂.1.1
    have hz_top : z_top ∈ S₂ := by
      refine ⟨⟨⟨hz_top_S, Or.inr ?_⟩, ltChain_trans hx₂.2 hz_top_lt⟩, hz_top_lt⟩
      rcases hx₂.1.2 with rfl | h02
      · exact hz_top_lt
      · exact ltChain_trans h02 hz_top_lt
    have hS₂_step : ∀ x ∈ S₂, ∀ t : ℝ, t < θ →
        ∃ y ∈ S₂, ltChain d TS x y ∧ t < d y c_star := by
      intro x hx t ht
      have hcx : d c_star x < θ := hx₁_lt x hx.1.1 hx.1.2
      have hsx : sSupS d TS S x = θ := hS₀_rad x (hS₂_sub hx)
      have hgoal : max t (d c_star x) < sSupS d TS S x := hsx ▸ max_lt ht hcx
      obtain ⟨_, ⟨y, hyS, hxy, rfl⟩, hdy⟩ :=
        exists_lt_of_lt_csSup (by
          obtain ⟨z, hz, hxz⟩ := hSnomax x hx.1.1.1
          exact ⟨d z x, z, hz, hxz, rfl⟩) hgoal
      have hyS₂ : y ∈ S₂ := by
        refine ⟨⟨⟨hyS, Or.inr ?_⟩, ltChain_trans hx.1.2 hxy⟩, ltChain_trans hx.2 hxy⟩
        rcases hx.1.1.2 with rfl | h0x
        · exact hxy
        · exact ltChain_trans h0x hxy
      have hdyc : max t (d c_star x) < d y c_star := by
        rcases le_max_iff.mp (hd.triangle_max y c_star x) with h | h
        · exact hdy.trans_le h
        · exact False.elim ((lt_of_le_of_lt (le_max_right _ _) hdy).not_ge h)
      exact ⟨y, hyS₂, hxy, (le_max_left _ _).trans_lt hdyc⟩
    have hy_witness : ∀ {y}, y ∈ S₂ → betaRad d TS c_star < d y c_star →
        ∃ z' ∈ (T c_star : Set X), d y z' < d y c_star ∧ d y c_star ≤ d z' c_star := by
      intro y hy hdyc
      have hβc' : betaRad d TS c' ≤ betaRad d TS c_star :=
        betaRad_le_of_le hcontr le_rfl ((mem_doubleBall_iff_symm d TS c_star c').mp hc'c)
      have hdc'c : d c' c_star ≤ betaRad d TS c_star :=
        ((mem_doubleBall_iff d TS c_star c').mp hc'c).2
      have hdcc' : d c_star c' ≤ betaRad d TS c_star :=
        ((mem_doubleBall_iff d TS c_star c').mp hc'c).1
      have hβ_lt_max : betaRad d TS y < max (d y c_star) (d c_star y) := by
        set M := max (d y c_star) (d c_star y)
        have hβc_M : betaRad d TS c_star < M := hdyc.trans_le (le_max_left _ _)
        by_contra! hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · have hc_mem : c_star ∈ doubleBall d TS y := by
            rw [mem_doubleBall_iff_symm, symmetrizeDist_apply]
            exact heq.le
          have hbe := betaRad_eq_of_isMinimalBall hcontr (hSmin y hy.1.1.1) hc_mem
          linarith
        · have hsym_lt : symmetrizeDist d y c_star < betaRad d TS y := by
            rwa [symmetrizeDist_apply]
          have hbe := betaRad_eq_of_symm_lt hcontr hsym_lt
          linarith
      have hcy_le : d c_star y ≤ d y c_star := by
        by_contra! hgt
        have hβy_lt : betaRad d TS y < d c_star y := by
          rwa [max_eq_right hgt.le] at hβ_lt_max
        have hβc_lt : betaRad d TS c_star < d c_star y := hdyc.trans hgt
        have hdc'y : d c' y = d c_star y := by
          refine le_antisymm ((hd.triangle_max c' c_star y).trans
            (max_le (hdc'c.trans hβc_lt.le) le_rfl)) ?_
          rcases le_max_iff.mp (hd.triangle_max c_star c' y) with h | h
          · exact False.elim ((hdcc'.trans_lt hβc_lt).not_ge h)
          · exact h
        have hdyc' : d y c' < d c' y := by
          rw [hdc'y]
          exact (hd.triangle_max y c_star c').trans_lt (max_lt hgt (hdcc'.trans_lt hβc_lt))
        have hyc' : ltChain d TS y c' := by
          refine max_lt hdyc' (max_lt (hdc'y ▸ hβy_lt) ?_)
          exact (hβc'.trans_lt hβc_lt).trans_eq hdc'y.symm
        exact hx₂_not y hy.1 hy.2 hyc'
      have hβy_lt : betaRad d TS y < d y c_star := by
        rwa [max_eq_left hcy_le] at hβ_lt_max
      have hne_yc : y ≠ c_star := fun h ↦ by
        subst h
        rw [hd.isPremetric.self] at hdyc
        exact hdyc.not_ge (le_max_of_le_left (distPtSet_nonneg hd.isPremetric _ _))
      have hH : quasiHausdorffDist d (TS y) (TS c_star) < d y c_star := by
        have hc := hcontr hne_yc
        have hmax : max (d y c_star) (max (sRad d TS y) (rRad d TS c_star)) = d y c_star :=
          max_eq_left (max_le ((le_max_right _ _).trans hβy_lt.le)
            ((le_max_left _ _).trans hdyc.le))
        change quasiHausdorffDist d (TS y) (TS c_star) <
            max (d y c_star) (max (sRad d TS y) (rRad d TS c_star)) at hc
        rwa [hmax] at hc
      obtain ⟨u, hu, hdu⟩ := (T y).isJoinCompact.exists_distPtSet_eq y
      have hdyu : d y u < d y c_star := hdu.symm ▸ (le_max_left _ _).trans_lt hβy_lt
      have huc : distPtSet d u (TS c_star) < d y c_star :=
        (distPtSet_le_quasiHausdorffDist (T y).isBounded (T c_star).nonempty hu).trans_lt hH
      obtain ⟨z', hz', hduz'⟩ := exists_lt_of_distPtSet_lt (T c_star).nonempty huc
      have hdyz' : d y z' < d y c_star := (hd.triangle_max y u z').trans_lt (max_lt hdyu hduz')
      have hdz'c : d y c_star ≤ d z' c_star := by
        rcases le_max_iff.mp (hd.triangle_max y z' c_star) with h | h
        · exact False.elim (hdyz'.not_ge h)
        · exact h
      exact ⟨z', hz', hdyz', hdz'c⟩
    let P : Type u := {p : ↥S₂ × ℝ // betaRad d TS c_star < p.2 ∧ p.2 < θ}
    let E : P → Set (Symmetrized d) := fun p ↦
      {q | d p.1.1.1 (ofSymm d q) < θ ∧ p.1.2 ≤ d (ofSymm d q) c_star}
    have hE_closed : ∀ p : P, IsClosed (E p) := fun p ↦
      (isClosed_symm_dist_lt p.1.1.1 θ).inter (isClosed_symm_le_dist c_star p.1.2)
    have hE_fip : ∀ t : Finset P,
        (toSymm d '' (T c_star : Set X) ∩ ⋂ p ∈ t, E p).Nonempty := by
      intro t
      by_cases ht : t.Nonempty
      · obtain ⟨xmax, _, hxmax⟩ := finset_ltChain_max hSpair (fun p : P ↦ p.1.1.1)
          (fun p ↦ p.1.1.2.1.1.1) t ht
        set t' := t.sup' ht fun p ↦ p.1.2
        have ht'_lt : t' < θ := by
          rw [Finset.sup'_lt_iff]
          exact fun p _ ↦ p.2.2
        set r := max (betaRad d TS c_star) t'
        have hr_lt : r < θ := max_lt hβc ht'_lt
        obtain ⟨y, hyS₂, hxmy, hry⟩ := hS₂_step xmax.1.1.1 xmax.1.1.2 r hr_lt
        have hdyc_gt : betaRad d TS c_star < d y c_star := (le_max_left _ _).trans_lt hry
        have hdyc_le : d y c_star ≤ θ :=
          (hd.triangle_max y w c_star).trans (max_le (hS₀_dist_w y (hS₂_sub hyS₂)).1 hwc)
        obtain ⟨z', hz', hdyz', hdz'c⟩ := hy_witness hyS₂ hdyc_gt
        refine ⟨toSymm d z', mem_image_of_mem (toSymm d) hz', Set.mem_iInter.mpr fun p ↦
          Set.mem_iInter.mpr fun hp ↦ ?_⟩
        simp only [E, Set.mem_ofPred_eq, ofSymm_toSymm]
        have hpy : ltChain d TS p.1.1.1 y := by
          rcases hxmax p hp with heq | hlt
          · exact heq ▸ hxmy
          · exact ltChain_trans hlt hxmy
        have hdpy : d p.1.1.1 y < θ := by
          have h1 := lt_of_le_of_lt (le_max_left _ _) hpy
          have h2 : d y p.1.1.1 ≤ sSupS d TS S p.1.1.1 :=
            le_csSup (hsSup_bdd p.1.1.1) ⟨y, hyS₂.1.1.1, hpy, rfl⟩
          rw [hS₀_rad p.1.1.1 (hS₂_sub p.1.1.2)] at h2
          exact h1.trans_le h2
        have hdpz' : d p.1.1.1 z' < θ :=
          (hd.triangle_max p.1.1.1 y z').trans_lt (max_lt hdpy (hdyz'.trans_le hdyc_le))
        have htp : p.1.2 ≤ d z' c_star :=
          ((Finset.le_sup' (fun q : P ↦ q.1.2) hp).trans (le_max_right _ _)).trans
            (hry.le.trans hdz'c)
        exact ⟨hdpz', htp⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at ht
        subst ht
        obtain ⟨c, hc⟩ := (T c_star).nonempty
        exact ⟨toSymm d c, mem_image_of_mem (toSymm d) hc, by simp⟩
    have hy_star_ex : ∃ y_star ∈ (T c_star : Set X), ∀ p : P, toSymm d y_star ∈ E p := by
      by_contra! hdisj
      have hdisj' : Disjoint (toSymm d '' (T c_star : Set X)) (⋂ p : P, E p) := by
        rw [Set.disjoint_left]
        intro q hq hqi
        obtain ⟨c, hc, rfl⟩ := hq
        obtain ⟨p, hp⟩ := hdisj c hc
        exact hp (Set.mem_iInter.mp hqi p)
      obtain ⟨t, ht⟩ := (T c_star).isCompact.elim_finite_subfamily_closed E hE_closed hdisj'
      obtain ⟨q, hq1, hq2⟩ := hE_fip t
      exact Set.disjoint_left.mp ht hq1 hq2
    obtain ⟨y_star, hy_star, hy_star_mem⟩ := hy_star_ex
    have hy_star_lt : ∀ x ∈ S₂, d x y_star < θ := fun x hx ↦ by
      let r := (betaRad d TS c_star + θ) / 2
      have hr1 : betaRad d TS c_star < r := by dsimp [r]; linarith
      have hr2 : r < θ := by dsimp [r]; linarith
      simpa [E] using (hy_star_mem ⟨(⟨x, hx⟩, r), hr1, hr2⟩).1
    have hθ_le_yc : θ ≤ d y_star c_star := by
      by_contra! hlt
      let r := (max (betaRad d TS c_star) (d y_star c_star) + θ) / 2
      have hmax_lt : max (betaRad d TS c_star) (d y_star c_star) < θ := max_lt hβc hlt
      have hr1 : betaRad d TS c_star < r :=
        (le_max_left _ (d y_star c_star)).trans_lt (by dsimp [r]; linarith)
      have hr2 : r < θ := by dsimp [r]; linarith
      have hr3 : r ≤ d y_star c_star := by
        simpa [E] using (hy_star_mem ⟨(⟨z_top, hz_top⟩, r), hr1, hr2⟩).2
      have hle_max : d y_star c_star ≤ max (betaRad d TS c_star) (d y_star c_star) :=
        le_max_right _ _
      dsimp [r] at hr3
      linarith
    have hcy_star_lt : d c_star y_star < θ :=
      (hd.triangle_max c_star z_top y_star).trans_lt
        (max_lt (hx₁_lt z_top hz_top.1.1 hz_top.1.2) (hy_star_lt z_top hz_top))
    have hy_star_ne_c : y_star ≠ c_star := fun h ↦ by
      rw [h, hd.isPremetric.self] at hθ_le_yc
      exact hθ_pos.not_ge hθ_le_yc
    have hr_y_star : rRad d TS y_star < d y_star c_star :=
      (rRad_lt_of_mem hcontr hy_star hy_star_ne_c).trans_le
        (max_le (hcy_star_lt.le.trans hθ_le_yc) (((le_max_right _ _).trans hβc.le).trans hθ_le_yc))
    have hs_y_star : sRad d TS y_star < d y_star c_star := by
      have hlt := sRad_lt_of_mem hcontr hy_star hy_star_ne_c
      have hmax : max (d y_star c_star) (rRad d TS c_star) = d y_star c_star :=
        max_eq_left (((le_max_left _ _).trans hβc.le).trans hθ_le_yc)
      rwa [hmax] at hlt
    have hβy_star : betaRad d TS y_star < d y_star c_star := max_lt hr_y_star hs_y_star
    obtain ⟨y'_, hy'__min, hy'_y⟩ := exists_isMinimalBall_in hq hcontr y_star
    have hβy'_ : betaRad d TS y'_ ≤ betaRad d TS y_star :=
      betaRad_le_of_le hcontr le_rfl ((mem_doubleBall_iff_symm d TS y_star y'_).mp hy'_y)
    have hdy'_y : d y'_ y_star ≤ betaRad d TS y_star :=
      ((mem_doubleBall_iff d TS y_star y'_).mp hy'_y).2
    have hdyy'_ : d y_star y'_ ≤ betaRad d TS y_star :=
      ((mem_doubleBall_iff d TS y_star y'_).mp hy'_y).1
    have hdy'_c : d y'_ c_star = d y_star c_star := by
      refine le_antisymm ((hd.triangle_max y'_ y_star c_star).trans
        (max_le (hdy'_y.trans hβy_star.le) le_rfl)) ?_
      rcases le_max_iff.mp (hd.triangle_max y_star y'_ c_star) with h | h
      · exact False.elim ((hdyy'_.trans_lt hβy_star).not_ge h)
      · exact h
    have h_all_S₂ : ∀ x ∈ S₂, ltChain d TS x y'_ := fun x hx ↦ by
      have hdcx : d c_star x < d y'_ c_star :=
        (hx₁_lt x hx.1.1 hx.1.2).trans_le (hθ_le_yc.trans_eq hdy'_c.symm)
      have hdxc : d x c_star < d y'_ c_star :=
        (hc_star_lt x hx.1.1).trans_le (hθ_le_yc.trans_eq hdy'_c.symm)
      have hdy'_x : d y'_ x = d y'_ c_star := by
        refine le_antisymm ((hd.triangle_max y'_ c_star x).trans (max_le le_rfl hdcx.le)) ?_
        rcases le_max_iff.mp (hd.triangle_max y'_ x c_star) with h | h
        · exact h
        · exact False.elim (hdxc.not_ge h)
      have hdxy'_ : d x y'_ < d y'_ x := by
        rw [hdy'_x, hdy'_c]
        exact (hd.triangle_max x y_star y'_).trans_lt
          (max_lt ((hy_star_lt x hx).trans_le hθ_le_yc) (hdyy'_.trans_lt hβy_star))
      exact max_lt hdxy'_ (max_lt ((hS₀_beta x (hS₂_sub hx)).trans_le (hθ_le_yc.trans_eq
        (hdy'_c.symm.trans hdy'_x.symm))) ((hβy'_.trans_lt hβy_star).trans_eq
          (hdy'_c.symm.trans hdy'_x.symm)))
    refine hnot_ext y'_ hy'__min fun a ha ↦ ?_
    by_cases haz : a = z_top
    · rw [haz]; exact h_all_S₂ z_top hz_top
    · rcases hSpair ha hz_top.1.1.1 haz with haz_lt | hza_lt
      · exact ltChain_trans haz_lt (h_all_S₂ z_top hz_top)
      · refine h_all_S₂ a ⟨⟨⟨ha, Or.inr ?_⟩, ltChain_trans hz_top.1.2 hza_lt⟩,
          ltChain_trans hz_top.2 hza_lt⟩
        rcases hz_top.1.1.2 with rfl | h0z
        · exact hza_lt
        · exact ltChain_trans h0z hza_lt
  · -- Case 1: ∀ x ∈ S, θ < sSupS x
    push Not at hstab
    have hθ_lt_s : ∀ x ∈ S, θ < sSupS d TS S x := fun x hx ↦
      lt_of_le_of_ne (csInf_le hsVals_bdd ⟨x, hx, rfl⟩) (Ne.symm (hstab x hx))
    have hdw_eq : ∀ x ∈ S, d w x = sSupS d TS S x := by
      intro x hx
      refine le_antisymm (hw x hx).2 ?_
      by_contra! hlt
      set t := max θ (d w x)
      have ht_lt : t < sSupS d TS S x := max_lt (hθ_lt_s x hx) hlt
      obtain ⟨_, ⟨y₁, hy₁, hxy₁, rfl⟩, hdy₁⟩ :=
        exists_lt_of_lt_csSup (by
          obtain ⟨z, hz, hxz⟩ := hSnomax x hx
          exact ⟨d z x, z, hz, hxz, rfl⟩) ht_lt
      have hθ_lt_y₁ : θ < d y₁ x := (le_max_left _ _).trans_lt hdy₁
      obtain ⟨_, ⟨y₂, hy₂, rfl⟩, hy₂_lt⟩ := exists_lt_of_csInf_lt hsVals_ne hθ_lt_y₁
      have hy_ex : ∃ y ∈ S, ltChain d TS x y ∧ d w x < d y x ∧ sSupS d TS S y < d y x := by
        by_cases h12 : y₁ = y₂
        · subst h12
          exact ⟨y₁, hy₁, hxy₁, (le_max_right _ _).trans_lt hdy₁, hy₂_lt⟩
        · rcases hSpair hy₁ hy₂ h12 with hlt12 | hlt21
          · have hbm : d y₁ x ≤ d y₂ x := (le_max_right _ _).trans (ltChain_back_mono hxy₁ hlt12)
            exact ⟨y₂, hy₂, ltChain_trans hxy₁ hlt12,
              ((le_max_right _ _).trans_lt hdy₁).trans_le hbm, hy₂_lt.trans_le hbm⟩
          · exact ⟨y₁, hy₁, hxy₁, (le_max_right _ _).trans_lt hdy₁,
              (hs_le_of_lt hy₂ hy₁ hlt21).trans_lt hy₂_lt⟩
      obtain ⟨y, hy, _, hdw_lt, hsy_lt⟩ := hy_ex
      have hdyw : d y w < d y x := ((hw y hy).1.trans (hr_le_s hy)).trans_lt hsy_lt
      have htri : d y x ≤ max (d y w) (d w x) := hd.triangle_max y w x
      exact (max_lt hdyw hdw_lt).not_ge htri
    have hdxw_lt : ∀ x ∈ S, d x w < sSupS d TS S x := fun x hx ↦ by
      obtain ⟨_, ⟨z, hz, rfl⟩, hz_lt⟩ := exists_lt_of_csInf_lt hsVals_ne (hθ_lt_s x hx)
      have hxz_ne : x ≠ z := fun h ↦ hz_lt.ne (h ▸ rfl)
      have hxz : ltChain d TS x z := by
        rcases hSpair hx hz hxz_ne with h | h
        · exact h
        · exact False.elim (hz_lt.not_ge (hs_le_of_lt hz hx h))
      have hdxz : d x z < sSupS d TS S x :=
        (lt_of_le_of_lt (le_max_left _ _) hxz).trans_le (le_csSup (hsSup_bdd x) ⟨z, hz, hxz, rfl⟩)
      have hdzw : d z w < sSupS d TS S x := ((hw z hz).1.trans (hr_le_s hz)).trans_lt hz_lt
      exact (hd.triangle_max x z w).trans_lt (max_lt hdxz hdzw)
    obtain ⟨w', hw'_min, hw'w⟩ := exists_isMinimalBall_in hq hcontr w
    have hβw' : betaRad d TS w' ≤ betaRad d TS w :=
      betaRad_le_of_le hcontr le_rfl ((mem_doubleBall_iff_symm d TS w w').mp hw'w)
    have hdw'w : d w' w ≤ betaRad d TS w := ((mem_doubleBall_iff d TS w w').mp hw'w).2
    have hdww' : d w w' ≤ betaRad d TS w := ((mem_doubleBall_iff d TS w w').mp hw'w).1
    refine hnot_ext w' hw'_min fun x hx ↦ ?_
    have hβw_x : betaRad d TS w < d w x := (hβw.trans_lt (hθ_lt_s x hx)).trans_eq (hdw_eq x hx).symm
    have hdw'x : d w' x = d w x := by
      refine le_antisymm ((hd.triangle_max w' w x).trans (max_le (hdw'w.trans hβw_x.le) le_rfl)) ?_
      rcases le_max_iff.mp (hd.triangle_max w w' x) with h | h
      · exact False.elim ((hdww'.trans_lt hβw_x).not_ge h)
      · exact h
    have hdxw' : d x w' < d w' x := by
      rw [hdw'x]
      exact (hd.triangle_max x w w').trans_lt
        (max_lt ((hdxw_lt x hx).trans_eq (hdw_eq x hx).symm) (hdww'.trans_lt hβw_x))
    exact max_lt hdxw' (max_lt ((hbeta_lt_sSup hx).trans_eq (hdw_eq x hx).symm |>.trans_eq
      hdw'x.symm) ((hβw'.trans_lt hβw_x).trans_eq hdw'x.symm))

/-- **Theorem 4.2** (`main.tex:237-239`, repaired) and **Remark 4.5** (`main.tex:364`):
every joincompact-valued `IsMultiAgyingiContraction` on a $q$-spherically complete
$T_0$-ultra-quasi-metric space admits a fixed point $x \in T x$, without assuming
`IsSymmAttainableRadius`. -/
theorem multivalued_agyingi_fixedPt_repaired {d : X → X → ℝ} [hd : IsT0UltraQuasiMetric d]
    {T : X → JoinCompacts d} (hq : IsQSphericallyComplete d)
    (hcontr : IsMultiAgyingiContraction d (fun x ↦ (T x : Set X))) :
    ∃ x : X, x ∈ (T x : Set X) := by
  obtain ⟨x₀⟩ := hq.nonempty
  set TS : X → Set X := fun x ↦ (T x : Set X)
  have hImg_compact : IsCompact ((fun a ↦ symmetrizeDist d x₀ a) '' TS x₀) := by
    have hcomp : IsCompact ((fun p : Symmetrized d ↦ dist (toSymm d x₀) p) ''
        (toSymm d '' TS x₀)) :=
      (T x₀).isCompact.image (continuous_const.dist continuous_id)
    simpa [Set.image_image, dist_toSymm] using hcomp
  have hBddR₀ : BddAbove ((fun a ↦ symmetrizeDist d x₀ a) '' TS x₀) := hImg_compact.bddAbove
  set R₀ := sSup ((fun a ↦ symmetrizeDist d x₀ a) '' TS x₀)
  have hT_x₀_le : ∀ a ∈ TS x₀, symmetrizeDist d x₀ a ≤ R₀ := fun a ha ↦
    le_csSup hBddR₀ ⟨a, ha, rfl⟩
  have hR₀_nonneg : 0 ≤ R₀ := by
    obtain ⟨a₀, ha₀⟩ := (T x₀).nonempty
    exact (le_trans (hd.isPremetric.nonneg x₀ a₀) (le_symmetrizeDist_left d x₀ a₀)).trans
      (hT_x₀_le a₀ ha₀)
  have hβx₀ : betaRad d TS x₀ ≤ R₀ := by
    obtain ⟨a₀, ha₀⟩ := (T x₀).nonempty
    have hr := (distPtSet_le_of_mem hd.isPremetric ha₀).trans
      ((le_symmetrizeDist_left d x₀ a₀).trans (hT_x₀_le a₀ ha₀))
    have hs := (distSetPt_le_of_mem hd.isPremetric ha₀).trans
      ((le_symmetrizeDist_right d x₀ a₀).trans (hT_x₀_le a₀ ha₀))
    exact max_le hr hs
  let A : Set X := {x : X | symmetrizeDist d x₀ x ≤ R₀}
  have hA_closed : ∀ x ∈ A, TS x ⊆ A := by
    intro x hx y hy
    change symmetrizeDist d x₀ x ≤ R₀ at hx
    change symmetrizeDist d x₀ y ≤ R₀
    by_cases hxx₀ : x = x₀
    · subst hxx₀; exact hT_x₀_le y hy
    · have hβx : betaRad d TS x ≤ R₀ := betaRad_le_of_le hcontr hβx₀ hx
      have hH_xx₀ : quasiHausdorffDist d (TS x) (TS x₀) < R₀ := by
        have hc := hcontr hxx₀
        have hrhs : max (d x x₀) (max (sRad d TS x) (rRad d TS x₀)) ≤ R₀ :=
          max_le ((le_symmetrizeDist_right d x₀ x).trans hx)
            (max_le ((le_max_right _ _).trans hβx) ((le_max_left _ _).trans hβx₀))
        exact hc.trans_le hrhs
      have hH_x₀x : quasiHausdorffDist d (TS x₀) (TS x) < R₀ := by
        have hc := hcontr (Ne.symm hxx₀)
        have hrhs : max (d x₀ x) (max (sRad d TS x₀) (rRad d TS x)) ≤ R₀ :=
          max_le ((le_symmetrizeDist_left d x₀ x).trans hx)
            (max_le ((le_max_right _ _).trans hβx₀) ((le_max_left _ _).trans hβx))
        exact hc.trans_le hrhs
      have hyx₀ : d y x₀ ≤ R₀ := by
        have hdist : distPtSet d y (TS x₀) < R₀ :=
          (distPtSet_le_quasiHausdorffDist (T x).isBounded (T x₀).nonempty hy).trans_lt hH_xx₀
        obtain ⟨a, ha, hya⟩ := exists_lt_of_distPtSet_lt (T x₀).nonempty hdist
        exact (hd.triangle_max y a x₀).trans
          (max_le hya.le ((le_symmetrizeDist_right d x₀ a).trans (hT_x₀_le a ha)))
      have hx₀y : d x₀ y ≤ R₀ := by
        obtain ⟨b, hb, hby⟩ := (T x₀).isJoinCompact.exists_distSetPt_eq y
        have hdist : d b y < R₀ :=
          hby.symm ▸ (distSetPt_le_quasiHausdorffDist (T x₀).nonempty
            (T x).isBounded hy).trans_lt hH_x₀x
        exact (hd.triangle_max x₀ b y).trans
          (max_le ((le_symmetrizeDist_left d x₀ b).trans (hT_x₀_le b hb)) hdist.le)
      rw [symmetrizeDist_apply]
      exact max_le hx₀y hyx₀
  let dA : ↥A → ↥A → ℝ := restrictQuasiMetric d A
  have hqA : IsQSphericallyComplete dA := by
    intro I x r s ⟨hr, hs, hcompat⟩
    let x' : Option I → X := fun o ↦ match o with | none => x₀ | some i => (x i).1
    let r' : Option I → ℝ := fun o ↦ match o with | none => R₀ | some i => r i
    let s' : Option I → ℝ := fun o ↦ match o with | none => R₀ | some i => s i
    have hr' : ∀ o, 0 ≤ r' o := fun o ↦ match o with | none => hR₀_nonneg | some i => hr i
    have hs' : ∀ o, 0 ≤ s' o := fun o ↦ match o with | none => hR₀_nonneg | some i => hs i
    have hcompat' : ∀ o₁ o₂, d (x' o₁) (x' o₂) ≤ max (r' o₁) (s' o₂) := by
      rintro (i | i) (j | j)
      · rw [hd.isPremetric.self]; exact le_max_of_le_left hR₀_nonneg
      · exact ((le_symmetrizeDist_left d x₀ (x j).1).trans (x j).2).trans (le_max_left _ _)
      · exact ((le_symmetrizeDist_right d x₀ (x i).1).trans (x i).2).trans (le_max_right _ _)
      · exact hcompat i j
    obtain ⟨w, hw⟩ := hq.iInter_nonempty x' r' s' hr' hs' hcompat'
    have hwA : w ∈ A := by
      have h0 := Set.mem_iInter.mp hw none
      simp only [Set.mem_inter_iff, mem_closedForwardBall, mem_closedBackwardBall, x', r', s'] at h0
      change symmetrizeDist d x₀ w ≤ R₀
      rw [symmetrizeDist_apply]
      exact max_le h0.1 h0.2
    refine ⟨⟨w, hwA⟩, Set.mem_iInter.mpr fun i ↦ ?_⟩
    have hi := Set.mem_iInter.mp hw (some i)
    simpa [Set.mem_inter_iff, mem_closedForwardBall, mem_closedBackwardBall,
      restrictQuasiMetric_apply, dA, x', r', s'] using hi
  have hbddA : ∃ D : ℝ, ∀ u v : ↥A, dA u v ≤ D := ⟨R₀, fun u v ↦
    (hd.triangle_max u.1 x₀ v.1).trans
      (max_le ((le_symmetrizeDist_right d x₀ u.1).trans u.2)
        ((le_symmetrizeDist_left d x₀ v.1).trans v.2))⟩
  let TA : ↥A → JoinCompacts dA := fun x ↦
    ⟨Subtype.val ⁻¹' TS x.1, by
      refine ⟨?_, ?_⟩
      · obtain ⟨y, hy⟩ := (T x.1).nonempty
        exact ⟨⟨y, hA_closed x.1 x.2 hy⟩, hy⟩
      · let ι : Symmetrized dA → Symmetrized d := fun q ↦ toSymm d (ofSymm dA q).1
        have hι : Isometry ι := Isometry.of_dist_eq fun q₁ q₂ ↦ by
          rw [dist_toSymm, dist_symmetrized_def]
          simp only [symmetrizeDist_apply, restrictQuasiMetric_apply, dA]
        have himg : ι '' (toSymm dA '' (Subtype.val ⁻¹' TS x.1)) = toSymm d '' TS x.1 := by
          ext q
          constructor
          · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
            exact ⟨a.1, ha, rfl⟩
          · rintro ⟨a, ha, rfl⟩
            exact ⟨toSymm dA ⟨a, hA_closed x.1 x.2 ha⟩,
              mem_image_of_mem (toSymm dA) ha, rfl⟩
        rw [(Isometry.isUniformInducing hι).isInducing.isCompact_iff, himg]
        exact (T x.1).isCompact⟩
  have hdPt : ∀ u v : ↥A, distPtSet dA u (TA v : Set ↥A) = distPtSet d u.1 (TS v.1) := by
    intro u v
    refine le_antisymm ?_ ?_
    · obtain ⟨b, hb, hdb⟩ := (T v.1).isJoinCompact.exists_distPtSet_eq u.1
      exact (distPtSet_le_of_mem (IsT0QuasiMetric.isPremetric dA)
        (show (⟨b, hA_closed v.1 v.2 hb⟩ : ↥A) ∈ (TA v : Set ↥A) from hb)).trans_eq hdb
    · obtain ⟨b, hb, hdb⟩ := (TA v).isJoinCompact.exists_distPtSet_eq u
      exact (distPtSet_le_of_mem hd.isPremetric (show b.1 ∈ TS v.1 from hb)).trans_eq hdb
  have hdSet : ∀ u v : ↥A, distSetPt dA (TA u : Set ↥A) v = distSetPt d (TS u.1) v.1 := by
    intro u v
    refine le_antisymm ?_ ?_
    · obtain ⟨a, ha, hda⟩ := (T u.1).isJoinCompact.exists_distSetPt_eq v.1
      exact (distSetPt_le_of_mem (IsT0QuasiMetric.isPremetric dA)
        (show (⟨a, hA_closed u.1 u.2 ha⟩ : ↥A) ∈ (TA u : Set ↥A) from ha)).trans_eq hda
    · obtain ⟨a, ha, hda⟩ := (TA u).isJoinCompact.exists_distSetPt_eq v
      exact (distSetPt_le_of_mem hd.isPremetric (show a.1 ∈ TS u.1 from ha)).trans_eq hda
  have hcontrA : IsMultiAgyingiContraction dA (fun x ↦ (TA x : Set ↥A)) := by
    intro x y hxy
    have hH_le : quasiHausdorffDist dA (TA x : Set ↥A) (TA y : Set ↥A) ≤
        quasiHausdorffDist d (TS x.1) (TS y.1) := by
      refine quasiHausdorffDist_le_of_forall (TA x).nonempty (TA y).nonempty
        (fun a ha ↦ ?_) (fun b hb ↦ ?_)
      · rw [hdPt]
        exact distPtSet_le_quasiHausdorffDist (T x.1).isBounded (T y.1).nonempty ha
      · rw [hdSet]
        exact distSetPt_le_quasiHausdorffDist (T x.1).nonempty (T y.1).isBounded hb
    have hne_val : x.1 ≠ y.1 := Subtype.coe_ne_coe.mpr hxy
    have hc := hcontr hne_val
    rw [← hdSet x x, ← hdPt y y] at hc
    exact hH_le.trans_lt hc
  obtain ⟨⟨z, _⟩, hz⟩ := exists_fixedPt_of_bdd hqA hbddA hcontrA
  exact ⟨z, hz⟩

end MultiValuedFixedPt

end Papers.arxiv_1412_1362
