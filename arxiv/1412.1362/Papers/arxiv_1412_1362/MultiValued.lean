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
import Papers.arxiv_1412_1362.MultiValuedFixedPt

/-!
# Multi-Valued Coincidence and Common Fixed Point Theorems for `arXiv:1412.1362v1`

This module formalizes the multi-valued coincidence and common fixed point results of Collins
Amburo Agyingi and Yaé Ulrich Gaba, *Common Coupled Fixed Point Theorems for Maps in a
$T_0$-ultra-quasi-metric Space* (`arXiv:1412.1362v1`), under the distinctness guard $x \ne y$,
$q$-spherical completeness of $(f(X), d|_{f(X)})$, and coincidence-restricted Rao–Kishore separation
(`IsRaoCoincidenceSeparation`), without requiring `IsSymmAttainableRadius`.

## Main declarations

- `multivalued_coincidence_repaired`: existence of a coincidence point $f z \in T z$, proved by
  reduction to `multivalued_agyingi_fixedPt_repaired` on $f(X)$.
- `multivalued_commonFixedPt_and_unique_of_coincidence`: common fixed point and uniqueness from a
  coincidence point, `IsRaoCoincidenceSeparation`, and coincidental commutativity.
- `multivalued_jungck_repaired`, `multivalued_jungck_of_surjective`: full multi-valued Jungck-type
  theorem and its surjective specialization.
- `multiValued_hypotheses_nonvacuous`: joint non-vacuity witness on Bonsangue's space.

## Source correspondence

- `main.tex` (`arXiv:1412.1362v1`): Theorem 4.4 (L243–362).

## Formalization Notes

See `README.md` (`## Formalization Notes`) for discrepancies in the
literal `0 < min` guard, range $q$-spherical completeness, non-uniqueness in Theorem 4.2, $T_0$
separation on $2^X_j$ (Definition 4.1), the intermediate symmetrized radius-attainment inequality
(`main.tex:277, 312`), the concluding equality $z = f^2 z$, and unrestricted Equation (8).
-/

public section

open Filter Function Set Metric PaperLib.Metric
open scoped NNReal

namespace Papers.arxiv_1412_1362

section MultiValued

universe u

variable {X : Type u}

/-- **Theorem 4.4 (coincidence part)** (`main.tex:243-328`, repaired): If $(f(X), d|_{f(X)})$
is $q$-spherically complete, $T x \subseteq f(X)$ for all $x$, and $f, T$ satisfy
`IsMultiJungckContraction` ($x \ne y$), then there exists a coincidence point $z \in X$ with
$f z \in T z$. -/
theorem multivalued_coincidence_repaired {d : X → X → ℝ} [hd : IsT0UltraQuasiMetric d]
    {f : X → X} {T : X → JoinCompacts d}
    (hqf : IsQSphericallyComplete (restrictQuasiMetric d (Set.range f)))
    (hrange : ∀ x : X, (T x : Set X) ⊆ Set.range f)
    (hcontr : IsMultiJungckContraction d f (fun x ↦ (T x : Set X))) :
    ∃ z : X, f z ∈ (T z : Set X) := by
  let Y := Set.range f
  let dY : Y → Y → ℝ := restrictQuasiMetric d Y
  have hsec : ∀ y : Y, ∃ x : X, f x = y.1 := fun y ↦ y.2
  choose s hs using hsec
  let TY : Y → JoinCompacts dY := fun y ↦
    ⟨Subtype.val ⁻¹' (T (s y) : Set X), by
      refine ⟨?_, ?_⟩
      · obtain ⟨a, ha⟩ := (T (s y)).nonempty
        exact ⟨⟨a, hrange (s y) ha⟩, ha⟩
      · let ι : Symmetrized dY → Symmetrized d := fun q ↦ toSymm d (ofSymm dY q).1
        have hι : Isometry ι := Isometry.of_dist_eq fun q₁ q₂ ↦ by
          rw [dist_toSymm, dist_symmetrized_def]
          simp only [symmetrizeDist_apply, restrictQuasiMetric_apply, dY]
        have himg : ι '' (toSymm dY '' (Subtype.val ⁻¹' (T (s y) : Set X))) =
            toSymm d '' (T (s y) : Set X) := by
          ext q
          constructor
          · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
            exact ⟨a.1, ha, rfl⟩
          · rintro ⟨a, ha, rfl⟩
            exact ⟨toSymm dY ⟨a, hrange (s y) ha⟩,
              mem_image_of_mem (toSymm dY) ha, rfl⟩
        rw [(Isometry.isUniformInducing hι).isInducing.isCompact_iff, himg]
        exact (T (s y)).isCompact⟩
  have hdPt : ∀ y₁ y₂ : Y,
      distPtSet dY y₁ (TY y₂ : Set Y) = distPtSet d y₁.1 (T (s y₂) : Set X) := by
    intro y₁ y₂
    refine le_antisymm ?_ ?_
    · obtain ⟨b, hb, hdb⟩ := (T (s y₂)).isJoinCompact.exists_distPtSet_eq y₁.1
      exact (distPtSet_le_of_mem (IsT0QuasiMetric.isPremetric dY)
        (show (⟨b, hrange (s y₂) hb⟩ : Y) ∈ (TY y₂ : Set Y) from hb)).trans_eq hdb
    · obtain ⟨b, hb, hdb⟩ := (TY y₂).isJoinCompact.exists_distPtSet_eq y₁
      exact (distPtSet_le_of_mem hd.isPremetric
        (show b.1 ∈ (T (s y₂) : Set X) from hb)).trans_eq hdb
  have hdSet : ∀ y₁ y₂ : Y,
      distSetPt dY (TY y₁ : Set Y) y₂ = distSetPt d (T (s y₁) : Set X) y₂.1 := by
    intro y₁ y₂
    refine le_antisymm ?_ ?_
    · obtain ⟨a, ha, hda⟩ := (T (s y₁)).isJoinCompact.exists_distSetPt_eq y₂.1
      exact (distSetPt_le_of_mem (IsT0QuasiMetric.isPremetric dY)
        (show (⟨a, hrange (s y₁) ha⟩ : Y) ∈ (TY y₁ : Set Y) from ha)).trans_eq hda
    · obtain ⟨a, ha, hda⟩ := (TY y₁).isJoinCompact.exists_distSetPt_eq y₂
      exact (distSetPt_le_of_mem hd.isPremetric
        (show a.1 ∈ (T (s y₁) : Set X) from ha)).trans_eq hda
  have hcontrY : IsMultiAgyingiContraction dY (fun y ↦ (TY y : Set Y)) := by
    intro y₁ y₂ hy
    have hH_le : quasiHausdorffDist dY (TY y₁ : Set Y) (TY y₂ : Set Y) ≤
        quasiHausdorffDist d (T (s y₁) : Set X) (T (s y₂) : Set X) := by
      refine quasiHausdorffDist_le_of_forall (TY y₁).nonempty (TY y₂).nonempty
        (fun a ha ↦ ?_) (fun b hb ↦ ?_)
      · rw [hdPt]
        exact distPtSet_le_quasiHausdorffDist (T (s y₁)).isBounded (T (s y₂)).nonempty ha
      · rw [hdSet]
        exact distSetPt_le_quasiHausdorffDist (T (s y₁)).nonempty (T (s y₂)).isBounded hb
    have hs_ne : s y₁ ≠ s y₂ := fun h ↦
      hy (Subtype.ext (by rw [← hs y₁, ← hs y₂, h]))
    have hc := hcontr hs_ne
    rw [hs y₁, hs y₂, ← hdSet y₁ y₁, ← hdPt y₂ y₂] at hc
    exact hH_le.trans_lt hc
  obtain ⟨y, hy⟩ := multivalued_agyingi_fixedPt_repaired hqf hcontrY
  exact ⟨s y, (hs y).symm ▸ hy⟩

/-- **Theorem 4.4 (common fixed point and uniqueness)** (`main.tex:252-260, 330-360`): From a
coincidence point $f z \in T z$, `IsMultiJungckContraction` ($x \ne y$), coincidence-restricted
separation `IsRaoCoincidenceSeparation`, and coincidental commutativity at $z$, conclude
$f z = z = f(f z) \in T(f z)$ and that $f z$ is the unique common fixed point of $f$ and $T$. -/
theorem multivalued_commonFixedPt_and_unique_of_coincidence {d : X → X → ℝ}
    [hd : IsT0UltraQuasiMetric d] {f : X → X} {T : X → JoinCompacts d}
    (hcontr : IsMultiJungckContraction d f (fun x ↦ (T x : Set X)))
    (hrao : IsRaoCoincidenceSeparation d f (fun x ↦ (T x : Set X))) {z : X}
    (hcoin : f z ∈ (T z : Set X))
    (hcomm : IsMultiCoincidentallyCommutingAt f (fun x ↦ (T x : Set X)) z) :
    f z = z ∧ f (f z) = f z ∧ f z ∈ (T (f z) : Set X) ∧
      ∀ w : X, f w = w → w ∈ (T w : Set X) → w = f z := by
  have hffzTfz : f (f z) ∈ (T (f z) : Set X) := hcomm hcoin ⟨f z, hcoin, rfl⟩
  have hffz : f (f z) = f z := by
    have hsym : symmetrizeDist d (f (f z)) (f z) ≤
        min (quasiHausdorffDist d (T (f z)) (T (f z)))
          (quasiHausdorffDist d (T (f z)) (T (f z))) :=
      hrao (x := z) (u := f z) hcoin hffzTfz
    rw [quasiHausdorffDist_self hd.isPremetric (T (f z)).nonempty, min_self] at hsym
    exact IsT0QuasiMetric.eq_of_eq_zero
      (le_antisymm ((le_symmetrizeDist_left d _ _).trans hsym) (hd.isPremetric.nonneg _ _))
      (le_antisymm ((le_symmetrizeDist_right d _ _).trans hsym) (hd.isPremetric.nonneg _ _))
  have hfzTfz : f z ∈ (T (f z) : Set X) := by rwa [hffz] at hffzTfz
  have hfz_eq_z : f z = z := by
    by_contra hne
    have hcontr_z := hcontr (Ne.symm hne)
    rw [hffz, distSetPt_eq_zero_of_mem hd.isPremetric hcoin,
      distPtSet_eq_zero_of_mem hd.isPremetric hfzTfz, IsT0QuasiMetric.self d (f z),
      max_self, max_self] at hcontr_z
    exact hcontr_z.not_ge
      (quasiHausdorffDist_nonneg hd.isPremetric (T z : Set X) (T (f z) : Set X))
  refine ⟨hfz_eq_z, hffz, hfzTfz, fun w hfw hwTw ↦ ?_⟩
  by_contra hne
  have hwTz : f w ∈ (T w : Set X) := hfw.symm ▸ hwTw
  have hsym := hrao (x := w) (u := f z) hwTz hffzTfz
  rw [hfw, hffz] at hsym
  have hsym_le : symmetrizeDist d (f z) w ≤ quasiHausdorffDist d (T (f z)) (T w) :=
    hsym.trans (min_le_left _ _)
  have hcontr_zw := hcontr (show f z ≠ w from Ne.symm hne)
  rw [hffz, hfw, distSetPt_eq_zero_of_mem hd.isPremetric hfzTfz,
    distPtSet_eq_zero_of_mem hd.isPremetric hwTw, max_self,
    max_eq_left (hd.isPremetric.nonneg (f z) w)] at hcontr_zw
  exact (lt_irrefl _) ((le_symmetrizeDist_left d (f z) w).trans hsym_le |>.trans_lt hcontr_zw)

/-- **Theorem 4.4** (`main.tex:243-362`, repaired): Under $T x \subseteq f(X)$, $q$-spherical
completeness of $(f(X), d|_{f(X)})$, and `IsMultiJungckContraction` ($x \ne y$), there exists
$z \in X$ with $f z \in T z$; moreover, under `IsRaoCoincidenceSeparation` and coincidental
commutativity at $z$, $z = f z = f(f z)$ is the unique common fixed point of $f$ and $T$. -/
theorem multivalued_jungck_repaired {d : X → X → ℝ} [IsT0UltraQuasiMetric d]
    {f : X → X} {T : X → JoinCompacts d}
    (hqf : IsQSphericallyComplete (restrictQuasiMetric d (Set.range f)))
    (hrange : ∀ x : X, (T x : Set X) ⊆ Set.range f)
    (hcontr : IsMultiJungckContraction d f (fun x ↦ (T x : Set X))) :
    ∃ z : X, f z ∈ (T z : Set X) ∧
      (IsRaoCoincidenceSeparation d f (fun x ↦ (T x : Set X)) →
        IsMultiCoincidentallyCommutingAt f (fun x ↦ (T x : Set X)) z →
          f z = z ∧ f (f z) = f z ∧ f z ∈ (T (f z) : Set X) ∧
            ∀ w : X, f w = w → w ∈ (T w : Set X) → w = f z) := by
  obtain ⟨z, hz⟩ := multivalued_coincidence_repaired hqf hrange hcontr
  exact ⟨z, hz, fun hrao hcomm ↦
    multivalued_commonFixedPt_and_unique_of_coincidence hcontr hrao hz hcomm⟩

/-- **Theorem 4.4** (`main.tex:243-362`, surjective specialization) where `hqf` is derived from
`hq`. -/
theorem multivalued_jungck_of_surjective {d : X → X → ℝ} [IsT0UltraQuasiMetric d]
    {f : X → X} {T : X → JoinCompacts d}
    (hq : IsQSphericallyComplete d) (hf : Surjective f)
    (hcontr : IsMultiJungckContraction d f (fun x ↦ (T x : Set X))) :
    ∃ z : X, f z ∈ (T z : Set X) ∧
      (IsRaoCoincidenceSeparation d f (fun x ↦ (T x : Set X)) →
        IsMultiCoincidentallyCommutingAt f (fun x ↦ (T x : Set X)) z →
          f z = z ∧ f (f z) = f z ∧ f z ∈ (T (f z) : Set X) ∧
            ∀ w : X, f w = w → w ∈ (T w : Set X) → w = f z) := by
  let e : QuasiMetricEquiv (restrictQuasiMetric d (Set.range f)) d :=
    { toFun := fun y ↦ y.1
      invFun := fun x ↦ ⟨x, hf x⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_dist' := fun _ _ ↦ rfl }
  have hqf : IsQSphericallyComplete (restrictQuasiMetric d (Set.range f)) :=
    e.isQSphericallyComplete_iff.mpr hq
  exact multivalued_jungck_repaired hqf (fun _ _ _ ↦ hf _) hcontr

/-- Joint non-vacuity witness for the repaired multi-valued theorem on the infinite asymmetric
$q$-spherically complete space $(\mathbb{R}_{\ge 0}, n)$ (`bonsangueDist`): taking $f(x) = 2x$
($f \ne \mathrm{id}$) and $T(x) = \{0, x\}$ (genuinely multi-valued at $x = 1$) satisfies all
hypotheses of `multivalued_jungck_repaired`, `IsRaoCoincidenceSeparation`, and
`IsMultiCoincidentallyCommutingAt` at $z = 0$ simultaneously. -/
theorem multiValued_hypotheses_nonvacuous :
    let f : ℝ≥0 → ℝ≥0 := fun x ↦ 2 * x
    let T : ℝ≥0 → JoinCompacts bonsangueDist := fun x ↦
      ⟨{0, x}, ⟨0, by simp⟩, by
        have himg : toSymm bonsangueDist '' ({0, x} : Set ℝ≥0) =
            {toSymm bonsangueDist 0, toSymm bonsangueDist x} := by
          ext p; simp
        rw [himg]
        exact isCompact_singleton.insert _⟩
    IsQSphericallyComplete bonsangueDist ∧
      Surjective f ∧
      (∀ x : ℝ≥0, (T x : Set ℝ≥0) ⊆ Set.range f) ∧
      IsMultiJungckContraction bonsangueDist f (fun x ↦ (T x : Set ℝ≥0)) ∧
      IsRaoCoincidenceSeparation bonsangueDist f (fun x ↦ (T x : Set ℝ≥0)) ∧
      IsMultiCoincidentallyCommutingAt f (fun x ↦ (T x : Set ℝ≥0)) 0 ∧
      ((0 : ℝ≥0) ∈ (T 1 : Set ℝ≥0) ∧ (1 : ℝ≥0) ∈ (T 1 : Set ℝ≥0)) ∧
      f ≠ id := by
  intro f T
  have hpre := IsT0QuasiMetric.isPremetric bonsangueDist
  have hsurj : Surjective f := fun y ↦ ⟨y / 2, mul_div_cancel₀ y two_ne_zero⟩
  have hcontr : IsMultiJungckContraction bonsangueDist f (fun x ↦ (T x : Set ℝ≥0)) := by
    intro x y hne
    have hH_le : quasiHausdorffDist bonsangueDist (T x : Set ℝ≥0) (T y : Set ℝ≥0) ≤
        bonsangueDist x y := by
      refine quasiHausdorffDist_le_of_forall (T x).nonempty (T y).nonempty
        (fun a ha ↦ ?_) (fun b hb ↦ ?_)
      · rcases (ha : a ∈ ({0, x} : Set ℝ≥0)) with rfl | rfl
        · exact (distPtSet_eq_zero_of_mem hpre (by change (0 : ℝ≥0) ∈ ({0, y} : Set ℝ≥0); simp)).le
            |>.trans (hpre.nonneg x y)
        · exact distPtSet_le_of_mem hpre (by change y ∈ ({0, y} : Set ℝ≥0); simp)
      · exact ((distSetPt_le_of_mem hpre (by change (0 : ℝ≥0) ∈ ({0, x} : Set ℝ≥0); simp)).trans_eq
          (bonsangueDist_eq_zero_of_le zero_le)).trans (hpre.nonneg x y)
    rcases le_or_gt x y with hxy | hyx
    · have hlt : x < y := lt_of_le_of_ne hxy hne
      have hy0 : (0 : ℝ≥0) < y := lt_of_le_of_lt zero_le hlt
      have hH0 : quasiHausdorffDist bonsangueDist (T x : Set ℝ≥0) (T y : Set ℝ≥0) ≤ 0 :=
        hH_le.trans_eq (bonsangueDist_eq_zero_of_le hxy)
      have hdfy : (0 : ℝ) < distPtSet bonsangueDist (f y) (T y : Set ℝ≥0) := by
        have hpos : (0 : ℝ) < (f y : ℝ) := by change (0 : ℝ) < 2 * (y : ℝ); positivity
        refine hpos.trans_le ((le_distPtSet_iff hpre (T y).nonempty).mpr fun b hb ↦ ?_)
        rcases (hb : b ∈ ({0, y} : Set ℝ≥0)) with rfl | rfl
        · rw [bonsangueDist_eq_of_lt (mul_pos two_pos hy0)]
        · rw [bonsangueDist_eq_of_lt (lt_mul_of_one_lt_left hy0 one_lt_two)]
      exact (hH0.trans_lt hdfy).trans_le (le_max_of_le_right (le_max_right _ _))
    · have hx0 : (0 : ℝ≥0) < x := lt_of_le_of_lt zero_le hyx
      have hltf : f y < f x := mul_lt_mul_of_pos_left hyx two_pos
      have hdx : bonsangueDist x y < bonsangueDist (f x) (f y) := by
        rw [bonsangueDist_eq_of_lt hyx, bonsangueDist_eq_of_lt hltf]
        have hx0r : (0 : ℝ) < (x : ℝ) := NNReal.coe_pos.mpr hx0
        change (x : ℝ) < 2 * (x : ℝ)
        linarith
      exact (hH_le.trans_lt hdx).trans_le (le_max_left _ _)
  have hrao : IsRaoCoincidenceSeparation bonsangueDist f (fun x ↦ (T x : Set ℝ≥0)) := by
    intro x u hx hu
    have hx0 : x = 0 := by
      rcases (hx : f x ∈ ({0, x} : Set ℝ≥0)) with h0 | h1
      · change 2 * x = 0 at h0; simpa using h0
      · change 2 * x = x at h1
        have : (2 : ℝ≥0) * x = 1 * x := by simpa using h1
        by_contra hne
        exact absurd (mul_right_cancel₀ hne this) (by norm_num)
    have hu0 : u = 0 := by
      rcases (hu : f u ∈ ({0, u} : Set ℝ≥0)) with h0 | h1
      · change 2 * u = 0 at h0; simpa using h0
      · change 2 * u = u at h1
        have : (2 : ℝ≥0) * u = 1 * u := by simpa using h1
        by_contra hne
        exact absurd (mul_right_cancel₀ hne this) (by norm_num)
    subst hx0 hu0
    simp [f, quasiHausdorffDist_nonneg hpre]
  refine ⟨isQSphericallyComplete_bonsangueDist, hsurj, fun x y _ ↦ hsurj y, hcontr,
    hrao, fun _ y hy ↦ ?_, ⟨by change (0 : ℝ≥0) ∈ ({0, 1} : Set ℝ≥0); simp,
      by change (1 : ℝ≥0) ∈ ({0, 1} : Set ℝ≥0); simp⟩, fun h ↦ ?_⟩
  · rcases hy with ⟨a, ha, rfl⟩
    rcases (ha : a ∈ ({0, 0} : Set ℝ≥0)) with rfl | rfl <;>
      · change (f 0 : ℝ≥0) ∈ ({0, f 0} : Set ℝ≥0); simp [f]
  · have h1 := congrFun h 1
    norm_num [f] at h1

end MultiValued

end Papers.arxiv_1412_1362
