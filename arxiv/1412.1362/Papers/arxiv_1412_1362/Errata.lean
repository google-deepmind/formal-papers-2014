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
# Counterexamples for Statement Discrepancies in `arXiv:1412.1362v1`

This module provides compiling counterexamples on genuine $T_0$-ultra-quasi-metric spaces
verifying each statement and proof-step discrepancy in Collins Amburo Agyingi and Yaé Ulrich
Gaba, *Common Coupled Fixed Point Theorems for Maps in a $T_0$-ultra-quasi-metric Space*
(`arXiv:1412.1362v1`), as documented in `Papers/arxiv-1412.1362/README.md`
(`## Formalization Notes`).

## Main declarations

- `erratum_min_guard_fixedPt_false`, `erratum_min_guard_unique_false`: vacuousness of the literal
  $0 < \min\{d(x, y), d(y, x)\}$ guard on Bonsangue's space $(\mathbb{R}_{\ge 0}, n)$.
- `erratum_range_not_qsc_no_coincidence`: failure of coincidence existence when $f(X)$ is
  $d^s$-closed (hence bicomplete) but not $q$-spherically complete.
- `d4`, `d4_isT0UltraQuasiMetric`, `erratum_agyingi_multi_nonunique`: non-uniqueness in
  Agyingi's multi-valued contraction theorem on a 4-point $q$-spherically complete space.
- `erratum_joinCompacts_not_t0`: failure of $T_0$ separation on `JoinCompacts bonsangueDist`.
- `erratum_symm_attainment_bonsangue_false`, `d7`, `d7_isT0UltraQuasiMetric`,
  `erratum_symm_attainment_scl_false`: refutation of the intermediate proof claim
  $d^s(x, u) \le \max\{d(x, A), d(A, x)\}$ (`main.tex:277, 312`), both on $2^X_j$ and on
  $S_{\mathrm{cl}}$ (while `MultiValuedFixedPt.lean` and `MultiValued.lean` prove the repaired
  multi-valued theorems without assuming this property).
- `d2`, `d2_isT0UltraQuasiMetric`, `erratum_typo_z_eq_ffz_false`: failure of $z = f^2 z$ under
  the literal $0 < \min$ guard on a 2-point space.
- `erratum_rao_contraction_forces_subsingleton`: proof that unrestricted `IsRaoSeparationCondition`
  combined with repaired `IsMultiJungckContraction` and a coincidentally commuting coincidence
  point forces $|X| \le 1$.

## Source correspondence

- `main.tex` (`arXiv:1412.1362v1`): Theorem 2.10 (L93–95),
  Theorem 3.2 (L101–110, L126), Corollary 3.3 / Equation (5) (L201–205), Definition 4.1 (L233),
  Theorem 4.2 (L237–239), and Theorem 4.4 (L243–260, L273–360).

## Formalization Notes

See `Papers/arxiv-1412.1362/README.md` (`## Formalization Notes`) for the full summary and
repair correspondence.
-/

public section

open Filter Function Set Metric PaperLib.Metric
open scoped NNReal

namespace Papers.arxiv_1412_1362

section Erratum1MinGuard

/-- Counterexample under the literal guard $0 < \min\{d(x, y), d(y, x)\}$: on Bonsangue's
$q$-spherically complete space $(\mathbb{R}_{\ge 0}, n)$ with $f = \mathrm{id}$ and
$T(x) = \text{if } x = 0 \text{ then } 1 \text{ else } 0$, every literal $0 < \min$ contraction
holds vacuously, yet $T$ has no fixed or coincidence point. -/
theorem erratum_min_guard_fixedPt_false :
    let T : ℝ≥0 → ℝ≥0 := fun x ↦ if x = 0 then 1 else 0
    IsQSphericallyComplete bonsangueDist ∧
      Surjective (id : ℝ≥0 → ℝ≥0) ∧
      IsLiteralMinSingleJungckContraction bonsangueDist id T ∧
      IsLiteralMinFiveTermJungckContraction bonsangueDist id T ∧
      IsLiteralMinMultiJungckContraction bonsangueDist id (fun x ↦ {T x}) ∧
      ∀ x : ℝ≥0, T x ≠ id x ∧ id x ∉ ({T x} : Set ℝ≥0) := by
  intro T
  have hmin0 : ∀ x y : ℝ≥0, ¬ 0 < min (bonsangueDist x y) (bonsangueDist y x) := by
    intro x y hpos
    rcases le_total x y with hxy | hyx
    · rw [bonsangueDist_eq_zero_of_le hxy,
        min_eq_left ((IsT0QuasiMetric.isPremetric bonsangueDist).nonneg y x)] at hpos
      exact (lt_irrefl _) hpos
    · rw [bonsangueDist_eq_zero_of_le hyx,
        min_eq_right ((IsT0QuasiMetric.isPremetric bonsangueDist).nonneg x y)] at hpos
      exact (lt_irrefl _) hpos
  refine ⟨isQSphericallyComplete_bonsangueDist, surjective_id,
    fun x y h ↦ False.elim (hmin0 x y h),
    fun x y h ↦ False.elim (hmin0 x y h),
    fun x y h ↦ False.elim (hmin0 x y h),
    fun x ↦ ?_⟩
  have hne : T x ≠ x := by
    by_cases hx : x = 0
    · simp [T, hx]
    · simp [T, hx, Ne.symm hx]
  exact ⟨hne, by simpa using hne.symm⟩

/-- Uniqueness also fails under the literal $0 < \min$ guard on Bonsangue's space: taking
$f = T = \mathrm{id}$ satisfies all standing hypotheses and coincidental commutativity, yet
$0 \ne 1$ are both common fixed points. -/
theorem erratum_min_guard_unique_false :
    IsQSphericallyComplete bonsangueDist ∧
      IsLiteralMinSingleJungckContraction bonsangueDist (id : ℝ≥0 → ℝ≥0) id ∧
      (∀ z : ℝ≥0, CoincidentallyCommuteAt id id z) ∧
      ((0 : ℝ≥0) ≠ 1 ∧ (id : ℝ≥0 → ℝ≥0) 0 = 0 ∧ (id : ℝ≥0 → ℝ≥0) 1 = 1) := by
  refine ⟨isQSphericallyComplete_bonsangueDist, fun x y hpos ↦ ?_, fun _ ↦ rfl,
    zero_ne_one, rfl, rfl⟩
  rcases le_total x y with hxy | hyx
  · rw [bonsangueDist_eq_zero_of_le hxy,
      min_eq_left ((IsT0QuasiMetric.isPremetric bonsangueDist).nonneg y x)] at hpos
    exact False.elim ((lt_irrefl _) hpos)
  · rw [bonsangueDist_eq_zero_of_le hyx,
      min_eq_right ((IsT0QuasiMetric.isPremetric bonsangueDist).nonneg x y)] at hpos
    exact False.elim ((lt_irrefl _) hpos)

end Erratum1MinGuard

section Erratum2NonQSCRange

/-- Counterexample showing $T(X) \subseteq f(X)$ and $q$-spherical completeness of $(X, d)$
alone do not guarantee a coincidence point: on Bonsangue's $q$-spherically complete space
$(\mathbb{R}_{\ge 0}, n)$, take $f(x) = 2$ for $x \le 1$, $f(x) = x$ for $x > 1$, and
$T(x) = (1 + f(x))/2$. Even with the distinctness guard $x \ne y$, five-term contraction,
closedness/bicompleteness of $f(X)$, and singleton `IsSymmAttainableRadius`, no coincidence
point exists. -/
theorem erratum_range_not_qsc_no_coincidence :
    let f : ℝ≥0 → ℝ≥0 := fun x ↦ if x ≤ 1 then 2 else x
    let T : ℝ≥0 → ℝ≥0 := fun x ↦ (1 + f x) / 2
    IsQSphericallyComplete bonsangueDist ∧
      Set.range T ⊆ Set.range f ∧
      IsClosed (toSymm bonsangueDist '' Set.range f) ∧
      IsSingleJungckContraction bonsangueDist f T ∧
      IsFiveTermJungckContraction bonsangueDist f T ∧
      IsMultiJungckContraction bonsangueDist f (fun x ↦ {T x}) ∧
      IsSymmAttainableRadius bonsangueDist f (fun x ↦ {T x}) ∧
      ∀ x : ℝ≥0, T x ≠ f x ∧ f x ∉ ({T x} : Set ℝ≥0) := by
  intro f T
  have hf_gt_one : ∀ x : ℝ≥0, (1 : ℝ≥0) < f x := fun x ↦ by
    by_cases hx : x ≤ 1
    · simp [f, hx]
    · simp [f, hx, lt_of_not_ge hx]
  have hf_eq_of_gt_one : ∀ {y : ℝ≥0}, 1 < y → f y = y := fun {y} hy ↦ by
    simp [f, not_le.mpr hy]
  have hT_gt_one : ∀ x : ℝ≥0, (1 : ℝ≥0) < T x := fun x ↦ by
    have hfx : (1 : ℝ) < (f x : ℝ) := hf_gt_one x
    change (1 : ℝ≥0) < (1 + f x) / 2
    have hcoe : (1 : ℝ) < ((1 : ℝ) + (f x : ℝ)) / 2 := by linarith
    exact hcoe
  have hT_lt_f : ∀ x : ℝ≥0, T x < f x := fun x ↦ by
    have hfx : (1 : ℝ) < (f x : ℝ) := hf_gt_one x
    change ((1 + f x) / 2 : ℝ≥0) < f x
    have hcoe : ((1 : ℝ) + (f x : ℝ)) / 2 < (f x : ℝ) := by linarith
    exact hcoe
  have h5 : IsFiveTermJungckContraction bonsangueDist f T := by
    intro x y _
    rcases le_or_gt (f x) (f y) with hxy | hyx
    · have hTxy : T x ≤ T y := by
        change (1 + f x) / 2 ≤ (1 + f y) / 2
        gcongr
      rw [bonsangueDist_eq_zero_of_le hTxy, bonsangueDist_eq_of_lt (hT_lt_f y)]
      have hpos : (0 : ℝ) < (f y : ℝ) := lt_trans zero_lt_one (hf_gt_one y)
      exact hpos.trans_le
        (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
    · have hTyx : T y < T x := by
        change (1 + f y) / 2 < (1 + f x) / 2
        gcongr
      have hTyfx : T y < f x := (hT_lt_f y).trans hyx
      rw [bonsangueDist_eq_of_lt hTyx, bonsangueDist_eq_of_lt hTyfx]
      have hlt : (T x : ℝ) < (f x : ℝ) := hT_lt_f x
      exact hlt.trans_le
        (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
  have h1 : IsSingleJungckContraction bonsangueDist f T := h5.isSingleJungckContraction
  have hclosed : IsClosed (toSymm bonsangueDist '' Set.range f) := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro p hp
    have hp_le : ofSymm bonsangueDist p ≤ 1 := by
      by_contra! hgt
      exact hp ⟨f (ofSymm bonsangueDist p), ⟨ofSymm bonsangueDist p, rfl⟩, by
        rw [hf_eq_of_gt_one hgt, toSymm_ofSymm]⟩
    refine ⟨1, zero_lt_one, fun q hq hqimg ↦ ?_⟩
    obtain ⟨_, ⟨x, rfl⟩, hqx⟩ := hqimg
    have hne : f x ≠ ofSymm bonsangueDist p := by
      intro heq
      have := hf_gt_one x
      rw [heq] at this
      exact hp_le.not_gt this
    rw [Metric.mem_ball, dist_symmetrized_def, ← hqx, ofSymm_toSymm,
      symmetrizeDist_bonsangueDist_eq] at hq
    split_ifs at hq with heq
    · exact hne heq
    · have hfx : (1 : ℝ) < (f x : ℝ) := hf_gt_one x
      linarith [le_max_left (f x : ℝ) (ofSymm bonsangueDist p : ℝ)]
  refine ⟨isQSphericallyComplete_bonsangueDist, ?_, hclosed, h1, h5,
    (isMultiJungckContraction_singleton_iff bonsangueDist f T).mpr h1,
    isSymmAttainableRadius_of_singleton bonsangueDist f T, fun x ↦ ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨T x, hf_eq_of_gt_one (hT_gt_one x)⟩
  · exact ⟨(hT_lt_f x).ne, by simpa using (hT_lt_f x).ne'⟩

end Erratum2NonQSCRange

section Erratum3MultiNonUnique

/-- Integer-valued 4-point $T_0$-ultra-quasi-metric table underlying `d4`. -/
@[expose] def d4Nat (i j : Fin 4) : ℕ :=
  if i = j ∨ i = 0 ∨ j = 3 then 0 else 1

/-- Explicit 4-point $q$-spherically complete $T_0$-ultra-quasi-metric on `Fin 4`:
`0` is bottom, `3` is top, and `{1, 2}` are incomparable at distance `1`. -/
@[expose] def d4 (i j : Fin 4) : ℝ := (d4Nat i j : ℝ)

private lemma d4_eq_zero_or_one (i j : Fin 4) : d4 i j = 0 ∨ d4 i j = 1 := by
  simp only [d4, d4Nat]
  split_ifs <;> simp

/-- `d4` is a $T_0$-ultra-quasi-metric on `Fin 4`. -/
theorem d4_isT0UltraQuasiMetric : IsT0UltraQuasiMetric d4 := by
  refine isT0UltraQuasiMetric_iff.mpr ⟨⟨⟨fun i j ↦ ?_, fun i ↦ ?_⟩, fun i j k ↦ ?_⟩, ?_⟩
  · exact Nat.cast_nonneg _
  · fin_cases i <;> simp [d4, d4Nat]
  · simp only [d4, ← Nat.cast_max, Nat.cast_le]
    revert i j k; decide
  · intro i j hij hji
    simp only [d4, Nat.cast_eq_zero] at hij hji
    revert i j hij hji; decide

scoped instance instIsT0UltraQuasiMetricD4 : IsT0UltraQuasiMetric d4 :=
  d4_isT0UltraQuasiMetric

private lemma d4_isQSphericallyComplete : IsQSphericallyComplete d4 := by
  rintro I x r s ⟨hr, hs, hcompat⟩
  by_cases h0 : ∀ i : I, x i ≠ 0 → 1 ≤ r i
  · refine ⟨0, Set.mem_iInter.mpr fun i ↦ ?_⟩
    rw [Set.mem_inter_iff, mem_closedForwardBall, mem_closedBackwardBall]
    refine ⟨?_, ?_⟩
    · by_cases hxi : x i = 0
      · rw [hxi]; simp [d4, d4Nat, hr i]
      · have hle : d4 (x i) 0 ≤ 1 := by simp only [d4, d4Nat]; split_ifs <;> norm_num
        exact hle.trans (h0 i hxi)
    · simp [d4, d4Nat, hs i]
  · push Not at h0
    obtain ⟨i₁, hxi₁, hri₁⟩ := h0
    by_cases h3 : ∀ j : I, x j ≠ 3 → 1 ≤ s j
    · refine ⟨3, Set.mem_iInter.mpr fun i ↦ ?_⟩
      rw [Set.mem_inter_iff, mem_closedForwardBall, mem_closedBackwardBall]
      refine ⟨?_, ?_⟩
      · simp [d4, d4Nat, hr i]
      · by_cases hxi : x i = 3
        · rw [hxi]; simp [d4, d4Nat, hs i]
        · have hle : d4 3 (x i) ≤ 1 := by simp only [d4, d4Nat]; split_ifs <;> norm_num
          exact hle.trans (h3 i hxi)
    · push Not at h3
      obtain ⟨j₁, hxj₁, hsj₁⟩ := h3
      have hd0 : d4 (x i₁) (x j₁) = 0 := by
        have hlt : d4 (x i₁) (x j₁) < 1 := (hcompat i₁ j₁).trans_lt (max_lt hri₁ hsj₁)
        rcases d4_eq_zero_or_one (x i₁) (x j₁) with h | h
        · exact h
        · exact False.elim (hlt.not_ge h.ge)
      have heq : x i₁ = x j₁ := by
        simpa [d4, d4Nat, hxi₁, hxj₁] using hd0
      refine ⟨x i₁, Set.mem_iInter.mpr fun i ↦ ?_⟩
      rw [Set.mem_inter_iff, mem_closedForwardBall, mem_closedBackwardBall]
      refine ⟨?_, ?_⟩
      · by_cases hri : 1 ≤ r i
        · exact (show d4 (x i) (x i₁) ≤ 1 by
            simp only [d4, d4Nat]; split_ifs <;> norm_num).trans hri
        · push Not at hri
          have hlt : d4 (x i) (x j₁) < 1 := (hcompat i j₁).trans_lt (max_lt hri hsj₁)
          have hzero : d4 (x i) (x j₁) = 0 := by
            rcases d4_eq_zero_or_one (x i) (x j₁) with h | h <;> [exact h; linarith]
          rw [← heq] at hzero
          rw [hzero]
          exact hr i
      · by_cases hsi : 1 ≤ s i
        · exact (show d4 (x i₁) (x i) ≤ 1 by
            simp only [d4, d4Nat]; split_ifs <;> norm_num).trans hsi
        · push Not at hsi
          have hlt : d4 (x i₁) (x i) < 1 := (hcompat i₁ i).trans_lt (max_lt hri₁ hsi)
          have hzero : d4 (x i₁) (x i) = 0 := by
            rcases d4_eq_zero_or_one (x i₁) (x i) with h | h <;> [exact h; linarith]
          rw [hzero]
          exact hs i

/-- Counterexample showing non-uniqueness under `IsMultiAgyingiContraction`:
on `(Fin 4, d4)` (a $q$-spherically complete $T_0$-ultra-quasi-metric space), let $A = \{1, 2\}$.
Then $A$ belongs to `JoinBiClosedCompacts d4` (hence `JoinCompacts d4`), the constant map
$T(x) = A$ satisfies `IsMultiAgyingiContraction d4 T` for all $x \ne y$, yet $T$ has two
distinct fixed points $1 \in T 1$ and $2 \in T 2$. -/
theorem erratum_agyingi_multi_nonunique :
    ∃ A : JoinBiClosedCompacts d4,
      IsQSphericallyComplete d4 ∧
        (let T : Fin 4 → Set (Fin 4) := fun _ ↦ (A : Set (Fin 4))
         IsMultiAgyingiContraction d4 T ∧
           (1 : Fin 4) ≠ 2 ∧ (1 : Fin 4) ∈ T 1 ∧ (2 : Fin 4) ∈ T 2) := by
  let hd4 := d4_isT0UltraQuasiMetric
  let ASet : Set (Fin 4) := {1, 2}
  have hAc : IsJoinCompact d4 ASet :=
    ⟨⟨1, by simp [ASet]⟩, (((Set.finite_singleton _).insert _).image (toSymm d4)).isCompact⟩
  have hAcl : IsJoinBiClosed d4 ASet := by
    rw [isJoinBiClosed_iff_forall_dist_eq_zero hd4.isQuasiPseudometric hAc.nonempty]
    intro x h1 h2
    fin_cases x <;> dsimp at h1 h2
    · have hge : (1 : ℝ) ≤ distSetPt d4 ASet 0 := by
        rw [le_distSetPt_iff hd4.isPremetric hAc.nonempty]
        intro a ha
        rcases ha with rfl | rfl <;> simp [d4, d4Nat]
      linarith
    · simp [ASet]
    · simp [ASet]
    · have hge : (1 : ℝ) ≤ distPtSet d4 3 ASet := by
        rw [le_distPtSet_iff hd4.isPremetric hAc.nonempty]
        intro a ha
        rcases ha with rfl | rfl <;> simp [d4, d4Nat]
      linarith
  let A : JoinBiClosedCompacts d4 := ⟨ASet, hAc, hAcl⟩
  refine ⟨A, d4_isQSphericallyComplete, fun x y hne ↦ ?_, by decide,
    by change (1 : Fin 4) ∈ ASet; simp [ASet], by change (2 : Fin 4) ∈ ASet; simp [ASet]⟩
  rw [quasiHausdorffDist_self hd4.isPremetric A.nonempty]
  by_cases hxy : d4 x y = 1
  · exact lt_max_of_lt_left (hxy ▸ zero_lt_one)
  · have hxy0 : x = 0 ∨ y = 3 := by
      have h01 := d4_eq_zero_or_one x y
      have h0 : d4 x y = 0 := h01.resolve_right hxy
      simp only [d4, d4Nat, Nat.cast_eq_zero] at h0
      split_ifs at h0 with h
      exact h.resolve_left hne
    rcases hxy0 with rfl | rfl
    · have hge : (1 : ℝ) ≤ distSetPt d4 (A : Set (Fin 4)) 0 := by
        rw [le_distSetPt_iff hd4.isPremetric A.nonempty]
        intro a ha
        have ha' : a ∈ ASet := ha
        rcases ha' with rfl | rfl <;> simp [d4, d4Nat]
      exact lt_max_of_lt_right (lt_max_of_lt_left (zero_lt_one.trans_le hge))
    · have hge : (1 : ℝ) ≤ distPtSet d4 3 (A : Set (Fin 4)) := by
        rw [le_distPtSet_iff hd4.isPremetric A.nonempty]
        intro a ha
        have ha' : a ∈ ASet := ha
        rcases ha' with rfl | rfl <;> simp [d4, d4Nat]
      exact lt_max_of_lt_right (lt_max_of_lt_right (zero_lt_one.trans_le hge))

end Erratum3MultiNonUnique

section Erratum4Section4

/-- The asymmetric Hausdorff distance $H$ is not a $T_0$-ultra-quasi-metric on `JoinCompacts d`
($2^X_j$) in general without restricting to `JoinBiClosedCompacts d` ($S_{\mathrm{cl}}$). -/
theorem erratum_joinCompacts_not_t0 :
    ∃ K₁ K₂ : JoinCompacts bonsangueDist, K₁ ≠ K₂ ∧
      quasiHausdorffDist bonsangueDist K₁ K₂ = 0 ∧
      quasiHausdorffDist bonsangueDist K₂ K₁ = 0 :=
  not_isT0QuasiMetric_joinCompacts_bonsangueDist

/-- Failure of symmetrized radius attainment on $2^X_j$: in Bonsangue's $q$-spherically complete
space $(\mathbb{R}_{\ge 0}, n)$, $A = \{0, 2\} \in 2^{\mathbb{R}_{\ge 0}}_j$ satisfies
$n(1, A) = n(A, 1) = 0$, yet $n^s(1, u) \ge 1 > 0$ for every $u \in A$. -/
theorem erratum_symm_attainment_bonsangue_false :
    ∃ A : JoinCompacts bonsangueDist, ∃ x : ℝ≥0,
      ∀ u ∈ (A : Set ℝ≥0),
        max (distSetPt bonsangueDist A x) (distPtSet bonsangueDist x A) <
          symmetrizeDist bonsangueDist x u := by
  let ASet : Set ℝ≥0 := {0, 2}
  have hAc : IsJoinCompact bonsangueDist ASet :=
    ⟨⟨0, by simp [ASet]⟩,
      (((Set.finite_singleton _).insert _).image (toSymm bonsangueDist)).isCompact⟩
  let A : JoinCompacts bonsangueDist := ⟨ASet, hAc⟩
  refine ⟨A, 1, fun u hu ↦ ?_⟩
  have h1A : distPtSet bonsangueDist 1 (A : Set ℝ≥0) = 0 :=
    le_antisymm
      ((distPtSet_le_of_mem (IsT0QuasiMetric.isPremetric bonsangueDist)
        (by change (2 : ℝ≥0) ∈ ASet; simp [ASet] : (2 : ℝ≥0) ∈ (A : Set ℝ≥0))).trans_eq
        (bonsangueDist_eq_zero_of_le (by norm_num)))
      (distPtSet_nonneg (IsT0QuasiMetric.isPremetric bonsangueDist) _ _)
  have hA1 : distSetPt bonsangueDist (A : Set ℝ≥0) 1 = 0 :=
    le_antisymm
      ((distSetPt_le_of_mem (IsT0QuasiMetric.isPremetric bonsangueDist)
        (by change (0 : ℝ≥0) ∈ ASet; simp [ASet] : (0 : ℝ≥0) ∈ (A : Set ℝ≥0))).trans_eq
        (bonsangueDist_eq_zero_of_le (by norm_num)))
      (distSetPt_nonneg (IsT0QuasiMetric.isPremetric bonsangueDist) _ _)
  rw [h1A, hA1, max_self]
  rcases (hu : u ∈ ASet) with rfl | rfl <;>
    simp

/-- Integer-valued 7-point $T_0$-ultra-quasi-metric table underlying `d7`. -/
@[expose] def d7Nat (i j : Fin 7) : ℕ :=
  match i.1, j.1 with
  | 0, 1 | 0, 2 | 0, 4 | 0, 5 | 0, 6 => 2
  | 0, 3 => 1
  | 1, 2 | 1, 3 | 1, 4 => 1
  | 1, 5 | 1, 6 => 2
  | 2, 3 | 2, 4 => 1
  | 2, 5 | 2, 6 => 2
  | 3, 1 | 3, 2 | 3, 4 | 3, 5 | 3, 6 => 2
  | 4, 5 | 4, 6 => 2
  | 5, 2 | 5, 3 | 5, 4 | 5, 6 => 1
  | _, _ => 0

/-- Explicit 7-point $q$-spherically complete $T_0$-ultra-quasi-metric on `Fin 7`
(the $q$-hyperconvex hull of a 3-point space), used to show that restricting to $S_{\mathrm{cl}}$
(`JoinBiClosedCompacts d7`) still does not guarantee symmetrized radius attainment. -/
@[expose] def d7 (i j : Fin 7) : ℝ := (d7Nat i j : ℝ)

/-- `d7` is a $T_0$-ultra-quasi-metric on `Fin 7`. -/
theorem d7_isT0UltraQuasiMetric : IsT0UltraQuasiMetric d7 := by
  refine isT0UltraQuasiMetric_iff.mpr ⟨⟨⟨fun i j ↦ ?_, fun i ↦ ?_⟩, fun i j k ↦ ?_⟩, ?_⟩
  · exact Nat.cast_nonneg _
  · fin_cases i <;> simp [d7, d7Nat]
  · simp only [d7, ← Nat.cast_max, Nat.cast_le]
    revert i j k; decide
  · intro i j hij hji
    simp only [d7, Nat.cast_eq_zero] at hij hji
    revert i j hij hji; decide

scoped instance instIsT0UltraQuasiMetricD7 : IsT0UltraQuasiMetric d7 :=
  d7_isT0UltraQuasiMetric

private def ballMask7 (x : Fin 7) (r s : Fin 3) : ℕ :=
  ((List.finRange 7).filter fun y ↦ decide (d7Nat x y ≤ r.1 ∧ d7Nat y x ≤ s.1)).foldl
    (fun acc y ↦ acc ||| (1 <<< y.1)) 0

private noncomputable def clipNat (t : ℝ) : Fin 3 :=
  if t < 1 then 0 else if t < 2 then 1 else 2

private lemma le_iff_clipNat {m : ℕ} (hm : m ≤ 2) {t : ℝ} (ht : 0 ≤ t) :
    (m : ℝ) ≤ t ↔ m ≤ (clipNat t).1 := by
  have hcases : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases hcases with rfl | rfl | rfl <;>
    simp only [clipNat] <;> split_ifs <;> simp <;> linarith

private lemma ballMask7_testBit_iff (x y : Fin 7) (r s : Fin 3) :
    (ballMask7 x r s).testBit y.1 = true ↔ (d7Nat x y ≤ r.1 ∧ d7Nat y x ≤ s.1) := by
  revert x y r s; decide

private lemma mem_ball_iff_testBit {x y : Fin 7} {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (d7 x y ≤ r ∧ d7 y x ≤ s) ↔ (ballMask7 x (clipNat r) (clipNat s)).testBit y.1 = true := by
  have hm1 : d7Nat x y ≤ 2 := by revert x y; decide
  have hm2 : d7Nat y x ≤ 2 := by revert x y; decide
  simp only [d7, le_iff_clipNat hm1 hr, le_iff_clipNat hm2 hs, ballMask7_testBit_iff]

private def d7Masks : List ℕ :=
  [1, 2, 4, 8, 16, 32, 64, 3, 9, 6, 20, 80, 96, 7, 35, 22, 84, 88, 31, 118, 127]

private def d7LargeMasks : List ℕ :=
  [7, 35, 22, 84, 88, 31, 118, 127]

private lemma ballMask7_mem_d7Masks (x : Fin 7) (r s : Fin 3) :
    ballMask7 x r s ∈ d7Masks := by
  revert x r s; decide

private lemma d7_pair_mbip :
    ∀ x₁ x₂ : Fin 7, ∀ r₁ s₁ r₂ s₂ : Fin 3,
      d7Nat x₁ x₂ ≤ max r₁.1 s₂.1 →
      d7Nat x₂ x₁ ≤ max r₂.1 s₁.1 →
      (ballMask7 x₁ r₁ s₁ &&& ballMask7 x₂ r₂ s₂) ≠ 0 := by
  decide

private lemma d7_helly_triple_bool :
    (d7Masks.all fun m₁ ↦
      d7Masks.all fun m₂ ↦
        d7Masks.all fun m₃ ↦
          (!(m₁ &&& m₂ != 0) || !(m₂ &&& m₃ != 0) || !(m₁ &&& m₃ != 0) ||
            (List.finRange 7).any fun y ↦
              m₁.testBit y.1 && m₂.testBit y.1 && m₃.testBit y.1)) = true := by
  decide

private lemma d7_helly_triple_masks {m₁ m₂ m₃ : ℕ}
    (hm₁ : m₁ ∈ d7Masks) (hm₂ : m₂ ∈ d7Masks) (hm₃ : m₃ ∈ d7Masks)
    (h12 : (m₁ &&& m₂) ≠ 0) (h23 : (m₂ &&& m₃) ≠ 0) (h13 : (m₁ &&& m₃) ≠ 0) :
    ∃ y : Fin 7, m₁.testBit y.1 = true ∧ m₂.testBit y.1 = true ∧ m₃.testBit y.1 = true := by
  have hall := d7_helly_triple_bool
  simp only [List.all_eq_true, List.any_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_true, bne_eq_false_iff_eq, List.mem_finRange, true_and] at hall
  rcases hall m₁ hm₁ m₂ hm₂ m₃ hm₃ with ((h | h) | h) | hex
  · exact False.elim (h12 h)
  · exact False.elim (h23 h)
  · exact False.elim (h13 h)
  · obtain ⟨y, hy⟩ := hex
    exact ⟨y, hy.1.1, hy.1.2, hy.2⟩

private lemma d7Masks_large_bool :
    (d7Masks.all fun m ↦
      !((List.finRange 7).all fun p ↦
          (List.finRange 7).all fun q ↦
            (List.finRange 7).any fun y ↦
              m.testBit y.1 && decide (y ≠ p ∧ y ≠ q)) ||
        decide (m ∈ d7LargeMasks)) = true := by
  decide

private lemma mem_d7LargeMasks_of_ge_three {m : ℕ} (hm : m ∈ d7Masks)
    (hge3 : ∀ p q : Fin 7, ∃ y : Fin 7, m.testBit y.1 = true ∧ y ≠ p ∧ y ≠ q) :
    m ∈ d7LargeMasks := by
  have hall := d7Masks_large_bool
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hall
  rcases hall m hm with hfalse | hmem
  · have htrue :
        ((List.finRange 7).all fun p ↦
          (List.finRange 7).all fun q ↦
            (List.finRange 7).any fun y ↦
              m.testBit y.1 && decide (y ≠ p ∧ y ≠ q)) = true := by
      simp only [List.all_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        List.mem_finRange, true_and]
      exact fun p _ q _ ↦ hge3 p q
    exact False.elim (Bool.false_ne_true (hfalse.symm.trans htrue))
  · exact hmem

private lemma d7_large_triple_bool :
    (d7LargeMasks.all fun m₀ ↦
      d7LargeMasks.all fun m₁ ↦
        d7LargeMasks.all fun m₂ ↦
          (m₀.testBit 2 != false) || (m₁.testBit 1 != false) ||
            !(m₀ &&& m₁ != 0) || !(m₀ &&& m₂ != 0) || m₂.testBit 4) = true := by
  decide

private lemma d7_large_triple {m₀ m₁ m₂ : ℕ}
    (hm₀ : m₀ ∈ d7LargeMasks) (hm₁ : m₁ ∈ d7LargeMasks) (hm₂ : m₂ ∈ d7LargeMasks)
    (h2 : m₀.testBit 2 = false) (h1 : m₁.testBit 1 = false)
    (h01 : (m₀ &&& m₁) ≠ 0) (h02 : (m₀ &&& m₂) ≠ 0) :
    m₂.testBit 4 = true := by
  have hall := d7_large_triple_bool
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', bne_eq_false_iff_eq,
    bne_iff_ne, ne_eq] at hall
  rcases hall m₀ hm₀ m₁ hm₁ m₂ hm₂ with (((h | h) | h) | h) | h
  · exact False.elim (h h2)
  · exact False.elim (h h1)
  · exact False.elim (h01 h)
  · exact False.elim (h02 h)
  · exact h

private lemma d7_isQSphericallyComplete : IsQSphericallyComplete d7 := by
  rintro I x r s ⟨hr, hs, hcompat⟩
  by_cases hI : Nonempty I
  · let B : I → ℕ := fun i ↦ ballMask7 (x i) (clipNat (r i)) (clipNat (s i))
    have hB_mem : ∀ i, B i ∈ d7Masks := fun i ↦ ballMask7_mem_d7Masks (x i) _ _
    have hpair_ne : ∀ i j : I, (B i &&& B j) ≠ 0 := fun i j ↦ by
      have hm_le : ∀ a b : Fin 7, d7Nat a b ≤ 2 := by decide
      have hm_ij : d7Nat (x i) (x j) ≤ max (clipNat (r i)).1 (clipNat (s j)).1 := by
        rcases le_max_iff.mp (hcompat i j) with hle | hle
        · change (d7Nat (x i) (x j) : ℝ) ≤ r i at hle
          exact ((le_iff_clipNat (hm_le _ _) (hr i)).mp hle).trans (le_max_left _ _)
        · change (d7Nat (x i) (x j) : ℝ) ≤ s j at hle
          exact ((le_iff_clipNat (hm_le _ _) (hs j)).mp hle).trans (le_max_right _ _)
      have hm_ji : d7Nat (x j) (x i) ≤ max (clipNat (r j)).1 (clipNat (s i)).1 := by
        rcases le_max_iff.mp (hcompat j i) with hle | hle
        · change (d7Nat (x j) (x i) : ℝ) ≤ r j at hle
          exact ((le_iff_clipNat (hm_le _ _) (hr j)).mp hle).trans (le_max_left _ _)
        · change (d7Nat (x j) (x i) : ℝ) ≤ s i at hle
          exact ((le_iff_clipNat (hm_le _ _) (hs i)).mp hle).trans (le_max_right _ _)
      exact d7_pair_mbip _ _ _ _ _ _ hm_ij hm_ji
    suffices hwin : ∃ w : Fin 7, ∀ i : I, (B i).testBit w.1 = true by
      obtain ⟨w, hw⟩ := hwin
      refine ⟨w, Set.mem_iInter.mpr fun i ↦ ?_⟩
      rw [Set.mem_inter_iff, mem_closedForwardBall, mem_closedBackwardBall]
      exact (mem_ball_iff_testBit (hr i) (hs i)).mpr (hw i)
    by_cases hsmall : ∃ i : I, ∃ p q : Fin 7,
        ∀ y : Fin 7, (B i).testBit y.1 = true → y = p ∨ y = q
    · obtain ⟨i₀, p, q, hsub⟩ := hsmall
      by_cases hp : ∀ j : I, (B j).testBit p.1 = true
      · exact ⟨p, hp⟩
      · by_cases hq : ∀ j : I, (B j).testBit q.1 = true
        · exact ⟨q, hq⟩
        · push Not at hp hq
          obtain ⟨j₁, hj₁⟩ := hp
          obtain ⟨j₂, hj₂⟩ := hq
          obtain ⟨y, hy0, hy1, hy2⟩ := d7_helly_triple_masks (hB_mem i₀) (hB_mem j₁)
            (hB_mem j₂) (hpair_ne i₀ j₁) (hpair_ne j₁ j₂) (hpair_ne i₀ j₂)
          rcases hsub y hy0 with rfl | rfl
          · exact False.elim (hj₁ hy1)
          · exact False.elim (hj₂ hy2)
    · push Not at hsmall
      have hlarge : ∀ i : I, B i ∈ d7LargeMasks := fun i ↦
        mem_d7LargeMasks_of_ge_three (hB_mem i) (hsmall i)
      by_cases h2 : ∀ i : I, (B i).testBit 2 = true
      · exact ⟨2, h2⟩
      · push Not at h2
        obtain ⟨i₀, hi₀⟩ := h2
        have hi₀f : (B i₀).testBit 2 = false := Bool.eq_false_iff.mpr hi₀
        by_cases h1 : ∀ i : I, (B i).testBit 1 = true
        · exact ⟨1, h1⟩
        · push Not at h1
          obtain ⟨i₁, hi₁⟩ := h1
          have hi₁f : (B i₁).testBit 1 = false := Bool.eq_false_iff.mpr hi₁
          refine ⟨4, fun i ↦ ?_⟩
          exact d7_large_triple (hlarge i₀) (hlarge i₁) (hlarge i)
            hi₀f hi₁f (hpair_ne i₀ i₁) (hpair_ne i₀ i)
  · refine ⟨0, Set.mem_iInter.mpr fun i ↦ False.elim (hI ⟨i⟩)⟩

/-- Failure of symmetrized radius attainment on $S_{\mathrm{cl}}$: even on the 7-point
$q$-spherically complete $T_0$-ultra-quasi-metric space `(Fin 7, d7)` and with
$A = \{3, 5\} \in S_{\mathrm{cl}}$ (`JoinBiClosedCompacts d7`), the point $x = 2$ has
$d_7(2, A) = d_7(A, 2) = 1$, yet $d_7^s(2, u) = 2 > 1$ for every $u \in A$. -/
theorem erratum_symm_attainment_scl_false :
    ∃ A : JoinBiClosedCompacts d7,
      IsQSphericallyComplete d7 ∧
        ∀ u ∈ (A : Set (Fin 7)),
          max (distSetPt d7 A 2) (distPtSet d7 2 A) < symmetrizeDist d7 2 u := by
  let hd7 := d7_isT0UltraQuasiMetric
  let ASet : Set (Fin 7) := {3, 5}
  have hAc : IsJoinCompact d7 ASet :=
    ⟨⟨3, by simp [ASet]⟩, (((Set.finite_singleton _).insert _).image (toSymm d7)).isCompact⟩
  have hAcl : IsJoinBiClosed d7 ASet := by
    rw [isJoinBiClosed_iff_forall_dist_eq_zero hd7.isQuasiPseudometric hAc.nonempty]
    intro x h1 h2
    fin_cases x <;> dsimp at h1 h2
    · have hge : (1 : ℝ) ≤ distPtSet d7 0 ASet := by
        rw [le_distPtSet_iff hd7.isPremetric hAc.nonempty]
        intro a ha
        rcases ha with rfl | rfl <;> simp [d7, d7Nat]
      linarith
    · have hge : (1 : ℝ) ≤ distPtSet d7 1 ASet := by
        rw [le_distPtSet_iff hd7.isPremetric hAc.nonempty]
        intro a ha
        rcases ha with rfl | rfl <;> simp [d7, d7Nat]
      linarith
    · have hge : (1 : ℝ) ≤ distPtSet d7 2 ASet := by
        rw [le_distPtSet_iff hd7.isPremetric hAc.nonempty]
        intro a ha
        rcases ha with rfl | rfl <;> simp [d7, d7Nat]
      linarith
    · simp [ASet]
    · have hge : (1 : ℝ) ≤ distSetPt d7 ASet 4 := by
        rw [le_distSetPt_iff hd7.isPremetric hAc.nonempty]
        intro a ha
        rcases ha with rfl | rfl <;> simp [d7, d7Nat]
      linarith
    · simp [ASet]
    · have hge : (1 : ℝ) ≤ distSetPt d7 ASet 6 := by
        rw [le_distSetPt_iff hd7.isPremetric hAc.nonempty]
        intro a ha
        rcases ha with rfl | rfl <;> simp [d7, d7Nat]
      linarith
  let A : JoinBiClosedCompacts d7 := ⟨ASet, hAc, hAcl⟩
  refine ⟨A, d7_isQSphericallyComplete, fun u hu ↦ ?_⟩
  have h2A : distPtSet d7 2 (A : Set (Fin 7)) ≤ 1 :=
    (distPtSet_le_of_mem hd7.isPremetric
      (by change (3 : Fin 7) ∈ ASet; simp [ASet] : (3 : Fin 7) ∈ (A : Set (Fin 7)))).trans_eq
      (by simp [d7, d7Nat])
  have hA2 : distSetPt d7 (A : Set (Fin 7)) 2 ≤ 1 :=
    (distSetPt_le_of_mem hd7.isPremetric
      (by change (5 : Fin 7) ∈ ASet; simp [ASet] : (5 : Fin 7) ∈ (A : Set (Fin 7)))).trans_eq
      (by simp [d7, d7Nat])
  have hmax : max (distSetPt d7 (A : Set (Fin 7)) 2) (distPtSet d7 2 (A : Set (Fin 7))) ≤ 1 :=
    max_le hA2 h2A
  have hu' : u ∈ ASet := hu
  rcases hu' with rfl | rfl
  · have hsym : symmetrizeDist d7 2 3 = 2 := by simp [symmetrizeDist_apply, d7, d7Nat]
    linarith
  · have hsym : symmetrizeDist d7 2 5 = 2 := by simp [symmetrizeDist_apply, d7, d7Nat]
    linarith

/-- Explicit 2-point asymmetric $T_0$-ultra-quasi-metric on `Fin 2` ($d_2(1, 0) = 1$,
$0$ elsewhere). -/
@[expose] def d2 (x y : Fin 2) : ℝ := if y < x then 1 else 0

/-- `d2` is a $T_0$-ultra-quasi-metric on `Fin 2`. -/
theorem d2_isT0UltraQuasiMetric : IsT0UltraQuasiMetric d2 := by
  refine isT0UltraQuasiMetric_iff.mpr ⟨⟨⟨fun x y ↦ ?_, fun x ↦ ?_⟩, fun x y z ↦ ?_⟩, ?_⟩
  · dsimp [d2]; split_ifs <;> norm_num
  · simp [d2]
  · fin_cases x <;> fin_cases y <;> fin_cases z <;> simp [d2]
  · intro x y hxy hyx
    fin_cases x <;> fin_cases y <;> simp_all [d2]

scoped instance instIsT0UltraQuasiMetricD2 : IsT0UltraQuasiMetric d2 :=
  d2_isT0UltraQuasiMetric

/-- Under the literal $0 < \min\{d(x, y), d(y, x)\}$ guard, the equality $z = f(f z)$ need not
hold even when all multi-valued hypotheses hold: on `(Fin 2, d2)`, taking $f(x) = 1$ and
$T(x) = \{1\}$ satisfies all hypotheses and $f 0 \in T 0$, yet $0 \ne f(f 0) = 1$. -/
theorem erratum_typo_z_eq_ffz_false :
    let f : Fin 2 → Fin 2 := fun _ ↦ 1
    let T : Fin 2 → JoinCompacts d2 := fun _ ↦ JoinCompacts.singleton d2 1
    IsQSphericallyComplete d2 ∧
      IsQSphericallyComplete (restrictQuasiMetric d2 (Set.range f)) ∧
      (∀ x : Fin 2, (T x : Set (Fin 2)) ⊆ Set.range f) ∧
      IsLiteralMinMultiJungckContraction d2 f (fun x ↦ (T x : Set (Fin 2))) ∧
      IsRaoSeparationCondition d2 f (fun x ↦ (T x : Set (Fin 2))) ∧
      IsSymmAttainableRadius d2 f (fun x ↦ (T x : Set (Fin 2))) ∧
      (∀ z : Fin 2, IsMultiCoincidentallyCommutingAt f (fun x ↦ (T x : Set (Fin 2))) z) ∧
      (f 0 ∈ (T 0 : Set (Fin 2)) ∧ (0 : Fin 2) ≠ f (f 0)) := by
  let hd2 := d2_isT0UltraQuasiMetric
  intro f T
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro I x r s ⟨hr, hs, hcompat⟩
    by_cases h0 : ∀ i : I, x i = 1 → 1 ≤ r i
    · refine ⟨0, Set.mem_iInter.mpr fun i ↦ ?_⟩
      rw [Set.mem_inter_iff, mem_closedForwardBall, mem_closedBackwardBall]
      refine ⟨?_, ?_⟩
      · by_cases hx : x i = 1
        · have hd10 : d2 1 0 ≤ 1 := by simp [d2]
          rw [hx]; exact hd10.trans (h0 i hx)
        · have hx0 : x i = 0 := by omega
          rw [hx0]; simp [d2, hr i]
      · simp [d2, hs i]
    · push Not at h0
      obtain ⟨i₀, hi₀, hri₀⟩ := h0
      refine ⟨1, Set.mem_iInter.mpr fun i ↦ ?_⟩
      rw [Set.mem_inter_iff, mem_closedForwardBall, mem_closedBackwardBall]
      refine ⟨?_, ?_⟩
      · have hxle : x i ≤ 1 := Fin.is_le (x i)
        simp only [d2, not_lt.mpr hxle, ↓reduceIte]
        exact hr i
      · by_cases hx : x i = 0
        · have hc := hcompat i₀ i
          rw [hi₀, hx] at hc
          have hd10 : d2 1 0 = 1 := by simp [d2]
          rw [hd10] at hc
          rcases le_max_iff.mp hc with h | h
          · exact False.elim (hri₀.not_ge h)
          · rw [hx]; exact hd10.le.trans h
        · have hx1 : x i = 1 := by omega
          rw [hx1]; simp [d2, hs i]
  · rintro I x r s ⟨hr, hs, _⟩
    refine ⟨⟨1, 0, rfl⟩, Set.mem_iInter.mpr fun i ↦ ?_⟩
    rw [Set.mem_inter_iff, mem_closedForwardBall, mem_closedBackwardBall,
      restrictQuasiMetric_apply]
    obtain ⟨y, hy⟩ := (x i).2
    have hval : x i = ⟨1, 0, rfl⟩ := Subtype.ext hy.symm
    rw [hval]
    simp only [d2, lt_self_iff_false, ↓reduceIte]
    exact ⟨hr i, hs i⟩
  · intro x y hy
    simp only [T, JoinCompacts.coe_singleton, mem_singleton_iff] at hy
    subst hy
    exact ⟨0, rfl⟩
  · intro x y hpos
    rcases le_total x y with hxy | hyx
    · have hd0 : d2 x y = 0 := by dsimp [d2]; simp [not_lt.mpr hxy]
      rw [hd0, min_eq_left (hd2.isPremetric.nonneg y x)] at hpos
      exact False.elim ((lt_irrefl _) hpos)
    · have hd0 : d2 y x = 0 := by dsimp [d2]; simp [not_lt.mpr hyx]
      rw [hd0, min_eq_right (hd2.isPremetric.nonneg x y)] at hpos
      exact False.elim ((lt_irrefl _) hpos)
  · intro x y u _
    simp only [T, JoinCompacts.coe_singleton, quasiHausdorffDist_singleton, symmetrizeDist_apply,
      f, d2]
    simp
  · exact isSymmAttainableRadius_of_singleton d2 f (fun _ ↦ 1)
  · intro z _ y hy
    simp only [T, JoinCompacts.coe_singleton, mem_image, mem_singleton_iff] at hy ⊢
    obtain ⟨w, rfl, rfl⟩ := hy
    rfl
  · simp [T, f]
  · decide

/-- Combining the distinctness-guarded contraction `IsMultiJungckContraction` with the
unrestricted separation condition `IsRaoSeparationCondition` (quantified over all $u \in X$) and
a coincidentally commuting coincidence point forces $X$ to be a subsingleton (`|X| ≤ 1`).
Restricting separation to coincidence pairs (`IsRaoCoincidenceSeparation`) resolves this vacuity
while preserving common fixed point existence and uniqueness. -/
theorem erratum_rao_contraction_forces_subsingleton {X : Type*} {d : X → X → ℝ}
    [hd : IsT0UltraQuasiMetric d] {f : X → X} {T : X → JoinCompacts d}
    (hcontr : IsMultiJungckContraction d f (fun x ↦ (T x : Set X)))
    (hrao : IsRaoSeparationCondition d f (fun x ↦ (T x : Set X)))
    {z : X} (hcoin : f z ∈ (T z : Set X))
    (hcomm : IsMultiCoincidentallyCommutingAt f (fun x ↦ (T x : Set X)) z) :
    Subsingleton X := by
  have hffzTfz : f (f z) ∈ (T (f z) : Set X) := hcomm hcoin ⟨f z, hcoin, rfl⟩
  have hffz : f (f z) = f z := by
    have hsym := hrao (u := f z) (x := z) (y := z) hcoin
    rw [quasiHausdorffDist_self hd.isPremetric (T (f z)).nonempty, min_self] at hsym
    exact IsT0QuasiMetric.eq_of_eq_zero
      (le_antisymm ((le_symmetrizeDist_left d _ _).trans hsym) (hd.isPremetric.nonneg _ _))
      (le_antisymm ((le_symmetrizeDist_right d _ _).trans hsym) (hd.isPremetric.nonneg _ _))
  have hfzTfz : f z ∈ (T (f z) : Set X) := by rwa [hffz] at hffzTfz
  have hfz : f z = z := by
    by_contra hne
    have hcontr_z := hcontr (Ne.symm hne)
    rw [hffz, distSetPt_eq_zero_of_mem hd.isPremetric hcoin,
      distPtSet_eq_zero_of_mem hd.isPremetric hfzTfz, IsT0QuasiMetric.self d (f z),
      max_self, max_self] at hcontr_z
    exact hcontr_z.not_ge
      (quasiHausdorffDist_nonneg hd.isPremetric (T z : Set X) (T (f z) : Set X))
  refine ⟨fun u v ↦ ?_⟩
  suffices hall : ∀ x : X, x = z by rw [hall u, hall v]
  intro x
  by_contra hne
  have hcontr_xz := hcontr hne
  rw [hfz, distPtSet_eq_zero_of_mem hd.isPremetric (hfz ▸ hfzTfz)] at hcontr_xz
  have hrao_xz := hrao (u := x) (x := z) (y := z) hcoin
  rw [hfz] at hrao_xz
  have hH_ge_ds : symmetrizeDist d (f x) z ≤ quasiHausdorffDist d (T x : Set X) (T z : Set X) :=
    hrao_xz.trans (min_le_left _ _)
  have hdist_dfx : d (f x) z ≤ quasiHausdorffDist d (T x : Set X) (T z : Set X) :=
    (le_symmetrizeDist_left d (f x) z).trans hH_ge_ds
  have hdist_dzf : d z (f x) ≤ quasiHausdorffDist d (T x : Set X) (T z : Set X) :=
    (le_symmetrizeDist_right d (f x) z).trans hH_ge_ds
  have hTuz : distSetPt d (T x : Set X) z ≤ quasiHausdorffDist d (T x : Set X) (T z : Set X) :=
    distSetPt_le_quasiHausdorffDist (T x).nonempty (T z).isBounded (hfz ▸ hfzTfz)
  obtain ⟨a, haTx, haw⟩ := (T x).isJoinCompact.exists_distSetPt_eq z
  have hTufx : distSetPt d (T x : Set X) (f x) ≤
      quasiHausdorffDist d (T x : Set X) (T z : Set X) := by
    refine (distSetPt_le_of_mem hd.isPremetric haTx).trans ?_
    refine (hd.triangle_max a z (f x)).trans (max_le ?_ hdist_dzf)
    rw [haw]
    exact hTuz
  have hrhs : max (d (f x) z) (max (distSetPt d (T x : Set X) (f x)) 0) ≤
      quasiHausdorffDist d (T x : Set X) (T z : Set X) :=
    max_le hdist_dfx (max_le hTufx (quasiHausdorffDist_nonneg hd.isPremetric _ _))
  exact (lt_irrefl _) (hcontr_xz.trans_le hrhs)

end Erratum4Section4

end Papers.arxiv_1412_1362
