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
# Single-Valued Coincidence and Common Fixed Point Theorems for `arXiv:1412.1362v1`

This module formalizes the single-valued coincidence and common fixed point results of Collins
Amburo Agyingi and Yaé Ulrich Gaba, *Common Coupled Fixed Point Theorems for Maps in a
$T_0$-ultra-quasi-metric Space* (`arXiv:1412.1362v1`), under the distinctness guard $x \ne y$ and
$q$-spherical completeness of the range $(f(X), d|_{f(X)})$.

## Main declarations

- `coincidence_of_singleJungck`: existence of a coincidence point $f z = T z$.
- `commonFixedPt_and_unique_of_coincidence`: uniqueness and common fixed point from a coincidence
  point and coincidental commutativity.
- `mainresult_repaired`, `mainresult_of_surjective`: full single-valued Jungck-type theorem and
  its surjective specialization.
- `corollary_fiveTerm`, `corollary_fiveTerm_of_surjective`: five-term Jungck contraction
  corollaries.
- `theorem1_agyingi_and_corollary_id`: $f = \mathrm{id}$ specialization.
- `singleValued_hypotheses_nonvacuous`: joint non-vacuity witness on Bonsangue's space.

## Source correspondence

- `main.tex` (`arXiv:1412.1362v1`): Theorem 2.10 (L93–95),
  Theorem 3.2 (L101–199), Corollary 3.3 / Equation (5) (L201–211), and Corollary 3.4 (L213).

## Formalization Notes

See `README.md` (`## Formalization Notes`) for discrepancies in the
literal `0 < min` guard, range $q$-spherical completeness, and the inclusion step at L133–139.
-/

public section

open Filter Function Set Metric PaperLib.Metric
open scoped NNReal

namespace Papers.arxiv_1412_1362

section SingleValued

universe u

variable {X : Type u}

/-- Double ball $C^a = C_d(fa, \alpha_a) \cap C_{d^{-1}}(fa, \alpha_a)$ restricted to the range
$f(X)$ with $\alpha_a = d^s(fa, Ta)$. -/
private noncomputable def singleBall (d : X → X → ℝ) (f T : X → X) (a : X) :
    Set (Set.range f) :=
  closedForwardBall (restrictQuasiMetric d (Set.range f)) ⟨f a, a, rfl⟩
      (symmetrizeDist d (f a) (T a)) ∩
    closedBackwardBall (restrictQuasiMetric d (Set.range f)) ⟨f a, a, rfl⟩
      (symmetrizeDist d (f a) (T a))

private lemma mem_singleBall_iff (d : X → X → ℝ) (f T : X → X) (a : X) (y : Set.range f) :
    y ∈ singleBall d f T a ↔
      d (f a) y.1 ≤ symmetrizeDist d (f a) (T a) ∧
        d y.1 (f a) ≤ symmetrizeDist d (f a) (T a) := by
  simp only [singleBall, Set.mem_inter_iff, mem_closedForwardBall, mem_closedBackwardBall,
    restrictQuasiMetric_apply]

private lemma self_mem_singleBall {d : X → X → ℝ} [hd : IsT0UltraQuasiMetric d]
    (f T : X → X) (a : X) :
    (⟨f a, a, rfl⟩ : Set.range f) ∈ singleBall d f T a := by
  rw [mem_singleBall_iff, IsT0QuasiMetric.self d (f a)]
  exact ⟨(hd.isPremetric.nonneg (f a) (T a)).trans (le_symmetrizeDist_left d (f a) (T a)),
    (hd.isPremetric.nonneg (f a) (T a)).trans (le_symmetrizeDist_left d (f a) (T a))⟩

/-- Inclusion lemma for double balls in $f(X)$: if $fb \in C^a$, then $C^b \subseteq C^a$ under
`IsSingleJungckContraction` (applying the contraction to $(a, b)$ and $(b, a)$ gives
$\alpha_b \le \alpha_a$, whence $C^b \subseteq C^a$). -/
private lemma singleBall_subset_of_mem {d : X → X → ℝ} [hd : IsT0UltraQuasiMetric d]
    {f T : X → X} (hcontr : IsSingleJungckContraction d f T) {a b : X}
    (hb : (⟨f b, b, rfl⟩ : Set.range f) ∈ singleBall d f T a) :
    singleBall d f T b ⊆ singleBall d f T a := by
  rw [mem_singleBall_iff] at hb
  set αa := symmetrizeDist d (f a) (T a)
  set αb := symmetrizeDist d (f b) (T b)
  have hαb : αb ≤ αa := by
    by_cases hab : a = b
    · subst hab; exact le_rfl
    · have hfbTb : d (f b) (T b) ≤ αa := by
        by_contra! hlt
        have hcontr_ab := hcontr hab
        have hda : d (T a) (f a) ≤ αa := le_symmetrizeDist_right d (f a) (T a)
        have hmax : max (d (f a) (f b)) (max (d (T a) (f a)) (d (f b) (T b))) = d (f b) (T b) := by
          rw [max_eq_right (hda.trans hlt.le), max_eq_right (hb.1.trans hlt.le)]
        rw [hmax] at hcontr_ab
        have htri : d (f b) (T b) ≤
            max (d (f b) (f a)) (max (d (f a) (T a)) (d (T a) (T b))) :=
          (hd.triangle_max (f b) (f a) (T b)).trans
            (max_le_max_left _ (hd.triangle_max (f a) (T a) (T b)))
        have hfT : d (f a) (T a) ≤ αa := le_symmetrizeDist_left d (f a) (T a)
        have hrhs : max (d (f b) (f a)) (max (d (f a) (T a)) (d (T a) (T b))) < d (f b) (T b) :=
          max_lt (hb.2.trans_lt hlt) (max_lt (hfT.trans_lt hlt) hcontr_ab)
        exact hrhs.not_ge htri
      have hTbfb : d (T b) (f b) ≤ αa := by
        by_contra! hlt
        have hcontr_ba := hcontr (Ne.symm hab)
        have hda : d (f a) (T a) ≤ αa := le_symmetrizeDist_left d (f a) (T a)
        have hmax : max (d (f b) (f a)) (max (d (T b) (f b)) (d (f a) (T a))) = d (T b) (f b) := by
          rw [max_eq_left (hda.trans hlt.le), max_eq_right (hb.2.trans hlt.le)]
        rw [hmax] at hcontr_ba
        have htri : d (T b) (f b) ≤
            max (d (T b) (T a)) (max (d (T a) (f a)) (d (f a) (f b))) :=
          (hd.triangle_max (T b) (T a) (f b)).trans
            (max_le_max_left _ (hd.triangle_max (T a) (f a) (f b)))
        have hTf : d (T a) (f a) ≤ αa := le_symmetrizeDist_right d (f a) (T a)
        have hrhs : max (d (T b) (T a)) (max (d (T a) (f a)) (d (f a) (f b))) < d (T b) (f b) :=
          max_lt hcontr_ba (max_lt (hTf.trans_lt hlt) (hb.1.trans_lt hlt))
        exact hrhs.not_ge htri
      exact max_le hfbTb hTbfb
  intro y hy
  rw [mem_singleBall_iff] at hy ⊢
  exact ⟨(hd.triangle_max (f a) (f b) y.1).trans (max_le hb.1 (hy.1.trans hαb)),
    (hd.triangle_max y.1 (f b) (f a)).trans (max_le (hy.2.trans hαb) hb.2)⟩

/-- **Theorem 3.2 (coincidence part)** (`main.tex:101-174`, repaired): If $(f(X), d|_{f(X)})$ is
$q$-spherically complete, $T(X) \subseteq f(X)$, and $f, T$ satisfy `IsSingleJungckContraction`,
then $f$ and $T$ have a coincidence point $f z = T z$. -/
theorem coincidence_of_singleJungck {d : X → X → ℝ} [hd : IsT0UltraQuasiMetric d]
    {f T : X → X}
    (hqf : IsQSphericallyComplete (restrictQuasiMetric d (Set.range f)))
    (hrange : Set.range T ⊆ Set.range f)
    (hcontr : IsSingleJungckContraction d f T) :
    ∃ z : X, f z = T z := by
  let 𝒜 : Set (Set (Set.range f)) := Set.range (singleBall d f T)
  have hzorn : ∃ M, Minimal (· ∈ 𝒜) M := by
    obtain ⟨⟨_, a₀, rfl⟩⟩ := hqf.nonempty
    refine (zorn_superset_nonempty 𝒜 ?_ (singleBall d f T a₀) ⟨a₀, rfl⟩).imp
      fun M ⟨_, hM⟩ ↦ hM
    intro c hc𝒜 hchain hcne
    let cSub : Type u := {A : Set (Set.range f) // A ∈ c}
    have hidx : ∀ A : cSub, ∃ a : X, singleBall d f T a = A.1 := fun A ↦ hc𝒜 A.2
    choose a_of ha_of using hidx
    have hcompat : IsMixedBinaryIntersection (restrictQuasiMetric d (Set.range f))
        (fun A : cSub ↦ (⟨f (a_of A), a_of A, rfl⟩ : Set.range f))
        (fun A : cSub ↦ symmetrizeDist d (f (a_of A)) (T (a_of A)))
        (fun A : cSub ↦ symmetrizeDist d (f (a_of A)) (T (a_of A))) := by
      refine ⟨fun A ↦ (hd.isPremetric.nonneg (f (a_of A)) (T (a_of A))).trans
          (le_symmetrizeDist_left d (f (a_of A)) (T (a_of A))),
        fun A ↦ (hd.isPremetric.nonneg (f (a_of A)) (T (a_of A))).trans
          (le_symmetrizeDist_left d (f (a_of A)) (T (a_of A))),
        fun A B ↦ ?_⟩
      rcases hchain.total A.2 B.2 with hAB | hBA
      · have hmem : (⟨f (a_of A), a_of A, rfl⟩ : Set.range f) ∈ singleBall d f T (a_of B) := by
          rw [ha_of B]; apply hAB; rw [← ha_of A]; exact self_mem_singleBall f T (a_of A)
        rw [mem_singleBall_iff] at hmem
        exact hmem.2.trans (le_max_right _ _)
      · have hmem : (⟨f (a_of B), a_of B, rfl⟩ : Set.range f) ∈ singleBall d f T (a_of A) := by
          rw [ha_of A]; apply hBA; rw [← ha_of B]; exact self_mem_singleBall f T (a_of B)
        rw [mem_singleBall_iff] at hmem
        exact hmem.1.trans (le_max_left _ _)
    obtain ⟨⟨y, b, rfl⟩, hy⟩ := hqf.iInter_nonempty _ _ _ hcompat.1 hcompat.2.1 hcompat.2.2
    refine ⟨singleBall d f T b, ⟨b, rfl⟩, fun A hAc ↦ ?_⟩
    have hmemA : (⟨f b, b, rfl⟩ : Set.range f) ∈ singleBall d f T (a_of ⟨A, hAc⟩) := by
      have hyA := Set.mem_iInter.mp hy ⟨A, hAc⟩
      simpa [singleBall] using hyA
    have hsubA := singleBall_subset_of_mem hcontr hmemA
    rwa [ha_of ⟨A, hAc⟩] at hsubA
  obtain ⟨M, ⟨u, rfl⟩, hmin⟩ := hzorn
  refine ⟨u, ?_⟩
  by_contra hne
  obtain ⟨w, hw⟩ := hrange ⟨u, rfl⟩
  have hwu : w ≠ u := by
    rintro rfl
    exact hne hw
  have hfwTu : f w = T u := hw
  have hcontr_uw := hcontr hwu.symm
  have hcontr_wu := hcontr hwu
  set αu := symmetrizeDist d (f u) (T u)
  have hfwTw : d (f w) (T w) < αu := by
    rw [hfwTu]
    have hmax : max (d (f u) (f w)) (max (d (T u) (f u)) (d (f w) (T w))) =
        max αu (d (f w) (T w)) := by
      rw [hfwTu]
      simp only [αu, symmetrizeDist_apply]
      ac_rfl
    rw [hmax] at hcontr_uw
    by_contra! hge
    rw [hfwTu, max_eq_right hge] at hcontr_uw
    exact (lt_irrefl _) hcontr_uw
  have hTwfw : d (T w) (f w) < αu := by
    rw [hfwTu]
    have hmax : max (d (f w) (f u)) (max (d (T w) (f w)) (d (f u) (T u))) =
        max αu (d (T w) (f w)) := by
      rw [hfwTu]
      simp only [αu, symmetrizeDist_apply]
      ac_rfl
    rw [hmax] at hcontr_wu
    by_contra! hge
    rw [hfwTu, max_eq_right hge] at hcontr_wu
    exact (lt_irrefl _) hcontr_wu
  have hαw : symmetrizeDist d (f w) (T w) < αu := max_lt hfwTw hTwfw
  have hsub : singleBall d f T w ⊆ singleBall d f T u := by
    intro y hy
    rw [mem_singleBall_iff] at hy ⊢
    have hfuw : d (f u) (f w) ≤ αu := by
      rw [hfwTu]; exact le_symmetrizeDist_left d (f u) (T u)
    have hfwu : d (f w) (f u) ≤ αu := by
      rw [hfwTu]; exact le_symmetrizeDist_right d (f u) (T u)
    exact ⟨(hd.triangle_max (f u) (f w) y.1).trans (max_le hfuw (hy.1.trans hαw.le)),
      (hd.triangle_max y.1 (f w) (f u)).trans (max_le (hy.2.trans hαw.le) hfwu)⟩
  have heq : singleBall d f T u ⊆ singleBall d f T w := hmin ⟨w, rfl⟩ hsub
  have hfu_in_w : (⟨f u, u, rfl⟩ : Set.range f) ∈ singleBall d f T w :=
    heq (self_mem_singleBall f T u)
  rw [mem_singleBall_iff] at hfu_in_w
  have hαu_le : αu ≤ symmetrizeDist d (f w) (T w) := by
    change symmetrizeDist d (f u) (T u) ≤ symmetrizeDist d (f w) (T w)
    rw [symmetrizeDist_apply, ← hfwTu]
    exact max_le hfu_in_w.2 hfu_in_w.1
  exact hαw.not_ge hαu_le

/-- **Theorem 3.2 (common fixed point and uniqueness)** (`main.tex:110, 176-197`): Under
`IsSingleJungckContraction d f T`, if $f z = T z$ and $f, T$ coincidentally commute at $z$,
then $z$ is the unique common fixed point of $f$ and $T$. -/
theorem commonFixedPt_and_unique_of_coincidence {d : X → X → ℝ} [hd : IsT0UltraQuasiMetric d]
    {f T : X → X} (hcontr : IsSingleJungckContraction d f T) {z : X}
    (hcoin : f z = T z) (hcomm : CoincidentallyCommuteAt f T z) :
    f z = z ∧ T z = z ∧ ∀ w : X, f w = w → T w = w → w = z := by
  have hfz : f z = z := by
    by_contra hne
    have hcomm_eq : T (f z) = f (f z) := by rw [hcomm, hcoin]
    have hlt := hcontr hne
    rw [hcomm_eq, ← hcoin, IsT0QuasiMetric.self d (f (f z)), IsT0QuasiMetric.self d (f z),
      max_self, max_eq_left (IsT0QuasiMetric.nonneg d (f (f z)) (f z))] at hlt
    exact (lt_irrefl _) hlt
  have hTz : T z = z := hcoin.symm.trans hfz
  refine ⟨hfz, hTz, fun w hfw hTw ↦ ?_⟩
  by_contra hwz
  have hlt := hcontr hwz
  rw [hTw, hTz, hfw, hfz, IsT0QuasiMetric.self d w, IsT0QuasiMetric.self d z,
    max_self, max_eq_left (IsT0QuasiMetric.nonneg d w z)] at hlt
  exact (lt_irrefl _) hlt

/-- **Theorem 3.2** (`main.tex:101-110`, repaired): Under $T(X) \subseteq f(X)$, $q$-spherical
completeness of $(f(X), d|_{f(X)})$, and `IsSingleJungckContraction d f T` (with distinctness
guard $x \ne y$), there exists a coincidence point $f z = T z$; moreover, if $f$ and $T$
coincidentally commute at $z$, then $z$ is their unique common fixed point. -/
theorem mainresult_repaired {d : X → X → ℝ} [IsT0UltraQuasiMetric d] {f T : X → X}
    (hqf : IsQSphericallyComplete (restrictQuasiMetric d (Set.range f)))
    (hrange : Set.range T ⊆ Set.range f)
    (hcontr : IsSingleJungckContraction d f T) :
    ∃ z : X, f z = T z ∧
      (CoincidentallyCommuteAt f T z →
        f z = z ∧ T z = z ∧ ∀ w : X, f w = w → T w = w → w = z) := by
  obtain ⟨z, hz⟩ := coincidence_of_singleJungck hqf hrange hcontr
  exact ⟨z, hz, fun hcomm ↦ commonFixedPt_and_unique_of_coincidence hcontr hz hcomm⟩

/-- **Theorem 3.2** (`main.tex:101-110`, surjective specialization): when $f$ is surjective,
$q$-spherical completeness of $(X, d)$ automatically induces $q$-spherical completeness of
$(f(X), d|_{f(X)})$. -/
theorem mainresult_of_surjective {d : X → X → ℝ} [IsT0UltraQuasiMetric d] {f T : X → X}
    (hq : IsQSphericallyComplete d) (hf : Surjective f)
    (hcontr : IsSingleJungckContraction d f T) :
    ∃ z : X, f z = T z ∧
      (CoincidentallyCommuteAt f T z →
        f z = z ∧ T z = z ∧ ∀ w : X, f w = w → T w = w → w = z) := by
  let e : QuasiMetricEquiv (restrictQuasiMetric d (Set.range f)) d :=
    { toFun := fun y ↦ y.1
      invFun := fun x ↦ ⟨x, hf x⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_dist' := fun _ _ ↦ rfl }
  have hqf : IsQSphericallyComplete (restrictQuasiMetric d (Set.range f)) :=
    e.isQSphericallyComplete_iff.mpr hq
  exact mainresult_repaired hqf (fun _ _ ↦ hf _) hcontr

/-- **Corollary 3.3** (`main.tex:201-211`, repaired): Five-term contraction
`IsFiveTermJungckContraction d f T` implies `IsSingleJungckContraction`, so all coincidence and
common fixed point conclusions of `mainresult_repaired` hold. -/
theorem corollary_fiveTerm {d : X → X → ℝ} [IsT0UltraQuasiMetric d] {f T : X → X}
    (hqf : IsQSphericallyComplete (restrictQuasiMetric d (Set.range f)))
    (hrange : Set.range T ⊆ Set.range f)
    (hcontr5 : IsFiveTermJungckContraction d f T) :
    ∃ z : X, f z = T z ∧
      (CoincidentallyCommuteAt f T z →
        f z = z ∧ T z = z ∧ ∀ w : X, f w = w → T w = w → w = z) :=
  mainresult_repaired hqf hrange hcontr5.isSingleJungckContraction

/-- **Corollary 3.3** (`main.tex:201-211`, surjective specialization). -/
theorem corollary_fiveTerm_of_surjective {d : X → X → ℝ} [IsT0UltraQuasiMetric d] {f T : X → X}
    (hq : IsQSphericallyComplete d) (hf : Surjective f)
    (hcontr5 : IsFiveTermJungckContraction d f T) :
    ∃ z : X, f z = T z ∧
      (CoincidentallyCommuteAt f T z →
        f z = z ∧ T z = z ∧ ∀ w : X, f w = w → T w = w → w = z) :=
  mainresult_of_surjective hq hf hcontr5.isSingleJungckContraction

/-- **Theorem 2.10 and Corollary 3.4** (`main.tex:93-95, 213`, repaired): Fixed point existence
and uniqueness for a single map $T : X \to X$ on a $q$-spherically complete $T_0$-ultra-quasi-metric
space satisfying `IsSingleJungckContraction d id T`, i.e.
$d(Tx, Ty) < \max\{d(x, y), d(Tx, x), d(y, Ty)\}$ for all $x \ne y$. -/
theorem theorem1_agyingi_and_corollary_id {d : X → X → ℝ} [IsT0UltraQuasiMetric d] {T : X → X}
    (hq : IsQSphericallyComplete d) (hcontr : IsSingleJungckContraction d id T) :
    ∃! z : X, T z = z := by
  obtain ⟨z, hcoin, hfixed⟩ := mainresult_of_surjective hq surjective_id hcontr
  have hcomm : CoincidentallyCommuteAt id T z := rfl
  obtain ⟨_, hTz, huniq⟩ := hfixed hcomm
  exact ⟨z, hTz, fun w hw ↦ huniq w rfl hw⟩

/-- Joint non-vacuity witness on the infinite asymmetric $q$-spherically complete space
$(\mathbb{R}_{\ge 0}, n)$ (`bonsangueDist`): taking $f(x) = 2x$ (surjective, $f \ne \mathrm{id}$)
and $T(x) = x$ satisfies all hypotheses of `mainresult_repaired`, `mainresult_of_surjective`, and
`corollary_fiveTerm` simultaneously, with unique common fixed point $0$. -/
theorem singleValued_hypotheses_nonvacuous :
    let f : ℝ≥0 → ℝ≥0 := fun x ↦ 2 * x
    let T : ℝ≥0 → ℝ≥0 := id
    IsQSphericallyComplete bonsangueDist ∧
      Surjective f ∧
      IsFiveTermJungckContraction bonsangueDist f T ∧
      IsSingleJungckContraction bonsangueDist f T ∧
      (CoincidentallyCommuteAt f T 0 ∧ f 0 = 0 ∧ T 0 = 0) ∧
      f ≠ id := by
  intro f T
  have hsurj : Surjective f := fun y ↦ ⟨y / 2, mul_div_cancel₀ y two_ne_zero⟩
  have h5 : IsFiveTermJungckContraction bonsangueDist f T := by
    intro x y hne
    rcases le_or_gt x y with hxy | hyx
    · have hlt : x < y := lt_of_le_of_ne hxy hne
      have hy0 : (0 : ℝ≥0) < y := lt_of_le_of_lt zero_le hlt
      have hy2 : y < f y := lt_mul_of_one_lt_left hy0 one_lt_two
      dsimp [T]
      simp only [not_lt.mpr hxy, ↓reduceIte, hy2]
      have hpos : (0 : ℝ) < (f y : ℝ) := lt_trans (NNReal.coe_pos.mpr hy0) hy2
      exact hpos.trans_le
        (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
    · have hx0 : (0 : ℝ≥0) < x := lt_of_le_of_lt zero_le hyx
      have hyfx : y < f x := hyx.trans (lt_mul_of_one_lt_left hx0 one_lt_two)
      dsimp [T]
      simp only [hyx, ↓reduceIte, hyfx]
      have hx0r : (0 : ℝ) < (x : ℝ) := NNReal.coe_pos.mpr hx0
      have hlt : (x : ℝ) < (f x : ℝ) := by change (x : ℝ) < 2 * (x : ℝ); linarith
      exact hlt.trans_le
        (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
  refine ⟨isQSphericallyComplete_bonsangueDist, hsurj, h5, h5.isSingleJungckContraction,
    ⟨rfl, mul_zero 2, rfl⟩, fun h ↦ ?_⟩
  have h1 := congrFun h 1
  norm_num [f] at h1

end SingleValued

end Papers.arxiv_1412_1362
