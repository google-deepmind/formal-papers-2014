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

public import PaperLib.Topology.MetricSpace.QuasiMetric.QuasiHausdorff

/-!
# Definitions and Contraction Conditions for `arXiv:1412.1362v1`

This module defines the paper-specific predicates for single-valued and multi-valued maps on
$T_0$-ultra-quasi-metric spaces from Collins Amburo Agyingi and Yaé Ulrich Gaba,
*Common Coupled Fixed Point Theorems for Maps in a $T_0$-ultra-quasi-metric Space*
(`arXiv:1412.1362v1`).

## Main declarations

- `CoincidentallyCommuteAt`, `IsMultiCoincidentallyCommutingAt`: single- and multi-valued
  coincidental commutativity.
- `IsSingleJungckContraction`, `IsFiveTermJungckContraction`,
  `IsLiteralMinSingleJungckContraction`, `IsLiteralMinFiveTermJungckContraction`: single-valued
  Jungck contraction conditions under the repaired `x ≠ y` guard and literal `0 < min` guard.
- `IsMultiAgyingiContraction`, `IsMultiJungckContraction`, `IsLiteralMinMultiJungckContraction`,
  `IsRaoSeparationCondition`, `IsRaoCoincidenceSeparation`, `IsSymmAttainableRadius`:
  multi-valued contraction, separation, and radius-attainment predicates.

## Source correspondence

- `main.tex` (`arXiv:1412.1362v1`): Definition 3.1 (L99),
  Theorem 3.2 / Equation (2) (L105–108), Corollary 3.3 / Equation (5) (L201–210),
  Theorem 4.2 and Definition 4.3 (L237–241), Theorem 4.4 / Equation (7) (L247–250),
  Equation (8) (L254), and proof steps at L277, L312.

## Formalization Notes

See `README.md` (`## Formalization Notes`) for discrepancies in the
literal `0 < min` guard, unrestricted Equation (8), and symmetrized radius attainment.
-/

public section

open Filter Function Set Metric PaperLib.Metric

namespace Papers.arxiv_1412_1362

section SingleValuedDefs

variable {X : Type*}

/-- **Definition 3.1** (`main.tex:99`): Maps $f, T : X \to X$ *coincidentally commute* at
$z \in X$ if $T(f z) = f(T z)$. -/
@[expose] def CoincidentallyCommuteAt (f T : X → X) (z : X) : Prop :=
  T (f z) = f (T z)

lemma coincidentallyCommuteAt_def (f T : X → X) (z : X) :
    CoincidentallyCommuteAt f T z = (T (f z) = f (T z)) := rfl

@[simp, grind =]
lemma coincidentallyCommuteAt_iff {f T : X → X} {z : X} :
    CoincidentallyCommuteAt f T z ↔ T (f z) = f (T z) := Iff.rfl

/-- **Theorem 3.2, Equation (2)** (`main.tex:105-108`, repaired): Single-valued Jungck contraction
with the distinctness guard $x \ne y$ replacing the vacuous $0 < \min\{d(x, y), d(y, x)\}$ guard:
$$d(Tx, Ty) < \max\{d(fx, fy), d(Tx, fx), d(fy, Ty)\}.$$ -/
@[expose] def IsSingleJungckContraction (d : X → X → ℝ) (f T : X → X) : Prop :=
  ∀ ⦃x y : X⦄, x ≠ y →
    d (T x) (T y) < max (d (f x) (f y)) (max (d (T x) (f x)) (d (f y) (T y)))

lemma isSingleJungckContraction_def (d : X → X → ℝ) (f T : X → X) :
    IsSingleJungckContraction d f T =
      (∀ ⦃x y : X⦄, x ≠ y →
        d (T x) (T y) < max (d (f x) (f y)) (max (d (T x) (f x)) (d (f y) (T y)))) := rfl

@[simp, grind =]
lemma isSingleJungckContraction_iff {d : X → X → ℝ} {f T : X → X} :
    IsSingleJungckContraction d f T ↔
      ∀ ⦃x y : X⦄, x ≠ y →
        d (T x) (T y) < max (d (f x) (f y)) (max (d (T x) (f x)) (d (f y) (T y))) := Iff.rfl

/-- Literal **Equation (2)** (`main.tex:105-108`) guarded by $0 < \min\{d(x, y), d(y, x)\}$,
preserved to demonstrate its vacuousness on asymmetric $T_0$-ultra-quasi-metric spaces. -/
@[expose] def IsLiteralMinSingleJungckContraction (d : X → X → ℝ) (f T : X → X) : Prop :=
  ∀ ⦃x y : X⦄, 0 < min (d x y) (d y x) →
    d (T x) (T y) < max (d (f x) (f y)) (max (d (T x) (f x)) (d (f y) (T y)))

lemma isLiteralMinSingleJungckContraction_def (d : X → X → ℝ) (f T : X → X) :
    IsLiteralMinSingleJungckContraction d f T =
      (∀ ⦃x y : X⦄, 0 < min (d x y) (d y x) →
        d (T x) (T y) < max (d (f x) (f y)) (max (d (T x) (f x)) (d (f y) (T y)))) := rfl

@[simp, grind =]
lemma isLiteralMinSingleJungckContraction_iff {d : X → X → ℝ} {f T : X → X} :
    IsLiteralMinSingleJungckContraction d f T ↔
      ∀ ⦃x y : X⦄, 0 < min (d x y) (d y x) →
        d (T x) (T y) < max (d (f x) (f y)) (max (d (T x) (f x)) (d (f y) (T y))) := Iff.rfl

/-- **Corollary 3.3, Equation (5)** (`main.tex:202-205`, repaired): Five-term single-valued Jungck
contraction with distinctness guard $x \ne y$:
$$d(Tx, Ty) < \max\{d(Tx, Ty), d(Tx, fx), d(fy, Ty), d(fx, Ty), d(Tx, fy)\}.$$ -/
@[expose] def IsFiveTermJungckContraction (d : X → X → ℝ) (f T : X → X) : Prop :=
  ∀ ⦃x y : X⦄, x ≠ y →
    d (T x) (T y) <
      max (d (T x) (T y))
        (max (d (T x) (f x)) (max (d (f y) (T y)) (max (d (f x) (T y)) (d (T x) (f y)))))

lemma isFiveTermJungckContraction_def (d : X → X → ℝ) (f T : X → X) :
    IsFiveTermJungckContraction d f T =
      (∀ ⦃x y : X⦄, x ≠ y →
        d (T x) (T y) <
          max (d (T x) (T y))
            (max (d (T x) (f x))
              (max (d (f y) (T y)) (max (d (f x) (T y)) (d (T x) (f y)))))) := rfl

@[simp, grind =]
lemma isFiveTermJungckContraction_iff {d : X → X → ℝ} {f T : X → X} :
    IsFiveTermJungckContraction d f T ↔
      ∀ ⦃x y : X⦄, x ≠ y →
        d (T x) (T y) <
          max (d (T x) (T y))
            (max (d (T x) (f x))
              (max (d (f y) (T y)) (max (d (f x) (T y)) (d (T x) (f y))))) := Iff.rfl

/-- Literal **Equation (5)** (`main.tex:202-205`) guarded by $0 < \min\{d(x, y), d(y, x)\}$. -/
@[expose] def IsLiteralMinFiveTermJungckContraction (d : X → X → ℝ) (f T : X → X) : Prop :=
  ∀ ⦃x y : X⦄, 0 < min (d x y) (d y x) →
    d (T x) (T y) <
      max (d (T x) (T y))
        (max (d (T x) (f x)) (max (d (f y) (T y)) (max (d (f x) (T y)) (d (T x) (f y)))))

lemma isLiteralMinFiveTermJungckContraction_def (d : X → X → ℝ) (f T : X → X) :
    IsLiteralMinFiveTermJungckContraction d f T =
      (∀ ⦃x y : X⦄, 0 < min (d x y) (d y x) →
        d (T x) (T y) <
          max (d (T x) (T y))
            (max (d (T x) (f x))
              (max (d (f y) (T y)) (max (d (f x) (T y)) (d (T x) (f y)))))) := rfl

@[simp, grind =]
lemma isLiteralMinFiveTermJungckContraction_iff {d : X → X → ℝ} {f T : X → X} :
    IsLiteralMinFiveTermJungckContraction d f T ↔
      ∀ ⦃x y : X⦄, 0 < min (d x y) (d y x) →
        d (T x) (T y) <
          max (d (T x) (T y))
            (max (d (T x) (f x))
              (max (d (f y) (T y)) (max (d (f x) (T y)) (d (T x) (f y))))) := Iff.rfl

/-- In any $T_0$-ultra-quasi-metric space, the five-term contraction
`IsFiveTermJungckContraction` implies the three-term contraction `IsSingleJungckContraction`. -/
theorem IsFiveTermJungckContraction.isSingleJungckContraction {d : X → X → ℝ}
    [hd : IsT0UltraQuasiMetric d] {f T : X → X} (h : IsFiveTermJungckContraction d f T) :
    IsSingleJungckContraction d f T := by
  intro x y hxy
  have h5 := h hxy
  have h1 : d (f x) (T y) ≤ max (d (f x) (f y)) (d (f y) (T y)) :=
    hd.triangle_max (f x) (f y) (T y)
  have h2 : d (T x) (f y) ≤ max (d (T x) (f x)) (d (f x) (f y)) :=
    hd.triangle_max (T x) (f x) (f y)
  have hlt : d (T x) (T y) <
      max (d (T x) (f x)) (max (d (f y) (T y)) (max (d (f x) (T y)) (d (T x) (f y)))) := by
    rcases lt_max_iff.mp h5 with hself | hrest
    · exact False.elim ((lt_irrefl _) hself)
    · exact hrest
  refine hlt.trans_le (max_le ?_ (max_le ?_ (max_le ?_ ?_)))
  · exact le_max_of_le_right (le_max_left _ _)
  · exact le_max_of_le_right (le_max_right _ _)
  · exact h1.trans (max_le (le_max_left _ _) (le_max_of_le_right (le_max_right _ _)))
  · exact h2.trans (max_le (le_max_of_le_right (le_max_left _ _)) (le_max_left _ _))

end SingleValuedDefs

section MultiValuedDefs

variable {X : Type*}

/-- **Definition 4.3** (`main.tex:241`): Multi-valued coincidental commutativity:
$f : X \to X$ and $T : X \to \mathcal{P}(X)$ *coincidentally commute* at $z \in X$ if
$f z \in T z \implies f(T z) \subseteq T(f z)$. -/
@[expose] def IsMultiCoincidentallyCommutingAt (f : X → X) (T : X → Set X) (z : X) : Prop :=
  f z ∈ T z → f '' T z ⊆ T (f z)

lemma isMultiCoincidentallyCommutingAt_def (f : X → X) (T : X → Set X) (z : X) :
    IsMultiCoincidentallyCommutingAt f T z = (f z ∈ T z → f '' T z ⊆ T (f z)) := rfl

@[simp, grind =]
lemma isMultiCoincidentallyCommutingAt_iff {f : X → X} {T : X → Set X} {z : X} :
    IsMultiCoincidentallyCommutingAt f T z ↔ (f z ∈ T z → f '' T z ⊆ T (f z)) := Iff.rfl

/-- **Theorem 4.2** (`main.tex:237-239`): Multi-valued Agyingi contraction:
$$H(Tx, Ty) < \max\{d(x, y), d(Tx, x), d(y, Ty)\} \quad \text{for all } x \ne y.$$ -/
@[expose] def IsMultiAgyingiContraction (d : X → X → ℝ) (T : X → Set X) : Prop :=
  ∀ ⦃x y : X⦄, x ≠ y →
    quasiHausdorffDist d (T x) (T y) <
      max (d x y) (max (distSetPt d (T x) x) (distPtSet d y (T y)))

lemma isMultiAgyingiContraction_def (d : X → X → ℝ) (T : X → Set X) :
    IsMultiAgyingiContraction d T =
      (∀ ⦃x y : X⦄, x ≠ y →
        quasiHausdorffDist d (T x) (T y) <
          max (d x y) (max (distSetPt d (T x) x) (distPtSet d y (T y)))) := rfl

@[simp, grind =]
lemma isMultiAgyingiContraction_iff {d : X → X → ℝ} {T : X → Set X} :
    IsMultiAgyingiContraction d T ↔
      ∀ ⦃x y : X⦄, x ≠ y →
        quasiHausdorffDist d (T x) (T y) <
          max (d x y) (max (distSetPt d (T x) x) (distPtSet d y (T y))) := Iff.rfl

/-- **Theorem 4.4, Equation (7)** (`main.tex:247-250`, repaired): Multi-valued Jungck contraction
with distinctness guard $x \ne y$ replacing $0 < \min\{d(x, y), d(y, x)\}$:
$$H(Tx, Ty) < \max\{d(fx, fy), d(Tx, fx), d(fy, Ty)\}.$$ -/
@[expose] def IsMultiJungckContraction (d : X → X → ℝ) (f : X → X) (T : X → Set X) : Prop :=
  ∀ ⦃x y : X⦄, x ≠ y →
    quasiHausdorffDist d (T x) (T y) <
      max (d (f x) (f y)) (max (distSetPt d (T x) (f x)) (distPtSet d (f y) (T y)))

lemma isMultiJungckContraction_def (d : X → X → ℝ) (f : X → X) (T : X → Set X) :
    IsMultiJungckContraction d f T =
      (∀ ⦃x y : X⦄, x ≠ y →
        quasiHausdorffDist d (T x) (T y) <
          max (d (f x) (f y)) (max (distSetPt d (T x) (f x)) (distPtSet d (f y) (T y)))) := rfl

@[simp, grind =]
lemma isMultiJungckContraction_iff {d : X → X → ℝ} {f : X → X} {T : X → Set X} :
    IsMultiJungckContraction d f T ↔
      ∀ ⦃x y : X⦄, x ≠ y →
        quasiHausdorffDist d (T x) (T y) <
          max (d (f x) (f y)) (max (distSetPt d (T x) (f x)) (distPtSet d (f y) (T y))) :=
  Iff.rfl

/-- Literal **Equation (7)** (`main.tex:247-250`) guarded by $0 < \min\{d(x, y), d(y, x)\}$. -/
@[expose] def IsLiteralMinMultiJungckContraction (d : X → X → ℝ) (f : X → X) (T : X → Set X) :
    Prop :=
  ∀ ⦃x y : X⦄, 0 < min (d x y) (d y x) →
    quasiHausdorffDist d (T x) (T y) <
      max (d (f x) (f y)) (max (distSetPt d (T x) (f x)) (distPtSet d (f y) (T y)))

lemma isLiteralMinMultiJungckContraction_def (d : X → X → ℝ) (f : X → X) (T : X → Set X) :
    IsLiteralMinMultiJungckContraction d f T =
      (∀ ⦃x y : X⦄, 0 < min (d x y) (d y x) →
        quasiHausdorffDist d (T x) (T y) <
          max (d (f x) (f y)) (max (distSetPt d (T x) (f x)) (distPtSet d (f y) (T y)))) := rfl

@[simp, grind =]
lemma isLiteralMinMultiJungckContraction_iff {d : X → X → ℝ} {f : X → X} {T : X → Set X} :
    IsLiteralMinMultiJungckContraction d f T ↔
      ∀ ⦃x y : X⦄, 0 < min (d x y) (d y x) →
        quasiHausdorffDist d (T x) (T y) <
          max (d (f x) (f y)) (max (distSetPt d (T x) (f x)) (distPtSet d (f y) (T y))) :=
  Iff.rfl

/-- **Theorem 4.4, Equation (8)** (`main.tex:253-255`, literal): Unrestricted Rao–Kishore
separation condition:
$$d^s(fu, fx) \le \min\{H(Tu, Tfy), H(Tfy, Tu)\} \quad \forall x, y, u \in X \text{ with }
fx \in Ty.$$ -/
@[expose] def IsRaoSeparationCondition (d : X → X → ℝ) (f : X → X) (T : X → Set X) : Prop :=
  ∀ ⦃x y u : X⦄, f x ∈ T y →
    symmetrizeDist d (f u) (f x) ≤
      min (quasiHausdorffDist d (T u) (T (f y))) (quasiHausdorffDist d (T (f y)) (T u))

lemma isRaoSeparationCondition_def (d : X → X → ℝ) (f : X → X) (T : X → Set X) :
    IsRaoSeparationCondition d f T =
      (∀ ⦃x y u : X⦄, f x ∈ T y →
        symmetrizeDist d (f u) (f x) ≤
          min (quasiHausdorffDist d (T u) (T (f y))) (quasiHausdorffDist d (T (f y)) (T u))) :=
  rfl

@[simp, grind =]
lemma isRaoSeparationCondition_iff {d : X → X → ℝ} {f : X → X} {T : X → Set X} :
    IsRaoSeparationCondition d f T ↔
      ∀ ⦃x y u : X⦄, f x ∈ T y →
        symmetrizeDist d (f u) (f x) ≤
          min (quasiHausdorffDist d (T u) (T (f y))) (quasiHausdorffDist d (T (f y)) (T u)) :=
  Iff.rfl

/-- **Theorem 4.4, Equation (8)** (`main.tex:253-255`, repaired): Coincidence-restricted
Rao–Kishore separation condition: for all coincidence points $f x \in T x$ and $f u \in T u$,
$$d^s(fu, fx) \le \min\{H(Tu, Tfx), H(Tfx, Tu)\}.$$
Unlike the unrestricted quantification over all $u \in X$ (which together with
`IsMultiJungckContraction` collapses $X$ to a subsingleton), this restriction captures every
instance needed for common fixed point existence and uniqueness while remaining satisfiable on
infinite asymmetric spaces. -/
@[expose] def IsRaoCoincidenceSeparation (d : X → X → ℝ) (f : X → X) (T : X → Set X) : Prop :=
  ∀ ⦃x u : X⦄, f x ∈ T x → f u ∈ T u →
    symmetrizeDist d (f u) (f x) ≤
      min (quasiHausdorffDist d (T u) (T (f x))) (quasiHausdorffDist d (T (f x)) (T u))

lemma isRaoCoincidenceSeparation_def (d : X → X → ℝ) (f : X → X) (T : X → Set X) :
    IsRaoCoincidenceSeparation d f T =
      (∀ ⦃x u : X⦄, f x ∈ T x → f u ∈ T u →
        symmetrizeDist d (f u) (f x) ≤
          min (quasiHausdorffDist d (T u) (T (f x))) (quasiHausdorffDist d (T (f x)) (T u))) :=
  rfl

@[simp, grind =]
lemma isRaoCoincidenceSeparation_iff {d : X → X → ℝ} {f : X → X} {T : X → Set X} :
    IsRaoCoincidenceSeparation d f T ↔
      ∀ ⦃x u : X⦄, f x ∈ T x → f u ∈ T u →
        symmetrizeDist d (f u) (f x) ≤
          min (quasiHausdorffDist d (T u) (T (f x))) (quasiHausdorffDist d (T (f x)) (T u)) :=
  Iff.rfl

/-- The unrestricted condition `IsRaoSeparationCondition` implies `IsRaoCoincidenceSeparation`. -/
lemma IsRaoSeparationCondition.toIsRaoCoincidenceSeparation {d : X → X → ℝ} {f : X → X}
    {T : X → Set X} (h : IsRaoSeparationCondition d f T) : IsRaoCoincidenceSeparation d f T :=
  fun _ _ hx _ ↦ h hx

/-- Symmetrized radius attainability condition (`main.tex:277, 312`): for every $x \in X$, there
exists $u \in T x$ with $d^s(f x, u) \le \max\{d(T x, f x), d(f x, T x)\}$.
This inequality does not hold in general for joincompact sets in asymmetric $T_0$-ultra-quasi-metric
spaces, though it holds automatically when $d$ is symmetric or $T$ is singleton valued. -/
@[expose] def IsSymmAttainableRadius (d : X → X → ℝ) (f : X → X) (T : X → Set X) : Prop :=
  ∀ x : X, ∃ u ∈ T x,
    symmetrizeDist d (f x) u ≤ max (distSetPt d (T x) (f x)) (distPtSet d (f x) (T x))

lemma isSymmAttainableRadius_def (d : X → X → ℝ) (f : X → X) (T : X → Set X) :
    IsSymmAttainableRadius d f T =
      (∀ x : X, ∃ u ∈ T x,
        symmetrizeDist d (f x) u ≤ max (distSetPt d (T x) (f x)) (distPtSet d (f x) (T x))) :=
  rfl

@[simp, grind =]
lemma isSymmAttainableRadius_iff {d : X → X → ℝ} {f : X → X} {T : X → Set X} :
    IsSymmAttainableRadius d f T ↔
      ∀ x : X, ∃ u ∈ T x,
        symmetrizeDist d (f x) u ≤ max (distSetPt d (T x) (f x)) (distPtSet d (f x) (T x)) :=
  Iff.rfl

/-- On symmetric ultrametric spaces ($d(x, y) = d(y, x)$), every joincompact-valued map
automatically satisfies `IsSymmAttainableRadius`. -/
theorem isSymmAttainableRadius_of_symmetric {d : X → X → ℝ} [IsT0UltraQuasiMetric d]
    (hsym : ∀ x y, d x y = d y x) (f : X → X) {T : X → Set X} (hT : IsJoinCompactValued d T) :
    IsSymmAttainableRadius d f T := by
  intro x
  obtain ⟨u, hu, hdu⟩ := (hT x).exists_distPtSet_eq (f x)
  refine ⟨u, hu, ?_⟩
  have hs : symmetrizeDist d (f x) u = d (f x) u := by
    rw [symmetrizeDist_apply, hsym u (f x), max_self]
  rw [hs, hdu]
  exact le_max_right _ _

/-- Every singleton-valued map $T(x) = \{g(x)\}$ automatically satisfies
`IsSymmAttainableRadius`. -/
theorem isSymmAttainableRadius_of_singleton (d : X → X → ℝ) (f g : X → X) :
    IsSymmAttainableRadius d f (fun x ↦ {g x}) := by
  intro x
  refine ⟨g x, mem_singleton _, ?_⟩
  simp only [distSetPt_singleton, distPtSet_singleton, symmetrizeDist_apply, max_comm, le_rfl]

/-- Single-valued Jungck contraction for $f, g : X \to X$ is equivalent to multi-valued Jungck
contraction for $f$ and $x \mapsto \{g(x)\}$. -/
theorem isMultiJungckContraction_singleton_iff (d : X → X → ℝ) (f g : X → X) :
    IsMultiJungckContraction d f (fun x ↦ {g x}) ↔ IsSingleJungckContraction d f g := by
  simp only [isMultiJungckContraction_iff, isSingleJungckContraction_iff,
    quasiHausdorffDist_singleton, distSetPt_singleton, distPtSet_singleton]

end MultiValuedDefs

end Papers.arxiv_1412_1362
