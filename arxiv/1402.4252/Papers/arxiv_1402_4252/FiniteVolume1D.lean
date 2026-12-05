module

/- Source paper attribution (adapted work):
   Adapted from: José A. Carrillo, Alina Chertock, Yanghong Huang,
   "A Finite-Volume Method for Nonlinear Nonlocal Equations with a Gradient Flow Structure",
   arXiv:1402.4252v2, https://arxiv.org/abs/1402.4252, DOI 10.4208/cicp.160214.010814a.
   Copyright (c) 2014 José A. Carrillo, Alina Chertock, Yanghong Huang (retained under CC BY 3.0),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/,
   https://creativecommons.org/licenses/by/3.0/legalcode), provided without warranties (see
   Sections 5-6 of the license). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import PaperLib.NumericalAnalysis.FiniteVolume.SlopeLimiter
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta

/-!
# One-Dimensional Finite-Volume Scheme for Nonlinear Nonlocal Gradient Flows

Formalization of the 1D second-order positivity-preserving, entropy-dissipating finite-volume
method of Carrillo, Chertock, and Huang (`arXiv:1402.4252v2`, Subsection 2.1 and Section 3).
Quadrature and Equation (2.8) truncation error estimates live in
`Papers.arxiv_1402_4252.Quadrature1D`.

## Main declarations

- **Limiter**: `minmodList`, `minmod3`, `minmodList_pair`, `minmodList_neg`, `minmodList_perm`,
  `minmod3_bounds`, `reconstructedPoly1D`, `eastValue1D`, `westValue1D`, `half_east_add_west_1D`,
  `adaptiveMinmodSlope1D`, `adaptiveMinmodSlope1D_nonneg`,
  `exists_westValue1D_minmod3_neg_of_two_lt`, `firstOrderSlope1D`.
- **Semi-discrete 1D**: `posPart`, `negPart`, `discreteXi1D`, `discreteVel1D`, `upwindFlux1D`,
  `semiDiscreteRHS1D`.
- **Positivity & SSP-RK3**: `forwardEulerStep1D`, `forwardEulerStep1D_upwind_eq`,
  `forwardEuler1D_nonneg`, `forwardEuler1D_nonneg_Icc`, `sum_forwardEulerStep1D_Icc_eq`,
  `firstOrderEuler1D_nonneg`, `firstOrderEuler1D_nonneg_half_cfl`, `shuOsherStages_mem_of_convex`,
  `shuOsherRK3_mem_of_convex`, `semiDiscreteOp1D`, `semiDiscreteOp1DIcc`, `shuOsherRK3_1D_nonneg`,
  `shuOsherRK3_1D_nonneg_Icc`.
- **Entropy & witness**: `discreteEntropy1D`, `discreteDissipation1D`,
  `discreteDissipation1DGlobalMin`, `discreteDissipation1DGlobalMin_le_discreteDissipation1D`,
  `discreteEntropy1D_hasDerivAt_le`, `discreteVel1D_eq_zero_of_dissipation_zero`,
  `witness1D_positivity_and_mass`, `witness1D_strict_dissipation`.

## Source correspondence
`arxiv_preprint.tex` (Subsection 2.1, lines 156–370; Example 7,
line 834): Equations (2.1)–(2.7), Remarks 2.1–2.2, Theorem 2.3 (Equations (2.9)–(2.11)),
Remark 2.4, SSP-RK3, and Theorem 2.5 (Equations (2.12)–(2.13)).
-/
@[expose] public section
namespace Papers.arxiv_1402_4252

open NumericalAnalysis.FiniteVolume
/-! ### 1. Generalized Minmod Limiter and Adaptive Piecewise Linear Reconstruction -/
section GeneralizedMinmod

private lemma foldl_min_le (z : ℝ) (rest : List ℝ) : ∀ w ∈ z :: rest, rest.foldl min z ≤ w := by
  induction rest generalizing z with
  | nil => intro w hw; exact (List.mem_singleton.mp hw) ▸ le_rfl
  | cons a t ih =>
    intro w hw; simp only [List.foldl_cons]
    rcases List.mem_cons.mp hw with rfl | hwt
    · exact (ih (min w a) (min w a) (List.mem_cons_self ..)).trans (min_le_left w a)
    · rcases List.mem_cons.mp hwt with rfl | hwt'
      · exact (ih (min z w) (min z w) (List.mem_cons_self ..)).trans (min_le_right z w)
      · exact ih (min z a) w (List.mem_cons_of_mem _ hwt')
private lemma foldl_min_mem (z : ℝ) (rest : List ℝ) : rest.foldl min z ∈ z :: rest := by
  induction rest generalizing z with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp (ih (min z a)) with h | h
    · rw [h]; rcases min_choice z a with hm | hm <;> simp [hm]
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
private lemma le_foldl_max (z : ℝ) (rest : List ℝ) : ∀ w ∈ z :: rest, w ≤ rest.foldl max z := by
  induction rest generalizing z with
  | nil => intro w hw; exact (List.mem_singleton.mp hw) ▸ le_rfl
  | cons a t ih =>
    intro w hw; simp only [List.foldl_cons]
    rcases List.mem_cons.mp hw with rfl | hwt
    · exact (le_max_left w a).trans (ih (max w a) (max w a) (List.mem_cons_self ..))
    · rcases List.mem_cons.mp hwt with rfl | hwt'
      · exact (le_max_right z w).trans (ih (max z w) (max z w) (List.mem_cons_self ..))
      · exact ih (max z a) w (List.mem_cons_of_mem _ hwt')
private lemma foldl_max_mem (z : ℝ) (rest : List ℝ) : rest.foldl max z ∈ z :: rest := by
  induction rest generalizing z with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp (ih (max z a)) with h | h
    · rw [h]; rcases max_choice z a with hm | hm <;> simp [hm]
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
private lemma foldl_min_neg (z : ℝ) (rest : List ℝ) :
    (rest.map Neg.neg).foldl min (-z) = -(rest.foldl max z) := by
  induction rest generalizing z <;> simp [*, min_neg_neg]
private lemma foldl_max_neg (z : ℝ) (rest : List ℝ) :
    (rest.map Neg.neg).foldl max (-z) = -(rest.foldl min z) := by
  induction rest generalizing z <;> simp [*, max_neg_neg]
/-- Multi-argument generalized `minmod` slope limiter on a list of reals. -/
noncomputable def minmodList : List ℝ → ℝ
  | [] => 0
  | z :: rest => if ∀ w ∈ z :: rest, 0 < w then rest.foldl min z
    else if ∀ w ∈ z :: rest, w < 0 then rest.foldl max z else 0
@[simp, grind =] theorem minmodList_nil : minmodList [] = 0 := rfl
theorem minmodList_cons (z : ℝ) (rest : List ℝ) :
    minmodList (z :: rest) = if ∀ w ∈ z :: rest, 0 < w then rest.foldl min z
      else if ∀ w ∈ z :: rest, w < 0 then rest.foldl max z else 0 := rfl
@[simp, grind =] theorem minmodList_singleton (a : ℝ) : minmodList [a] = a := by
  rw [minmodList_cons]; rcases lt_trichotomy a 0 with ha | rfl | ha <;>
    simp [*, not_lt_of_ge, le_of_lt]
@[simp, grind =] theorem minmodList_zero_cons (rest : List ℝ) : minmodList (0 :: rest) = 0 := by
  rw [minmodList_cons,
    ite_eq_right_iff.mpr fun h ↦ absurd (h 0 (List.mem_cons_self ..)) (lt_irrefl 0),
    ite_eq_right_iff.mpr fun h ↦ absurd (h 0 (List.mem_cons_self ..)) (lt_irrefl 0)]
/-- Vanishing of `minmodList` whenever `0` belongs to the input list. -/
theorem minmodList_eq_zero_of_zero_mem {zs : List ℝ} (h0 : (0 : ℝ) ∈ zs) : minmodList zs = 0 := by
  cases zs with
  | nil => simp at h0
  | cons z rest =>
    rw [minmodList_cons, ite_eq_right_iff.mpr fun h ↦ absurd (h 0 h0) (lt_irrefl 0),
      ite_eq_right_iff.mpr fun h ↦ absurd (h 0 h0) (lt_irrefl 0)]
@[simp, grind =] theorem minmodList_replicate_succ (n : ℕ) (a : ℝ) :
    minmodList (List.replicate (n + 1) a) = a := by
  rw [List.replicate_succ, minmodList_cons]
  have hmem : ∀ w ∈ a :: List.replicate n a, w = a := fun w hw ↦
    (List.mem_cons.mp hw).elim id List.eq_of_mem_replicate
  have hmin : (List.replicate n a).foldl min a = a := le_antisymm
    (foldl_min_le a _ a (List.mem_cons_self ..)) (by rw [hmem _ (foldl_min_mem a _)])
  have hmax : (List.replicate n a).foldl max a = a := le_antisymm
    (by rw [hmem _ (foldl_max_mem a _)]) (le_foldl_max a _ a (List.mem_cons_self ..))
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd (h a (List.mem_cons_self ..)) (not_lt.mpr ha.le),
      ite_eq_left_iff.mpr fun h ↦ absurd (fun w hw ↦ hmem w hw ▸ ha) h, hmax]
  · exact minmodList_zero_cons _
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (fun w hw ↦ hmem w hw ▸ ha) h, hmin]
/-- Compatibility with two-argument `minmod`: `minmodList [a, b] = minmod a b`. -/
theorem minmodList_pair (a b : ℝ) : minmodList [a, b] = minmod a b := by
  rw [minmodList_cons, minmod_def]
  have hp : (∀ w ∈ [a, b], 0 < w) ↔ 0 < a ∧ 0 < b := by simp
  have hn : (∀ w ∈ [a, b], w < 0) ↔ a < 0 ∧ b < 0 := by simp
  simp only [hp, hn, List.foldl_cons, List.foldl_nil]

/-- Oddness of `minmodList`. -/
theorem minmodList_neg (zs : List ℝ) : minmodList (zs.map Neg.neg) = -minmodList zs := by
  cases zs with
  | nil => simp
  | cons z rest =>
    simp only [List.map_cons, minmodList_cons]
    have hnp : (∀ w ∈ (-z) :: rest.map Neg.neg, 0 < w) ↔ ∀ w ∈ z :: rest, w < 0 := by
      simp only [List.mem_cons, List.mem_map, forall_eq_or_imp, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂, neg_pos]
    have hpn : (∀ w ∈ (-z) :: rest.map Neg.neg, w < 0) ↔ ∀ w ∈ z :: rest, 0 < w := by
      simp only [List.mem_cons, List.mem_map, forall_eq_or_imp, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂, neg_lt_zero]
    by_cases hp : ∀ w ∈ z :: rest, 0 < w
    · have hp' : ¬ ∀ w ∈ (-z) :: rest.map Neg.neg, 0 < w :=
        fun h ↦ by linarith [hp z (List.mem_cons_self ..), hnp.mp h z (List.mem_cons_self ..)]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp'), ite_eq_left_iff.mpr
        (fun h ↦ absurd (hpn.mpr hp) h), ite_eq_left_iff.mpr (fun h ↦ absurd hp h), foldl_max_neg]
    · by_cases hn : ∀ w ∈ z :: rest, w < 0
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hnp.mpr hn) h), ite_eq_right_iff.mpr
          (fun h ↦ absurd h hp), ite_eq_left_iff.mpr (fun h ↦ absurd hn h), foldl_min_neg]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hnp.mp h) hn), ite_eq_right_iff.mpr
          (fun h ↦ absurd (hpn.mp h) hp), ite_eq_right_iff.mpr (fun h ↦ absurd h hp),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hn), neg_zero]
/-- Permutation invariance (full symmetry) of `minmodList`. -/
theorem minmodList_perm {zs ws : List ℝ} (h : zs.Perm ws) : minmodList zs = minmodList ws := by
  cases zs with
  | nil => rw [h.nil_eq]
  | cons z rest =>
    cases ws with
    | nil => exact absurd h.symm.nil_eq (by simp)
    | cons w rest' =>
      rw [minmodList_cons, minmodList_cons]
      have hpos : (∀ u ∈ z :: rest, 0 < u) ↔ (∀ u ∈ w :: rest', 0 < u) :=
        ⟨fun hp u hu ↦ hp u (h.mem_iff.mpr hu), fun hp u hu ↦ hp u (h.mem_iff.mp hu)⟩
      have hneg : (∀ u ∈ z :: rest, u < 0) ↔ (∀ u ∈ w :: rest', u < 0) :=
        ⟨fun hn u hu ↦ hn u (h.mem_iff.mpr hu), fun hn u hu ↦ hn u (h.mem_iff.mp hu)⟩
      by_cases hp1 : ∀ u ∈ z :: rest, 0 < u
      · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hp1 h'), ite_eq_left_iff.mpr
          (fun h' ↦ absurd (hpos.mp hp1) h')]
        exact le_antisymm (foldl_min_le z rest _ (h.mem_iff.mpr (foldl_min_mem w rest')))
          (foldl_min_le w rest' _ (h.mem_iff.mp (foldl_min_mem z rest)))
      · by_cases hn1 : ∀ u ∈ z :: rest, u < 0
        · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hp1), ite_eq_left_iff.mpr
            (fun h' ↦ absurd hn1 h'), ite_eq_right_iff.mpr (fun h' ↦ absurd (hpos.mpr h') hp1),
            ite_eq_left_iff.mpr (fun h' ↦ absurd (hneg.mp hn1) h')]
          exact le_antisymm (le_foldl_max w rest' _ (h.mem_iff.mp (foldl_max_mem z rest)))
            (le_foldl_max z rest _ (h.mem_iff.mpr (foldl_max_mem w rest')))
        · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hp1), ite_eq_right_iff.mpr
            (fun h' ↦ absurd h' hn1), ite_eq_right_iff.mpr (fun h' ↦ absurd (hpos.mpr h') hp1),
            ite_eq_right_iff.mpr (fun h' ↦ absurd (hneg.mpr h') hn1)]

/-- Three-argument `minmod` slope limiter, specialized from `minmodList`. -/
noncomputable def minmod3 (a b c : ℝ) : ℝ := minmodList [a, b, c]
theorem minmod3_def (a b c : ℝ) : minmod3 a b c = minmodList [a, b, c] := rfl
theorem minmod3_eq_ite (a b c : ℝ) :
    minmod3 a b c = if 0 < a ∧ 0 < b ∧ 0 < c then min a (min b c)
      else if a < 0 ∧ b < 0 ∧ c < 0 then max a (max b c) else 0 := by
  rw [minmod3_def, minmodList_cons]
  have hp : (∀ w ∈ [a, b, c], 0 < w) ↔ 0 < a ∧ 0 < b ∧ 0 < c := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  have hn : (∀ w ∈ [a, b, c], w < 0) ↔ a < 0 ∧ b < 0 ∧ c < 0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  simp only [hp, hn, List.foldl_cons, List.foldl_nil, min_assoc, max_assoc]
theorem minmod3_eq_minmod (a b c : ℝ) : minmod3 a b c = minmod a (minmod b c) := by
  rw [minmod3_eq_ite, minmod_def, minmod_def]; split_ifs <;> first | rfl | (exfalso; grind)
@[simp, grind =] theorem minmod3_self (a : ℝ) : minmod3 a a a = a := minmodList_replicate_succ 2 a
@[simp, grind =] theorem minmod3_zero_left (b c : ℝ) : minmod3 0 b c = 0 :=
  minmodList_zero_cons [b, c]
@[simp, grind =] theorem minmod3_zero_mid (a c : ℝ) : minmod3 a 0 c = 0 :=
  minmodList_eq_zero_of_zero_mem (by simp)
@[simp, grind =] theorem minmod3_zero_right (a b : ℝ) : minmod3 a b 0 = 0 :=
  minmodList_eq_zero_of_zero_mem (by simp)
theorem minmod3_comm_left (a b c : ℝ) : minmod3 a b c = minmod3 b a c :=
  minmodList_perm (List.Perm.swap b a [c])
theorem minmod3_comm_right (a b c : ℝ) : minmod3 a b c = minmod3 a c b :=
  minmodList_perm (List.Perm.cons a (List.Perm.swap c b []))
theorem minmod3_neg (a b c : ℝ) : minmod3 (-a) (-b) (-c) = -minmod3 a b c := by
  simpa [minmod3_def] using minmodList_neg [a, b, c]
theorem minmod3_mul_of_nonneg {k : ℝ} (hk : 0 ≤ k) (a b c : ℝ) :
    minmod3 (k * a) (k * b) (k * c) = k * minmod3 a b c := by
  rw [minmod3_eq_minmod, minmod3_eq_minmod, minmod_mul_of_nonneg hk, minmod_mul_of_nonneg hk]
/-- Interval containment and contraction bounds for `minmod3`. -/
theorem minmod3_bounds (a b c : ℝ) :
    (min 0 a ≤ minmod3 a b c ∧ minmod3 a b c ≤ max 0 a) ∧
    (min 0 b ≤ minmod3 a b c ∧ minmod3 a b c ≤ max 0 b) ∧
    (min 0 c ≤ minmod3 a b c ∧ minmod3 a b c ≤ max 0 c) ∧
    |minmod3 a b c| ≤ min |a| (min |b| |c|) := by
  rw [minmod3_eq_ite]; split_ifs with hp hn
  · have hpos := lt_min hp.1 (lt_min hp.2.1 hp.2.2)
    refine ⟨⟨(min_le_left _ _).trans hpos.le, (min_le_left _ _).trans (le_max_right _ _)⟩,
      ⟨(min_le_left _ _).trans hpos.le, ((min_le_right _ _).trans (min_le_left _ _)).trans
        (le_max_right _ _)⟩, ⟨(min_le_left _ _).trans hpos.le,
        ((min_le_right _ _).trans (min_le_right _ _)).trans (le_max_right _ _)⟩, ?_⟩
    rw [abs_of_pos hpos, abs_of_pos hp.1, abs_of_pos hp.2.1, abs_of_pos hp.2.2]
  · have hneg := max_lt hn.1 (max_lt hn.2.1 hn.2.2)
    refine ⟨⟨(min_le_right _ _).trans (le_max_left _ _), hneg.le.trans (le_max_left _ _)⟩,
      ⟨(min_le_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)),
        hneg.le.trans (le_max_left _ _)⟩, ⟨(min_le_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)), hneg.le.trans (le_max_left _ _)⟩, ?_⟩
    rw [abs_of_neg hneg, abs_of_neg hn.1, abs_of_neg hn.2.1, abs_of_neg hn.2.2]
    exact le_min (neg_le_neg (le_max_left _ _)) (le_min (neg_le_neg ((le_max_left _ _).trans
      (le_max_right _ _))) (neg_le_neg ((le_max_right _ _).trans (le_max_right _ _))))
  · exact ⟨⟨min_le_left _ _, le_max_left _ _⟩, ⟨min_le_left _ _, le_max_left _ _⟩,
      ⟨min_le_left _ _, le_max_left _ _⟩,
      by rw [abs_zero]; exact le_min (abs_nonneg a) (le_min (abs_nonneg b) (abs_nonneg c))⟩
/-- Piecewise linear cell reconstruction `ρ j + slope j * (x - cellCenter dx j)`. -/
def reconstructedPoly1D (ρ slope : ℤ → ℝ) (dx : ℝ) (j : ℤ) (x : ℝ) : ℝ :=
  ρ j + slope j * (x - cellCenter dx j)
/-- Right ("east") reconstructed interface trace `ρ j + (dx / 2) * slope j`. -/
noncomputable def eastValue1D (ρ slope : ℤ → ℝ) (dx : ℝ) (j : ℤ) : ℝ := ρ j + (dx / 2) * slope j
/-- Left ("west") reconstructed interface trace `ρ j - (dx / 2) * slope j`. -/
noncomputable def westValue1D (ρ slope : ℤ → ℝ) (dx : ℝ) (j : ℤ) : ℝ := ρ j - (dx / 2) * slope j
theorem reconstructedPoly1D_def (ρ slope : ℤ → ℝ) (dx : ℝ) (j : ℤ) (x : ℝ) :
    reconstructedPoly1D ρ slope dx j x = ρ j + slope j * (x - cellCenter dx j) := rfl
theorem eastValue1D_def (ρ slope : ℤ → ℝ) (dx : ℝ) (j : ℤ) :
    eastValue1D ρ slope dx j = ρ j + (dx / 2) * slope j := rfl
theorem westValue1D_def (ρ slope : ℤ → ℝ) (dx : ℝ) (j : ℤ) :
    westValue1D ρ slope dx j = ρ j - (dx / 2) * slope j := rfl
@[simp, grind =] theorem reconstructedPoly1D_cellCenter (ρ slope : ℤ → ℝ) (dx : ℝ) (j : ℤ) :
    reconstructedPoly1D ρ slope dx j (cellCenter dx j) = ρ j := by simp [reconstructedPoly1D_def]
@[simp, grind =] theorem reconstructedPoly1D_cellRightEdge (ρ slope : ℤ → ℝ) (dx : ℝ) (j : ℤ) :
    reconstructedPoly1D ρ slope dx j (cellRightEdge dx j) = eastValue1D ρ slope dx j := by
  rw [reconstructedPoly1D_def, eastValue1D_def, cellRightEdge_def, cellCenter_def]; ring
@[simp, grind =] theorem reconstructedPoly1D_cellLeftEdge (ρ slope : ℤ → ℝ) (dx : ℝ) (j : ℤ) :
    reconstructedPoly1D ρ slope dx j (cellLeftEdge dx j) = westValue1D ρ slope dx j := by
  rw [reconstructedPoly1D_def, westValue1D_def, cellLeftEdge_def, cellCenter_def]; ring
@[simp, grind =] theorem eastValue1D_zero_slope (ρ : ℤ → ℝ) (dx : ℝ) (j : ℤ) :
    eastValue1D ρ (fun _ ↦ 0) dx j = ρ j := by simp [eastValue1D_def]
@[simp, grind =] theorem westValue1D_zero_slope (ρ : ℤ → ℝ) (dx : ℝ) (j : ℤ) :
    westValue1D ρ (fun _ ↦ 0) dx j = ρ j := by simp [westValue1D_def]
/-- Exact left-sided interface limit of `reconstructedPoly1D` at `x_{j + 1/2}`. -/
theorem tendsto_reconstructedPoly1D_cellRightEdge (ρ slope : ℤ → ℝ) (dx : ℝ) (j : ℤ) :
    Filter.Tendsto (reconstructedPoly1D ρ slope dx j)
      (nhdsWithin (cellRightEdge dx j) (Set.Iio (cellRightEdge dx j)))
      (nhds (eastValue1D ρ slope dx j)) := by
  have hc : Continuous (reconstructedPoly1D ρ slope dx j) := by
    change Continuous (fun x ↦ ρ j + slope j * (x - cellCenter dx j)); fun_prop
  rw [← reconstructedPoly1D_cellRightEdge]
  exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
/-- Exact right-sided interface limit of `reconstructedPoly1D` at `x_{j - 1/2}`. -/
theorem tendsto_reconstructedPoly1D_cellLeftEdge (ρ slope : ℤ → ℝ) (dx : ℝ) (j : ℤ) :
    Filter.Tendsto (reconstructedPoly1D ρ slope dx j)
      (nhdsWithin (cellLeftEdge dx j) (Set.Ioi (cellLeftEdge dx j)))
      (nhds (westValue1D ρ slope dx j)) := by
  have hc : Continuous (reconstructedPoly1D ρ slope dx j) := by
    change Continuous (fun x ↦ ρ j + slope j * (x - cellCenter dx j)); fun_prop
  rw [← reconstructedPoly1D_cellLeftEdge]
  exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
/-- Cell-average consistency identity `(ρ_j^E + ρ_j^W) / 2 = ρ_j`. -/
theorem half_east_add_west_1D (ρ s : ℤ → ℝ) (dx : ℝ) (j : ℤ) :
    (eastValue1D ρ s dx j + westValue1D ρ s dx j) / 2 = ρ j := by
  rw [eastValue1D_def, westValue1D_def]; ring
/-- Exact cell average of `reconstructedPoly1D` over cell `j` equals `ρ j` for `dx ≠ 0`. -/
theorem cellAverageInt_reconstructedPoly1D {dx : ℝ} (hdx : dx ≠ 0) (ρ s : ℤ → ℝ) (j : ℤ) :
    cellAverageInt dx (reconstructedPoly1D ρ s dx j) j = ρ j := by
  rw [cellAverageInt_def, smul_eq_mul, show ∫ x in cellLeftEdge dx j..cellRightEdge dx j,
      reconstructedPoly1D ρ s dx j x = dx * ρ j by
    simp_rw [reconstructedPoly1D_def]
    have h2 : IntervalIntegrable (fun x : ℝ ↦ s j * (x - cellCenter dx j))
        MeasureTheory.volume (cellLeftEdge dx j) (cellRightEdge dx j) :=
      (by fun_prop : Continuous fun x : ℝ ↦ s j * (x - cellCenter dx j)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add intervalIntegrable_const h2, intervalIntegral.integral_const,
      smul_eq_mul, cellRightEdge_sub_cellLeftEdge, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x) (cellCenter dx j),
      integral_id, cellLeftEdge_def, cellRightEdge_def, cellCenter_def]; ring,
    inv_mul_cancel_left₀ hdx]
/-- Adaptive generalized minmod slope limiter. -/
noncomputable def adaptiveMinmodSlope1D (θ dx : ℝ) (ρ : ℤ → ℝ) (j : ℤ) : ℝ :=
  if 0 ≤ eastValue1D ρ (centralDiff dx ρ) dx j ∧ 0 ≤ westValue1D ρ (centralDiff dx ρ) dx j
  then centralDiff dx ρ j
  else minmod3 (θ * forwardDiff dx ρ j) (centralDiff dx ρ j) (θ * backwardDiff dx ρ j)
theorem adaptiveMinmodSlope1D_def (θ dx : ℝ) (ρ : ℤ → ℝ) (j : ℤ) :
    adaptiveMinmodSlope1D θ dx ρ j = if 0 ≤ eastValue1D ρ (centralDiff dx ρ) dx j ∧
        0 ≤ westValue1D ρ (centralDiff dx ρ) dx j then centralDiff dx ρ j
      else minmod3 (θ * forwardDiff dx ρ j) (centralDiff dx ρ j) (θ * backwardDiff dx ρ j) := rfl
private lemma adaptive_half_step_nonneg {ρC ρN θ dx s : ℝ} (hdx : 0 < dx) (hθ0 : 0 ≤ θ)
    (hθ2 : θ ≤ 2) (hC : 0 ≤ ρC) (hN : 0 ≤ ρN) (hs0 : 0 ≤ s)
    (hbd : s ≤ max 0 (θ * (dx⁻¹ * (ρC - ρN)))) : 0 ≤ ρC - (dx / 2) * s := by
  rcases hs0.eq_or_lt with rfl | hs_pos
  · linarith
  · have hpos : 0 ≤ θ * (dx⁻¹ * (ρC - ρN)) := by
      by_contra hlt; rw [not_le] at hlt; linarith [hbd, max_eq_left hlt.le]
    have hmul : (dx / 2) * s ≤ (θ / 2) * (ρC - ρN) :=
      (mul_le_mul_of_nonneg_left (hbd.trans_eq (max_eq_right hpos))
        (by positivity : 0 ≤ dx / 2)).trans_eq (by field_simp [hdx.ne'])
    have hdiff : 0 ≤ ρC - ρN := by
      rcases hθ0.eq_or_lt with rfl | hθp
      · simp at hbd; linarith
      · nlinarith [inv_pos.mpr hdx]
    linarith [mul_le_of_le_one_left hdiff (by linarith : θ / 2 ≤ 1)]
/-- Positivity preservation of `adaptiveMinmodSlope1D` for `0 < dx` and `0 ≤ θ ≤ 2`. -/
theorem adaptiveMinmodSlope1D_nonneg {θ dx : ℝ} (hdx : 0 < dx) (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2)
    {ρ : ℤ → ℝ} {j : ℤ} (hL : 0 ≤ ρ (j - 1)) (hC : 0 ≤ ρ j) (hR : 0 ≤ ρ (j + 1)) :
    0 ≤ eastValue1D ρ (adaptiveMinmodSlope1D θ dx ρ) dx j ∧
      0 ≤ westValue1D ρ (adaptiveMinmodSlope1D θ dx ρ) dx j := by
  rw [eastValue1D_def, westValue1D_def, adaptiveMinmodSlope1D_def]; split_ifs with hc
  · simpa [eastValue1D_def, westValue1D_def] using hc
  · set s := minmod3 (θ * forwardDiff dx ρ j) (centralDiff dx ρ j) (θ * backwardDiff dx ρ j)
    have hbd := minmod3_bounds (θ * forwardDiff dx ρ j) (centralDiff dx ρ j)
      (θ * backwardDiff dx ρ j)
    rcases le_total 0 s with hs | hs
    · have hw := adaptive_half_step_nonneg hdx hθ0 hθ2 hC hL hs
        (by simpa [s, backwardDiff_def, smul_eq_mul] using hbd.2.2.1.2)
      exact ⟨by nlinarith, hw⟩
    · have hfw : -s ≤ max 0 (θ * (dx⁻¹ * (ρ j - ρ (j + 1)))) := by
        have h1 : min 0 (θ * (dx⁻¹ * (ρ (j + 1) - ρ j))) ≤ s := by
          simpa [s, forwardDiff_def, smul_eq_mul] using hbd.1.1
        have hmn : min 0 (θ * (dx⁻¹ * (ρ (j + 1) - ρ j))) =
            -max 0 (θ * (dx⁻¹ * (ρ j - ρ (j + 1)))) := by
          rcases le_total 0 (θ * (dx⁻¹ * (ρ (j + 1) - ρ j))) with h | h <;>
            simp [h, show θ * (dx⁻¹ * (ρ j - ρ (j + 1))) =
              -(θ * (dx⁻¹ * (ρ (j + 1) - ρ j))) by ring]
        linarith
      have he := adaptive_half_step_nonneg hdx hθ0 hθ2 hC hR (neg_nonneg.mpr hs) hfw
      exact ⟨by linarith, by nlinarith⟩
/-- Sharpness counterexample for `θ ≤ 2`: raw `minmod3` produces `westValue1D < 0`. -/
theorem exists_westValue1D_minmod3_neg_of_two_lt {θ dx : ℝ} (hθ : 2 < θ) (hdx : 0 < dx)
    (j : ℤ) :
    ∃ ρ : ℤ → ℝ, (∀ k, 0 ≤ ρ k) ∧
      westValue1D ρ (fun k ↦ minmod3 (θ * forwardDiff dx ρ k) (centralDiff dx ρ k)
        (θ * backwardDiff dx ρ k)) dx j < 0 := by
  let ρ : ℤ → ℝ := fun k ↦ if k = j then 1 else if k = j + 1 then 2 * θ else 0
  refine ⟨ρ, fun k ↦ by dsimp [ρ]; split_ifs <;> linarith, ?_⟩
  have hρm : ρ (j - 1) = 0 := by simp [ρ, show j - 1 ≠ j by omega, show j - 1 ≠ j + 1 by omega]
  have hρc : ρ j = 1 := by simp [ρ]
  have hρp : ρ (j + 1) = 2 * θ := by simp [ρ, show j + 1 ≠ j by omega]
  have hslope : minmod3 (θ * forwardDiff dx ρ j) (centralDiff dx ρ j)
      (θ * backwardDiff dx ρ j) = θ / dx := by
    rw [show θ * forwardDiff dx ρ j = θ * (2 * θ - 1) / dx by
        rw [forwardDiff_def, smul_eq_mul, hρp, hρc]; ring,
      show centralDiff dx ρ j = θ / dx by
        rw [centralDiff_def, smul_eq_mul, hρp, hρm]; field_simp [hdx.ne']; ring,
      show θ * backwardDiff dx ρ j = θ / dx by rw [backwardDiff_def, smul_eq_mul, hρc, hρm]; ring,
      minmod3_eq_ite, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨div_pos (mul_pos (by linarith)
        (by linarith)) hdx, div_pos (by linarith) hdx, div_pos (by linarith) hdx⟩ h),
      min_self, min_eq_right (div_le_div_of_nonneg_right (by nlinarith) hdx.le)]
  rw [westValue1D_def, hslope, hρc, show 1 - dx / 2 * (θ / dx) = 1 - θ / 2 by field_simp [hdx.ne']]
  linarith
/-- First-order piecewise constant slope `0`. -/
def firstOrderSlope1D : ℤ → ℝ := fun _ ↦ 0
theorem firstOrderSlope1D_def : firstOrderSlope1D = fun _ ↦ (0 : ℝ) := rfl
@[simp, grind =] theorem firstOrderSlope1D_apply (j : ℤ) : firstOrderSlope1D j = 0 := rfl
@[simp, grind =] theorem eastValue1D_firstOrderSlope1D (ρ : ℤ → ℝ) (dx : ℝ) (j : ℤ) :
    eastValue1D ρ firstOrderSlope1D dx j = ρ j := by simp [eastValue1D_def]
@[simp, grind =] theorem westValue1D_firstOrderSlope1D (ρ : ℤ → ℝ) (dx : ℝ) (j : ℤ) :
    westValue1D ρ firstOrderSlope1D dx j = ρ j := by simp [westValue1D_def]
theorem firstOrderSlope1D_nonneg_values {ρ : ℤ → ℝ} {j : ℤ} (hρ : 0 ≤ ρ j) (dx : ℝ) :
    0 ≤ eastValue1D ρ firstOrderSlope1D dx j ∧
      0 ≤ westValue1D ρ firstOrderSlope1D dx j := by simp [hρ]
end GeneralizedMinmod
/-! ### 2. 1D Numerical Flux, Discrete Chemical Potential, and Semi-Discrete Scheme -/
section SemiDiscreteScheme1D
/-- Positive part `u⁺ = max u 0`. -/
def posPart (u : ℝ) : ℝ := max u 0
/-- Negative part `u⁻ = min u 0`. -/
def negPart (u : ℝ) : ℝ := min u 0
theorem posPart_def (u : ℝ) : posPart u = max u 0 := rfl
theorem negPart_def (u : ℝ) : negPart u = min u 0 := rfl
@[simp, grind =] theorem posPart_zero : posPart 0 = 0 := by simp [posPart_def]
@[simp, grind =] theorem negPart_zero : negPart 0 = 0 := by simp [negPart_def]
theorem posPart_nonneg (u : ℝ) : 0 ≤ posPart u := le_max_right u 0
theorem negPart_nonpos (u : ℝ) : negPart u ≤ 0 := min_le_right u 0
theorem posPart_add_negPart (u : ℝ) : posPart u + negPart u = u := by
  rw [posPart_def, negPart_def]; rcases le_total u 0 with h | h <;> simp [h]
theorem posPart_sub_negPart (u : ℝ) : posPart u - negPart u = |u| := by
  rw [posPart_def, negPart_def]
  rcases le_total u 0 with h | h <;> simp [h, abs_of_nonpos, abs_of_nonneg]
theorem mul_posPart_eq (u : ℝ) : u * posPart u = (posPart u) ^ 2 := by
  rw [posPart_def]; rcases le_total u 0 with h | h <;> simp [h, sq]
theorem mul_negPart_eq (u : ℝ) : u * negPart u = (negPart u) ^ 2 := by
  rw [negPart_def]; rcases le_total u 0 with h | h <;> simp [h, sq]
theorem posPart_sq_add_negPart_sq (u : ℝ) : (posPart u) ^ 2 + (negPart u) ^ 2 = u ^ 2 := by
  rw [posPart_def, negPart_def]; rcases le_total u 0 with h | h <;> simp [h]
/-- Quadratic lower bound `u * (u⁺ a + u⁻ b) ≥ u^2 min(a, b)`. -/
theorem mul_upwindFlux_ge_sq_mul_min (u a b : ℝ) :
    u ^ 2 * min a b ≤ u * (posPart u * a + negPart u * b) := by
  calc u ^ 2 * min a b = ((posPart u) ^ 2 + (negPart u) ^ 2) * min a b := by
        rw [posPart_sq_add_negPart_sq]
    _ ≤ (posPart u) ^ 2 * a + (negPart u) ^ 2 * b := by
      rw [add_mul]; exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left a b) (sq_nonneg _))
        (mul_le_mul_of_nonneg_left (min_le_right a b) (sq_nonneg _))
    _ = u * (posPart u * a + negPart u * b) := by rw [← mul_posPart_eq, ← mul_negPart_eq]; ring
/-- Discrete chemical potential `ξ_j = Δx ∑_{i=-M}^M W_{j-i} ρ_i + H'(ρ_j) + V(x_j)`. -/
def discreteXi1D (M : ℕ) (dx : ℝ) (W : ℤ → ℝ) (H' V : ℝ → ℝ) (ρ : ℤ → ℝ) (j : ℤ) : ℝ :=
  dx * (∑ i ∈ Finset.Icc (-(M : ℤ)) M, W (j - i) * ρ i) + H' (ρ j) + V (cellCenter dx j)
/-- Discrete interface velocity `u_{j+1/2} = -(ξ_{j+1} - ξ_j) / Δx`. -/
noncomputable def discreteVel1D (dx : ℝ) (ξ : ℤ → ℝ) (j : ℤ) : ℝ := -(ξ (j + 1) - ξ j) / dx
/-- Upwind numerical flux `F_{j+1/2} = u_{j+1/2}⁺ ρ_j^E + u_{j+1/2}⁻ ρ_{j+1}^W`. -/
def upwindFlux1D (u ρE ρW : ℤ → ℝ) (j : ℤ) : ℝ :=
  posPart (u j) * ρE j + negPart (u j) * ρW (j + 1)
/-- Semi-discrete 1D finite-volume right-hand side `-(F_{j+1/2} - F_{j-1/2}) / Δx`. -/
noncomputable def semiDiscreteRHS1D (dx : ℝ) (F : ℤ → ℝ) (j : ℤ) : ℝ := -(F j - F (j - 1)) / dx
theorem discreteXi1D_def (M : ℕ) (dx : ℝ) (W : ℤ → ℝ) (H' V : ℝ → ℝ) (ρ : ℤ → ℝ) (j : ℤ) :
    discreteXi1D M dx W H' V ρ j =
      dx * (∑ i ∈ Finset.Icc (-(M : ℤ)) M, W (j - i) * ρ i) + H' (ρ j) + V (cellCenter dx j) := rfl
theorem discreteVel1D_def (dx : ℝ) (ξ : ℤ → ℝ) (j : ℤ) :
    discreteVel1D dx ξ j = -(ξ (j + 1) - ξ j) / dx := rfl
theorem upwindFlux1D_def (u ρE ρW : ℤ → ℝ) (j : ℤ) :
    upwindFlux1D u ρE ρW j = posPart (u j) * ρE j + negPart (u j) * ρW (j + 1) := rfl
theorem semiDiscreteRHS1D_def (dx : ℝ) (F : ℤ → ℝ) (j : ℤ) :
    semiDiscreteRHS1D dx F j = -(F j - F (j - 1)) / dx := rfl
@[simp] theorem discreteVel1D_const (dx c : ℝ) (j : ℤ) :
    discreteVel1D dx (fun _ ↦ c) j = 0 := by simp [discreteVel1D_def]
@[simp, grind =] theorem upwindFlux1D_zero_vel (ρE ρW : ℤ → ℝ) (j : ℤ) :
    upwindFlux1D (fun _ ↦ 0) ρE ρW j = 0 := by simp [upwindFlux1D_def]
@[simp] theorem semiDiscreteRHS1D_const_flux (dx c : ℝ) (j : ℤ) :
    semiDiscreteRHS1D dx (fun _ ↦ c) j = 0 := by simp [semiDiscreteRHS1D_def]
end SemiDiscreteScheme1D

/-! ### 3. Theorem 2.3: Positivity Preservation, Conservation, and SSP-RK3 -/

section PositivityAndSSPRK3
/-- Explicit forward Euler update `ρ_j^{n+1} = ρ_j^n - (dt / dx) * (F_j - F_{j-1})`. -/
noncomputable def forwardEulerStep1D (dt dx : ℝ) (ρ F : ℤ → ℝ) (j : ℤ) : ℝ :=
  ρ j - (dt / dx) * (F j - F (j - 1))
theorem forwardEulerStep1D_def (dt dx : ℝ) (ρ F : ℤ → ℝ) (j : ℤ) :
    forwardEulerStep1D dt dx ρ F j = ρ j - (dt / dx) * (F j - F (j - 1)) := rfl
@[simp, grind =] theorem forwardEulerStep1D_zero_dt (dx : ℝ) (ρ F : ℤ → ℝ) (j : ℤ) :
    forwardEulerStep1D 0 dx ρ F j = ρ j := by simp [forwardEulerStep1D_def]
theorem forwardEulerStep1D_eq_conservativeUpdate (dt dx : ℝ) (ρ F : ℤ → ℝ) (j : ℤ) :
    forwardEulerStep1D dt dx ρ F j = conservativeUpdate dt dx ρ F j := by
  rw [forwardEulerStep1D_def, conservativeUpdate_def, smul_eq_mul]
/-- Exact convex-combination identity (Equation (2.11)) for a forward Euler upwind step. -/
theorem forwardEulerStep1D_upwind_eq {dt dx : ℝ} {ρ u ρE ρW : ℤ → ℝ} {j : ℤ}
    (havg : (ρE j + ρW j) / 2 = ρ j) :
    forwardEulerStep1D dt dx ρ (upwindFlux1D u ρE ρW) j =
      (dt / dx) * posPart (u (j - 1)) * ρE (j - 1) +
        (1 / 2 - (dt / dx) * posPart (u j)) * ρE j +
        (1 / 2 + (dt / dx) * negPart (u (j - 1))) * ρW j +
        (-((dt / dx) * negPart (u j))) * ρW (j + 1) := by
  rw [forwardEulerStep1D_def, ← havg, upwindFlux1D_def, upwindFlux1D_def, sub_add_cancel]; ring

private lemma forwardEuler1D_nonneg_step {lam a ρEm ρE ρW ρWp um u : ℝ}
    (hlam : 0 ≤ lam) (hlam_a : lam * a ≤ 1 / 2) (hEm : 0 ≤ ρEm) (hEc : 0 ≤ ρE)
    (hWc : 0 ≤ ρW) (hWp : 0 ≤ ρWp) (hum : -negPart um ≤ a) (hu : posPart u ≤ a) :
    0 ≤ lam * posPart um * ρEm + (1 / 2 - lam * posPart u) * ρE +
      (1 / 2 + lam * negPart um) * ρW + (-(lam * negPart u)) * ρWp :=
  add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg hlam (posPart_nonneg _)) hEm)
    (mul_nonneg (by linarith [mul_le_mul_of_nonneg_left hu hlam, hlam_a]) hEc))
    (mul_nonneg (by linarith [mul_le_mul_of_nonneg_left hum hlam, hlam_a]) hWc))
    (mul_nonneg (by rw [← mul_neg]; exact mul_nonneg hlam (neg_nonneg.mpr (negPart_nonpos _))) hWp)

/-- 1D Positivity Preservation on `ℤ` under CFL bound `2 * a * dt ≤ dx`. -/
theorem forwardEuler1D_nonneg {dt dx a : ℝ} {ρ u ρE ρW : ℤ → ℝ}
    (hdx : 0 < dx) (hdt : 0 ≤ dt) (havg : ∀ k, (ρE k + ρW k) / 2 = ρ k)
    (hE : ∀ k, 0 ≤ ρE k) (hW : ∀ k, 0 ≤ ρW k)
    (hu : ∀ k, posPart (u k) ≤ a ∧ -negPart (u k) ≤ a) (hcfl : 2 * a * dt ≤ dx) :
    ∀ j, 0 ≤ forwardEulerStep1D dt dx ρ (upwindFlux1D u ρE ρW) j := fun j ↦ by
  rw [forwardEulerStep1D_upwind_eq (havg j)]
  exact forwardEuler1D_nonneg_step (div_nonneg hdt hdx.le)
    (by rw [div_mul_eq_mul_div, div_le_div_iff₀ hdx zero_lt_two]; linarith)
    (hE (j - 1)) (hE j) (hW j) (hW (j + 1)) (hu (j - 1)).2 (hu j).1
/-- Division-form corollary of `forwardEuler1D_nonneg` for `0 < a` and `dt ≤ dx / (2 * a)`. -/
theorem forwardEuler1D_nonneg_of_le_div {dt dx a : ℝ} {ρ u ρE ρW : ℤ → ℝ}
    (hdx : 0 < dx) (hdt : 0 ≤ dt) (ha : 0 < a) (havg : ∀ k, (ρE k + ρW k) / 2 = ρ k)
    (hE : ∀ k, 0 ≤ ρE k) (hW : ∀ k, 0 ≤ ρW k)
    (hu : ∀ k, posPart (u k) ≤ a ∧ -negPart (u k) ≤ a) (hcfl : dt ≤ dx / (2 * a)) :
    ∀ j, 0 ≤ forwardEulerStep1D dt dx ρ (upwindFlux1D u ρE ρW) j :=
  forwardEuler1D_nonneg hdx hdt havg hE hW hu (by linarith [(le_div_iff₀ (by positivity)).mp hcfl])
/-- 1D Positivity Preservation on `Finset.Icc (-M) M` with discrete no-flux boundary conditions. -/
theorem forwardEuler1D_nonneg_Icc {M : ℕ} {dt dx a : ℝ} {ρ u ρE ρW F : ℤ → ℝ}
    (hdx : 0 < dx) (hdt : 0 ≤ dt) (hFL : F (-(M : ℤ) - 1) = 0) (hFR : F M = 0)
    (hF_int : ∀ k ∈ Finset.Ico (-(M : ℤ)) M, F k = upwindFlux1D u ρE ρW k)
    (havg : ∀ j ∈ Finset.Icc (-(M : ℤ)) M, (ρE j + ρW j) / 2 = ρ j)
    (hE : ∀ j ∈ Finset.Icc (-(M : ℤ)) M, 0 ≤ ρE j)
    (hW : ∀ j ∈ Finset.Icc (-(M : ℤ)) M, 0 ≤ ρW j)
    (hu : ∀ k ∈ Finset.Ico (-(M : ℤ)) M, posPart (u k) ≤ a ∧ -negPart (u k) ≤ a)
    (hcfl : 2 * a * dt ≤ dx) :
    ∀ j ∈ Finset.Icc (-(M : ℤ)) M, 0 ≤ forwardEulerStep1D dt dx ρ F j := by
  intro j hj; rw [Finset.mem_Icc] at hj
  have hlam_a : (dt / dx) * a ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hdx zero_lt_two]; linarith
  rcases eq_or_lt_of_le (show -(M : ℤ) ≤ M by omega) with hM0 | hMpos
  · have hj0 : j = -(M : ℤ) ∧ j = M := ⟨by omega, by omega⟩
    rw [forwardEulerStep1D_def, ← havg j (Finset.mem_Icc.mpr hj), show F j = 0 by rw [hj0.2, hFR],
      show F (j - 1) = 0 by rw [hj0.1, hFL], sub_zero, mul_zero, sub_zero]
    exact div_nonneg (add_nonneg (hE j (Finset.mem_Icc.mpr hj)) (hW j (Finset.mem_Icc.mpr hj)))
      zero_le_two
  · have ha0 : 0 ≤ a := (posPart_nonneg (u (-(M : ℤ)))).trans
      (hu (-(M : ℤ)) (Finset.mem_Ico.mpr ⟨le_rfl, hMpos⟩)).1
    let um := if -(M : ℤ) < j then u (j - 1) else 0; let uj := if j < M then u j else 0
    let ρEm := if -(M : ℤ) < j then ρE (j - 1) else 0; let ρWp := if j < M then ρW (j + 1) else 0
    have hFm : F (j - 1) = posPart um * ρEm + negPart um * ρW j := by
      by_cases h : -(M : ℤ) < j
      · simp [um, ρEm, h, hF_int (j - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩),
          upwindFlux1D_def]
      · simp only [um, ρEm, ite_eq_right_iff.mpr fun h' ↦ absurd h' h, posPart_zero, negPart_zero,
          zero_mul, add_zero]; rw [show j = -(M : ℤ) by omega, hFL]
    have hFp : F j = posPart uj * ρE j + negPart uj * ρWp := by
      by_cases h : j < M
      · simp [uj, ρWp, h, hF_int j (Finset.mem_Ico.mpr ⟨hj.1, h⟩), upwindFlux1D_def]
      · simp only [uj, ρWp, ite_eq_right_iff.mpr fun h' ↦ absurd h' h, posPart_zero, negPart_zero,
          zero_mul, add_zero]; rw [show j = M by omega, hFR]
    rw [show forwardEulerStep1D dt dx ρ F j = (dt / dx) * posPart um * ρEm +
        (1 / 2 - (dt / dx) * posPart uj) * ρE j + (1 / 2 + (dt / dx) * negPart um) * ρW j +
        (-((dt / dx) * negPart uj)) * ρWp by
      rw [forwardEulerStep1D_def, hFp, hFm, ← havg j (Finset.mem_Icc.mpr hj)]; ring]
    exact forwardEuler1D_nonneg_step (div_nonneg hdt hdx.le) hlam_a
      (by by_cases h : -(M : ℤ) < j <;>
        [simpa [ρEm, h] using hE (j - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩); simp [ρEm, h]])
      (hE j (Finset.mem_Icc.mpr hj)) (hW j (Finset.mem_Icc.mpr hj))
      (by by_cases h : j < M <;>
        [simpa [ρWp, h] using hW (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩); simp [ρWp, h]])
      (by by_cases h : -(M : ℤ) < j <;> [simpa [um, h] using
        (hu (j - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).2; simpa [um, h] using ha0])
      (by by_cases h : j < M <;> [simpa [uj, h] using
        (hu j (Finset.mem_Ico.mpr ⟨hj.1, h⟩)).1; simpa [uj, h] using ha0])
/-- Division-form corollary of `forwardEuler1D_nonneg_Icc`. -/
theorem forwardEuler1D_nonneg_Icc_of_le_div {M : ℕ} {dt dx a : ℝ} {ρ u ρE ρW F : ℤ → ℝ}
    (hdx : 0 < dx) (hdt : 0 ≤ dt) (ha : 0 < a) (hFL : F (-(M : ℤ) - 1) = 0) (hFR : F M = 0)
    (hF_int : ∀ k ∈ Finset.Ico (-(M : ℤ)) M, F k = upwindFlux1D u ρE ρW k)
    (havg : ∀ j ∈ Finset.Icc (-(M : ℤ)) M, (ρE j + ρW j) / 2 = ρ j)
    (hE : ∀ j ∈ Finset.Icc (-(M : ℤ)) M, 0 ≤ ρE j)
    (hW : ∀ j ∈ Finset.Icc (-(M : ℤ)) M, 0 ≤ ρW j)
    (hu : ∀ k ∈ Finset.Ico (-(M : ℤ)) M, posPart (u k) ≤ a ∧ -negPart (u k) ≤ a)
    (hcfl : dt ≤ dx / (2 * a)) :
    ∀ j ∈ Finset.Icc (-(M : ℤ)) M, 0 ≤ forwardEulerStep1D dt dx ρ F j :=
  forwardEuler1D_nonneg_Icc hdx hdt hFL hFR hF_int havg hE hW hu
    (by linarith [(le_div_iff₀ (by positivity)).mp hcfl])
/-- Discrete total mass conservation over `Finset.Icc (-M) M` under no-flux BCs. -/
theorem sum_forwardEulerStep1D_Icc_eq (M : ℕ) (dt dx : ℝ) (ρ F : ℤ → ℝ)
    (hFL : F (-(M : ℤ) - 1) = 0) (hFR : F M = 0) :
    ∑ j ∈ Finset.Icc (-(M : ℤ)) M, forwardEulerStep1D dt dx ρ F j =
      ∑ j ∈ Finset.Icc (-(M : ℤ)) M, ρ j := by
  simp_rw [forwardEulerStep1D_eq_conservativeUpdate]
  exact sum_Icc_conservativeUpdate_eq_of_flux_eq dt dx ρ F (by omega) (by rw [hFR, hFL])
/-- First-order 1D positivity preservation under the sharp CFL condition `a * dt ≤ dx`. -/
theorem firstOrderEuler1D_nonneg {dt dx a : ℝ} {ρ u : ℤ → ℝ} (hdx : 0 < dx) (hdt : 0 ≤ dt)
    (hρ : ∀ k, 0 ≤ ρ k) (hu : ∀ j, posPart (u j) - negPart (u (j - 1)) ≤ a) (hcfl : a * dt ≤ dx) :
    ∀ j, 0 ≤ forwardEulerStep1D dt dx ρ (upwindFlux1D u ρ ρ) j := fun j ↦ by
  rw [forwardEulerStep1D_def, upwindFlux1D_def, upwindFlux1D_def, sub_add_cancel,
    show ρ j - (dt / dx) * (posPart (u j) * ρ j + negPart (u j) * ρ (j + 1) -
        (posPart (u (j - 1)) * ρ (j - 1) + negPart (u (j - 1)) * ρ j)) =
      (dt / dx) * posPart (u (j - 1)) * ρ (j - 1) +
        (1 - (dt / dx) * (posPart (u j) - negPart (u (j - 1)))) * ρ j +
        (-((dt / dx) * negPart (u j))) * ρ (j + 1) by ring]
  have hlam : 0 ≤ dt / dx := div_nonneg hdt hdx.le
  have hlam_a : (dt / dx) * a ≤ 1 := by rw [div_mul_eq_mul_div, div_le_one hdx]; linarith
  exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg hlam (posPart_nonneg _)) (hρ (j - 1)))
    (mul_nonneg (by linarith [mul_le_mul_of_nonneg_left (hu j) hlam, hlam_a]) (hρ j)))
    (mul_nonneg (by rw [← mul_neg]; exact mul_nonneg hlam (neg_nonneg.mpr (negPart_nonpos _)))
      (hρ (j + 1)))
/-- Sharp division-form first-order positivity preservation (`dt ≤ dx / a`). -/
theorem firstOrderEuler1D_nonneg_of_le_div {dt dx a : ℝ} {ρ u : ℤ → ℝ} (hdx : 0 < dx)
    (hdt : 0 ≤ dt) (ha : 0 < a) (hρ : ∀ k, 0 ≤ ρ k)
    (hu : ∀ j, posPart (u j) - negPart (u (j - 1)) ≤ a) (hcfl : dt ≤ dx / a) :
    ∀ j, 0 ≤ forwardEulerStep1D dt dx ρ (upwindFlux1D u ρ ρ) j :=
  firstOrderEuler1D_nonneg hdx hdt hρ hu (by linarith [(le_div_iff₀ ha).mp hcfl])
/-- First-order positivity preservation under `dt ≤ dx / (2 * a)`. -/
theorem firstOrderEuler1D_nonneg_half_cfl {dt dx a : ℝ} {ρ u : ℤ → ℝ} (hdx : 0 < dx)
    (hdt : 0 ≤ dt) (ha : 0 < a) (hρ : ∀ k, 0 ≤ ρ k)
    (hu : ∀ j, posPart (u j) - negPart (u (j - 1)) ≤ a) (hcfl : dt ≤ dx / (2 * a)) :
    ∀ j, 0 ≤ forwardEulerStep1D dt dx ρ (upwindFlux1D u ρ ρ) j :=
  firstOrderEuler1D_nonneg hdx hdt hρ hu
    (by have h2 := (le_div_iff₀ (by positivity : 0 < 2 * a)).mp hcfl; nlinarith)
/-- General convex-set preservation for any Shu–Osher Strong Stability Preserving RK scheme. -/
theorem shuOsherStages_mem_of_convex {V : Type*} [AddCommGroup V] [Module ℝ V]
    {K : Set V} (hK : Convex ℝ K) {L : V → V} {α β : ℕ → ℕ → ℝ} {τFE Δt : ℝ} {s : ℕ}
    {u₀ : V} (hu₀ : u₀ ∈ K) (hFE : ∀ τ ∈ Set.Icc 0 τFE, ∀ u ∈ K, forwardEulerStep L τ u ∈ K)
    (hα_nonneg : ∀ i, 1 ≤ i → i ≤ s → ∀ k : Fin i, 0 ≤ α i k)
    (hα_sum : ∀ i, 1 ≤ i → i ≤ s → (∑ k : Fin i, α i k) = 1)
    (hβ_nonneg : ∀ i, 1 ≤ i → i ≤ s → ∀ k : Fin i, 0 ≤ β i k) (hΔt : 0 ≤ Δt)
    (hcfl : ∀ i, 1 ≤ i → i ≤ s → ∀ k : Fin i, Δt * β i k ≤ τFE * α i k) :
    ∀ i ≤ s, shuOsherStages α β L Δt u₀ i ∈ K := by
  intro i hi; induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => simpa only [shuOsherStages_zero] using hu₀
    | succ m =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
      let τ : Fin (m + 1) → ℝ := fun k ↦
        if α (m + 1) k = 0 then 0 else Δt * β (m + 1) k / α (m + 1) k
      let v : Fin (m + 1) → V := fun k ↦ if α (m + 1) k = 0 then u₀
        else forwardEulerStep L (τ k) (shuOsherStages α β L Δt u₀ k)
      have hterm : ∀ k : Fin (m + 1), α (m + 1) k • shuOsherStages α β L Δt u₀ k +
          (Δt * β (m + 1) k) • L (shuOsherStages α β L Δt u₀ k) = α (m + 1) k • v k := fun k ↦ by
        by_cases hα0 : α (m + 1) k = 0
        · simp [v, hα0, le_antisymm (by simpa [hα0] using hcfl (m + 1) hm1 hi k)
            (mul_nonneg hΔt (hβ_nonneg (m + 1) hm1 hi k))]
        · simp only [v, τ, hα0, ↓reduceIte, forwardEulerStep_apply, smul_add, smul_smul]
          rw [mul_div_cancel₀ _ hα0]
      rw [(shuOsherStages_succ α β L Δt u₀ m).trans (Finset.sum_congr rfl fun k _ ↦ hterm k)]
      refine hK.sum_mem (fun k _ ↦ hα_nonneg (m + 1) hm1 hi k) (hα_sum (m + 1) hm1 hi)
        fun k _ ↦ ?_
      by_cases hα0 : α (m + 1) k = 0
      · simp [v, hα0, hu₀]
      · have hα_pos : 0 < α (m + 1) k :=
          lt_of_le_of_ne (hα_nonneg (m + 1) hm1 hi k) (Ne.symm hα0)
        simpa [v, hα0] using hFE (τ k) (by
          simp only [τ, hα0, ↓reduceIte, Set.mem_Icc]
          exact ⟨div_nonneg (mul_nonneg hΔt (hβ_nonneg (m + 1) hm1 hi k)) hα_pos.le,
            (div_le_iff₀ hα_pos).mpr (hcfl (m + 1) hm1 hi k)⟩)
          _ (ih k k.isLt ((Nat.le_of_lt_succ k.isLt).trans (Nat.le_of_succ_le hi)))

/-- Optimal 3-stage SSP-RK3 convex-set preservation. -/
theorem shuOsherRK3_mem_of_convex {V : Type*} [AddCommGroup V] [Module ℝ V]
    {K : Set V} (hK : Convex ℝ K) {L : V → V} {Δt : ℝ} {u₀ : V} (hu₀ : u₀ ∈ K)
    (hFE : ∀ u ∈ K, forwardEulerStep L Δt u ∈ K) :
    ∀ i ≤ 3, shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ i ∈ K := by
  have hst := ButcherTableau.isStageSolution_iff_forall.mp
    (shuOsherRK3Tableau_isStageSolution L Δt u₀)
  have h0 : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 0 = u₀ := shuOsherStages_zero ..
  have h1 : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 1 =
      forwardEulerStep L Δt u₀ := by
    have hs1 := (hst 1).symm; rw [Fin.sum_univ_three] at hs1
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      shuOsherRK3Tableau_matrix_one_zero, one_smul,
      shuOsherRK3Tableau_matrix_of_le (by decide : (1 : Fin 3) ≤ 1),
      shuOsherRK3Tableau_matrix_of_le (by decide : (1 : Fin 3) ≤ 2), zero_smul, add_zero] at hs1
    rw [hs1, h0, forwardEulerStep_apply]
  have hs2 := (hst 2).symm; rw [Fin.sum_univ_three] at hs2
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    shuOsherRK3Tableau_matrix_two_zero, shuOsherRK3Tableau_matrix_two_one,
    shuOsherRK3Tableau_matrix_of_le (by decide : (2 : Fin 3) ≤ 2), zero_smul, add_zero] at hs2
  have hL0 : Δt • L u₀ = shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 1 - u₀ := by
    rw [h1, forwardEulerStep_apply]; abel
  have h2 : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 2 = (3 / 4 : ℝ) • u₀ +
      (1 / 4 : ℝ) • forwardEulerStep L Δt
        (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 1) := by
    rw [hs2, h0, forwardEulerStep_apply, smul_add, smul_add, smul_comm Δt (1 / 4 : ℝ) (L u₀), hL0]
    module
  have h3 : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 3 = (1 / 3 : ℝ) • u₀ +
      (2 / 3 : ℝ) • forwardEulerStep L Δt
        (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 2) := by
    have hs3 := shuOsherStages_three_eq_stageOut L Δt u₀
    rw [ButcherTableau.stageOut_apply, Fin.sum_univ_three] at hs3
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, shuOsherRK3Tableau_weights_zero,
      shuOsherRK3Tableau_weights_one, shuOsherRK3Tableau_weights_two] at hs3
    have hL1 : Δt • L (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 1) =
        (4 : ℝ) • (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 2 - u₀) -
          (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 1 - u₀) := by
      rw [hs2, h0, smul_add, smul_comm Δt (1 / 4 : ℝ) (L u₀), smul_comm Δt (1 / 4 : ℝ), hL0]
      module
    rw [hs3, h0, forwardEulerStep_apply, smul_add, smul_add, smul_comm Δt (1 / 6 : ℝ) (L u₀),
      smul_comm Δt (1 / 6 : ℝ), smul_comm Δt (2 / 3 : ℝ), hL0, hL1]; module
  have hu1 := h1 ▸ hFE u₀ hu₀
  have hu2 := h2 ▸ hK (a := 3 / 4) (b := 1 / 4) hu₀ (hFE _ hu1) (by norm_num) (by norm_num)
    (by norm_num)
  have hu3 := h3 ▸ hK (a := 1 / 3) (b := 2 / 3) hu₀ (hFE _ hu2) (by norm_num) (by norm_num)
    (by norm_num)
  intro i hi; interval_cases i
  · rw [h0]; exact hu₀
  · exact hu1
  · exact hu2
  · exact hu3
/-- Semi-discrete 1D finite-volume operator on `ℤ → ℝ`. -/
noncomputable def semiDiscreteOp1D (dx : ℝ) (vel slope : (ℤ → ℝ) → ℤ → ℝ) (ρ : ℤ → ℝ) :
    ℤ → ℝ :=
  semiDiscreteRHS1D dx (upwindFlux1D (vel ρ) (fun j ↦ eastValue1D ρ (slope ρ) dx j)
    (fun j ↦ westValue1D ρ (slope ρ) dx j))
/-- Semi-discrete 1D finite-volume operator restricted to `[-M, M]` with no-flux BCs. -/
noncomputable def semiDiscreteOp1DIcc (M : ℕ) (dx : ℝ) (vel slope : (ℤ → ℝ) → ℤ → ℝ)
    (ρ : ℤ → ℝ) : ℤ → ℝ :=
  semiDiscreteRHS1D dx (fun k ↦ if -(M : ℤ) ≤ k ∧ k < M then
    upwindFlux1D (vel ρ) (fun j ↦ eastValue1D ρ (slope ρ) dx j)
      (fun j ↦ westValue1D ρ (slope ρ) dx j) k else 0)
theorem semiDiscreteOp1D_def (dx : ℝ) (vel slope : (ℤ → ℝ) → ℤ → ℝ) (ρ : ℤ → ℝ) :
    semiDiscreteOp1D dx vel slope ρ = semiDiscreteRHS1D dx (upwindFlux1D (vel ρ)
      (fun j ↦ eastValue1D ρ (slope ρ) dx j) (fun j ↦ westValue1D ρ (slope ρ) dx j)) := rfl
theorem semiDiscreteOp1DIcc_def (M : ℕ) (dx : ℝ) (vel slope : (ℤ → ℝ) → ℤ → ℝ) (ρ : ℤ → ℝ) :
    semiDiscreteOp1DIcc M dx vel slope ρ = semiDiscreteRHS1D dx (fun k ↦
      if -(M : ℤ) ≤ k ∧ k < M then upwindFlux1D (vel ρ) (fun j ↦ eastValue1D ρ (slope ρ) dx j)
        (fun j ↦ westValue1D ρ (slope ρ) dx j) k else 0) := rfl
/-- Equivalence between `forwardEulerStep` on `semiDiscreteOp1D` and `forwardEulerStep1D`. -/
theorem forwardEulerStep_semiDiscreteOp1D_eq (dt dx : ℝ) (vel slope : (ℤ → ℝ) → ℤ → ℝ)
    (ρ : ℤ → ℝ) (j : ℤ) :
    forwardEulerStep (semiDiscreteOp1D dx vel slope) dt ρ j =
      forwardEulerStep1D dt dx ρ (upwindFlux1D (vel ρ)
        (fun k ↦ eastValue1D ρ (slope ρ) dx k) (fun k ↦ westValue1D ρ (slope ρ) dx k)) j := by
  rw [forwardEulerStep_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    semiDiscreteOp1D_def, semiDiscreteRHS1D_def, forwardEulerStep1D_def]; ring
/-- Equivalence between `forwardEulerStep` on `semiDiscreteOp1DIcc` and `forwardEulerStep1D`. -/
theorem forwardEulerStep_semiDiscreteOp1DIcc_eq (M : ℕ) (dt dx : ℝ) (vel slope : (ℤ → ℝ) → ℤ → ℝ)
    (ρ : ℤ → ℝ) (j : ℤ) :
    forwardEulerStep (semiDiscreteOp1DIcc M dx vel slope) dt ρ j =
      forwardEulerStep1D dt dx ρ (fun k ↦ if -(M : ℤ) ≤ k ∧ k < M then
        upwindFlux1D (vel ρ) (fun i ↦ eastValue1D ρ (slope ρ) dx i)
          (fun i ↦ westValue1D ρ (slope ρ) dx i) k else 0) j := by
  rw [forwardEulerStep_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    semiDiscreteOp1DIcc_def, semiDiscreteRHS1D_def, forwardEulerStep1D_def]; ring
/-- 1D SSP-RK3 positivity preservation on `ℤ` with `adaptiveMinmodSlope1D`. -/
theorem shuOsherRK3_1D_nonneg {K : Set (ℤ → ℝ)} (hK : Convex ℝ K)
    (hK_nn : ∀ ρ ∈ K, ∀ j, 0 ≤ ρ j) {dt dx θ : ℝ} {vel : (ℤ → ℝ) → ℤ → ℝ} {ρ₀ : ℤ → ℝ}
    (hρ₀ : ρ₀ ∈ K) (hstep_K : ∀ ρ ∈ K,
      forwardEulerStep (semiDiscreteOp1D dx vel (adaptiveMinmodSlope1D θ dx)) dt ρ ∈ K) :
    ∀ i ≤ 3, ∀ j, 0 ≤ shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
      (semiDiscreteOp1D dx vel (adaptiveMinmodSlope1D θ dx)) dt ρ₀ i j :=
  fun i hi j ↦ hK_nn _ (shuOsherRK3_mem_of_convex hK hρ₀ hstep_K i hi) j
/-- 1D SSP-RK3 positivity preservation and mass conservation on `Finset.Icc (-M) M`. -/
theorem shuOsherRK3_1D_nonneg_Icc {M : ℕ} {K : Set (ℤ → ℝ)} (hK : Convex ℝ K)
    (hK_nn : ∀ ρ ∈ K, ∀ j ∈ Finset.Icc (-(M : ℤ)) M, 0 ≤ ρ j)
    {dt dx θ : ℝ} {vel : (ℤ → ℝ) → ℤ → ℝ} {ρ₀ : ℤ → ℝ} (hρ₀ : ρ₀ ∈ K)
    (hstep_K : ∀ ρ ∈ K,
      forwardEulerStep (semiDiscreteOp1DIcc M dx vel (adaptiveMinmodSlope1D θ dx)) dt ρ ∈ K) :
    (∀ i ≤ 3, ∀ j ∈ Finset.Icc (-(M : ℤ)) M, 0 ≤ shuOsherStages shuOsherRK3Alpha
      shuOsherRK3Beta (semiDiscreteOp1DIcc M dx vel (adaptiveMinmodSlope1D θ dx)) dt ρ₀ i j) ∧
    (∀ i ≤ 3, ∑ j ∈ Finset.Icc (-(M : ℤ)) M, shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
      (semiDiscreteOp1DIcc M dx vel (adaptiveMinmodSlope1D θ dx)) dt ρ₀ i j =
      ∑ j ∈ Finset.Icc (-(M : ℤ)) M, ρ₀ j) := by
  let L := semiDiscreteOp1DIcc M dx vel (adaptiveMinmodSlope1D θ dx)
  let Kmass : Set (ℤ → ℝ) := K ∩ {ρ | ∑ j ∈ Finset.Icc (-(M : ℤ)) M, ρ j =
    ∑ j ∈ Finset.Icc (-(M : ℤ)) M, ρ₀ j}
  have hKm_conv : Convex ℝ Kmass := hK.inter fun x hx y hy a b _ _ hab ↦ by
    change ∑ j ∈ Finset.Icc (-(M : ℤ)) M, (a * x j + b * y j) = _
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx, hy, ← add_mul, hab,
      one_mul]
  have hKm_step : ∀ ρ ∈ Kmass, forwardEulerStep L dt ρ ∈ Kmass := fun ρ hρ ↦ ⟨hstep_K ρ hρ.1, by
    change (∑ j ∈ Finset.Icc (-(M : ℤ)) M,
        forwardEulerStep (semiDiscreteOp1DIcc M dx vel (adaptiveMinmodSlope1D θ dx)) dt ρ j) = _
    simp_rw [forwardEulerStep_semiDiscreteOp1DIcc_eq]
    rw [sum_forwardEulerStep1D_Icc_eq M dt dx ρ _ (ite_eq_right_iff.mpr fun h ↦ absurd h.1
      (by omega)) (ite_eq_right_iff.mpr fun h ↦ absurd h.2 (by omega)), hρ.2]⟩
  have hall := shuOsherRK3_mem_of_convex hKm_conv ⟨hρ₀, rfl⟩ hKm_step
  exact ⟨fun i hi j hj ↦ hK_nn _ (hall i hi).1 j hj, fun i hi ↦ (hall i hi).2⟩
end PositivityAndSSPRK3
/-! ### 4. Theorem 2.5: Discrete Entropy Dissipation and Steady States -/

section DiscreteEntropyDissipation

/-- Discrete free energy (Equation (2.12)) over cells `[-M, M]`. -/
noncomputable def discreteEntropy1D (M : ℕ) (dx : ℝ) (W : ℤ → ℝ) (H V : ℝ → ℝ) (ρ : ℤ → ℝ) : ℝ :=
  dx * ∑ j ∈ Finset.Icc (-(M : ℤ)) M, ((1 / 2 : ℝ) * dx *
    (∑ i ∈ Finset.Icc (-(M : ℤ)) M, W (j - i) * ρ i) * ρ j + H (ρ j) + V (cellCenter dx j) * ρ j)
/-- Local-minimum discrete entropy dissipation functional. -/
def discreteDissipation1D (M : ℕ) (dx : ℝ) (u ρE ρW : ℤ → ℝ) : ℝ :=
  dx * ∑ j ∈ Finset.Ico (-(M : ℤ)) M, (u j) ^ 2 * min (ρE j) (ρW (j + 1))
/-- Global-minimum discrete entropy dissipation functional (Equation (2.13)). -/
noncomputable def discreteDissipation1DGlobalMin (M : ℕ) (dx : ℝ) (u ρE ρW : ℤ → ℝ) : ℝ :=
  if h : (Finset.Ico (-(M : ℤ)) M).Nonempty then
    let m := (Finset.Ico (-(M : ℤ)) M).inf' h fun k ↦ min (ρE k) (ρW (k + 1))
    dx * ∑ j ∈ Finset.Ico (-(M : ℤ)) M, (u j) ^ 2 * m
  else 0
theorem discreteEntropy1D_def (M : ℕ) (dx : ℝ) (W : ℤ → ℝ) (H V : ℝ → ℝ) (ρ : ℤ → ℝ) :
    discreteEntropy1D M dx W H V ρ = dx * ∑ j ∈ Finset.Icc (-(M : ℤ)) M, ((1 / 2 : ℝ) * dx *
      (∑ i ∈ Finset.Icc (-(M : ℤ)) M, W (j - i) * ρ i) * ρ j + H (ρ j) +
        V (cellCenter dx j) * ρ j) := rfl
theorem discreteDissipation1D_def (M : ℕ) (dx : ℝ) (u ρE ρW : ℤ → ℝ) :
    discreteDissipation1D M dx u ρE ρW =
      dx * ∑ j ∈ Finset.Ico (-(M : ℤ)) M, (u j) ^ 2 * min (ρE j) (ρW (j + 1)) := rfl
theorem discreteDissipation1DGlobalMin_def (M : ℕ) (dx : ℝ) (u ρE ρW : ℤ → ℝ) :
    discreteDissipation1DGlobalMin M dx u ρE ρW =
      if h : (Finset.Ico (-(M : ℤ)) M).Nonempty then
        let m := (Finset.Ico (-(M : ℤ)) M).inf' h fun k ↦ min (ρE k) (ρW (k + 1))
        dx * ∑ j ∈ Finset.Ico (-(M : ℤ)) M, (u j) ^ 2 * m
      else 0 := rfl
@[simp, grind =] theorem discreteDissipation1D_zero (dx : ℝ) (u ρE ρW : ℤ → ℝ) :
    discreteDissipation1D 0 dx u ρE ρW = 0 := by simp [discreteDissipation1D_def]
@[simp, grind =] theorem discreteDissipation1DGlobalMin_zero (dx : ℝ) (u ρE ρW : ℤ → ℝ) :
    discreteDissipation1DGlobalMin 0 dx u ρE ρW = 0 := by simp [discreteDissipation1DGlobalMin_def]
/-- Domination of global-min dissipation by local-min dissipation for `0 ≤ dx`. -/
theorem discreteDissipation1DGlobalMin_le_discreteDissipation1D {M : ℕ} {dx : ℝ}
    (hdx : 0 ≤ dx) (u ρE ρW : ℤ → ℝ) :
    discreteDissipation1DGlobalMin M dx u ρE ρW ≤ discreteDissipation1D M dx u ρE ρW := by
  rw [discreteDissipation1DGlobalMin_def, discreteDissipation1D_def]; split_ifs with hne
  · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦
      mul_le_mul_of_nonneg_left (Finset.inf'_le _ hj) (sq_nonneg _)) hdx
  · simp only [Finset.not_nonempty_iff_eq_empty] at hne; simp [hne]
/-- Nonnegativity of `discreteDissipation1D` when `0 ≤ dx` and traces are nonnegative. -/
theorem discreteDissipation1D_nonneg {M : ℕ} {dx : ℝ} (hdx : 0 ≤ dx) (u : ℤ → ℝ)
    {ρE ρW : ℤ → ℝ} (hρ : ∀ j ∈ Finset.Ico (-(M : ℤ)) M, 0 ≤ ρE j ∧ 0 ≤ ρW (j + 1)) :
    0 ≤ discreteDissipation1D M dx u ρE ρW := by
  rw [discreteDissipation1D_def]
  exact mul_nonneg hdx (Finset.sum_nonneg fun j hj ↦
    mul_nonneg (sq_nonneg _) (le_min (hρ j hj).1 (hρ j hj).2))
/-- Discrete integration by parts on `[jMin, jMax]` under no-flux boundary conditions. -/
theorem sum_Icc_mul_sub_pred_eq (ξ F : ℤ → ℝ) {jMin jMax : ℤ} (hj : jMin ≤ jMax)
    (hFL : F (jMin - 1) = 0) (hFR : F jMax = 0) :
    ∑ j ∈ Finset.Icc jMin jMax, ξ j * (F j - F (j - 1)) =
      ∑ j ∈ Finset.Ico jMin jMax, (ξ j - ξ (j + 1)) * F j := by
  have h1 : ∑ j ∈ Finset.Icc jMin jMax, ξ j * F j = ∑ j ∈ Finset.Ico jMin jMax, ξ j * F j := by
    rw [show Finset.Icc jMin jMax = insert jMax (Finset.Ico jMin jMax) by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp), hFR, mul_zero, zero_add]
  have h2 : ∑ j ∈ Finset.Icc jMin jMax, ξ j * F (j - 1) =
      ∑ j ∈ Finset.Ico jMin jMax, ξ (j + 1) * F j := by
    have hbij : ∑ j ∈ Finset.Icc jMin jMax, ξ j * F (j - 1) =
        ∑ k ∈ Finset.Icc (jMin - 1) (jMax - 1), ξ (k + 1) * F k :=
      Finset.sum_bij (fun j _ ↦ j - 1) (fun j hj' ↦ by simp only [Finset.mem_Icc] at *; omega)
        (fun a _ b _ h ↦ by omega)
        (fun k hk ↦ ⟨k + 1, by simp only [Finset.mem_Icc] at *; omega, by omega⟩)
        (fun j _ ↦ by rw [sub_add_cancel])
    have hj_sub : jMin - 1 ≤ jMax - 1 := Int.sub_le_sub_right hj 1
    rw [hbij, show Finset.Icc (jMin - 1) (jMax - 1) = insert (jMin - 1) (Finset.Ico jMin jMax) by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp), hFL, mul_zero, zero_add]
  simp_rw [mul_sub, Finset.sum_sub_distrib, h1, h2, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring
/-- Exact time derivative of `discreteEntropy1D` along the semi-discrete ODE. -/
theorem discreteEntropy1D_hasDerivAt_eq {M : ℕ} {dx t : ℝ} {W : ℤ → ℝ} {H H' V : ℝ → ℝ}
    {ρ F : ℝ → ℤ → ℝ} (hdx : dx ≠ 0) (hW : ∀ k, W (-k) = W k)
    (hρ : ∀ j ∈ Finset.Icc (-(M : ℤ)) M,
      HasDerivAt (fun τ ↦ ρ τ j) (-(F t j - F t (j - 1)) / dx) t)
    (hH : ∀ j ∈ Finset.Icc (-(M : ℤ)) M, HasDerivAt H (H' (ρ t j)) (ρ t j))
    (hFL : F t (-(M : ℤ) - 1) = 0) (hFR : F t M = 0) :
    let u := discreteVel1D dx (discreteXi1D M dx W H' V (ρ t))
    HasDerivAt (fun τ ↦ discreteEntropy1D M dx W H V (ρ τ))
      (-dx * ∑ j ∈ Finset.Ico (-(M : ℤ)) M, u j * F t j) t := by
  intro u; set S : Finset ℤ := Finset.Icc (-(M : ℤ)) M
  let rhs : ℤ → ℝ := fun j ↦ -(F t j - F t (j - 1)) / dx
  have hsum_j : ∀ j ∈ S, HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * dx * (∑ i ∈ S, W (j - i) * ρ τ i) *
      ρ τ j + H (ρ τ j) + V (cellCenter dx j) * ρ τ j) ((1 / 2 : ℝ) * dx *
        ((∑ i ∈ S, W (j - i) * rhs i * ρ t j) + (∑ i ∈ S, W (j - i) * ρ t i * rhs j)) +
        (H' (ρ t j) + V (cellCenter dx j)) * rhs j) t := fun j hj ↦ by
    have hin := HasDerivAt.fun_sum fun i hi ↦ (hρ i hi).const_mul (W (j - i))
    refine (((hin.const_mul ((1 / 2 : ℝ) * dx)).fun_mul (hρ j hj)).fun_add
      ((hH j hj).comp t (hρ j hj))).fun_add ((hρ j hj).const_mul (V (cellCenter dx j)))
      |>.congr_deriv ?_; simp_rw [← Finset.sum_mul]; dsimp only [rhs]; ring
  have hsymm : (∑ j ∈ S, ∑ i ∈ S, W (j - i) * rhs i * ρ t j) =
      ∑ j ∈ S, ∑ i ∈ S, W (j - i) * ρ t i * rhs j := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
      rw [show i - j = -(j - i) by ring, hW (j - i)]; ring
  have hcomb : ∑ j ∈ S, ((1 / 2 : ℝ) * dx * ((∑ i ∈ S, W (j - i) * rhs i * ρ t j) +
        (∑ i ∈ S, W (j - i) * ρ t i * rhs j)) + (H' (ρ t j) + V (cellCenter dx j)) * rhs j) =
      ∑ j ∈ S, discreteXi1D M dx W H' V (ρ t) j * rhs j := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, hsymm]
    have h2 : (1 / 2 : ℝ) * dx * (∑ j ∈ S, ∑ i ∈ S, W (j - i) * ρ t i * rhs j) +
        (1 / 2 : ℝ) * dx * (∑ j ∈ S, ∑ i ∈ S, W (j - i) * ρ t i * rhs j) =
        ∑ j ∈ S, (dx * ∑ i ∈ S, W (j - i) * ρ t i) * rhs j := by
      rw [← two_mul, ← mul_assoc, ← mul_assoc, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_mul,
        Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul, mul_assoc]
    rw [add_comm _ (∑ j ∈ S, (H' (ρ t j) + V (cellCenter dx j)) * rhs j), ← add_assoc,
      add_assoc (∑ j ∈ S, (H' (ρ t j) + V (cellCenter dx j)) * rhs j), h2,
      add_comm (∑ j ∈ S, (H' (ρ t j) + V (cellCenter dx j)) * rhs j), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [discreteXi1D_def]; ring
  have hderiv_eq : dx * ∑ j ∈ S, ((1 / 2 : ℝ) * dx * ((∑ i ∈ S, W (j - i) * rhs i * ρ t j) +
        (∑ i ∈ S, W (j - i) * ρ t i * rhs j)) + (H' (ρ t j) + V (cellCenter dx j)) * rhs j) =
      -dx * ∑ j ∈ Finset.Ico (-(M : ℤ)) M, u j * F t j := by
    rw [hcomb, Finset.mul_sum, show (∑ j ∈ S, dx * (discreteXi1D M dx W H' V (ρ t) j * rhs j)) =
        -∑ j ∈ S, discreteXi1D M dx W H' V (ρ t) j * (F t j - F t (j - 1)) by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by
        dsimp only [rhs]; field_simp [hdx],
      sum_Icc_mul_sub_pred_eq _ (F t) (by omega) hFL hFR, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [u]; rw [discreteVel1D_def]; field_simp [hdx]; ring
  exact hderiv_eq ▸ (HasDerivAt.fun_sum hsum_j).const_mul dx
/-- **1D Discrete Entropy Dissipation**: along semi-discrete upwind ODEs with symmetric `W` and
no-flux BCs, `discreteEntropy1D` decays at rate `≤ -discreteDissipation1D` and
`≤ -discreteDissipation1DGlobalMin`. -/
theorem discreteEntropy1D_hasDerivAt_le {M : ℕ} {dx t : ℝ} {W : ℤ → ℝ} {H H' V : ℝ → ℝ}
    {ρ ρE ρW F : ℝ → ℤ → ℝ} (hdx : 0 < dx) (hW : ∀ k, W (-k) = W k)
    (hρ : ∀ j ∈ Finset.Icc (-(M : ℤ)) M,
      HasDerivAt (fun τ ↦ ρ τ j) (-(F t j - F t (j - 1)) / dx) t)
    (hH : ∀ j ∈ Finset.Icc (-(M : ℤ)) M, HasDerivAt H (H' (ρ t j)) (ρ t j))
    (hFL : F t (-(M : ℤ) - 1) = 0) (hFR : F t M = 0)
    (hF : ∀ j ∈ Finset.Ico (-(M : ℤ)) M,
      F t j = upwindFlux1D (discreteVel1D dx (discreteXi1D M dx W H' V (ρ t))) (ρE t) (ρW t) j) :
    let u := discreteVel1D dx (discreteXi1D M dx W H' V (ρ t))
    ∃ E' : ℝ, HasDerivAt (fun τ ↦ discreteEntropy1D M dx W H V (ρ τ)) E' t ∧
      E' ≤ -discreteDissipation1D M dx u (ρE t) (ρW t) ∧
      E' ≤ -discreteDissipation1DGlobalMin M dx u (ρE t) (ρW t) := by
  intro u
  have hlocal : -dx * ∑ j ∈ Finset.Ico (-(M : ℤ)) M, u j * F t j ≤
      -discreteDissipation1D M dx u (ρE t) (ρW t) := by
    rw [discreteDissipation1D_def, neg_mul]
    refine neg_le_neg (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_) hdx.le)
    rw [hF j hj, upwindFlux1D_def]; exact mul_upwindFlux_ge_sq_mul_min (u j) (ρE t j) (ρW t (j + 1))
  exact ⟨_, discreteEntropy1D_hasDerivAt_eq hdx.ne' hW hρ hH hFL hFR, hlocal, hlocal.trans
    (neg_le_neg (discreteDissipation1DGlobalMin_le_discreteDissipation1D hdx.le _ _ _))⟩
/-- Nonpositivity corollary of `discreteEntropy1D_hasDerivAt_le` for nonnegative traces. -/
theorem discreteEntropy1D_hasDerivAt_nonpos {M : ℕ} {dx t : ℝ} {W : ℤ → ℝ} {H H' V : ℝ → ℝ}
    {ρ ρE ρW F : ℝ → ℤ → ℝ} (hdx : 0 < dx) (hW : ∀ k, W (-k) = W k)
    (hρ : ∀ j ∈ Finset.Icc (-(M : ℤ)) M,
      HasDerivAt (fun τ ↦ ρ τ j) (-(F t j - F t (j - 1)) / dx) t)
    (hH : ∀ j ∈ Finset.Icc (-(M : ℤ)) M, HasDerivAt H (H' (ρ t j)) (ρ t j))
    (hFL : F t (-(M : ℤ) - 1) = 0) (hFR : F t M = 0)
    (hF : ∀ j ∈ Finset.Ico (-(M : ℤ)) M,
      F t j = upwindFlux1D (discreteVel1D dx (discreteXi1D M dx W H' V (ρ t))) (ρE t) (ρW t) j)
    (hnn : ∀ j ∈ Finset.Ico (-(M : ℤ)) M, 0 ≤ ρE t j ∧ 0 ≤ ρW t (j + 1)) :
    ∃ E' : ℝ, HasDerivAt (fun τ ↦ discreteEntropy1D M dx W H V (ρ τ)) E' t ∧ E' ≤ 0 := by
  obtain ⟨E', hd, hle, _⟩ := discreteEntropy1D_hasDerivAt_le hdx hW hρ hH hFL hFR hF
  exact ⟨E', hd, hle.trans (neg_nonpos.mpr (discreteDissipation1D_nonneg hdx.le _ hnn))⟩
/-- Discrete steady-state characterization: vanishing dissipation with strictly positive
interface traces forces every interior velocity `u j = 0` and `ξ (j + 1) = ξ j`. -/
theorem discreteVel1D_eq_zero_of_dissipation_zero {M : ℕ} {dx : ℝ} {ξ ρE ρW : ℤ → ℝ}
    (hdx : 0 < dx) (hdiss : discreteDissipation1D M dx (discreteVel1D dx ξ) ρE ρW = 0)
    (hpos : ∀ j ∈ Finset.Ico (-(M : ℤ)) M, 0 < ρE j ∧ 0 < ρW (j + 1)) :
    ∀ j ∈ Finset.Ico (-(M : ℤ)) M, discreteVel1D dx ξ j = 0 ∧ ξ (j + 1) = ξ j := by
  rw [discreteDissipation1D_def] at hdiss
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦
    mul_nonneg (sq_nonneg _) (le_min (hpos j hj).1.le (hpos j hj).2.le)).mp
    ((mul_eq_zero.mp hdiss).resolve_left hdx.ne')
  intro j hj
  have hu : discreteVel1D dx ξ j = 0 := sq_eq_zero_iff.mp
    ((mul_eq_zero.mp (hterm j hj)).resolve_right (lt_min (hpos j hj).1 (hpos j hj).2).ne')
  exact ⟨hu, by rw [discreteVel1D_def] at hu
                linarith [(div_eq_zero_iff.mp hu).resolve_right hdx.ne']⟩
/-! ### Non-Degenerate Concrete 1D Witness -/
private lemma sum_Icc_neg2_2 (f : ℤ → ℝ) :
    ∑ j ∈ Finset.Icc (-2 : ℤ) 2, f j = f (-2) + f (-1) + f 0 + f 1 + f 2 := by
  rw [show Finset.Icc (-2 : ℤ) 2 = {-2, -1, 0, 1, 2} by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]; ring
private noncomputable def witnessW (k : ℤ) : ℝ := -(max (1 - |(k : ℝ)|) 0)
private def witnessRho0 (k : ℤ) : ℝ := if k = -2 then 1 else if k = -1 then 2 else
  if k = 0 then 3 else if k = 1 then 2 else if k = 2 then 1 else 0
private lemma witness_traces_pos : ∀ j ∈ Finset.Icc (-2 : ℤ) 2,
    0 < eastValue1D witnessRho0 (adaptiveMinmodSlope1D 2 1 witnessRho0) 1 j ∧
      0 < westValue1D witnessRho0 (adaptiveMinmodSlope1D 2 1 witnessRho0) 1 j := fun j hj ↦ by
  have hvals : ∀ k : ℤ, centralDiff 1 witnessRho0 k =
      (witnessRho0 (k + 1) - witnessRho0 (k - 1)) / 2 := fun k ↦ by
    rw [centralDiff_def, smul_eq_mul, mul_one]; ring
  fin_cases hj <;> norm_num [adaptiveMinmodSlope1D_def, eastValue1D_def, westValue1D_def,
    hvals, witnessRho0]
private lemma witness_step_in_K
    {ρ : ℤ → ℝ} (hρ : (∀ j : ℤ, 0 ≤ ρ j) ∧ ∑ j ∈ Finset.Icc (-2 : ℤ) 2, ρ j = 9) :
    let vel := fun r ↦ discreteVel1D 1 (discreteXi1D 2 1 witnessW (fun x ↦ 2 * x)
      (fun x ↦ x ^ 2 / 2) r)
    let L := semiDiscreteOp1DIcc 2 1 vel (adaptiveMinmodSlope1D 2 1)
    (∀ j : ℤ, 0 ≤ forwardEulerStep L (1 / 24) ρ j) ∧
      ∑ j ∈ Finset.Icc (-2 : ℤ) 2, forwardEulerStep L (1 / 24) ρ j = 9 := by
  intro vel L
  have hW_eval : ∀ k ∈ Finset.Icc (-2 : ℤ) 2,
      ∑ i ∈ Finset.Icc (-2 : ℤ) 2, witnessW (k - i) * ρ i = -ρ k := fun k hk ↦ by
    rw [Finset.sum_eq_single k]; · simp [witnessW]
    · intro i _ hik
      have h1 : (1 : ℝ) ≤ |(k - i : ℤ)| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hik.symm)
      rw [show witnessW (k - i) = 0 by dsimp [witnessW]; rw [max_eq_right
        (by simpa using sub_nonpos.mpr h1), neg_zero], zero_mul]
    · exact fun hnk ↦ absurd hk hnk
  have hξ_bd : ∀ k ∈ Finset.Icc (-2 : ℤ) 2,
      0 ≤ discreteXi1D 2 1 witnessW (fun r ↦ 2 * r) (fun x ↦ x ^ 2 / 2) ρ k ∧
        discreteXi1D 2 1 witnessW (fun r ↦ 2 * r) (fun x ↦ x ^ 2 / 2) ρ k ≤ 11 := fun k hk ↦ by
    rw [discreteXi1D_def, Nat.cast_ofNat, one_mul, hW_eval k hk]
    have hV2 : (cellCenter 1 k) ^ 2 / 2 ≤ 2 := by
      rw [Finset.mem_Icc] at hk; rw [cellCenter_def, mul_one]
      nlinarith [show (-2 : ℝ) ≤ k ∧ (k : ℝ) ≤ 2 from
        ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩]
    have hV0 : 0 ≤ (cellCenter 1 k) ^ 2 / 2 := by positivity
    exact ⟨by linarith [hρ.1 k],
      by linarith [(Finset.single_le_sum (fun m _ ↦ hρ.1 m) hk).trans_eq hρ.2]⟩
  have hu_bd : ∀ k ∈ Finset.Ico (-2 : ℤ) 2, posPart (vel ρ k) ≤ 11 ∧ -negPart (vel ρ k) ≤ 11 :=
    fun k hk ↦ by
    rw [Finset.mem_Ico] at hk
    have h1 := hξ_bd k (Finset.mem_Icc.mpr ⟨hk.1, hk.2.le⟩)
    have h2 := hξ_bd (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hu_abs : |vel ρ k| ≤ 11 := by
      dsimp [vel]; rw [discreteVel1D_def, div_one, abs_neg, abs_le]; constructor <;> linarith
    rw [posPart_def, negPart_def]; exact ⟨max_le (abs_le.mp hu_abs).2 (by norm_num),
      by rw [neg_le, le_min_iff]; exact ⟨(abs_le.mp hu_abs).1, by norm_num⟩⟩
  have hsl_nn : ∀ j ∈ Finset.Icc (-2 : ℤ) 2,
      0 ≤ eastValue1D ρ (adaptiveMinmodSlope1D 2 1 ρ) 1 j ∧
        0 ≤ westValue1D ρ (adaptiveMinmodSlope1D 2 1 ρ) 1 j := fun j _ ↦
    adaptiveMinmodSlope1D_nonneg one_pos (by norm_num) (by norm_num) (hρ.1 _) (hρ.1 _) (hρ.1 _)
  let F : ℤ → ℝ := fun k ↦ if -(2 : ℤ) ≤ k ∧ k < 2 then
    upwindFlux1D (vel ρ) (fun i ↦ eastValue1D ρ (adaptiveMinmodSlope1D 2 1 ρ) 1 i)
      (fun i ↦ westValue1D ρ (adaptiveMinmodSlope1D 2 1 ρ) 1 i) k else 0
  refine ⟨fun j ↦ ?_, ?_⟩
  · by_cases hj : j ∈ Finset.Icc (-2 : ℤ) 2
    · rw [show L = semiDiscreteOp1DIcc 2 1 vel (adaptiveMinmodSlope1D 2 1) from rfl,
        forwardEulerStep_semiDiscreteOp1DIcc_eq]
      exact forwardEuler1D_nonneg_Icc (M := 2) (dt := 1 / 24) (dx := 1) (a := 11) (F := F)
        one_pos (by norm_num) (ite_eq_right_iff.mpr fun h ↦ absurd h (by omega))
        (ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)) (fun k hk ↦ by
          simp only [Nat.cast_ofNat, Finset.mem_Ico] at hk
          exact ite_eq_left_iff.mpr fun h ↦ absurd hk h)
        (fun j _ ↦ half_east_add_west_1D ρ _ 1 j) (fun j hj ↦ (hsl_nn j hj).1)
        (fun j hj ↦ (hsl_nn j hj).2) hu_bd (by norm_num) j hj
    · rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj
      rw [show L = semiDiscreteOp1DIcc 2 1 vel (adaptiveMinmodSlope1D 2 1) from rfl,
        forwardEulerStep_semiDiscreteOp1DIcc_eq, forwardEulerStep1D_def]
      have hf1 : F j = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
      have hf2 : F (j - 1) = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
      change ρ j - 1 / 24 / 1 * (F j - F (j - 1)) ≥ 0
      rw [hf1, hf2, sub_zero, mul_zero, sub_zero]; exact hρ.1 j
  · simp_rw [show L = semiDiscreteOp1DIcc 2 1 vel (adaptiveMinmodSlope1D 2 1) from rfl,
      forwardEulerStep_semiDiscreteOp1DIcc_eq, Nat.cast_ofNat]
    rw [show (∑ j ∈ Finset.Icc (-2 : ℤ) 2, forwardEulerStep1D (1 / 24) 1 ρ
          (fun k ↦ if -(2 : ℤ) ≤ k ∧ k < 2 then upwindFlux1D (vel ρ)
            (fun i ↦ eastValue1D ρ (adaptiveMinmodSlope1D 2 1 ρ) 1 i)
            (fun i ↦ westValue1D ρ (adaptiveMinmodSlope1D 2 1 ρ) 1 i) k else 0) j) =
        ∑ j ∈ Finset.Icc (-(2 : ℕ) : ℤ) (2 : ℕ), forwardEulerStep1D (1 / 24) 1 ρ F j from rfl,
      sum_forwardEulerStep1D_Icc_eq 2 (1 / 24) 1 ρ F
        (ite_eq_right_iff.mpr fun h ↦ absurd h (by omega))
        (ite_eq_right_iff.mpr fun h ↦ absurd h (by omega))]; exact hρ.2
/-- Non-degenerate concrete 1D witness (`M = 2`, `H r = r^2`, `V x = x^2 / 2`,
`W k = -(max (1 - |k|) 0)`, `dx = 1`): verifies positivity of adaptive minmod traces and full
nonlinear SSP-RK3 positivity and mass conservation at `dt = 1 / 24`. -/
theorem witness1D_positivity_and_mass :
    let W : ℤ → ℝ := fun k ↦ -(max (1 - |(k : ℝ)|) 0)
    let ρ₀ : ℤ → ℝ := fun k ↦ if k = -2 then 1 else if k = -1 then 2 else
      if k = 0 then 3 else if k = 1 then 2 else if k = 2 then 1 else 0
    let vel : (ℤ → ℝ) → ℤ → ℝ := fun ρ ↦
      discreteVel1D 1 (discreteXi1D 2 1 W (fun r ↦ 2 * r) (fun x ↦ x ^ 2 / 2) ρ)
    let slope : (ℤ → ℝ) → ℤ → ℝ := adaptiveMinmodSlope1D 2 1
    let L := semiDiscreteOp1DIcc 2 1 vel slope
    (∀ j ∈ Finset.Icc (-2 : ℤ) 2,
      0 < eastValue1D ρ₀ (slope ρ₀) 1 j ∧ 0 < westValue1D ρ₀ (slope ρ₀) 1 j) ∧
    (∀ i ≤ 3, ∀ j ∈ Finset.Icc (-2 : ℤ) 2,
      0 ≤ shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L (1 / 24) ρ₀ i j) ∧
    (∀ i ≤ 3, ∑ j ∈ Finset.Icc (-2 : ℤ) 2,
      shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L (1 / 24) ρ₀ i j = 9) := by
  intro W ρ₀ vel slope L
  let K : Set (ℤ → ℝ) := {ρ | (∀ j : ℤ, 0 ≤ ρ j) ∧ ∑ j ∈ Finset.Icc (-2 : ℤ) 2, ρ j = 9}
  have hK_conv : Convex ℝ K := fun x hx y hy a b ha hb hab ↦
    ⟨fun j ↦ add_nonneg (mul_nonneg ha (hx.1 j)) (mul_nonneg hb (hy.1 j)), by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hx.2, hy.2, ← add_mul, hab, one_mul]⟩
  have hρ₀_K : ρ₀ ∈ K := ⟨fun j ↦ by dsimp [ρ₀]; split_ifs <;> norm_num,
    by rw [sum_Icc_neg2_2]; norm_num [ρ₀]⟩
  have hrk := shuOsherRK3_1D_nonneg_Icc (M := 2) hK_conv (fun ρ hρ j _ ↦ hρ.1 j) hρ₀_K
    fun ρ hρ ↦ witness_step_in_K hρ
  exact ⟨witness_traces_pos, hrk.1, fun i hi ↦ (hrk.2 i hi).trans hρ₀_K.2⟩
/-- Non-degenerate concrete 1D entropy dissipation witness: proves strict decay `E' < 0`. -/
theorem witness1D_strict_dissipation :
    let W : ℤ → ℝ := fun k ↦ -(max (1 - |(k : ℝ)|) 0)
    let ρ₀ : ℤ → ℝ := fun k ↦ if k = -2 then 1 else if k = -1 then 2 else
      if k = 0 then 3 else if k = 1 then 2 else if k = 2 then 1 else 0
    let H : ℝ → ℝ := fun r ↦ r ^ 2
    let H' : ℝ → ℝ := fun r ↦ 2 * r
    let V : ℝ → ℝ := fun x ↦ x ^ 2 / 2
    let u₀ : ℤ → ℝ := discreteVel1D 1 (discreteXi1D 2 1 W H' V ρ₀)
    let slope₀ : ℤ → ℝ := adaptiveMinmodSlope1D 2 1 ρ₀
    let ρE₀ : ℤ → ℝ := fun j ↦ eastValue1D ρ₀ slope₀ 1 j
    let ρW₀ : ℤ → ℝ := fun j ↦ westValue1D ρ₀ slope₀ 1 j
    let F₀ : ℤ → ℝ := fun j ↦ if -(2 : ℤ) ≤ j ∧ j < 2 then upwindFlux1D u₀ ρE₀ ρW₀ j else 0
    let ρ : ℝ → ℤ → ℝ := fun τ j ↦ ρ₀ j + τ * (-(F₀ j - F₀ (j - 1)) / 1)
    ∃ E' : ℝ, HasDerivAt (fun τ ↦ discreteEntropy1D 2 1 W H V (ρ τ)) E' 0 ∧
      E' ≤ -discreteDissipation1D 2 1 u₀ ρE₀ ρW₀ ∧ E' < 0 := by
  intro W ρ₀ H H' V u₀ slope₀ ρE₀ ρW₀ F₀ ρ
  have hρ₀_eq : ρ 0 = ρ₀ := by funext j; simp [ρ]
  obtain ⟨E', hEd, hEle, _⟩ := discreteEntropy1D_hasDerivAt_le (M := 2) (dx := 1) (t := 0)
    (W := W) (H := H) (H' := H') (V := V) (ρ := ρ) (F := fun _ ↦ F₀) (ρE := fun _ ↦ ρE₀)
    (ρW := fun _ ↦ ρW₀) one_pos (fun k ↦ by simp [W, abs_neg])
    (fun j _ ↦ ((hasDerivAt_const (0 : ℝ) (ρ₀ j)).fun_add
      ((hasDerivAt_id' (0 : ℝ)).mul_const (-(F₀ j - F₀ (j - 1)) / 1))).congr_deriv (by ring))
    (fun j _ ↦ by simpa [H, H'] using hasDerivAt_pow 2 (ρ 0 j))
    (ite_eq_right_iff.mpr fun h ↦ absurd h (by omega))
    (ite_eq_right_iff.mpr fun h ↦ absurd h (by omega))
    (fun j hj ↦ by simp only [Nat.cast_ofNat, Finset.mem_Ico] at hj
                   dsimp only [F₀]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h, hρ₀_eq])
  rw [hρ₀_eq] at hEle
  have hdiss_pos : 0 < discreteDissipation1D 2 1 u₀ ρE₀ ρW₀ := by
    have htraces := witness_traces_pos
    have hu0 : u₀ 0 ≠ 0 := by
      rw [show u₀ 0 = -(discreteXi1D 2 1 W H' V ρ₀ 1 - discreteXi1D 2 1 W H' V ρ₀ 0) / 1 from rfl,
        show discreteXi1D 2 1 W H' V ρ₀ 0 = 3 by
          rw [discreteXi1D_def, Nat.cast_ofNat, sum_Icc_neg2_2]
          norm_num [W, ρ₀, cellCenter_def, H', V],
        show discreteXi1D 2 1 W H' V ρ₀ 1 = 5 / 2 by
          rw [discreteXi1D_def, Nat.cast_ofNat, sum_Icc_neg2_2]
          norm_num [W, ρ₀, cellCenter_def, H', V]]
      norm_num
    rw [discreteDissipation1D_def, one_mul]
    have hterm_nn : ∀ j ∈ Finset.Ico (-2 : ℤ) 2, 0 ≤ (u₀ j) ^ 2 * min (ρE₀ j) (ρW₀ (j + 1)) :=
      fun j hj ↦ by
      rw [Finset.mem_Ico] at hj
      exact mul_nonneg (sq_nonneg _) (le_min (htraces j (Finset.mem_Icc.mpr ⟨hj.1, hj.2.le⟩)).1.le
        (htraces (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2.le)
    exact lt_of_lt_of_le (mul_pos (sq_pos_of_ne_zero hu0) (lt_min (htraces 0 (by simp)).1
      (htraces 1 (by simp)).2)) (Finset.single_le_sum hterm_nn (by simp))
  exact ⟨E', hEd, hEle, lt_of_le_of_lt hEle (neg_lt_zero.mpr hdiss_pos)⟩
end DiscreteEntropyDissipation
end Papers.arxiv_1402_4252
