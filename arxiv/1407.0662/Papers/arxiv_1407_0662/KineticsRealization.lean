module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Ali Al-Radhawi, David Angeli, "New
   Approach to the Stability of Chemical Reaction Networks: Piecewise Linear in Rates Lyapunov
   Functions", arXiv:1407.0662 (v2), https://arxiv.org/abs/1407.0662, DOI:
   https://doi.org/10.1109/TAC.2015.2427691. Original paper copyright (c) 2014 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1407_0662.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Mass-Action Admissibility and Universal Realization in $\mathscr{K}_\Gamma$

Proves that mass-action kinetics `\eqref{e.mass_action}` with strictly positive rate constants
satisfies **A1--A4** (`isAdmissibleKinetics_massActionKinetics`), computes its partial-derivative
Jacobian (`rateJacobian_massActionKinetics_apply`), and establishes universal realization of
prescribed positive rate vectors and reactant-supported Jacobians in $\mathscr{K}_\Gamma$
(`exists_admissibleKinetics_with_rate_and_jacobian`, used across Section III.C--D and Section IV).
-/

public section

namespace Papers.arxiv_1407_0662

open Filter Matrix Set Topology

/-- Explicit partial derivative of mass-action kinetics on $\bar{\mathbb{R}}_+^S$. -/
lemma rateJacobian_massActionKinetics_apply {S R : Type*} [Fintype S] [DecidableEq S]
    (N : ReactionNetwork S R) (k : R → ℝ) {x : S → ℝ} (hx : x ∈ nonnegOrthant S)
    (j : R) (i : S) :
    rateJacobian (N.massActionKinetics k) x j i =
      if N.alpha i j = 0 then 0
      else k j * (N.alpha i j : ℝ) * x i ^ (N.alpha i j - 1) *
        ∏ i' ∈ Finset.univ.erase i, x i' ^ N.alpha i' j := by
  set F : (S → ℝ) → ℝ := fun y ↦ N.massActionKinetics k y j
  have hF_diff : DifferentiableAt ℝ F x :=
    (((N.toMassActionNetwork k).contDiff_massActionFlux j).differentiable (by simp)) x
  rw [rateJacobian_apply, hF_diff.fderivWithin (uniqueDiffOn_nonnegOrthant S x hx)]
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • Pi.single i (1 : ℝ)) (Pi.single i 1) 0 := by
    simpa using HasDerivAt.const_add x (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ))
      (Pi.single i (1 : ℝ)))
  have hF_at : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • Pi.single i (1 : ℝ)) := by
    simpa using hF_diff.hasFDerivAt
  have h1 := HasFDerivAt.comp_hasDerivAt 0 hF_at hline
  set C_rest : ℝ := ∏ i' ∈ Finset.univ.erase i, x i' ^ N.alpha i' j
  have heq : (F ∘ fun t : ℝ ↦ x + t • Pi.single i (1 : ℝ)) =
      fun t : ℝ ↦ (k j * C_rest) * (x i + t) ^ N.alpha i j := by
    ext t
    simp only [Function.comp_apply, F, ReactionNetwork.massActionKinetics_apply]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have herase : ∏ i' ∈ Finset.univ.erase i,
        ((x + t • Pi.single i (1 : ℝ)) : S → ℝ) i' ^ N.alpha i' j = C_rest :=
      Finset.prod_congr rfl fun i' hi' ↦ by
        have hne : i' ≠ i := Finset.ne_of_mem_erase hi'
        simp [Pi.single_eq_of_ne hne]
    rw [herase]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    ring
  have h2 : HasDerivAt (fun t : ℝ ↦ (k j * C_rest) * (x i + t) ^ N.alpha i j)
      ((k j * C_rest) * ((N.alpha i j : ℝ) * (x i + 0) ^ (N.alpha i j - 1) * 1)) 0 :=
    HasDerivAt.const_mul (k j * C_rest)
      (HasDerivAt.pow (HasDerivAt.const_add (x i) (hasDerivAt_id (0 : ℝ))) (N.alpha i j))
  rw [← heq] at h2
  rw [h1.unique h2]
  split_ifs with h0
  · simp [h0]
  · ring

/-- Strictly positive rate constants $k \gg 0$ make mass-action kinetics admissible
($R \in \mathscr{K}_\Gamma$). -/
theorem isAdmissibleKinetics_massActionKinetics {S R : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] (N : ReactionNetwork S R) {k : R → ℝ} (hk : k ∈ posOrthant R) :
    IsAdmissibleKinetics N (N.massActionKinetics k) where
  mapsTo_nonneg x hx j := by
    rw [ReactionNetwork.massActionKinetics_apply]
    exact mul_nonneg (hk j).le (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hx i) _)
  contDiffOn := by
    have hsmooth : ContDiff ℝ (⊤ : WithTop ℕ∞) (N.massActionKinetics k) :=
      contDiff_pi.mpr fun j ↦ (N.toMassActionNetwork k).contDiff_massActionFlux j
    exact (hsmooth.of_le le_top).contDiffOn
  zero_of_reactant_zero x _ i j hpos hxi := by
    rw [ReactionNetwork.massActionKinetics_apply]
    have hzero : ∏ m : S, x m ^ N.alpha m j = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hxi, zero_pow hpos.ne'])
    rw [hzero, mul_zero]
  monotone_reactants x hx i j := by
    rw [rateJacobian_massActionKinetics_apply N k hx]
    refine ⟨fun hpos ↦ ?_, fun h0 ↦ by simp [h0]⟩
    split_ifs with h0
    · exact absurd h0 hpos.ne'
    · refine mul_nonneg (mul_nonneg (mul_nonneg (hk j).le (Nat.cast_nonneg _))
        (pow_nonneg (hx i) _)) (Finset.prod_nonneg fun i' _ ↦ pow_nonneg (hx i') _)
  strict_pos_interior x hx i j hpos := by
    rw [rateJacobian_massActionKinetics_apply N k (posOrthant_subset_nonnegOrthant S hx)]
    split_ifs with h0
    · exact absurd h0 hpos.ne'
    · have hcast : (0 : ℝ) < (N.alpha i j : ℝ) := Nat.cast_pos.mpr hpos
      exact mul_pos (mul_pos (mul_pos (hk j) hcast) (pow_pos (hx i) _))
        (Finset.prod_pos fun i' _ ↦ pow_pos (hx i') _)

private noncomputable def polyRateFactor (cStar w : ℝ) (s : ℝ) : ℝ :=
  let m : ℕ := Nat.floor w + 2
  let θ : ℝ := (w - 1) / ((m : ℝ) - 1)
  (1 - θ) * (s / cStar) + θ * (s / cStar) ^ m

private lemma polyRateFactor_props {cStar w : ℝ} (hc : 0 < cStar) (hw : 1 < w) :
    polyRateFactor cStar w 0 = 0 ∧
    polyRateFactor cStar w cStar = 1 ∧
    (∀ s ≥ 0, 0 ≤ polyRateFactor cStar w s) ∧
    ContDiff ℝ (⊤ : WithTop ℕ∞) (polyRateFactor cStar w) ∧
    (∀ s : ℝ, HasDerivAt (polyRateFactor cStar w)
      ((1 - (w - 1) / ((Nat.floor w + 2 : ℕ) - 1 : ℝ)) * (1 / cStar) +
        ((w - 1) / ((Nat.floor w + 2 : ℕ) - 1 : ℝ)) *
          ((Nat.floor w + 2 : ℕ) * (s / cStar) ^ (Nat.floor w + 1) * (1 / cStar))) s) ∧
    (∀ s ≥ 0, 0 <
      (1 - (w - 1) / ((Nat.floor w + 2 : ℕ) - 1 : ℝ)) * (1 / cStar) +
        ((w - 1) / ((Nat.floor w + 2 : ℕ) - 1 : ℝ)) *
          ((Nat.floor w + 2 : ℕ) * (s / cStar) ^ (Nat.floor w + 1) * (1 / cStar))) ∧
    ((1 - (w - 1) / ((Nat.floor w + 2 : ℕ) - 1 : ℝ)) * (1 / cStar) +
      ((w - 1) / ((Nat.floor w + 2 : ℕ) - 1 : ℝ)) *
        ((Nat.floor w + 2 : ℕ) * (cStar / cStar) ^ (Nat.floor w + 1) * (1 / cStar)) =
      w / cStar) := by
  set m : ℕ := Nat.floor w + 2
  have hm_gt : w < (m : ℝ) := by
    have hlt : w < (Nat.floor w : ℝ) + 1 := Nat.lt_floor_add_one w
    push_cast [m]; linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  set θ : ℝ := (w - 1) / ((m : ℝ) - 1)
  have hθ_pos : 0 < θ := div_pos (by linarith) hm1_pos
  have hθ_lt : θ < 1 := (div_lt_one hm1_pos).mpr (by linarith)
  have h1θ_pos : 0 < 1 - θ := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hm_ne : m ≠ 0 := by omega
    simp [polyRateFactor, m, zero_pow hm_ne]
  · dsimp only [polyRateFactor]
    rw [div_self hc.ne', one_pow]
    ring
  · intro s hs
    dsimp only [polyRateFactor]
    have hsc : 0 ≤ s / cStar := div_nonneg hs hc.le
    exact add_nonneg (mul_nonneg h1θ_pos.le hsc) (mul_nonneg hθ_pos.le (pow_nonneg hsc _))
  · change ContDiff ℝ (⊤ : WithTop ℕ∞) (fun s : ℝ ↦
      (1 - (w - 1) / ((Nat.floor w + 2 : ℕ) - 1 : ℝ)) * (s / cStar) +
        ((w - 1) / ((Nat.floor w + 2 : ℕ) - 1 : ℝ)) * (s / cStar) ^ (Nat.floor w + 2))
    exact (contDiff_const.mul (contDiff_id.mul contDiff_const)).add
      (contDiff_const.mul ((contDiff_id.mul contDiff_const).pow m))
  · intro s
    change HasDerivAt (fun u : ℝ ↦
      (1 - (w - 1) / ((Nat.floor w + 2 : ℕ) - 1 : ℝ)) * (u / cStar) +
        ((w - 1) / ((Nat.floor w + 2 : ℕ) - 1 : ℝ)) * (u / cStar) ^ (Nat.floor w + 2)) _ s
    have hdiv : HasDerivAt (fun u : ℝ ↦ u / cStar) (1 / cStar) s := by
      simpa [div_eq_mul_inv] using HasDerivAt.mul_const (hasDerivAt_id s) cStar⁻¹
    have hpow : HasDerivAt (fun u : ℝ ↦ (u / cStar) ^ m)
        ((m : ℝ) * (s / cStar) ^ (Nat.floor w + 1) * (1 / cStar)) s :=
      (HasDerivAt.comp s (by simpa [m] using hasDerivAt_pow m (s / cStar))
        hdiv).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    exact (HasDerivAt.const_mul (1 - θ) hdiv).add (HasDerivAt.const_mul θ hpow)
  · intro s hs
    have hsc : 0 ≤ s / cStar := div_nonneg hs hc.le
    have hterm1 : 0 < (1 - θ) * (1 / cStar) := mul_pos h1θ_pos (one_div_pos.mpr hc)
    have hterm2 : 0 ≤ θ * ((m : ℝ) * (s / cStar) ^ (Nat.floor w + 1) * (1 / cStar)) :=
      mul_nonneg hθ_pos.le (mul_nonneg (mul_nonneg (Nat.cast_nonneg m) (pow_nonneg hsc _))
        (one_div_nonneg.mpr hc.le))
    exact add_pos_of_pos_of_nonneg hterm1 hterm2
  · rw [div_self hc.ne', one_pow]
    have hθ_eq : θ * ((m : ℝ) - 1) = w - 1 := div_mul_cancel₀ (w - 1) hm1_pos.ne'
    calc
      (1 - θ) * (1 / cStar) + θ * ((m : ℝ) * 1 * (1 / cStar))
          = (1 + θ * ((m : ℝ) - 1)) / cStar := by ring
      _ = w / cStar := by rw [hθ_eq]; ring

/-- **Universal realization in $\mathscr{K}_\Gamma$**: for any $r^* \gg 0$ and any $D \in
\mathbb{R}^{R \times S}$ with $D_{ji} > 0$ when $\alpha_{ij} > 0$ and $D_{ji} = 0$ when
$\alpha_{ij} = 0$, there exist $R_{\mathrm{rate}} \in \mathscr{K}_\Gamma$ and $x^* \in
\mathbb{R}_+^S$ with $R_{\mathrm{rate}}(x^*) = r^*$ and $\frac{\partial R}{\partial x}(x^*) = D$. -/
theorem exists_admissibleKinetics_with_rate_and_jacobian {S R : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] (N : ReactionNetwork S R) {rStar : R → ℝ} (hr : rStar ∈ posOrthant R)
    {D : Matrix R S ℝ} (hD_pos : ∀ i j, 0 < N.alpha i j → 0 < D j i)
    (hD_zero : ∀ i j, N.alpha i j = 0 → D j i = 0) :
    ∃ (R_rate : (S → ℝ) → (R → ℝ)) (xStar : S → ℝ),
      IsAdmissibleKinetics N R_rate ∧ xStar ∈ posOrthant S ∧
        R_rate xStar = rStar ∧ rateJacobian R_rate xStar = D := by
  classical
  let boundTerm : S × R → ℝ := fun p ↦
    if 0 < N.alpha p.1 p.2 then 2 * rStar p.2 / D p.2 p.1 else 0
  let cStar : ℝ := 1 + ∑ p : S × R, max (boundTerm p) 0
  have hcStar : 0 < cStar := by
    have hsum : 0 ≤ ∑ p : S × R, max (boundTerm p) 0 :=
      Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
    linarith
  have hw_gt : ∀ i j, 0 < N.alpha i j → 1 < cStar * (D j i / rStar j) := by
    intro i j hpos
    have hd : 0 < D j i := hD_pos i j hpos
    have hle_sum : boundTerm (i, j) ≤ ∑ p : S × R, max (boundTerm p) 0 :=
      (le_max_left _ _).trans (Finset.single_le_sum (fun _ _ ↦ le_max_right _ _)
        (Finset.mem_univ (i, j)))
    have hbt : boundTerm (i, j) = 2 * rStar j / D j i := by
      dsimp only [boundTerm]; split_ifs; rfl
    have hc_gt : 2 * rStar j / D j i < cStar := by dsimp [cStar]; linarith
    have hmul : 2 * rStar j < cStar * D j i := (div_lt_iff₀ hd).mp hc_gt
    have hdiv : 2 < cStar * (D j i / rStar j) := by
      rw [← mul_div_assoc]; exact (lt_div_iff₀ (hr j)).mpr (by linarith [hr j])
    linarith
  let factor : S → R → ℝ → ℝ := fun i j s ↦
    if 0 < N.alpha i j then polyRateFactor cStar (cStar * (D j i / rStar j)) s else 1
  let R_rate : (S → ℝ) → R → ℝ := fun y j ↦ rStar j * ∏ i : S, factor i j (y i)
  let xStar : S → ℝ := fun _ ↦ cStar
  have hxStar : xStar ∈ posOrthant S := fun _ ↦ hcStar
  have hfactor_deriv : ∀ i j (x : S → ℝ) (hx : x ∈ nonnegOrthant S),
      rateJacobian R_rate x j i =
        if 0 < N.alpha i j then
          rStar j * (∏ i' ∈ Finset.univ.erase i, factor i' j (x i')) *
            ((1 - (cStar * (D j i / rStar j) - 1) /
              ((Nat.floor (cStar * (D j i / rStar j)) + 2 : ℕ) - 1 : ℝ)) * (1 / cStar) +
              ((cStar * (D j i / rStar j) - 1) /
                ((Nat.floor (cStar * (D j i / rStar j)) + 2 : ℕ) - 1 : ℝ)) *
                ((Nat.floor (cStar * (D j i / rStar j)) + 2 : ℕ) *
                  (x i / cStar) ^ (Nat.floor (cStar * (D j i / rStar j)) + 1) * (1 / cStar)))
        else 0 := by
    intro i j x hx
    set F : (S → ℝ) → ℝ := fun y ↦ R_rate y j
    have hF_smooth : ContDiff ℝ (⊤ : WithTop ℕ∞) F := by
      refine contDiff_const.mul (contDiff_prod fun m _ ↦ ?_)
      dsimp only [factor]
      split_ifs with hm
      · exact (polyRateFactor_props hcStar (hw_gt m j hm)).2.2.2.1.comp
          (contDiff_apply ℝ (fun _ : S ↦ ℝ) m)
      · exact contDiff_const
    have hF_diff : DifferentiableAt ℝ F x := (hF_smooth.differentiable (by simp)) x
    rw [rateJacobian_apply, hF_diff.fderivWithin (uniqueDiffOn_nonnegOrthant S x hx)]
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • Pi.single i (1 : ℝ)) (Pi.single i 1) 0 := by
      simpa using HasDerivAt.const_add x (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ))
        (Pi.single i (1 : ℝ)))
    have hF_at : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • Pi.single i (1 : ℝ)) := by
      simpa using hF_diff.hasFDerivAt
    have h1 := HasFDerivAt.comp_hasDerivAt 0 hF_at hline
    set C_rest : ℝ := ∏ i' ∈ Finset.univ.erase i, factor i' j (x i')
    have heq : (F ∘ fun t : ℝ ↦ x + t • Pi.single i (1 : ℝ)) =
        fun t : ℝ ↦ (rStar j * C_rest) * factor i j (x i + t) := by
      ext t
      simp only [Function.comp_apply, F, R_rate]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have herase : ∏ i' ∈ Finset.univ.erase i,
          factor i' j (((x + t • Pi.single i (1 : ℝ)) : S → ℝ) i') = C_rest :=
        Finset.prod_congr rfl fun i' hi' ↦ by
          have hne : i' ≠ i := Finset.ne_of_mem_erase hi'
          simp [Pi.single_eq_of_ne hne]
      rw [herase]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      ring
    split_ifs with hpos
    · have hp := (polyRateFactor_props hcStar (hw_gt i j hpos)).2.2.2.2.1 (x i + 0)
      have hcomp := HasDerivAt.comp (0 : ℝ) hp
        (HasDerivAt.const_add (x i) (hasDerivAt_id (0 : ℝ)))
      have h2 : HasDerivAt (F ∘ fun t : ℝ ↦ x + t • Pi.single i (1 : ℝ)) _ 0 :=
        (HasDerivAt.const_mul (rStar j * C_rest) hcomp).congr_of_eventuallyEq
          (Eventually.of_forall fun t : ℝ ↦ by
            rw [congrFun heq t]
            simp [factor, hpos])
      rw [h1.unique h2]
      simp only [add_zero]; ring
    · have hconst : (fun t : ℝ ↦ (rStar j * C_rest) * factor i j (x i + t)) =
          fun _ : ℝ ↦ rStar j * C_rest := by
        ext t; simp [factor, hpos]
      have h2 : HasDerivAt (fun _ : ℝ ↦ rStar j * C_rest) 0 0 := hasDerivAt_const 0 _
      rw [← hconst, ← heq] at h2
      exact h1.unique h2
  have hpoly_pos : ∀ {w s : ℝ}, 1 < w → 0 < s → 0 < polyRateFactor cStar w s := by
    intro w s hw hs
    dsimp only [polyRateFactor]
    set m : ℕ := Nat.floor w + 2
    have hm_gt : w < (m : ℝ) := by
      have hlt : w < (Nat.floor w : ℝ) + 1 := Nat.lt_floor_add_one w
      push_cast [m]; linarith
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    have hθ_pos : 0 < (w - 1) / ((m : ℝ) - 1) := div_pos (by linarith) hm1_pos
    have hθ_lt : (w - 1) / ((m : ℝ) - 1) < 1 := (div_lt_one hm1_pos).mpr (by linarith)
    have hsc : 0 < s / cStar := div_pos hs hcStar
    exact add_pos (mul_pos (by linarith) hsc) (mul_pos hθ_pos (pow_pos hsc _))
  refine ⟨R_rate, xStar, ?_, hxStar, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x hx j
      refine mul_nonneg (hr j).le (Finset.prod_nonneg fun i _ ↦ ?_)
      dsimp only [factor]; split_ifs with hm
      · exact (polyRateFactor_props hcStar (hw_gt i j hm)).2.2.1 (x i) (hx i)
      · exact zero_le_one
    · have hsmooth : ContDiff ℝ (⊤ : WithTop ℕ∞) R_rate :=
        contDiff_pi.mpr fun j ↦ contDiff_const.mul (contDiff_prod fun m _ ↦ by
          dsimp only [factor]; split_ifs with hm
          · exact (polyRateFactor_props hcStar (hw_gt m j hm)).2.2.2.1.comp
              (contDiff_apply ℝ (fun _ : S ↦ ℝ) m)
          · exact contDiff_const)
      exact (hsmooth.of_le le_top).contDiffOn
    · intro x _ i j hpos hxi
      dsimp only [R_rate]
      have h0 : ∏ m : S, factor m j (x m) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by
        dsimp only [factor]; split_ifs
        exact hxi ▸ (polyRateFactor_props hcStar (hw_gt i j hpos)).1)
      rw [h0, mul_zero]
    · intro x hx i j
      rw [hfactor_deriv i j x hx]
      refine ⟨fun hpos ↦ ?_, fun h0 ↦ by simp [h0]⟩
      split_ifs
      have hrest : 0 ≤ ∏ i' ∈ Finset.univ.erase i, factor i' j (x i') :=
        Finset.prod_nonneg fun i' _ ↦ by
          dsimp only [factor]; split_ifs with hm
          · exact (polyRateFactor_props hcStar (hw_gt i' j hm)).2.2.1 (x i') (hx i')
          · exact zero_le_one
      have hder_pos := (polyRateFactor_props hcStar (hw_gt i j hpos)).2.2.2.2.2.1 (x i) (hx i)
      exact mul_nonneg (mul_nonneg (hr j).le hrest) hder_pos.le
    · intro x hx i j hpos
      rw [hfactor_deriv i j x (posOrthant_subset_nonnegOrthant S hx)]
      split_ifs
      have hrest : 0 < ∏ i' ∈ Finset.univ.erase i, factor i' j (x i') :=
        Finset.prod_pos fun i' _ ↦ by
          dsimp only [factor]; split_ifs with hm
          · exact hpoly_pos (hw_gt i' j hm) (hx i')
          · exact zero_lt_one
      have hder_pos := (polyRateFactor_props hcStar (hw_gt i j hpos)).2.2.2.2.2.1 (x i) (hx i).le
      exact mul_pos (mul_pos (hr j) hrest) hder_pos
  · ext j
    dsimp only [R_rate, xStar]
    have hprod1 : (∏ i : S, factor i j cStar) = 1 := Finset.prod_eq_one fun i _ ↦ by
      dsimp only [factor]; split_ifs with hm
      · exact (polyRateFactor_props hcStar (hw_gt i j hm)).2.1
      · rfl
    rw [hprod1, mul_one]
  · ext j i
    rw [hfactor_deriv i j xStar (posOrthant_subset_nonnegOrthant S hxStar)]
    split_ifs with hpos
    · have hrest1 : (∏ i' ∈ Finset.univ.erase i, factor i' j cStar) = 1 :=
        Finset.prod_eq_one fun i' _ ↦ by
          dsimp only [factor]; split_ifs with hm
          · exact (polyRateFactor_props hcStar (hw_gt i' j hm)).2.1
          · rfl
      rw [hrest1, mul_one]
      have hval := (polyRateFactor_props hcStar (hw_gt i j hpos)).2.2.2.2.2.2
      dsimp only [xStar]
      rw [hval]
      have hr_ne : rStar j ≠ 0 := (hr j).ne'
      have hc_ne : cStar ≠ 0 := hcStar.ne'
      field_simp
    · have h0 : N.alpha i j = 0 := Nat.eq_zero_of_not_pos hpos
      exact (hD_zero i j h0).symm

end Papers.arxiv_1407_0662
