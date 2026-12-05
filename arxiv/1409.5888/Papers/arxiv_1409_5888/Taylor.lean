module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas R. Anderson, "Taylor's formula and
   integral inequalities for conformable fractional derivatives", arXiv:1409.5888 (v1),
   https://arxiv.org/abs/1409.5888. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Wronskian

import Mathlib.Analysis.Calculus.Deriv.Prod
public import PaperLib.Analysis.FractionalCalculus.ConformableExt

/-!
# Linear Conformable Differential Equations, Variation of Constants, and Taylor Formula

Formalizes Section 1 of Douglas R. Anderson, *Taylor's formula and integral inequalities for
conformable fractional derivatives* (`arXiv:1409.5888v1`, `main.tex`,
lines 92–201): higher-order linear conformable differential operators, the conformable Cauchy
function constructed via the companion system's two-parameter linear propagator, the explicit
vanishing-coefficient Cauchy function, the variation of constants formula, Taylor's formula on
compact subintervals and on `[0, ∞)`, and the binomial sum corollary. All results are proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) for arbitrary orders
`α > 0` (and arbitrary `r : ℝ` in `Papers.arxiv_1409_5888.conformable_taylor_binomial`),
generalizing the source restrictions `α ∈ (0, 1]` and `r ≥ 0`.

## Main declarations

- `Papers.arxiv_1409_5888.conformableLinearOp`,
  `Papers.arxiv_1409_5888.conformableLinearOp_def`,
  `Papers.arxiv_1409_5888.conformableLinearOp_apply`,
  `Papers.arxiv_1409_5888.conformableLinearOp_zero_coeff`,
  `Papers.arxiv_1409_5888.conformableLinearOp_zero_fun`,
  `Papers.arxiv_1409_5888.conformableLinearOp_add`,
  `Papers.arxiv_1409_5888.conformableLinearOp_const_mul`,
  `Papers.arxiv_1409_5888.conformableLinearOp_neg`,
  `Papers.arxiv_1409_5888.conformableLinearOp_sub`,
  `Papers.arxiv_1409_5888.conformableLinearOp_congr`.
- `Papers.arxiv_1409_5888.IsConformableLinearSol`,
  `Papers.arxiv_1409_5888.isConformableLinearSol_def`,
  `Papers.arxiv_1409_5888.isConformableLinearSol_iff`,
  `Papers.arxiv_1409_5888.IsConformableLinearSol.congr`,
  `Papers.arxiv_1409_5888.isConformableLinearSol_zero`,
  `Papers.arxiv_1409_5888.IsConformableLinearSol.add`,
  `Papers.arxiv_1409_5888.IsConformableLinearSol.const_mul`,
  `Papers.arxiv_1409_5888.IsConformableLinearSol.neg`,
  `Papers.arxiv_1409_5888.IsConformableLinearSol.sub`,
  `Papers.arxiv_1409_5888.IsConformableLinearSol.continuousOn_iteratedConformableDeriv`.
- `Papers.arxiv_1409_5888.conformableCompanionOp`,
  `Papers.arxiv_1409_5888.conformableCompanionOp_def`,
  `Papers.arxiv_1409_5888.conformableCompanionOp_apply`,
  `Papers.arxiv_1409_5888.continuous_conformableCompanionOp`.
- `Papers.arxiv_1409_5888.conformableCauchyFunction`,
  `Papers.arxiv_1409_5888.conformableCauchyFunction_def`,
  `Papers.arxiv_1409_5888.conformableCauchyFunction_zero`,
  `Papers.arxiv_1409_5888.conformableCauchyFunction_self`,
  `Papers.arxiv_1409_5888.isConformableLinearSol_conformableCauchyFunction`,
  `Papers.arxiv_1409_5888.iteratedConformableDeriv_conformableCauchyFunction_self_lt`,
  `Papers.arxiv_1409_5888.iteratedConformableDeriv_conformableCauchyFunction_self_sub_one`,
  `Papers.arxiv_1409_5888.eq_linearPropagator_of_isConformableLinearSol`,
  `Papers.arxiv_1409_5888.isConformableLinearSol_unique`,
  `Papers.arxiv_1409_5888.conformableCauchyFunction_unique`,
  `Papers.arxiv_1409_5888.conformableCauchyFunction_zero_coeff`.
- `Papers.arxiv_1409_5888.variation_of_constants_solves`,
  `Papers.arxiv_1409_5888.eq_variation_of_constants_of_isConformableLinearSol`,
  `Papers.arxiv_1409_5888.variation_of_constants`.
- `Papers.arxiv_1409_5888.conformable_taylor_formula_Icc`,
  `Papers.arxiv_1409_5888.conformable_taylor_formula`,
  `Papers.arxiv_1409_5888.conformable_taylor_formula_of_continuous`,
  `Papers.arxiv_1409_5888.conformable_taylor_binomial`.
- `Papers.arxiv_1409_5888.isConformableLinearSol_exp_witness_one`,
  `Papers.arxiv_1409_5888.isConformableLinearSol_exp_witness_one_hom`,
  `Papers.arxiv_1409_5888.isConformableLinearSol_exp_witness_two`,
  `Papers.arxiv_1409_5888.variation_of_constants_exp_witness_one`,
  `Papers.arxiv_1409_5888.variation_of_constants_exp_witness_two`,
  `Papers.arxiv_1409_5888.conformable_taylor_formula_exp_witness`.

## Source correspondence

Anchored to `main.tex` (`arXiv:1409.5888v1`):
- Linear conformable differential equations (`\eqref{13}`, `\eqref{78}`, lines 103–114):
  `Papers.arxiv_1409_5888.conformableLinearOp`,
  `Papers.arxiv_1409_5888.IsConformableLinearSol`, and
  `Papers.arxiv_1409_5888.IsConformableLinearSol.continuousOn_iteratedConformableDeriv`.
- Conformable Cauchy function (Definition 1.1, lines 116–120):
  `Papers.arxiv_1409_5888.conformableCauchyFunction`,
  `Papers.arxiv_1409_5888.isConformableLinearSol_conformableCauchyFunction`,
  `Papers.arxiv_1409_5888.iteratedConformableDeriv_conformableCauchyFunction_self_lt`,
  `Papers.arxiv_1409_5888.iteratedConformableDeriv_conformableCauchyFunction_self_sub_one`, and
  `Papers.arxiv_1409_5888.conformableCauchyFunction_unique`.
- Constant-free Cauchy function (Remark 1.1, lines 122–126):
  `Papers.arxiv_1409_5888.conformableCauchyFunction_zero_coeff`.
- Variation of constants (Theorem 1.1, lines 132–157):
  `Papers.arxiv_1409_5888.variation_of_constants_solves`,
  `Papers.arxiv_1409_5888.eq_variation_of_constants_of_isConformableLinearSol`, and
  `Papers.arxiv_1409_5888.variation_of_constants`.
- Conformable Taylor formula (Theorem 1.2, lines 163–188):
  `Papers.arxiv_1409_5888.conformable_taylor_formula_Icc`,
  `Papers.arxiv_1409_5888.conformable_taylor_formula`, and
  `Papers.arxiv_1409_5888.conformable_taylor_formula_of_continuous`.
- Binomial sum identity (Corollary 1.3, lines 194–201):
  `Papers.arxiv_1409_5888.conformable_taylor_binomial`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Real Set
open scoped Interval Topology

namespace Papers.arxiv_1409_5888

/-! ### Linear Conformable Differential Operator and Solutions -/

section LinearOperator

/-- Higher-order linear conformable fractional differential operator
`L y t = D_α^n y t + ∑ i ∈ Icc 1 n, p i t * D_α^(n - i) y t`. -/
noncomputable def conformableLinearOp (α : ℝ) (n : ℕ) (p : ℕ → ℝ → ℝ) (y : ℝ → ℝ) (t : ℝ) : ℝ :=
  iteratedConformableDeriv α n y t +
    ∑ i ∈ Finset.Icc 1 n, p i t * iteratedConformableDeriv α (n - i) y t

/-- Function-level definitional unfolding of `conformableLinearOp`. -/
lemma conformableLinearOp_def (α : ℝ) (n : ℕ) (p : ℕ → ℝ → ℝ) (y : ℝ → ℝ) :
    conformableLinearOp α n p y = fun t ↦ iteratedConformableDeriv α n y t +
      ∑ i ∈ Finset.Icc 1 n, p i t * iteratedConformableDeriv α (n - i) y t := rfl

/-- Pointwise evaluation of `conformableLinearOp`. -/
@[simp, grind =]
theorem conformableLinearOp_apply (α : ℝ) (n : ℕ) (p : ℕ → ℝ → ℝ) (y : ℝ → ℝ) (t : ℝ) :
    conformableLinearOp α n p y t = iteratedConformableDeriv α n y t +
      ∑ i ∈ Finset.Icc 1 n, p i t * iteratedConformableDeriv α (n - i) y t := rfl

/-- Vanishing-coefficient simplification of `conformableLinearOp`. -/
theorem conformableLinearOp_zero_coeff (α : ℝ) (n : ℕ) (y : ℝ → ℝ) (t : ℝ) :
    conformableLinearOp α n 0 y t = iteratedConformableDeriv α n y t := by
  simp [conformableLinearOp_apply]

private lemma iteratedConformableDeriv_zero_fun (α : ℝ) (k : ℕ) :
    iteratedConformableDeriv α k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iteratedConformableDeriv_succ_left, ih]
    ext t
    exact conformableDeriv_zero α t

/-- Evaluation of `conformableLinearOp` on the zero function. -/
theorem conformableLinearOp_zero_fun (α : ℝ) (n : ℕ) (p : ℕ → ℝ → ℝ) (t : ℝ) :
    conformableLinearOp α n p 0 t = 0 := by
  simp [conformableLinearOp_apply, iteratedConformableDeriv_zero_fun]

private lemma iteratedConformableDeriv_congr {α : ℝ} {k : ℕ} {y₁ y₂ : ℝ → ℝ}
    (h : EqOn y₁ y₂ (Ici 0)) :
    EqOn (iteratedConformableDeriv α k y₁) (iteratedConformableDeriv α k y₂) (Ici 0) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro t ht
    rw [iteratedConformableDeriv_succ_left, iteratedConformableDeriv_succ_left,
      conformableDeriv_def, conformableDeriv_def]
    exact conformableDerivWithin_congr ih (Or.inr ht)

/-- Congruence of `conformableLinearOp` along functions agreeing on `Ici 0`. -/
theorem conformableLinearOp_congr {α : ℝ} {n : ℕ} {p : ℕ → ℝ → ℝ} {y₁ y₂ : ℝ → ℝ} {t : ℝ}
    (h : EqOn y₁ y₂ (Ici 0)) (ht : t ∈ Ici 0) :
    conformableLinearOp α n p y₁ t = conformableLinearOp α n p y₂ t := by
  simp only [conformableLinearOp_apply, iteratedConformableDeriv_congr h ht]

/-- Pointwise additivity of `conformableLinearOp` for functions with
`ConformableDiffOrderOn α n · (Ici 0)` at `t ≥ 0`. -/
theorem conformableLinearOp_add {α : ℝ} {n : ℕ} (p : ℕ → ℝ → ℝ) {y₁ y₂ : ℝ → ℝ} {t : ℝ}
    (hy₁ : ConformableDiffOrderOn α n y₁ (Ici 0))
    (hy₂ : ConformableDiffOrderOn α n y₂ (Ici 0)) (ht : 0 ≤ t) :
    conformableLinearOp α n p (y₁ + y₂) t =
      conformableLinearOp α n p y₁ t + conformableLinearOp α n p y₂ t := by
  simp only [conformableLinearOp_apply]
  rw [iteratedConformableDeriv_add hy₁ hy₂ le_rfl ht]
  have hsum : ∑ i ∈ Finset.Icc 1 n, p i t * iteratedConformableDeriv α (n - i) (y₁ + y₂) t =
      ∑ i ∈ Finset.Icc 1 n, (p i t * iteratedConformableDeriv α (n - i) y₁ t +
        p i t * iteratedConformableDeriv α (n - i) y₂ t) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [iteratedConformableDeriv_add hy₁ hy₂ (Nat.sub_le n i) ht, mul_add]
  rw [hsum, Finset.sum_add_distrib]
  ring

/-- Pointwise real-scalar homogeneity of `conformableLinearOp` for functions with
`ConformableDiffOrderOn α n · (Ici 0)` at `t ≥ 0`. -/
theorem conformableLinearOp_const_mul {α : ℝ} {n : ℕ} (p : ℕ → ℝ → ℝ) (c : ℝ) {y : ℝ → ℝ}
    {t : ℝ} (hy : ConformableDiffOrderOn α n y (Ici 0)) (ht : 0 ≤ t) :
    conformableLinearOp α n p (fun x ↦ c * y x) t = c * conformableLinearOp α n p y t := by
  simp only [conformableLinearOp_apply]
  rw [iteratedConformableDeriv_const_mul c hy le_rfl ht, mul_add, Finset.mul_sum]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [iteratedConformableDeriv_const_mul c hy (Nat.sub_le n i) ht]
  ring

/-- Pointwise negation rule for `conformableLinearOp`. -/
theorem conformableLinearOp_neg {α : ℝ} {n : ℕ} (p : ℕ → ℝ → ℝ) {y : ℝ → ℝ} {t : ℝ}
    (hy : ConformableDiffOrderOn α n y (Ici 0)) (ht : 0 ≤ t) :
    conformableLinearOp α n p (-y) t = -conformableLinearOp α n p y t := by
  have hfun : -y = fun x ↦ (-1 : ℝ) * y x := by ext x; simp
  rw [hfun, conformableLinearOp_const_mul p (-1) hy ht, neg_one_mul]

/-- Pointwise subtraction rule for `conformableLinearOp`. -/
theorem conformableLinearOp_sub {α : ℝ} {n : ℕ} (p : ℕ → ℝ → ℝ) {y₁ y₂ : ℝ → ℝ} {t : ℝ}
    (hy₁ : ConformableDiffOrderOn α n y₁ (Ici 0))
    (hy₂ : ConformableDiffOrderOn α n y₂ (Ici 0)) (ht : 0 ≤ t) :
    conformableLinearOp α n p (y₁ - y₂) t =
      conformableLinearOp α n p y₁ t - conformableLinearOp α n p y₂ t := by
  rw [sub_eq_add_neg, conformableLinearOp_add p hy₁ (hy₂.const_mul Subset.rfl
    (uniqueDiffOn_Ici 0) (-1) |> fun h ↦ by simpa [Pi.neg_def] using h) ht]
  rw [conformableLinearOp_neg p hy₂ ht, sub_eq_add_neg]

/-- Solution predicate for `conformableLinearOp α n p y t = f t` on `[0, ∞)`: `y` is continuous
on `Ici 0` (blocking jump discontinuities at `0`, since `HasConformableDerivAt` at `0` only tests
the right-hand derivative limit; see `Real.not_continuousWithinAt_ite_zero`), has conformable
differentiability order `n` on `Ici 0`, and satisfies the equation pointwise on `Ici 0`. -/
def IsConformableLinearSol (α : ℝ) (n : ℕ) (p : ℕ → ℝ → ℝ) (f y : ℝ → ℝ) : Prop :=
  ContinuousOn y (Ici 0) ∧ ConformableDiffOrderOn α n y (Ici 0) ∧
    ∀ t ∈ Ici 0, conformableLinearOp α n p y t = f t

/-- Definitional equality for `IsConformableLinearSol`. -/
lemma isConformableLinearSol_def (α : ℝ) (n : ℕ) (p : ℕ → ℝ → ℝ) (f y : ℝ → ℝ) :
    IsConformableLinearSol α n p f y =
      (ContinuousOn y (Ici 0) ∧ ConformableDiffOrderOn α n y (Ici 0) ∧
        ∀ t ∈ Ici 0, conformableLinearOp α n p y t = f t) := rfl

/-- Characterization of `IsConformableLinearSol`. -/
@[simp, grind =]
theorem isConformableLinearSol_iff (α : ℝ) (n : ℕ) (p : ℕ → ℝ → ℝ) (f y : ℝ → ℝ) :
    IsConformableLinearSol α n p f y ↔
      ContinuousOn y (Ici 0) ∧ ConformableDiffOrderOn α n y (Ici 0) ∧
        ∀ t ∈ Ici 0, conformableLinearOp α n p y t = f t := Iff.rfl

/-- Transfer `IsConformableLinearSol` along functions agreeing on `Ici 0`. -/
theorem IsConformableLinearSol.congr {α : ℝ} {n : ℕ} {p : ℕ → ℝ → ℝ} {f y₁ y₂ : ℝ → ℝ}
    (hy : IsConformableLinearSol α n p f y₁) (h : EqOn y₁ y₂ (Ici 0)) :
    IsConformableLinearSol α n p f y₂ := by
  refine ⟨hy.1.congr h.symm, fun k hk t ht ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨d, hd⟩ := hy.2.1 k hk t ht
    have heq : EqOn (iteratedConformableDerivWithin α k y₁ (Ici 0))
        (iteratedConformableDerivWithin α k y₂ (Ici 0)) (Ici 0) :=
      iteratedConformableDeriv_congr h
    exact ⟨d, hd.congr heq (Or.inr ht)⟩
  · rw [← conformableLinearOp_congr h ht]
    exact hy.2.2 t ht

/-- The zero function solves the homogeneous linear conformable equation. -/
theorem isConformableLinearSol_zero (α : ℝ) (n : ℕ) (p : ℕ → ℝ → ℝ) :
    IsConformableLinearSol α n p 0 0 := by
  refine ⟨continuousOn_const, fun k _ t ht ↦ ⟨0, ?_⟩, ?_⟩
  · rw [← iteratedConformableDeriv_def, iteratedConformableDeriv_zero_fun]
    exact hasConformableDerivAt_const ht 0
  · exact fun t _ ↦ conformableLinearOp_zero_fun α n p t

/-- Sum closure for `IsConformableLinearSol`. -/
theorem IsConformableLinearSol.add {α : ℝ} {n : ℕ} {p : ℕ → ℝ → ℝ} {f₁ f₂ y₁ y₂ : ℝ → ℝ}
    (h₁ : IsConformableLinearSol α n p f₁ y₁) (h₂ : IsConformableLinearSol α n p f₂ y₂) :
    IsConformableLinearSol α n p (f₁ + f₂) (y₁ + y₂) :=
  ⟨h₁.1.add h₂.1, h₁.2.1.add Subset.rfl (uniqueDiffOn_Ici 0) h₂.2.1, fun t ht ↦ by
    rw [conformableLinearOp_add p h₁.2.1 h₂.2.1 ht, h₁.2.2 t ht, h₂.2.2 t ht, Pi.add_apply]⟩

/-- Scalar multiplication closure for `IsConformableLinearSol`. -/
theorem IsConformableLinearSol.const_mul {α : ℝ} {n : ℕ} {p : ℕ → ℝ → ℝ} (c : ℝ)
    {f y : ℝ → ℝ} (h : IsConformableLinearSol α n p f y) :
    IsConformableLinearSol α n p (fun t ↦ c * f t) (fun t ↦ c * y t) :=
  ⟨continuousOn_const.mul h.1, h.2.1.const_mul Subset.rfl (uniqueDiffOn_Ici 0) c, fun t ht ↦ by
    rw [conformableLinearOp_const_mul p c h.2.1 ht, h.2.2 t ht]⟩

/-- Negation closure for `IsConformableLinearSol`. -/
theorem IsConformableLinearSol.neg {α : ℝ} {n : ℕ} {p : ℕ → ℝ → ℝ} {f y : ℝ → ℝ}
    (h : IsConformableLinearSol α n p f y) :
    IsConformableLinearSol α n p (-f) (-y) := by
  simpa [Pi.neg_def, neg_one_mul] using h.const_mul (-1)

/-- Subtraction closure for `IsConformableLinearSol`. -/
theorem IsConformableLinearSol.sub {α : ℝ} {n : ℕ} {p : ℕ → ℝ → ℝ} {f₁ f₂ y₁ y₂ : ℝ → ℝ}
    (h₁ : IsConformableLinearSol α n p f₁ y₁) (h₂ : IsConformableLinearSol α n p f₂ y₂) :
    IsConformableLinearSol α n p (f₁ - f₂) (y₁ - y₂) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

/-- Continuity on `[0, ∞)` of all iterated conformable derivatives up to order `n` for a
solution of `L y = f` with continuous coefficients `p_i` and forcing `f`. -/
theorem IsConformableLinearSol.continuousOn_iteratedConformableDeriv {α : ℝ} {n k : ℕ}
    {p : ℕ → ℝ → ℝ} {f y : ℝ → ℝ} (hy : IsConformableLinearSol α n p f y)
    (hp : ∀ i ∈ Finset.Icc 1 n, ContinuousOn (p i) (Ici 0)) (hf : ContinuousOn f (Ici 0))
    (hk : k ≤ n) : ContinuousOn (iteratedConformableDeriv α k y) (Ici 0) := by
  rcases hk.eq_or_lt with rfl | hk_lt
  · have hsum : ContinuousOn (fun t ↦ f t -
        ∑ i ∈ Finset.Icc 1 k, p i t * iteratedConformableDeriv α (k - i) y t) (Ici 0) := by
      refine hf.sub (continuousOn_finsetSum _ fun i hi ↦ ?_)
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hsub_lt : k - i < k := Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_one
        (hi1.trans (Finset.mem_Icc.mp hi).2)) hi1
      exact (hp i hi).mul (hy.2.1.continuousOn_Ici hsub_lt fun _ ↦ hy.1 0 le_rfl)
    refine hsum.congr fun t ht ↦ ?_
    have heq := hy.2.2 t ht
    rw [conformableLinearOp_apply] at heq
    linarith
  · exact hy.2.1.continuousOn_Ici hk_lt fun _ ↦ hy.1 0 le_rfl

end LinearOperator

/-! ### Companion System and Conformable Cauchy Function -/

section CauchyFunction

/-- Companion bounded linear operator on `Fin n → ℝ` associated to the `n`-th order linear
conformable equation `L y = 0` after the time reparametrization `u = t ^ α / α`, extended
continuously to `ℝ` via `max u 0`. -/
noncomputable def conformableCompanionOp (α : ℝ) (n : ℕ) (p : ℕ → ℝ → ℝ) (hn : 0 < n) (u : ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  (∑ k : Fin n, if hk : k.val + 1 < n then
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) ⟨k.val + 1, hk⟩).smulRight
        (Pi.single (M := fun _ : Fin n ↦ ℝ) k (1 : ℝ))
    else 0) -
    ∑ j : Fin n, p (n - j.val) (conformableInvTime α (max u 0)) •
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) j).smulRight
        (Pi.single (M := fun _ : Fin n ↦ ℝ) ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ (1 : ℝ)))

/-- Definitional unfolding of `conformableCompanionOp`. -/
lemma conformableCompanionOp_def (α : ℝ) (n : ℕ) (p : ℕ → ℝ → ℝ) (hn : 0 < n) (u : ℝ) :
    conformableCompanionOp α n p hn u =
      (∑ k : Fin n, if hk : k.val + 1 < n then
          (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ)
            ⟨k.val + 1, hk⟩).smulRight (Pi.single (M := fun _ : Fin n ↦ ℝ) k (1 : ℝ))
        else 0) -
        ∑ j : Fin n, p (n - j.val) (conformableInvTime α (max u 0)) •
          ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) j).smulRight
            (Pi.single (M := fun _ : Fin n ↦ ℝ)
              ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ (1 : ℝ))) := rfl

/-- Coordinatewise evaluation of `conformableCompanionOp`. -/
@[simp, grind =]
theorem conformableCompanionOp_apply (α : ℝ) (n : ℕ) (p : ℕ → ℝ → ℝ) (hn : 0 < n) (u : ℝ)
    (v : Fin n → ℝ) (m : Fin n) :
    conformableCompanionOp α n p hn u v m =
      if hm : m.val + 1 < n then v ⟨m.val + 1, hm⟩
      else - ∑ j : Fin n, p (n - j.val) (conformableInvTime α (max u 0)) * v j := by
  rw [conformableCompanionOp_def, sub_apply, sum_apply, sum_apply, Pi.sub_apply,
    Finset.sum_apply, Finset.sum_apply]
  have hshift : (∑ k : Fin n, (if hk : k.val + 1 < n then
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ)
          ⟨k.val + 1, hk⟩).smulRight (Pi.single (M := fun _ : Fin n ↦ ℝ) k (1 : ℝ)) else 0) v m) =
      if hm : m.val + 1 < n then v ⟨m.val + 1, hm⟩ else 0 := by
    have hterm : ∀ k : Fin n, (if hk : k.val + 1 < n then
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ)
          ⟨k.val + 1, hk⟩).smulRight (Pi.single (M := fun _ : Fin n ↦ ℝ) k (1 : ℝ)) else 0) v m =
        if k = m then (if hm : m.val + 1 < n then v ⟨m.val + 1, hm⟩ else 0) else 0 := by
      intro k
      by_cases hkm : k = m
      · subst hkm; by_cases hk : k.val + 1 < n <;> simp [hk]
      · by_cases hk : k.val + 1 < n <;> simp [hk, hkm]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hbot : (∑ j : Fin n, (p (n - j.val) (conformableInvTime α (max u 0)) •
        ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) j).smulRight
          (Pi.single (M := fun _ : Fin n ↦ ℝ)
            ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ (1 : ℝ)))) v m) =
      if m.val + 1 < n then 0
      else ∑ j : Fin n, p (n - j.val) (conformableInvTime α (max u 0)) * v j := by
    by_cases hm : m.val + 1 < n
    · rw [ite_eq_left hm]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : m ≠ ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ :=
        Fin.ne_of_val_ne (by dsimp; omega)
      simp [hne]
    · rw [ite_eq_right hm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have heq : m = ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ :=
        Fin.ext (by have := m.isLt; dsimp; omega)
      simp [heq, smul_eq_mul]
  rw [hshift, hbot]
  split_ifs <;> ring

/-- Continuity of `conformableCompanionOp` on `ℝ` when `α > 0` and all coefficients
`p_i` (`1 ≤ i ≤ n`) are continuous on `[0, ∞)`. -/
theorem continuous_conformableCompanionOp {α : ℝ} {n : ℕ} {p : ℕ → ℝ → ℝ} (hα : 0 < α)
    (hn : 0 < n) (hp : ∀ i ∈ Finset.Icc 1 n, ContinuousOn (p i) (Ici 0)) :
    Continuous (conformableCompanionOp α n p hn) := by
  rw [funext (conformableCompanionOp_def α n p hn)]
  refine continuous_const.sub (continuous_finsetSum Finset.univ fun j _ ↦ ?_)
  have hj : n - j.val ∈ Finset.Icc 1 n := by
    rw [Finset.mem_Icc]
    exact ⟨Nat.sub_pos_of_lt j.isLt, Nat.sub_le n j.val⟩
  have hmaps : MapsTo (fun u : ℝ ↦ conformableInvTime α (max u 0)) univ (Ici 0) :=
    fun u _ ↦ conformableInvTime_nonneg hα (le_max_right u 0)
  have hinv : Continuous (fun u : ℝ ↦ conformableInvTime α (max u 0)) :=
    (continuous_conformableInvTime hα.le).comp (continuous_id.max continuous_const)
  have hpj : Continuous (fun u : ℝ ↦ p (n - j.val) (conformableInvTime α (max u 0))) :=
    (hp (n - j.val) hj).comp_continuous hinv fun u ↦ hmaps (mem_univ u)
  exact hpj.smul continuous_const

/-- Conformable Cauchy function `y(t, s)` for the `n`-th order linear conformable differential
equation `L y = 0` (`0` when `n = 0`), constructed via the companion propagator. -/
noncomputable def conformableCauchyFunction (α : ℝ) (n : ℕ) (p : ℕ → ℝ → ℝ) (t s : ℝ) : ℝ :=
  if hn : 0 < n then
    TauCeti.linearPropagator (conformableCompanionOp α n p hn)
      (conformableTime α t) (conformableTime α s)
      (Pi.single ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ (1 : ℝ)) ⟨0, hn⟩
  else 0

/-- Definitional unfolding of `conformableCauchyFunction`. -/
lemma conformableCauchyFunction_def (α : ℝ) (n : ℕ) (p : ℕ → ℝ → ℝ) (t s : ℝ) :
    conformableCauchyFunction α n p t s =
      if hn : 0 < n then
        TauCeti.linearPropagator (conformableCompanionOp α n p hn)
          (conformableTime α t) (conformableTime α s)
          (Pi.single ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ (1 : ℝ)) ⟨0, hn⟩
      else 0 := rfl

/-- Order-`0` vanishing of `conformableCauchyFunction`. -/
@[simp, grind =]
theorem conformableCauchyFunction_zero (α : ℝ) (p : ℕ → ℝ → ℝ) (t s : ℝ) :
    conformableCauchyFunction α 0 p t s = 0 := by
  simp [conformableCauchyFunction_def]

/-- Diagonal evaluation `conformableCauchyFunction α n p s s` for `α > 0` and continuous
coefficients `p_i` (`1 ≤ i ≤ n`): equals `1` if `n = 1` and `0` otherwise. -/
theorem conformableCauchyFunction_self {α : ℝ} {n : ℕ} {p : ℕ → ℝ → ℝ} (hα : 0 < α)
    (hp : ∀ i ∈ Finset.Icc 1 n, ContinuousOn (p i) (Ici 0)) (s : ℝ) :
    conformableCauchyFunction α n p s s = if n = 1 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [conformableCauchyFunction_def, dite_eq_left hn,
      TauCeti.linearPropagator_self (continuous_conformableCompanionOp hα hn hp)]
    change (Pi.single (M := fun _ : Fin n ↦ ℝ)
      ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ (1 : ℝ)) ⟨0, hn⟩ = _
    rw [Pi.single_apply]
    by_cases hn1 : n = 1
    · subst hn1; simp
    · have hne : (⟨0, hn⟩ : Fin n) ≠ ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ :=
        Fin.ne_of_val_ne (by dsimp; omega)
      simp [hn1, hne]

private lemma companion_sum_eq_Icc (n : ℕ) (g w : ℕ → ℝ) (v : Fin n → ℝ)
    (hv : ∀ j : Fin n, v j = w j.val) :
    (∑ j : Fin n, g (n - j.val) * v j) = ∑ i ∈ Finset.Icc 1 n, g i * w (n - i) := by
  refine Finset.sum_bij (fun j _ ↦ n - j.val) ?_ ?_ ?_ ?_
  · intro j _; rw [Finset.mem_Icc]; exact ⟨Nat.sub_pos_of_lt j.isLt, Nat.sub_le n j.val⟩
  · intro j₁ _ j₂ _ h; ext; have := j₁.isLt; have := j₂.isLt; omega
  · intro i hi
    rw [Finset.mem_Icc] at hi
    exact ⟨⟨n - i, by omega⟩, Finset.mem_univ _, Nat.sub_sub_self hi.2⟩
  · intro j _; rw [hv j, Nat.sub_sub_self j.isLt.le]

private lemma continuous_forcing_single {α : ℝ} {n : ℕ} (hn : 0 < n) (hα : 0 < α)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) :
    Continuous (fun u : ℝ ↦
      (Pi.single (M := fun _ : Fin n ↦ ℝ) ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
        (f (conformableInvTime α (max u 0))) : Fin n → ℝ)) := by
  have hinv : Continuous (fun u : ℝ ↦ conformableInvTime α (max u 0)) :=
    (continuous_conformableInvTime hα.le).comp (continuous_id.max continuous_const)
  have hf_cont : Continuous (fun u : ℝ ↦ f (conformableInvTime α (max u 0))) :=
    hf.comp_continuous hinv fun u ↦ conformableInvTime_nonneg hα (le_max_right u 0)
  have heq : (fun u : ℝ ↦
        (Pi.single (M := fun _ : Fin n ↦ ℝ) ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
          (f (conformableInvTime α (max u 0))) : Fin n → ℝ)) =
      fun u ↦ f (conformableInvTime α (max u 0)) •
        (Pi.single (M := fun _ : Fin n ↦ ℝ) ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
          (1 : ℝ) : Fin n → ℝ) := by
    ext u j
    simp [Pi.single_apply, smul_eq_mul]
  rw [heq]
  exact hf_cont.smul continuous_const

private lemma isConformableLinearSol_of_companion_hasDerivAt {α : ℝ} {n : ℕ}
    {p : ℕ → ℝ → ℝ} {f y : ℝ → ℝ} (hα : 0 < α) (hn : 0 < n)
    (hp : ∀ i ∈ Finset.Icc 1 n, ContinuousOn (p i) (Ici 0)) (hf : ContinuousOn f (Ici 0))
    {V : ℝ → Fin n → ℝ}
    (hV : ∀ u, HasDerivAt V (conformableCompanionOp α n p hn u (V u) +
      Pi.single (M := fun _ : Fin n ↦ ℝ) ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
        (f (conformableInvTime α (max u 0)))) u)
    (hy : EqOn y (fun t ↦ V (conformableTime α t) ⟨0, hn⟩) (Ici 0)) :
    IsConformableLinearSol α n p f y ∧
      ∀ (k : ℕ) (hk : k < n) (t : ℝ), 0 ≤ t →
        iteratedConformableDeriv α k y t = V (conformableTime α t) ⟨k, hk⟩ := by
  let F : ℝ → Fin n → ℝ := fun u ↦
    Pi.single (M := fun _ : Fin n ↦ ℝ) ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
      (f (conformableInvTime α (max u 0)))
  have hF_cont : Continuous F := continuous_forcing_single hn hα hf
  have hV_cont : Continuous V := continuous_iff_continuousAt.mpr fun u ↦ (hV u).continuousAt
  have hRHS_cont : Continuous (fun u ↦ conformableCompanionOp α n p hn u (V u) + F u) :=
    ((continuous_conformableCompanionOp hα hn hp).clm_apply hV_cont).add hF_cont
  have hcomp : ∀ (k : Fin n) (t : ℝ), 0 ≤ t →
      HasConformableDerivAt α (fun τ ↦ V (conformableTime α τ) k)
        ((conformableCompanionOp α n p hn (conformableTime α t)
          (V (conformableTime α t)) + F (conformableTime α t)) k) t := by
    intro k t ht
    have hg_deriv : ∀ u, HasDerivAt (fun w ↦ V w k)
        ((conformableCompanionOp α n p hn u (V u) + F u) k) u :=
      fun u ↦ hasDerivAt_pi.mp (hV u) k
    have hg'_cont : Continuous (fun u ↦ (conformableCompanionOp α n p hn u (V u) + F u) k) :=
      (continuous_apply k).comp hRHS_cont
    rcases ht.eq_or_lt with rfl | ht_pos
    · have hmaps : MapsTo (conformableTime α) (Ici 0) (Ici 0) :=
        fun _ hx ↦ conformableTime_nonneg hα hx
      rw [hasConformableDerivAt_iff_within]
      change HasConformableDerivWithinAt α ((fun w ↦ V w k) ∘ conformableTime α) _ (Ici 0) 0
      simpa only [conformableTime_zero hα.ne'] using
        hasConformableDerivWithinAt_comp_conformableTime_zero hα hmaps
          (fun u _ ↦ (hg_deriv u).hasDerivWithinAt)
          (hg'_cont.continuousAt.continuousWithinAt.mono_left (nhdsWithin_mono 0 inter_subset_left))
    · exact hasConformableDerivAt_comp_conformableTime hα.ne' ht_pos
        (hg_deriv (conformableTime α t))
  have hind : ∀ (k : ℕ) (hk : k < n),
      (∀ t ∈ Ici 0, iteratedConformableDeriv α k y t = V (conformableTime α t) ⟨k, hk⟩) ∧
      (∀ t ∈ Ici 0, HasConformableDerivAt α (iteratedConformableDeriv α k y)
        ((conformableCompanionOp α n p hn (conformableTime α t)
          (V (conformableTime α t)) + F (conformableTime α t)) ⟨k, hk⟩) t) := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨fun t ht ↦ hy ht, fun t ht ↦ (hcomp ⟨0, hn⟩ t ht).congr hy.symm⟩
    | succ k ih =>
      have hk0 : k < n := Nat.lt_of_succ_lt hk
      obtain ⟨_, ih_deriv⟩ := ih hk0
      have heq_succ : EqOn (iteratedConformableDeriv α (k + 1) y)
          (fun t ↦ V (conformableTime α t) ⟨k + 1, hk⟩) (Ici 0) := by
        intro t ht
        rw [iteratedConformableDeriv_succ_left, (ih_deriv t ht).conformableDeriv, Pi.add_apply,
          conformableCompanionOp_apply, dite_eq_left hk]
        have hne : (⟨k, hk0⟩ : Fin n) ≠ ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ :=
          Fin.ne_of_val_ne (by dsimp; omega)
        simp [F, hne]
      exact ⟨heq_succ, fun t ht ↦ (hcomp ⟨k + 1, hk⟩ t ht).congr heq_succ.symm⟩
  have hy_cont0 : Continuous (fun t ↦ V (conformableTime α t) ⟨0, hn⟩) :=
    (continuous_apply (⟨0, hn⟩ : Fin n)).comp (hV_cont.comp (continuous_conformableTime hα.le))
  have hy_cont : ContinuousOn y (Ici 0) := hy_cont0.continuousOn.congr hy
  have hy_ord : ConformableDiffOrderOn α n y (Ici 0) := fun k hk t ht ↦
    ⟨_, ((hind k hk).2 t ht).hasConformableDerivWithinAt⟩
  have hy_eq : ∀ t ∈ Ici 0, conformableLinearOp α n p y t = f t := by
    intro t ht
    have hn1 : n - 1 < n := Nat.sub_lt hn Nat.zero_lt_one
    have hd := (hind (n - 1) hn1).2 t ht
    have hsucc : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    have hDn : iteratedConformableDeriv α n y t =
        (conformableCompanionOp α n p hn (conformableTime α t)
          (V (conformableTime α t)) + F (conformableTime α t)) ⟨n - 1, hn1⟩ := by
      conv_lhs => rw [hsucc, iteratedConformableDeriv_succ_left]
      exact hd.conformableDeriv
    have hnot : ¬ (n - 1 + 1 < n) := by omega
    have hmax : conformableInvTime α (max (conformableTime α t) 0) = t := by
      rw [max_eq_left (conformableTime_nonneg hα ht), conformableInvTime_conformableTime hα ht]
    rw [Pi.add_apply, conformableCompanionOp_apply, dite_eq_right hnot] at hDn
    simp only [F, Pi.single_eq_same, hmax] at hDn
    have hsum : (∑ j : Fin n, p (n - j.val) t * V (conformableTime α t) j) =
        ∑ i ∈ Finset.Icc 1 n, p i t * iteratedConformableDeriv α (n - i) y t :=
      companion_sum_eq_Icc n (fun i ↦ p i t) (fun m ↦ iteratedConformableDeriv α m y t)
        (V (conformableTime α t)) fun j ↦ ((hind j.val j.isLt).1 t ht).symm
    rw [conformableLinearOp_apply, hDn, hsum]
    ring
  exact ⟨⟨hy_cont, hy_ord, hy_eq⟩, fun k hk t ht ↦ (hind k hk).1 t ht⟩

/-- For `α > 0`, `n > 0`, continuous coefficients `p_i` on `[0, ∞)`, and `s : ℝ`, the Cauchy
function `t ↦ conformableCauchyFunction α n p t s` solves the homogeneous equation `L y = 0`. -/
theorem isConformableLinearSol_conformableCauchyFunction {α : ℝ} {n : ℕ} {p : ℕ → ℝ → ℝ}
    {s : ℝ} (hα : 0 < α) (hn : 0 < n)
    (hp : ∀ i ∈ Finset.Icc 1 n, ContinuousOn (p i) (Ici 0)) :
    IsConformableLinearSol α n p 0 (fun t ↦ conformableCauchyFunction α n p t s) := by
  have hM := continuous_conformableCompanionOp hα hn hp
  let x₀ : Fin n → ℝ :=
    Pi.single (M := fun _ : Fin n ↦ ℝ) ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ (1 : ℝ)
  let V : ℝ → Fin n → ℝ := fun u ↦
    TauCeti.linearPropagator (conformableCompanionOp α n p hn) u (conformableTime α s) x₀
  have hV : ∀ u, HasDerivAt V (conformableCompanionOp α n p hn u (V u) +
      Pi.single (M := fun _ : Fin n ↦ ℝ) ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
        ((0 : ℝ → ℝ) (conformableInvTime α (max u 0)))) u := by
    intro u
    simpa [Pi.single_zero] using
      TauCeti.hasDerivAt_linearPropagator_apply hM (conformableTime α s) x₀ u
  exact (isConformableLinearSol_of_companion_hasDerivAt hα hn hp continuousOn_const hV
    (y := fun t ↦ conformableCauchyFunction α n p t s)
    fun t _ ↦ by simp [V, x₀, conformableCauchyFunction_def, dite_eq_left hn]).1

private lemma iteratedConformableDeriv_conformableCauchyFunction_self {α : ℝ} {n k : ℕ}
    {p : ℕ → ℝ → ℝ} {s : ℝ} (hα : 0 < α) (hn : 0 < n)
    (hp : ∀ i ∈ Finset.Icc 1 n, ContinuousOn (p i) (Ici 0)) (hs : 0 ≤ s) (hk : k < n) :
    iteratedConformableDeriv α k (fun t ↦ conformableCauchyFunction α n p t s) s =
      (Pi.single (M := fun _ : Fin n ↦ ℝ)
        ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ (1 : ℝ)) ⟨k, hk⟩ := by
  have hM := continuous_conformableCompanionOp hα hn hp
  let x₀ : Fin n → ℝ :=
    Pi.single (M := fun _ : Fin n ↦ ℝ) ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ (1 : ℝ)
  let V : ℝ → Fin n → ℝ := fun u ↦
    TauCeti.linearPropagator (conformableCompanionOp α n p hn) u (conformableTime α s) x₀
  have hV : ∀ u, HasDerivAt V (conformableCompanionOp α n p hn u (V u) +
      Pi.single (M := fun _ : Fin n ↦ ℝ) ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
        ((0 : ℝ → ℝ) (conformableInvTime α (max u 0)))) u := by
    intro u
    simpa [Pi.single_zero] using
      TauCeti.hasDerivAt_linearPropagator_apply hM (conformableTime α s) x₀ u
  have hk_eq := (isConformableLinearSol_of_companion_hasDerivAt hα hn hp continuousOn_const hV
    (y := fun t ↦ conformableCauchyFunction α n p t s)
    fun t _ ↦ by simp [V, x₀, conformableCauchyFunction_def, dite_eq_left hn]).2 k hk s hs
  simpa [V, TauCeti.linearPropagator_self hM (conformableTime α s)] using hk_eq

/-- Initial values of order `i < n - 1` of `t ↦ conformableCauchyFunction α n p t s` at `s ≥ 0`. -/
theorem iteratedConformableDeriv_conformableCauchyFunction_self_lt {α : ℝ} {n i : ℕ}
    {p : ℕ → ℝ → ℝ} {s : ℝ} (hα : 0 < α) (hn : 0 < n)
    (hp : ∀ i ∈ Finset.Icc 1 n, ContinuousOn (p i) (Ici 0)) (hs : 0 ≤ s) (hi : i < n - 1) :
    iteratedConformableDeriv α i (fun t ↦ conformableCauchyFunction α n p t s) s = 0 := by
  have hin : i < n := lt_of_lt_of_le hi (Nat.sub_le n 1)
  rw [iteratedConformableDeriv_conformableCauchyFunction_self hα hn hp hs hin, Pi.single_apply]
  have hne : (⟨i, hin⟩ : Fin n) ≠ ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ :=
    Fin.ne_of_val_ne (by dsimp; omega)
  simp [hne]

/-- Initial value of order `n - 1` of `t ↦ conformableCauchyFunction α n p t s` at `s ≥ 0`. -/
theorem iteratedConformableDeriv_conformableCauchyFunction_self_sub_one {α : ℝ} {n : ℕ}
    {p : ℕ → ℝ → ℝ} {s : ℝ} (hα : 0 < α) (hn : 0 < n)
    (hp : ∀ i ∈ Finset.Icc 1 n, ContinuousOn (p i) (Ici 0)) (hs : 0 ≤ s) :
    iteratedConformableDeriv α (n - 1) (fun t ↦ conformableCauchyFunction α n p t s) s = 1 := by
  have hn1 : n - 1 < n := Nat.sub_lt hn Nat.zero_lt_one
  rw [iteratedConformableDeriv_conformableCauchyFunction_self hα hn hp hs hn1]
  exact Pi.single_eq_same _ _

/-- Propagator representation of any solution `y` of `L y = f` on `[0, ∞)`: the state vector
`k ↦ D_α^k y t` (`k < n`) equals the companion propagator applied to the state at `s ≥ 0` plus
the Duhamel integral on `[φ_α(s), φ_α(t)]`. -/
theorem eq_linearPropagator_of_isConformableLinearSol {α : ℝ} {n : ℕ} {p : ℕ → ℝ → ℝ}
    {f y : ℝ → ℝ} {s t : ℝ} (hα : 0 < α) (hn : 0 < n)
    (hp : ∀ i ∈ Finset.Icc 1 n, ContinuousOn (p i) (Ici 0)) (hf : ContinuousOn f (Ici 0))
    (hy : IsConformableLinearSol α n p f y) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (fun k : Fin n ↦ iteratedConformableDeriv α k.val y t) =
      TauCeti.linearPropagator (conformableCompanionOp α n p hn)
        (conformableTime α t) (conformableTime α s)
        (fun k : Fin n ↦ iteratedConformableDeriv α k.val y s) +
      ∫ σ in conformableTime α s..conformableTime α t,
        TauCeti.linearPropagator (conformableCompanionOp α n p hn)
          (conformableTime α t) σ
          (Pi.single (M := fun _ : Fin n ↦ ℝ) ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
            (f (conformableInvTime α (max σ 0)))) := by
  let M := conformableCompanionOp α n p hn
  have hM : Continuous M := continuous_conformableCompanionOp hα hn hp
  let F : ℝ → Fin n → ℝ := fun u ↦
    Pi.single (M := fun _ : Fin n ↦ ℝ) ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
      (f (conformableInvTime α (max u 0)))
  have hF_cont : Continuous F := continuous_forcing_single hn hα hf
  let W : ℝ → Fin n → ℝ := fun u k ↦ iteratedConformableDeriv α k.val y (conformableInvTime α u)
  have hW_cont : ContinuousOn W (Ici 0) := by
    refine continuousOn_pi.mpr fun k ↦ ?_
    exact (hy.continuousOn_iteratedConformableDeriv hp hf k.isLt.le).comp
      (continuousOn_conformableInvTime hα.le) fun u hu ↦ conformableInvTime_nonneg hα hu
  have hW_deriv : ∀ u ∈ Ioi 0, HasDerivAt W (M u (W u) + F u) u := by
    intro u hu
    refine hasDerivAt_pi.mpr fun k ↦ ?_
    have ht_pos : 0 < conformableInvTime α u := conformableInvTime_pos hα hu
    obtain ⟨d, hd⟩ := hy.2.1 k.val k.isLt (conformableInvTime α u) ht_pos.le
    have hd_at : HasConformableDerivAt α (iteratedConformableDeriv α k.val y) d
        (conformableInvTime α u) := hd
    have hd' : HasConformableDerivAt α (iteratedConformableDeriv α k.val y)
        (iteratedConformableDeriv α (k.val + 1) y (conformableInvTime α u))
        (conformableInvTime α u) := by
      rw [iteratedConformableDeriv_succ_left, hd_at.conformableDeriv]
      exact hd_at
    have hcomp := hasDerivAt_comp_conformableInvTime hα hu hd'
    refine hcomp.congr_deriv ?_
    rw [Pi.add_apply, conformableCompanionOp_apply]
    by_cases hk : k.val + 1 < n
    · rw [dite_eq_left hk]
      have hne : k ≠ ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ :=
        Fin.ne_of_val_ne (by dsimp; omega)
      simp [F, W, hne]
    · rw [dite_eq_right hk]
      have hke : k = ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ :=
        Fin.ext (by have := k.isLt; dsimp; omega)
      have hmax : conformableInvTime α (max u 0) = conformableInvTime α u := by
        rw [max_eq_left hu.le]
      simp only [F, hke, Pi.single_eq_same, hmax]
      have hsum : (∑ j : Fin n, p (n - j.val) (conformableInvTime α u) * W u j) =
          ∑ i ∈ Finset.Icc 1 n, p i (conformableInvTime α u) *
            iteratedConformableDeriv α (n - i) y (conformableInvTime α u) :=
        companion_sum_eq_Icc n (fun i ↦ p i (conformableInvTime α u))
          (fun m ↦ iteratedConformableDeriv α m y (conformableInvTime α u)) (W u) fun _ ↦ rfl
      have heq := hy.2.2 (conformableInvTime α u) ht_pos.le
      rw [conformableLinearOp_apply] at heq
      rw [show (⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ : Fin n).val + 1 = n from by dsimp; omega,
        hsum]
      linarith
  let u₀ := conformableTime α s
  let u := conformableTime α t
  have hu₀ : 0 ≤ u₀ := conformableTime_nonneg hα hs
  have hu : 0 ≤ u := conformableTime_nonneg hα ht
  let P : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := fun σ ↦ TauCeti.linearPropagator M u σ
  have hP_cont : Continuous P :=
    (TauCeti.continuous_linearPropagator hM).comp (continuous_const.prodMk continuous_id)
  have hPW_cont : ContinuousOn (fun σ ↦ P σ (W σ)) [[u₀, u]] :=
    hP_cont.continuousOn.clm_apply (hW_cont.mono (ordConnected_Ici.uIcc_subset hu₀ hu))
  have hPF_cont : Continuous (fun σ ↦ P σ (F σ)) := hP_cont.clm_apply hF_cont
  have hPW_deriv : ∀ σ ∈ Ioo (min u₀ u) (max u₀ u),
      HasDerivWithinAt (fun σ ↦ P σ (W σ)) (P σ (F σ)) (Ioi σ) σ := by
    intro σ hσ
    have hσ_pos : 0 < σ := (le_min hu₀ hu).trans_lt hσ.1
    have hd_clm := (TauCeti.hasDerivAt_linearPropagator_right hM u σ).clm_apply
      (hW_deriv σ hσ_pos)
    refine (hd_clm.congr_deriv ?_).hasDerivWithinAt
    rw [map_add, neg_apply, _root_.mul_apply_eq_comp]
    abel
  have hint := intervalIntegral.integral_eq_sub_of_hasDeriv_right hPW_cont hPW_deriv
    (hPF_cont.intervalIntegrable u₀ u)
  have hPu : P u (W u) = W u := by
    simp only [P, TauCeti.linearPropagator_self hM u, one_apply_eq_self]
  have hWu : W u = fun k : Fin n ↦ iteratedConformableDeriv α k.val y t := by
    ext k; simp [W, u, conformableInvTime_conformableTime hα ht]
  have hWu₀ : W u₀ = fun k : Fin n ↦ iteratedConformableDeriv α k.val y s := by
    ext k; simp [W, u₀, conformableInvTime_conformableTime hα hs]
  rw [hPu, hWu, hWu₀] at hint
  exact eq_add_of_sub_eq' hint.symm

/-- Uniqueness of solutions on `[0, ∞)` for the initial value problem `L y = f` with prescribed
initial values `D_α^i y s` (`0 ≤ i < n`) at `s ≥ 0`. -/
theorem isConformableLinearSol_unique {α : ℝ} {n : ℕ} {p : ℕ → ℝ → ℝ} {f y₁ y₂ : ℝ → ℝ} {s : ℝ}
    (hα : 0 < α) (hn : 0 < n) (hp : ∀ i ∈ Finset.Icc 1 n, ContinuousOn (p i) (Ici 0))
    (hy₁ : IsConformableLinearSol α n p f y₁) (hy₂ : IsConformableLinearSol α n p f y₂)
    (hs : 0 ≤ s)
    (hinit : ∀ i < n, iteratedConformableDeriv α i y₁ s = iteratedConformableDeriv α i y₂ s) :
    EqOn y₁ y₂ (Ici 0) := by
  intro t ht
  have hdiff : IsConformableLinearSol α n p (fun _ ↦ 0) (y₁ - y₂) := by
    have hsub := hy₁.sub hy₂
    exact ⟨hsub.1, hsub.2.1, fun τ hτ ↦ by simpa only [Pi.sub_apply, sub_self] using hsub.2.2 τ hτ⟩
  have hvec := eq_linearPropagator_of_isConformableLinearSol hα hn hp continuousOn_const hdiff hs ht
  have hinit_diff : (fun k : Fin n ↦ iteratedConformableDeriv α k.val (y₁ - y₂) s) = 0 := by
    ext k
    rw [Pi.zero_apply, iteratedConformableDeriv_sub hy₁.2.1 hy₂.2.1 k.isLt.le hs,
      hinit k.val k.isLt, sub_self]
  have h0 : y₁ t - y₂ t = (0 : Fin n → ℝ) ⟨0, hn⟩ := by
    rw [show y₁ t - y₂ t =
        (fun k : Fin n ↦ iteratedConformableDeriv α k.val (y₁ - y₂) t) ⟨0, hn⟩ from rfl,
      hvec, hinit_diff, map_zero, zero_add]
    simp
  exact sub_eq_zero.mp h0

/-- Uniqueness characterization of `conformableCauchyFunction`: any solution on `[0, ∞)` of
`L y = 0` satisfying `D_α^i y s = 0` for `i < n - 1` and `D_α^(n - 1) y s = 1` agrees with
`t ↦ conformableCauchyFunction α n p t s` on `[0, ∞)`. -/
theorem conformableCauchyFunction_unique {α : ℝ} {n : ℕ} {p : ℕ → ℝ → ℝ} {y : ℝ → ℝ} {s : ℝ}
    (hα : 0 < α) (hn : 0 < n) (hp : ∀ i ∈ Finset.Icc 1 n, ContinuousOn (p i) (Ici 0))
    (hy : IsConformableLinearSol α n p 0 y) (hs : 0 ≤ s)
    (h0 : ∀ i < n - 1, iteratedConformableDeriv α i y s = 0)
    (h1 : iteratedConformableDeriv α (n - 1) y s = 1) :
    EqOn y (fun t ↦ conformableCauchyFunction α n p t s) (Ici 0) := by
  refine isConformableLinearSol_unique hα hn hp hy
    (isConformableLinearSol_conformableCauchyFunction hα hn hp) hs fun i hi ↦ ?_
  rcases Nat.lt_or_ge i (n - 1) with hi_lt | hi_ge
  · rw [h0 i hi_lt, iteratedConformableDeriv_conformableCauchyFunction_self_lt hα hn hp hs hi_lt]
  · have hieq : i = n - 1 := by omega
    subst hieq
    rw [h1, iteratedConformableDeriv_conformableCauchyFunction_self_sub_one hα hn hp hs]

end CauchyFunction

/-! ### Polynomial Helpers and Remark 1.1 -/

section PolynomialHelpers

private lemma iteratedDeriv_sub_const_pow_div_factorial (k m : ℕ) (c u : ℝ) :
    iteratedDeriv k (fun x : ℝ ↦ (x - c) ^ m / (Nat.factorial m : ℝ)) u =
      if k ≤ m then (u - c) ^ (m - k) / (Nat.factorial (m - k) : ℝ) else 0 := by
  induction k generalizing m u with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ']
    cases m with
    | zero =>
      have hd : deriv (fun x : ℝ ↦ (x - c) ^ 0 / (Nat.factorial 0 : ℝ)) = 0 := by
        ext x; simp
      rw [hd, show (0 : ℝ → ℝ) = fun _ ↦ 0 from rfl, iteratedDeriv_const]
      simp
    | succ m =>
      have hd : deriv (fun x : ℝ ↦ (x - c) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) =
          fun x : ℝ ↦ (x - c) ^ m / (Nat.factorial m : ℝ) := by
        ext x
        have hlin : HasDerivAt (fun z : ℝ ↦ z - c) 1 x := by
          simpa using (hasDerivAt_id x).sub_const c
        have hpow : HasDerivAt (fun z : ℝ ↦ (z - c) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ))
            (((m + 1 : ℕ) : ℝ) * (x - c) ^ m * 1 / (Nat.factorial (m + 1) : ℝ)) x :=
          (hlin.pow (m + 1)).div_const _
        rw [hpow.deriv, Nat.factorial_succ]
        push_cast
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        have hfac : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        field_simp [hm1, hfac]
      rw [hd, ih m u]
      have hiff : k ≤ m ↔ k + 1 ≤ m + 1 := Nat.succ_le_succ_iff.symm
      simp only [hiff, Nat.succ_sub_succ_eq_sub]

private lemma contDiff_sub_const_pow_div_factorial (m N : ℕ) (c : ℝ) :
    ContDiff ℝ N (fun x : ℝ ↦ (x - c) ^ m / (Nat.factorial m : ℝ)) :=
  ((contDiff_id.sub contDiff_const).pow m).div_const _

private lemma conformableDiffOrderOn_sub_rpow_div_factorial {α : ℝ} (hα : 0 < α)
    (N m : ℕ) (r : ℝ) :
    ConformableDiffOrderOn α N
      (fun t ↦ ((t ^ α - r ^ α) / α) ^ m / (Nat.factorial m : ℝ)) (Ici 0) := by
  have heq : (fun t : ℝ ↦ ((t ^ α - r ^ α) / α) ^ m / (Nat.factorial m : ℝ)) =
      (fun x : ℝ ↦ (x - conformableTime α r) ^ m / (Nat.factorial m : ℝ)) ∘
        conformableTime α := by
    ext t; simp [conformableTime_def, sub_div]
  rw [heq]
  exact conformableDiffOrderOn_comp_conformableTime hα
    (contDiff_sub_const_pow_div_factorial m N (conformableTime α r)).contDiffOn

private lemma iteratedConformableDeriv_sub_rpow_div_factorial {α : ℝ} (hα : 0 < α)
    (k m : ℕ) (r : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    iteratedConformableDeriv α k
      (fun x ↦ ((x ^ α - r ^ α) / α) ^ m / (Nat.factorial m : ℝ)) t =
      if k ≤ m then ((t ^ α - r ^ α) / α) ^ (m - k) / (Nat.factorial (m - k) : ℝ) else 0 := by
  have heq : (fun x : ℝ ↦ ((x ^ α - r ^ α) / α) ^ m / (Nat.factorial m : ℝ)) =
      (fun x : ℝ ↦ (x - conformableTime α r) ^ m / (Nat.factorial m : ℝ)) ∘
        conformableTime α := by
    ext x; simp [conformableTime_def, sub_div]
  rw [heq, iteratedConformableDeriv_comp_conformableTime hα
    (contDiff_sub_const_pow_div_factorial m k (conformableTime α r)).contDiffOn k le_rfl t ht,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)
      (contDiff_sub_const_pow_div_factorial m k (conformableTime α r)).contDiffAt
      (conformableTime_nonneg hα ht),
    iteratedDeriv_sub_const_pow_div_factorial]
  simp [conformableTime_def, sub_div]

/-- Explicit closed form of the conformable Cauchy function for the vanishing-coefficient
equation `D_α^n y = 0`. -/
theorem conformableCauchyFunction_zero_coeff {α : ℝ} {n : ℕ} {t s : ℝ} (hα : 0 < α)
    (hn : 0 < n) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    conformableCauchyFunction α n (fun _ _ ↦ 0) t s =
      ((t ^ α - s ^ α) / α) ^ (n - 1) / (Nat.factorial (n - 1) : ℝ) := by
  let y : ℝ → ℝ := fun x ↦ ((x ^ α - s ^ α) / α) ^ (n - 1) / (Nat.factorial (n - 1) : ℝ)
  have hy_cont : ContinuousOn y (Ici 0) :=
    (((((continuous_rpow_const hα.le).sub continuous_const).div_const α).pow (n - 1)).div_const
      _).continuousOn
  have hy_ord : ConformableDiffOrderOn α n y (Ici 0) :=
    conformableDiffOrderOn_sub_rpow_div_factorial hα n (n - 1) s
  have hy_eq : ∀ x ∈ Ici 0, conformableLinearOp α n (fun _ _ ↦ 0) y x = 0 := by
    intro x hx
    change conformableLinearOp α n 0 y x = 0
    rw [conformableLinearOp_zero_coeff,
      iteratedConformableDeriv_sub_rpow_div_factorial hα n (n - 1) s hx,
      ite_eq_right (by omega)]
  have huniq := conformableCauchyFunction_unique hα hn (fun _ _ ↦ continuousOn_const)
    ⟨hy_cont, hy_ord, hy_eq⟩ hs
    (fun i hi ↦ by
      rw [iteratedConformableDeriv_sub_rpow_div_factorial hα i (n - 1) s hs,
        ite_eq_left hi.le, sub_self, zero_div, zero_pow (Nat.sub_ne_zero_of_lt hi), zero_div])
    (by
      rw [iteratedConformableDeriv_sub_rpow_div_factorial hα (n - 1) (n - 1) s hs,
        ite_eq_left le_rfl, Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one])
    ht
  exact huniq.symm

end PolynomialHelpers

/-! ### Variation of Constants (Theorem 1.1) -/

section VariationOfConstants

private lemma conformableIntegral_cauchy_mul_eq_integral_linearPropagator {α : ℝ} {n : ℕ}
    {p : ℕ → ℝ → ℝ} {f : ℝ → ℝ} (hα : 0 < α) (hn : 0 < n)
    (hp : ∀ i ∈ Finset.Icc 1 n, ContinuousOn (p i) (Ici 0)) (hf : ContinuousOn f (Ici 0))
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    conformableIntegral α (fun τ ↦ conformableCauchyFunction α n p t τ * f τ) s t =
      (∫ σ in conformableTime α s..conformableTime α t,
        TauCeti.linearPropagator (conformableCompanionOp α n p hn)
          (conformableTime α t) σ
          (Pi.single (⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ : Fin n)
            (f (conformableInvTime α (max σ 0))))) ⟨0, hn⟩ := by
  let M := conformableCompanionOp α n p hn
  have hM := continuous_conformableCompanionOp hα hn hp
  let F : ℝ → Fin n → ℝ := fun σ ↦
    Pi.single (M := fun _ : Fin n ↦ ℝ) ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
      (f (conformableInvTime α (max σ 0)))
  have hF_cont : Continuous F := continuous_forcing_single hn hα hf
  have hP_cont : Continuous (fun σ ↦ TauCeti.linearPropagator M (conformableTime α t) σ) :=
    (TauCeti.continuous_linearPropagator hM).comp (continuous_const.prodMk continuous_id)
  have hint : IntervalIntegrable (fun σ ↦ TauCeti.linearPropagator M (conformableTime α t) σ (F σ))
      volume (conformableTime α s) (conformableTime α t) :=
    (hP_cont.clm_apply hF_cont).intervalIntegrable _ _
  have hproj := (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ)
    ⟨0, hn⟩).intervalIntegral_comp_comm hint
  change _ = (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) ⟨0, hn⟩)
      (∫ σ in conformableTime α s..conformableTime α t,
        TauCeti.linearPropagator M (conformableTime α t) σ (F σ))
  rw [conformableIntegral_eq_integral_comp hα hs ht, ← hproj]
  refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
  have hσ0 : 0 ≤ σ :=
    (le_min (conformableTime_nonneg hα hs) (conformableTime_nonneg hα ht)).trans hσ.1
  have hmax : max σ 0 = σ := max_eq_left hσ0
  have hFσ : F σ = f (conformableInvTime α σ) •
      Pi.single (M := fun _ : Fin n ↦ ℝ) ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ (1 : ℝ) := by
    ext j; simp [F, hmax, Pi.single_apply, smul_eq_mul]
  rw [ContinuousLinearMap.proj_apply, hFσ, map_smul, Pi.smul_apply, smul_eq_mul,
    conformableCauchyFunction_def, dite_eq_left hn, conformableTime_conformableInvTime hα hσ0,
    mul_comm]

/-- **Variation of constants (sufficiency)**: for `α > 0`, `n > 0`, continuous coefficients `p_i`
and forcing `f` on `[0, ∞)`, and `s ≥ 0`, the Duhamel integral
`y t = ∫_s^t conformableCauchyFunction α n p t τ * f τ d_α τ` solves `L y = f` on `[0, ∞)` with
vanishing initial derivatives `D_α^i y s = 0` for all `i < n`. -/
theorem variation_of_constants_solves {α : ℝ} {n : ℕ} {p : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {s : ℝ}
    (hα : 0 < α) (hn : 0 < n) (hp : ∀ i ∈ Finset.Icc 1 n, ContinuousOn (p i) (Ici 0))
    (hf : ContinuousOn f (Ici 0)) (hs : 0 ≤ s) :
    let y : ℝ → ℝ := fun t ↦
      conformableIntegral α (fun τ ↦ conformableCauchyFunction α n p t τ * f τ) s t
    IsConformableLinearSol α n p f y ∧ ∀ i < n, iteratedConformableDeriv α i y s = 0 := by
  intro y
  let M := conformableCompanionOp α n p hn
  have hM := continuous_conformableCompanionOp hα hn hp
  let F : ℝ → Fin n → ℝ := fun σ ↦
    Pi.single (M := fun _ : Fin n ↦ ℝ) ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
      (f (conformableInvTime α (max σ 0)))
  have hF_cont : Continuous F := continuous_forcing_single hn hα hf
  let Z : ℝ → Fin n → ℝ := fun u ↦
    ∫ σ in conformableTime α s..u, TauCeti.linearPropagator M u σ (F σ)
  have hZ_deriv : ∀ u, HasDerivAt Z (M u (Z u) + F u) u := by
    intro u
    have hd := TauCeti.hasDerivAt_linearPropagator_apply_add_integral hM hF_cont
      (conformableTime α s) (0 : Fin n → ℝ) u
    simpa only [map_zero, zero_add, Z] using hd
  have hy_eq : EqOn y (fun t ↦ Z (conformableTime α t) ⟨0, hn⟩) (Ici 0) := fun t ht ↦
    conformableIntegral_cauchy_mul_eq_integral_linearPropagator hα hn hp hf hs ht
  obtain ⟨hsol, hderiv⟩ := isConformableLinearSol_of_companion_hasDerivAt hα hn hp hf hZ_deriv hy_eq
  refine ⟨hsol, fun i hi ↦ ?_⟩
  rw [hderiv i hi s hs]
  simp [Z]

/-- **Variation of constants (necessity)**: any solution `y` on `[0, ∞)` of `L y = f` satisfying
`D_α^i y s = 0` for all `i < n` agrees with `t ↦ ∫_s^t conformableCauchyFunction α n p t τ *
f τ d_α τ` on `[0, ∞)`. -/
theorem eq_variation_of_constants_of_isConformableLinearSol {α : ℝ} {n : ℕ} {p : ℕ → ℝ → ℝ}
    {f y : ℝ → ℝ} {s : ℝ} (hα : 0 < α) (hn : 0 < n)
    (hp : ∀ i ∈ Finset.Icc 1 n, ContinuousOn (p i) (Ici 0)) (hf : ContinuousOn f (Ici 0))
    (hs : 0 ≤ s) (hy : IsConformableLinearSol α n p f y)
    (hy0 : ∀ i < n, iteratedConformableDeriv α i y s = 0) :
    ∀ t ∈ Ici 0, y t =
      conformableIntegral α (fun τ ↦ conformableCauchyFunction α n p t τ * f τ) s t := by
  intro t ht
  have hvec := eq_linearPropagator_of_isConformableLinearSol hα hn hp hf hy hs ht
  have hinit : (fun k : Fin n ↦ iteratedConformableDeriv α k.val y s) = 0 := by
    ext k; exact hy0 k.val k.isLt
  rw [hinit, map_zero, zero_add] at hvec
  have h0 := congrFun hvec ⟨0, hn⟩
  rw [iteratedConformableDeriv_zero] at h0
  rw [h0, ← conformableIntegral_cauchy_mul_eq_integral_linearPropagator hα hn hp hf hs ht]

/-- **Variation of constants formula**: for `α > 0`, `n > 0`, continuous `p_i` and `f` on
`[0, ∞)`, and `s ≥ 0`, a function `y` solves `L y = f` with `D_α^i y s = 0` (`i < n`) if and
only if it agrees on `[0, ∞)` with `t ↦ ∫_s^t conformableCauchyFunction α n p t τ * f τ d_α τ`. -/
theorem variation_of_constants {α : ℝ} {n : ℕ} {p : ℕ → ℝ → ℝ} {f y : ℝ → ℝ} {s : ℝ}
    (hα : 0 < α) (hn : 0 < n) (hp : ∀ i ∈ Finset.Icc 1 n, ContinuousOn (p i) (Ici 0))
    (hf : ContinuousOn f (Ici 0)) (hs : 0 ≤ s) :
    (IsConformableLinearSol α n p f y ∧ ∀ i < n, iteratedConformableDeriv α i y s = 0) ↔
      ∀ t ∈ Ici 0, y t =
        conformableIntegral α (fun τ ↦ conformableCauchyFunction α n p t τ * f τ) s t := by
  refine ⟨fun ⟨hy, hy0⟩ ↦ eq_variation_of_constants_of_isConformableLinearSol hα hn hp hf hs hy hy0,
    fun h ↦ ?_⟩
  obtain ⟨hsol, hinit⟩ := variation_of_constants_solves hα hn hp hf hs
  refine ⟨hsol.congr (fun t ht ↦ (h t ht).symm), fun i hi ↦ ?_⟩
  rw [iteratedConformableDeriv_congr (fun t ht ↦ h t ht) hs, hinit i hi]

end VariationOfConstants

/-! ### Taylor Formula and Binomial Sum Identity (Theorem 1.2 & Corollary 1.3) -/

section TaylorFormula

private lemma hasConformableDerivAt_of_conformableDiffOrderOn_Icc {α a b : ℝ} {m n : ℕ}
    {f : ℝ → ℝ} (ha : 0 ≤ a) (hab : a < b) (hf : ConformableDiffOrderOn α n f (Icc a b))
    (hm : m < n) {τ : ℝ} (hτ : τ ∈ Ioo a b) :
    HasConformableDerivAt α (iteratedConformableDerivWithin α m f (Icc a b))
      (iteratedConformableDerivWithin α (m + 1) f (Icc a b) τ) τ := by
  have hτ_pos : 0 < τ := ha.trans_lt hτ.1
  have hτ_mem : τ ∈ Icc a b := Ioo_subset_Icc_self hτ
  obtain ⟨d, hd⟩ := hf m hm τ hτ_mem
  rw [iteratedConformableDerivWithin_succ_left,
    hd.conformableDerivWithin_of_pos hτ_pos (uniqueDiffOn_Icc hab τ hτ_mem)]
  exact (hasConformableDerivAt_iff_hasDerivAt hτ_pos).mpr
    ((hd.hasDerivWithinAt hτ_pos).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2))

private lemma hasConformableDerivAt_neg_sub_rpow_pow_div {α t : ℝ} (m : ℕ) (hα : 0 < α)
    {τ : ℝ} (hτ : 0 < τ) :
    HasConformableDerivAt α (fun x ↦ -(((t ^ α - x ^ α) / α) ^ (m + 1) / (m + 1 : ℝ)))
      (((t ^ α - τ ^ α) / α) ^ m) τ := by
  have hbase : HasConformableDerivAt α
      (fun x ↦ conformableTime α t - conformableTime α x) (-1) τ := by
    have hsub := (hasConformableDerivAt_const hτ.le (conformableTime α t)).sub
      (hasConformableDerivAt_conformableTime hα hτ.le)
    rw [zero_sub] at hsub
    exact hsub
  have hpow := (hbase.pow hτ (m + 1)).const_mul (-(1 / ((m : ℝ) + 1)))
  have heq : EqOn (fun x ↦ -(1 / ((m : ℝ) + 1)) * (conformableTime α t - conformableTime α x) ^
        (m + 1))
      (fun x ↦ -(((t ^ α - x ^ α) / α) ^ (m + 1) / (m + 1 : ℝ))) (Ici 0) := fun x _ ↦ by
    simp only [conformableTime_def, ← sub_div]; ring
  convert hpow.congr heq using 1
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  simp only [Nat.add_sub_cancel, conformableTime_def, ← sub_div]
  push_cast
  field_simp [hm1]

private lemma mem_Ioo_of_mem_Ioo_min_max {a b s t τ : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hτ : τ ∈ Ioo (min s t) (max s t)) : τ ∈ Ioo a b :=
  ⟨(le_min hs.1 ht.1).trans_lt hτ.1, hτ.2.trans_le (max_le hs.2 ht.2)⟩

/-- **Conformable Taylor formula on `[a, b]`**: for `α > 0`, `0 ≤ a < b`, `s, t ∈ [a, b]`,
`f` of conformable differentiability order `n + 1` on `[a, b]` (right-continuous at `0` if
`a = 0`) with `α`-fractionally integrable `(n + 1)`-th derivative between `s` and `t`. -/
theorem conformable_taylor_formula_Icc {α a b s t : ℝ} {n : ℕ} {f : ℝ → ℝ} (hα : 0 < α)
    (ha : 0 ≤ a) (hab : a < b) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hf : ConformableDiffOrderOn α (n + 1) f (Icc a b))
    (hf0 : a = 0 → ContinuousWithinAt f (Icc a b) 0)
    (hf_int :
      AlphaFractionalIntegrable α (iteratedConformableDerivWithin α (n + 1) f (Icc a b)) s t) :
    f t = ∑ k ∈ Finset.range (n + 1),
        (iteratedConformableDerivWithin α k f (Icc a b) s / (Nat.factorial k : ℝ)) *
          ((t ^ α - s ^ α) / α) ^ k +
      (1 / (Nat.factorial n : ℝ)) * conformableIntegral α
        (fun τ ↦ ((t ^ α - τ ^ α) / α) ^ n *
          iteratedConformableDerivWithin α (n + 1) f (Icc a b) τ) s t := by
  induction n with
  | zero =>
    have hf_cont : ContinuousOn f (Icc a b) :=
      hf.continuousOn_Icc ha hab Nat.zero_lt_one fun h0 _ ↦ hf0 (le_antisymm h0.1 ha)
    have hftc := conformableIntegral_eq_sub_of_hasConformableDerivAt hα (ha.trans hs.1)
      (ha.trans ht.1) (hf_cont.mono (uIcc_subset_Icc hs ht))
      (fun τ hτ ↦ hasConformableDerivAt_of_conformableDiffOrderOn_Icc ha hab hf Nat.zero_lt_one
        (mem_Ioo_of_mem_Ioo_min_max hs ht hτ)) hf_int
    simp only [Finset.sum_range_one, iteratedConformableDerivWithin_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_zero, mul_one, one_mul, zero_add]
    linarith [hftc]
  | succ n ih =>
    have h_cont_n1 : ContinuousOn (iteratedConformableDerivWithin α (n + 1) f (Icc a b))
        (Icc a b) :=
      hf.continuousOn_Icc ha hab (Nat.lt_succ_self (n + 1)) fun _ h0 ↦ by omega
    have h_int_n1 : AlphaFractionalIntegrable α
        (iteratedConformableDerivWithin α (n + 1) f (Icc a b)) s t :=
      ContinuousOn.alphaFractionalIntegrable hα (h_cont_n1.mono (uIcc_subset_Icc hs ht))
    have h_ih := ih (hf.of_le (Nat.le_succ (n + 1))) h_int_n1
    let u : ℝ → ℝ := fun τ ↦ -(((t ^ α - τ ^ α) / α) ^ (n + 1) / (n + 1 : ℝ))
    have hu_cont : Continuous u :=
      (((((continuous_const.sub (continuous_rpow_const hα.le)).div_const α).pow
        (n + 1)).div_const _).neg)
    have hu'_cont : Continuous (fun τ ↦ ((t ^ α - τ ^ α) / α) ^ n) :=
      (((continuous_const.sub (continuous_rpow_const hα.le)).div_const α).pow n)
    have hibp := conformableIntegral_mul_eq_sub_of_hasConformableDerivAt hα (ha.trans hs.1)
      (ha.trans ht.1) hu_cont.continuousOn (h_cont_n1.mono (uIcc_subset_Icc hs ht))
      (fun τ hτ ↦ hasConformableDerivAt_neg_sub_rpow_pow_div n hα
        ((ha.trans (le_min hs.1 ht.1)).trans_lt hτ.1))
      (fun τ hτ ↦ hasConformableDerivAt_of_conformableDiffOrderOn_Icc ha hab hf
        (Nat.lt_succ_self (n + 1)) (mem_Ioo_of_mem_Ioo_min_max hs ht hτ))
      (ContinuousOn.alphaFractionalIntegrable hα hu'_cont.continuousOn) hf_int
    have hut : u t = 0 := by simp [u]
    have h_neg_int : conformableIntegral α (fun τ ↦ u τ *
          iteratedConformableDerivWithin α (n + 1 + 1) f (Icc a b) τ) s t =
        -(1 / (n + 1 : ℝ)) * conformableIntegral α (fun τ ↦ ((t ^ α - τ ^ α) / α) ^ (n + 1) *
          iteratedConformableDerivWithin α (n + 1 + 1) f (Icc a b) τ) s t := by
      have heq : (fun τ ↦ u τ * iteratedConformableDerivWithin α (n + 1 + 1) f (Icc a b) τ) =
          fun τ ↦ -(1 / (n + 1 : ℝ)) * (((t ^ α - τ ^ α) / α) ^ (n + 1) *
            iteratedConformableDerivWithin α (n + 1 + 1) f (Icc a b) τ) := by
        ext τ; simp only [u]; ring
      rw [heq, conformableIntegral_const_mul]
    rw [hut, zero_mul, zero_sub, h_neg_int] at hibp
    have hrem : conformableIntegral α (fun τ ↦ ((t ^ α - τ ^ α) / α) ^ n *
          iteratedConformableDerivWithin α (n + 1) f (Icc a b) τ) s t =
        (iteratedConformableDerivWithin α (n + 1) f (Icc a b) s / (n + 1 : ℝ)) *
          ((t ^ α - s ^ α) / α) ^ (n + 1) +
        (1 / (n + 1 : ℝ)) * conformableIntegral α (fun τ ↦ ((t ^ α - τ ^ α) / α) ^ (n + 1) *
          iteratedConformableDerivWithin α (n + 1 + 1) f (Icc a b) τ) s t := by
      dsimp only [u] at hibp
      have hhibp :
          conformableIntegral α (fun τ ↦ ((t ^ α - τ ^ α) / α) ^ n *
              iteratedConformableDerivWithin α (n + 1) f (Icc a b) τ) s t =
            -(-(((t ^ α - s ^ α) / α) ^ (n + 1) / (n + 1 : ℝ)) *
              iteratedConformableDerivWithin α (n + 1) f (Icc a b) s) -
            -(1 / (n + 1 : ℝ)) * conformableIntegral α (fun τ ↦ ((t ^ α - τ ^ α) / α) ^ (n + 1) *
              iteratedConformableDerivWithin α (n + 1 + 1) f (Icc a b) τ) s t := by
        linarith [hibp]
      rw [hhibp]
      ring
    rw [h_ih, hrem]
    conv_rhs => rw [Finset.sum_range_succ]
    have hfac : (Nat.factorial (n + 1) : ℝ) = (Nat.factorial n : ℝ) * (n + 1 : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hne_fac : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hne_n1 : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [hfac]
    field_simp [hne_fac, hne_n1]
    ring

/-- **Conformable Taylor formula on `[0, ∞)`**: for `α > 0`, `n : ℕ`, `s, t ≥ 0`, `f` of
conformable differentiability order `n + 1` on `[0, ∞)` with `ContinuousWithinAt f (Ici 0) 0` and
`AlphaFractionalIntegrable α (iteratedConformableDeriv α (n + 1) f) s t`. -/
theorem conformable_taylor_formula {α s t : ℝ} {n : ℕ} {f : ℝ → ℝ} (hα : 0 < α)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hf : ConformableDiffOrderOn α (n + 1) f (Ici 0))
    (hf0 : ContinuousWithinAt f (Ici 0) 0)
    (hf_int : AlphaFractionalIntegrable α (iteratedConformableDeriv α (n + 1) f) s t) :
    f t = ∑ k ∈ Finset.range (n + 1),
        (iteratedConformableDeriv α k f s / (Nat.factorial k : ℝ)) *
          ((t ^ α - s ^ α) / α) ^ k +
      (1 / (Nat.factorial n : ℝ)) * conformableIntegral α
        (fun τ ↦ ((t ^ α - τ ^ α) / α) ^ n * iteratedConformableDeriv α (n + 1) f τ) s t := by
  let b : ℝ := max s t + 1
  have hb : 0 < b := by linarith [le_trans hs (le_max_left s t)]
  have hs_mem : s ∈ Icc 0 b := ⟨hs, by linarith [le_max_left s t]⟩
  have ht_mem : t ∈ Icc 0 b := ⟨ht, by linarith [le_max_right s t]⟩
  have hf_icc : ConformableDiffOrderOn α (n + 1) f (Icc 0 b) := hf.mono_Icc_Ici le_rfl hb
  have heq_Icc : ∀ k ≤ n + 1, EqOn (iteratedConformableDerivWithin α k f (Icc 0 b))
      (iteratedConformableDeriv α k f) (Icc 0 b) :=
    fun k hk ↦ iteratedConformableDerivWithin_Icc_eqOn_Icc le_rfl hb hf hk
  have hf_int_icc : AlphaFractionalIntegrable α
      (iteratedConformableDerivWithin α (n + 1) f (Icc 0 b)) s t := by
    rw [alphaFractionalIntegrable_iff] at hf_int ⊢
    refine (intervalIntegrable_congr fun τ hτ ↦ ?_).mpr hf_int
    rw [heq_Icc (n + 1) le_rfl (uIcc_subset_Icc hs_mem ht_mem (uIoc_subset_uIcc hτ))]
  have htay := conformable_taylor_formula_Icc hα le_rfl hb hs_mem ht_mem hf_icc
    (fun _ ↦ hf0.mono (fun _ hx ↦ hx.1)) hf_int_icc
  have hsum_eq : ∑ k ∈ Finset.range (n + 1),
        (iteratedConformableDerivWithin α k f (Icc 0 b) s / (Nat.factorial k : ℝ)) *
          ((t ^ α - s ^ α) / α) ^ k =
      ∑ k ∈ Finset.range (n + 1),
        (iteratedConformableDeriv α k f s / (Nat.factorial k : ℝ)) *
          ((t ^ α - s ^ α) / α) ^ k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [heq_Icc k ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans (Nat.le_succ n)) hs_mem]
  have hint_eq : conformableIntegral α (fun τ ↦ ((t ^ α - τ ^ α) / α) ^ n *
        iteratedConformableDerivWithin α (n + 1) f (Icc 0 b) τ) s t =
      conformableIntegral α (fun τ ↦ ((t ^ α - τ ^ α) / α) ^ n *
        iteratedConformableDeriv α (n + 1) f τ) s t := by
    refine conformableIntegral_congr fun τ hτ ↦ ?_
    rw [heq_Icc (n + 1) le_rfl (uIcc_subset_Icc hs_mem ht_mem hτ)]
  rwa [hsum_eq, hint_eq] at htay

/-- **Conformable Taylor formula on `[0, ∞)`** via variation of constants when
`iteratedConformableDeriv α (n + 1) f` is continuous on `[0, ∞)`. -/
theorem conformable_taylor_formula_of_continuous {α s t : ℝ} {n : ℕ} {f : ℝ → ℝ} (hα : 0 < α)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hf : ConformableDiffOrderOn α (n + 1) f (Ici 0))
    (hf0 : ContinuousWithinAt f (Ici 0) 0)
    (hf_cont : ContinuousOn (iteratedConformableDeriv α (n + 1) f) (Ici 0)) :
    f t = ∑ k ∈ Finset.range (n + 1),
        (iteratedConformableDeriv α k f s / (Nat.factorial k : ℝ)) *
          ((t ^ α - s ^ α) / α) ^ k +
      (1 / (Nat.factorial n : ℝ)) * conformableIntegral α
        (fun τ ↦ ((t ^ α - τ ^ α) / α) ^ n * iteratedConformableDeriv α (n + 1) f τ) s t := by
  let term : ℕ → ℝ → ℝ := fun k x ↦
    iteratedConformableDeriv α k f s * (((x ^ α - s ^ α) / α) ^ k / (Nat.factorial k : ℝ))
  let w : ℝ → ℝ := fun x ↦ ∑ k ∈ Finset.range (n + 1), term k x
  have hterm_cont : ∀ k, ContinuousOn (term k) (Ici 0) := fun k ↦
    continuousOn_const.mul (((((continuous_rpow_const hα.le).sub continuous_const).div_const α).pow
      k).div_const _).continuousOn
  have hterm_ord : ∀ k, ConformableDiffOrderOn α (n + 1) (term k) (Ici 0) := fun k ↦
    (conformableDiffOrderOn_sub_rpow_div_factorial hα (n + 1) k s).const_mul Subset.rfl
      (uniqueDiffOn_Ici 0) (iteratedConformableDeriv α k f s)
  have hw_cont : ContinuousOn w (Ici 0) := continuousOn_finsetSum _ fun k _ ↦ hterm_cont k
  have hw_ord : ConformableDiffOrderOn α (n + 1) w (Ici 0) :=
    ConformableDiffOrderOn.sum Subset.rfl (uniqueDiffOn_Ici 0) fun k _ ↦ hterm_ord k
  have hw_deriv : ∀ m ≤ n + 1, ∀ x ≥ 0, iteratedConformableDeriv α m w x =
      ∑ k ∈ Finset.range (n + 1), iteratedConformableDeriv α k f s *
        (if m ≤ k then ((x ^ α - s ^ α) / α) ^ (k - m) / (Nat.factorial (k - m) : ℝ) else 0) := by
    intro m hm x hx
    rw [iteratedConformableDeriv_sum (fun k _ ↦ hterm_ord k) hm hx]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [iteratedConformableDeriv_const_mul (iteratedConformableDeriv α k f s)
      (conformableDiffOrderOn_sub_rpow_div_factorial hα (n + 1) k s) hm hx,
      iteratedConformableDeriv_sub_rpow_div_factorial hα m k s hx]
  have hw_top : ∀ x ≥ 0, iteratedConformableDeriv α (n + 1) w x = 0 := fun x hx ↦ by
    rw [hw_deriv (n + 1) le_rfl x hx]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [ite_eq_right (not_le.mpr (Finset.mem_range.mp hk)), mul_zero]
  have hw_init : ∀ m < n + 1, iteratedConformableDeriv α m w s =
      iteratedConformableDeriv α m f s := fun m hm ↦ by
    rw [hw_deriv m hm.le s hs, Finset.sum_eq_single m]
    · simp
    · intro k _ hkm
      split_ifs with hmk
      · have hpos : 0 < k - m := Nat.sub_pos_of_lt (lt_of_le_of_ne hmk (Ne.symm hkm))
        simp [sub_self, zero_pow hpos.ne']
      · simp
    · intro hm_not
      exact absurd (Finset.mem_range.mpr hm) hm_not
  have hf_cont0 : ContinuousOn f (Ici 0) :=
    hf.continuousOn_Ici (Nat.zero_lt_succ n) fun _ ↦ hf0
  have hdiff_sol : IsConformableLinearSol α (n + 1) 0
      (iteratedConformableDeriv α (n + 1) f) (f - w) := by
    refine ⟨hf_cont0.sub hw_cont, hf.sub Subset.rfl (uniqueDiffOn_Ici 0) hw_ord, fun x hx ↦ ?_⟩
    rw [conformableLinearOp_zero_coeff, iteratedConformableDeriv_sub hf hw_ord le_rfl hx,
      hw_top x hx, sub_zero]
  have hdiff_init : ∀ i < n + 1, iteratedConformableDeriv α i (f - w) s = 0 := fun i hi ↦ by
    rw [iteratedConformableDeriv_sub hf hw_ord hi.le hs, hw_init i hi, sub_self]
  have hvoc := eq_variation_of_constants_of_isConformableLinearSol hα (Nat.zero_lt_succ n)
    (fun _ _ ↦ continuousOn_const) hf_cont hs hdiff_sol hdiff_init t ht
  have hcf : ∀ τ ≥ 0, conformableCauchyFunction α (n + 1) 0 t τ =
      ((t ^ α - τ ^ α) / α) ^ n / (Nat.factorial n : ℝ) := fun τ hτ ↦ by
    simpa only [Nat.succ_sub_one, Pi.zero_def] using
      conformableCauchyFunction_zero_coeff hα (Nat.zero_lt_succ n) ht hτ
  have hint_eq : conformableIntegral α (fun τ ↦
        conformableCauchyFunction α (n + 1) 0 t τ * iteratedConformableDeriv α (n + 1) f τ) s t =
      (1 / (Nat.factorial n : ℝ)) * conformableIntegral α
        (fun τ ↦ ((t ^ α - τ ^ α) / α) ^ n * iteratedConformableDeriv α (n + 1) f τ) s t := by
    have hcongr : conformableIntegral α (fun τ ↦
          conformableCauchyFunction α (n + 1) 0 t τ * iteratedConformableDeriv α (n + 1) f τ) s t =
        conformableIntegral α (fun τ ↦ (1 / (Nat.factorial n : ℝ)) *
          (((t ^ α - τ ^ α) / α) ^ n * iteratedConformableDeriv α (n + 1) f τ)) s t := by
      refine conformableIntegral_congr fun τ hτ ↦ ?_
      rw [hcf τ ((le_min hs ht).trans hτ.1)]
      ring
    rw [hcongr, conformableIntegral_const_mul]
  change f t - w t = conformableIntegral α (fun τ ↦
      conformableCauchyFunction α (n + 1) 0 t τ * iteratedConformableDeriv α (n + 1) f τ) s t
    at hvoc
  rw [hint_eq] at hvoc
  have hw_eq : w t = ∑ k ∈ Finset.range (n + 1),
      (iteratedConformableDeriv α k f s / (Nat.factorial k : ℝ)) * ((t ^ α - s ^ α) / α) ^ k :=
    Finset.sum_congr rfl fun k _ ↦ by simp only [term]; ring
  linarith [hvoc, hw_eq]

/-- **Binomial sum identity** for `α > 0`, `s, t ≥ 0`, `r : ℝ`, and `n : ℕ`, obtained by applying
the conformable Taylor formula to `f(x) = ((x ^ α - r ^ α) / α) ^ n / n!`. -/
theorem conformable_taylor_binomial {α s r t : ℝ} (hα : 0 < α) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (n : ℕ) :
    ((t ^ α - r ^ α) / α) ^ n / (Nat.factorial n : ℝ) =
      ∑ k ∈ Finset.range (n + 1),
        (((t ^ α - s ^ α) / α) ^ k / (Nat.factorial k : ℝ)) *
          (((s ^ α - r ^ α) / α) ^ (n - k) / (Nat.factorial (n - k) : ℝ)) := by
  let f : ℝ → ℝ := fun x ↦ ((x ^ α - r ^ α) / α) ^ n / (Nat.factorial n : ℝ)
  have hf_cont : Continuous f :=
    ((((continuous_rpow_const hα.le).sub continuous_const).div_const α).pow n).div_const _
  have hf_top : ∀ τ ≥ 0, iteratedConformableDeriv α (n + 1) f τ = 0 := fun τ hτ ↦ by
    rw [iteratedConformableDeriv_sub_rpow_div_factorial hα (n + 1) n r hτ,
      ite_eq_right (by omega)]
  have hf_int : AlphaFractionalIntegrable α (iteratedConformableDeriv α (n + 1) f) s t := by
    have heq : EqOn (fun τ ↦ iteratedConformableDeriv α (n + 1) f τ * τ ^ (α - 1))
        (fun _ ↦ (0 : ℝ)) [[s, t]] := fun τ hτ ↦ by
      dsimp only
      rw [hf_top τ ((le_min hs ht).trans hτ.1), zero_mul]
    rw [alphaFractionalIntegrable_iff, intervalIntegrable_congr (heq.mono uIoc_subset_uIcc)]
    exact intervalIntegrable_const
  have htay := conformable_taylor_formula hα hs ht
    (conformableDiffOrderOn_sub_rpow_div_factorial hα (n + 1) n r)
    hf_cont.continuousAt.continuousWithinAt hf_int
  have hint_zero : conformableIntegral α (fun τ ↦ ((t ^ α - τ ^ α) / α) ^ n *
        iteratedConformableDeriv α (n + 1) f τ) s t = 0 := by
    calc conformableIntegral α (fun τ ↦ ((t ^ α - τ ^ α) / α) ^ n *
          iteratedConformableDeriv α (n + 1) f τ) s t
        = conformableIntegral α 0 s t := conformableIntegral_congr fun τ hτ ↦ by
          have hτ0 : 0 ≤ τ := (le_min hs ht).trans hτ.1
          rw [hf_top τ hτ0, mul_zero, Pi.zero_apply]
      _ = 0 := conformableIntegral_zero α s t
  rw [hint_zero, mul_zero, add_zero] at htay
  refine htay.trans (Finset.sum_congr rfl fun k hk ↦ ?_)
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [iteratedConformableDeriv_sub_rpow_div_factorial hα k n r hs, ite_eq_left hk_le]
  ring

end TaylorFormula

/-! ### Intended-Domain Witnesses -/

section Witnesses

/-- Intended-domain witness (`α = 1 / 2`, `n = 1`): `y(t) = exp(t ^ (1 / 2) / (1 / 2))` solves
the inhomogeneous first-order equation `D_(1/2) y + y = 2 * y` on `[0, ∞)`. -/
theorem isConformableLinearSol_exp_witness_one :
    IsConformableLinearSol (1 / 2) 1 (fun _ _ ↦ 1)
      (fun t ↦ 2 * Real.exp (conformableTime (1 / 2) t))
      (fun t ↦ Real.exp (conformableTime (1 / 2) t)) := by
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  refine ⟨(Real.continuous_exp.comp (continuous_conformableTime hα.le)).continuousOn,
    conformableDiffOrderOn_exp_conformableTime hα 1, fun t ht ↦ ?_⟩
  simp only [conformableLinearOp_apply, Finset.Icc_self, Finset.sum_singleton, tsub_self,
    iteratedConformableDeriv_one, iteratedConformableDeriv_zero, one_mul]
  rw [show conformableDeriv (1 / 2) (fun s ↦ Real.exp (conformableTime (1 / 2) s)) t =
      iteratedConformableDeriv (1 / 2) 1 (fun s ↦ Real.exp (conformableTime (1 / 2) s)) t from rfl,
    iteratedConformableDeriv_exp_conformableTime hα 1 ht]
  ring

/-- Intended-domain witness (`α = 1 / 2`, `n = 1`): `y(t) = exp(t ^ (1 / 2) / (1 / 2))` solves
the homogeneous first-order equation `D_(1/2) y - y = 0` on `[0, ∞)`. -/
theorem isConformableLinearSol_exp_witness_one_hom :
    IsConformableLinearSol (1 / 2) 1 (fun _ _ ↦ -1) 0
      (fun t ↦ Real.exp (conformableTime (1 / 2) t)) := by
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  refine ⟨(Real.continuous_exp.comp (continuous_conformableTime hα.le)).continuousOn,
    conformableDiffOrderOn_exp_conformableTime hα 1, fun t ht ↦ ?_⟩
  simp only [conformableLinearOp_apply, Finset.Icc_self, Finset.sum_singleton, tsub_self,
    iteratedConformableDeriv_one, iteratedConformableDeriv_zero, neg_mul, one_mul, Pi.zero_apply]
  rw [show conformableDeriv (1 / 2) (fun s ↦ Real.exp (conformableTime (1 / 2) s)) t =
      iteratedConformableDeriv (1 / 2) 1 (fun s ↦ Real.exp (conformableTime (1 / 2) s)) t from rfl,
    iteratedConformableDeriv_exp_conformableTime hα 1 ht]
  ring

/-- Intended-domain witness (`α = 1 / 2`, `n = 2`): `y(t) = exp(t ^ (1 / 2) / (1 / 2))` solves
the homogeneous second-order equation `D_(1/2)^2 y - y = 0` on `[0, ∞)`. -/
theorem isConformableLinearSol_exp_witness_two :
    IsConformableLinearSol (1 / 2) 2 (fun i _ ↦ if i = 2 then -1 else 0) 0
      (fun t ↦ Real.exp (conformableTime (1 / 2) t)) := by
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  refine ⟨(Real.continuous_exp.comp (continuous_conformableTime hα.le)).continuousOn,
    conformableDiffOrderOn_exp_conformableTime hα 2, fun t ht ↦ ?_⟩
  rw [conformableLinearOp_apply, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 2),
    Finset.Icc_self, Finset.sum_singleton]
  simp only [Nat.reduceSub, OfNat.one_ne_ofNat, ↓reduceIte, zero_mul, tsub_self,
    iteratedConformableDeriv_zero, neg_mul, one_mul, zero_add, Pi.zero_apply]
  rw [iteratedConformableDeriv_exp_conformableTime hα 2 ht]
  ring

/-- Variation-of-constants witness (`α = 1 / 2`, `n = 1`): `y(t) = exp(φ_(1/2)(t)) - 1` satisfies
`D_(1/2) y - y = 1` with `y(0) = 0`, matching its Duhamel integral representation on `[0, ∞)`. -/
theorem variation_of_constants_exp_witness_one :
    ∀ t ∈ Ici (0 : ℝ), Real.exp (conformableTime (1 / 2) t) - 1 =
      conformableIntegral (1 / 2)
        (fun τ ↦ conformableCauchyFunction (1 / 2) 1 (fun _ _ ↦ -1) t τ * 1) 0 t := by
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  let g : ℝ → ℝ := fun u ↦ Real.exp u - 1
  have hg : ContDiff ℝ 1 g := contDiff_exp.sub contDiff_const
  let y : ℝ → ℝ := g ∘ conformableTime (1 / 2)
  have hy_cont : ContinuousOn y (Ici 0) :=
    (hg.continuous.comp (continuous_conformableTime hα.le)).continuousOn
  have hy_ord : ConformableDiffOrderOn (1 / 2) 1 y (Ici 0) :=
    conformableDiffOrderOn_comp_conformableTime hα hg.contDiffOn
  have hy_sol : IsConformableLinearSol (1 / 2) 1 (fun _ _ ↦ -1) (fun _ ↦ 1) y := by
    refine ⟨hy_cont, hy_ord, fun t ht ↦ ?_⟩
    have hd1 : iteratedConformableDeriv (1 / 2) 1 y t = Real.exp (conformableTime (1 / 2) t) := by
      have hcomp := iteratedConformableDeriv_comp_conformableTime (n := 1) hα
        hg.contDiffOn 1 le_rfl t ht
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) hg.contDiffAt
        (conformableTime_nonneg hα ht), iteratedDeriv_one,
        show deriv g = Real.exp from by
          ext u; exact ((Real.hasDerivAt_exp u).sub_const 1).deriv] at hcomp
      exact hcomp
    simp only [conformableLinearOp_apply, Finset.Icc_self, Finset.sum_singleton, tsub_self,
      iteratedConformableDeriv_zero, neg_mul, one_mul, hd1, y, g, Function.comp_apply]
    ring
  have hy0 : ∀ i < 1, iteratedConformableDeriv (1 / 2) i y 0 = 0 := fun i hi ↦ by
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    simp [y, g]
  exact (variation_of_constants hα Nat.zero_lt_one (fun _ _ ↦ continuousOn_const)
    continuousOn_const le_rfl).mp ⟨hy_sol, hy0⟩

/-- Variation-of-constants witness (`α = 1 / 2`, `n = 2`):
`y(t) = exp(φ_(1/2)(t)) - 1 - φ_(1/2)(t)` satisfies `D_(1/2)^2 y - y = 1 + φ_(1/2)(t)` with
`y(0) = D_(1/2) y(0) = 0`, matching its Duhamel integral representation on `[0, ∞)`. -/
theorem variation_of_constants_exp_witness_two :
    ∀ t ∈ Ici (0 : ℝ), Real.exp (conformableTime (1 / 2) t) - 1 - conformableTime (1 / 2) t =
      conformableIntegral (1 / 2) (fun τ ↦
        conformableCauchyFunction (1 / 2) 2 (fun i _ ↦ if i = 2 then -1 else 0) t τ *
          (1 + conformableTime (1 / 2) τ)) 0 t := by
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  let g : ℝ → ℝ := fun u ↦ Real.exp u - 1 - u
  have hg : ContDiff ℝ 2 g := (contDiff_exp.sub contDiff_const).sub contDiff_id
  let y : ℝ → ℝ := g ∘ conformableTime (1 / 2)
  have hy_cont : ContinuousOn y (Ici 0) :=
    (hg.continuous.comp (continuous_conformableTime hα.le)).continuousOn
  have hy_ord : ConformableDiffOrderOn (1 / 2) 2 y (Ici 0) :=
    conformableDiffOrderOn_comp_conformableTime hα hg.contDiffOn
  have hy_deriv : ∀ k ≤ 2, ∀ t ≥ 0,
      iteratedConformableDeriv (1 / 2) k y t = iteratedDeriv k g (conformableTime (1 / 2) t) := by
    intro k hk t ht
    rw [iteratedConformableDeriv_comp_conformableTime hα hg.contDiffOn k hk t ht,
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) (hg.contDiffAt.of_le
        (by exact_mod_cast hk)) (conformableTime_nonneg hα ht)]
  have hg1 : deriv g = fun u ↦ Real.exp u - 1 := by
    ext u
    exact (((Real.hasDerivAt_exp u).sub_const 1).sub (hasDerivAt_id u)).deriv
  have hg2 : iteratedDeriv 2 g = Real.exp := by
    ext u
    rw [iteratedDeriv_succ, iteratedDeriv_one, hg1]
    exact ((Real.hasDerivAt_exp u).sub_const 1).deriv
  have hy_sol : IsConformableLinearSol (1 / 2) 2 (fun i _ ↦ if i = 2 then -1 else 0)
      (fun t ↦ 1 + conformableTime (1 / 2) t) y := by
    refine ⟨hy_cont, hy_ord, fun t ht ↦ ?_⟩
    rw [conformableLinearOp_apply, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 2),
      Finset.Icc_self, Finset.sum_singleton]
    simp only [Nat.reduceSub, OfNat.one_ne_ofNat, ↓reduceIte, zero_mul, tsub_self,
      iteratedConformableDeriv_zero, neg_mul, one_mul, zero_add]
    rw [hy_deriv 2 le_rfl t ht, hg2]
    simp only [y, g, Function.comp_apply]
    ring
  have hy0 : ∀ i < 2, iteratedConformableDeriv (1 / 2) i y 0 = 0 := fun i hi ↦ by
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | hi0
    · rw [hy_deriv 1 (by norm_num) 0 le_rfl, iteratedDeriv_one, hg1]
      dsimp only
      rw [conformableTime_zero hα.ne', Real.exp_zero, sub_self]
    · obtain rfl : i = 0 := Nat.lt_one_iff.mp hi0
      simp [y, g]
  have hf_cont : ContinuousOn (fun t ↦ 1 + conformableTime (1 / 2) t) (Ici 0) :=
    (continuous_const.add (continuous_conformableTime hα.le)).continuousOn
  exact (variation_of_constants hα (by norm_num) (fun _ _ ↦ continuousOn_const)
    hf_cont le_rfl).mp ⟨hy_sol, hy0⟩

/-- Conformable Taylor formula witness (`α = 1 / 2`, `s = 0`) instantiated on
`f(t) = exp(t ^ (1 / 2) / (1 / 2))`. -/
theorem conformable_taylor_formula_exp_witness (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (conformableTime (1 / 2) t) =
      ∑ k ∈ Finset.range (n + 1), (conformableTime (1 / 2) t) ^ k / (Nat.factorial k : ℝ) +
        (1 / (Nat.factorial n : ℝ)) * conformableIntegral (1 / 2)
          (fun τ ↦ ((t ^ (1 / 2 : ℝ) - τ ^ (1 / 2 : ℝ)) / (1 / 2 : ℝ)) ^ n *
            Real.exp (conformableTime (1 / 2) τ)) 0 t := by
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  let f : ℝ → ℝ := fun x ↦ Real.exp (conformableTime (1 / 2) x)
  have hf_cont : Continuous f := Real.continuous_exp.comp (continuous_conformableTime hα.le)
  have hf_top_cont : ContinuousOn (iteratedConformableDeriv (1 / 2) (n + 1) f) (Ici 0) :=
    hf_cont.continuousOn.congr fun τ hτ ↦ by
      dsimp only [f]
      exact iteratedConformableDeriv_exp_conformableTime hα (n + 1) hτ
  have htay := conformable_taylor_formula_of_continuous hα le_rfl ht
    (conformableDiffOrderOn_exp_conformableTime hα (n + 1)) hf_cont.continuousAt.continuousWithinAt
    hf_top_cont
  have hsum : ∑ k ∈ Finset.range (n + 1),
        (iteratedConformableDeriv (1 / 2) k f 0 / (Nat.factorial k : ℝ)) *
          ((t ^ (1 / 2 : ℝ) - (0 : ℝ) ^ (1 / 2 : ℝ)) / (1 / 2 : ℝ)) ^ k =
      ∑ k ∈ Finset.range (n + 1), (conformableTime (1 / 2) t) ^ k / (Nat.factorial k : ℝ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [f]
    rw [iteratedConformableDeriv_exp_conformableTime hα k le_rfl, conformableTime_zero hα.ne',
      Real.exp_zero, Real.zero_rpow hα.ne', sub_zero, ← conformableTime_def]
    ring
  have hint : conformableIntegral (1 / 2) (fun τ ↦
        ((t ^ (1 / 2 : ℝ) - τ ^ (1 / 2 : ℝ)) / (1 / 2 : ℝ)) ^ n *
          iteratedConformableDeriv (1 / 2) (n + 1) f τ) 0 t =
      conformableIntegral (1 / 2) (fun τ ↦
        ((t ^ (1 / 2 : ℝ) - τ ^ (1 / 2 : ℝ)) / (1 / 2 : ℝ)) ^ n *
          Real.exp (conformableTime (1 / 2) τ)) 0 t := by
    refine conformableIntegral_congr fun τ hτ ↦ ?_
    have hτ0 : 0 ≤ τ := (le_min le_rfl ht).trans hτ.1
    dsimp only [f]
    rw [iteratedConformableDeriv_exp_conformableTime hα (n + 1) hτ0]
  rwa [hsum, hint] at htay

end Witnesses

end Papers.arxiv_1409_5888
