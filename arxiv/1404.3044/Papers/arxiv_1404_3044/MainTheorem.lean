module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Maohua Li, Jingsong He, "The wronskian solution of the constrained discrete KP hierarchy",
arXiv:1404.3044 (v1), https://arxiv.org/abs/1404.3044 (DOI: 10.1016/j.cnsns.2015.10.021).
Original paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_1404_3044.GaugeTransformation

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Wronskian Reduction Criterion for the Constrained Discrete KP Hierarchy

This module formalizes Section 3 of Li–He (`arXiv:1404.3044v1`), establishing the
annihilator theory for constrained Lax operators, the linear independence of the cofactor
coefficients in $T_m^{-1}$, and the main Wronskian reduction theorem (Theorem 3.1).

## Main declarations

* `Papers.«arxiv-1404.3044».PseudoDiffOp.IsMonicDiffOp`,
  `Papers.«arxiv-1404.3044».PseudoDiffOp.deltaCoords`: monic order-$m$ pure-difference operators
  and their unique $\Delta$-power and $\Lambda$-power expansions
  (`Papers.«arxiv-1404.3044».PseudoDiffOp.existsUnique_delta_expansion`,
  `Papers.«arxiv-1404.3044».PseudoDiffOp.existsUnique_shift_expansion`).
* `Papers.«arxiv-1404.3044».PseudoDiffOp.evalKer`,
  `Papers.«arxiv-1404.3044».PseudoDiffOp.rank_evalKer_le`,
  `Papers.«arxiv-1404.3044».PseudoDiffOp.evalKer_gaugeOp`: the $K^\sigma$-linear kernel of a monic
  order-$m$ pure-difference operator has rank at most $m$, and for `gaugeOp σ f` (with
  $W_m^\Delta(f) \neq 0$) equals the $K^\sigma$-span of $f$ of exact rank $m$.
* `Papers.«arxiv-1404.3044».PseudoDiffOp.rightAnnihilatorOp`,
  `Papers.«arxiv-1404.3044».PseudoDiffOp.isPureDiff_gaugeOp_mul_pow_of_negPart_eq`,
  `Papers.«arxiv-1404.3044».PseudoDiffOp.isPureDiff_pow_mul_rightAnnihilatorOp_of_negPart_eq`,
  `Papers.«arxiv-1404.3044».PseudoDiffOp.exists_left_right_monic_annihilators`: existence and
  characterization of monic order-$m$ left and right annihilators $A, B$ satisfying $(A L^l)_- = 0$,
  $(L^l B)_- = 0$, $A(q_i) = 0$, and $B^*(r_i) = 0$.
* `Papers.«arxiv-1404.3044».PseudoDiffOp.linearIndependent_gaugeMinorCoeff`,
  `Papers.«arxiv-1404.3044».PseudoDiffOp.wronskian_gaugeMinorCoeff_ne_zero`: the cofactor
  coefficients `gaugeMinorCoeff σ f` remain linearly independent over $K^\sigma$ whenever
  $W_m^\Delta(f) \neq 0$.
* `Papers.«arxiv-1404.3044».negPart_gaugeLax_pow`: explicit negative-part formula (eq. (3.7))
  for $(L^k)_-$ with $L = T_m \circ \Delta \circ T_m^{-1}$.
* `Papers.«arxiv-1404.3044».cdKP_wronskian_criterion`,
  `Papers.«arxiv-1404.3044».cdKP_wronskian_criterion_all`: Theorem 3.1, proving the equivalence
  between $M$-component $k$-constrained reduction of $(L^k)_-$, the augmented Wronskian condition
  (eq. (3.3)), and the gauge-transformed Wronskian condition (eq. (3.4)).
* `Papers.«arxiv-1404.3044».cdKP_wronskian_criterion_self`,
  `Papers.«arxiv-1404.3044».cdKP_free_operator`,
  `Papers.«arxiv-1404.3044».cdKP_wronskian_reduction_nonvacuous`,
  `Papers.«arxiv-1404.3044».cdKP_printed_lax_ne`: the $M = m$ case, the free-operator $m = 0$
  case, an explicit non-vacuous $2 \to 1$ reduction witness over
  $\mathrm{Frac}(\mathbb{Q}[X_0, X_1, X_2])$, and a concrete disproof of the printed
  $f_j \circ \Delta \circ g_j$ formula in Theorem 3.1.

## Source correspondence

* Section 3 (Theorem 3.1, eqs. (3.3)–(3.7)) of
  `wronskian_solution_cdkpv25.tex` (`arXiv:1404.3044v1`).

## Formalization notes

* In the statement of Theorem 3.1 (line 279), the Lax operator is printed as
  $L = (L)_+ + \sum_{j=1}^m f_j \circ \Delta \circ g_j$ (missing the gauge action
  $T_m(\Delta \cdot)$ and printing $\Delta$ in place of $\Delta^{-1}$); the exact negative part is
  $L_- = \sum_{j=1}^m T_m(\Delta f_j) \circ \Delta^{-1} \circ b_j$ (matching eq. (3.7) at $k = 1$),
  and the printed sum is refuted on a concrete 2-component witness in
  `Papers.«arxiv-1404.3044».cdKP_printed_lax_ne`.
* In the proof of Theorem 3.1 (line 319), the converse carries the parenthetical restriction
  $(M < m)$, whereas the three-way equivalence `cdKP_wronskian_criterion` holds unconditionally for
  all $M \in \mathbb{N}$ (including $M \ge m$ and $M = 0$; see `cdKP_wronskian_criterion_self`).
* Line 314 omits $+1$ in the numerator Wronskian subscript $W_m^\Delta(f_1,\dots,f_m,\Delta^k f_j)$
  (correctly $W_{m+1}^\Delta$ as in eq. (3.4)).
-/

@[expose] public section

namespace Papers.arxiv_1404_3044

open Finset Matrix

namespace PseudoDiffOp

section PureDiffExpansions

variable {R : Type*} [CommRing R] {σ : R ≃+* R}

private lemma coeff_shift_pow (n : ℕ) (k : ℤ) :
    ((shift (σ := σ)) ^ n).coeff k = if k = (n : ℤ) then 1 else 0 := by
  rw [shift_pow, coeff_shiftZPow]

private lemma coeff_delta_pow_eq_zero_of_gt (r : ℕ) {k : ℤ} (hk : (r : ℤ) < k) :
    ((delta (σ := σ)) ^ r).coeff k = 0 := by
  induction r generalizing k with
  | zero => rw [pow_zero, coeff_one]; exact ite_eq_right (by omega)
  | succ r ih =>
    rw [pow_succ, coeff_mul_eq_sum_Icc _ delta k (r : ℤ) 1 (fun _ hi ↦ ih hi)
      (fun j hj ↦ by simp [show j ≠ 1 by omega, show j ≠ 0 by omega])]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    simp only [Finset.mem_Icc] at hj; rw [ih (by omega), zero_mul]

private lemma coeff_delta_pow_self (r : ℕ) : ((delta (σ := σ)) ^ r).coeff r = 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, coeff_mul_eq_sum_Icc _ delta ((r + 1 : ℕ) : ℤ) (r : ℤ) 1
      (fun _ hi ↦ coeff_delta_pow_eq_zero_of_gt r hi)
      (fun j hj ↦ by simp [show j ≠ 1 by omega, show j ≠ 0 by omega])]
    rw [Finset.sum_eq_single (r : ℤ)]
    · simp [ih]
    · intro i hi hne; simp only [Finset.mem_Icc] at hi; omega
    · intro hmem; exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hmem

private lemma ringAut_pow_eq_iterate (σ : R ≃+* R) (n : ℕ) (x : R) :
    ((σ : RingAut R) ^ n) x = ((σ : R →+* R)^[n]) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [RingAut.coe_pow, Function.iterate_succ_apply', Function.iterate_succ_apply',
      ← RingAut.coe_pow, ih]; rfl

private lemma shiftAutZPow_neg_natCast_eq_iterate (σ : R ≃+* R) (n : ℕ) (x : R) :
    shiftAutZPow σ (-(n : ℤ)) x = ((σ.symm : R →+* R)^[n]) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show -((n + 1 : ℕ) : ℤ) = (-1 : ℤ) + -(n : ℤ) by omega, shiftAutZPow_add, ih,
      shiftAutZPow_neg_one, Function.iterate_succ_apply']; rfl

/-- Every power of the shift operator $\Lambda^j$ expands in forward-difference powers $\Delta^r$
via the binomial theorem $\Lambda^j = (\Delta + 1)^j = \sum_{r=0}^j \binom{j}{r} \Delta^r$. -/
theorem shift_pow_eq_sum_delta (j : ℕ) :
    (shift (σ := σ)) ^ j =
      ∑ r ∈ Finset.range (j + 1), ofCoeff (j.choose r : R) * delta ^ r := by
  have hshift : (shift (σ := σ)) = delta + 1 := by rw [delta_def]; abel
  rw [hshift, (Commute.one_right (delta (σ := σ))).add_pow j]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [one_pow, mul_one, ← (Nat.cast_commute (j.choose r) ((delta (σ := σ)) ^ r)).eq,
    ← map_natCast (ofCoeff (σ := σ))]

/-- Every power of the forward-difference operator $\Delta^r$ expands in shift powers $\Lambda^j$
via $\Delta^r = (\Lambda - 1)^r = \sum_{j=0}^r (-1)^{r-j}\binom{r}{j}\Lambda^j$. -/
theorem delta_pow_eq_sum_shift (r : ℕ) :
    (delta (σ := σ)) ^ r =
      ∑ j ∈ Finset.range (r + 1),
        ofCoeff ((-1 : R) ^ (r - j) * (r.choose j : R)) * shift ^ j := by
  have hdelta : (delta (σ := σ)) = shift + (-1) := by rw [delta_def, sub_eq_add_neg]
  rw [hdelta, (Commute.neg_right (Commute.one_right (shift (σ := σ)))).add_pow r]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RingHom.map_mul, RingHom.map_pow, RingHom.map_neg, RingHom.map_one, map_natCast]
  have hcomm : Commute ((shift (σ := σ)) ^ j)
      ((-1 : PseudoDiffOp R σ) ^ (r - j) * (r.choose j : PseudoDiffOp R σ)) :=
    Commute.mul_right (Commute.pow_right (Commute.neg_right (Commute.one_right _)) (r - j))
      (Nat.cast_commute (r.choose j) _).symm
  rw [mul_assoc, hcomm.eq]

/-- A $\sigma$-fixed scalar $c$ ($\sigma(c) = c$) is fixed by all integer powers $\sigma^k$. -/
theorem shiftAutZPow_eq_self_of_fix {c : R} (hc : σ c = c) (k : ℤ) :
    shiftAutZPow σ k c = c := by
  have hnat : ∀ n : ℕ, shiftAutZPow σ (n : ℤ) c = c := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show ((n + 1 : ℕ) : ℤ) = 1 + (n : ℤ) by omega, shiftAutZPow_add, ih,
        shiftAutZPow_one, hc]
  cases k with
  | ofNat n => exact hnat n
  | negSucc n =>
    have hsymm : σ.symm c = c := σ.symm_apply_eq.mpr hc.symm
    have hneg : ∀ m : ℕ, shiftAutZPow σ (-(m : ℤ)) c = c := fun m ↦ by
      rw [shiftAutZPow_neg_natCast_eq_iterate]
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', ih]; exact hsymm
    rw [Int.negSucc_eq, ← Nat.cast_add_one]; exact hneg (n + 1)

/-- Any $\sigma$-fixed scalar ($\sigma(c) = c$) commutes with $\Delta^{-1}$ in
`PseudoDiffOp R σ`. -/
theorem deltaInv_mul_ofCoeff_of_fix {c : R} (hc : σ c = c) :
    deltaInv (σ := σ) * ofCoeff c = ofCoeff c * deltaInv := by
  ext k; rw [coeff_mul_ofCoeff, coeff_ofCoeff_mul, shiftAutZPow_eq_self_of_fix hc k, mul_comm]

/-- A pure-difference operator of order at most $m$ expands as a `Fin (m + 1)` sum in
$\Lambda^r$. -/
theorem eq_sum_shift_fin_of_isPureDiff {P : PseudoDiffOp R σ} (hP : P.IsPureDiff) (m : ℕ)
    (hm : ∀ k > (m : ℤ), P.coeff k = 0) :
    P = ∑ r : Fin (m + 1), ofCoeff (P.coeff r.val) * shift ^ r.val := by
  conv_lhs =>
    rw [eq_sum_of_isPureDiff hP m hm,
      ← Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ ofCoeff (P.coeff r) * (shift (σ := σ)) ^ r)]

/-- Extracting the $r$-th coefficient of a `Fin (m + 1)` expansion in $\Lambda$-powers. -/
theorem coeff_sum_ofCoeff_mul_shift_pow {m : ℕ} (c : Fin (m + 1) → R) (r : Fin (m + 1)) :
    (∑ j : Fin (m + 1), ofCoeff (c j) * (shift (σ := σ)) ^ j.val).coeff r.val = c r := by
  rw [coeff_finset_sum, Finset.sum_eq_single r]
  · have h1 : (if (r.val : ℤ) = r.val then (1 : R) else 0) = 1 := by simp
    rw [coeff_ofCoeff_mul, coeff_shift_pow, h1, mul_one]
  · intro j _ hj
    have hne : (r.val : ℤ) ≠ (j.val : ℤ) := fun heq ↦ hj (Fin.ext (Int.ofNat.inj heq).symm)
    rw [coeff_ofCoeff_mul, coeff_shift_pow, ite_eq_right (fun h ↦ absurd h hne), mul_zero]
  · intro hr; exact absurd (Finset.mem_univ r) hr

/-- Existence and uniqueness of the $\Lambda$-power expansion for a pure-difference operator of
order at most $m$. -/
theorem existsUnique_shift_expansion {P : PseudoDiffOp R σ} (hP : P.IsPureDiff) (m : ℕ)
    (hm : ∀ k > (m : ℤ), P.coeff k = 0) :
    ∃! c : Fin (m + 1) → R, P = ∑ r : Fin (m + 1), ofCoeff (c r) * shift ^ r.val := by
  refine ⟨fun r ↦ P.coeff r.val, eq_sum_shift_fin_of_isPureDiff hP m hm, fun c hc ↦ ?_⟩
  ext r
  have hcoeff := congrArg (fun Q : PseudoDiffOp R σ ↦ Q.coeff r.val) hc
  rw [coeff_sum_ofCoeff_mul_shift_pow] at hcoeff
  exact hcoeff.symm

/-- The $\Delta$-power coordinates of a pure-difference operator of order at most $m$:
`deltaCoords P m r = ∑ j ∈ Icc r m, P_j \binom{j}{r}`. -/
def deltaCoords (P : PseudoDiffOp R σ) (m : ℕ) (r : Fin (m + 1)) : R :=
  ∑ j ∈ Finset.Icc r.val m, P.coeff j * (j.choose r.val : R)

/-- Definitional equation for `deltaCoords`. -/
theorem deltaCoords_def (P : PseudoDiffOp R σ) (m : ℕ) (r : Fin (m + 1)) :
    deltaCoords P m r = ∑ j ∈ Finset.Icc r.val m, P.coeff j * (j.choose r.val : R) := rfl

/-- The leading $\Delta^m$-coordinate of $P$ equals its leading $\Lambda^m$-coefficient $P_m$. -/
@[simp, grind =]
theorem deltaCoords_last (P : PseudoDiffOp R σ) (m : ℕ) :
    deltaCoords P m (Fin.last m) = P.coeff m := by
  simp [deltaCoords_def]

/-- Every pure-difference operator of order at most $m$ expands as
$P = \sum_{r=0}^m a_r \Delta^r$ with $a_r = \mathrm{deltaCoords}\;P\;m\;r$. -/
theorem eq_sum_delta_fin_of_isPureDiff {P : PseudoDiffOp R σ} (hP : P.IsPureDiff) (m : ℕ)
    (hm : ∀ k > (m : ℤ), P.coeff k = 0) :
    P = ∑ r : Fin (m + 1), ofCoeff (deltaCoords P m r) * delta ^ r.val := by
  conv_lhs => rw [eq_sum_of_isPureDiff hP m hm]
  simp_rw [shift_pow_eq_sum_delta, Finset.mul_sum, ← mul_assoc, ← RingHom.map_mul]
  have hexp :
      ∑ j ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (j + 1),
        ofCoeff (P.coeff j * (j.choose r : R)) * (delta (σ := σ)) ^ r =
      ∑ r ∈ Finset.range (m + 1), ∑ j ∈ Finset.Icc r m,
        ofCoeff (P.coeff j * (j.choose r : R)) * (delta (σ := σ)) ^ r := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij (fun x ↦ ⟨x.2, x.1⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hx ⊢; omega
    · intro x₁ _ x₂ _ h; cases x₁; cases x₂
      simp only [Sigma.mk.inj_iff] at h; obtain ⟨h1, h2⟩ := h; subst h1; subst h2; rfl
    · intro y hy
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hy
      exact ⟨⟨y.2, y.1⟩, Finset.mem_coe.mpr (Finset.mem_sigma.mpr
        ⟨Finset.mem_range.mpr (by dsimp only; omega),
         Finset.mem_range.mpr (by dsimp only; omega)⟩), rfl⟩
  rw [hexp, ← Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ ∑ j ∈ Finset.Icc r m,
    ofCoeff (P.coeff j * (j.choose r : R)) * (delta (σ := σ)) ^ r)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.sum_mul, ← map_sum, deltaCoords_def]

/-- A $\Delta$-power linear combination $\sum_{r=0}^m c_r \Delta^r$ vanishes if and only if every
coefficient $c_r$ vanishes. -/
theorem sum_ofCoeff_mul_delta_pow_eq_zero_iff {m : ℕ} (c : Fin (m + 1) → R) :
    (∑ r : Fin (m + 1), ofCoeff (c r) * (delta (σ := σ)) ^ r.val) = 0 ↔ ∀ r, c r = 0 := by
  classical
  refine ⟨fun h r ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hcr
  let S : Finset (Fin (m + 1)) := Finset.univ.filter (fun j ↦ c j ≠ 0)
  let r₀ : Fin (m + 1) := S.max' ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcr⟩⟩
  have hr₀_ne : c r₀ ≠ 0 := (Finset.mem_filter.mp (S.max'_mem _)).2
  have hcoeff := congrArg (fun Q : PseudoDiffOp R σ ↦ Q.coeff r₀.val) h
  rw [coeff_finset_sum, coeff_zero] at hcoeff
  have hsum :
      (∑ j : Fin (m + 1), (ofCoeff (c j) * (delta (σ := σ)) ^ j.val).coeff r₀.val) = c r₀ := by
    rw [Finset.sum_eq_single r₀]
    · rw [coeff_ofCoeff_mul, coeff_delta_pow_self, mul_one]
    · intro j _ hj; rw [coeff_ofCoeff_mul]
      by_cases hcj : c j = 0
      · rw [hcj, zero_mul]
      · have hjle := Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcj⟩)
        have hjlt : j.val < r₀.val := lt_of_le_of_ne hjle (fun heq ↦ hj (Fin.ext heq))
        rw [coeff_delta_pow_eq_zero_of_gt j.val (by omega), mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ r₀) hmem
  rw [hsum] at hcoeff; exact hr₀_ne hcoeff

/-- Existence and uniqueness of the $\Delta$-power expansion for a pure-difference operator of
order at most $m$. -/
theorem existsUnique_delta_expansion {P : PseudoDiffOp R σ} (hP : P.IsPureDiff) (m : ℕ)
    (hm : ∀ k > (m : ℤ), P.coeff k = 0) :
    ∃! c : Fin (m + 1) → R, P = ∑ r : Fin (m + 1), ofCoeff (c r) * delta ^ r.val := by
  refine ⟨deltaCoords P m, eq_sum_delta_fin_of_isPureDiff hP m hm, fun c hc ↦ ?_⟩
  have hzero :
      (∑ r : Fin (m + 1), ofCoeff (deltaCoords P m r - c r) * (delta (σ := σ)) ^ r.val) = 0 := by
    have hsub :
        (∑ r : Fin (m + 1), ofCoeff (deltaCoords P m r) * (delta (σ := σ)) ^ r.val) -
          (∑ r : Fin (m + 1), ofCoeff (c r) * (delta (σ := σ)) ^ r.val) = 0 := by
      rw [← eq_sum_delta_fin_of_isPureDiff hP m hm, ← hc, sub_self]
    rw [← Finset.sum_sub_distrib] at hsub
    refine Eq.trans (Finset.sum_congr rfl fun r _ ↦ ?_) hsub
    rw [map_sub, sub_mul]
  ext r; exact (sub_eq_zero.mp ((sum_ofCoeff_mul_delta_pow_eq_zero_iff (σ := σ) _).mp hzero r)).symm

/-- Predicate characterizing monic order-$m$ pure-difference operators:
$P_- = 0$, $P_m = 1$, and $P_k = 0$ for all $k > m$. -/
def IsMonicDiffOp (P : PseudoDiffOp R σ) (m : ℕ) : Prop :=
  P.IsPureDiff ∧ P.coeff m = 1 ∧ ∀ k > (m : ℤ), P.coeff k = 0

/-- Definitional characterization of `IsMonicDiffOp`. -/
theorem isMonicDiffOp_def (P : PseudoDiffOp R σ) (m : ℕ) :
    IsMonicDiffOp P m = (P.IsPureDiff ∧ P.coeff m = 1 ∧ ∀ k > (m : ℤ), P.coeff k = 0) := rfl

/-- Unfolding equivalence for `IsMonicDiffOp`. -/
@[simp, grind =]
theorem isMonicDiffOp_iff {P : PseudoDiffOp R σ} {m : ℕ} :
    IsMonicDiffOp P m ↔ P.IsPureDiff ∧ P.coeff m = 1 ∧ ∀ k > (m : ℤ), P.coeff k = 0 :=
  Iff.rfl

/-- Canonical monic $\Delta$-power form $P = \Delta^m + \sum_{r=0}^{m-1} a_r \Delta^r$. -/
theorem isMonicDiffOp_eq_delta_add {P : PseudoDiffOp R σ} {m : ℕ} (hP : IsMonicDiffOp P m) :
    P = delta ^ m + ∑ r : Fin m, ofCoeff (deltaCoords P m r.castSucc) * delta ^ r.val := by
  conv_lhs => rw [eq_sum_delta_fin_of_isPureDiff hP.1 m hP.2.2, Fin.sum_univ_castSucc]
  rw [deltaCoords_last, hP.2.1, map_one, one_mul, Fin.val_last, add_comm]; rfl

/-- Canonical monic $\Lambda$-power form $P = \Lambda^m + \sum_{r=0}^{m-1} P_r \Lambda^r$. -/
theorem isMonicDiffOp_eq_shift_add {P : PseudoDiffOp R σ} {m : ℕ} (hP : IsMonicDiffOp P m) :
    P = shift ^ m + ∑ r : Fin m, ofCoeff (P.coeff r.val) * shift ^ r.val := by
  conv_lhs => rw [eq_sum_shift_fin_of_isPureDiff hP.1 m hP.2.2, Fin.sum_univ_castSucc]
  rw [Fin.val_last, hP.2.1, map_one, one_mul, add_comm]; rfl

end PureDiffExpansions

section KernelAndGauge

variable {K : Type*} [Field K] (σ : K ≃+* K)

/-- Any multi-channel gauge operator `gaugeOp σ f` with $W_m^\Delta(f) \neq 0$ is a monic
order-$m$ pure-difference operator. -/
theorem isMonicDiffOp_gaugeOp {m : ℕ} (f : Fin m → K) (hf : wronskian σ f ≠ 0) :
    IsMonicDiffOp (gaugeOp σ f) m := by
  refine ⟨isPureDiff_gaugeOp σ f, ?_, fun k hk ↦ coeff_gaugeOp_eq_zero_of_gt σ f hk⟩
  rw [gaugeOp_eq_wronskianDetOp σ f hf, wronskianDetOp_def, coeff_finset_sum,
    Finset.sum_eq_single (Fin.last m)]
  · rw [coeff_ofCoeff_mul, Fin.val_last, coeff_delta_pow_self, mul_one]
    have hmat :
        (Matrix.of fun (i j : Fin m) ↦
          (fwdDiff σ)^[((Fin.last m).succAbove i).val] (f j)) = wronskianMatrix σ f := by
      ext i j; simp [Fin.succAbove_last]
    have hsign : (-1 : K) ^ (m + m) = 1 := by rw [← two_mul, pow_mul]; norm_num
    rw [hmat, ← wronskian_def, hsign, one_mul, div_self hf]
  · intro r _ hr
    have hlt : r.val < m := by
      have := r.isLt; have hne : r.val ≠ m := fun heq ↦ hr (Fin.ext heq); omega
    rw [coeff_ofCoeff_mul, coeff_delta_pow_eq_zero_of_gt r.val (by omega), mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ (Fin.last m)) hmem

/-- Kernel of the left difference action `P.eval` as a vector subspace over the fixed subfield
$K^\sigma = \sigma.\mathrm{eqLocusField}(\mathrm{id})$. -/
def evalKer (P : PseudoDiffOp K σ) :
    Submodule ((σ : K →+* K).eqLocusField (RingHom.id K)) K where
  carrier := {y : K | P.eval y = 0}
  add_mem' {x y} hx hy := by change P.eval (x + y) = 0; rw [eval_add_arg, hx, hy, add_zero]
  zero_mem' := by simp
  smul_mem' c y hy := by
    change P.eval (c.1 * y) = 0; rw [eval_const_mul P c.2 y, hy, mul_zero]

/-- Definitional equation for `evalKer`. -/
theorem evalKer_def (P : PseudoDiffOp K σ) :
    (evalKer σ P : Set K) = {y : K | P.eval y = 0} := rfl

/-- Membership characterization for `evalKer`. -/
@[simp, grind =]
theorem mem_evalKer_iff (P : PseudoDiffOp K σ) {y : K} :
    y ∈ evalKer σ P ↔ P.eval y = 0 := Iff.rfl

/-- Any $(m + 1)$ solutions of a monic order-$m$ pure-difference operator have vanishing
$\Delta$-Wronskian. -/
theorem wronskian_eq_zero_of_isMonicDiffOp_eval {P : PseudoDiffOp K σ} {m : ℕ}
    (hP : IsMonicDiffOp P m) {g : Fin (m + 1) → K} (hg : ∀ j, P.eval (g j) = 0) :
    wronskian σ g = 0 := by
  classical
  rw [wronskian_eq_casorati, casorati_def, ← Matrix.det_transpose]
  let v : Fin (m + 1) → K := Fin.lastCases 1 (fun r : Fin m ↦ P.coeff r.val)
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, ?_, ?_⟩
  · intro h0
    have h1 : v (Fin.last m) = 0 := congrFun h0 (Fin.last m)
    simp [v] at h1
  · ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, casoratiMatrix_apply,
      Pi.zero_apply]
    dsimp only [v]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Fin.val_last, Fin.val_castSucc, mul_one]
    have hj : ((σ : K →+* K)^[m]) (g j) +
        ∑ r : Fin m, P.coeff r.val * ((σ : K →+* K)^[r.val]) (g j) = 0 := by
      have hEv := hg j
      rw [eval_eq_sum P (g j) m hP.2.2, Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range,
        hP.2.1, one_mul, add_comm] at hEv
      simpa only [ringAut_pow_eq_iterate] using hEv
    have hcomm : (∑ i : Fin m, ((σ : K →+* K)^[i.val]) (g j) * P.coeff i.val) +
        ((σ : K →+* K)^[m]) (g j) =
        ((σ : K →+* K)^[m]) (g j) +
          ∑ i : Fin m, P.coeff i.val * ((σ : K →+* K)^[i.val]) (g j) := by
      rw [add_comm]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    exact hcomm.trans hj

/-- The $K^\sigma$-dimension of the kernel of any monic order-$m$ pure-difference operator is at
most $m$. -/
theorem rank_evalKer_le {P : PseudoDiffOp K σ} {m : ℕ} (hP : IsMonicDiffOp P m) :
    Module.rank ((σ : K →+* K).eqLocusField (RingHom.id K)) (evalKer σ P) ≤
      (m : Cardinal) := by
  set F := (σ : K →+* K).eqLocusField (RingHom.id K)
  set V := evalKer σ P
  by_contra! hlt
  have hle : ((m + 1 : ℕ) : Cardinal) ≤ Module.rank F V := by
    by_cases hfin : Module.rank F V < Cardinal.aleph0
    · obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hfin
      rw [hn] at hlt ⊢
      exact Nat.cast_le.mpr (Nat.succ_le_of_lt (Nat.cast_lt.mp hlt))
    · exact (Cardinal.natCast_lt_aleph0 (n := m + 1)).le.trans (not_lt.mp hfin)
  let b := Module.Basis.ofVectorSpace F V
  have hcard : Cardinal.mk (ULift (Fin (m + 1))) ≤
      Cardinal.mk (Module.Basis.ofVectorSpaceIndex F V) := by
    rw [Cardinal.mk_uLift, Cardinal.mk_fin, Cardinal.lift_natCast, b.mk_eq_rank'']
    exact hle
  rw [Cardinal.le_def] at hcard
  obtain ⟨e⟩ := hcard
  let f : Fin (m + 1) → V := fun j ↦ b (e (ULift.up j))
  have hli : LinearIndependent F f :=
    (b.linearIndependent.comp e e.injective).comp ULift.up ULift.up_injective
  have hliK : LinearIndependent F (fun j ↦ (f j : K)) :=
    hli.map' V.subtype (Submodule.ker_subtype _)
  have hne : wronskian σ (fun j ↦ (f j : K)) ≠ 0 :=
    (wronskian_ne_zero_iff_linearIndependent σ _).mpr hliK
  exact hne (wronskian_eq_zero_of_isMonicDiffOp_eval σ hP fun j ↦ (f j).2)

/-- The kernel of a monic order-$m$ pure-difference operator is finite-dimensional over
$K^\sigma$. -/
theorem finite_evalKer {P : PseudoDiffOp K σ} {m : ℕ} (hP : IsMonicDiffOp P m) :
    Module.Finite ((σ : K →+* K).eqLocusField (RingHom.id K)) (evalKer σ P) :=
  Module.rank_lt_aleph0_iff.mp
    ((rank_evalKer_le σ hP).trans_lt Cardinal.natCast_lt_aleph0)

private lemma linearIndependent_snoc_of_not_mem_span {F V : Type*} [Field F] [Field V]
    [Algebra F V] {m : ℕ} {f : Fin m → V} (hf : LinearIndependent F f) {y : V}
    (hy : y ∉ Submodule.span F (Set.range f)) :
    LinearIndependent F (Fin.snoc f y) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_castSucc] at hc
  have hlast : c (Fin.last m) = 0 := by
    by_contra hne
    refine hy ?_
    have hy_eq : y = ∑ i : Fin m, (-(c (Fin.last m))⁻¹ * c i.castSucc) • f i := by
      have h1 : c (Fin.last m) • y = -∑ i : Fin m, c i.castSucc • f i := by
        simpa using eq_neg_of_add_eq_zero_right hc
      have h2 := congrArg (fun x : V ↦ (c (Fin.last m))⁻¹ • x) h1
      rw [← mul_smul, inv_mul_cancel₀ hne, one_smul, smul_neg, Finset.smul_sum,
        ← Finset.sum_neg_distrib] at h2
      rw [h2]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← neg_smul, ← mul_smul, neg_mul]
    rw [hy_eq]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hci := Fintype.linearIndependent_iff.mp hf (fun i ↦ c i.castSucc)
    (by simpa [hlast] using hc)
  exact fun j ↦ Fin.lastCases hlast (fun i ↦ hci i) j

/-- For any $f : \mathrm{Fin}\, m \to K$ with $W_m^\Delta(f) \neq 0$, the kernel of `gaugeOp σ f`
is precisely the $K^\sigma$-linear span of $f_1, \dots, f_m$. -/
theorem evalKer_gaugeOp {m : ℕ} (f : Fin m → K) (hf : wronskian σ f ≠ 0) :
    evalKer σ (gaugeOp σ f) =
      Submodule.span ((σ : K →+* K).eqLocusField (RingHom.id K)) (Set.range f) := by
  apply le_antisymm
  · intro y hy
    rw [mem_evalKer_iff, eval_gaugeOp σ f hf y, gaugeEval_def, div_eq_zero_iff] at hy
    have hw : wronskian σ (Fin.snoc f y) = 0 := hy.resolve_right hf
    by_contra hnot
    exact ((wronskian_ne_zero_iff_linearIndependent σ (Fin.snoc f y)).mpr
      (linearIndependent_snoc_of_not_mem_span
        ((wronskian_ne_zero_iff_linearIndependent σ f).mp hf) hnot)) hw
  · rw [Submodule.span_le]; rintro y ⟨j, rfl⟩
    rw [SetLike.mem_coe, mem_evalKer_iff]; exact eval_gaugeOp_self σ f hf j

/-- When $W_m^\Delta(f) \neq 0$, the kernel of $T_m = \mathrm{gaugeOp}\;\sigma\;f$ has exact
$K^\sigma$-dimension $m$. -/
theorem rank_evalKer_gaugeOp {m : ℕ} (f : Fin m → K) (hf : wronskian σ f ≠ 0) :
    Module.rank ((σ : K →+* K).eqLocusField (RingHom.id K)) (evalKer σ (gaugeOp σ f)) =
      (m : Cardinal) := by
  let F := (σ : K →+* K).eqLocusField (RingHom.id K)
  have hliSub : LinearIndependent F
      (fun j : Fin m ↦ (⟨f j, eval_gaugeOp_self σ f hf j⟩ : evalKer σ (gaugeOp σ f))) :=
    LinearIndependent.of_comp (evalKer σ (gaugeOp σ f)).subtype
      ((wronskian_ne_zero_iff_linearIndependent σ f).mp hf)
  exact le_antisymm (rank_evalKer_le σ (isMonicDiffOp_gaugeOp σ f hf))
    (by simpa using hliSub.cardinal_lift_le_rank)

/-- Uniqueness of the monic order-$m$ annihilator: any monic order-$m$ pure-difference operator
annihilating $f_1, \dots, f_m$ (with $W_m^\Delta(f) \neq 0$) equals `gaugeOp σ f`. -/
theorem eq_gaugeOp_of_isMonicDiffOp_of_eval_eq_zero {m : ℕ} {A : PseudoDiffOp K σ}
    (hA : IsMonicDiffOp A m) {f : Fin m → K} (hf : wronskian σ f ≠ 0)
    (hAf : ∀ j, A.eval (f j) = 0) :
    A = gaugeOp σ f := by
  have hT := isMonicDiffOp_gaugeOp σ f hf
  refine sub_eq_zero.mp (eq_zero_of_isPureDiff_of_order_lt_of_eval_eq_zero σ f hf
    (isPureDiff_sub hA.1 hT.1) (fun k hk ↦ ?_) (fun j ↦ ?_))
  · rw [coeff_sub]
    rcases eq_or_lt_of_le hk with rfl | hgt
    · rw [hA.2.1, hT.2.1, sub_self]
    · rw [hA.2.2 k hgt, hT.2.2 k hgt, sub_self]
  · rw [eval_sub, hAf j, eval_gaugeOp_self σ f hf j, sub_self]

end KernelAndGauge

section Annihilators

variable {K : Type*} [Field K] (σ : K ≃+* K)

/-- Nonvanishing of the $\Delta$-Wronskian is invariant under replacing $\sigma$ by
$\sigma^{-1}$. -/
theorem wronskian_symm_ne_zero_iff {m : ℕ} (r : Fin m → K) :
    wronskian σ.symm r ≠ 0 ↔ wronskian σ r ≠ 0 := by
  rw [wronskian_eq_casorati, wronskian_ne_zero_iff_linearIndependent]
  refine casorati_ne_zero_iff (σ.symm : K →+* K) (fun x ↦ ?_) r
  refine ⟨fun hx ↦ ⟨⟨x, (σ.symm_apply_eq.mp hx).symm⟩, rfl⟩, ?_⟩
  rintro ⟨⟨c, hc⟩, rfl⟩; exact σ.symm_apply_eq.mpr hc.symm

private lemma coeff_ofCoeff_mul_deltaInv_mul_ofCoeff_neg_succ (a b : K) (s : ℕ) :
    (ofCoeff a * deltaInv (σ := σ) * ofCoeff b).coeff (-(s + 1 : ℤ)) =
      a * shiftAutZPow σ (-(s + 1 : ℤ)) b := by
  have hdi : (deltaInv (σ := σ)).coeff (-(s + 1 : ℤ)) = 1 := by
    simp only [coeff_deltaInv]
    split_ifs with h
    · rfl
    · omega
  rw [coeff_mul_ofCoeff, coeff_ofCoeff_mul, hdi, mul_one]

/-- If a sum $\sum_{i=1}^m w_i \circ \Delta^{-1} \circ r_i$ vanishes and $W_m^\Delta(r) \neq 0$,
then every left coefficient $w_i$ vanishes. -/
theorem eq_zero_of_sum_ofCoeff_mul_deltaInv_mul_eq_zero_left {m : ℕ} (w r : Fin m → K)
    (hr : wronskian σ r ≠ 0)
    (hsum : (∑ i : Fin m, ofCoeff (w i) * deltaInv (σ := σ) * ofCoeff (r i)) = 0) :
    ∀ i, w i = 0 := by
  let C : Matrix (Fin m) (Fin m) K := casoratiMatrix (σ.symm : K →+* K) r
  have hCdet : C.det ≠ 0 := by
    rw [← casorati_def, ← wronskian_eq_casorati]
    exact (wronskian_symm_ne_zero_iff σ r).mpr hr
  have hmul : C *ᵥ (fun i ↦ σ (w i)) = 0 := by
    ext s
    have hcoeff := congrArg (fun Q : PseudoDiffOp K σ ↦ Q.coeff (-(s.val + 1 : ℤ))) hsum
    rw [coeff_finset_sum, coeff_zero] at hcoeff
    simp_rw [coeff_ofCoeff_mul_deltaInv_mul_ofCoeff_neg_succ] at hcoeff
    have hσ := congrArg σ hcoeff
    rw [map_sum, map_zero] at hσ
    dsimp only [C]
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, casoratiMatrix_apply]
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) hσ
    rw [map_mul, mul_comm (σ (w i))]; congr 1
    rw [show (-(s.val + 1 : ℤ)) = (-1 : ℤ) + -(s.val : ℤ) by omega, shiftAutZPow_add,
      shiftAutZPow_neg_one, RingEquiv.apply_symm_apply, shiftAutZPow_neg_natCast_eq_iterate]
  have hw0 := Matrix.eq_zero_of_mulVec_eq_zero hCdet hmul
  intro i; exact σ.injective (by simpa using congrFun hw0 i)

/-- If a sum $\sum_{i=1}^m q_i \circ \Delta^{-1} \circ w_i$ vanishes and $W_m^\Delta(q) \neq 0$,
then every right coefficient $w_i$ vanishes. -/
theorem eq_zero_of_sum_ofCoeff_mul_deltaInv_mul_eq_zero_right {m : ℕ} (q w : Fin m → K)
    (hq : wronskian σ q ≠ 0)
    (hsum : (∑ i : Fin m, ofCoeff (q i) * deltaInv (σ := σ) * ofCoeff (w i)) = 0) :
    ∀ i, w i = 0 := by
  let C : Matrix (Fin m) (Fin m) K := casoratiMatrix (σ : K →+* K) q
  have hCdet : C.det ≠ 0 := by rw [← casorati_def, ← wronskian_eq_casorati]; exact hq
  have hmul : C *ᵥ (fun i ↦ σ.symm (w i)) = 0 := by
    ext s
    have hcoeff := congrArg (fun Q : PseudoDiffOp K σ ↦ Q.coeff (-(s.val + 1 : ℤ))) hsum
    rw [coeff_finset_sum, coeff_zero] at hcoeff
    simp_rw [coeff_ofCoeff_mul_deltaInv_mul_ofCoeff_neg_succ] at hcoeff
    have hσ := congrArg ((σ : RingAut K) ^ s.val) hcoeff
    rw [map_sum, map_zero] at hσ
    dsimp only [C]
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, casoratiMatrix_apply]
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) hσ
    rw [map_mul]; congr 1
    · exact (ringAut_pow_eq_iterate σ s.val (q i)).symm
    · have hexp : ((s.val : ℤ) + -(s.val + 1 : ℤ)) = (-1 : ℤ) := by omega
      change _ = shiftAutZPow σ (s.val : ℤ) (shiftAutZPow σ (-(s.val + 1 : ℤ)) (w i))
      rw [← shiftAutZPow_add, hexp, shiftAutZPow_neg_one]
  have hw0 := Matrix.eq_zero_of_mulVec_eq_zero hCdet hmul
  intro i; exact σ.symm.injective (by simpa using congrFun hw0 i)

/-- Explicit monic order-$m$ right annihilator operator $B$ constructed from
$r : \mathrm{Fin}\, m \to K$, whose formal adjoint annihilates every $r_i$ whenever
$W_m^\Delta(r) \neq 0$. -/
noncomputable def rightAnnihilatorOp {m : ℕ} (r : Fin m → K) : PseudoDiffOp K σ :=
  let C : Matrix (Fin m) (Fin m) K := casoratiMatrix (σ.symm : K →+* K) r
  let c : Fin m → K := -(Cᵀ⁻¹ *ᵥ fun i ↦ ((σ.symm : K →+* K)^[m]) (r i))
  shift ^ m + ∑ k : Fin m, shift ^ k.val * ofCoeff (c k)

/-- Definitional equation for `rightAnnihilatorOp`. -/
theorem rightAnnihilatorOp_def {m : ℕ} (r : Fin m → K) :
    rightAnnihilatorOp σ r =
      let C : Matrix (Fin m) (Fin m) K := casoratiMatrix (σ.symm : K →+* K) r
      let c : Fin m → K := -(Cᵀ⁻¹ *ᵥ fun i ↦ ((σ.symm : K →+* K)^[m]) (r i))
      shift ^ m + ∑ k : Fin m, shift ^ k.val * ofCoeff (c k) := rfl

private lemma coeff_shift_pow_mul_ofCoeff (n : ℕ) (a : K) (k : ℤ) :
    ((shift (σ := σ)) ^ n * ofCoeff a).coeff k =
      if k = (n : ℤ) then ((σ : RingAut K) ^ n) a else 0 := by
  rw [shift_pow, shiftZPow_mul_ofCoeff, coeff_ofCoeff_mul, coeff_shiftZPow]
  by_cases hk : k = (n : ℤ)
  · subst hk; simp
  · simp [hk]

/-- `rightAnnihilatorOp σ r` is a monic order-$m$ pure-difference operator. -/
theorem isMonicDiffOp_rightAnnihilatorOp {m : ℕ} (r : Fin m → K) :
    IsMonicDiffOp (rightAnnihilatorOp σ r) m := by
  rw [rightAnnihilatorOp_def]; dsimp only
  let C : Matrix (Fin m) (Fin m) K := casoratiMatrix (σ.symm : K →+* K) r
  let c : Fin m → K := -(Cᵀ⁻¹ *ᵥ fun i ↦ ((σ.symm : K →+* K)^[m]) (r i))
  refine ⟨?_, ?_, ?_⟩
  · refine isPureDiff_add (isPureDiff_pow isPureDiff_shift m) fun k hk ↦ ?_
    rw [coeff_finset_sum]
    exact Finset.sum_eq_zero fun j _ ↦
      isPureDiff_mul (isPureDiff_pow isPureDiff_shift j.val) (isPureDiff_ofCoeff _) k hk
  · rw [coeff_add, coeff_shift_pow, coeff_finset_sum]
    have hsm : ((if (m : ℤ) = (m : ℤ) then (1 : K) else 0) : K) = 1 := by simp
    have hzero :
        ∑ j : Fin m, ((shift (σ := σ)) ^ j.val * ofCoeff (c j)).coeff (m : ℤ) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [coeff_shift_pow_mul_ofCoeff, ite_eq_right (by omega)]
    rw [hsm, hzero, add_zero]
  · intro k hk
    rw [coeff_add, coeff_shift_pow, ite_eq_right (by omega), coeff_finset_sum]
    have hzero : ∑ j : Fin m, ((shift (σ := σ)) ^ j.val * ofCoeff (c j)).coeff k = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [coeff_shift_pow_mul_ofCoeff, ite_eq_right (by omega)]
    rw [hzero, zero_add]

/-- Whenever $W_m^\Delta(r) \neq 0$, the formal adjoint of `rightAnnihilatorOp σ r` annihilates
every $r_i$. -/
theorem adjointEval_rightAnnihilatorOp_self {m : ℕ} (r : Fin m → K) (hr : wronskian σ r ≠ 0)
    (i : Fin m) :
    (rightAnnihilatorOp σ r).adjointEval (r i) = 0 := by
  rw [rightAnnihilatorOp_def]; dsimp only
  let C : Matrix (Fin m) (Fin m) K := casoratiMatrix (σ.symm : K →+* K) r
  let v : Fin m → K := fun j ↦ ((σ.symm : K →+* K)^[m]) (r j)
  let c : Fin m → K := -(Cᵀ⁻¹ *ᵥ v)
  have hCdet : Cᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose, ← casorati_def, ← wronskian_eq_casorati]
    exact (wronskian_symm_ne_zero_iff σ r).mpr hr
  have hmul : Cᵀ *ᵥ c = -v := by
    rw [show c = -(Cᵀ⁻¹ *ᵥ v) from rfl, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv Cᵀ (isUnit_iff_ne_zero.mpr hCdet), Matrix.one_mulVec]
  rw [adjointEval_add, adjointEval_shift_pow, adjointEval_finset_sum]
  have hterm : ∀ j : Fin m,
      ((shift (σ := σ)) ^ j.val * ofCoeff (c j)).adjointEval (r i) =
        c j * ((σ.symm : K →+* K)^[j.val]) (r i) := fun j ↦ by
    rw [adjointEval_mul (isPureDiff_pow isPureDiff_shift j.val) (isPureDiff_ofCoeff _),
      adjointEval_shift_pow, adjointEval_ofCoeff, shiftAutZPow_neg_natCast_eq_iterate]
  rw [Finset.sum_congr rfl (fun j _ ↦ hterm j), shiftAutZPow_neg_natCast_eq_iterate]
  have hrow := congrFun hmul i
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.neg_apply] at hrow
  have hcomm : ∑ j : Fin m, c j * ((σ.symm : K →+* K)^[j.val]) (r i) = -v i :=
    (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _).trans hrow
  rw [hcomm, show ((σ.symm : K →+* K)^[m]) (r i) = v i from rfl, add_neg_cancel]

/-- Kernel of the formal adjoint action `P.adjointEval` as a subspace over $K^\sigma$. -/
def adjointEvalKer (P : PseudoDiffOp K σ) :
    Submodule ((σ : K →+* K).eqLocusField (RingHom.id K)) K where
  carrier := {y : K | P.adjointEval y = 0}
  add_mem' {x y} hx hy := by
    change P.adjointEval (x + y) = 0; rw [adjointEval_add_arg, hx, hy, add_zero]
  zero_mem' := by simp
  smul_mem' c y hy := by
    change P.adjointEval (c.1 * y) = 0; rw [adjointEval_const_mul P c.2 y, hy, mul_zero]

/-- Definitional equation for `adjointEvalKer`. -/
theorem adjointEvalKer_def (P : PseudoDiffOp K σ) :
    (adjointEvalKer σ P : Set K) = {y : K | P.adjointEval y = 0} := rfl

/-- Membership characterization for `adjointEvalKer`. -/
@[simp, grind =]
theorem mem_adjointEvalKer_iff (P : PseudoDiffOp K σ) {y : K} :
    y ∈ adjointEvalKer σ P ↔ P.adjointEval y = 0 := Iff.rfl

private lemma negPart_mul_sum_deltaInv_mul {A : PseudoDiffOp K σ} (hA : A.IsPureDiff) {m : ℕ}
    (q r : Fin m → K) :
    (A * ∑ i : Fin m, ofCoeff (q i) * deltaInv * ofCoeff (r i)).negPart =
      ∑ i : Fin m, ofCoeff (A.eval (q i)) * deltaInv * ofCoeff (r i) := by
  rw [Finset.mul_sum, negPart_finset_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hassoc : A * (ofCoeff (q i) * deltaInv * ofCoeff (r i)) =
      A * ofCoeff (q i) * deltaInv * ofCoeff (r i) := by simp only [mul_assoc]
  rw [hassoc, negPart_mul_deltaInv_mul hA]

/-- If $(L^l)_- = \sum_{i=1}^m q_i \circ \Delta^{-1} \circ r_i$ with $W_m^\Delta(q) \neq 0$, then
$A = \mathrm{gaugeOp}\;\sigma\;q$ is a monic order-$m$ pure-difference operator satisfying
$(A L^l)_- = 0$. -/
theorem isPureDiff_gaugeOp_mul_pow_of_negPart_eq {L : PseudoDiffOp K σ} {l m : ℕ}
    {q r : Fin m → K}
    (hL : (L ^ l).negPart = ∑ i : Fin m, ofCoeff (q i) * deltaInv * ofCoeff (r i))
    (hq : wronskian σ q ≠ 0) :
    (gaugeOp σ q * L ^ l).IsPureDiff := by
  rw [← negPart_eq_zero_iff]
  have hsplit : gaugeOp σ q * L ^ l =
      gaugeOp σ q * (L ^ l).posPart + gaugeOp σ q * (L ^ l).negPart := by
    conv_lhs => rw [← posPart_add_negPart (L ^ l), mul_add]
  rw [hsplit, negPart_add, negPart_eq_zero_iff.mpr
    (isPureDiff_mul (isPureDiff_gaugeOp σ q) (isPureDiff_posPart _)), zero_add, hL,
    negPart_mul_sum_deltaInv_mul σ (isPureDiff_gaugeOp σ q) q r]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [eval_gaugeOp_self σ q hq i, map_zero, zero_mul, zero_mul]

/-- Conversely, for any pure-difference operator $A$, if
$(L^l)_- = \sum_{i=1}^m q_i \circ \Delta^{-1} \circ r_i$ with $W_m^\Delta(r) \neq 0$ and
$(A L^l)_- = 0$, then $A(q_i) = 0$ for all $i$. -/
theorem eval_eq_zero_of_isPureDiff_mul_pow {L A : PseudoDiffOp K σ} {l m : ℕ}
    {q r : Fin m → K}
    (hL : (L ^ l).negPart = ∑ i : Fin m, ofCoeff (q i) * deltaInv * ofCoeff (r i))
    (hA : A.IsPureDiff) (hAL : (A * L ^ l).IsPureDiff) (hr : wronskian σ r ≠ 0) :
    ∀ i, A.eval (q i) = 0 := by
  have hneg : (A * (L ^ l).negPart).negPart = 0 := by
    have h0 := negPart_eq_zero_iff.mpr hAL
    conv_lhs at h0 => rw [← posPart_add_negPart (L ^ l), mul_add]
    rw [negPart_add, negPart_eq_zero_iff.mpr (isPureDiff_mul hA (isPureDiff_posPart _)),
      zero_add] at h0
    exact h0
  rw [hL, negPart_mul_sum_deltaInv_mul σ hA q r] at hneg
  exact eq_zero_of_sum_ofCoeff_mul_deltaInv_mul_eq_zero_left σ _ r hr hneg

/-- If $(L^l)_- = \sum_{i=1}^m q_i \circ \Delta^{-1} \circ r_i$ with $W_m^\Delta(r) \neq 0$, then
$B = \mathrm{rightAnnihilatorOp}\;\sigma\;r$ is a monic order-$m$ pure-difference operator
satisfying $(L^l B)_- = 0$. -/
theorem isPureDiff_pow_mul_rightAnnihilatorOp_of_negPart_eq {L : PseudoDiffOp K σ} {l m : ℕ}
    {q r : Fin m → K}
    (hL : (L ^ l).negPart = ∑ i : Fin m, ofCoeff (q i) * deltaInv * ofCoeff (r i))
    (hr : wronskian σ r ≠ 0) :
    (L ^ l * rightAnnihilatorOp σ r).IsPureDiff := by
  let B := rightAnnihilatorOp σ r
  have hB : IsMonicDiffOp B m := isMonicDiffOp_rightAnnihilatorOp σ r
  rw [← negPart_eq_zero_iff]
  have hsplit : L ^ l * B = (L ^ l).posPart * B + (L ^ l).negPart * B := by
    conv_lhs => rw [← posPart_add_negPart (L ^ l), add_mul]
  rw [hsplit, negPart_add, negPart_eq_zero_iff.mpr
    (isPureDiff_mul (isPureDiff_posPart _) hB.1), zero_add, hL,
    Finset.sum_mul, negPart_finset_sum]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [negPart_deltaInv_mul_mul hB.1, adjointEval_rightAnnihilatorOp_self σ r hr i, map_zero,
      mul_zero]

/-- Conversely, for any pure-difference operator $B$, if
$(L^l)_- = \sum_{i=1}^m q_i \circ \Delta^{-1} \circ r_i$ with $W_m^\Delta(q) \neq 0$ and
$(L^l B)_- = 0$, then $B^*(r_i) = 0$ for all $i$. -/
theorem adjointEval_eq_zero_of_isPureDiff_pow_mul {L B : PseudoDiffOp K σ} {l m : ℕ}
    {q r : Fin m → K}
    (hL : (L ^ l).negPart = ∑ i : Fin m, ofCoeff (q i) * deltaInv * ofCoeff (r i))
    (hB : B.IsPureDiff) (hLB : (L ^ l * B).IsPureDiff) (hq : wronskian σ q ≠ 0) :
    ∀ i, B.adjointEval (r i) = 0 := by
  have hneg : ((L ^ l).negPart * B).negPart = 0 := by
    have h0 := negPart_eq_zero_iff.mpr hLB
    conv_lhs at h0 => rw [← posPart_add_negPart (L ^ l), add_mul]
    rw [negPart_add, negPart_eq_zero_iff.mpr (isPureDiff_mul (isPureDiff_posPart _) hB),
      zero_add] at h0
    exact h0
  rw [hL, Finset.sum_mul, negPart_finset_sum] at hneg
  have hsum :
      (∑ i : Fin m, ofCoeff (q i) * deltaInv (σ := σ) * ofCoeff (B.adjointEval (r i))) = 0 :=
    (Finset.sum_congr rfl fun i _ ↦ (negPart_deltaInv_mul_mul hB (q i) (r i)).symm).trans hneg
  exact eq_zero_of_sum_ofCoeff_mul_deltaInv_mul_eq_zero_right σ q _ hq hsum

/-- Existence of monic order-$m$ annihilators $A, B$ of order $m$ for a constrained operator
$(L^l)_- = \sum_{i=1}^m q_i \circ \Delta^{-1} \circ r_i$ with nonvanishing Wronskians
$W_m^\Delta(q) \neq 0$ and $W_m^\Delta(r) \neq 0$. -/
theorem exists_left_right_monic_annihilators {L : PseudoDiffOp K σ} {l m : ℕ}
    {q r : Fin m → K}
    (hL : (L ^ l).negPart = ∑ i : Fin m, ofCoeff (q i) * deltaInv * ofCoeff (r i))
    (hq : wronskian σ q ≠ 0) (hr : wronskian σ r ≠ 0) :
    ∃ A B : PseudoDiffOp K σ,
      IsMonicDiffOp A m ∧ IsMonicDiffOp B m ∧
      (A * L ^ l).IsPureDiff ∧ (L ^ l * B).IsPureDiff ∧
      (∀ i, A.eval (q i) = 0) ∧ (∀ i, B.adjointEval (r i) = 0) ∧
      Module.rank ((σ : K →+* K).eqLocusField (RingHom.id K)) (evalKer σ A) = (m : Cardinal) :=
  ⟨gaugeOp σ q, rightAnnihilatorOp σ r,
    isMonicDiffOp_gaugeOp σ q hq, isMonicDiffOp_rightAnnihilatorOp σ r,
    isPureDiff_gaugeOp_mul_pow_of_negPart_eq σ hL hq,
    isPureDiff_pow_mul_rightAnnihilatorOp_of_negPart_eq σ hL hr,
    eval_gaugeOp_self σ q hq,
    adjointEval_rightAnnihilatorOp_self σ r hr,
    rank_evalKer_gaugeOp σ q hq⟩

end Annihilators

section CofactorLinearIndependence

variable {K : Type*} [Field K] (σ : K ≃+* K)

private lemma exists_top_nonzero_coeff_of_isPureDiff {Q : PseudoDiffOp K σ} (hQ : Q.IsPureDiff)
    (hQne : Q ≠ 0) :
    ∃ d : ℕ, Q.coeff d ≠ 0 ∧ ∀ k > (d : ℤ), Q.coeff k = 0 := by
  classical
  let N : ℕ := Int.toNat (max Q.orderBound 0)
  let S : Finset ℕ := (Finset.range (N + 1)).filter (fun j ↦ Q.coeff j ≠ 0)
  have hS : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hQne; ext k; rw [coeff_zero]
    by_cases hk0 : k < 0
    · exact hQ k hk0
    · lift k to ℕ using (not_lt.mp hk0)
      by_cases hkN : k < N + 1
      · by_contra hne
        have hmem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkN, hne⟩
        rw [hempty] at hmem; exact Finset.notMem_empty k hmem
      · exact Q.coeff_eq_zero_of_gt_orderBound (by omega)
  let d : ℕ := S.max' hS
  refine ⟨d, (Finset.mem_filter.mp (S.max'_mem hS)).2, fun k hk ↦ ?_⟩
  by_cases hkN : k ≤ (N : ℤ)
  · lift k to ℕ using (by omega)
    by_contra hne
    have hle := Finset.le_max' S k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩)
    omega
  · exact Q.coeff_eq_zero_of_gt_orderBound (by omega)

private lemma coeff_mul_top_of_isMonicDiffOp {Q P : PseudoDiffOp K σ} {d m : ℕ}
    (hQ : ∀ k > (d : ℤ), Q.coeff k = 0) (hP : IsMonicDiffOp P m) :
    (Q * P).coeff ((d : ℤ) + (m : ℤ)) = Q.coeff d := by
  rw [coeff_mul_eq_sum_Icc Q P ((d : ℤ) + (m : ℤ)) (d : ℤ) (m : ℤ) hQ hP.2.2,
    show ((d : ℤ) + (m : ℤ)) - (m : ℤ) = (d : ℤ) by omega, Finset.Icc_self,
    Finset.sum_singleton, add_sub_cancel_left, hP.2.1, map_one, mul_one]

/-- Whenever $W_m^\Delta(f) \neq 0$, the cofactor-ratio coefficients `gaugeMinorCoeff σ f` of
$T_m^{-1}$ are linearly independent over the fixed subfield $K^\sigma$. -/
theorem linearIndependent_gaugeMinorCoeff {m : ℕ} (f : Fin m → K) (hf : wronskian σ f ≠ 0) :
    LinearIndependent ((σ : K →+* K).eqLocusField (RingHom.id K)) (gaugeMinorCoeff σ f) := by
  let F := (σ : K →+* K).eqLocusField (RingHom.id K)
  cases m with
  | zero => exact linearIndependent_empty_type
  | succ n =>
    by_contra hnot
    rw [Fintype.linearIndependent_iff] at hnot
    push Not at hnot
    obtain ⟨c, hc0, j₀, hj₀⟩ := hnot
    let α : Fin (n + 1) → K := fun j ↦ algebraMap F K ((c j₀)⁻¹ * c j)
    have hα_fix : ∀ j, σ (α j) = α j := fun j ↦ ((c j₀)⁻¹ * c j).2
    have hα_j0 : α j₀ = 1 := by dsimp [α]; rw [inv_mul_cancel₀ hj₀, map_one]
    have hα_sum : ∑ j : Fin (n + 1), α j * gaugeMinorCoeff σ f j = 0 := by
      have h1 : ∑ j : Fin (n + 1), α j * gaugeMinorCoeff σ f j =
          algebraMap F K (c j₀)⁻¹ * ∑ j : Fin (n + 1), (c j) • gaugeMinorCoeff σ f j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [α, map_mul, Algebra.smul_def]; ring
      rw [h1, hc0, mul_zero]
    let q' : Fin n → K := fun k ↦ f (j₀.succAbove k) - α (j₀.succAbove k) * f j₀
    have hq'_li : LinearIndependent F q' := by
      rw [Fintype.linearIndependent_iff]
      intro β hβ
      let γ : Fin (n + 1) → F :=
        j₀.insertNth (-∑ k : Fin n, β k * ((c j₀)⁻¹ * c (j₀.succAbove k))) β
      have hγ_sum : ∑ j : Fin (n + 1), γ j • f j = 0 := by
        rw [Fin.sum_univ_succAbove _ j₀]
        simp only [γ, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, neg_smul,
          Finset.sum_smul]
        simp only [q', Algebra.smul_def, mul_sub, Finset.sum_sub_distrib, α, map_mul, mul_assoc]
          at hβ
        rw [add_comm, ← sub_eq_add_neg]
        simpa [Algebra.smul_def, map_mul, mul_assoc] using hβ
      have hγ0 := Fintype.linearIndependent_iff.mp
        ((wronskian_ne_zero_iff_linearIndependent σ f).mp hf) γ hγ_sum
      intro k; simpa [γ] using hγ0 (j₀.succAbove k)
    have hq' : wronskian σ q' ≠ 0 :=
      (wronskian_ne_zero_iff_linearIndependent σ q').mpr hq'_li
    let T' := gaugeOp σ q'
    have hT'_monic : IsMonicDiffOp T' n := isMonicDiffOp_gaugeOp σ q' hq'
    have hT'_eval : ∀ j : Fin (n + 1), T'.eval (f j) = α j * T'.eval (f j₀) := by
      intro j
      by_cases hj : j = j₀
      · subst hj; rw [hα_j0, one_mul]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        have h0 := eval_gaugeOp_self σ q' hq' k
        dsimp only [q'] at h0
        rw [eval_sub_arg, eval_const_mul T' (hα_fix (j₀.succAbove k)) (f j₀), sub_eq_zero] at h0
        exact h0
    have hQ_neg : (T' * gaugeOpInv σ f).negPart = 0 := by
      rw [gaugeOpInv_eq_sum σ f hf, negPart_mul_sum_deltaInv_mul σ hT'_monic.1]
      have hterm : ∀ j : Fin (n + 1),
          ofCoeff (T'.eval (f j)) * deltaInv (σ := σ) * ofCoeff (gaugeMinorCoeff σ f j) =
            ofCoeff (T'.eval (f j₀)) * deltaInv (σ := σ) *
              ofCoeff (α j * gaugeMinorCoeff σ f j) := by
        intro j
        rw [hT'_eval j, mul_comm (α j), RingHom.map_mul,
          mul_assoc (ofCoeff (T'.eval (f j₀))), ← deltaInv_mul_ofCoeff_of_fix (hα_fix j),
          ← mul_assoc (ofCoeff (T'.eval (f j₀))),
          mul_assoc (ofCoeff (T'.eval (f j₀)) * deltaInv), ← RingHom.map_mul]
      simp_rw [hterm]; rw [← Finset.mul_sum, ← map_sum, hα_sum, map_zero, mul_zero]
    let Q := T' * gaugeOpInv σ f
    have hQ_prod : Q * gaugeOp σ f = T' := by
      dsimp [Q]; rw [mul_assoc, gaugeOpInv_mul_gaugeOp σ f hf, mul_one]
    have hQ_ne : Q ≠ 0 := by
      intro hQ0
      have hT0 : T' = 0 := by rw [← hQ_prod, hQ0, zero_mul]
      have hc := congrArg (fun P : PseudoDiffOp K σ ↦ P.coeff n) hT0
      rw [hT'_monic.2.1, coeff_zero] at hc; exact one_ne_zero hc
    obtain ⟨d, hd_ne, hd_gt⟩ :=
      exists_top_nonzero_coeff_of_isPureDiff σ (negPart_eq_zero_iff.mp hQ_neg) hQ_ne
    have htop := coeff_mul_top_of_isMonicDiffOp σ hd_gt (isMonicDiffOp_gaugeOp σ f hf)
    rw [hQ_prod, hT'_monic.2.2 ((d : ℤ) + ((n + 1 : ℕ) : ℤ)) (by omega)] at htop
    exact hd_ne htop.symm

/-- Nonvanishing $\Delta$-Wronskian of the cofactor coefficients `gaugeMinorCoeff σ f`. -/
theorem wronskian_gaugeMinorCoeff_ne_zero {m : ℕ} (f : Fin m → K) (hf : wronskian σ f ≠ 0) :
    wronskian σ (gaugeMinorCoeff σ f) ≠ 0 :=
  (wronskian_ne_zero_iff_linearIndependent σ (gaugeMinorCoeff σ f)).mpr
    (linearIndependent_gaugeMinorCoeff σ f hf)

end CofactorLinearIndependence

end PseudoDiffOp

section MainTheorem

open PseudoDiffOp

variable {K : Type*} [Field K] (σ : K ≃+* K)

/-- Power conjugation formula
$(T_m \circ \Delta \circ T_m^{-1})^k = T_m \circ \Delta^k \circ T_m^{-1}$
whenever $W_m^\Delta(f) \neq 0$. -/
theorem gaugeOp_mul_delta_mul_gaugeOpInv_pow {m : ℕ} (f : Fin m → K) (hf : wronskian σ f ≠ 0)
    (k : ℕ) :
    (gaugeOp σ f * delta * gaugeOpInv σ f) ^ k =
      gaugeOp σ f * delta ^ k * gaugeOpInv σ f := by
  induction k with
  | zero => rw [pow_zero, pow_zero, mul_one, gaugeOp_mul_gaugeOpInv σ f hf]
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]
    calc
      (gaugeOp σ f * delta ^ k * gaugeOpInv σ f) * (gaugeOp σ f * delta * gaugeOpInv σ f)
        = gaugeOp σ f * delta ^ k * (gaugeOpInv σ f * gaugeOp σ f) * delta * gaugeOpInv σ f := by
            simp only [mul_assoc]
      _ = gaugeOp σ f * delta ^ k * 1 * delta * gaugeOpInv σ f := by
            rw [gaugeOpInv_mul_gaugeOp σ f hf]
      _ = gaugeOp σ f * (delta ^ k * delta) * gaugeOpInv σ f := by
            simp only [mul_one, mul_assoc]

/-- Negative-part formula for the gauge-generated Lax operator
$L = T_m \circ \Delta \circ T_m^{-1}$:
$$(L^k)_- = \sum_{j=1}^m T_m(\Delta^k f_j) \circ \Delta^{-1} \circ b_j.$$ -/
theorem negPart_gaugeLax_pow {m : ℕ} (f : Fin m → K) (hf : wronskian σ f ≠ 0) (k : ℕ) :
    ((gaugeOp σ f * delta * gaugeOpInv σ f) ^ k).negPart =
      ∑ j : Fin m,
        ofCoeff (gaugeEval σ f ((fwdDiff σ)^[k] (f j))) *
          deltaInv * ofCoeff (gaugeMinorCoeff σ f j) := by
  rw [gaugeOp_mul_delta_mul_gaugeOpInv_pow σ f hf k,
    negPart_gaugeOp_mul_delta_pow_mul_gaugeOpInv σ f hf k]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [eval_gaugeOp σ f hf]

private lemma exists_subtuple_linearIndependent_span {F V : Type*} [Field F] [Field V]
    [Algebra F V] (m : ℕ) (v : Fin m → V) :
    ∃ (d : ℕ) (idx : Fin d → Fin m),
      d ≤ m ∧ LinearIndependent F (v ∘ idx) ∧
        ∀ j : Fin m, v j ∈ Submodule.span F (Set.range (v ∘ idx)) := by
  induction m with
  | zero => exact ⟨0, Fin.elim0, le_rfl, linearIndependent_empty_type, fun j ↦ Fin.elim0 j⟩
  | succ m ih =>
    let vInit : Fin m → V := fun j ↦ v j.castSucc
    obtain ⟨d₀, idx₀, hd₀, hli₀, hspan₀⟩ := ih vInit
    by_cases hmem : v (Fin.last m) ∈ Submodule.span F (Set.range (vInit ∘ idx₀))
    · refine ⟨d₀, Fin.castSucc ∘ idx₀, Nat.le_succ_of_le hd₀, hli₀, fun j ↦ ?_⟩
      refine Fin.lastCases (by simpa [Function.comp_def, vInit] using hmem)
        (fun i ↦ by simpa [Function.comp_def, vInit] using hspan₀ i) j
    · refine ⟨d₀ + 1, Fin.snoc (Fin.castSucc ∘ idx₀) (Fin.last m), Nat.succ_le_succ hd₀, ?_, ?_⟩
      · have hsnoc : v ∘ Fin.snoc (Fin.castSucc ∘ idx₀) (Fin.last m) =
            Fin.snoc (vInit ∘ idx₀) (v (Fin.last m)) := by
          ext t; refine Fin.lastCases ?_ (fun s ↦ ?_) t <;> simp [vInit]
        rw [hsnoc]; exact linearIndependent_snoc_of_not_mem_span hli₀ hmem
      · intro j
        refine Fin.lastCases (Submodule.subset_span ⟨Fin.last d₀, by simp⟩) (fun i ↦ ?_) j
        refine Submodule.span_mono ?_ (hspan₀ i)
        rintro x ⟨s, rfl⟩; exact ⟨s.castSucc, by simp [vInit]⟩

private lemma exists_ordered_subtuple_of_injective {m r : ℕ} {idx : Fin r → Fin m}
    (hinj : Function.Injective idx) :
    ∃ (idx' : Fin r → Fin m) (τ : Fin r → Fin r),
      StrictMono idx' ∧ Function.Injective τ ∧ idx' = idx ∘ τ := by
  let S : Finset (Fin m) := Finset.univ.image idx
  have hcard : S.card = r := by
    rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_fin]
  let e : Fin r ↪o Fin m := S.orderEmbOfFin hcard
  have hτ : ∀ s : Fin r, ∃ t : Fin r, idx t = e s := fun s ↦ by
    rcases Finset.mem_image.mp (Finset.orderEmbOfFin_mem S hcard s) with ⟨t, _, ht⟩
    exact ⟨t, ht⟩
  choose τ hτ_eq using hτ
  refine ⟨e, τ, e.strictMono, ?_, funext fun s ↦ (hτ_eq s).symm⟩
  intro s₁ s₂ hs; apply e.injective; rw [← hτ_eq s₁, ← hτ_eq s₂, hs]

/-- Equivalence between vanishing on all $(M + 1)$-tuples and on strictly increasing
$(M + 1)$-tuples for any family $u : \mathrm{Fin}\, m \to K$. -/
theorem wronskian_strictMono_iff_all {m M : ℕ} (u : Fin m → K) :
    (∀ idx : Fin (M + 1) → Fin m, StrictMono idx →
      wronskian σ (fun s ↦ u (idx s)) = 0) ↔
    (∀ idx : Fin (M + 1) → Fin m, wronskian σ (fun s ↦ u (idx s)) = 0) := by
  refine ⟨fun hmono idx ↦ ?_, fun hall idx _ ↦ hall idx⟩
  by_contra hne
  have hli := (wronskian_ne_zero_iff_linearIndependent σ (fun s ↦ u (idx s))).mp hne
  have hinj_idx : Function.Injective idx := fun s₁ s₂ heq ↦ by
    by_contra hs; exact hne (wronskian_eq_zero_of_eq σ hs (by simp [heq]))
  obtain ⟨idx', τ, hstrict, hinj_τ, hcomp⟩ := exists_ordered_subtuple_of_injective hinj_idx
  have hli' : LinearIndependent ((σ : K →+* K).eqLocusField (RingHom.id K))
      (fun s ↦ u (idx' s)) := by rw [hcomp]; exact hli.comp τ hinj_τ
  exact ((wronskian_ne_zero_iff_linearIndependent σ (fun s ↦ u (idx' s))).mpr hli')
    (hmono idx' hstrict)

/-- Equivalence between vanishing of augmented Wronskians on all $(M + 1)$-tuples and on strictly
increasing $(M + 1)$-tuples when $W_m^\Delta(f) \neq 0$. -/
theorem wronskian_append_strictMono_iff_all {m M : ℕ} (f : Fin m → K) (hf : wronskian σ f ≠ 0)
    (u : Fin m → K) :
    (∀ idx : Fin (M + 1) → Fin m, StrictMono idx →
      wronskian σ (Fin.append f (fun s ↦ u (idx s))) = 0) ↔
    (∀ idx : Fin (M + 1) → Fin m,
      wronskian σ (Fin.append f (fun s ↦ u (idx s))) = 0) := by
  simp_rw [wronskian_append_eq_zero_iff σ f hf]
  exact wronskian_strictMono_iff_all σ (fun j ↦ gaugeEval σ f (u j))

private lemma sum_ofCoeff_sum_mul_deltaInv_mul {m n : ℕ}
    (c : Fin m → Fin n → ((σ : K →+* K).eqLocusField (RingHom.id K)))
    (a : Fin n → K) (b : Fin m → K) :
    ∑ i : Fin m,
        ofCoeff (∑ t : Fin n, algebraMap _ K (c i t) * a t) * deltaInv (σ := σ) *
          ofCoeff (b i) =
      ∑ t : Fin n,
        ofCoeff (a t) * deltaInv (σ := σ) *
          ofCoeff (∑ i : Fin m, algebraMap _ K (c i t) * b i) := by
  calc
    ∑ i : Fin m,
        ofCoeff (∑ t : Fin n, algebraMap _ K (c i t) * a t) * deltaInv (σ := σ) *
          ofCoeff (b i)
      = ∑ i : Fin m, ∑ t : Fin n,
          ofCoeff (algebraMap _ K (c i t) * a t) * deltaInv (σ := σ) * ofCoeff (b i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_sum, Finset.sum_mul, Finset.sum_mul]
    _ = ∑ t : Fin n, ∑ i : Fin m,
          ofCoeff (a t) * deltaInv (σ := σ) * ofCoeff (algebraMap _ K (c i t) * b i) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          have hfix : σ (algebraMap _ K (c i t)) = algebraMap _ K (c i t) := (c i t).2
          rw [mul_comm (algebraMap _ K (c i t)) (a t), RingHom.map_mul,
            mul_assoc (ofCoeff (a t)), ← deltaInv_mul_ofCoeff_of_fix hfix,
            ← mul_assoc (ofCoeff (a t)), mul_assoc (ofCoeff (a t) * deltaInv),
            ← RingHom.map_mul]
    _ = ∑ t : Fin n,
          ofCoeff (a t) * deltaInv (σ := σ) *
            ofCoeff (∑ i : Fin m, algebraMap _ K (c i t) * b i) := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [← Finset.mul_sum, ← map_sum]

/-- **Wronskian reduction criterion**:
for any difference field $(K, \sigma)$, $m, M, k \in \mathbb{N}$, and generating tuple
$f : \mathrm{Fin}\, m \to K$ with $W_m^\Delta(f) \neq 0$, setting
$L = T_m \circ \Delta \circ T_m^{-1}$, the following three statements are equivalent:
1. $L$ satisfies the $M$-component $k$-constraint
   $(L^k)_- = \sum_{i=1}^M q_i \circ \Delta^{-1} \circ r_i$;
2. $W_{m+M+1}^\Delta(f_1, \dots, f_m, \Delta^k f_{i_1}, \dots, \Delta^k f_{i_{M+1}}) = 0$
   for all strictly increasing $0 \le i_1 < \dots < i_{M+1} < m$;
3. $W_{M+1}^\Delta(T_m(\Delta^k f_{i_1}), \dots, T_m(\Delta^k f_{i_{M+1}})) = 0$
   for all strictly increasing $0 \le i_1 < \dots < i_{M+1} < m$. -/
theorem cdKP_wronskian_criterion {m M k : ℕ} (f : Fin m → K) (hf : wronskian σ f ≠ 0) :
    ((∃ q r : Fin M → K,
        ((gaugeOp σ f * delta * gaugeOpInv σ f) ^ k).negPart =
          ∑ i : Fin M, ofCoeff (q i) * deltaInv * ofCoeff (r i)) ↔
      (∀ idx : Fin (M + 1) → Fin m, StrictMono idx →
        wronskian σ (Fin.append f (fun s ↦ (fwdDiff σ)^[k] (f (idx s)))) = 0)) ∧
    ((∀ idx : Fin (M + 1) → Fin m, StrictMono idx →
        wronskian σ (Fin.append f (fun s ↦ (fwdDiff σ)^[k] (f (idx s)))) = 0) ↔
      (∀ idx : Fin (M + 1) → Fin m, StrictMono idx →
        wronskian σ (fun s ↦ gaugeEval σ f ((fwdDiff σ)^[k] (f (idx s)))) = 0)) := by
  let F := (σ : K →+* K).eqLocusField (RingHom.id K)
  let L := gaugeOp σ f * delta * gaugeOpInv σ f
  let v : Fin m → K := fun j ↦ gaugeEval σ f ((fwdDiff σ)^[k] (f j))
  let g : Fin m → K := gaugeMinorCoeff σ f
  have hbc :
      (∀ idx : Fin (M + 1) → Fin m, StrictMono idx →
        wronskian σ (Fin.append f (fun s ↦ (fwdDiff σ)^[k] (f (idx s)))) = 0) ↔
      (∀ idx : Fin (M + 1) → Fin m, StrictMono idx →
        wronskian σ (fun s ↦ v (idx s)) = 0) := by
    simp_rw [wronskian_append_eq_zero_iff σ f hf]; rfl
  refine ⟨⟨fun ⟨q, r, hqr⟩ ↦ ?_, fun hmono ↦ ?_⟩, hbc⟩
  · rw [hbc]; intro idx _
    obtain ⟨d, idx_q, hd, hli_q, hspan_q⟩ := exists_subtuple_linearIndependent_span (F := F) M q
    let q' : Fin d → K := q ∘ idx_q
    have hq' : wronskian σ q' ≠ 0 := (wronskian_ne_zero_iff_linearIndependent σ q').mpr hli_q
    have hcoeff_q :
        ∀ i : Fin M, ∃ α : Fin d → F, q i = ∑ t : Fin d, algebraMap F K (α t) * q' t := fun i ↦ by
      obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp (hspan_q i)
      exact ⟨α, by simpa [Algebra.smul_def, q'] using hα.symm⟩
    choose α hα using hcoeff_q
    let r' : Fin d → K := fun t ↦ ∑ i : Fin M, algebraMap F K (α i t) * r i
    have hL_q' : (L ^ k).negPart = ∑ t : Fin d, ofCoeff (q' t) * deltaInv * ofCoeff (r' t) := by
      rw [hqr, (Finset.sum_congr rfl fun i _ ↦ by rw [hα i])]
      exact sum_ofCoeff_sum_mul_deltaInv_mul σ α q' r
    let A := gaugeOp σ q'
    have hA_monic : IsMonicDiffOp A d := isMonicDiffOp_gaugeOp σ q' hq'
    have hA_neg0 : (A * (L ^ k).negPart).negPart = 0 := by
      rw [hL_q', negPart_mul_sum_deltaInv_mul σ hA_monic.1]
      exact Finset.sum_eq_zero fun t _ ↦ by
        rw [eval_gaugeOp_self σ q' hq' t, map_zero, zero_mul, zero_mul]
    rw [negPart_gaugeLax_pow σ f hf k, negPart_mul_sum_deltaInv_mul σ hA_monic.1] at hA_neg0
    have hAv0 : ∀ j : Fin m, A.eval (v j) = 0 :=
      eq_zero_of_sum_ofCoeff_mul_deltaInv_mul_eq_zero_left σ _ g
        (wronskian_gaugeMinorCoeff_ne_zero σ f hf) hA_neg0
    by_contra hne
    have hli_sub : LinearIndependent F
        (fun s : Fin (M + 1) ↦ (⟨v (idx s), hAv0 (idx s)⟩ : evalKer σ A)) :=
      LinearIndependent.of_comp (evalKer σ A).subtype
        ((wronskian_ne_zero_iff_linearIndependent σ (fun s ↦ v (idx s))).mp hne)
    have hcard : ((M + 1 : ℕ) : Cardinal) ≤ Module.rank F (evalKer σ A) := by
      simpa using hli_sub.cardinal_lift_le_rank
    have hlt : (d : Cardinal) < ((M + 1 : ℕ) : Cardinal) := by
      exact_mod_cast Nat.lt_succ_of_le hd
    exact absurd (hlt.trans_le (hcard.trans (rank_evalKer_le σ hA_monic))) (lt_irrefl _)
  · rw [hbc, wronskian_strictMono_iff_all] at hmono
    obtain ⟨d, idx_v, _, hli_v, hspan_v⟩ := exists_subtuple_linearIndependent_span (F := F) m v
    let q₀ : Fin d → K := v ∘ idx_v
    have hd_le_M : d ≤ M := by
      by_contra hgt
      have hM1 : M + 1 ≤ d := by omega
      let idx' : Fin (M + 1) → Fin m := idx_v ∘ Fin.castLE hM1
      exact ((wronskian_ne_zero_iff_linearIndependent σ (fun s ↦ v (idx' s))).mpr
        (hli_v.comp (Fin.castLE hM1) (Fin.castLE_injective hM1))) (hmono idx')
    have hcoeff_v :
        ∀ j : Fin m, ∃ c : Fin d → F, v j = ∑ t : Fin d, algebraMap F K (c t) * q₀ t := fun j ↦ by
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp (hspan_v j)
      exact ⟨c, by simpa [Algebra.smul_def, q₀] using hc.symm⟩
    choose c hc using hcoeff_v
    let q : Fin M → K := fun i ↦ if h : i.val < d then q₀ ⟨i.val, h⟩ else 0
    let r : Fin M → K := fun i ↦
      if h : i.val < d then ∑ j : Fin m, algebraMap F K (c j ⟨i.val, h⟩) * g j else 0
    refine ⟨q, r, ?_⟩
    rw [negPart_gaugeLax_pow σ f hf k]
    have hsplit_sum :
        ∑ i : Fin M, ofCoeff (q i) * deltaInv (σ := σ) * ofCoeff (r i) =
        ∑ t : Fin d, ofCoeff (q₀ t) * deltaInv (σ := σ) *
          ofCoeff (∑ j : Fin m, algebraMap F K (c j t) * g j) := by
      have himg :
          ∑ t : Fin d, ofCoeff (q (t.castLE hd_le_M)) * deltaInv (σ := σ) *
            ofCoeff (r (t.castLE hd_le_M)) =
          ∑ i ∈ Finset.univ.image (Fin.castLE hd_le_M),
            ofCoeff (q i) * deltaInv (σ := σ) * ofCoeff (r i) := by
        symm
        exact Finset.sum_image fun _ _ _ _ hab ↦ Fin.castLE_injective hd_le_M hab
      have hsub :
          ∑ i ∈ Finset.univ.image (Fin.castLE hd_le_M),
            ofCoeff (q i) * deltaInv (σ := σ) * ofCoeff (r i) =
          ∑ i : Fin M, ofCoeff (q i) * deltaInv (σ := σ) * ofCoeff (r i) := by
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
        have hnot : ¬ i.val < d := fun hlt ↦
          hi (Finset.mem_image.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp [q, hnot]
      rw [← hsub, ← himg]; refine Finset.sum_congr rfl fun t _ ↦ ?_; simp [q, r, t.isLt]
    rw [hsplit_sum, ← sum_ofCoeff_sum_mul_deltaInv_mul σ c q₀ g]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← hc j]

/-- Unordered version of the Wronskian reduction criterion, quantifying over all maps
`idx : Fin (M + 1) → Fin m`. -/
theorem cdKP_wronskian_criterion_all {m M k : ℕ} (f : Fin m → K) (hf : wronskian σ f ≠ 0) :
    ((∃ q r : Fin M → K,
        ((gaugeOp σ f * delta * gaugeOpInv σ f) ^ k).negPart =
          ∑ i : Fin M, ofCoeff (q i) * deltaInv * ofCoeff (r i)) ↔
      (∀ idx : Fin (M + 1) → Fin m,
        wronskian σ (Fin.append f (fun s ↦ (fwdDiff σ)^[k] (f (idx s)))) = 0)) ∧
    ((∀ idx : Fin (M + 1) → Fin m,
        wronskian σ (Fin.append f (fun s ↦ (fwdDiff σ)^[k] (f (idx s)))) = 0) ↔
      (∀ idx : Fin (M + 1) → Fin m,
        wronskian σ (fun s ↦ gaugeEval σ f ((fwdDiff σ)^[k] (f (idx s)))) = 0)) := by
  have hmain := cdKP_wronskian_criterion (M := M) (k := k) σ f hf
  have h1 := wronskian_append_strictMono_iff_all (M := M) σ f hf (fun j ↦ (fwdDiff σ)^[k] (f j))
  have h2 := wronskian_strictMono_iff_all (M := M) σ
    (fun j ↦ gaugeEval σ f ((fwdDiff σ)^[k] (f j)))
  exact ⟨hmain.1.trans h1, h1.symm.trans (hmain.2.trans h2)⟩

/-- Unconditional $M = m$ case of the Wronskian reduction criterion: for every
$m, k \in \mathbb{N}$, $L = T_m \circ \Delta \circ T_m^{-1}$ is $m$-component $k$-constrained and
all three equivalent conditions hold (including $M \ge m$). -/
theorem cdKP_wronskian_criterion_self {m k : ℕ} (f : Fin m → K) (hf : wronskian σ f ≠ 0) :
    (∃ q r : Fin m → K,
      ((gaugeOp σ f * delta * gaugeOpInv σ f) ^ k).negPart =
        ∑ i : Fin m, ofCoeff (q i) * deltaInv * ofCoeff (r i)) ∧
    (∀ idx : Fin (m + 1) → Fin m,
      wronskian σ (Fin.append f (fun s ↦ (fwdDiff σ)^[k] (f (idx s)))) = 0) ∧
    (∀ idx : Fin (m + 1) → Fin m,
      wronskian σ (fun s ↦ gaugeEval σ f ((fwdDiff σ)^[k] (f (idx s)))) = 0) := by
  have h1 :
      ∃ q r : Fin m → K,
        ((gaugeOp σ f * delta * gaugeOpInv σ f) ^ k).negPart =
          ∑ i : Fin m, ofCoeff (q i) * deltaInv * ofCoeff (r i) :=
    ⟨fun j ↦ gaugeEval σ f ((fwdDiff σ)^[k] (f j)), gaugeMinorCoeff σ f,
      negPart_gaugeLax_pow σ f hf k⟩
  have hcrit := cdKP_wronskian_criterion_all (M := m) (k := k) σ f hf
  exact ⟨h1, hcrit.1.mp h1, hcrit.2.mp (hcrit.1.mp h1)⟩

/-- Free-operator boundary case: when $m = 0$ ($\tau_\Delta = 1$), $T_0 = 1$, the Lax operator
reduces to the free difference operator $L = \Delta$, and $(L^k)_- = 0$ for every
$k \in \mathbb{N}$. -/
theorem cdKP_free_operator (f : Fin 0 → K) (k : ℕ) :
    wronskian σ f = 1 ∧
      gaugeOp σ f = 1 ∧
      gaugeOpInv σ f = 1 ∧
      gaugeOp σ f * delta * gaugeOpInv σ f = delta ∧
      ((gaugeOp σ f * delta * gaugeOpInv σ f) ^ k).negPart = 0 := by
  refine ⟨wronskian_empty σ f, gaugeOp_zero σ f, gaugeOpInv_zero σ f, ?_, ?_⟩
  · rw [gaugeOp_zero, gaugeOpInv_zero, one_mul, mul_one]
  · rw [gaugeOp_zero, gaugeOpInv_zero, one_mul, mul_one]
    exact negPart_eq_zero_iff.mpr (isPureDiff_pow isPureDiff_delta k)

private noncomputable def threeModeShiftR :
    MvPolynomial (Fin 3) ℚ ≃+* MvPolynomial (Fin 3) ℚ :=
  let c : Fin 3 → ℚ := ![2, 3, 4]
  let fwd : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] MvPolynomial (Fin 3) ℚ :=
    MvPolynomial.aeval fun i ↦ MvPolynomial.C (c i) * MvPolynomial.X i
  let bwd : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] MvPolynomial (Fin 3) ℚ :=
    MvPolynomial.aeval fun i ↦ MvPolynomial.C (c i)⁻¹ * MvPolynomial.X i
  { toFun := fwd, invFun := bwd, map_mul' := fwd.map_mul', map_add' := fwd.map_add'
    left_inv := fun p ↦ by
      have h : bwd.comp fwd = AlgHom.id ℚ (MvPolynomial (Fin 3) ℚ) := by
        apply MvPolynomial.algHom_ext; intro i
        fin_cases i <;>
          · simp only [AlgHom.comp_apply, AlgHom.id_apply, fwd, bwd, MvPolynomial.aeval_X,
              map_mul, MvPolynomial.aeval_C, c]
            rw [show (algebraMap ℚ (MvPolynomial (Fin 3) ℚ)) = MvPolynomial.C from rfl,
              ← mul_assoc, ← map_mul]; norm_num
      exact AlgHom.congr_fun h p
    right_inv := fun p ↦ by
      have h : fwd.comp bwd = AlgHom.id ℚ (MvPolynomial (Fin 3) ℚ) := by
        apply MvPolynomial.algHom_ext; intro i
        fin_cases i <;>
          · simp only [AlgHom.comp_apply, AlgHom.id_apply, fwd, bwd, MvPolynomial.aeval_X,
              map_mul, MvPolynomial.aeval_C, c]
            rw [show (algebraMap ℚ (MvPolynomial (Fin 3) ℚ)) = MvPolynomial.C from rfl,
              ← mul_assoc, ← map_mul]; norm_num
      exact AlgHom.congr_fun h p }

private lemma threeModeShiftR_X (i : Fin 3) :
    threeModeShiftR (MvPolynomial.X i) =
      MvPolynomial.C ((![2, 3, 4] : Fin 3 → ℚ) i) * MvPolynomial.X i := by
  change (MvPolynomial.aeval (fun j : Fin 3 ↦
    MvPolynomial.C ((![2, 3, 4] : Fin 3 → ℚ) j) * MvPolynomial.X j)) (MvPolynomial.X i) = _
  exact MvPolynomial.aeval_X _ i

/-- **Intended-domain non-vacuity and sharpness witness**: over the three-mode exponential-shift
difference field $K = \mathrm{Frac}(\mathbb{Q}[X_0, X_1, X_2])$ with
$\sigma(X_i) = (i + 2) X_i$, the two-component family $f = (X_0 + X_1, X_1 + X_2)$ satisfies:
1. $W_2^\Delta(f) \neq 0$ (non-degenerate 2-channel gauge operator $T_2$);
2. $L_- \neq 0$ for $L = T_2 \circ \Delta \circ T_2^{-1}$ (no 0-component reduction);
3. genuine 1-component reduction at $k = 1, M = 1$;
4. $M = m = 2$ $k$-constrained satisfiability. -/
theorem cdKP_wronskian_reduction_nonvacuous :
    ∃ (K : Type) (_instField : Field K) (σ : K ≃+* K) (f : Fin 2 → K),
      wronskian σ f ≠ 0 ∧
      (gaugeOp σ f * delta * gaugeOpInv σ f).negPart ≠ 0 ∧
      (∃ q r : Fin 1 → K,
        ((gaugeOp σ f * delta * gaugeOpInv σ f) ^ 1).negPart =
          ∑ i : Fin 1, ofCoeff (q i) * deltaInv * ofCoeff (r i)) ∧
      (∃ q r : Fin 2 → K,
        ((gaugeOp σ f * delta * gaugeOpInv σ f) ^ 1).negPart =
          ∑ i : Fin 2, ofCoeff (q i) * deltaInv * ofCoeff (r i)) := by
  let R := MvPolynomial (Fin 3) ℚ
  let K := FractionRing R
  let σ : K ≃+* K := IsFractionRing.ringEquivOfRingEquiv (K := K) (L := K) threeModeShiftR
  let ι : R →+* K := algebraMap R K
  let x : Fin 3 → K := fun i ↦ ι (MvPolynomial.X i)
  have hσ_x : ∀ i : Fin 3, σ (x i) = ((i.val + 2 : ℕ) : K) * x i := fun i ↦ by
    change IsFractionRing.ringEquivOfRingEquiv (K := K) (L := K) threeModeShiftR
      (ι (MvPolynomial.X i)) = _
    rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    have hact : threeModeShiftR (MvPolynomial.X i) =
        ((i.val + 2 : ℕ) : R) * MvPolynomial.X i := by
      rw [threeModeShiftR_X]
      have hrat : (![2, 3, 4] : Fin 3 → ℚ) i = ((i.val + 2 : ℕ) : ℚ) := by
        fin_cases i <;> norm_num
      rw [hrat, map_natCast (MvPolynomial.C : ℚ →+* R)]
    rw [hact, map_mul, map_natCast]
  have hσ_x0 : σ (x 0) = 2 * x 0 := by simpa using hσ_x 0
  have hσ_x1 : σ (x 1) = 3 * x 1 := by simpa using hσ_x 1
  have hσ_x2 : σ (x 2) = 4 * x 2 := by simpa using hσ_x 2
  have hΔ0 : fwdDiff σ (x 0) = x 0 := by rw [fwdDiff_def, hσ_x0]; ring
  have hΔ1 : fwdDiff σ (x 1) = 2 * x 1 := by rw [fwdDiff_def, hσ_x1]; ring
  have hΔ2 : fwdDiff σ (x 2) = 3 * x 2 := by rw [fwdDiff_def, hσ_x2]; ring
  let f : Fin 2 → K := ![x 0 + x 1, x 1 + x 2]
  have hf0 : f 0 = x 0 + x 1 := rfl
  have hf1 : f 1 = x 1 + x 2 := rfl
  have hΔf0 : fwdDiff σ (f 0) = x 0 + 2 * x 1 := by rw [hf0, fwdDiff_add, hΔ0, hΔ1]
  have hΔf1 : fwdDiff σ (f 1) = 2 * x 1 + 3 * x 2 := by rw [hf1, fwdDiff_add, hΔ1, hΔ2]
  have hw_eq : wronskian σ f = x 0 * x 1 + 2 * x 0 * x 2 + x 1 * x 2 := by
    rw [wronskian_fin_two, hΔf0, hΔf1, hf0, hf1]; ring
  have hinj : Function.Injective ι := IsFractionRing.injective R K
  have hw_ne : wronskian σ f ≠ 0 := by
    rw [hw_eq]; intro h0
    have hev := congrArg (MvPolynomial.eval ![1, 1, 0]) (hinj (show ι (MvPolynomial.X 0 *
      MvPolynomial.X 1 + 2 * MvPolynomial.X 0 * MvPolynomial.X 2 +
      MvPolynomial.X 1 * MvPolynomial.X 2) = ι 0 by
        simpa [ι, x, map_add, map_mul, map_ofNat, map_zero] using h0))
    simp at hev
  have hred1 : ∃ q r : Fin 1 → K,
      ((gaugeOp σ f * delta * gaugeOpInv σ f) ^ 1).negPart =
        ∑ i : Fin 1, ofCoeff (q i) * deltaInv * ofCoeff (r i) := by
    refine (cdKP_wronskian_criterion (M := 1) (k := 1) σ f hw_ne).1.mpr fun idx hmono ↦ ?_
    have hidx0 : idx 0 = 0 := by have := hmono (show (0 : Fin 2) < 1 by decide); omega
    have hidx1 : idx 1 = 1 := by have := hmono (show (0 : Fin 2) < 1 by decide); omega
    by_contra hne
    have hli := (wronskian_ne_zero_iff_linearIndependent σ
      (Fin.append f (fun s ↦ (fwdDiff σ)^[1] (f (idx s))))).mp hne
    let F := (σ : K →+* K).eqLocusField (RingHom.id K)
    let c : Fin 4 → F := ![-1, -3, 1, 1]
    have hsum : ∑ i : Fin 4, c i • Fin.append f (fun s ↦ (fwdDiff σ)^[1] (f (idx s))) i = 0 := by
      rw [Fin.sum_univ_four]
      have ha0 : Fin.append f (fun s ↦ (fwdDiff σ)^[1] (f (idx s))) 0 = f 0 := rfl
      have ha1 : Fin.append f (fun s ↦ (fwdDiff σ)^[1] (f (idx s))) 1 = f 1 := rfl
      have ha2 : Fin.append f (fun s ↦ (fwdDiff σ)^[1] (f (idx s))) 2 = fwdDiff σ (f 0) := by
        change (fwdDiff σ)^[1] (f (idx 0)) = fwdDiff σ (f 0); rw [hidx0, Function.iterate_one]
      have ha3 : Fin.append f (fun s ↦ (fwdDiff σ)^[1] (f (idx s))) 3 = fwdDiff σ (f 1) := by
        change (fwdDiff σ)^[1] (f (idx 1)) = fwdDiff σ (f 1); rw [hidx1, Function.iterate_one]
      rw [ha0, ha1, ha2, ha3, hΔf0, hΔf1, hf0, hf1]
      simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Algebra.smul_def, map_neg, map_one, map_ofNat]
      ring
    have hc0 := Fintype.linearIndependent_iff.mp hli c hsum 2; simp [c] at hc0
  have hneg_ne : (gaugeOp σ f * delta * gaugeOpInv σ f).negPart ≠ 0 := by
    intro h0
    have hpow0 : ((gaugeOp σ f * delta * gaugeOpInv σ f) ^ 1).negPart = 0 := by simpa using h0
    rw [negPart_gaugeLax_pow σ f hw_ne 1] at hpow0
    have hcoeff := congrArg (fun P : PseudoDiffOp K σ ↦ P.coeff (-1)) hpow0
    rw [coeff_finset_sum, coeff_zero, Fin.sum_univ_two] at hcoeff
    have hdi : (deltaInv (σ := σ)).coeff (-1) = 1 := by simp [coeff_deltaInv]
    simp only [coeff_mul_ofCoeff, coeff_ofCoeff_mul, hdi, shiftAutZPow_neg_one,
      Function.iterate_one] at hcoeff
    have hrel : fwdDiff σ (f 1) = f 0 + 3 • f 1 - fwdDiff σ (f 0) := by
      rw [hΔf0, hΔf1, hf0, hf1, nsmul_eq_mul]; ring
    have hv1 : gaugeEval σ f (fwdDiff σ (f 1)) = -gaugeEval σ f (fwdDiff σ (f 0)) := by
      rw [hrel, sub_eq_add_neg, gaugeEval_add, gaugeEval_add, gaugeEval_self, zero_add,
        show (3 : ℕ) • f 1 = (3 : K) * f 1 by simp,
        gaugeEval_const_mul σ f (map_ofNat σ 3), gaugeEval_self, mul_zero, zero_add,
        show -fwdDiff σ (f 0) = (-1 : K) * fwdDiff σ (f 0) by ring,
        gaugeEval_const_mul σ f (by simp)]
      ring
    have hg0 : σ.symm (gaugeMinorCoeff σ f 0) = -f 1 / wronskian σ f := by
      rw [gaugeMinorCoeff_succ, Fin.val_zero, add_zero, pow_one, neg_one_mul, map_neg,
        map_div₀, map_div₀, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply,
        show wronskian σ (fun r : Fin 1 ↦ f ((0 : Fin 2).succAbove r)) = f 1 from
          wronskian_singleton σ _, neg_div]
    have hg1 : σ.symm (gaugeMinorCoeff σ f 1) = f 0 / wronskian σ f := by
      rw [gaugeMinorCoeff_succ, Fin.val_one, map_mul, map_pow, map_neg, map_one,
        RingEquiv.symm_apply_apply,
        show wronskian σ (fun r : Fin 1 ↦ f ((1 : Fin 2).succAbove r)) = f 0 from
          wronskian_singleton σ _]
      norm_num
    have hw3 : wronskian σ (Fin.snoc f (fwdDiff σ (f 0))) = -2 * x 0 * x 1 * x 2 := by
      rw [wronskian_def, Matrix.det_fin_three]
      simp only [wronskianMatrix_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
        Function.iterate_zero_apply, Function.iterate_succ_apply']
      have hs0 : Fin.snoc (α := fun _ ↦ K) f (fwdDiff σ (f 0)) 0 = f 0 := rfl
      have hs1 : Fin.snoc (α := fun _ ↦ K) f (fwdDiff σ (f 0)) 1 = f 1 := rfl
      have hs2 : Fin.snoc (α := fun _ ↦ K) f (fwdDiff σ (f 0)) 2 = fwdDiff σ (f 0) :=
        Fin.snoc_last _ _
      rw [hs0, hs1, hs2, hΔf0, hΔf1, hf0, hf1]
      have hΔΔ0 : fwdDiff σ (x 0 + 2 * x 1) = x 0 + 4 * x 1 := by
        simp only [fwdDiff_def, map_add, map_mul, map_ofNat, hσ_x0, hσ_x1]; ring
      have hΔΔ1 : fwdDiff σ (2 * x 1 + 3 * x 2) = 4 * x 1 + 9 * x 2 := by
        simp only [fwdDiff_def, map_add, map_mul, map_ofNat, hσ_x1, hσ_x2]; ring
      have hΔΔ2 : fwdDiff σ (x 0 + 4 * x 1) = x 0 + 8 * x 1 := by
        simp only [fwdDiff_def, map_add, map_mul, map_ofNat, hσ_x0, hσ_x1]; ring
      rw [hΔΔ0, hΔΔ1, hΔΔ2]; ring
    have hv0 : gaugeEval σ f (fwdDiff σ (f 0)) = (-2 * x 0 * x 1 * x 2) / wronskian σ f := by
      rw [gaugeEval_def, hw3]
    rw [hv1, hg0, hg1, hv0, hf0, hf1] at hcoeff
    have hmul := congrArg (fun z : K ↦ z * (wronskian σ f) ^ 2) hcoeff
    field_simp [hw_ne] at hmul
    rw [mul_zero] at hmul
    have hnum : 2 * x 0 * x 1 * x 2 * (x 0 + 2 * x 1 + x 2) = 0 := by rw [← hmul]; ring
    have hev := congrArg (MvPolynomial.eval ![1, 1, 1]) (hinj (show ι (2 * MvPolynomial.X 0 *
      MvPolynomial.X 1 * MvPolynomial.X 2 * (MvPolynomial.X 0 + 2 * MvPolynomial.X 1 +
      MvPolynomial.X 2)) = ι 0 by
        simpa [ι, x, map_add, map_mul, map_ofNat, map_zero] using hnum))
    simp only [map_mul, map_add, map_ofNat, MvPolynomial.eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, map_zero] at hev
    norm_num at hev
  exact ⟨K, inferInstance, σ, f, hw_ne, hneg_ne, hred1,
    (cdKP_wronskian_criterion_self σ f hw_ne).1⟩

/-- Disproof witness showing that for a genuine 2-component gauge-generated Lax operator
$L = T_2 \circ \Delta \circ T_2^{-1}$, $L_-$ cannot equal a sum $\sum_{j=1}^2 f_j \circ \Delta
\circ g_j$ for any $g : \mathrm{Fin}\, 2 \to K$ (whose negative part is identically zero). -/
theorem cdKP_printed_lax_ne :
    ∃ (K : Type) (_instField : Field K) (σ : K ≃+* K) (f : Fin 2 → K),
      wronskian σ f ≠ 0 ∧
      ∀ g : Fin 2 → K,
        (gaugeOp σ f * delta * gaugeOpInv σ f).negPart ≠
          ∑ j : Fin 2, ofCoeff (f j) * delta * ofCoeff (g j) := by
  obtain ⟨K, hField, σ, f, hw_ne, hneg_ne, _⟩ := cdKP_wronskian_reduction_nonvacuous
  refine ⟨K, hField, σ, f, hw_ne, fun g h ↦ hneg_ne ?_⟩
  have hpure :
      (∑ j : Fin 2, ofCoeff (σ := σ) (f j) * delta * ofCoeff (g j)).IsPureDiff := by
    intro k hk
    rw [coeff_finset_sum]
    exact Finset.sum_eq_zero fun j _ ↦
      isPureDiff_mul (isPureDiff_mul (isPureDiff_ofCoeff (f j)) isPureDiff_delta)
        (isPureDiff_ofCoeff (g j)) k hk
  have hneg0 : ((gaugeOp σ f * delta * gaugeOpInv σ f).negPart).negPart =
      (gaugeOp σ f * delta * gaugeOpInv σ f).negPart := by
    ext k
    by_cases hk : k < 0 <;> simp [coeff_negPart, hk]
  rw [← hneg0, h]
  exact negPart_eq_zero_iff.mpr hpure

end MainTheorem

end Papers.arxiv_1404_3044
