module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dae San Kim, Taekyun Kim, Takao Komatsu,
   Jong-Jin Seo, "Barnes-type Daehee polynomials", arXiv:1401.3079,
   https://arxiv.org/abs/1401.3079. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1401_3079.UmbralAlgebra

import Mathlib.Algebra.Polynomial.Roots

/-!
# Sheffer Sequences and Roman's Umbral Identities

This module develops the general theory of Sheffer sequences $s_n(x) \sim (g(t), f(t))$ over
$\mathbb{C}[X]$ following Section 2 of Kim, Kim, Komatsu, and Seo, *Barnes-type Daehee
polynomials* (`arXiv:1401.3079`): degree preservation, the exponential generating-function
characterization (Lemma 1), existence and uniqueness, the conjugate expansion, the delta-operator
lowering identity, the Sheffer binomial identity, the transfer formula for associated sequences,
the connection-constant formula, Roman's recurrence formula, Roman's differentiation formula, and
concrete Sheffer sequences for $x^n$ and the falling factorials $(x)_n$.

## Main declarations

- `IsShefferFor`, `IsShefferFor.degree_eq`, `IsShefferFor.ne_zero`: Sheffer sequences and exact
  degree preservation.
- `isShefferFor_iff_generatingFunction`: generating-function characterization of Sheffer sequences
  (Lemma 1).
- `IsShefferFor.eq_of_isShefferFor`, `existsUnique_isShefferFor`, `IsShefferFor.eq_sum_conjugate`:
  existence, uniqueness, and conjugate representation of Sheffer sequences.
- `IsShefferFor.mul_subst_compInv_generating`, `IsShefferFor.isShefferFor_associated`,
  `IsShefferFor.eq_umbralOp_inv_of_associated`: associated sequences and operator generating bridge.
- `IsShefferFor.umbralOp_delta`, `IsShefferFor.umbralOp_delta_succ`, `IsShefferFor.comp_X_add_C`,
  `IsShefferFor.eval_add`: delta-operator lowering and Sheffer binomial identities.
- `deltaRatio`, `mul_deltaRatio`, `IsShefferFor.X_mul_divX`, `IsShefferFor.transfer_formula`:
  transfer formula for associated sequences.
- `IsShefferFor.eq_sum_connection`, `IsShefferFor.connection_coeff_eq`: connection-constant
  expansion between two Sheffer sequences.
- `IsShefferFor.succ_eq_recurrence`, `IsShefferFor.derivative_eq_sum`: Roman's recurrence and
  differentiation formulas for Sheffer sequences.
- `isShefferFor_X_pow`, `isShefferFor_descPochhammer`: canonical associated sequences
  $x^n \sim (1, t)$ and $(x)_n \sim (1, e^t - 1)$.

## Source correspondence

Source file: `main.tex` (`arXiv:1401.3079`):
- Section 2 (lines 147–149): `IsShefferFor`, `IsShefferFor.degree_eq`,
  `existsUnique_isShefferFor`.
- Section 2, Lemma 1 (lines 169–176): `isShefferFor_iff_generatingFunction`.
- Section 2, Eqs. (9)–(12) (lines 178–202):
  `IsShefferFor.umbralOp_delta`, `IsShefferFor.eq_sum_conjugate`, `IsShefferFor.eval_add`,
  `IsShefferFor.comp_X_add_C`, `IsShefferFor.transfer_formula`, `IsShefferFor.eq_sum_connection`,
  `IsShefferFor.connection_coeff_eq`.
- Section 3, Eq. (23) (line 273): `isShefferFor_descPochhammer`.
- Section 3, Eq. (31) (line 430): `IsShefferFor.succ_eq_recurrence`.
- Section 3 (line 524): `IsShefferFor.derivative_eq_sum`.
-/

public section

open Finset Polynomial
open scoped PowerSeries

namespace Papers.arxiv_1401_3079

/-- A polynomial sequence $(s_n)_{n \ge 0}$ in $\mathbb{C}[X]$ is the *Sheffer sequence* for
$(g, f)$, written $s_n(x) \sim (g(t), f(t))$, if $g$ is an invertible series, $f$ is a delta
series, and $\langle g(t) f(t)^k \mid s_n(x) \rangle = n!\, \delta_{n, k}$ for all $n, k \ge 0$. -/
def IsShefferFor (s : ℕ → ℂ[X]) (g f : ℂ⟦X⟧) : Prop :=
  IsInvertibleSeries g ∧ IsDeltaSeries f ∧
    ∀ n k : ℕ, umbralPair (g * f ^ k) (s n) = if n = k then (n.factorial : ℂ) else 0

/-- Definitional unfolding of `IsShefferFor`. -/
theorem isShefferFor_def (s : ℕ → ℂ[X]) (g f : ℂ⟦X⟧) :
    IsShefferFor s g f ↔
      IsInvertibleSeries g ∧ IsDeltaSeries f ∧
        ∀ n k : ℕ, umbralPair (g * f ^ k) (s n) = if n = k then (n.factorial : ℂ) else 0 := by
  rfl

@[simp, grind =] theorem isShefferFor_iff {s : ℕ → ℂ[X]} {g f : ℂ⟦X⟧} :
    IsShefferFor s g f ↔
      IsInvertibleSeries g ∧ IsDeltaSeries f ∧
        ∀ n k : ℕ, umbralPair (g * f ^ k) (s n) = if n = k then (n.factorial : ℂ) else 0 := by
  rfl

theorem IsShefferFor.isInvertibleSeries {s : ℕ → ℂ[X]} {g f : ℂ⟦X⟧} (hs : IsShefferFor s g f) :
    IsInvertibleSeries g := hs.1
theorem IsShefferFor.isDeltaSeries {s : ℕ → ℂ[X]} {g f : ℂ⟦X⟧} (hs : IsShefferFor s g f) :
    IsDeltaSeries f := hs.2.1
theorem IsShefferFor.umbralPair_eq {s : ℕ → ℂ[X]} {g f : ℂ⟦X⟧} (hs : IsShefferFor s g f)
    (n k : ℕ) :
    umbralPair (g * f ^ k) (s n) = if n = k then (n.factorial : ℂ) else 0 := hs.2.2 n k

/-- Finite-truncation formula for the $n$-th coefficient of $A \cdot H(b)$ when $b(0) = 0$. -/
theorem coeff_mul_subst_eq_sum {A H b : ℂ⟦X⟧} (hb : PowerSeries.constantCoeff b = 0) (n : ℕ) :
    PowerSeries.coeff n (A * H.subst b) =
      ∑ j ∈ Finset.range (n + 1), PowerSeries.coeff j H * PowerSeries.coeff n (A * b ^ j) := by
  have hb_sub : PowerSeries.HasSubst b := PowerSeries.HasSubst.of_constantCoeff_zero' hb
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hterm : ∀ i ∈ Finset.range (n + 1),
      PowerSeries.coeff i A * PowerSeries.coeff (n - i) (H.subst b) =
        ∑ j ∈ Finset.range (n + 1),
          PowerSeries.coeff j H * (PowerSeries.coeff i A * PowerSeries.coeff (n - i) (b ^ j)) := by
    intro i _
    have hin : n - i ≤ n := Nat.sub_le n i
    rw [PowerSeries.coeff_subst' hb_sub,
      finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_eq_mul]; ring
    · intro j hj
      rw [Function.mem_support] at hj
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra! hnj
      apply hj
      have hord : ((n - i : ℕ) : ℕ∞) < (b ^ j).order :=
        lt_of_lt_of_le (mod_cast (by omega : n - i < j))
          (PowerSeries.le_order_pow_of_constantCoeff_eq_zero j hb)
      rw [PowerSeries.coeff_of_lt_order _ hord, smul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_sum, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

private lemma umbralPair_mul_subst_eq_sum (A H : ℂ⟦X⟧) {b : ℂ⟦X⟧}
    (hb : PowerSeries.constantCoeff b = 0) (p : ℂ[X]) (M : ℕ) (hM : ∀ r ∈ p.support, r ≤ M) :
    umbralPair (A * H.subst b) p =
      ∑ j ∈ Finset.range (M + 1), PowerSeries.coeff j H * umbralPair (A * b ^ j) p := by
  have hterm : umbralPair (A * H.subst b) p =
      umbralPair (∑ j ∈ Finset.range (M + 1), PowerSeries.coeff j H • (A * b ^ j)) p := by
    rw [umbralPair_eq_sum, umbralPair_eq_sum, Polynomial.sum_def, Polynomial.sum_def]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    congr 2
    rw [coeff_mul_subst_eq_sum hb r, map_sum]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (hM r hr))) fun j _ hjr ↦ ?_
    have hrj : r < j := by simp only [Finset.mem_range, not_lt] at hjr; omega
    have hord : (r : ℕ∞) < (b ^ j).order :=
      lt_of_lt_of_le (mod_cast hrj) (PowerSeries.le_order_pow_of_constantCoeff_eq_zero j hb)
    simp [PowerSeries.coeff_mul_of_lt_order hord]
  rw [hterm, umbralPair_sum_left]
  exact Finset.sum_congr rfl fun j _ ↦ umbralPair_smul_left _ _ _

private lemma constantCoeff_subst_zero {u b : ℂ⟦X⟧} (hb : PowerSeries.constantCoeff b = 0) :
    PowerSeries.constantCoeff (PowerSeries.subst b u) = PowerSeries.constantCoeff u := by
  have hb0 : MvPowerSeries.constantCoeff b = 0 := by
    rw [← PowerSeries.constantCoeff_eq, hb]
  rw [PowerSeries.constantCoeff_eq]
  simpa using PowerSeries.constantCoeff_subst_of_constantCoeff_zero (S := ℂ) hb0 u

private lemma subst_inv_eq {u b : ℂ⟦X⟧} (hu : PowerSeries.constantCoeff u ≠ 0)
    (hb : PowerSeries.constantCoeff b = 0) :
    PowerSeries.subst b u⁻¹ = (PowerSeries.subst b u)⁻¹ := by
  have hb_sub : PowerSeries.HasSubst b := PowerSeries.HasSubst.of_constantCoeff_zero' hb
  have hub0 : PowerSeries.constantCoeff (PowerSeries.subst b u) ≠ 0 := by
    rwa [constantCoeff_subst_zero hb]
  refine (PowerSeries.eq_inv_iff_mul_eq_one hub0).mpr ?_
  rw [← PowerSeries.subst_mul hb_sub, PowerSeries.inv_mul_cancel u hu,
    ← PowerSeries.coe_substAlgHom hb_sub (R := ℂ), map_one]

private lemma isInvertibleSeries_subst_compInv {g f : ℂ⟦X⟧} (hg : IsInvertibleSeries g)
    (hf : IsDeltaSeries f) :
    IsInvertibleSeries (PowerSeries.subst (compInv f) g) := by
  rw [isInvertibleSeries_iff, constantCoeff_subst_zero hf.constantCoeff_compInv]
  exact isInvertibleSeries_iff.mp hg

private lemma mul_subst_generating_eq_rescale_exp {g f : ℂ⟦X⟧} (hg : IsInvertibleSeries g)
    (hf : IsDeltaSeries f) (y : ℂ) :
    g * PowerSeries.subst f ((PowerSeries.subst (compInv f) g)⁻¹ *
      PowerSeries.subst (PowerSeries.C y * compInv f) (PowerSeries.exp ℂ)) =
        PowerSeries.rescale y (PowerSeries.exp ℂ) := by
  have hg0 : PowerSeries.constantCoeff g ≠ 0 := isInvertibleSeries_iff.mp hg
  have hf0 : PowerSeries.constantCoeff f = 0 := (isDeltaSeries_iff.mp hf).1
  have hg_sub0 : PowerSeries.constantCoeff (PowerSeries.subst (compInv f) g) ≠ 0 :=
    isInvertibleSeries_iff.mp (isInvertibleSeries_subst_compInv hg hf)
  have hc_sub : PowerSeries.HasSubst (PowerSeries.C y * compInv f) :=
    hf.hasSubst_compInv.mul_right
  have h1 : PowerSeries.subst f (PowerSeries.subst (compInv f) g)⁻¹ = g⁻¹ := by
    rw [subst_inv_eq hg_sub0 hf0,
      PowerSeries.subst_comp_subst_apply hf.hasSubst_compInv hf.hasSubst,
      hf.subst_compInv_left, PowerSeries.X_subst]
  have h2 : PowerSeries.subst f
      (PowerSeries.subst (PowerSeries.C y * compInv f) (PowerSeries.exp ℂ)) =
        PowerSeries.rescale y (PowerSeries.exp ℂ) := by
    rw [PowerSeries.subst_comp_subst_apply hc_sub hf.hasSubst, PowerSeries.subst_mul hf.hasSubst,
      PowerSeries.subst_C, hf.subst_compInv_left, PowerSeries.rescale_eq_subst,
      PowerSeries.smul_eq_C_mul]
    rfl
  rw [PowerSeries.subst_mul hf.hasSubst, h1, h2, ← mul_assoc, PowerSeries.mul_inv_cancel g hg0,
    one_mul]

/-- Every polynomial in a Sheffer sequence $s_n(x) \sim (g(t), f(t))$ has exact degree $n$. -/
theorem IsShefferFor.degree_eq {s : ℕ → ℂ[X]} {g f : ℂ⟦X⟧} (hs : IsShefferFor s g f) (n : ℕ) :
    (s n).degree = (n : WithBot ℕ) := by
  have hg := hs.isInvertibleSeries
  have hf := hs.isDeltaSeries
  have hf0 : PowerSeries.constantCoeff f = 0 := (isDeltaSeries_iff.mp hf).1
  have hg0 : PowerSeries.constantCoeff g ≠ 0 := isInvertibleSeries_iff.mp hg
  have hgt : ∀ m > n, (s n).coeff m = 0 := by
    intro m hm
    let Q : ℂ⟦X⟧ := PowerSeries.subst (compInv f) g⁻¹ * compInv f ^ m
    have hQ_ord : (m : ℕ∞) ≤ Q.order := by
      calc
        (m : ℕ∞) ≤ (compInv f ^ m).order :=
          PowerSeries.le_order_pow_of_constantCoeff_eq_zero m hf.constantCoeff_compInv
        _ ≤ PowerSeries.order (PowerSeries.subst (compInv f) g⁻¹) + (compInv f ^ m).order :=
          le_add_self
        _ ≤ Q.order := PowerSeries.le_order_mul _ _
    have hX : (PowerSeries.X : ℂ⟦X⟧) ^ m = g * PowerSeries.subst f Q := by
      dsimp only [Q]
      rw [PowerSeries.subst_mul hf.hasSubst, PowerSeries.subst_pow hf.hasSubst,
        PowerSeries.subst_comp_subst_apply hf.hasSubst_compInv hf.hasSubst,
        hf.subst_compInv_left, PowerSeries.X_subst, ← mul_assoc,
        PowerSeries.mul_inv_cancel g hg0, one_mul]
    let M : ℕ := (s n).support.sup id + n + 1
    have hdiff := umbralPair_mul_subst_eq_sum g Q hf0 (s n) M
      (fun r hr ↦ le_trans (Finset.le_sup (f := id) hr) (by omega))
    rw [← hX, umbralPair_X_pow_left] at hdiff
    have hsum_zero : ∑ j ∈ Finset.range (M + 1),
        PowerSeries.coeff j Q * umbralPair (g * f ^ j) (s n) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hs.umbralPair_eq]
      split_ifs with hnj
      · subst hnj
        rw [PowerSeries.coeff_of_lt_order n (lt_of_lt_of_le (mod_cast hm) hQ_ord), zero_mul]
      · rw [mul_zero]
    rw [hsum_zero] at hdiff
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
      (hdiff.trans (mul_zero _).symm)
  have hne : (s n).coeff n ≠ 0 := by
    have hpair := hs.umbralPair_eq n n
    simp only [↓reduceIte] at hpair
    rw [umbralPair_eq_sum] at hpair
    have hsupp : (s n).support ⊆ Finset.range (n + 1) := by
      intro k hk
      rw [Finset.mem_range, Nat.lt_succ_iff]
      by_contra! hnk
      exact Polynomial.mem_support_iff.mp hk (hgt k hnk)
    rw [Polynomial.sum_def, Finset.sum_subset hsupp (fun k _ hk ↦ by
      rw [Polynomial.notMem_support_iff.mp hk, mul_zero])] at hpair
    rw [Finset.sum_eq_single n] at hpair
    · intro hc0
      rw [hc0, mul_zero] at hpair
      exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) hpair.symm
    · intro k hk hkn
      have hlt : k < n := by have := Finset.mem_range.mp hk; omega
      have hord : (k : ℕ∞) < (f ^ n).order :=
        lt_of_lt_of_le (mod_cast hlt) (PowerSeries.le_order_pow_of_constantCoeff_eq_zero n hf0)
      rw [PowerSeries.coeff_mul_of_lt_order hord, mul_zero, zero_mul]
    · simp
  exact Polynomial.degree_eq_of_le_of_coeff_ne_zero
    ((Polynomial.degree_le_iff_coeff_zero (s n) n).mpr fun m hm ↦
      hgt m (WithBot.coe_lt_coe.mp hm)) hne

/-- Every polynomial in a Sheffer sequence is nonzero. -/
theorem IsShefferFor.ne_zero {s : ℕ → ℂ[X]} {g f : ℂ⟦X⟧} (hs : IsShefferFor s g f) (n : ℕ) :
    s n ≠ 0 := by
  intro h0
  have hd := hs.degree_eq n
  rw [h0, Polynomial.degree_zero] at hd
  exact WithBot.bot_ne_coe hd

private lemma conj_eval_step {g f : ℂ⟦X⟧} (hf : IsDeltaSeries f) (y : ℂ) (n : ℕ) :
    (n.factorial : ℂ) * PowerSeries.coeff n
        ((g.subst (compInv f))⁻¹ *
          (PowerSeries.exp ℂ).subst (PowerSeries.C y * compInv f)) =
      (∑ j ∈ Finset.range (n + 1),
        (umbralPair ((g.subst (compInv f))⁻¹ * (compInv f) ^ j) (Polynomial.X ^ n) /
          (j.factorial : ℂ)) • (Polynomial.X : ℂ[X]) ^ j).eval y := by
  have hcy0 : PowerSeries.constantCoeff (PowerSeries.C y * compInv f) = 0 := by
    rw [map_mul, hf.constantCoeff_compInv, mul_zero]
  rw [coeff_mul_subst_eq_sum hcy0 n, Finset.mul_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpow : (PowerSeries.C y * compInv f) ^ j = (y ^ j) • compInv f ^ j := by
    rw [mul_pow, ← map_pow, PowerSeries.smul_eq_C_mul]
  rw [hpow, mul_smul_comm, PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_exp,
    eq_ratCast, Polynomial.eval_smul, Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul,
    umbralPair_X_pow]
  push_cast
  ring

/-- Generating-function characterization of Sheffer sequences: given an invertible series $g$ and a
delta series $f$, a sequence $(s_n)$ is Sheffer for $(g, f)$ if and only if
$\frac{1}{g(\bar{f}(t))} e^{y \bar{f}(t)} = \sum_{k=0}^\infty \frac{s_k(y)}{k!} t^k$ for every
$y \in \mathbb{C}$. -/
theorem isShefferFor_iff_generatingFunction {s : ℕ → ℂ[X]} {g f : ℂ⟦X⟧}
    (hg : IsInvertibleSeries g) (hf : IsDeltaSeries f) :
    IsShefferFor s g f ↔
      ∀ y : ℂ,
        (g.subst (compInv f))⁻¹ * (PowerSeries.exp ℂ).subst (PowerSeries.C y * compInv f) =
          PowerSeries.mk fun k ↦ (s k).eval y / (k.factorial : ℂ) := by
  have hf0 : PowerSeries.constantCoeff f = 0 := (isDeltaSeries_iff.mp hf).1
  constructor
  · intro hs y
    ext n; rw [PowerSeries.coeff_mk]
    let H : ℂ⟦X⟧ :=
      (g.subst (compInv f))⁻¹ * (PowerSeries.exp ℂ).subst (PowerSeries.C y * compInv f)
    let M : ℕ := (s n).support.sup id + n + 1
    have hpair := umbralPair_mul_subst_eq_sum g H hf0 (s n) M
      (fun r hr ↦ le_trans (Finset.le_sup (f := id) hr) (by omega))
    rw [mul_subst_generating_eq_rescale_exp hg hf y, umbralPair_rescale_exp,
      Finset.sum_eq_single n] at hpair
    · rw [hs.umbralPair_eq n n, ite_eq_left rfl] at hpair
      have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      change PowerSeries.coeff n H = (s n).eval y / (n.factorial : ℂ)
      rw [hpair, mul_div_cancel_right₀ _ hn]
    · intro j _ hjn; rw [hs.umbralPair_eq n j, ite_eq_right hjn.symm, mul_zero]
    · intro hnM; exact absurd (Finset.mem_range.mpr (by omega)) hnM
  · intro hgen
    refine ⟨hg, hf, fun n k ↦ ?_⟩
    have hs_eq : s n =
        ∑ j ∈ Finset.range (n + 1),
          (umbralPair ((g.subst (compInv f))⁻¹ * (compInv f) ^ j) (Polynomial.X ^ n) /
            (j.factorial : ℂ)) • (Polynomial.X : ℂ[X]) ^ j := by
      refine Polynomial.funext fun y ↦ ?_
      have hy := congrArg (PowerSeries.coeff n) (hgen y)
      rw [PowerSeries.coeff_mk] at hy
      rw [← conj_eval_step hf y n, hy,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
    rw [hs_eq, umbralPair_sum_right]
    have hsum : ∑ j ∈ Finset.range (n + 1),
        umbralPair (g * f ^ k)
          ((umbralPair ((g.subst (compInv f))⁻¹ * compInv f ^ j) (Polynomial.X ^ n) /
            (j.factorial : ℂ)) • (Polynomial.X : ℂ[X]) ^ j) =
        (n.factorial : ℂ) * ∑ j ∈ Finset.range (n + 1), PowerSeries.coeff j (g * f ^ k) *
          PowerSeries.coeff n ((g.subst (compInv f))⁻¹ * compInv f ^ j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj0 : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      rw [umbralPair_smul_right, umbralPair_X_pow, umbralPair_X_pow]; field_simp [hj0]
    rw [hsum, ← coeff_mul_subst_eq_sum hf.constantCoeff_compInv n]
    have hg_c0 : PowerSeries.constantCoeff (g.subst (compInv f)) ≠ 0 :=
      isInvertibleSeries_iff.mp (isInvertibleSeries_subst_compInv hg hf)
    rw [PowerSeries.subst_mul hf.hasSubst_compInv, PowerSeries.subst_pow hf.hasSubst_compInv,
      hf.subst_compInv_right, ← mul_assoc, PowerSeries.inv_mul_cancel _ hg_c0, one_mul,
      PowerSeries.coeff_X_pow]
    split_ifs <;> simp

/-- Uniqueness of Sheffer sequences for a given pair $(g, f)$. -/
theorem IsShefferFor.eq_of_isShefferFor {s r : ℕ → ℂ[X]} {g f : ℂ⟦X⟧}
    (hs : IsShefferFor s g f) (hr : IsShefferFor r g f) :
    s = r := by
  ext n : 1
  refine Polynomial.funext fun y ↦ ?_
  have h1 := (isShefferFor_iff_generatingFunction hs.isInvertibleSeries hs.isDeltaSeries).mp hs y
  have h2 := (isShefferFor_iff_generatingFunction hr.isInvertibleSeries hr.isDeltaSeries).mp hr y
  have hcoeff := congrArg (PowerSeries.coeff n) (h1.symm.trans h2)
  simp only [PowerSeries.coeff_mk] at hcoeff
  exact div_left_inj₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) |>.mp hcoeff

/-- Conjugate representation of a Sheffer sequence:
$s_n(x) = \sum_{j=0}^n \frac{1}{j!}
  \langle g(\bar{f}(t))^{-1} \bar{f}(t)^j \mid x^n \rangle x^j$. -/
theorem IsShefferFor.eq_sum_conjugate {s : ℕ → ℂ[X]} {g f : ℂ⟦X⟧} (hs : IsShefferFor s g f)
    (n : ℕ) :
    s n =
      ∑ j ∈ Finset.range (n + 1),
        (umbralPair ((g.subst (compInv f))⁻¹ * (compInv f) ^ j) (Polynomial.X ^ n) /
          (j.factorial : ℂ)) • (Polynomial.X : ℂ[X]) ^ j := by
  have hgen := (isShefferFor_iff_generatingFunction hs.isInvertibleSeries hs.isDeltaSeries).mp hs
  refine Polynomial.funext fun y ↦ ?_
  have hy := congrArg (PowerSeries.coeff n) (hgen y)
  rw [PowerSeries.coeff_mk] at hy
  have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [← conj_eval_step hs.isDeltaSeries y n, hy, mul_div_cancel₀ _ hn0]

/-- Existence and uniqueness of the Sheffer sequence for any invertible series $g$ and delta
series $f$. -/
theorem existsUnique_isShefferFor {g f : ℂ⟦X⟧} (hg : IsInvertibleSeries g)
    (hf : IsDeltaSeries f) :
    ∃! s : ℕ → ℂ[X], IsShefferFor s g f := by
  let s : ℕ → ℂ[X] := fun n ↦
    ∑ j ∈ Finset.range (n + 1),
      (umbralPair ((g.subst (compInv f))⁻¹ * (compInv f) ^ j) (Polynomial.X ^ n) /
        (j.factorial : ℂ)) • (Polynomial.X : ℂ[X]) ^ j
  have hs : IsShefferFor s g f := by
    rw [isShefferFor_iff_generatingFunction hg hf]
    intro y
    ext n
    have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [PowerSeries.coeff_mk, ← conj_eval_step hf y n, mul_div_cancel_left₀ _ hn0]
  exact ⟨s, hs, fun r hr ↦ hr.eq_of_isShefferFor hs⟩

/-- Master operator-generating identity: for $s_n(x) \sim (g(t), f(t))$ and any formal power series
$h \in \mathbb{C}\llbracket X \rrbracket$, multiplying the Sheffer generating function by
$h(\bar{f}(t))$ applies the umbral operator $h(t)$ to every $s_k$. -/
theorem IsShefferFor.mul_subst_compInv_generating {s : ℕ → ℂ[X]} {g f : ℂ⟦X⟧}
    (hs : IsShefferFor s g f) (h : ℂ⟦X⟧) (y : ℂ) :
    h.subst (compInv f) *
        ((g.subst (compInv f))⁻¹ * (PowerSeries.exp ℂ).subst (PowerSeries.C y * compInv f)) =
      PowerSeries.mk fun k ↦ (umbralOp h (s k)).eval y / (k.factorial : ℂ) := by
  have hg := hs.isInvertibleSeries
  have hf := hs.isDeltaSeries
  have hf0 : PowerSeries.constantCoeff f = 0 := (isDeltaSeries_iff.mp hf).1
  ext n
  rw [PowerSeries.coeff_mk]
  let G_y : ℂ⟦X⟧ :=
    (g.subst (compInv f))⁻¹ * (PowerSeries.exp ℂ).subst (PowerSeries.C y * compInv f)
  let Q : ℂ⟦X⟧ := h.subst (compInv f) * G_y
  have hQ_sub : g * Q.subst f = h * PowerSeries.rescale y (PowerSeries.exp ℂ) := by
    dsimp only [Q, G_y]
    rw [PowerSeries.subst_mul hf.hasSubst,
      PowerSeries.subst_comp_subst_apply hf.hasSubst_compInv hf.hasSubst,
      hf.subst_compInv_left, PowerSeries.X_subst, mul_left_comm g,
      mul_subst_generating_eq_rescale_exp hg hf y]
  let M : ℕ := (s n).support.sup id + n + 1
  have hpair := umbralPair_mul_subst_eq_sum g Q hf0 (s n) M
    (fun r hr ↦ le_trans (Finset.le_sup (f := id) hr) (by omega))
  rw [hQ_sub, mul_comm h, umbralPair_mul, umbralPair_rescale_exp] at hpair
  rw [Finset.sum_eq_single n] at hpair
  · rw [hs.umbralPair_eq n n, ite_eq_left rfl] at hpair
    have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    change PowerSeries.coeff n Q = (umbralOp h (s n)).eval y / (n.factorial : ℂ)
    rw [hpair, mul_div_cancel_right₀ _ hn]
  · intro j _ hjn
    rw [hs.umbralPair_eq n j, ite_eq_right hjn.symm, mul_zero]
  · intro hnM
    exact absurd (Finset.mem_range.mpr (by omega)) hnM

/-- If $s_n(x) \sim (g(t), f(t))$, then $p_n(x) = g(t) s_n(x)$ is the associated sequence for
$f(t)$, i.e., $g(t) s_n(x) \sim (1, f(t))$. -/
theorem IsShefferFor.isShefferFor_associated {s : ℕ → ℂ[X]} {g f : ℂ⟦X⟧}
    (hs : IsShefferFor s g f) :
    IsShefferFor (fun n ↦ umbralOp g (s n)) 1 f := by
  refine ⟨IsInvertibleSeries.one, hs.isDeltaSeries, fun n k ↦ ?_⟩
  rw [one_mul, ← umbralPair_mul, mul_comm, hs.umbralPair_eq]

/-- Operator bridge from the associated sequence $p_n(x) \sim (1, f(t))$ to any Sheffer sequence
$s_n(x) \sim (g(t), f(t))$: $s_n(x) = g(t)^{-1} p_n(x)$. -/
theorem IsShefferFor.eq_umbralOp_inv_of_associated {s p : ℕ → ℂ[X]} {g f : ℂ⟦X⟧}
    (hs : IsShefferFor s g f) (hp : IsShefferFor p 1 f) (n : ℕ) :
    s n = umbralOp g⁻¹ (p n) := by
  have hp_eq : (fun k ↦ umbralOp g (s k)) = p :=
    hs.isShefferFor_associated.eq_of_isShefferFor hp
  have hpn : umbralOp g (s n) = p n := congrFun hp_eq n
  rw [← hpn, ← umbralOp_mul, PowerSeries.inv_mul_cancel g
    (isInvertibleSeries_iff.mp hs.isInvertibleSeries), umbralOp_one]

/-- Action of the delta operator $f(t)$ on a Sheffer sequence $s_n(x) \sim (g(t), f(t))$:
$f(t) s_n(x) = n\, s_{n-1}(x)$ for all $n \ge 0$. -/
theorem IsShefferFor.umbralOp_delta {s : ℕ → ℂ[X]} {g f : ℂ⟦X⟧} (hs : IsShefferFor s g f)
    (n : ℕ) :
    umbralOp f (s n) = (n : ℂ) • s (n - 1) := by
  have hg := hs.isInvertibleSeries
  have hf := hs.isDeltaSeries
  refine Polynomial.funext fun y ↦ ?_
  have h1 := hs.mul_subst_compInv_generating f y
  rw [hf.subst_compInv_right] at h1
  have h2 := (isShefferFor_iff_generatingFunction hg hf).mp hs y
  have hcoeff := congrArg (PowerSeries.coeff n) h1
  rw [h2, PowerSeries.coeff_mk] at hcoeff
  cases n with
  | zero => rw [PowerSeries.coeff_zero_X_mul] at hcoeff; simpa using hcoeff.symm
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk] at hcoeff
    have hm1 : ((m + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
    have hm0 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [Nat.add_sub_cancel, Polynomial.eval_smul, smul_eq_mul]
    apply (div_left_inj₀ hm1).mp
    rw [← hcoeff, Nat.factorial_succ]; push_cast; field_simp [hm0]

/-- Successor-indexed delta operator action: $f(t) s_{n+1}(x) = (n + 1)\, s_n(x)$. -/
theorem IsShefferFor.umbralOp_delta_succ {s : ℕ → ℂ[X]} {g f : ℂ⟦X⟧} (hs : IsShefferFor s g f)
    (n : ℕ) :
    umbralOp f (s (n + 1)) = ((n + 1 : ℕ) : ℂ) • s n := by
  simpa using hs.umbralOp_delta (n + 1)

/-- Polynomial Sheffer binomial identity:
$s_n(X + y) = \sum_{j=0}^n \binom{n}{j} p_{n-j}(y)\, s_j(X)$, where $p_k = g(t) s_k$. -/
theorem IsShefferFor.comp_X_add_C {s : ℕ → ℂ[X]} {g f : ℂ⟦X⟧} (hs : IsShefferFor s g f)
    (n : ℕ) (y : ℂ) :
    (s n).comp (Polynomial.X + Polynomial.C y) =
      ∑ j ∈ Finset.range (n + 1),
        ((n.choose j : ℂ) * (umbralOp g (s (n - j))).eval y) • s j := by
  have hg := hs.isInvertibleSeries
  have hf := hs.isDeltaSeries
  refine Polynomial.funext fun x ↦ ?_
  rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_finsetSum]
  have hx := (isShefferFor_iff_generatingFunction hg hf).mp hs x
  have hy := (isShefferFor_iff_generatingFunction IsInvertibleSeries.one hf).mp
    hs.isShefferFor_associated y
  have hxy := (isShefferFor_iff_generatingFunction hg hf).mp hs (x + y)
  have hexp_sum :
      (PowerSeries.exp ℂ).subst (PowerSeries.C (x + y) * compInv f) =
        (PowerSeries.exp ℂ).subst (PowerSeries.C x * compInv f) *
          (PowerSeries.exp ℂ).subst (PowerSeries.C y * compInv f) := by
    have hsub_eq : ∀ z : ℂ,
        (PowerSeries.exp ℂ).subst (PowerSeries.C z * compInv f) =
          (PowerSeries.rescale z (PowerSeries.exp ℂ)).subst (compInv f) := fun z ↦ by
      rw [PowerSeries.rescale_eq_subst,
        PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.smul_X' z) hf.hasSubst_compInv,
        PowerSeries.subst_smul hf.hasSubst_compInv, PowerSeries.subst_X hf.hasSubst_compInv,
        PowerSeries.smul_eq_C_mul]
    rw [hsub_eq (x + y), hsub_eq x, hsub_eq y, ← PowerSeries.subst_mul hf.hasSubst_compInv,
      PowerSeries.exp_mul_exp_eq_exp_add]
  have hprod :
      (PowerSeries.mk fun k ↦ (s k).eval (x + y) / (k.factorial : ℂ)) =
        (PowerSeries.mk fun k ↦ (s k).eval x / (k.factorial : ℂ)) *
          (PowerSeries.mk fun k ↦ (umbralOp g (s k)).eval y / (k.factorial : ℂ)) := by
    rw [← hxy, ← hx, ← hy]
    have h1 : (1 : ℂ⟦X⟧).subst (compInv f) = 1 := by
      rw [← PowerSeries.coe_substAlgHom hf.hasSubst_compInv (R := ℂ), map_one]
    rw [h1, inv_one, one_mul, mul_assoc, hexp_sum]
  have hcoeff := congrArg (PowerSeries.coeff n) hprod
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
  have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  apply (div_left_inj₀ hn0).mp
  rw [hcoeff, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hj0 : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hnj0 : ((n - j).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
  have hch : ((n.choose j : ℂ) * (j.factorial : ℂ) * ((n - j).factorial : ℂ)) =
      (n.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, Polynomial.eval_smul, smul_eq_mul]
  field_simp [hn0, hj0, hnj0]
  rw [← hch]; ring

/-- Pointwise Sheffer binomial identity:
$s_n(x + y) = \sum_{j=0}^n \binom{n}{j} s_j(x)\, (g(t) s_{n-j})(y)$. -/
theorem IsShefferFor.eval_add {s : ℕ → ℂ[X]} {g f : ℂ⟦X⟧} (hs : IsShefferFor s g f)
    (n : ℕ) (x y : ℂ) :
    (s n).eval (x + y) =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℂ) * (s j).eval x * (umbralOp g (s (n - j))).eval y := by
  have h := congrArg (Polynomial.eval x) (hs.comp_X_add_C n y)
  rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_finsetSum] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.eval_smul, smul_eq_mul]; ring

/-- The formal power-series ratio $\frac{f(t)}{g(t)} = \frac{f(t)/t}{g(t)/t}$ of two delta series
$f, g \in \mathbb{C}\llbracket X \rrbracket$, formed by dividing out $X$ from numerator and
denominator before taking the formal inverse. -/
noncomputable def deltaRatio (f g : ℂ⟦X⟧) : ℂ⟦X⟧ :=
  (PowerSeries.mk fun k ↦ PowerSeries.coeff (k + 1) f) *
    (PowerSeries.mk fun k ↦ PowerSeries.coeff (k + 1) g)⁻¹

/-- Definitional unfolding of `deltaRatio`. -/
theorem deltaRatio_def (f g : ℂ⟦X⟧) :
    deltaRatio f g =
      (PowerSeries.mk fun k ↦ PowerSeries.coeff (k + 1) f) *
        (PowerSeries.mk fun k ↦ PowerSeries.coeff (k + 1) g)⁻¹ := by
  rfl

private lemma eq_X_mul_shift_of_constantCoeff_zero {f : ℂ⟦X⟧}
    (hf0 : PowerSeries.constantCoeff f = 0) :
    f = PowerSeries.X * PowerSeries.mk fun k ↦ PowerSeries.coeff (k + 1) f := by
  have h := PowerSeries.sub_const_eq_X_mul_shift f
  rwa [hf0, map_zero, sub_zero] at h

/-- Clearing denominator in `deltaRatio`: $g \cdot \mathrm{deltaRatio}(f, g) = f$ whenever $f$ has
zero constant term and $g$ is a delta series. -/
theorem mul_deltaRatio {f g : ℂ⟦X⟧} (hf : PowerSeries.constantCoeff f = 0)
    (hg : IsDeltaSeries g) :
    g * deltaRatio f g = f := by
  rcases isDeltaSeries_iff.mp hg with ⟨hg0, hg1⟩
  let f₁ : ℂ⟦X⟧ := PowerSeries.mk fun k ↦ PowerSeries.coeff (k + 1) f
  let g₁ : ℂ⟦X⟧ := PowerSeries.mk fun k ↦ PowerSeries.coeff (k + 1) g
  have hg₁0 : PowerSeries.constantCoeff g₁ ≠ 0 := by
    simpa [g₁, PowerSeries.coeff_zero_eq_constantCoeff_apply] using hg1
  calc
    g * deltaRatio f g
        = (PowerSeries.X * g₁) * (f₁ * g₁⁻¹) := by
          rw [← eq_X_mul_shift_of_constantCoeff_zero hg0, deltaRatio_def]
    _ = PowerSeries.X * f₁ * (g₁ * g₁⁻¹) := by ring
    _ = PowerSeries.X * f₁ := by rw [PowerSeries.mul_inv_cancel g₁ hg₁0, mul_one]
    _ = f := (eq_X_mul_shift_of_constantCoeff_zero hf).symm

/-- Every associated polynomial $p_n(x) \sim (1, f(t))$ with $n \ge 1$ has zero constant term, so
$x \cdot (x^{-1} p_n(x)) = p_n(x)$. -/
theorem IsShefferFor.X_mul_divX {p : ℕ → ℂ[X]} {f : ℂ⟦X⟧} (hp : IsShefferFor p 1 f) {n : ℕ}
    (hn : 1 ≤ n) :
    Polynomial.X * (p n).divX = p n := by
  have h0 : (p n).coeff 0 = 0 := by
    have hpair := hp.umbralPair_eq n 0
    rw [pow_zero, mul_one, ite_eq_right (by omega : n ≠ 0), umbralPair_one_left,
      ← Polynomial.coeff_zero_eq_eval_zero] at hpair
    exact hpair
  have hdiv := Polynomial.X_mul_divX_add (p n)
  rwa [h0, map_zero, add_zero] at hdiv

private lemma steffensen_formula {q : ℕ → ℂ[X]} {g : ℂ⟦X⟧} (hq : IsShefferFor q 1 g)
    {n : ℕ} (hn : 1 ≤ n) :
    q n =
      Polynomial.X *
        umbralOp ((PowerSeries.mk fun k ↦ PowerSeries.coeff (k + 1) g)⁻¹ ^ n)
          (Polynomial.X ^ (n - 1)) := by
  let g₁ : ℂ⟦X⟧ := PowerSeries.mk fun k ↦ PowerSeries.coeff (k + 1) g
  rcases isDeltaSeries_iff.mp hq.isDeltaSeries with ⟨hg0, hg1⟩
  have hg_eq : g = PowerSeries.X * g₁ := eq_X_mul_shift_of_constantCoeff_zero hg0
  have hg₁_c0 : PowerSeries.constantCoeff g₁ ≠ 0 := by
    simpa [g₁, PowerSeries.coeff_zero_eq_constantCoeff_apply] using hg1
  let r : ℕ → ℂ[X] := fun m ↦
    if m = 0 then q 0 else Polynomial.X * umbralOp (g₁⁻¹ ^ m) (Polynomial.X ^ (m - 1))
  suffices hr : IsShefferFor r 1 g by
    have hqn := congrFun (hq.eq_of_isShefferFor hr) n
    dsimp only [r] at hqn
    rwa [ite_eq_right (by omega : n ≠ 0)] at hqn
  refine ⟨IsInvertibleSeries.one, hq.isDeltaSeries, fun m k ↦ ?_⟩
  dsimp only [r]
  by_cases hm0 : m = 0
  · subst hm0; rw [ite_eq_left rfl]; exact hq.umbralPair_eq 0 k
  · rw [ite_eq_right hm0, one_mul, umbralPair_mul_X_right, ← umbralPair_mul, umbralPair_X_pow]
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [pow_zero, PowerSeries.derivative_one, zero_mul, map_zero, mul_zero, ite_eq_right hm0]
    · have hderiv_g : d⁄dX (PowerSeries.X * g₁) = g₁ + PowerSeries.X * d⁄dX g₁ := by
        rw [Derivation.leibniz, PowerSeries.derivative_X, smul_eq_mul, smul_eq_mul, mul_one,
          add_comm]
      have hdecomp : ∀ j : ℕ, 1 ≤ j → j ≤ m →
          d⁄dX (g ^ j) * g₁⁻¹ ^ m =
            (j : ℂ) • (PowerSeries.X ^ (j - 1) * g₁⁻¹ ^ (m - j) +
              PowerSeries.X ^ j * d⁄dX g₁ * g₁⁻¹ ^ (m - j + 1)) := by
        intro j hj1 hjm
        have hg1_c1 : g₁ ^ (j - 1) * g₁ * g₁⁻¹ ^ m = g₁⁻¹ ^ (m - j) := by
          have hj_eq : g₁ ^ (j - 1) * g₁ = g₁ ^ j := by rw [← pow_succ]; congr 1; omega
          rw [hj_eq]; conv_lhs => rw [show m = j + (m - j) by omega, pow_add]
          rw [← mul_assoc, ← mul_pow, PowerSeries.mul_inv_cancel g₁ hg₁_c0, one_pow, one_mul]
        have hg1_c2 : g₁ ^ (j - 1) * g₁⁻¹ ^ m = g₁⁻¹ ^ (m - j + 1) := by
          conv_lhs => rw [show m = (j - 1) + (m - j + 1) by omega, pow_add]
          rw [← mul_assoc, ← mul_pow, PowerSeries.mul_inv_cancel g₁ hg₁_c0, one_pow, one_mul]
        have hX_eq : (PowerSeries.X : ℂ⟦X⟧) ^ (j - 1) * PowerSeries.X = PowerSeries.X ^ j := by
          rw [← pow_succ]; congr 1; omega
        rw [PowerSeries.derivative_pow, hg_eq, mul_pow, hderiv_g, PowerSeries.smul_eq_C_mul,
          ← map_natCast (PowerSeries.C (R := ℂ))]
        calc
          (j : ℂ⟦X⟧) * (PowerSeries.X ^ (j - 1) * g₁ ^ (j - 1)) *
              (g₁ + PowerSeries.X * d⁄dX g₁) * g₁⁻¹ ^ m
              = (j : ℂ⟦X⟧) * (PowerSeries.X ^ (j - 1) * (g₁ ^ (j - 1) * g₁ * g₁⁻¹ ^ m) +
                  (PowerSeries.X ^ (j - 1) * PowerSeries.X) * d⁄dX g₁ *
                    (g₁ ^ (j - 1) * g₁⁻¹ ^ m)) := by ring
          _ = _ := by rw [hg1_c1, hg1_c2, hX_eq]; rfl
      rcases lt_trichotomy m k with hmk | rfl | hkm
      · rw [ite_eq_right (ne_of_lt hmk)]
        have hord : ((m - 1 : ℕ) : ℕ∞) < (d⁄dX (g ^ k) * g₁⁻¹ ^ m).order := by
          rw [PowerSeries.derivative_pow]
          have hord_g : (m : ℕ∞) ≤ (g ^ (k - 1)).order :=
            le_trans (mod_cast (by omega : m ≤ k - 1))
              (PowerSeries.le_order_pow_of_constantCoeff_eq_zero (k - 1) hg0)
          calc
            ((m - 1 : ℕ) : ℕ∞) < (m : ℕ∞) := mod_cast (by omega : m - 1 < m)
            _ ≤ (g ^ (k - 1)).order := hord_g
            _ ≤ ((k : ℂ⟦X⟧).order + (g ^ (k - 1)).order) + (d⁄dX g).order + (g₁⁻¹ ^ m).order :=
                le_add_of_le_left (le_add_of_le_left le_add_self)
            _ ≤ ((k : ℂ⟦X⟧) * g ^ (k - 1) * d⁄dX g * g₁⁻¹ ^ m).order := by
                grw [PowerSeries.le_order_mul, PowerSeries.le_order_mul, PowerSeries.le_order_mul]
        rw [PowerSeries.coeff_of_lt_order _ hord, mul_zero]
      · rw [ite_eq_left rfl, hdecomp m (by omega) le_rfl, Nat.sub_self, pow_zero, mul_one,
          zero_add, pow_one, PowerSeries.coeff_smul, map_add, PowerSeries.coeff_X_pow_self,
          mul_assoc, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega : ¬ m ≤ m - 1),
          add_zero, smul_eq_mul, mul_one]
        obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
        rw [Nat.succ_sub_one, Nat.factorial_succ]; push_cast; ring
      · rw [ite_eq_right (ne_of_gt hkm)]
        let U : ℂ⟦X⟧ := PowerSeries.X ^ (k - 1) * g₁⁻¹ ^ (m - k)
        let V : ℂ⟦X⟧ := PowerSeries.X ^ k * d⁄dX g₁ * g₁⁻¹ ^ (m - k + 1)
        let F : ℂ⟦X⟧ := PowerSeries.X ^ k * g₁⁻¹ ^ (m - k)
        have hXU : PowerSeries.X * U = F := by
          dsimp only [U, F]
          rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
        have hdF1 : PowerSeries.coeff (m - 1) (d⁄dX F) = (m : ℂ) * PowerSeries.coeff (m - 1) U := by
          obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
          rw [Nat.succ_sub_one, PowerSeries.coeff_derivative, ← hXU, PowerSeries.coeff_succ_X_mul,
            Nat.cast_succ]
          ring
        have hdF2 : d⁄dX F = (k : ℂ) • U - ((m - k : ℕ) : ℂ) • V := by
          dsimp only [F, U, V]
          rw [Derivation.leibniz, PowerSeries.derivative_pow, PowerSeries.derivative_pow,
            PowerSeries.derivative_X, mul_one, PowerSeries.derivative_inv', smul_eq_mul,
            smul_eq_mul, PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul,
            ← map_natCast (PowerSeries.C (R := ℂ)), ← map_natCast (PowerSeries.C (R := ℂ))]
          have hpow_g1 : g₁⁻¹ ^ (m - k - 1) * (-g₁⁻¹ ^ 2 * d⁄dX g₁) =
              -(d⁄dX g₁ * g₁⁻¹ ^ (m - k + 1)) := by
            calc
              g₁⁻¹ ^ (m - k - 1) * (-g₁⁻¹ ^ 2 * d⁄dX g₁)
                  = -(d⁄dX g₁ * (g₁⁻¹ ^ (m - k - 1) * g₁⁻¹ ^ 2)) := by ring
              _ = -(d⁄dX g₁ * g₁⁻¹ ^ (m - k + 1)) := by rw [← pow_add]; congr 3; omega
          rw [mul_assoc (PowerSeries.C _), hpow_g1]; ring
        have hUV_zero : PowerSeries.coeff (m - 1) U + PowerSeries.coeff (m - 1) V = 0 := by
          have hcoeff := congrArg (PowerSeries.coeff (m - 1)) hdF2
          rw [hdF1, map_sub, PowerSeries.coeff_smul, PowerSeries.coeff_smul, smul_eq_mul,
            smul_eq_mul, Nat.cast_sub (le_of_lt hkm)] at hcoeff
          have hlin : ((m : ℂ) - (k : ℂ)) *
              (PowerSeries.coeff (m - 1) U + PowerSeries.coeff (m - 1) V) = 0 := by
            linear_combination hcoeff
          have hmk_ne : (m : ℂ) - (k : ℂ) ≠ 0 := by
            rw [← Nat.cast_sub (le_of_lt hkm)]
            exact Nat.cast_ne_zero.mpr (by omega)
          exact (mul_eq_zero.mp hlin).resolve_left hmk_ne
        rw [hdecomp k (by omega) (le_of_lt hkm), PowerSeries.coeff_smul, map_add]
        change ((m - 1).factorial : ℂ) *
          ((k : ℂ) • (PowerSeries.coeff (m - 1) U + PowerSeries.coeff (m - 1) V)) = 0
        rw [hUV_zero, smul_zero, mul_zero]

/-- Transfer formula for associated sequences: if $p_n(x) \sim (1, f(t))$ and
$q_n(x) \sim (1, g(t))$, then for every $n \ge 1$,
$q_n(x) = x \left(\frac{f(t)}{g(t)}\right)^n x^{-1} p_n(x)$. -/
theorem IsShefferFor.transfer_formula {p q : ℕ → ℂ[X]} {f g : ℂ⟦X⟧}
    (hp : IsShefferFor p 1 f) (hq : IsShefferFor q 1 g) {n : ℕ} (hn : 1 ≤ n) :
    q n = Polynomial.X * umbralOp (deltaRatio f g ^ n) (p n).divX := by
  let f₁ : ℂ⟦X⟧ := PowerSeries.mk fun k ↦ PowerSeries.coeff (k + 1) f
  let g₁ : ℂ⟦X⟧ := PowerSeries.mk fun k ↦ PowerSeries.coeff (k + 1) g
  have hf₁_c0 : PowerSeries.constantCoeff f₁ ≠ 0 := by
    simpa [f₁, PowerSeries.coeff_zero_eq_constantCoeff_apply] using
      (isDeltaSeries_iff.mp hp.isDeltaSeries).2
  have hp_steff : (p n).divX = umbralOp (f₁⁻¹ ^ n) (Polynomial.X ^ (n - 1)) := by
    ext k
    have hp_eq : (p n).coeff (k + 1) =
        (Polynomial.X * umbralOp (f₁⁻¹ ^ n) (Polynomial.X ^ (n - 1))).coeff (k + 1) :=
      congrArg (fun r : ℂ[X] ↦ r.coeff (k + 1)) (steffensen_formula hp hn)
    rwa [← Polynomial.coeff_divX, mul_comm Polynomial.X, Polynomial.coeff_mul_X] at hp_eq
  have hratio : deltaRatio f g ^ n * f₁⁻¹ ^ n = g₁⁻¹ ^ n := by
    rw [deltaRatio_def, mul_pow]
    calc
      f₁ ^ n * g₁⁻¹ ^ n * f₁⁻¹ ^ n = g₁⁻¹ ^ n * (f₁ * f₁⁻¹) ^ n := by rw [mul_pow]; ring
      _ = g₁⁻¹ ^ n := by rw [PowerSeries.mul_inv_cancel f₁ hf₁_c0, one_pow, mul_one]
  rw [hp_steff, ← umbralOp_mul, hratio, ← steffensen_formula hq hn]

/-- Connection-constant expansion between two Sheffer sequences $s_n(x) \sim (g(t), f(t))$ and
$r_n(x) \sim (h(t), l(t))$:
$s_n(x) = \sum_{m=0}^n \frac{1}{m!}
  \left\langle \frac{h(\bar{f}(t))}{g(\bar{f}(t))} l(\bar{f}(t))^m \,\middle|\, x^n \right\rangle
  r_m(x)$. -/
theorem IsShefferFor.eq_sum_connection {s r : ℕ → ℂ[X]} {g f h l : ℂ⟦X⟧}
    (hs : IsShefferFor s g f) (hr : IsShefferFor r h l) (n : ℕ) :
    s n =
      ∑ m ∈ Finset.range (n + 1),
        (umbralPair (h.subst (compInv f) * (g.subst (compInv f))⁻¹ * (l.subst (compInv f)) ^ m)
          (Polynomial.X ^ n) / (m.factorial : ℂ)) • r m := by
  have hg := hs.isInvertibleSeries
  have hf := hs.isDeltaSeries
  have hh := hr.isInvertibleSeries
  have hl := hr.isDeltaSeries
  have hl0 : PowerSeries.constantCoeff l = 0 := (isDeltaSeries_iff.mp hl).1
  have hl_f0 : PowerSeries.constantCoeff (PowerSeries.subst (compInv f) l) = 0 := by
    rw [constantCoeff_subst_zero hf.constantCoeff_compInv, hl0]
  refine Polynomial.funext fun y ↦ ?_
  have hs_gen := (isShefferFor_iff_generatingFunction hg hf).mp hs y
  have hr_gen := (isShefferFor_iff_generatingFunction hh hl).mp hr y
  let lf : ℂ⟦X⟧ := PowerSeries.subst (compInv f) l
  have hlf_sub : PowerSeries.HasSubst lf := PowerSeries.HasSubst.of_constantCoeff_zero' hl_f0
  have hcomp_l : PowerSeries.subst lf (compInv l) = compInv f := by
    dsimp only [lf]
    rw [← PowerSeries.subst_comp_subst_apply hl.hasSubst hf.hasSubst_compInv,
      hl.subst_compInv_left, PowerSeries.subst_X hf.hasSubst_compInv]
  have hr_sub :
      PowerSeries.subst lf
        ((h.subst (compInv l))⁻¹ * (PowerSeries.exp ℂ).subst (PowerSeries.C y * compInv l)) =
      PowerSeries.subst lf (PowerSeries.mk fun m ↦ (r m).eval y / (m.factorial : ℂ)) :=
    congrArg (fun F : ℂ⟦X⟧ ↦ PowerSeries.subst lf F) hr_gen
  have hh_c0 : PowerSeries.constantCoeff (PowerSeries.subst (compInv l) h) ≠ 0 :=
    isInvertibleSeries_iff.mp (isInvertibleSeries_subst_compInv hh hl)
  have hh_inv_sub : PowerSeries.subst lf (PowerSeries.subst (compInv l) h)⁻¹ =
      (PowerSeries.subst (compInv f) h)⁻¹ := by
    rw [subst_inv_eq hh_c0 hl_f0,
      PowerSeries.subst_comp_subst_apply hl.hasSubst_compInv hlf_sub, hcomp_l]
  have hexp_sub :
      PowerSeries.subst lf (PowerSeries.subst (PowerSeries.C y * compInv l) (PowerSeries.exp ℂ)) =
        PowerSeries.subst (PowerSeries.C y * compInv f) (PowerSeries.exp ℂ) := by
    have hc_l : PowerSeries.HasSubst (PowerSeries.C y * compInv l) :=
      hl.hasSubst_compInv.mul_right
    rw [PowerSeries.subst_comp_subst_apply hc_l hlf_sub, PowerSeries.subst_mul hlf_sub,
      PowerSeries.subst_C, hcomp_l]
    rfl
  rw [PowerSeries.subst_mul hlf_sub, hh_inv_sub, hexp_sub] at hr_sub
  have hh_f_c0 : PowerSeries.constantCoeff (PowerSeries.subst (compInv f) h) ≠ 0 :=
    isInvertibleSeries_iff.mp (isInvertibleSeries_subst_compInv hh hf)
  have hmaster :
      (g.subst (compInv f))⁻¹ * (PowerSeries.exp ℂ).subst (PowerSeries.C y * compInv f) =
        (h.subst (compInv f) * (g.subst (compInv f))⁻¹) *
          PowerSeries.subst lf (PowerSeries.mk fun m ↦ (r m).eval y / (m.factorial : ℂ)) := by
    rw [← hr_sub]
    calc
      (g.subst (compInv f))⁻¹ * (PowerSeries.exp ℂ).subst (PowerSeries.C y * compInv f)
          = (h.subst (compInv f) * (h.subst (compInv f))⁻¹) *
              ((g.subst (compInv f))⁻¹ *
                (PowerSeries.exp ℂ).subst (PowerSeries.C y * compInv f)) := by
            rw [PowerSeries.mul_inv_cancel _ hh_f_c0, one_mul]
      _ = _ := by ring
  rw [hs_gen] at hmaster
  have hcoeff := congrArg (PowerSeries.coeff n) hmaster
  rw [PowerSeries.coeff_mk, coeff_mul_subst_eq_sum hl_f0 n] at hcoeff
  have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [Polynomial.eval_finsetSum]
  apply (div_left_inj₀ hn0).mp
  rw [hcoeff, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [PowerSeries.coeff_mk, Polynomial.eval_smul, smul_eq_mul, umbralPair_X_pow]
  field_simp [hn0]

/-- Formula for the connection coefficients $C_{n, m}$ whenever
$s_n(x) = \sum_{m=0}^n C_{n, m} r_m(x)$ for $s_n \sim (g, f)$ and $r_m \sim (h, l)$. -/
theorem IsShefferFor.connection_coeff_eq {s r : ℕ → ℂ[X]} {g f h l : ℂ⟦X⟧}
    (hs : IsShefferFor s g f) (hr : IsShefferFor r h l) {n : ℕ} {c : ℕ → ℂ}
    (hc : s n = ∑ m ∈ Finset.range (n + 1), c m • r m) {m : ℕ} (hmn : m ≤ n) :
    c m =
      umbralPair (h.subst (compInv f) * (g.subst (compInv f))⁻¹ * (l.subst (compInv f)) ^ m)
        (Polynomial.X ^ n) / (m.factorial : ℂ) := by
  have heq := hc.symm.trans (hs.eq_sum_connection hr n)
  have hpair := congrArg (umbralPair (h * l ^ m)) heq
  rw [umbralPair_sum_right, umbralPair_sum_right] at hpair
  have hm_mem : m ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hmn)
  rw [Finset.sum_eq_single m, Finset.sum_eq_single m] at hpair
  · rw [umbralPair_smul_right, umbralPair_smul_right, hr.umbralPair_eq m m,
      ite_eq_left rfl] at hpair
    exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)) hpair
  · intro k _ hkm; rw [umbralPair_smul_right, hr.umbralPair_eq k m, ite_eq_right hkm, mul_zero]
  · intro hm'; exact absurd hm_mem hm'
  · intro k _ hkm; rw [umbralPair_smul_right, hr.umbralPair_eq k m, ite_eq_right hkm, mul_zero]
  · intro hm'; exact absurd hm_mem hm'

/-- Roman's recurrence formula for a Sheffer sequence $s_n(x) \sim (g(t), f(t))$:
$s_{n+1}(x) = \left(x - \frac{g'(t)}{g(t)}\right) \frac{1}{f'(t)} s_n(x)$. -/
theorem IsShefferFor.succ_eq_recurrence {s : ℕ → ℂ[X]} {g f : ℂ⟦X⟧} (hs : IsShefferFor s g f)
    (n : ℕ) :
    s (n + 1) =
      Polynomial.X * umbralOp ((d⁄dX f)⁻¹) (s n) -
        umbralOp (d⁄dX g * g⁻¹ * (d⁄dX f)⁻¹) (s n) := by
  have hg := hs.isInvertibleSeries
  have hf := hs.isDeltaSeries
  have hdf_c0 : PowerSeries.constantCoeff (d⁄dX f) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_derivative, zero_add,
      Nat.cast_zero, zero_add, mul_one]
    exact (isDeltaSeries_iff.mp hf).2
  have hdf_sub_c0 : PowerSeries.constantCoeff (PowerSeries.subst (compInv f) (d⁄dX f)) ≠ 0 := by
    rwa [constantCoeff_subst_zero hf.constantCoeff_compInv]
  have hchain : d⁄dX (compInv f) = PowerSeries.subst (compInv f) (d⁄dX f)⁻¹ := by
    have hd1 : d⁄dX (compInv f) * PowerSeries.subst (compInv f) (d⁄dX f) = 1 := by
      rw [mul_comm, ← PowerSeries.derivative_subst hf.hasSubst_compInv, hf.subst_compInv_right,
        PowerSeries.derivative_X]
    rw [subst_inv_eq hdf_c0 hf.constantCoeff_compInv]
    exact (PowerSeries.eq_inv_iff_mul_eq_one hdf_sub_c0).mpr hd1
  refine Polynomial.funext fun y ↦ ?_
  have hgen := (isShefferFor_iff_generatingFunction hg hf).mp hs y
  let G : ℂ⟦X⟧ :=
    (g.subst (compInv f))⁻¹ * (PowerSeries.exp ℂ).subst (PowerSeries.C y * compInv f)
  have hd_LHS :
      d⁄dX G =
        PowerSeries.C y * (((d⁄dX f)⁻¹).subst (compInv f) * G) -
          (d⁄dX g * g⁻¹ * (d⁄dX f)⁻¹).subst (compInv f) * G := by
    dsimp only [G]
    have hc_sub : PowerSeries.HasSubst (PowerSeries.C y * compInv f) :=
      hf.hasSubst_compInv.mul_right
    have hd_exp : d⁄dX ((PowerSeries.exp ℂ).subst (PowerSeries.C y * compInv f)) =
        (PowerSeries.exp ℂ).subst (PowerSeries.C y * compInv f) *
          (PowerSeries.C y * d⁄dX (compInv f)) := by
      rw [PowerSeries.derivative_subst hc_sub, PowerSeries.derivative_exp, Derivation.leibniz,
        PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul]
    have hd_ginv : d⁄dX ((g.subst (compInv f))⁻¹) =
        -(g.subst (compInv f))⁻¹ ^ 2 *
          ((d⁄dX g).subst (compInv f) * d⁄dX (compInv f)) := by
      rw [PowerSeries.derivative_inv', PowerSeries.derivative_subst hf.hasSubst_compInv]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hd_exp, hd_ginv, hchain,
      PowerSeries.subst_mul hf.hasSubst_compInv, PowerSeries.subst_mul hf.hasSubst_compInv,
      subst_inv_eq (isInvertibleSeries_iff.mp hg) hf.constantCoeff_compInv]
    ring
  have hd_gen' : PowerSeries.coeff n (d⁄dX G) =
      (s (n + 1)).eval y / ((n + 1).factorial : ℂ) * ((n : ℂ) + 1) := by
    have h : PowerSeries.coeff n (d⁄dX G) =
        PowerSeries.coeff n (d⁄dX (PowerSeries.mk fun k ↦ (s k).eval y / (k.factorial : ℂ))) :=
      congrArg (fun F : ℂ⟦X⟧ ↦ PowerSeries.coeff n (d⁄dX F)) hgen
    rwa [PowerSeries.coeff_derivative (PowerSeries.mk _), PowerSeries.coeff_mk] at h
  rw [hd_LHS, map_sub, PowerSeries.coeff_C_mul] at hd_gen'
  have hm1 := congrArg (PowerSeries.coeff n)
    (hs.mul_subst_compInv_generating ((d⁄dX f)⁻¹) y)
  have hm2 := congrArg (PowerSeries.coeff n)
    (hs.mul_subst_compInv_generating (d⁄dX g * g⁻¹ * (d⁄dX f)⁻¹) y)
  rw [PowerSeries.coeff_mk] at hm1 hm2
  change PowerSeries.coeff n (((d⁄dX f)⁻¹).subst (compInv f) * G) = _ at hm1
  change PowerSeries.coeff n ((d⁄dX g * g⁻¹ * (d⁄dX f)⁻¹).subst (compInv f) * G) = _ at hm2
  rw [hm1, hm2] at hd_gen'
  have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
  apply (div_left_inj₀ hn0).mp
  have hRHS : (s (n + 1)).eval y / ((n + 1).factorial : ℂ) * ((n : ℂ) + 1) =
      (s (n + 1)).eval y / (n.factorial : ℂ) := by
    rw [Nat.factorial_succ]; push_cast; field_simp [hn0]
  rw [← hRHS, ← hd_gen']
  ring

/-- Roman's differentiation formula for a Sheffer sequence $s_n(x) \sim (g(t), f(t))$:
$\frac{\mathrm{d}}{\mathrm{d}x} s_n(x) =
  \sum_{l=0}^{n-1} \binom{n}{l} \langle \bar{f}(t) \mid x^{n-l} \rangle s_l(x)$. -/
theorem IsShefferFor.derivative_eq_sum {s : ℕ → ℂ[X]} {g f : ℂ⟦X⟧} (hs : IsShefferFor s g f)
    (n : ℕ) :
    Polynomial.derivative (s n) =
      ∑ l ∈ Finset.range n,
        ((n.choose l : ℂ) * umbralPair (compInv f) (Polynomial.X ^ (n - l))) • s l := by
  have hg := hs.isInvertibleSeries
  have hf := hs.isDeltaSeries
  rw [← umbralOp_X]
  refine Polynomial.funext fun y ↦ ?_
  have hm := congrArg (PowerSeries.coeff n) (hs.mul_subst_compInv_generating PowerSeries.X y)
  have hgen := (isShefferFor_iff_generatingFunction hg hf).mp hs y
  rw [PowerSeries.subst_X hf.hasSubst_compInv, hgen, PowerSeries.coeff_mk,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Finset.sum_range_reflect] at hm
  have hm' :
      ∑ l ∈ Finset.range (n + 1),
        PowerSeries.coeff (n + 1 - 1 - l) (compInv f) *
          PowerSeries.coeff (n - (n + 1 - 1 - l))
            (PowerSeries.mk fun k ↦ (s k).eval y / (k.factorial : ℂ)) =
        ∑ l ∈ Finset.range n,
          PowerSeries.coeff (n - l) (compInv f) * ((s l).eval y / (l.factorial : ℂ)) := by
    rw [Finset.sum_range_succ]
    have h0 : PowerSeries.coeff (n + 1 - 1 - n) (compInv f) = 0 := by
      rw [show n + 1 - 1 - n = 0 by omega, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        hf.constantCoeff_compInv]
    rw [h0, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hln : l < n := Finset.mem_range.mp hl
    rw [show n + 1 - 1 - l = n - l by omega, show n - (n - l) = l by omega, PowerSeries.coeff_mk]
  rw [hm'] at hm
  have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [Polynomial.eval_finsetSum]
  apply (div_left_inj₀ hn0).mp
  rw [← hm, Finset.sum_div]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hln : l ≤ n := le_of_lt (Finset.mem_range.mp hl)
  have hl0 : (l.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  have hch : (n.choose l : ℂ) * (l.factorial : ℂ) * ((n - l).factorial : ℂ) =
      (n.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hln
  rw [Polynomial.eval_smul, smul_eq_mul, umbralPair_X_pow]
  field_simp [hn0, hl0]
  rw [← hch]; ring

/-- Concrete Sheffer sequence $x^n \sim (1, t)$. -/
theorem isShefferFor_X_pow :
    IsShefferFor (fun n ↦ (Polynomial.X : ℂ[X]) ^ n) 1 PowerSeries.X := by
  refine ⟨IsInvertibleSeries.one, isDeltaSeries_X, fun n k ↦ ?_⟩
  rw [one_mul, umbralPair_X_pow_X_pow]

/-- Concrete Sheffer sequence $(x)_n \sim (1, e^t - 1)$ for the falling Pochhammer polynomials
`descPochhammer ℂ`. -/
theorem isShefferFor_descPochhammer :
    IsShefferFor (descPochhammer ℂ) 1 (PowerSeries.exp ℂ - 1) := by
  rw [isShefferFor_iff_generatingFunction IsInvertibleSeries.one isDeltaSeries_exp_sub_one]
  intro y
  have h1 : (1 : ℂ⟦X⟧).subst (compInv (PowerSeries.exp ℂ - 1)) = 1 := by
    rw [← PowerSeries.coe_substAlgHom isDeltaSeries_exp_sub_one.hasSubst_compInv (R := ℂ), map_one]
  rw [h1, inv_one, one_mul, compInv_exp_sub_one, PowerSeries.subst_exp_C_mul_log]
  ext k
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_binomialSeries_eq_descPochhammer, eq_ratCast]
  push_cast
  ring

end Papers.arxiv_1401_3079
