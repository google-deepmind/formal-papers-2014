
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed M. Alaa, Omar A. Nasr, "Globally
   Optimal Cooperation in Dense Cognitive Radio Networks", arXiv:1402.6243,
   https://arxiv.org/abs/1402.6243. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1402_6243.IncompleteBetaFusion
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Log

/-!
# Terminating Gauss Hypergeometric Representation, Log-Concavity Tests, and Integer Bisection

This module formalizes Section 3 (Part 2, `template.tex:260-368`, Equation (18), and Algorithm 1)
of Ahmed M. Alaa and Omar A. Nasr, *Globally Optimal Cooperation in Dense Cognitive Radio Networks*
(`arXiv:1402.6243v1`), proved under standard Lean axioms.

## Main definitions

* `Papers.«arxiv-1402.6243».gaussHypergeomTerminating`: terminating Gauss hypergeometric series
  `₂F₁(a, b; c; z)` truncated at `k ≤ m` (`template.tex:265`).
* `Papers.«arxiv-1402.6243».DiscreteConvexOnIcc`: discrete midpoint convexity
  `2 f(n + 1) ≤ f(n) + f(n + 2)` on `{a, ..., b}`.
* `Papers.«arxiv-1402.6243».integerBisection` and
  `Papers.«arxiv-1402.6243».integerBisectionSteps`: repaired `O(log₂ N)` integer interval-halving
  search on `{1, ..., N}` (`template.tex:342-362`).

## Main results

* `Papers.«arxiv-1402.6243».regularizedIncompleteBeta_nat_eq_gaussHypergeom` and
  `Papers.«arxiv-1402.6243».regularizedIncompleteBeta_nat_eq_pochhammer_sum`: finite Gauss
  hypergeometric and Pochhammer–Gamma series identities for `I_p(n, N - n + 1)`
  (`template.tex:261-272`).
* `Papers.«arxiv-1402.6243».hasDerivAt_log_ascPochhammer` and
  `Papers.«arxiv-1402.6243».hasDeriv2At_log_ascPochhammer`: first and second derivatives of
  `x ↦ ln((x)_k)` on `(0, ∞)`, equal to `ψ^(1)(x + k) - ψ^(1)(x) < 0` (`template.tex:279-280`).
* `Papers.«arxiv-1402.6243».polygamma_one_add_one_sub_two_mul_neg` and
  `Papers.«arxiv-1402.6243».strictLogConcave_inv_n_mul_factorial`: trigamma and discrete
  second-order log-concavity of `F₂(n) = 1 / (n Γ(n)) = 1 / n!` (`template.tex:283-285`).
* `Papers.«arxiv-1402.6243».logConvexOn_integral_rayleigh`,
  `Papers.«arxiv-1402.6243».logConcaveOn_integral_rayleigh_mul_separable`,
  `Papers.«arxiv-1402.6243».logConcaveOn_avgLocalDetectionProb_two`, and
  `Papers.«arxiv-1402.6243».logConcaveOn_rpow_of_nonneg`: Rayleigh SNR mixture and power properties
  (`template.tex:314-325`).
* `Papers.«arxiv-1402.6243».discreteConvexOnIcc_neg_log_of_logConcave`,
  `Papers.«arxiv-1402.6243».discreteConvexOnIcc_isMinOn_of_localMin`,
  `Papers.«arxiv-1402.6243».integerBisection_mem_Icc`,
  `Papers.«arxiv-1402.6243».integerBisection_isMinOn`, and
  `Papers.«arxiv-1402.6243».integerBisection_steps_le`: discrete convexity, global optimality of
  local minima, and `O(log₂ N)` convergence of integer bisection (`template.tex:327-368`).
* `Papers.«arxiv-1402.6243».exists_global_neymanPearson_opt` and
  `Papers.«arxiv-1402.6243».integerBisection_global_neymanPearson_opt`: unconditional existence
  and bisection attainment of global Neyman–Pearson thresholds over `{1, ..., N}`.
-/

public section

noncomputable section

open Real Set Finset MeasureTheory Filter
open scoped Topology

namespace Papers.arxiv_1402_6243

/-! ### Finite Gauss Hypergeometric & Ascending Pochhammer Expansion (`template.tex:261-272`) -/

/-- Terminating Gauss hypergeometric series
`₂F₁(a, b; c; z) = ∑_{k=0}^{m} ((a)_k (b)_k / ((c)_k k!)) z^k` (`template.tex:265`). -/
@[expose] def gaussHypergeomTerminating (a b c z : ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1),
    ((ascPochhammer ℝ k).eval a * (ascPochhammer ℝ k).eval b /
      ((ascPochhammer ℝ k).eval c * (k.factorial : ℝ))) * z ^ k

@[simp]
theorem gaussHypergeomTerminating_def (a b c z : ℝ) (m : ℕ) :
    gaussHypergeomTerminating a b c z m =
      ∑ k ∈ Finset.range (m + 1),
        ((ascPochhammer ℝ k).eval a * (ascPochhammer ℝ k).eval b /
          ((ascPochhammer ℝ k).eval c * (k.factorial : ℝ))) * z ^ k := rfl

/-- When `N - n < k`, the upper Pochhammer symbol `(n - N)_k` vanishes identically, explaining why
the infinite hypergeometric series `₂F₁(n, n - N; n + 1; p)` in `template.tex:265` terminates at
`k = N - n`. -/
theorem ascPochhammer_eval_sub_eq_zero_of_lt {N n k : ℕ} (hnN : n ≤ N) (hk : N - n < k) :
    (ascPochhammer ℝ k).eval ((n : ℝ) - (N : ℝ)) = 0 := by
  have hsub : (n : ℝ) - (N : ℝ) = -((N - n : ℕ) : ℝ) := by
    rw [Nat.cast_sub hnN]; ring
  rw [hsub]
  exact ascPochhammer_eval_neg_natCast_of_lt hk

private lemma ascPochhammer_nat_div_succ {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (ascPochhammer ℝ k).eval (n : ℝ) / (ascPochhammer ℝ k).eval ((n : ℝ) + 1) =
      (n : ℝ) / ((n : ℝ) + k) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hden1 : (ascPochhammer ℝ k).eval ((n : ℝ) + 1) ≠ 0 :=
    (ascPochhammer_pos k ((n : ℝ) + 1) (by positivity)).ne'
  have hden2 : (n : ℝ) + (k : ℝ) ≠ 0 := by positivity
  rw [div_eq_div_iff hden1 hden2]
  exact (ascPochhammer_eval_succ k (n : ℝ)).symm

private lemma alternating_choose_range_sum (M k : ℕ) :
    ∑ r ∈ Finset.range (k + 1), (-1 : ℝ) ^ r * ((M + 1).choose r : ℝ) =
      (-1 : ℝ) ^ k * (M.choose k : ℝ) := by
  have h1 : ∑ r ∈ Finset.range (k + 1), (-1 : ℝ) ^ r * ((M + 1).choose r : ℝ) =
      (∑ r ∈ Finset.range k, (-1 : ℝ) ^ (r + 1) * ((M + 1).choose (r + 1) : ℝ)) + 1 := by
    rw [Finset.sum_range_succ']
    simp
  have h2 : ∑ r ∈ Finset.range k, (-1 : ℝ) ^ (r + 1) * ((M + 1).choose (r + 1) : ℝ) =
      (∑ r ∈ Finset.range k, (-1 : ℝ) ^ (r + 1) * (M.choose (r + 1) : ℝ)) -
        ∑ r ∈ Finset.range k, (-1 : ℝ) ^ r * (M.choose r : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring
  have h3 : ∑ r ∈ Finset.range (k + 1), (-1 : ℝ) ^ r * (M.choose r : ℝ) =
      (∑ r ∈ Finset.range k, (-1 : ℝ) ^ (r + 1) * (M.choose (r + 1) : ℝ)) + 1 := by
    rw [Finset.sum_range_succ']
    simp
  have h4 : ∑ r ∈ Finset.range (k + 1), (-1 : ℝ) ^ r * (M.choose r : ℝ) =
      (∑ r ∈ Finset.range k, (-1 : ℝ) ^ r * (M.choose r : ℝ)) +
        (-1 : ℝ) ^ k * (M.choose k : ℝ) :=
    Finset.sum_range_succ _ k
  linarith

private lemma alternating_choose_add_sum {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    ∑ r ∈ Finset.range (k + 1), (-1 : ℝ) ^ r * ((m + k).choose r : ℝ) =
      (-1 : ℝ) ^ k * ((m + k - 1).choose k : ℝ) := by
  have hM : m + k - 1 + 1 = m + k := by omega
  simpa [hM] using alternating_choose_range_sum (m + k - 1) k

private lemma choose_mul_choose_eq_choose_mul_choose {N n j k : ℕ} (hkN : n + k ≤ N) (hjk : j ≤ k) :
    N.choose (n + j) * (N - n - j).choose (k - j) =
      N.choose (n + k) * (n + k).choose (k - j) := by
  have h1 : N.choose (n + j) * (n + j).factorial * (N - (n + j)).factorial = N.factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have h2 : (N - n - j).choose (k - j) * (k - j).factorial *
      ((N - n - j) - (k - j)).factorial = (N - n - j).factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have h3 : N.choose (n + k) * (n + k).factorial * (N - (n + k)).factorial = N.factorial :=
    Nat.choose_mul_factorial_mul_factorial hkN
  have h4 : (n + k).choose (k - j) * (k - j).factorial *
      ((n + k) - (k - j)).factorial = (n + k).factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have hs1 : N - (n + j) = N - n - j := by omega
  have hs2 : (N - n - j) - (k - j) = N - (n + k) := by omega
  have hs3 : (n + k) - (k - j) = n + j := by omega
  rw [hs1] at h1
  rw [hs2] at h2
  rw [hs3] at h4
  have hpos : 0 < (n + j).factorial * (k - j).factorial * (N - (n + k)).factorial := by
    positivity
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  calc N.choose (n + j) * (N - n - j).choose (k - j) *
        ((n + j).factorial * (k - j).factorial * (N - (n + k)).factorial)
      = (N.choose (n + j) * (n + j).factorial) *
          ((N - n - j).choose (k - j) * (k - j).factorial * (N - (n + k)).factorial) := by ring
    _ = (N.choose (n + j) * (n + j).factorial) * (N - n - j).factorial := by rw [h2]
    _ = N.factorial := h1
    _ = N.choose (n + k) * (n + k).factorial * (N - (n + k)).factorial := h3.symm
    _ = N.choose (n + k) *
          ((n + k).choose (k - j) * (k - j).factorial * (n + j).factorial) *
          (N - (n + k)).factorial := by rw [h4]
    _ = N.choose (n + k) * (n + k).choose (k - j) *
          ((n + j).factorial * (k - j).factorial * (N - (n + k)).factorial) := by ring

private lemma hypergeom_coeff_eq_choose {N n k : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) (hk : k ≤ N - n) :
    (Real.Gamma ((N : ℝ) + 1) /
      ((n : ℝ) * Real.Gamma (n : ℝ) * Real.Gamma ((N : ℝ) - (n : ℝ) + 1))) *
      ((ascPochhammer ℝ k).eval (n : ℝ) * (ascPochhammer ℝ k).eval ((n : ℝ) - (N : ℝ)) /
        ((ascPochhammer ℝ k).eval ((n : ℝ) + 1) * (k.factorial : ℝ))) =
      (-1 : ℝ) ^ k * (N.choose (n + k) : ℝ) * ((n + k - 1).choose k : ℝ) := by
  have hGN : Real.Gamma ((N : ℝ) + 1) = (N.factorial : ℝ) := Real.Gamma_nat_eq_factorial N
  have hGn : (n : ℝ) * Real.Gamma (n : ℝ) = (n.factorial : ℝ) := by
    rw [← Real.Gamma_add_one (Nat.cast_ne_zero.2 (by omega)), Real.Gamma_nat_eq_factorial]
  have hGnm : Real.Gamma ((N : ℝ) - (n : ℝ) + 1) = ((N - n).factorial : ℝ) := by
    rw [← Nat.cast_sub hnN, Real.Gamma_nat_eq_factorial]
  have hsub : (n : ℝ) - (N : ℝ) = -((N - n : ℕ) : ℝ) := by
    rw [Nat.cast_sub hnN]; ring
  have hpoch_neg : (ascPochhammer ℝ k).eval ((n : ℝ) - (N : ℝ)) =
      (-1 : ℝ) ^ k * (((N - n).descFactorial k : ℕ) : ℝ) := by
    rw [hsub, ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial]
  have hpoch_ratio := ascPochhammer_nat_div_succ hn k
  have hrew : (Real.Gamma ((N : ℝ) + 1) /
      ((n : ℝ) * Real.Gamma (n : ℝ) * Real.Gamma ((N : ℝ) - (n : ℝ) + 1))) *
      ((ascPochhammer ℝ k).eval (n : ℝ) * (ascPochhammer ℝ k).eval ((n : ℝ) - (N : ℝ)) /
        ((ascPochhammer ℝ k).eval ((n : ℝ) + 1) * (k.factorial : ℝ))) =
      ((N.factorial : ℝ) / ((n.factorial : ℝ) * ((N - n).factorial : ℝ))) *
        (((n : ℝ) / ((n : ℝ) + k)) *
          ((-1 : ℝ) ^ k * (((N - n).descFactorial k : ℕ) : ℝ) / (k.factorial : ℝ))) := by
    rw [hGN, hGn, hGnm, hpoch_neg]
    have hsplit : (ascPochhammer ℝ k).eval (n : ℝ) *
        ((-1 : ℝ) ^ k * (((N - n).descFactorial k : ℕ) : ℝ)) /
        ((ascPochhammer ℝ k).eval ((n : ℝ) + 1) * (k.factorial : ℝ)) =
        ((ascPochhammer ℝ k).eval (n : ℝ) / (ascPochhammer ℝ k).eval ((n : ℝ) + 1)) *
          ((-1 : ℝ) ^ k * (((N - n).descFactorial k : ℕ) : ℝ) / (k.factorial : ℝ)) := by ring
    rw [hsplit, hpoch_ratio]
  rw [hrew]
  have hf1 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  have hf2 : ((N - n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (N - n).factorial_ne_zero
  have hf3 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  have hnk_ne : (n : ℝ) + (k : ℝ) ≠ 0 := by positivity
  rw [div_mul_div_comm, div_mul_div_comm, div_eq_iff (by positivity)]
  have hnat1 : (N - n).descFactorial k * (N - n - k).factorial = (N - n).factorial := by
    rw [Nat.descFactorial_eq_factorial_mul_choose (N - n) k, mul_comm k.factorial]
    exact Nat.choose_mul_factorial_mul_factorial hk
  have hnat2 : N.choose (n + k) * (n + k).factorial * (N - (n + k)).factorial = N.factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have hnat3 : (n + k - 1).choose k * k.factorial * ((n + k - 1) - k).factorial =
      (n + k - 1).factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have hnat4 : (n + k) * (n + k - 1).factorial = (n + k).factorial :=
    Nat.mul_factorial_pred (by omega)
  have hnat5 : n * (n - 1).factorial = n.factorial :=
    Nat.mul_factorial_pred (by omega)
  have hs_n : (n + k - 1) - k = n - 1 := by omega
  have hs_N : N - (n + k) = N - n - k := by omega
  rw [hs_n] at hnat3
  rw [hs_N] at hnat2
  have hc1 : (((N - n).descFactorial k : ℕ) : ℝ) * ((N - n - k).factorial : ℝ) =
      ((N - n).factorial : ℝ) := by exact_mod_cast hnat1
  have hc2 : (N.choose (n + k) : ℝ) * ((n + k).factorial : ℝ) * ((N - n - k).factorial : ℝ) =
      (N.factorial : ℝ) := by exact_mod_cast hnat2
  have hc3 : ((n + k - 1).choose k : ℝ) * (k.factorial : ℝ) * ((n - 1).factorial : ℝ) =
      ((n + k - 1).factorial : ℝ) := by exact_mod_cast hnat3
  have hc4 : ((n : ℝ) + (k : ℝ)) * ((n + k - 1).factorial : ℝ) = ((n + k).factorial : ℝ) := by
    exact_mod_cast hnat4
  have hc5 : (n : ℝ) * ((n - 1).factorial : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast hnat5
  have hpos_cancel : ((N - n - k).factorial : ℝ) * ((n - 1).factorial : ℝ) ≠ 0 := by positivity
  apply mul_right_cancel₀ hpos_cancel
  calc (N.factorial : ℝ) * ((n : ℝ) * ((-1 : ℝ) ^ k * (((N - n).descFactorial k : ℕ) : ℝ))) *
        (((N - n - k).factorial : ℝ) * ((n - 1).factorial : ℝ))
      = (-1 : ℝ) ^ k * (N.factorial : ℝ) *
          ((((N - n).descFactorial k : ℕ) : ℝ) * ((N - n - k).factorial : ℝ)) *
          ((n : ℝ) * ((n - 1).factorial : ℝ)) := by ring
    _ = (-1 : ℝ) ^ k * (N.factorial : ℝ) * ((N - n).factorial : ℝ) * (n.factorial : ℝ) := by
          rw [hc1, hc5]
    _ = (-1 : ℝ) ^ k *
          ((N.choose (n + k) : ℝ) * ((n + k).factorial : ℝ) * ((N - n - k).factorial : ℝ)) *
          ((N - n).factorial : ℝ) * (n.factorial : ℝ) := by rw [hc2]
    _ = (-1 : ℝ) ^ k * (N.choose (n + k) : ℝ) *
          (((n : ℝ) + (k : ℝ)) * ((n + k - 1).factorial : ℝ)) *
          ((N - n - k).factorial : ℝ) * ((N - n).factorial : ℝ) * (n.factorial : ℝ) := by
          rw [hc4]; ring
    _ = (-1 : ℝ) ^ k * (N.choose (n + k) : ℝ) *
          (((n : ℝ) + (k : ℝ)) *
            (((n + k - 1).choose k : ℝ) * (k.factorial : ℝ) * ((n - 1).factorial : ℝ))) *
          ((N - n - k).factorial : ℝ) * ((N - n).factorial : ℝ) * (n.factorial : ℝ) := by
          rw [hc3]
    _ = (-1 : ℝ) ^ k * (N.choose (n + k) : ℝ) * ((n + k - 1).choose k : ℝ) *
          ((n.factorial : ℝ) * ((N - n).factorial : ℝ) *
            (((n : ℝ) + (k : ℝ)) * (k.factorial : ℝ))) *
          (((N - n - k).factorial : ℝ) * ((n - 1).factorial : ℝ)) := by ring

/-- Terminating Gauss hypergeometric representation of the regularized incomplete Beta function at
positive integer parameters (`template.tex:261-265`): for `1 ≤ n ≤ N` and `0 ≤ p ≤ 1`,
`I_p(n, N - n + 1) = (p^n Γ(N + 1) / (n Γ(n) Γ(N - n + 1))) ₂F₁(n, n - N; n + 1; p)`. -/
theorem regularizedIncompleteBeta_nat_eq_gaussHypergeom {N n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    TauCeti.regularizedIncompleteBeta (n : ℝ) ((N : ℝ) - (n : ℝ) + 1) p =
      (p ^ n * Real.Gamma ((N : ℝ) + 1) /
        ((n : ℝ) * Real.Gamma (n : ℝ) * Real.Gamma ((N : ℝ) - (n : ℝ) + 1))) *
        gaussHypergeomTerminating (n : ℝ) ((n : ℝ) - (N : ℝ)) ((n : ℝ) + 1) p (N - n) := by
  let u : unitInterval := ⟨p, hp0, hp1⟩
  have hbinom : TauCeti.regularizedIncompleteBeta (n : ℝ) ((N : ℝ) - (n : ℝ) + 1) p =
      ∑ l ∈ Finset.Icc n N, (N.choose l : ℝ) * p ^ l * (1 - p) ^ (N - l) :=
    (TauCeti.Probability.sum_Icc_choose_mul_pow_eq_regularizedIncompleteBeta u).symm
  rw [hbinom, gaussHypergeomTerminating_def]
  let m := N - n
  have hreindex_l : ∑ l ∈ Finset.Icc n N, (N.choose l : ℝ) * p ^ l * (1 - p) ^ (N - l) =
      ∑ j ∈ Finset.range (m + 1), (N.choose (n + j) : ℝ) * p ^ (n + j) * (1 - p) ^ (m - j) := by
    refine Finset.sum_bij (fun l _ ↦ l - n) ?_ ?_ ?_ ?_
    · intro l hl
      rw [Finset.mem_Icc] at hl
      rw [Finset.mem_range]
      omega
    · intro l₁ hl₁ l₂ hl₂ heq
      rw [Finset.mem_Icc] at hl₁ hl₂
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      refine ⟨n + j, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
    · intro l hl
      rw [Finset.mem_Icc] at hl
      have hnl : n + (l - n) = l := by omega
      have hNl : N - l = m - (l - n) := by omega
      rw [hnl, hNl]
  rw [hreindex_l]
  have hexpand : ∀ j ∈ Finset.range (m + 1),
      (N.choose (n + j) : ℝ) * p ^ (n + j) * (1 - p) ^ (m - j) =
        ∑ r ∈ Finset.range (m - j + 1),
          (N.choose (n + j) : ℝ) * ((m - j).choose r : ℝ) * (-1 : ℝ) ^ r * p ^ (n + (j + r)) := by
    intro j _
    have hpow : (1 - p) ^ (m - j) =
        ∑ r ∈ Finset.range (m - j + 1), (-1 : ℝ) ^ r * ((m - j).choose r : ℝ) * p ^ r := by
      have hsub : 1 - p = -p + 1 := by ring
      rw [hsub, add_pow]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [one_pow, mul_one, neg_pow]
      ring
    rw [hpow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [pow_add, pow_add]
    ring
  rw [Finset.sum_congr rfl hexpand, Finset.sum_sigma']
  have hdiag : (∑ x ∈ (Finset.range (m + 1)).sigma (fun j ↦ Finset.range (m - j + 1)),
      (N.choose (n + x.1) : ℝ) * ((m - x.1).choose x.2 : ℝ) * (-1 : ℝ) ^ x.2 *
        p ^ (n + (x.1 + x.2))) =
      ∑ k ∈ Finset.range (m + 1),
        (∑ j ∈ Finset.range (k + 1),
          (N.choose (n + j) : ℝ) * ((m - j).choose (k - j) : ℝ) * (-1 : ℝ) ^ (k - j)) *
          p ^ (n + k) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ ↦ ⟨x.1 + x.2, x.1⟩) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hx
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]
      dsimp only
      omega
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 : x₁.1 + x₁.2 = x₂.1 + x₂.2 := congrArg Sigma.fst heq
      have h2 : x₁.1 = x₂.1 := congrArg Sigma.snd heq
      exact Sigma.ext (by omega) (heq_of_eq (by omega))
    · intro y hy
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hy
      refine ⟨⟨y.2, y.1 - y.2⟩, ?_, ?_⟩
      · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]
        dsimp only
        omega
      · exact Sigma.ext (by dsimp only; omega) (heq_of_eq rfl)
    · intro x _
      dsimp only
      have hsub : (x.1 + x.2) - x.1 = x.2 := by omega
      rw [hsub]
  rw [hdiag, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hk_le : k ≤ m := by omega
  have hinner : (∑ j ∈ Finset.range (k + 1),
      (N.choose (n + j) : ℝ) * ((m - j).choose (k - j) : ℝ) * (-1 : ℝ) ^ (k - j)) =
      (-1 : ℝ) ^ k * (N.choose (n + k) : ℝ) * ((n + k - 1).choose k : ℝ) := by
    have hterm_eq : ∀ j ∈ Finset.range (k + 1),
        (N.choose (n + j) : ℝ) * ((m - j).choose (k - j) : ℝ) * (-1 : ℝ) ^ (k - j) =
          (N.choose (n + k) : ℝ) *
            ((-1 : ℝ) ^ (k - j) * ((n + k).choose (k - j) : ℝ)) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hch : (N.choose (n + j) : ℝ) * ((m - j).choose (k - j) : ℝ) =
          (N.choose (n + k) : ℝ) * ((n + k).choose (k - j) : ℝ) := by
        exact_mod_cast choose_mul_choose_eq_choose_mul_choose (by omega) (by omega)
      calc (N.choose (n + j) : ℝ) * ((m - j).choose (k - j) : ℝ) * (-1 : ℝ) ^ (k - j)
          = (N.choose (n + k) : ℝ) * ((n + k).choose (k - j) : ℝ) * (-1 : ℝ) ^ (k - j) := by
              rw [hch]
        _ = (N.choose (n + k) : ℝ) *
              ((-1 : ℝ) ^ (k - j) * ((n + k).choose (k - j) : ℝ)) := by ring
    have href := Finset.sum_range_reflect
      (fun r ↦ (-1 : ℝ) ^ r * ((n + k).choose r : ℝ)) (k + 1)
    simp only [Nat.add_sub_cancel] at href
    rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum, href, alternating_choose_add_sum hn k]
    ring
  rw [hinner, ← hypergeom_coeff_eq_choose hn hnN hk_le, pow_add]
  ring

/-- Ascending Pochhammer–Gamma series representation of `I_p(n, N - n + 1)`
(`template.tex:267-272`, Equation (18)): for `1 ≤ n ≤ N` and `0 ≤ p ≤ 1`,
`I_p(n, N - n + 1) = Γ(N + 1) ∑_{k=0}^{N-n} (n - N)_k (1 / Γ(n))`
`× (1 / ((n + k) k! Γ(N - n + 1))) p^{n+k}`.
Note: `Γ(N - n + 1)` and `k!` correct the typographical omission of `k!` and `Γ(N - n)` in
`template.tex:271` (at `n = N`, `Γ(N - n)` would evaluate at `0`). -/
theorem regularizedIncompleteBeta_nat_eq_pochhammer_sum {N n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    TauCeti.regularizedIncompleteBeta (n : ℝ) ((N : ℝ) - (n : ℝ) + 1) p =
      Real.Gamma ((N : ℝ) + 1) *
        ∑ k ∈ Finset.range (N - n + 1),
          (ascPochhammer ℝ k).eval ((n : ℝ) - (N : ℝ)) *
            (1 / Real.Gamma (n : ℝ)) *
            (1 / (((n : ℝ) + k) * (k.factorial : ℝ) *
              Real.Gamma ((N : ℝ) - (n : ℝ) + 1))) * p ^ (n + k) := by
  rw [regularizedIncompleteBeta_nat_eq_gaussHypergeom hn hnN hp0 hp1,
    gaussHypergeomTerminating_def, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hsplit : (ascPochhammer ℝ k).eval (n : ℝ) * (ascPochhammer ℝ k).eval ((n : ℝ) - (N : ℝ)) /
      ((ascPochhammer ℝ k).eval ((n : ℝ) + 1) * (k.factorial : ℝ)) =
      ((ascPochhammer ℝ k).eval (n : ℝ) / (ascPochhammer ℝ k).eval ((n : ℝ) + 1)) *
        ((ascPochhammer ℝ k).eval ((n : ℝ) - (N : ℝ)) / (k.factorial : ℝ)) := by ring
  rw [hsplit, ascPochhammer_nat_div_succ hn k, pow_add]
  field_simp [hn_ne]

/-! ### Second-Derivative Log-Concavity Tests (`template.tex:276-325`) -/

/-- The ascending Pochhammer polynomial evaluated at `x` equals the finite product
`∏_{j=0}^{k-1} (x + j)`. -/
theorem ascPochhammer_eval_eq_prod (k : ℕ) (x : ℝ) :
    (ascPochhammer ℝ k).eval x = ∏ j ∈ Finset.range k, (x + (j : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, Finset.prod_range_succ, ih]

/-- For `x > 0`, `ln((x)_k) = ∑_{j=0}^{k-1} ln(x + j)`. -/
theorem log_ascPochhammer_eval_eq_sum (k : ℕ) {x : ℝ} (hx : 0 < x) :
    Real.log ((ascPochhammer ℝ k).eval x) =
      ∑ j ∈ Finset.range k, Real.log (x + (j : ℝ)) := by
  rw [ascPochhammer_eval_eq_prod]
  refine Real.log_prod fun j _ ↦ ?_
  have : 0 < x + (j : ℝ) := by positivity
  exact this.ne'

/-- First derivative of `x ↦ ln((x)_k)` on `(0, ∞)` (`template.tex:277-279`):
`(d/dx) ln((x)_k) = ∑_{j=0}^{k-1} 1 / (x + j)`. -/
theorem hasDerivAt_log_ascPochhammer (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y ↦ Real.log ((ascPochhammer ℝ k).eval y))
      (∑ j ∈ Finset.range k, 1 / (x + (j : ℝ))) x := by
  have hev : (fun y ↦ Real.log ((ascPochhammer ℝ k).eval y)) =ᶠ[𝓝 x]
      fun y ↦ ∑ j ∈ Finset.range k, Real.log (y + (j : ℝ)) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact log_ascPochhammer_eval_eq_sum k hy
  have hsum : HasDerivAt (∑ j ∈ Finset.range k, fun y : ℝ ↦ Real.log (y + (j : ℝ)))
      (∑ j ∈ Finset.range k, 1 / (x + (j : ℝ))) x := by
    refine HasDerivAt.sum fun j _ ↦ ?_
    have hxj : x + (j : ℝ) ≠ 0 := by positivity
    have hd := ((hasDerivAt_id' x).add_const (j : ℝ)).log hxj
    simpa [one_div] using hd
  refine hsum.congr_of_eventuallyEq (hev.trans (Eventually.of_forall fun y ↦ ?_))
  simp only [Finset.sum_apply]

/-- Second derivative test for the ascending Pochhammer symbol (`template.tex:279-280`): for
`1 ≤ k` and `0 < x`,
`(d²/dx²) ln((x)_k) = - ∑_{j=0}^{k-1} 1 / (x + j)² = ψ^(1)(x + k) - ψ^(1)(x) < 0`. -/
theorem hasDeriv2At_log_ascPochhammer {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv (fun y ↦ Real.log ((ascPochhammer ℝ k).eval y)))
      (- ∑ j ∈ Finset.range k, 1 / (x + (j : ℝ)) ^ 2) x ∧
    - ∑ j ∈ Finset.range k, 1 / (x + (j : ℝ)) ^ 2 =
      Real.polygamma 1 (x + k) - Real.polygamma 1 x ∧
    - ∑ j ∈ Finset.range k, 1 / (x + (j : ℝ)) ^ 2 < 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have hev : deriv (fun y ↦ Real.log ((ascPochhammer ℝ k).eval y)) =ᶠ[𝓝 x]
        fun y ↦ ∑ j ∈ Finset.range k, 1 / (y + (j : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact (hasDerivAt_log_ascPochhammer k hy).deriv
    have hsum : HasDerivAt (∑ j ∈ Finset.range k, fun y : ℝ ↦ 1 / (y + (j : ℝ)))
        (∑ j ∈ Finset.range k, (-1 : ℝ) / (x + (j : ℝ)) ^ 2) x := by
      refine HasDerivAt.sum fun j _ ↦ ?_
      have hxj : x + (j : ℝ) ≠ 0 := by positivity
      have hd := ((hasDerivAt_id' x).add_const (j : ℝ)).inv hxj
      refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
      · simp [one_div]
      · ring
    have heq_sum : (∑ j ∈ Finset.range k, (-1 : ℝ) / (x + (j : ℝ)) ^ 2) =
        - ∑ j ∈ Finset.range k, 1 / (x + (j : ℝ)) ^ 2 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [← heq_sum]
    refine hsum.congr_of_eventuallyEq (hev.trans (Eventually.of_forall fun y ↦ ?_))
    simp only [Finset.sum_apply]
  · rw [Real.polygamma_add_nat_of_pos (le_refl 1) hx k, add_sub_cancel_left,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one, pow_two]
    ring
  · rw [neg_lt_zero]
    refine Finset.sum_pos (fun j _ ↦ ?_) ⟨0, Finset.mem_range.2 (by omega)⟩
    positivity

/-- Continuous trigamma inequality stated in `template.tex:283-285` for
`F₂(x) = 1 / (x Γ(x)) = 1 / Γ(x + 1)`: `ψ^(1)(x + 1) - 2 ψ^(1)(x) < 0` for all `x > 0`.
(Note: `template.tex:284` writes `ψ^(1)(x + 1) - 2 ψ^(1)(x)` for `(d²/dx²) ln F₂(x)`, which
differs from the true second derivative `-ψ^(1)(x + 1)` of `-ln Γ(x + 1)`, though both are
strictly negative for `x > 0`.) -/
theorem polygamma_one_add_one_sub_two_mul_neg {x : ℝ} (hx : 0 < x) :
    Real.polygamma 1 (x + 1) - 2 * Real.polygamma 1 x < 0 := by
  rw [Real.polygamma_add_one_of_pos (le_refl 1) hx]
  have hpsi : 0 < Real.polygamma 1 x := by
    simpa using Real.neg_one_pow_mul_polygamma_pos (le_refl 1) hx
  have hsq : 0 < 1 / x ^ 2 := by positivity
  norm_num
  have hneg : -1 / x ^ 2 = -(1 / x ^ 2) := by ring
  linarith

/-- Discrete strict log-concavity of `F₂(n) = 1 / (n Γ(n)) = 1 / n!` for `1 ≤ n`
(`template.tex:271, 282-285`):
`ln F₂(n + 2) - 2 ln F₂(n + 1) + ln F₂(n) = ln(n + 1) - ln(n + 2) < 0`. -/
theorem strictLogConcave_inv_n_mul_factorial {n : ℕ} (hn : 1 ≤ n) :
    Real.log (1 / (((n + 2 : ℕ) : ℝ) * Real.Gamma ((n + 2 : ℕ) : ℝ))) -
      2 * Real.log (1 / (((n + 1 : ℕ) : ℝ) * Real.Gamma ((n + 1 : ℕ) : ℝ))) +
      Real.log (1 / ((n : ℝ) * Real.Gamma (n : ℝ))) < 0 := by
  have hfac : ∀ m : ℕ, 1 ≤ m →
      Real.log (1 / ((m : ℝ) * Real.Gamma (m : ℝ))) = -Real.log (m.factorial : ℝ) := by
    intro m hm
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [← Real.Gamma_add_one hm_ne, Real.Gamma_nat_eq_factorial, one_div, Real.log_inv]
  rw [hfac (n + 2) (by omega), hfac (n + 1) (by omega), hfac n hn]
  have hf0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  have hf1 : ((n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (n + 1).factorial_ne_zero
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  have h1 : Real.log (((n + 1).factorial : ℕ) : ℝ) =
      Real.log ((n : ℝ) + 1) + Real.log (n.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Real.log_mul hn1 hf0]
  have h2 : Real.log (((n + 2).factorial : ℕ) : ℝ) =
      Real.log ((n : ℝ) + 2) + Real.log (((n + 1).factorial : ℕ) : ℝ) := by
    have hcast : ((n + 1 + 1 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
    rw [Nat.factorial_succ, Nat.cast_mul, hcast, Real.log_mul hn2 hf1]
  have hlt : Real.log ((n : ℝ) + 1) < Real.log ((n : ℝ) + 2) :=
    Real.log_lt_log (by positivity) (by linarith)
  linarith

/-- Positive-weighted Rayleigh SNR integrals preserve log-convexity in the threshold `λ` (by
Young's inequality; contrast `template.tex:323`, which reverses log-convexity and log-concavity
for general positive mixtures). -/
theorem logConvexOn_integral_rayleigh {avgGamma : ℝ} (havg : 0 < avgGamma)
    (g : ℝ → ℝ → ℝ)
    (hnonneg : ∀ γ lam, 0 < γ → 0 < lam → 0 ≤ g γ lam)
    (hint : ∀ lam, 0 < lam →
      IntegrableOn (fun γ ↦ g γ lam * rayleighSnrPDF avgGamma γ) (Ioi 0))
    (hlogconv : ∀ γ, 0 < γ → ∀ lam₁ lam₂ θ, 0 < lam₁ → 0 < lam₂ → θ ∈ Ioo (0 : ℝ) 1 →
      g γ (θ * lam₁ + (1 - θ) * lam₂) ≤ g γ lam₁ ^ θ * g γ lam₂ ^ (1 - θ)) :
    ∀ lam₁ lam₂ θ, 0 < lam₁ → 0 < lam₂ → θ ∈ Ioo (0 : ℝ) 1 →
      (∫ γ in Ioi (0 : ℝ), g γ (θ * lam₁ + (1 - θ) * lam₂) * rayleighSnrPDF avgGamma γ) ≤
        (∫ γ in Ioi (0 : ℝ), g γ lam₁ * rayleighSnrPDF avgGamma γ) ^ θ *
          (∫ γ in Ioi (0 : ℝ), g γ lam₂ * rayleighSnrPDF avgGamma γ) ^ (1 - θ) := by
  intro lam₁ lam₂ θ hlam₁ hlam₂ hθ
  have hr : 0 < avgGamma⁻¹ := inv_pos.2 havg
  have hθ1 : 0 < θ := hθ.1
  have hθ2 : 0 < 1 - θ := sub_pos.2 hθ.2
  have hlamθ : 0 < θ * lam₁ + (1 - θ) * lam₂ := by positivity
  let I : ℝ → ℝ := fun lam ↦ ∫ γ in Ioi (0 : ℝ), g γ lam * rayleighSnrPDF avgGamma γ
  change I (θ * lam₁ + (1 - θ) * lam₂) ≤ I lam₁ ^ θ * I lam₂ ^ (1 - θ)
  have hI_nonneg : ∀ lam, 0 < lam → 0 ≤ I lam := fun lam hlam ↦
    setIntegral_nonneg measurableSet_Ioi fun γ hγ ↦
      mul_nonneg (hnonneg γ lam hγ hlam) (ProbabilityTheory.exponentialPDFReal_nonneg hr γ)
  have hI1 : 0 ≤ I lam₁ := hI_nonneg lam₁ hlam₁
  have hI2 : 0 ≤ I lam₂ := hI_nonneg lam₂ hlam₂
  rcases hI1.eq_or_lt with hI1_zero | hI1_pos
  · rw [← hI1_zero, Real.zero_rpow hθ1.ne', zero_mul]
    have hae0 : (fun γ ↦ g γ lam₁ * rayleighSnrPDF avgGamma γ) =ᵐ[volume.restrict (Ioi 0)] 0 := by
      rw [← integral_eq_zero_iff_of_nonneg_ae]
      · exact hI1_zero.symm
      · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with γ hγ
        exact mul_nonneg (hnonneg γ lam₁ hγ hlam₁)
          (ProbabilityTheory.exponentialPDFReal_nonneg hr γ)
      · exact hint lam₁ hlam₁
    have hIθ_zero : I (θ * lam₁ + (1 - θ) * lam₂) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae0, ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi]
        with γ hγ0 hγ
      simp only [Pi.zero_apply, mul_eq_zero] at hγ0 ⊢
      have hf_ne : rayleighSnrPDF avgGamma γ ≠ 0 :=
        (ProbabilityTheory.exponentialPDFReal_pos hr hγ).ne'
      have hg1 : g γ lam₁ = 0 := hγ0.resolve_right hf_ne
      have hle := hlogconv γ hγ lam₁ lam₂ θ hlam₁ hlam₂ hθ
      rw [hg1, Real.zero_rpow hθ1.ne', zero_mul] at hle
      left
      exact le_antisymm hle (hnonneg γ _ hγ hlamθ)
    rw [hIθ_zero]
  rcases hI2.eq_or_lt with hI2_zero | hI2_pos
  · rw [← hI2_zero, Real.zero_rpow hθ2.ne', mul_zero]
    have hae0 : (fun γ ↦ g γ lam₂ * rayleighSnrPDF avgGamma γ) =ᵐ[volume.restrict (Ioi 0)] 0 := by
      rw [← integral_eq_zero_iff_of_nonneg_ae]
      · exact hI2_zero.symm
      · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with γ hγ
        exact mul_nonneg (hnonneg γ lam₂ hγ hlam₂)
          (ProbabilityTheory.exponentialPDFReal_nonneg hr γ)
      · exact hint lam₂ hlam₂
    have hIθ_zero : I (θ * lam₁ + (1 - θ) * lam₂) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae0, ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi]
        with γ hγ0 hγ
      simp only [Pi.zero_apply, mul_eq_zero] at hγ0 ⊢
      have hf_ne : rayleighSnrPDF avgGamma γ ≠ 0 :=
        (ProbabilityTheory.exponentialPDFReal_pos hr hγ).ne'
      have hg2 : g γ lam₂ = 0 := hγ0.resolve_right hf_ne
      have hle := hlogconv γ hγ lam₁ lam₂ θ hlam₁ hlam₂ hθ
      rw [hg2, Real.zero_rpow hθ2.ne', mul_zero] at hle
      left
      exact le_antisymm hle (hnonneg γ _ hγ hlamθ)
    rw [hIθ_zero]
  let C := I lam₁ ^ θ * I lam₂ ^ (1 - θ)
  have hC : 0 < C := mul_pos (Real.rpow_pos_of_pos hI1_pos θ) (Real.rpow_pos_of_pos hI2_pos (1 - θ))
  rw [← div_le_one hC]
  have hpt : ∀ γ ∈ Ioi (0 : ℝ),
      (g γ (θ * lam₁ + (1 - θ) * lam₂) * rayleighSnrPDF avgGamma γ) / C ≤
        θ * ((g γ lam₁ * rayleighSnrPDF avgGamma γ) / I lam₁) +
          (1 - θ) * ((g γ lam₂ * rayleighSnrPDF avgGamma γ) / I lam₂) := by
    intro γ hγ
    have hf : 0 ≤ rayleighSnrPDF avgGamma γ := ProbabilityTheory.exponentialPDFReal_nonneg hr γ
    have hg1 : 0 ≤ g γ lam₁ := hnonneg γ lam₁ hγ hlam₁
    have hg2 : 0 ≤ g γ lam₂ := hnonneg γ lam₂ hγ hlam₂
    have hu : 0 ≤ (g γ lam₁ * rayleighSnrPDF avgGamma γ) / I lam₁ := by positivity
    have hv : 0 ≤ (g γ lam₂ * rayleighSnrPDF avgGamma γ) / I lam₂ := by positivity
    have hyoung := Real.geom_mean_le_arith_mean2_weighted hθ1.le hθ2.le hu hv (by ring)
    have hf_pow : rayleighSnrPDF avgGamma γ ^ θ * rayleighSnrPDF avgGamma γ ^ (1 - θ) =
        rayleighSnrPDF avgGamma γ := by
      rcases hf.eq_or_lt with hf0 | hf_pos
      · rw [← hf0, Real.zero_rpow hθ1.ne', zero_mul]
      · rw [← Real.rpow_add hf_pos, add_sub_cancel, Real.rpow_one]
    have hgeom_eq : ((g γ lam₁ * rayleighSnrPDF avgGamma γ) / I lam₁) ^ θ *
        ((g γ lam₂ * rayleighSnrPDF avgGamma γ) / I lam₂) ^ (1 - θ) =
        (g γ lam₁ ^ θ * g γ lam₂ ^ (1 - θ)) * rayleighSnrPDF avgGamma γ / C := by
      rw [Real.div_rpow (mul_nonneg hg1 hf) hI1_pos.le,
        Real.div_rpow (mul_nonneg hg2 hf) hI2_pos.le,
        Real.mul_rpow hg1 hf, Real.mul_rpow hg2 hf, div_mul_div_comm]
      dsimp only [C]
      congr 1
      calc (g γ lam₁ ^ θ * rayleighSnrPDF avgGamma γ ^ θ) *
            (g γ lam₂ ^ (1 - θ) * rayleighSnrPDF avgGamma γ ^ (1 - θ))
          = (g γ lam₁ ^ θ * g γ lam₂ ^ (1 - θ)) *
              (rayleighSnrPDF avgGamma γ ^ θ * rayleighSnrPDF avgGamma γ ^ (1 - θ)) := by ring
        _ = (g γ lam₁ ^ θ * g γ lam₂ ^ (1 - θ)) * rayleighSnrPDF avgGamma γ := by rw [hf_pow]
    calc (g γ (θ * lam₁ + (1 - θ) * lam₂) * rayleighSnrPDF avgGamma γ) / C
        ≤ (g γ lam₁ ^ θ * g γ lam₂ ^ (1 - θ)) * rayleighSnrPDF avgGamma γ / C := by
            gcongr
            exact hlogconv γ hγ lam₁ lam₂ θ hlam₁ hlam₂ hθ
      _ = ((g γ lam₁ * rayleighSnrPDF avgGamma γ) / I lam₁) ^ θ *
            ((g γ lam₂ * rayleighSnrPDF avgGamma γ) / I lam₂) ^ (1 - θ) := hgeom_eq.symm
      _ ≤ θ * ((g γ lam₁ * rayleighSnrPDF avgGamma γ) / I lam₁) +
            (1 - θ) * ((g γ lam₂ * rayleighSnrPDF avgGamma γ) / I lam₂) := hyoung
  have hint_lhs : IntegrableOn
      (fun γ ↦ (g γ (θ * lam₁ + (1 - θ) * lam₂) * rayleighSnrPDF avgGamma γ) / C) (Ioi 0) :=
    (hint _ hlamθ).div_const C
  have hint_rhs : IntegrableOn
      (fun γ ↦ θ * ((g γ lam₁ * rayleighSnrPDF avgGamma γ) / I lam₁) +
        (1 - θ) * ((g γ lam₂ * rayleighSnrPDF avgGamma γ) / I lam₂)) (Ioi 0) :=
    ((hint lam₁ hlam₁).div_const (I lam₁) |>.const_mul θ).add
      ((hint lam₂ hlam₂).div_const (I lam₂) |>.const_mul (1 - θ))
  have hmono := setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi hpt
  rw [integral_div, integral_add
      ((hint lam₁ hlam₁).div_const (I lam₁) |>.const_mul θ)
      ((hint lam₂ hlam₂).div_const (I lam₂) |>.const_mul (1 - θ)),
    integral_const_mul, integral_const_mul, integral_div, integral_div] at hmono
  change I (θ * lam₁ + (1 - θ) * lam₂) / C ≤ θ * (I lam₁ / I lam₁) + (1 - θ) * (I lam₂ / I lam₂)
    at hmono
  rw [div_self hI1_pos.ne', div_self hI2_pos.ne'] at hmono
  linarith

/-- When `g γ λ = a γ * b λ` separates multiplicatively with `a ≥ 0` integrable against the
Rayleigh SNR PDF and `b ≥ 0` log-concave in `λ`, the Rayleigh-averaged integral preserves
log-concavity. -/
theorem logConcaveOn_integral_rayleigh_mul_separable {avgGamma : ℝ} (havg : 0 < avgGamma)
    (a b : ℝ → ℝ)
    (ha_nonneg : ∀ γ, 0 < γ → 0 ≤ a γ)
    (hb_nonneg : ∀ lam, 0 < lam → 0 ≤ b lam)
    (hb_logconc : ∀ lam₁ lam₂ θ, 0 < lam₁ → 0 < lam₂ → θ ∈ Ioo (0 : ℝ) 1 →
      b lam₁ ^ θ * b lam₂ ^ (1 - θ) ≤ b (θ * lam₁ + (1 - θ) * lam₂)) :
    ∀ lam₁ lam₂ θ, 0 < lam₁ → 0 < lam₂ → θ ∈ Ioo (0 : ℝ) 1 →
      (∫ γ in Ioi (0 : ℝ), (a γ * b lam₁) * rayleighSnrPDF avgGamma γ) ^ θ *
        (∫ γ in Ioi (0 : ℝ), (a γ * b lam₂) * rayleighSnrPDF avgGamma γ) ^ (1 - θ) ≤
          ∫ γ in Ioi (0 : ℝ),
            (a γ * b (θ * lam₁ + (1 - θ) * lam₂)) * rayleighSnrPDF avgGamma γ := by
  intro lam₁ lam₂ θ hlam₁ hlam₂ hθ
  have hr : 0 < avgGamma⁻¹ := inv_pos.2 havg
  have hθ1 : 0 < θ := hθ.1
  let A := ∫ γ in Ioi (0 : ℝ), a γ * rayleighSnrPDF avgGamma γ
  have hA : 0 ≤ A := setIntegral_nonneg measurableSet_Ioi fun γ hγ ↦
    mul_nonneg (ha_nonneg γ hγ) (ProbabilityTheory.exponentialPDFReal_nonneg hr γ)
  have hfactor : ∀ lam : ℝ,
      (∫ γ in Ioi (0 : ℝ), (a γ * b lam) * rayleighSnrPDF avgGamma γ) = A * b lam := by
    intro lam
    have heq : (fun γ ↦ (a γ * b lam) * rayleighSnrPDF avgGamma γ) =
        fun γ ↦ b lam * (a γ * rayleighSnrPDF avgGamma γ) := by ext γ; ring
    rw [heq, integral_const_mul, mul_comm]
  rw [hfactor lam₁, hfactor lam₂, hfactor (θ * lam₁ + (1 - θ) * lam₂),
    Real.mul_rpow hA (hb_nonneg lam₁ hlam₁), Real.mul_rpow hA (hb_nonneg lam₂ hlam₂)]
  have hA_pow : A ^ θ * A ^ (1 - θ) = A := by
    rcases hA.eq_or_lt with hA0 | hA_pos
    · rw [← hA0, Real.zero_rpow hθ1.ne', zero_mul]
    · rw [← Real.rpow_add hA_pos, add_sub_cancel, Real.rpow_one]
  calc (A ^ θ * b lam₁ ^ θ) * (A ^ (1 - θ) * b lam₂ ^ (1 - θ))
      = (A ^ θ * A ^ (1 - θ)) * (b lam₁ ^ θ * b lam₂ ^ (1 - θ)) := by ring
    _ = A * (b lam₁ ^ θ * b lam₂ ^ (1 - θ)) := by rw [hA_pow]
    _ ≤ A * b (θ * lam₁ + (1 - θ) * lam₂) :=
        mul_le_mul_of_nonneg_left (hb_logconc lam₁ lam₂ θ hlam₁ hlam₂ hθ) hA

/-- For `M = 2` (two real / one complex sample) and `avgGamma > 0`, the Rayleigh-averaged
detection probability `λ ↦ P̄_D(2, λ, γ̄) = exp(-λ / (2(1 + γ̄)))` is log-concave on `(0, ∞)`. -/
theorem logConcaveOn_avgLocalDetectionProb_two {avgGamma : ℝ} (havg : 0 < avgGamma) :
    ∀ lam₁ lam₂ θ, 0 < lam₁ → 0 < lam₂ → θ ∈ Ioo (0 : ℝ) 1 →
      (avgLocalDetectionProb 2 lam₁ avgGamma) ^ θ *
        (avgLocalDetectionProb 2 lam₂ avgGamma) ^ (1 - θ) ≤
          avgLocalDetectionProb 2 (θ * lam₁ + (1 - θ) * lam₂) avgGamma := by
  intro lam₁ lam₂ θ hlam₁ hlam₂ hθ
  have hθ1 : 0 < θ := hθ.1
  have hθ2 : 0 < 1 - θ := sub_pos.2 hθ.2
  have hlamθ : 0 < θ * lam₁ + (1 - θ) * lam₂ := by positivity
  rw [avgLocalDetectionProb_two hlam₁.le havg, avgLocalDetectionProb_two hlam₂.le havg,
    avgLocalDetectionProb_two hlamθ.le havg, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hden : 2 * (1 + avgGamma) ≠ 0 := by positivity
  field_simp [hden]
  linarith

/-- Nonnegative real powers `p ≥ 0` preserve log-concavity (`F_4(n, k) = \overline{P}_D^{n + k}`
in `template.tex:271`). -/
theorem logConcaveOn_rpow_of_nonneg {h : ℝ → ℝ}
    (hh_nonneg : ∀ x, 0 < x → 0 ≤ h x)
    (hh_logconc : ∀ x y θ, 0 < x → 0 < y → θ ∈ Ioo (0 : ℝ) 1 →
      h x ^ θ * h y ^ (1 - θ) ≤ h (θ * x + (1 - θ) * y))
    {p : ℝ} (hp : 0 ≤ p) :
    ∀ x y θ, 0 < x → 0 < y → θ ∈ Ioo (0 : ℝ) 1 →
      ((h x) ^ p) ^ θ * ((h y) ^ p) ^ (1 - θ) ≤ (h (θ * x + (1 - θ) * y)) ^ p := by
  intro x y θ hx hy hθ
  rw [← Real.rpow_mul (hh_nonneg x hx), ← Real.rpow_mul (hh_nonneg y hy),
    mul_comm p θ, mul_comm p (1 - θ),
    Real.rpow_mul (hh_nonneg x hx), Real.rpow_mul (hh_nonneg y hy),
    ← Real.mul_rpow (Real.rpow_nonneg (hh_nonneg x hx) θ)
      (Real.rpow_nonneg (hh_nonneg y hy) (1 - θ))]
  exact Real.rpow_le_rpow
    (mul_nonneg (Real.rpow_nonneg (hh_nonneg x hx) θ) (Real.rpow_nonneg (hh_nonneg y hy) (1 - θ)))
    (hh_logconc x y θ hx hy hθ) hp

/-! ### Discrete Convexity, Repaired `O(log₂ N)` Integer Bisection, and Global Optimality -/

/-- Discrete midpoint convexity of `f : ℕ → ℝ` on `{a, ..., b}`: second forward differences are
nonnegative (`2 f(n + 1) ≤ f(n) + f(n + 2)` for all `a ≤ n` with `n + 2 ≤ b`). -/
@[expose] def DiscreteConvexOnIcc (f : ℕ → ℝ) (a b : ℕ) : Prop :=
  ∀ n : ℕ, a ≤ n → n + 2 ≤ b → 2 * f (n + 1) ≤ f n + f (n + 2)

@[simp]
theorem discreteConvexOnIcc_def (f : ℕ → ℝ) (a b : ℕ) :
    DiscreteConvexOnIcc f a b =
      ∀ n : ℕ, a ≤ n → n + 2 ≤ b → 2 * f (n + 1) ≤ f n + f (n + 2) := rfl

/-- Discrete log-concavity of a positive sequence `Q : ℕ → ℝ` on `{a, ..., b}`
(`Q(n) * Q(n + 2) ≤ Q(n + 1)^2`) implies discrete convexity of `n ↦ -Real.log (Q n)`. -/
theorem discreteConvexOnIcc_neg_log_of_logConcave {Q : ℕ → ℝ} {a b : ℕ}
    (hpos : ∀ n : ℕ, a ≤ n → n ≤ b → 0 < Q n)
    (hlogconc : ∀ n : ℕ, a ≤ n → n + 2 ≤ b → Q n * Q (n + 2) ≤ Q (n + 1) ^ 2) :
    DiscreteConvexOnIcc (fun n ↦ -Real.log (Q n)) a b := by
  intro n han hnb
  have hp0 : 0 < Q n := hpos n han (by omega)
  have hp1 : 0 < Q (n + 1) := hpos (n + 1) (by omega) (by omega)
  have hp2 : 0 < Q (n + 2) := hpos (n + 2) (by omega) hnb
  have hlog : Real.log (Q n * Q (n + 2)) ≤ Real.log (Q (n + 1) ^ 2) :=
    Real.log_le_log (mul_pos hp0 hp2) (hlogconc n han hnb)
  rw [Real.log_mul hp0.ne' hp2.ne', Real.log_pow, Nat.cast_ofNat] at hlog
  linarith

private lemma discreteConvexOnIcc_diff_mono {f : ℕ → ℝ} {a b : ℕ}
    (hconv : DiscreteConvexOnIcc f a b) {i j : ℕ} (hai : a ≤ i) (hij : i ≤ j) (hjb : j + 1 ≤ b) :
    f (i + 1) - f i ≤ f (j + 1) - f j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep := hconv (i + d) (by omega) (by omega)
    have hih := ih (by omega) (by omega)
    have h1 : i + (d + 1) = (i + d) + 1 := by omega
    have h2 : i + d + 1 + 1 = (i + d) + 2 := by omega
    rw [h1, h2]
    linarith

private lemma discreteConvexOnIcc_mono_right {f : ℕ → ℝ} {a b : ℕ}
    (hconv : DiscreteConvexOnIcc f a b) {m x : ℕ} (ham : a ≤ m) (hmx : m ≤ x) (hxb : x ≤ b)
    (hstep0 : m < b → f m ≤ f (m + 1)) :
    f m ≤ f x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmx
  induction d with
  | zero => simp
  | succ d ih =>
    have hmb : m < b := by omega
    have h0 := hstep0 hmb
    have hdiff := discreteConvexOnIcc_diff_mono hconv ham (by omega : m ≤ m + d) (by omega)
    have hih := ih (by omega) (by omega)
    have h1 : m + (d + 1) = (m + d) + 1 := by omega
    rw [h1]
    linarith

private lemma discreteConvexOnIcc_mono_left {f : ℕ → ℝ} {a b : ℕ}
    (hconv : DiscreteConvexOnIcc f a b) {m x : ℕ} (hax : a ≤ x) (hxm : x ≤ m) (hmb : m ≤ b)
    (hstep0 : a < m → f m ≤ f (m - 1)) :
    f m ≤ f x := by
  obtain ⟨d, hmd⟩ := Nat.exists_eq_add_of_le hxm
  have hx_eq : x = m - d := by omega
  subst hx_eq
  induction d with
  | zero => simp
  | succ d ih =>
    have ham : a < m := by omega
    have h0 := hstep0 ham
    have hprev : m - (d + 1) + 1 = m - d := by omega
    have hdiff := discreteConvexOnIcc_diff_mono hconv hax (by omega : m - (d + 1) ≤ m - 1)
      (by omega : m - 1 + 1 ≤ b)
    have hsub1 : m - 1 + 1 = m := by omega
    rw [hprev, hsub1] at hdiff
    have hih := ih (by omega) (by omega) (by omega)
    linarith

/-- Any discrete local minimum `n₀ ∈ {a, ..., b}` of a discretely convex function `f` is a global
minimum on `Set.Icc a b`. -/
theorem discreteConvexOnIcc_isMinOn_of_localMin {f : ℕ → ℝ} {a b n₀ : ℕ}
    (hconv : DiscreteConvexOnIcc f a b) (hn₀ : n₀ ∈ Set.Icc a b)
    (hleft : a < n₀ → f n₀ ≤ f (n₀ - 1))
    (hright : n₀ < b → f n₀ ≤ f (n₀ + 1)) :
    IsMinOn f (Set.Icc a b) n₀ := by
  intro x hx
  rcases le_total x n₀ with hxn | hnx
  · exact discreteConvexOnIcc_mono_left hconv hx.1 hxn hn₀.2 hleft
  · exact discreteConvexOnIcc_mono_right hconv hn₀.1 hnx hx.2 hright

/-- Recursive interval-halving search on `[lo, hi]` for minimizing `f : ℕ → ℝ`.
At each step with `lo < hi`, evaluates `mid = (lo + hi) / 2` and `mid + 1` (both guaranteed to lie
in `[lo, hi]`) and halves the search interval. -/
@[expose] def integerBisectionLoop (f : ℕ → ℝ) (lo hi : ℕ) : ℕ :=
  if h : lo < hi then
    let mid := (lo + hi) / 2
    if f mid ≤ f (mid + 1) then
      integerBisectionLoop f lo mid
    else
      integerBisectionLoop f (mid + 1) hi
  else
    lo
termination_by hi - lo
decreasing_by
  all_goals omega

/-- Step counter for `integerBisectionLoop`. -/
@[expose] def integerBisectionStepsLoop (f : ℕ → ℝ) (lo hi : ℕ) : ℕ :=
  if h : lo < hi then
    let mid := (lo + hi) / 2
    1 + if f mid ≤ f (mid + 1) then
      integerBisectionStepsLoop f lo mid
    else
      integerBisectionStepsLoop f (mid + 1) hi
  else
    0
termination_by hi - lo
decreasing_by
  all_goals omega

/-- Repaired `O(log₂ N)` integer bisection algorithm on `{1, ..., N}` (`template.tex:342-362`),
maintaining a valid integer bracket `[lo, hi] ⊆ [1, N]` for arbitrary `N ≥ 1` (even or odd). -/
@[expose] def integerBisection (f : ℕ → ℝ) (N : ℕ) : ℕ :=
  integerBisectionLoop f 1 N

@[simp]
theorem integerBisection_def (f : ℕ → ℝ) (N : ℕ) :
    integerBisection f N = integerBisectionLoop f 1 N := rfl

/-- Number of midpoint comparison steps executed by `integerBisection f N`. -/
@[expose] def integerBisectionSteps (f : ℕ → ℝ) (N : ℕ) : ℕ :=
  integerBisectionStepsLoop f 1 N

@[simp]
theorem integerBisectionSteps_def (f : ℕ → ℝ) (N : ℕ) :
    integerBisectionSteps f N = integerBisectionStepsLoop f 1 N := rfl

private lemma integerBisectionLoop_mem_Icc (f : ℕ → ℝ) {lo hi : ℕ} (hlohi : lo ≤ hi) :
    integerBisectionLoop f lo hi ∈ Set.Icc lo hi := by
  fun_induction integerBisectionLoop f lo hi with
  | case1 lo hi hlt mid hle ih =>
    have hmid : lo ≤ mid ∧ mid < hi := by simp only [mid]; omega
    have hmem := ih hmid.1
    exact ⟨hmem.1, hmem.2.trans hmid.2.le⟩
  | case2 lo hi hlt mid hgt ih =>
    have hmid : lo ≤ mid ∧ mid < hi := by simp only [mid]; omega
    have hmem := ih hmid.2
    exact ⟨(by omega : lo ≤ mid + 1).trans hmem.1, hmem.2⟩
  | case3 lo hi hge =>
    exact ⟨le_rfl, hlohi⟩

/-- Every iterate and the returned index of `integerBisection f N` lie inside `Set.Icc 1 N`. -/
theorem integerBisection_mem_Icc (f : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    integerBisection f N ∈ Set.Icc 1 N :=
  integerBisectionLoop_mem_Icc f hN

private lemma integerBisectionLoop_isMinOn {f : ℕ → ℝ} {a b lo hi : ℕ}
    (hconv : DiscreteConvexOnIcc f a b) (halo : a ≤ lo) (hlohi : lo ≤ hi) (hhib : hi ≤ b) :
    IsMinOn f (Set.Icc lo hi) (integerBisectionLoop f lo hi) := by
  fun_induction integerBisectionLoop f lo hi with
  | case1 lo hi hlt mid hle ih =>
    have hmid : lo ≤ mid ∧ mid < hi := by simp only [mid]; omega
    have hmin := ih halo hmid.1 (hmid.2.le.trans hhib)
    intro x hx
    rcases le_or_gt x mid with hx_le | hx_gt
    · exact hmin ⟨hx.1, hx_le⟩
    · have hmid_mem : mid ∈ Set.Icc lo mid := ⟨hmid.1, le_rfl⟩
      have hright : f mid ≤ f x :=
        discreteConvexOnIcc_mono_right hconv (halo.trans hmid.1) (by omega : mid ≤ x)
          (hx.2.trans hhib) (fun _ ↦ hle)
      exact (hmin hmid_mem).trans hright
  | case2 lo hi hlt mid hgt ih =>
    have hmid : lo ≤ mid ∧ mid < hi := by simp only [mid]; omega
    have hmin := ih (halo.trans (by omega : lo ≤ mid + 1)) hmid.2 hhib
    intro x hx
    rcases le_or_gt (mid + 1) x with hx_ge | hx_lt
    · exact hmin ⟨hx_ge, hx.2⟩
    · have hmid_mem : mid + 1 ∈ Set.Icc (mid + 1) hi := ⟨le_rfl, hmid.2⟩
      have hleft : f (mid + 1) ≤ f x :=
        discreteConvexOnIcc_mono_left hconv (halo.trans hx.1) (by omega : x ≤ mid + 1)
          (by omega : mid + 1 ≤ b) (fun _ ↦ le_of_not_ge hgt)
      exact (hmin hmid_mem).trans hleft
  | case3 lo hi hge =>
    intro x hx
    rcases hx with ⟨hx1, hx2⟩
    have heq : x = lo := by omega
    rw [heq]
    exact le_rfl

/-- When `f` is discretely convex on `{1, ..., N}`, `integerBisection f N` returns a global
minimizer of `f` on `Set.Icc 1 N`. -/
theorem integerBisection_isMinOn {f : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hconv : DiscreteConvexOnIcc f 1 N) :
    IsMinOn f (Set.Icc 1 N) (integerBisection f N) :=
  integerBisectionLoop_isMinOn hconv le_rfl hN le_rfl

private lemma integerBisectionStepsLoop_le_of_lt_pow (f : ℕ → ℝ) (k : ℕ) :
    ∀ lo hi : ℕ, hi - lo < 2 ^ k → integerBisectionStepsLoop f lo hi ≤ k := by
  induction k with
  | zero =>
    intro lo hi hlt
    rw [integerBisectionStepsLoop, dite_eq_right (fun h ↦ by omega)]
  | succ k ih =>
    intro lo hi hlt
    unfold integerBisectionStepsLoop
    split_ifs with h1
    · dsimp only
      split_ifs with h2
      · have hrec := ih lo ((lo + hi) / 2) (by rw [pow_succ'] at hlt; omega)
        omega
      · have hrec := ih ((lo + hi) / 2 + 1) hi (by rw [pow_succ'] at hlt; omega)
        omega
    · exact Nat.zero_le _

/-- `integerBisection f N` terminates in at most `Nat.clog 2 (N + 1) + 1` midpoint comparisons
(`O(log₂ N)` complexity, `template.tex:367`). -/
theorem integerBisection_steps_le (f : ℕ → ℝ) (N : ℕ) :
    integerBisectionSteps f N ≤ Nat.clog 2 (N + 1) + 1 := by
  rw [integerBisectionSteps_def]
  refine integerBisectionStepsLoop_le_of_lt_pow f (Nat.clog 2 (N + 1) + 1) 1 N ?_
  have hclog : N + 1 ≤ 2 ^ Nat.clog 2 (N + 1) := Nat.le_pow_clog (by decide : 1 < 2) (N + 1)
  have hpow : 2 ^ Nat.clog 2 (N + 1) ≤ 2 ^ (Nat.clog 2 (N + 1) + 1) :=
    Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_succ _)
  omega

/-- Unconditional global optimality for the 2D Neyman–Pearson hard-decision fusion problem
(`template.tex:251-256`): for every `1 ≤ N`, `1 ≤ M`, `0 < avgGamma`, and `α ∈ (0, 1)`, there
exists an optimal voting threshold `n_opt ∈ {1, ..., N}` such that, with
`λ_opt = Φ_M⁻¹(α; n_opt, N)`, we have `0 < λ_opt`, `Q_f(n_opt, λ_opt) = α`, and
`Q_d(n, λ) ≤ Q_d(n_opt, λ_opt)` for every feasible pair `(n, λ)` satisfying `1 ≤ n ≤ N`,
`0 ≤ λ`, and `Q_f(n, λ) = α`. -/
theorem exists_global_neymanPearson_opt {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    {avgGamma alpha : ℝ} (havg : 0 < avgGamma) (ha0 : 0 < alpha) (ha1 : alpha < 1) :
    ∃ n_opt ∈ Set.Icc 1 N,
      let lam_opt := phiAuxInv M alpha (n_opt : ℝ) (N : ℝ)
      0 < lam_opt ∧
      globalFalseAlarmProb N M n_opt lam_opt = alpha ∧
      ∀ (n : ℕ) (lam : ℝ), 1 ≤ n → n ≤ N → 0 ≤ lam →
        globalFalseAlarmProb N M n lam = alpha →
        globalDetectionProb N M n lam avgGamma ≤
          globalDetectionProb N M n_opt lam_opt avgGamma := by
  have hS : (Finset.Icc 1 N).Nonempty := ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hN⟩⟩
  obtain ⟨n_opt, hn_mem, hmax⟩ :=
    Finset.exists_max_image (Finset.Icc 1 N) (reducedDetectionObj N M avgGamma alpha) hS
  rw [Finset.mem_Icc] at hn_mem
  have hred := neymanPearson_reduction_to_1d (N := N) hM havg ha0 ha1
  obtain ⟨hpos, hqf_opt, hqd_opt, _, _⟩ := hred.2 n_opt hn_mem.1 hn_mem.2
  refine ⟨n_opt, hn_mem, hpos, hqf_opt, fun n lam hn hnN hlam hqf ↦ ?_⟩
  have hqd := (hred.1 n lam hn hnN hlam hqf).2
  have hle := hmax n (Finset.mem_Icc.2 ⟨hn, hnN⟩)
  linarith

/-- Whenever the reduced negative log-detection objective `-ln Q_d(n)` is discretely convex on
`{1, ..., N}`, `n_opt := integerBisection (reducedNegLogObj N M avgGamma alpha) N` together with
`λ_opt := Φ_M⁻¹(α; n_opt, N)` attains the global Neyman–Pearson maximum over all feasible `(n, λ)`
in at most `Nat.clog 2 (N + 1) + 1` steps. -/
theorem integerBisection_global_neymanPearson_opt {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    {avgGamma alpha : ℝ} (havg : 0 < avgGamma) (ha0 : 0 < alpha) (ha1 : alpha < 1)
    (hconv : DiscreteConvexOnIcc (reducedNegLogObj N M avgGamma alpha) 1 N) :
    let n_opt := integerBisection (reducedNegLogObj N M avgGamma alpha) N
    let lam_opt := phiAuxInv M alpha (n_opt : ℝ) (N : ℝ)
    n_opt ∈ Set.Icc 1 N ∧
    integerBisectionSteps (reducedNegLogObj N M avgGamma alpha) N ≤ Nat.clog 2 (N + 1) + 1 ∧
    0 < lam_opt ∧
    globalFalseAlarmProb N M n_opt lam_opt = alpha ∧
    ∀ (n : ℕ) (lam : ℝ), 1 ≤ n → n ≤ N → 0 ≤ lam →
      globalFalseAlarmProb N M n lam = alpha →
      globalDetectionProb N M n lam avgGamma ≤
        globalDetectionProb N M n_opt lam_opt avgGamma := by
  dsimp only
  set n_opt := integerBisection (reducedNegLogObj N M avgGamma alpha) N
  have hn_mem : n_opt ∈ Set.Icc 1 N := integerBisection_mem_Icc _ hN
  have hmin : IsMinOn (reducedNegLogObj N M avgGamma alpha) (Set.Icc 1 N) n_opt :=
    integerBisection_isMinOn hN hconv
  have hred := neymanPearson_reduction_to_1d (N := N) hM havg ha0 ha1
  obtain ⟨hpos, hqf_opt, hqd_opt, hqd_pos_opt, _⟩ := hred.2 n_opt hn_mem.1 hn_mem.2
  refine ⟨hn_mem, integerBisection_steps_le _ N, hpos, hqf_opt, fun n lam hn hnN hlam hqf ↦ ?_⟩
  have hqd := (hred.1 n lam hn hnN hlam hqf).2
  have hqd_pos := (hred.2 n hn hnN).2.2.2.1
  have hneg_le : -Real.log (reducedDetectionObj N M avgGamma alpha n_opt) ≤
      -Real.log (reducedDetectionObj N M avgGamma alpha n) := hmin ⟨hn, hnN⟩
  have hlog_le : Real.log (reducedDetectionObj N M avgGamma alpha n) ≤
      Real.log (reducedDetectionObj N M avgGamma alpha n_opt) := by linarith
  have hobj_le : reducedDetectionObj N M avgGamma alpha n ≤
      reducedDetectionObj N M avgGamma alpha n_opt :=
    (Real.log_le_log_iff hqd_pos hqd_pos_opt).1 hlog_le
  linarith

end Papers.arxiv_1402_6243
