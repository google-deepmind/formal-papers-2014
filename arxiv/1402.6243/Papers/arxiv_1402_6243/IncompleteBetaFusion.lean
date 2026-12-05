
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

public import Papers.arxiv_1402_6243.SystemModel
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic
public import TauCeti.Probability.Distributions.Binomial.Tail
public import TauCeti.Probability.Distributions.Gamma.Quantile

/-!
# Globally Optimal Hard Decision Fusion via Regularized Incomplete Beta

This module formalizes Section 3 (Part 1, Equations (7)–(17) and Figure 1) of Ahmed M. Alaa and
Omar A. Nasr, *Globally Optimal Cooperation in Dense Cognitive Radio Networks*
(`arXiv:1402.6243v1`).

## Main definitions

* `Papers.«arxiv-1402.6243».globalFalseAlarmProb`: global false alarm probability `Q_f(n, λ)` under
  an `n`-out-of-`N` hard-decision fusion rule.
* `Papers.«arxiv-1402.6243».globalDetectionProb`: global detection probability `Q_d(n, λ)` under
  Rayleigh fading.
* `Papers.«arxiv-1402.6243».zetaAux` and `Papers.«arxiv-1402.6243».zetaAuxInv`: the auxiliary
  regularized upper incomplete Gamma function `ζ_M(x) = Γ(M/2, x/2) / Γ(M/2)` and its inverse
  `ζ_M⁻¹(y) = 2 P⁻¹(M/2, 1 - y)`.
* `Papers.«arxiv-1402.6243».phiAux` and `Papers.«arxiv-1402.6243».phiAuxInv`: the composite
  threshold functions `Φ_M(x, a, b) = I_{ζ_M(x)}(a, b - a + 1)` and
  `Φ_M⁻¹(y, a, b) = ζ_M⁻¹(I⁻¹(y; a, b - a + 1))` (Equations (13)–(14)).
* `Papers.«arxiv-1402.6243».reducedDetectionObj` and `Papers.«arxiv-1402.6243».reducedNegLogObj`:
  the 1D reduced objective `Q_d(n)` and `-ln Q_d(n)` along the Neyman–Pearson constraint curve
  `λ = Φ_M⁻¹(α; n, N)` (Equation (17)).

## Main results

* `Papers.«arxiv-1402.6243».globalFalseAlarmProb_eq_regularizedIncompleteBeta` and
  `Papers.«arxiv-1402.6243».globalDetectionProb_eq_regularizedIncompleteBeta`: closed-form
  identities `Q_f = I_{P_F}(n, N - n + 1)` and `Q_d = I_{\overline{P}_D}(n, N - n + 1)`
  (Equations (10) and (12)).
* `Papers.«arxiv-1402.6243».phiAux_phiAuxInv` and `Papers.«arxiv-1402.6243».phiAuxInv_phiAux`:
  two-sided inverse identities on `(0, 1)` and `(0, ∞)`.
* `Papers.«arxiv-1402.6243».globalFalseAlarmProb_eq_alpha_iff`: exact equivalence
  `Q_f(n, λ) = α ↔ λ = Φ_M⁻¹(α; n, N)` (Equations (11), (15), (16)).
* `Papers.«arxiv-1402.6243».strictAntiOn_phiAuxInv_threshold`: strict monotonicity of the local
  threshold `λ(n) = Φ_M⁻¹(α; n, N)` in the voting threshold `n` (Figure 1).
* `Papers.«arxiv-1402.6243».neymanPearson_reduction_to_1d`: exact reduction of the 2D constrained
  Neyman–Pearson problem `max_{(n, λ)} Q_d(n, λ)` subject to `Q_f(n, λ) = α` to the finite 1D
  problem over `n ∈ {1, ..., N}` (Equation (17)).
-/

public section

noncomputable section

open Real Set Finset

namespace Papers.arxiv_1402_6243

/-! ### Global Hard-Decision Fusion Probabilities (Equations (7)–(12)) -/

/-- Global false alarm probability `Q_f(n, λ)` of the `n`-out-of-`N` hard-decision fusion rule
when each of the `N` secondary users uses `M` energy samples and local threshold `λ`. -/
@[expose] def globalFalseAlarmProb (N M n : ℕ) (lam : ℝ) : ℝ :=
  ∑ l ∈ Finset.Icc n N,
    (N.choose l : ℝ) * (localFalseAlarmProb M lam) ^ l *
      (1 - localFalseAlarmProb M lam) ^ (N - l)

@[simp]
theorem globalFalseAlarmProb_def (N M n : ℕ) (lam : ℝ) :
    globalFalseAlarmProb N M n lam =
      ∑ l ∈ Finset.Icc n N,
        (N.choose l : ℝ) * (localFalseAlarmProb M lam) ^ l *
          (1 - localFalseAlarmProb M lam) ^ (N - l) := rfl

/-- Global detection probability `Q_d(n, λ)` of the `n`-out-of-`N` hard-decision fusion rule
under i.i.d. Rayleigh fading with average SNR `avgGamma`. -/
@[expose] def globalDetectionProb (N M n : ℕ) (lam avgGamma : ℝ) : ℝ :=
  ∑ l ∈ Finset.Icc n N,
    (N.choose l : ℝ) * (avgLocalDetectionProb M lam avgGamma) ^ l *
      (1 - avgLocalDetectionProb M lam avgGamma) ^ (N - l)

@[simp]
theorem globalDetectionProb_def (N M n : ℕ) (lam avgGamma : ℝ) :
    globalDetectionProb N M n lam avgGamma =
      ∑ l ∈ Finset.Icc n N,
        (N.choose l : ℝ) * (avgLocalDetectionProb M lam avgGamma) ^ l *
          (1 - avgLocalDetectionProb M lam avgGamma) ^ (N - l) := rfl

/-- Symmetry identity `1 - I_{1 - p}(a, b) = I_p(b, a)` for positive shape parameters (`a, b > 0`),
matching [13, eq. 6.6.3] (`template.tex:210`). -/
theorem regularizedIncompleteBeta_symm_paper {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p : ℝ) :
    1 - TauCeti.regularizedIncompleteBeta a b (1 - p) =
      TauCeti.regularizedIncompleteBeta b a p := by
  have hp : 1 - (1 - p) = p := by ring
  rw [TauCeti.regularizedIncompleteBeta_symm ha hb (1 - p), hp]
  ring

/-- Equation (10): `Q_f(n, λ) = I_{P_F(M, λ)}(n, N - n + 1)`. -/
theorem globalFalseAlarmProb_eq_regularizedIncompleteBeta (N M n : ℕ) (lam : ℝ) :
    globalFalseAlarmProb N M n lam =
      TauCeti.regularizedIncompleteBeta (n : ℝ) ((N : ℝ) - (n : ℝ) + 1)
        (localFalseAlarmProb M lam) := by
  let p : unitInterval :=
    ⟨localFalseAlarmProb M lam, localFalseAlarmProb_nonneg M lam, localFalseAlarmProb_le_one M lam⟩
  simpa [globalFalseAlarmProb_def, p] using
    TauCeti.Probability.sum_Icc_choose_mul_pow_eq_regularizedIncompleteBeta (m := n) (n := N) p

/-- Equation (9): `Q_f(n, λ) = 1 - I_{1 - P_F(M, λ)}(N - n + 1, n)` for `1 ≤ n ≤ N`. -/
theorem globalFalseAlarmProb_eq_one_sub_regularizedIncompleteBeta {N n : ℕ} (hn : 1 ≤ n)
    (hnN : n ≤ N) (M : ℕ) (lam : ℝ) :
    globalFalseAlarmProb N M n lam =
      1 - TauCeti.regularizedIncompleteBeta ((N : ℝ) - (n : ℝ) + 1) (n : ℝ)
        (1 - localFalseAlarmProb M lam) := by
  have ha : (0 : ℝ) < (N : ℝ) - (n : ℝ) + 1 := by
    have : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 hnN
    linarith
  have hb : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  rw [globalFalseAlarmProb_eq_regularizedIncompleteBeta,
    regularizedIncompleteBeta_symm_paper ha hb]

/-- Equation (12): `Q_d(n, λ) = I_{\overline{P}_D(M, λ, γ̄)}(n, N - n + 1)`. -/
theorem globalDetectionProb_eq_regularizedIncompleteBeta (N : ℕ) {M : ℕ} (hM : 1 ≤ M) (n : ℕ)
    {lam avgGamma : ℝ} (hlam : 0 < lam) (havg : 0 < avgGamma) :
    globalDetectionProb N M n lam avgGamma =
      TauCeti.regularizedIncompleteBeta (n : ℝ) ((N : ℝ) - (n : ℝ) + 1)
        (avgLocalDetectionProb M lam avgGamma) := by
  let p : unitInterval :=
    ⟨avgLocalDetectionProb M lam avgGamma, avgLocalDetectionProb_nonneg M lam havg,
      (avgLocalDetectionProb_lt_one hM hlam havg).le⟩
  simpa [globalDetectionProb_def, p] using
    TauCeti.Probability.sum_Icc_choose_mul_pow_eq_regularizedIncompleteBeta (m := n) (n := N) p

/-! ### Auxiliary Threshold Functions `ζ_M` and `Φ_M` (Equations (13)–(16)) -/

/-- Auxiliary function `ζ_M(x) = Γ(M/2, x/2) / Γ(M/2)` (`template.tex:227`). -/
@[expose] def zetaAux (M : ℕ) (x : ℝ) : ℝ :=
  Real.regularizedUpperGamma ((M : ℝ) / 2) (x / 2)

@[simp]
theorem zetaAux_def (M : ℕ) (x : ℝ) :
    zetaAux M x = Real.regularizedUpperGamma ((M : ℝ) / 2) (x / 2) := rfl

theorem zetaAux_eq_localFalseAlarmProb (M : ℕ) (x : ℝ) :
    zetaAux M x = localFalseAlarmProb M x := rfl

/-- Inverse auxiliary function `ζ_M⁻¹(y) = 2 P⁻¹(M/2, 1 - y)` (`template.tex:236-237`). -/
@[expose] def zetaAuxInv (M : ℕ) (y : ℝ) : ℝ :=
  2 * TauCeti.inverseRegularizedGamma ((M : ℝ) / 2) (1 - y)

@[simp]
theorem zetaAuxInv_def (M : ℕ) (y : ℝ) :
    zetaAuxInv M y = 2 * TauCeti.inverseRegularizedGamma ((M : ℝ) / 2) (1 - y) := rfl

/-- Positivity of `ζ_M⁻¹(y)` for `1 ≤ M` and `y ∈ (0, 1)`. -/
theorem zetaAuxInv_pos {M : ℕ} (hM : 1 ≤ M) {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    0 < zetaAuxInv M y := by
  have hs : (0 : ℝ) < (M : ℝ) / 2 := half_pos (Nat.cast_pos.2 hM)
  have hy' : 1 - y ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  rw [zetaAuxInv_def]
  exact mul_pos two_pos (TauCeti.inverseRegularizedGamma_pos hs hy')

/-- Right-inverse identity `ζ_M(ζ_M⁻¹(y)) = y` for `1 ≤ M` and `y ∈ (0, 1)`. -/
theorem zetaAux_zetaAuxInv {M : ℕ} (hM : 1 ≤ M) {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    zetaAux M (zetaAuxInv M y) = y := by
  have hs : (0 : ℝ) < (M : ℝ) / 2 := half_pos (Nat.cast_pos.2 hM)
  have hy' : 1 - y ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  rw [zetaAux_def, zetaAuxInv_def, mul_div_cancel_left₀ _ two_ne_zero,
    Real.regularizedUpperGamma_eq_one_sub hs,
    TauCeti.regularizedGamma_inverseRegularizedGamma hs hy']
  ring

/-- Left-inverse identity `ζ_M⁻¹(ζ_M(x)) = x` for `1 ≤ M` and `0 < x`. -/
theorem zetaAuxInv_zetaAux {M : ℕ} (hM : 1 ≤ M) {x : ℝ} (hx : 0 < x) :
    zetaAuxInv M (zetaAux M x) = x := by
  have hs : (0 : ℝ) < (M : ℝ) / 2 := half_pos (Nat.cast_pos.2 hM)
  rw [zetaAuxInv_def, zetaAux_def, Real.regularizedUpperGamma_eq_one_sub hs, sub_sub_cancel,
    TauCeti.inverseRegularizedGamma_regularizedGamma hs (half_pos hx)]
  ring

/-- `ζ_M⁻¹` is strictly decreasing on `(0, 1)` for `1 ≤ M`. -/
theorem strictAntiOn_zetaAuxInv {M : ℕ} (hM : 1 ≤ M) :
    StrictAntiOn (zetaAuxInv M) (Ioo 0 1) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  have hs : (0 : ℝ) < (M : ℝ) / 2 := half_pos (Nat.cast_pos.2 hM)
  have h1 : 1 - y₂ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hy₂.2], by linarith [hy₂.1]⟩
  have h2 : 1 - y₁ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hy₁.2], by linarith [hy₁.1]⟩
  rw [zetaAuxInv_def, zetaAuxInv_def]
  exact mul_lt_mul_of_pos_left
    (TauCeti.strictMonoOn_inverseRegularizedGamma hs h1 h2 (by linarith)) two_pos

/-- Equation (13): `Φ_M(x, a, b) = I_{ζ_M(x)}(a, b - a + 1)`. -/
@[expose] def phiAux (M : ℕ) (x a b : ℝ) : ℝ :=
  TauCeti.regularizedIncompleteBeta a (b - a + 1) (zetaAux M x)

@[simp]
theorem phiAux_def (M : ℕ) (x a b : ℝ) :
    phiAux M x a b = TauCeti.regularizedIncompleteBeta a (b - a + 1) (zetaAux M x) := rfl

/-- Equation (14): `Φ_M⁻¹(y, a, b) = ζ_M⁻¹(I⁻¹(y; a, b - a + 1))`. -/
@[expose] def phiAuxInv (M : ℕ) (y a b : ℝ) : ℝ :=
  zetaAuxInv M (TauCeti.inverseRegularizedIncompleteBeta a (b - a + 1) y)

@[simp]
theorem phiAuxInv_def (M : ℕ) (y a b : ℝ) :
    phiAuxInv M y a b =
      zetaAuxInv M (TauCeti.inverseRegularizedIncompleteBeta a (b - a + 1) y) := rfl

/-- Positivity of `Φ_M⁻¹(y, a, b)` on the valid parameter domain `1 ≤ M`, `0 < a`, `a < b + 1`,
and `y ∈ (0, 1)`. -/
theorem phiAuxInv_pos {M : ℕ} (hM : 1 ≤ M) {a b y : ℝ} (ha : 0 < a) (hab : a < b + 1)
    (hy0 : 0 < y) (hy1 : y < 1) : 0 < phiAuxInv M y a b := by
  have hb : 0 < b - a + 1 := by linarith
  have hu := TauCeti.inverseRegularizedIncompleteBeta_mem_Ioo ha hb hy0 hy1
  rw [phiAuxInv_def]
  exact zetaAuxInv_pos hM hu.1 hu.2

/-- Right-inverse identity `Φ_M(Φ_M⁻¹(y, a, b), a, b) = y` for `1 ≤ M`, `0 < a`, `a < b + 1`,
and `y ∈ (0, 1)`. -/
theorem phiAux_phiAuxInv {M : ℕ} (hM : 1 ≤ M) {a b y : ℝ} (ha : 0 < a) (hab : a < b + 1)
    (hy0 : 0 < y) (hy1 : y < 1) : phiAux M (phiAuxInv M y a b) a b = y := by
  have hb : 0 < b - a + 1 := by linarith
  have hu := TauCeti.inverseRegularizedIncompleteBeta_mem_Ioo ha hb hy0 hy1
  rw [phiAux_def, phiAuxInv_def, zetaAux_zetaAuxInv hM hu.1 hu.2,
    TauCeti.regularizedIncompleteBeta_inverse ha hb hy0 hy1]

/-- Left-inverse identity `Φ_M⁻¹(Φ_M(x, a, b), a, b) = x` for `1 ≤ M`, `0 < a`, `a < b + 1`,
and `0 < x`. -/
theorem phiAuxInv_phiAux {M : ℕ} (hM : 1 ≤ M) {a b x : ℝ} (ha : 0 < a) (hab : a < b + 1)
    (hx : 0 < x) : phiAuxInv M (phiAux M x a b) a b = x := by
  have hb : 0 < b - a + 1 := by linarith
  have hz0 : 0 < zetaAux M x := localFalseAlarmProb_pos hM x
  have hz1 : zetaAux M x < 1 := localFalseAlarmProb_lt_one hM hx
  rw [phiAuxInv_def, phiAux_def,
    TauCeti.inverseRegularizedIncompleteBeta_regularizedIncompleteBeta ha hb hz0 hz1,
    zetaAuxInv_zetaAux hM hx]

/-- Equation (15): `Q_f(n, λ) = Φ_M(λ; n, N)`. -/
theorem globalFalseAlarmProb_eq_phiAux (N M n : ℕ) (lam : ℝ) :
    globalFalseAlarmProb N M n lam = phiAux M lam (n : ℝ) (N : ℝ) := by
  rw [globalFalseAlarmProb_eq_regularizedIncompleteBeta, phiAux_def, zetaAux_eq_localFalseAlarmProb]

/-- Equation (11): for `1 ≤ n ≤ N`, `0 ≤ λ`, and `α ∈ (0, 1)`, the global false alarm constraint
`Q_f(n, λ) = α` holds if and only if `P_F(M, λ) = I⁻¹(α; n, N - n + 1)`. -/
theorem globalFalseAlarmProb_eq_alpha_iff_local {N M n : ℕ} (hM : 1 ≤ M) (hn : 1 ≤ n)
    (hnN : n ≤ N) {lam alpha : ℝ} (hlam : 0 ≤ lam) (ha0 : 0 < alpha) (ha1 : alpha < 1) :
    globalFalseAlarmProb N M n lam = alpha ↔
      localFalseAlarmProb M lam =
        TauCeti.inverseRegularizedIncompleteBeta (n : ℝ) ((N : ℝ) - (n : ℝ) + 1) alpha := by
  have ha : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hb : (0 : ℝ) < (N : ℝ) - (n : ℝ) + 1 := by
    have : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 hnN
    linarith
  rw [globalFalseAlarmProb_eq_regularizedIncompleteBeta]
  constructor
  · intro h
    rcases hlam.eq_or_lt with rfl | hlam_pos
    · rw [localFalseAlarmProb_zero_threshold hM,
        TauCeti.regularizedIncompleteBeta_eq_one_of_one_le ha.le hb le_rfl] at h
      exact absurd h ha1.ne'
    · have hp0 : 0 < localFalseAlarmProb M lam := localFalseAlarmProb_pos hM lam
      have hp1 : localFalseAlarmProb M lam < 1 := localFalseAlarmProb_lt_one hM hlam_pos
      rw [← h, TauCeti.inverseRegularizedIncompleteBeta_regularizedIncompleteBeta ha hb hp0 hp1]
  · intro h
    rw [h, TauCeti.regularizedIncompleteBeta_inverse ha hb ha0 ha1]

/-- Equation (16): for `1 ≤ M`, `1 ≤ n ≤ N`, `0 ≤ λ`, and `α ∈ (0, 1)`, the global false alarm
constraint `Q_f(n, λ) = α` holds if and only if `λ = Φ_M⁻¹(α; n, N)`. -/
theorem globalFalseAlarmProb_eq_alpha_iff {N M n : ℕ} (hM : 1 ≤ M) (hn : 1 ≤ n) (hnN : n ≤ N)
    {lam alpha : ℝ} (hlam : 0 ≤ lam) (ha0 : 0 < alpha) (ha1 : alpha < 1) :
    globalFalseAlarmProb N M n lam = alpha ↔ lam = phiAuxInv M alpha (n : ℝ) (N : ℝ) := by
  have ha : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hab : (n : ℝ) < (N : ℝ) + 1 := by
    have : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 hnN
    linarith
  rw [globalFalseAlarmProb_eq_phiAux]
  constructor
  · intro h
    rcases hlam.eq_or_lt with rfl | hlam_pos
    · rw [phiAux_def, zetaAux_eq_localFalseAlarmProb, localFalseAlarmProb_zero_threshold hM,
        TauCeti.regularizedIncompleteBeta_eq_one_of_one_le ha.le (by linarith) le_rfl] at h
      exact absurd h ha1.ne'
    · rw [← h, phiAuxInv_phiAux hM ha hab hlam_pos]
  · intro h
    rw [h, phiAux_phiAuxInv hM ha hab ha0 ha1]

/-! ### Monotonicity of the Local Threshold `λ(n)` in `n` (Figure 1) -/

/-- For fixed `p ∈ (0, 1)`, the regularized incomplete Beta tail `I_p(n, N - n + 1)` is strictly
decreasing in the integer threshold `n ∈ {1, ..., N}` (removing the lower endpoint `n₁` removes a
strictly positive binomial weight). -/
theorem strictAntiOn_regularizedIncompleteBeta_Icc (N : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    StrictAntiOn (fun n : ℕ ↦ TauCeti.regularizedIncompleteBeta (n : ℝ) ((N : ℝ) - (n : ℝ) + 1) p)
      (Set.Icc 1 N) := by
  intro n₁ hn₁ n₂ hn₂ hlt
  dsimp only
  let u : unitInterval := ⟨p, hp0.le, hp1.le⟩
  have h1 : TauCeti.regularizedIncompleteBeta (n₁ : ℝ) ((N : ℝ) - (n₁ : ℝ) + 1) p =
      ∑ l ∈ Finset.Icc n₁ N, (N.choose l : ℝ) * p ^ l * (1 - p) ^ (N - l) :=
    (TauCeti.Probability.sum_Icc_choose_mul_pow_eq_regularizedIncompleteBeta u).symm
  have h2 : TauCeti.regularizedIncompleteBeta (n₂ : ℝ) ((N : ℝ) - (n₂ : ℝ) + 1) p =
      ∑ l ∈ Finset.Icc n₂ N, (N.choose l : ℝ) * p ^ l * (1 - p) ^ (N - l) :=
    (TauCeti.Probability.sum_Icc_choose_mul_pow_eq_regularizedIncompleteBeta u).symm
  rw [h1, h2]
  have hsub : Finset.Icc n₂ N ⊂ Finset.Icc n₁ N := by
    refine ⟨Finset.Icc_subset_Icc hlt.le le_rfl, fun hsup ↦ ?_⟩
    have hmem : n₁ ∈ Finset.Icc n₂ N := hsup (Finset.mem_Icc.2 ⟨le_rfl, hn₁.2⟩)
    rw [Finset.mem_Icc] at hmem
    omega
  refine Finset.sum_lt_sum_of_subset (Finset.Icc_subset_Icc hlt.le le_rfl)
    (Finset.mem_Icc.2 ⟨le_rfl, hn₁.2⟩)
    (fun hmem ↦ by rw [Finset.mem_Icc] at hmem; omega) ?_ (fun l _ _ ↦ ?_)
  · have hch : (0 : ℝ) < (N.choose n₁ : ℝ) := Nat.cast_pos.2 (Nat.choose_pos hn₁.2)
    have h1p : 0 < 1 - p := sub_pos.2 hp1
    positivity
  · have h1p : 0 ≤ 1 - p := sub_nonneg.2 hp1.le
    positivity

/-- Figure 1 (`template.tex:290-294`): for fixed false alarm target `α ∈ (0, 1)` and `1 ≤ M`, the
required local threshold `λ(n) = Φ_M⁻¹(α; n, N)` is strictly decreasing in the global voting
threshold `n ∈ {1, ..., N}` (requiring more agreeing users allows a lower local threshold). -/
theorem strictAntiOn_phiAuxInv_threshold {N M : ℕ} (hM : 1 ≤ M) {alpha : ℝ}
    (ha0 : 0 < alpha) (ha1 : alpha < 1) :
    StrictAntiOn (fun n : ℕ ↦ phiAuxInv M alpha (n : ℝ) (N : ℝ)) (Set.Icc 1 N) := by
  intro n₁ hn₁ n₂ hn₂ hlt
  dsimp only
  have ha₁ : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.2 hn₁.1
  have hb₁ : (0 : ℝ) < (N : ℝ) - (n₁ : ℝ) + 1 := by
    have : (n₁ : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 hn₁.2
    linarith
  have ha₂ : (0 : ℝ) < (n₂ : ℝ) := Nat.cast_pos.2 hn₂.1
  have hb₂ : (0 : ℝ) < (N : ℝ) - (n₂ : ℝ) + 1 := by
    have : (n₂ : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 hn₂.2
    linarith
  let x₁ := TauCeti.inverseRegularizedIncompleteBeta (n₁ : ℝ) ((N : ℝ) - (n₁ : ℝ) + 1) alpha
  let x₂ := TauCeti.inverseRegularizedIncompleteBeta (n₂ : ℝ) ((N : ℝ) - (n₂ : ℝ) + 1) alpha
  have hx₁ := TauCeti.inverseRegularizedIncompleteBeta_mem_Ioo ha₁ hb₁ ha0 ha1
  have hx₂ := TauCeti.inverseRegularizedIncompleteBeta_mem_Ioo ha₂ hb₂ ha0 ha1
  have hxlt : x₁ < x₂ := by
    by_contra hle
    push Not at hle
    have hmono := (TauCeti.strictMonoOn_regularizedIncompleteBeta ha₁ hb₁).monotoneOn
      ⟨hx₂.1.le, hx₂.2.le⟩ ⟨hx₁.1.le, hx₁.2.le⟩ hle
    have hanti := strictAntiOn_regularizedIncompleteBeta_Icc N hx₂.1 hx₂.2 hn₁ hn₂ hlt
    have heq₁ : TauCeti.regularizedIncompleteBeta (n₁ : ℝ) ((N : ℝ) - (n₁ : ℝ) + 1) x₁ = alpha :=
      TauCeti.regularizedIncompleteBeta_inverse ha₁ hb₁ ha0 ha1
    have heq₂ : TauCeti.regularizedIncompleteBeta (n₂ : ℝ) ((N : ℝ) - (n₂ : ℝ) + 1) x₂ = alpha :=
      TauCeti.regularizedIncompleteBeta_inverse ha₂ hb₂ ha0 ha1
    linarith
  rw [phiAuxInv_def, phiAuxInv_def]
  exact strictAntiOn_zetaAuxInv hM hx₁ hx₂ hxlt

/-! ### 1D Neyman–Pearson Reduction (Equation (17)) -/

/-- The reduced 1D global detection probability `Q_d(n) = Q_d(n, Φ_M⁻¹(α; n, N))` along the
false-alarm constraint curve `Q_f(n, λ) = α` (`template.tex:251-252`). -/
@[expose] def reducedDetectionObj (N M : ℕ) (avgGamma alpha : ℝ) (n : ℕ) : ℝ :=
  globalDetectionProb N M n (phiAuxInv M alpha (n : ℝ) (N : ℝ)) avgGamma

@[simp]
theorem reducedDetectionObj_def (N M : ℕ) (avgGamma alpha : ℝ) (n : ℕ) :
    reducedDetectionObj N M avgGamma alpha n =
      globalDetectionProb N M n (phiAuxInv M alpha (n : ℝ) (N : ℝ)) avgGamma := rfl

/-- The reduced 1D convex-program objective `-ln Q_d(n)` in Equation (17) (`template.tex:252`). -/
@[expose] def reducedNegLogObj (N M : ℕ) (avgGamma alpha : ℝ) (n : ℕ) : ℝ :=
  -Real.log (reducedDetectionObj N M avgGamma alpha n)

@[simp]
theorem reducedNegLogObj_def (N M : ℕ) (avgGamma alpha : ℝ) (n : ℕ) :
    reducedNegLogObj N M avgGamma alpha n =
      -Real.log (reducedDetectionObj N M avgGamma alpha n) := rfl

/-- Closed-form expression for `reducedDetectionObj` in terms of `regularizedIncompleteBeta`. -/
theorem reducedDetectionObj_eq_regularizedIncompleteBeta {N M n : ℕ} (hM : 1 ≤ M) (hn : 1 ≤ n)
    (hnN : n ≤ N) {avgGamma alpha : ℝ} (havg : 0 < avgGamma) (ha0 : 0 < alpha) (ha1 : alpha < 1) :
    reducedDetectionObj N M avgGamma alpha n =
      TauCeti.regularizedIncompleteBeta (n : ℝ) ((N : ℝ) - (n : ℝ) + 1)
        (avgLocalDetectionProb M (phiAuxInv M alpha (n : ℝ) (N : ℝ)) avgGamma) := by
  have ha : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hab : (n : ℝ) < (N : ℝ) + 1 := by
    have : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 hnN
    linarith
  have hlam : 0 < phiAuxInv M alpha (n : ℝ) (N : ℝ) := phiAuxInv_pos hM ha hab ha0 ha1
  rw [reducedDetectionObj_def,
    globalDetectionProb_eq_regularizedIncompleteBeta N hM n hlam havg]

/-- Positivity of `reducedDetectionObj N M avgGamma alpha n` on `n ∈ {1, ..., N}` for `1 ≤ M`,
`0 < avgGamma`, and `α ∈ (0, 1)`. -/
theorem reducedDetectionObj_pos {N M n : ℕ} (hM : 1 ≤ M) (hn : 1 ≤ n) (hnN : n ≤ N)
    {avgGamma alpha : ℝ} (havg : 0 < avgGamma) (ha0 : 0 < alpha) (ha1 : alpha < 1) :
    0 < reducedDetectionObj N M avgGamma alpha n := by
  have ha : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hab : (n : ℝ) < (N : ℝ) + 1 := by
    have : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 hnN
    linarith
  have hlam : 0 < phiAuxInv M alpha (n : ℝ) (N : ℝ) := phiAuxInv_pos hM ha hab ha0 ha1
  have hpd0 : 0 < avgLocalDetectionProb M (phiAuxInv M alpha (n : ℝ) (N : ℝ)) avgGamma :=
    lt_trans (localFalseAlarmProb_pos hM _)
      (localFalseAlarmProb_lt_avgLocalDetectionProb hM hlam havg)
  rw [reducedDetectionObj_def, globalDetectionProb_def]
  refine Finset.sum_pos (fun l hl ↦ ?_) ⟨n, Finset.mem_Icc.2 ⟨le_rfl, hnN⟩⟩
  rw [Finset.mem_Icc] at hl
  have hch : (0 : ℝ) < (N.choose l : ℝ) := Nat.cast_pos.2 (Nat.choose_pos hl.2)
  have hpd1 : 0 < 1 - avgLocalDetectionProb M (phiAuxInv M alpha (n : ℝ) (N : ℝ)) avgGamma :=
    sub_pos.2 (avgLocalDetectionProb_lt_one hM hlam havg)
  positivity

/-- `reducedDetectionObj N M avgGamma alpha n < 1` on `n ∈ {1, ..., N}` for `1 ≤ M`,
`0 < avgGamma`, and `α ∈ (0, 1)`. -/
theorem reducedDetectionObj_lt_one {N M n : ℕ} (hM : 1 ≤ M) (hn : 1 ≤ n) (hnN : n ≤ N)
    {avgGamma alpha : ℝ} (havg : 0 < avgGamma) (ha0 : 0 < alpha) (ha1 : alpha < 1) :
    reducedDetectionObj N M avgGamma alpha n < 1 := by
  have ha : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hb : (0 : ℝ) < (N : ℝ) - (n : ℝ) + 1 := by
    have : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 hnN
    linarith
  have hlam : 0 < phiAuxInv M alpha (n : ℝ) (N : ℝ) :=
    phiAuxInv_pos hM ha (by linarith) ha0 ha1
  rw [reducedDetectionObj_eq_regularizedIncompleteBeta hM hn hnN havg ha0 ha1,
    TauCeti.regularizedIncompleteBeta_lt_one_iff ha hb]
  exact avgLocalDetectionProb_lt_one hM hlam havg

/-- Equation (17) (`template.tex:251-256`): any feasible Neyman–Pearson threshold pair `(n, λ)`
with `1 ≤ n ≤ N`, `0 ≤ λ`, and `Q_f(n, λ) = α` satisfies `λ = Φ_M⁻¹(α; n, N)` and
`Q_d(n, λ) = reducedDetectionObj N M avgGamma alpha n`; conversely, for any `n ∈ {1, ..., N}`,
the pair `(n, Φ_M⁻¹(α; n, N))` is feasible and achieves `reducedDetectionObj N M avgGamma alpha n`.
-/
theorem neymanPearson_reduction_to_1d {N M : ℕ} (hM : 1 ≤ M) {avgGamma alpha : ℝ}
    (havg : 0 < avgGamma) (ha0 : 0 < alpha) (ha1 : alpha < 1) :
    (∀ (n : ℕ) (lam : ℝ), 1 ≤ n → n ≤ N → 0 ≤ lam →
      globalFalseAlarmProb N M n lam = alpha →
        lam = phiAuxInv M alpha (n : ℝ) (N : ℝ) ∧
          globalDetectionProb N M n lam avgGamma = reducedDetectionObj N M avgGamma alpha n) ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ N →
      0 < phiAuxInv M alpha (n : ℝ) (N : ℝ) ∧
        globalFalseAlarmProb N M n (phiAuxInv M alpha (n : ℝ) (N : ℝ)) = alpha ∧
        globalDetectionProb N M n (phiAuxInv M alpha (n : ℝ) (N : ℝ)) avgGamma =
          reducedDetectionObj N M avgGamma alpha n ∧
        0 < reducedDetectionObj N M avgGamma alpha n ∧
        reducedDetectionObj N M avgGamma alpha n < 1) := by
  refine ⟨fun n lam hn hnN hlam hqf ↦ ?_, fun n hn hnN ↦ ?_⟩
  · have hlam_eq : lam = phiAuxInv M alpha (n : ℝ) (N : ℝ) :=
      (globalFalseAlarmProb_eq_alpha_iff hM hn hnN hlam ha0 ha1).1 hqf
    refine ⟨hlam_eq, ?_⟩
    rw [hlam_eq, reducedDetectionObj_def]
  · have ha : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
    have hab : (n : ℝ) < (N : ℝ) + 1 := by
      have : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 hnN
      linarith
    have hpos : 0 < phiAuxInv M alpha (n : ℝ) (N : ℝ) := phiAuxInv_pos hM ha hab ha0 ha1
    refine ⟨hpos, ?_, rfl, reducedDetectionObj_pos hM hn hnN havg ha0 ha1,
      reducedDetectionObj_lt_one hM hn hnN havg ha0 ha1⟩
    exact (globalFalseAlarmProb_eq_alpha_iff hM hn hnN hpos.le ha0 ha1).2 rfl

end Papers.arxiv_1402_6243
