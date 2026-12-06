module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Berthet, "Optimal Testing for
   Planted Satisfiability Problems", arXiv:1401.2205 (v3), https://arxiv.org/abs/1401.2205.
   Original paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1401_2205.ConditionalExpectation

/-!
# Exact Conditional Expectation of $Z$ and First-Literal Sign Laws

This module formalizes the conditional expectation identity of Appendix A (lines 665–696) and
the exact marginal and conditional sign laws of Section 3.1 (lines 485–496) of Quentin Berthet,
*Optimal Testing for Planted Satisfiability Problems* (`arXiv:1401.2205v3`):

1. **Exact conditional expectation of $Z(\phi)$ under $\mathbf{P}_{\mathrm{unif}}$**:
   conditioned on $(v, \sigma)$ with same-sign pair count $P$ and opposite-sign pair count $D$,
   $\sum_{\phi \in \mathrm{fiber}(v, \sigma)} \mathbf{P}_{\mathrm{unif}}(\{\phi\})\,Z(\phi) =
   \mathbf{P}_{\mathrm{unif}}(\mathrm{fiber}(v, \sigma)) \cdot
   2^n (1 - 2^{-k})^m (1 + t_k)^P (1 - t_k)^D$, where $t_k = (2^k - 1)^{-2}$.
2. **Marginal law of $v$ and conditional Bernoulli sign laws**:
   under both $\mathbf{P}_{\mathrm{unif}}$ and $\mathbf{P}_{\mathrm{planted}}$, the first-variable
   sequence $v$ is uniform on $(\mathrm{Fin}\,m \to \mathrm{Fin}\,n)$, and on every valid fiber
   $(v, \sigma)$, the joint fiber probabilities factorize into independent Bernoulli trials with
   bias $1/2$ under $\mathbf{P}_{\mathrm{unif}}$ and $\frac{1}{2} + \frac{1}{2(2^k - 1)^2}$ under
   $\mathbf{P}_{\mathrm{planted}}$.

## Main declarations

* `Papers.«arxiv-1401.2205».pairBias`, `Papers.«arxiv-1401.2205».pairBias_def`,
  `Papers.«arxiv-1401.2205».pairBias_pos`, `Papers.«arxiv-1401.2205».pairBias_lt_one`:
  interaction bias parameter $t_k = 1 / (2^k - 1)^2$.
* `Papers.«arxiv-1401.2205».sum_unifDist_mul_satCount_fiberOfPair`:
  exact conditional expectation identity for $Z(\phi)$ on every valid $(v, \sigma)$ fiber.
* `Papers.«arxiv-1401.2205».map_firstVarSeq_unifDist`,
  `Papers.«arxiv-1401.2205».map_firstVarSeq_plantedDist`:
  uniformity of the first-variable sequence $v$ under $\mathbf{P}_{\mathrm{unif}}$ and
  $\mathbf{P}_{\mathrm{planted}}$.
* `Papers.«arxiv-1401.2205».unifDist_fiberOfPair_eq`,
  `Papers.«arxiv-1401.2205».plantedDist_fiberOfPair_eq`:
  exact joint fiber probabilities of $(v, \sigma)$ under $\mathbf{P}_{\mathrm{unif}}$ and
  $\mathbf{P}_{\mathrm{planted}}$.

## Source correspondence

From `Ber14_arxiv_v3.tex` (`arXiv:1401.2205v3`):

* Appendix A (lines 665–696): `pairBias`, `sum_unifDist_mul_satCount_fiberOfPair`.
* Section 3.1, Theorem 3.1 proof (lines 485–491): `map_firstVarSeq_unifDist`,
  `map_firstVarSeq_plantedDist`, `unifDist_fiberOfPair_eq`, `plantedDist_fiberOfPair_eq`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_1401_2205

/-! ### Pair Interaction Bias and Appendix A Conditional Expectation -/

section ConditionalExpectation

/-- Interaction bias parameter $t_k = \frac{1}{(2^k - 1)^2} = \frac{1}{2^{2k}(1 - 2^{-k})^2}$. -/
noncomputable def pairBias (k : ℕ) : ℝ :=
  1 / ((2 : ℝ) ^ k - 1) ^ 2

/-- Definitional unfolding of `pairBias`. -/
theorem pairBias_def (k : ℕ) :
    pairBias k = 1 / ((2 : ℝ) ^ k - 1) ^ 2 := rfl

/-- Positivity of `pairBias k` for `1 ≤ k`. -/
theorem pairBias_pos {k : ℕ} (hk : 1 ≤ k) :
    0 < pairBias k := by
  rw [pairBias_def]
  have h2k : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
    _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hpos : 0 < (2 : ℝ) ^ k - 1 := by linarith
  positivity

/-- For `2 ≤ k`, `pairBias k < 1`. -/
theorem pairBias_lt_one {k : ℕ} (hk : 2 ≤ k) :
    pairBias k < 1 := by
  rw [pairBias_def]
  have h2k : (4 : ℝ) ≤ (2 : ℝ) ^ k := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hden : (1 : ℝ) < ((2 : ℝ) ^ k - 1) ^ 2 := by nlinarith
  exact (div_lt_one (by linarith)).mpr hden

/-- Local signed weight factor `W_i(v, σ)` on the fiber `firstVarFiber v i` for `e₀`-satisfied
formulas. -/
private def localSatWeight (n k : ℕ) (g : ℕ) (s : ℤ) : ℕ :=
  let d := (n - 1).descFactorial (k - 1)
  if 2 ≤ g then
    if s = 1 then
      (2 ^ (2 * (k - 1)) + (2 ^ (k - 1) - 1) ^ 2) * d ^ 2 * ((2 ^ k - 1) * d) ^ (g - 2)
    else
      (2 * 2 ^ (k - 1) * (2 ^ (k - 1) - 1)) * d ^ 2 * ((2 ^ k - 1) * d) ^ (g - 2)
  else
    ((2 ^ k - 1) * d) ^ g

/-- Exact count of formulas in `fiberOfPair hk v σ` satisfied by `zeroAssign n`. -/
private theorem card_fiberOfPair_sat_zeroAssign {n m k : ℕ} (hk : 1 ≤ k)
    {v : Fin m → Fin n} {σ : Fin n → ℤ} (hval : IsValidPair v σ) :
    (Finset.univ.filter fun φ : KFormula n m k ↦
      (firstVarSeq hk φ = v ∧ firstTwoSign v (firstPolSeq hk φ) = σ) ∧
        φ.eval (zeroAssign n) = true).card =
      ∏ i : Fin n, localSatWeight n k (firstVarFiber v i).card (σ i) := by
  classical
  let d := (n - 1).descFactorial (k - 1)
  let w : Bool → ℕ := fun b ↦ d * (if b then 2 ^ (k - 1) - 1 else 2 ^ (k - 1))
  have hfilter :
      (Finset.univ.filter fun φ : KFormula n m k ↦
        (firstVarSeq hk φ = v ∧ firstTwoSign v (firstPolSeq hk φ) = σ) ∧
          φ.eval (zeroAssign n) = true) =
      (Finset.univ.filter fun φ : KFormula n m k ↦
        firstVarSeq hk φ = v ∧
          firstPolSeq hk φ ∈ (Finset.univ.filter fun b : Fin m → Bool ↦ firstTwoSign v b = σ) ∧
          φ.eval (zeroAssign n) = true) := by
    ext φ
    simp [and_assoc]
  rw [hfilter, card_firstVarSeq_sat_zeroAssign_mem, sum_pol_weight_fiber hval w]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hw_sum : w false + w true = (2 ^ k - 1) * d := by
    dsimp [w]
    have h1le1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
    have h1le2 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
      have hk1 : k = 1 + (k - 1) := by omega
      conv_lhs => rw [hk1, pow_add, pow_one]
    have hnat : 2 ^ (k - 1) + (2 ^ (k - 1) - 1) = 2 ^ k - 1 := by omega
    calc
      d * 2 ^ (k - 1) + d * (2 ^ (k - 1) - 1)
          = d * (2 ^ (k - 1) + (2 ^ (k - 1) - 1)) := by ring
      _ = (2 ^ k - 1) * d := by rw [hnat, mul_comm]
  have hw_sq :
      w false ^ 2 + w true ^ 2 = (2 ^ (2 * (k - 1)) + (2 ^ (k - 1) - 1) ^ 2) * d ^ 2 := by
    dsimp [w]
    have hpow : (2 ^ (k - 1)) ^ 2 = 2 ^ (2 * (k - 1)) := by
      rw [← pow_mul, mul_comm]
    calc
      (d * 2 ^ (k - 1)) ^ 2 + (d * (2 ^ (k - 1) - 1)) ^ 2
          = ((2 ^ (k - 1)) ^ 2 + (2 ^ (k - 1) - 1) ^ 2) * d ^ 2 := by ring
      _ = (2 ^ (2 * (k - 1)) + (2 ^ (k - 1) - 1) ^ 2) * d ^ 2 := by rw [hpow]
  have hw_prod :
      2 * w false * w true = (2 * 2 ^ (k - 1) * (2 ^ (k - 1) - 1)) * d ^ 2 := by
    dsimp [w]; ring
  simp only [localSatWeight, hw_sum, hw_sq, hw_prod]
  split_ifs with hcard hσ1
  · rfl
  · rfl
  · rfl

/-- Exact algebraic ratio of local satisfied weight to local fiber size in `ℝ`. -/
private theorem localSatWeight_div_real {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (g : ℕ) {s : ℤ}
    (_hs : if 2 ≤ g then s = 1 ∨ s = -1 else s = 0) :
    (localSatWeight n k g s : ℝ) /
      (((n - 1).descFactorial (k - 1) * 2 ^ (k - 1)) ^ g *
        (if 2 ≤ g then 2 ^ (g - 1) else 2 ^ g) : ℕ) =
      (1 - (2 : ℝ)⁻¹ ^ k) ^ g *
        (if 2 ≤ g then (if s = 1 then 1 + pairBias k else 1 - pairBias k) else 1) := by
  have hd_pos : (0 : ℝ) < ((n - 1).descFactorial (k - 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
  have hd_ne : ((n - 1).descFactorial (k - 1) : ℝ) ≠ 0 := hd_pos.ne'
  have h2k1_ne : (2 : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2k_ne : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2k_sub_ne : (2 : ℝ) ^ k - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
    linarith
  have h2k_rel : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
    have hk1 : k = 1 + (k - 1) := by omega
    conv_lhs => rw [hk1, pow_add, pow_one]
  have h2k1_sub_ne : 2 * (2 : ℝ) ^ (k - 1) - 1 ≠ 0 := by
    rw [← h2k_rel]; exact h2k_sub_ne
  have h1sub : (1 : ℝ) - (2 : ℝ)⁻¹ ^ k = ((2 : ℝ) ^ k - 1) / (2 : ℝ) ^ k := by
    rw [inv_pow]; field_simp [h2k_ne]
  have h1le_k : (1 : ℕ) ≤ 2 ^ k := Nat.one_le_two_pow
  have h1le_k1 : (1 : ℕ) ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
  simp only [localSatWeight, pairBias_def]
  split_ifs with hg hs1
  · push_cast [Nat.cast_sub h1le_k, Nat.cast_sub h1le_k1]
    have hg_split : g = 2 + (g - 2) := by omega
    have hg1_split : g - 1 = 1 + (g - 2) := by omega
    have hpow_g1 :
        ((2 : ℝ) ^ k - 1) ^ g / ((2 : ℝ) ^ k) ^ g =
          (((2 : ℝ) ^ k - 1) / (2 : ℝ) ^ k) ^ 2 *
            (((2 : ℝ) ^ k - 1) / (2 : ℝ) ^ k) ^ (g - 2) := by
      conv_lhs => rw [hg_split, pow_add, pow_add]
      rw [div_pow, div_pow, mul_div_mul_comm]
    have hpow_g2 :
        (((n - 1).descFactorial (k - 1) : ℝ) * (2 : ℝ) ^ (k - 1)) ^ g =
          (((n - 1).descFactorial (k - 1) : ℝ) * (2 : ℝ) ^ (k - 1)) ^ 2 *
            (((n - 1).descFactorial (k - 1) : ℝ) * (2 : ℝ) ^ (k - 1)) ^ (g - 2) := by
      conv_lhs => rw [hg_split, pow_add]
    rw [h1sub, div_pow, hpow_g1, hpow_g2, hg1_split, pow_add, pow_one]
    have h_alg :
        ((2 : ℝ) ^ (2 * (k - 1)) + ((2 : ℝ) ^ (k - 1) - 1) ^ 2) /
          (2 * ((2 : ℝ) ^ (k - 1)) ^ 2) =
        (((2 : ℝ) ^ k - 1) / (2 : ℝ) ^ k) ^ 2 * (1 + 1 / ((2 : ℝ) ^ k - 1) ^ 2) := by
      have hpow2 : (2 : ℝ) ^ (2 * (k - 1)) = ((2 : ℝ) ^ (k - 1)) ^ 2 := by
        rw [mul_comm, pow_mul]
      rw [hpow2, h2k_rel]
      set u : ℝ := (2 : ℝ) ^ (k - 1)
      have hu : u ≠ 0 := h2k1_ne
      have hu2 : 2 * u - 1 ≠ 0 := h2k1_sub_ne
      have hu2' : u * 2 - 1 ≠ 0 := fun h ↦ hu2 (by linarith)
      field_simp [hu, hu2, hu2']
      ring
    have h_rest :
        (((2 : ℝ) ^ k - 1) * ((n - 1).descFactorial (k - 1) : ℝ)) ^ (g - 2) /
          ((((n - 1).descFactorial (k - 1) : ℝ) * (2 : ℝ) ^ (k - 1)) ^ (g - 2) *
            (2 : ℝ) ^ (g - 2)) =
        (((2 : ℝ) ^ k - 1) / (2 : ℝ) ^ k) ^ (g - 2) := by
      rw [h2k_rel, mul_pow, mul_pow, div_pow, mul_pow]
      field_simp [hd_ne, h2k1_ne]
    calc
      ((2 : ℝ) ^ (2 * (k - 1)) + ((2 : ℝ) ^ (k - 1) - 1) ^ 2) *
          (((n - 1).descFactorial (k - 1) : ℝ) ^ 2) *
          (((2 : ℝ) ^ k - 1) * ((n - 1).descFactorial (k - 1) : ℝ)) ^ (g - 2) /
        ((((n - 1).descFactorial (k - 1) : ℝ) * (2 : ℝ) ^ (k - 1)) ^ 2 *
          (((n - 1).descFactorial (k - 1) : ℝ) * (2 : ℝ) ^ (k - 1)) ^ (g - 2) *
          (2 * (2 : ℝ) ^ (g - 2)))
        = (((2 : ℝ) ^ (2 * (k - 1)) + ((2 : ℝ) ^ (k - 1) - 1) ^ 2) /
            (2 * ((2 : ℝ) ^ (k - 1)) ^ 2)) *
          ((((2 : ℝ) ^ k - 1) * ((n - 1).descFactorial (k - 1) : ℝ)) ^ (g - 2) /
            ((((n - 1).descFactorial (k - 1) : ℝ) * (2 : ℝ) ^ (k - 1)) ^ (g - 2) *
              (2 : ℝ) ^ (g - 2))) := by
            field_simp [hd_ne, h2k1_ne]
      _ = (((2 : ℝ) ^ k - 1) / (2 : ℝ) ^ k) ^ 2 *
            (((2 : ℝ) ^ k - 1) / (2 : ℝ) ^ k) ^ (g - 2) *
            (1 + 1 / ((2 : ℝ) ^ k - 1) ^ 2) := by
            rw [h_alg, h_rest]; ring
  · push_cast [Nat.cast_sub h1le_k, Nat.cast_sub h1le_k1]
    have hg_split : g = 2 + (g - 2) := by omega
    have hg1_split : g - 1 = 1 + (g - 2) := by omega
    have hpow_g1 :
        ((2 : ℝ) ^ k - 1) ^ g / ((2 : ℝ) ^ k) ^ g =
          (((2 : ℝ) ^ k - 1) / (2 : ℝ) ^ k) ^ 2 *
            (((2 : ℝ) ^ k - 1) / (2 : ℝ) ^ k) ^ (g - 2) := by
      conv_lhs => rw [hg_split, pow_add, pow_add]
      rw [div_pow, div_pow, mul_div_mul_comm]
    have hpow_g2 :
        (((n - 1).descFactorial (k - 1) : ℝ) * (2 : ℝ) ^ (k - 1)) ^ g =
          (((n - 1).descFactorial (k - 1) : ℝ) * (2 : ℝ) ^ (k - 1)) ^ 2 *
            (((n - 1).descFactorial (k - 1) : ℝ) * (2 : ℝ) ^ (k - 1)) ^ (g - 2) := by
      conv_lhs => rw [hg_split, pow_add]
    rw [h1sub, div_pow, hpow_g1, hpow_g2, hg1_split, pow_add, pow_one]
    have h_alg :
        (2 * (2 : ℝ) ^ (k - 1) * ((2 : ℝ) ^ (k - 1) - 1)) /
          (2 * ((2 : ℝ) ^ (k - 1)) ^ 2) =
        (((2 : ℝ) ^ k - 1) / (2 : ℝ) ^ k) ^ 2 * (1 - 1 / ((2 : ℝ) ^ k - 1) ^ 2) := by
      rw [h2k_rel]
      set u : ℝ := (2 : ℝ) ^ (k - 1)
      have hu : u ≠ 0 := h2k1_ne
      have hu2 : 2 * u - 1 ≠ 0 := h2k1_sub_ne
      have hu2' : u * 2 - 1 ≠ 0 := fun h ↦ hu2 (by linarith)
      field_simp [hu, hu2, hu2']
      ring
    have h_rest :
        (((2 : ℝ) ^ k - 1) * ((n - 1).descFactorial (k - 1) : ℝ)) ^ (g - 2) /
          ((((n - 1).descFactorial (k - 1) : ℝ) * (2 : ℝ) ^ (k - 1)) ^ (g - 2) *
            (2 : ℝ) ^ (g - 2)) =
        (((2 : ℝ) ^ k - 1) / (2 : ℝ) ^ k) ^ (g - 2) := by
      rw [h2k_rel, mul_pow, mul_pow, div_pow, mul_pow]
      field_simp [hd_ne, h2k1_ne]
    calc
      2 * (2 : ℝ) ^ (k - 1) * ((2 : ℝ) ^ (k - 1) - 1) *
          (((n - 1).descFactorial (k - 1) : ℝ) ^ 2) *
          (((2 : ℝ) ^ k - 1) * ((n - 1).descFactorial (k - 1) : ℝ)) ^ (g - 2) /
        ((((n - 1).descFactorial (k - 1) : ℝ) * (2 : ℝ) ^ (k - 1)) ^ 2 *
          (((n - 1).descFactorial (k - 1) : ℝ) * (2 : ℝ) ^ (k - 1)) ^ (g - 2) *
          (2 * (2 : ℝ) ^ (g - 2)))
        = ((2 * (2 : ℝ) ^ (k - 1) * ((2 : ℝ) ^ (k - 1) - 1)) /
            (2 * ((2 : ℝ) ^ (k - 1)) ^ 2)) *
          ((((2 : ℝ) ^ k - 1) * ((n - 1).descFactorial (k - 1) : ℝ)) ^ (g - 2) /
            ((((n - 1).descFactorial (k - 1) : ℝ) * (2 : ℝ) ^ (k - 1)) ^ (g - 2) *
              (2 : ℝ) ^ (g - 2))) := by
            field_simp [hd_ne, h2k1_ne]
      _ = (((2 : ℝ) ^ k - 1) / (2 : ℝ) ^ k) ^ 2 *
            (((2 : ℝ) ^ k - 1) / (2 : ℝ) ^ k) ^ (g - 2) *
            (1 - 1 / ((2 : ℝ) ^ k - 1) ^ 2) := by
            rw [h_alg, h_rest]; ring
  · push_cast [Nat.cast_sub h1le_k]
    rw [h1sub, div_pow, h2k_rel, mul_pow, mul_pow, mul_pow, mul_one]
    field_simp [hd_ne, h2k1_ne]

/-- Coercion of the decidable finset filter for `(v, σ)` to `fiberOfPair hk v σ`. -/
private theorem coe_filter_firstVarSeq_eq_fiberOfPair {n m k : ℕ} (hk : 1 ≤ k)
    (v : Fin m → Fin n) (σ : Fin n → ℤ) :
    ((Finset.univ.filter fun φ : KFormula n m k ↦
      firstVarSeq hk φ = v ∧ firstTwoSign v (firstPolSeq hk φ) = σ) :
      Set (KFormula n m k)) = fiberOfPair hk v σ := by
  ext φ
  simp [mem_fiberOfPair_iff]

/-- **Exact conditional expectation identity for $Z(\phi)$ under $\mathbf{P}_{\mathrm{unif}}$**
(Appendix A, lines 668–695): on every valid fiber $(v, \sigma)$,
$\sum_{\phi \in \mathrm{fiber}(v, \sigma)} \mathbf{P}_{\mathrm{unif}}(\{\phi\})\,Z(\phi) =
\mathbf{P}_{\mathrm{unif}}(\mathrm{fiber}(v, \sigma)) \cdot
\mathbb{E}_{\mathrm{unif}}[Z]\,(1 + t_k)^{P(\sigma)}\,(1 - t_k)^{D(\sigma)}$. -/
theorem sum_unifDist_mul_satCount_fiberOfPair {n m k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {v : Fin m → Fin n} {σ : Fin n → ℤ} (hval : IsValidPair v σ) :
    (∑ φ ∈ Finset.univ.filter (fun φ : KFormula n m k ↦
        firstVarSeq hk φ = v ∧ firstTwoSign v (firstPolSeq hk φ) = σ),
      (unifDist n m k).real {φ} * (φ.satCount : ℝ)) =
    (unifDist n m k).real (fiberOfPair hk v σ) *
      (expectedSatCountUnif n m k *
        (1 + pairBias k) ^ pairSameCount n σ *
        (1 - pairBias k) ^ pairDiffCount n σ) := by
  classical
  let _ := isProbabilityMeasure_unifDist (m := m) hkn
  let _ : Nonempty (KFormula n m k) := nonempty_kFormula hkn
  let φ₀ : KFormula n m k := Classical.arbitrary (KFormula n m k)
  have hsum_fn :
      ∀ φ : KFormula n m k,
        (φ.satCount : ℝ) = ∑ x : Fin n → Bool, if φ.eval x = true then (1 : ℝ) else 0 := by
    intro φ
    rw [KFormula.satCount_def, KFormula.satSet_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> simp
  simp_rw [hsum_fn, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm_x :
      ∀ x : Fin n → Bool,
        (∑ φ ∈ Finset.univ.filter (fun φ : KFormula n m k ↦
            firstVarSeq hk φ = v ∧ firstTwoSign v (firstPolSeq hk φ) = σ),
          (unifDist n m k).real {φ} * if φ.eval x = true then (1 : ℝ) else 0) =
        (unifDist n m k).real (fiberOfPair hk v σ) *
          ((1 - (2 : ℝ)⁻¹ ^ k) ^ m *
            (1 + pairBias k) ^ pairSameCount n σ *
            (1 - pairBias k) ^ pairDiffCount n σ) := by
    intro x
    have h_bij_x :
        (Finset.univ.filter fun φ : KFormula n m k ↦
          (firstVarSeq hk φ = v ∧ firstTwoSign v (firstPolSeq hk φ) = σ) ∧
            φ.eval x = true).card =
        (Finset.univ.filter fun ψ : KFormula n m k ↦
          (firstVarSeq hk ψ = v ∧ firstTwoSign v (firstPolSeq hk ψ) = σ) ∧
            ψ.eval (zeroAssign n) = true).card := by
      refine Finset.card_bij (fun φ _ ↦ flipFormula x φ) ?_ ?_ ?_
      · intro φ hφ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hφ ⊢
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [firstVarSeq_flipFormula]; exact hφ.1.1
        · have hsign := firstTwoSign_flipFormula hk x φ
          rw [firstVarSeq_flipFormula, hφ.1.1, hφ.1.2] at hsign
          exact hsign
        · rw [flipFormula_eval_zeroAssign]; exact hφ.2
      · intro φ₁ _ φ₂ _ h
        exact (flipFormula x).injective h
      · intro ψ hψ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hψ
        refine ⟨(flipFormula x).symm ψ, ?_, (flipFormula x).apply_symm_apply ψ⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hinv : (flipFormula x).symm ψ = flipFormula x ψ := rfl
        rw [hinv]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [firstVarSeq_flipFormula]; exact hψ.1.1
        · have hsign := firstTwoSign_flipFormula hk x ψ
          rw [firstVarSeq_flipFormula, hψ.1.1, hψ.1.2] at hsign
          exact hsign
        · have hev := flipFormula_eval_zeroAssign x (flipFormula x ψ)
          have hff : flipFormula x (flipFormula x ψ) = ψ :=
            (flipFormula x).left_inv ψ
          rw [hff, hψ.2] at hev
          exact hev.symm
    have h_sum_ite :
        (∑ φ ∈ Finset.univ.filter (fun φ : KFormula n m k ↦
            firstVarSeq hk φ = v ∧ firstTwoSign v (firstPolSeq hk φ) = σ),
          (unifDist n m k).real {φ} * if φ.eval x = true then (1 : ℝ) else 0) =
        (((Finset.univ.filter fun ψ : KFormula n m k ↦
          (firstVarSeq hk ψ = v ∧ firstTwoSign v (firstPolSeq hk ψ) = σ) ∧
            ψ.eval (zeroAssign n) = true).card : ℝ)) *
          (unifDist n m k).real {φ₀} := by
      have hconst := unifDist_real_singleton (m := m) hkn
      have hite :
          (∑ φ ∈ Finset.univ.filter (fun φ : KFormula n m k ↦
              firstVarSeq hk φ = v ∧ firstTwoSign v (firstPolSeq hk φ) = σ),
            (unifDist n m k).real {φ} * if φ.eval x = true then (1 : ℝ) else 0) =
          ∑ φ ∈ Finset.univ.filter (fun φ : KFormula n m k ↦
            (firstVarSeq hk φ = v ∧ firstTwoSign v (firstPolSeq hk φ) = σ) ∧
              φ.eval x = true),
            (unifDist n m k).real {φ₀} := by
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun φ _ ↦ ?_
        rw [hconst φ, hconst φ₀]
        split_ifs <;> simp_all
      rw [hite, Finset.sum_const, nsmul_eq_mul, h_bij_x]
    have h_fib_prob :
        (unifDist n m k).real (fiberOfPair hk v σ) =
          (((Finset.univ.filter fun φ : KFormula n m k ↦
            firstVarSeq hk φ = v ∧ firstTwoSign v (firstPolSeq hk φ) = σ).card : ℝ)) *
            (unifDist n m k).real {φ₀} := by
      rw [← coe_filter_firstVarSeq_eq_fiberOfPair hk v σ, ← sum_measureReal_singleton]
      have hconst := unifDist_real_singleton (m := m) hkn
      conv_lhs =>
        rw [Finset.sum_congr rfl fun φ _ ↦ (hconst φ).trans (hconst φ₀).symm,
          Finset.sum_const, nsmul_eq_mul]
    rw [h_sum_ite, h_fib_prob, card_fiberOfPair_sat_zeroAssign hk hval, card_fiberOfPair hk hval]
    have h_ratio :
        ((∏ i : Fin n, localSatWeight n k (firstVarFiber v i).card (σ i) : ℕ) : ℝ) /
          ((((n - 1).descFactorial (k - 1) * 2 ^ (k - 1)) ^ m *
            ∏ i : Fin n,
              let g := (firstVarFiber v i).card
              if 2 ≤ g then 2 ^ (g - 1) else 2 ^ g : ℕ) : ℝ) =
        (1 - (2 : ℝ)⁻¹ ^ k) ^ m *
          (1 + pairBias k) ^ pairSameCount n σ *
          (1 - pairBias k) ^ pairDiffCount n σ := by
      have hden_split :
          (((n - 1).descFactorial (k - 1) * 2 ^ (k - 1)) ^ m *
            ∏ i : Fin n,
              let g := (firstVarFiber v i).card
              if 2 ≤ g then 2 ^ (g - 1) else 2 ^ g : ℕ) =
          ∏ i : Fin n,
            (((n - 1).descFactorial (k - 1) * 2 ^ (k - 1)) ^ (firstVarFiber v i).card *
              (let g := (firstVarFiber v i).card
               if 2 ≤ g then 2 ^ (g - 1) else 2 ^ g)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_card_firstVarFiber]
      rw [hden_split, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
      have hprod_i :
          (∏ i : Fin n,
            (localSatWeight n k (firstVarFiber v i).card (σ i) : ℝ) /
              ((((n - 1).descFactorial (k - 1) * 2 ^ (k - 1)) ^ (firstVarFiber v i).card *
                (let g := (firstVarFiber v i).card
                 if 2 ≤ g then 2 ^ (g - 1) else 2 ^ g) : ℕ) : ℝ)) =
          (∏ i : Fin n, (1 - (2 : ℝ)⁻¹ ^ k) ^ (firstVarFiber v i).card) *
            (∏ i : Fin n,
              if 2 ≤ (firstVarFiber v i).card then
                if σ i = 1 then 1 + pairBias k else 1 - pairBias k
              else 1) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ localSatWeight_div_real hk hkn _ (hval i)
      rw [hprod_i, Finset.prod_pow_eq_pow_sum, sum_card_firstVarFiber,
        mul_assoc ((1 - (2 : ℝ)⁻¹ ^ k) ^ m)]
      congr 1
      have hsplit_pd :
          (∏ i : Fin n,
            if 2 ≤ (firstVarFiber v i).card then
              if σ i = 1 then 1 + pairBias k else 1 - pairBias k
            else 1) =
          (∏ i : Fin n, if σ i = 1 then 1 + pairBias k else 1) *
            (∏ i : Fin n, if σ i = -1 then 1 - pairBias k else 1) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hvi := hval i
        by_cases hg : 2 ≤ (firstVarFiber v i).card
        · simp only [hg, ↓reduceIte] at hvi ⊢
          rcases hvi with h1 | hm1
          · simp [h1]
          · simp [hm1]
        · simp only [hg, ↓reduceIte] at hvi ⊢
          simp [hvi]
      rw [hsplit_pd, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
        Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
        pairSameCount_def, pairDiffCount_def]
    have hden_ne :
        ((((n - 1).descFactorial (k - 1) * 2 ^ (k - 1)) ^ m *
          ∏ i : Fin n,
            let g := (firstVarFiber v i).card
            if 2 ≤ g then 2 ^ (g - 1) else 2 ^ g : ℕ) : ℝ) ≠ 0 := by
      have hpos1 : 0 < ((n - 1).descFactorial (k - 1) * 2 ^ (k - 1)) ^ m :=
        Nat.pow_pos (Nat.mul_pos (Nat.descFactorial_pos.mpr (by omega)) (Nat.two_pow_pos _))
      have hpos2 :
          0 < ∏ i : Fin n,
            let g := (firstVarFiber v i).card
            if 2 ≤ g then 2 ^ (g - 1) else 2 ^ g := by
        refine Finset.prod_pos fun i _ ↦ ?_
        dsimp; split_ifs <;> exact Nat.two_pow_pos _
      exact Nat.cast_ne_zero.mpr (Nat.mul_pos hpos1 hpos2).ne'
    have hmul_eq :
        ((∏ i : Fin n, localSatWeight n k (firstVarFiber v i).card (σ i) : ℕ) : ℝ) =
          ((((n - 1).descFactorial (k - 1) * 2 ^ (k - 1)) ^ m *
            ∏ i : Fin n,
              let g := (firstVarFiber v i).card
              if 2 ≤ g then 2 ^ (g - 1) else 2 ^ g : ℕ) : ℝ) *
          ((1 - (2 : ℝ)⁻¹ ^ k) ^ m *
            (1 + pairBias k) ^ pairSameCount n σ *
            (1 - pairBias k) ^ pairDiffCount n σ) :=
      ((div_eq_iff hden_ne).mp h_ratio).trans (mul_comm _ _)
    rw [hmul_eq]
    ring
  simp_rw [hterm_x, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, expectedSatCountUnif_def]
  ring

end ConditionalExpectation

/-! ### Marginal Laws of $v$ and Exact Fiber Probabilities of $(v, \sigma)$ -/

section MarginalAndFiberLaws

private theorem finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Under `unifDist n m k`, the first-variable sequence `firstVarSeq hk` is uniformly distributed
on `Fin m → Fin n`. -/
theorem map_firstVarSeq_unifDist {n m k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (unifDist n m k).map (firstVarSeq hk) = uniformOn Set.univ := by
  classical
  let _ : Nonempty (KFormula n m k) := nonempty_kFormula hkn
  have hn_pos : 0 < n := by omega
  let _ : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  ext s hs
  rw [Measure.map_apply (measurable_of_finite _) hs, unifDist_def, uniformOn_univ,
    uniformOn_univ, Measure.count_apply_finite _ (Set.toFinite _),
    Measure.count_apply_finite _ (Set.toFinite _)]
  have hfib :
      ∀ v : Fin m → Fin n,
        (Finset.univ.filter fun φ : KFormula n m k ↦ firstVarSeq hk φ = v).card =
          (2 ^ k * (n - 1).descFactorial (k - 1)) ^ m := by
    intro v
    have hsub :
        (Finset.univ.filter fun φ : KFormula n m k ↦ firstVarSeq hk φ = v).card =
          Fintype.card {φ : KFormula n m k // firstVarSeq hk φ = v} := by
      rw [Fintype.card_subtype]
    rw [hsub, Fintype.card_congr (equivFormulaWithFirstVars hk v), Fintype.card_prod,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_pi]
    simp_rw [card_clauseTail]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_pow]
    congr 1
    have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
      have hk1 : k = 1 + (k - 1) := by omega
      conv_lhs => rw [hk1, pow_add, pow_one]
    rw [h2k]
    ring
  have hpre :
      (Set.toFinite ((firstVarSeq hk) ⁻¹' s)).toFinset.card =
        (Set.toFinite s).toFinset.card * (2 ^ k * (n - 1).descFactorial (k - 1)) ^ m := by
    have hbi :
        (Set.toFinite ((firstVarSeq hk) ⁻¹' s)).toFinset =
          (Set.toFinite s).toFinset.biUnion
            (fun v ↦ Finset.univ.filter fun φ ↦ firstVarSeq hk φ = v) := by
      ext φ; simp
    rw [hbi, Finset.card_biUnion]
    · simp [hfib]
    · intro v₁ _ v₂ _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro φ h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
  have hdesc_rel : n.descFactorial k = n * (n - 1).descFactorial (k - 1) := by
    have hn1 : n = (n - 1) + 1 := by omega
    have hk1 : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hn1, hk1]
    rw [Nat.succ_descFactorial_succ, ← hn1]
  rw [hpre, Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, card_kFormula, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    hdesc_rel]
  have hpow_split :
      (2 ^ k * (n * (n - 1).descFactorial (k - 1))) ^ m =
        n ^ m * (2 ^ k * (n - 1).descFactorial (k - 1)) ^ m := by
    rw [← mul_pow]
    congr 1
    ring
  have hne0 : (((2 ^ k * (n - 1).descFactorial (k - 1)) ^ m : ℕ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr
      (Nat.pow_pos
        (Nat.mul_pos (Nat.two_pow_pos k) (Nat.descFactorial_pos.mpr (by omega)))).ne'
  rw [hpow_split, Nat.cast_mul, Nat.cast_mul,
    ENNReal.mul_div_mul_right _ _ hne0 (ENNReal.natCast_ne_top _)]

/-- Under `plantedDist n m k`, the first-variable sequence `firstVarSeq hk` is uniformly
distributed on `Fin m → Fin n`. -/
theorem map_firstVarSeq_plantedDist {n m k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (plantedDist n m k).map (firstVarSeq hk) = uniformOn Set.univ := by
  classical
  have hn_pos : 0 < n := by omega
  let _ : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  have h_zero :
      (plantedGiven n m k (zeroAssign n)).map (firstVarSeq hk) = uniformOn Set.univ := by
    ext s hs
    simp only [Measure.map_apply (measurable_of_finite _) hs, plantedGiven_def, uniformOn,
      cond_apply (Set.toFinite _).measurableSet,
      Measure.count_apply_finite _ ((Set.toFinite _).inter_of_left _),
      Measure.count_apply_finite _ (Set.toFinite _)]
    let d := (n - 1).descFactorial (k - 1)
    let w : Bool → ℕ := fun b ↦ d * (if b then 2 ^ (k - 1) - 1 else 2 ^ (k - 1))
    have hfib_sat :
        ∀ v : Fin m → Fin n,
          (Finset.univ.filter fun φ : KFormula n m k ↦
            φ.eval (zeroAssign n) = true ∧ firstVarSeq hk φ = v).card =
            ((2 ^ k - 1) * d) ^ m := by
      intro v
      have hcongr :
          (Finset.univ.filter fun φ : KFormula n m k ↦
            φ.eval (zeroAssign n) = true ∧ firstVarSeq hk φ = v) =
          (Finset.univ.filter fun φ : KFormula n m k ↦
            firstVarSeq hk φ = v ∧ firstPolSeq hk φ ∈ (Finset.univ : Finset (Fin m → Bool)) ∧
              φ.eval (zeroAssign n) = true) := by
        ext φ; simp [and_comm]
      rw [hcongr, card_firstVarSeq_sat_zeroAssign_mem, sum_prod_bool_eq_pow w,
        Fintype.card_fin]
      congr 1
      dsimp [w]
      have h1le1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
      have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
        have hk1 : k = 1 + (k - 1) := by omega
        conv_lhs => rw [hk1, pow_add, pow_one]
      have hnat : 2 ^ (k - 1) + (2 ^ (k - 1) - 1) = 2 ^ k - 1 := by omega
      calc
        d * 2 ^ (k - 1) + d * (2 ^ (k - 1) - 1)
            = d * (2 ^ (k - 1) + (2 ^ (k - 1) - 1)) := by ring
        _ = (2 ^ k - 1) * d := by rw [hnat, mul_comm]
    have hpre :
        (Set.toFinite ({φ : KFormula n m k | φ.eval (zeroAssign n) = true} ∩
          ((firstVarSeq hk) ⁻¹' s))).toFinset.card =
          (Set.toFinite s).toFinset.card * ((2 ^ k - 1) * d) ^ m := by
      have hbi :
          (Set.toFinite ({φ : KFormula n m k | φ.eval (zeroAssign n) = true} ∩
            ((firstVarSeq hk) ⁻¹' s))).toFinset =
            (Set.toFinite s).toFinset.biUnion
              (fun v ↦ Finset.univ.filter fun φ ↦
                φ.eval (zeroAssign n) = true ∧ firstVarSeq hk φ = v) := by
        ext φ; simp [and_comm]
      rw [hbi, Finset.card_biUnion]
      · simp_rw [hfib_sat]
        simp [Finset.sum_const]
      · intro v₁ _ v₂ _ hne
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro φ h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
    have htot :
        (Set.toFinite {φ : KFormula n m k | φ.eval (zeroAssign n) = true}).toFinset.card =
          n ^ m * ((2 ^ k - 1) * d) ^ m := by
      have hdesc_rel : n.descFactorial k = n * d := by
        have hn1 : n = (n - 1) + 1 := by omega
        have hk1 : k = (k - 1) + 1 := by omega
        conv_lhs => rw [hn1, hk1]
        rw [Nat.succ_descFactorial_succ, ← hn1]
      have hcongr :
          (Set.toFinite {φ : KFormula n m k | φ.eval (zeroAssign n) = true}).toFinset =
            Finset.univ.filter fun φ : KFormula n m k ↦ φ.eval (zeroAssign n) = true := by
        ext φ; simp
      rw [hcongr, card_kFormula_satisfied, hdesc_rel, ← mul_pow]
      congr 1
      ring
    have huniv_card :
        (Set.toFinite (Set.univ : Set (Fin m → Fin n))).toFinset.card = n ^ m := by
      simp
    have h_inter_univ :
        (Set.toFinite ({φ : KFormula n m k | φ.eval (zeroAssign n) = true} ∩
          ((firstVarSeq hk) ⁻¹' Set.univ))).toFinset.card =
        (Set.toFinite {φ : KFormula n m k | φ.eval (zeroAssign n) = true}).toFinset.card := by
      congr 1
      ext φ; simp
    have hs_eq :
        (Set.toFinite (Set.univ ∩ s)).toFinset.card = (Set.toFinite s).toFinset.card := by
      congr 1
      ext x; simp
    have h2k : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    have hne0 : ((((2 ^ k - 1) * d) ^ m : ℕ) : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr
        (Nat.pow_pos (Nat.mul_pos (by omega) (Nat.descFactorial_pos.mpr (by omega)))).ne'
    simp only [hpre, htot, huniv_card, hs_eq, Nat.cast_mul]
    rw [ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _))]
    calc
      (((n ^ m : ℕ) : ℝ≥0∞)⁻¹ * ((((2 ^ k - 1) * d) ^ m : ℕ) : ℝ≥0∞)⁻¹) *
        (((Set.toFinite s).toFinset.card : ℝ≥0∞) * ((((2 ^ k - 1) * d) ^ m : ℕ) : ℝ≥0∞))
        = (((n ^ m : ℕ) : ℝ≥0∞)⁻¹ * ((Set.toFinite s).toFinset.card : ℝ≥0∞)) *
            (((((2 ^ k - 1) * d) ^ m : ℕ) : ℝ≥0∞)⁻¹ * ((((2 ^ k - 1) * d) ^ m : ℕ) : ℝ≥0∞)) := by
          ring
      _ = ((n ^ m : ℕ) : ℝ≥0∞)⁻¹ * ((Set.toFinite s).toFinset.card : ℝ≥0∞) := by
          rw [ENNReal.inv_mul_cancel hne0 (ENNReal.natCast_ne_top _), mul_one]
  have h_each :
      ∀ x : Fin n → Bool,
        (plantedGiven n m k x).map (firstVarSeq hk) = uniformOn Set.univ := by
    intro x
    have hcomp :
        (plantedGiven n m k x).map (firstVarSeq hk) =
          ((plantedGiven n m k x).map (flipFormula x)).map (firstVarSeq hk) := by
      rw [Measure.map_map (measurable_of_finite _) (measurable_of_finite _)]
      rfl
    rw [hcomp, map_flipFormula_plantedGiven x, h_zero]
  ext s hs
  rw [Measure.map_apply (measurable_of_finite _) hs, plantedDist_def, FunLike.coe_smul,
    Pi.smul_apply, finset_sum_measure_apply]
  have hterm :
      ∀ x : Fin n → Bool,
        plantedGiven n m k x ((firstVarSeq hk) ⁻¹' s) = uniformOn Set.univ s := by
    intro x
    rw [← Measure.map_apply (measurable_of_finite _) hs, h_each x]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
  rw [← mul_assoc, Nat.cast_pow, Nat.cast_ofNat,
    ENNReal.inv_mul_cancel (by positivity) (ENNReal.pow_ne_top (by simp)), one_mul]

/-- Exact joint fiber probability `(unifDist n m k).real (fiberOfPair hk v σ)` for any
valid pair `(v, σ)`: equal to
`((n : ℝ) ^ m)⁻¹ * ((1 / 2) ^ (pairSameCount n σ + pairDiffCount n σ))`. -/
theorem unifDist_fiberOfPair_eq {n m k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {v : Fin m → Fin n} {σ : Fin n → ℤ} (hval : IsValidPair v σ) :
    (unifDist n m k).real (fiberOfPair hk v σ) =
      (((n : ℝ) ^ m)⁻¹) *
        ((1 / 2 : ℝ) ^ (pairSameCount n σ + pairDiffCount n σ)) := by
  classical
  let _ := isProbabilityMeasure_unifDist (m := m) hkn
  let _ : Nonempty (KFormula n m k) := nonempty_kFormula hkn
  let φ₀ : KFormula n m k := Classical.arbitrary (KFormula n m k)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [← coe_filter_firstVarSeq_eq_fiberOfPair hk v σ, ← sum_measureReal_singleton]
  have hconst := unifDist_real_singleton (m := m) hkn
  conv_lhs =>
    rw [Finset.sum_congr rfl fun φ _ ↦ (hconst φ).trans (hconst φ₀).symm,
      Finset.sum_const, nsmul_eq_mul]
  rw [card_fiberOfPair hk hval, hconst φ₀]
  have hdesc_rel :
      (n.descFactorial k : ℝ) = (n : ℝ) * ((n - 1).descFactorial (k - 1) : ℝ) := by
    have hn1 : n = (n - 1) + 1 := by omega
    have hk1 : k = (k - 1) + 1 := by omega
    have hnat : n.descFactorial k = n * (n - 1).descFactorial (k - 1) := by
      conv_lhs => rw [hn1, hk1]
      rw [Nat.succ_descFactorial_succ, ← hn1]
    exact_mod_cast hnat
  have hk1 : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
    have hk' : k = 1 + (k - 1) := by omega
    conv_lhs => rw [hk', pow_add, pow_one]
  have hprod_2 :
      ((∏ i : Fin n,
          let g := (firstVarFiber v i).card
          if 2 ≤ g then 2 ^ (g - 1) else 2 ^ g : ℕ) : ℝ) =
        (2 : ℝ) ^ m * ((1 / 2 : ℝ) ^ (pairSameCount n σ + pairDiffCount n σ)) := by
    rw [Nat.cast_prod]
    have hterm :
        ∀ i : Fin n,
          ((let g := (firstVarFiber v i).card
            if 2 ≤ g then 2 ^ (g - 1) else 2 ^ g : ℕ) : ℝ) =
            (2 : ℝ) ^ (firstVarFiber v i).card *
              (if 2 ≤ (firstVarFiber v i).card then (1 / 2 : ℝ) else 1) := by
      intro i
      dsimp
      split_ifs with hg
      · push_cast
        have hg_split :
            (firstVarFiber v i).card = 1 + ((firstVarFiber v i).card - 1) := by omega
        conv_rhs => rw [hg_split, pow_add, pow_one]
        ring
      · push_cast
        ring
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_card_firstVarFiber]
    congr 1
    have h_ind_eq :
        ∀ i : Fin n,
          (if 2 ≤ (firstVarFiber v i).card then (1 / 2 : ℝ) else 1) =
            (if σ i = 1 then (1 / 2 : ℝ) else 1) * (if σ i = -1 then (1 / 2 : ℝ) else 1) := by
      intro i
      have hvi := hval i
      by_cases hg : 2 ≤ (firstVarFiber v i).card
      · simp only [hg, ↓reduceIte] at hvi ⊢
        rcases hvi with h1 | hm1
        · simp [h1]
        · simp [hm1]
      · simp only [hg, ↓reduceIte] at hvi ⊢
        rw [hvi]
        norm_num
    simp only [h_ind_eq, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one,
      mul_one, Finset.prod_const, pairSameCount_def, pairDiffCount_def, ← pow_add]
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    hprod_2, hdesc_rel, hk1]
  have hd_ne : ((n - 1).descFactorial (k - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (by omega)).ne'
  have h2k1_ne : (2 : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [mul_pow, mul_pow, mul_pow]
  field_simp [hn_pos.ne', hd_ne, h2k1_ne]
  ring

/-- Exact joint fiber probability `(plantedDist n m k).real (fiberOfPair hk v σ)` for any
valid pair `(v, σ)`: equal to
`((n : ℝ) ^ m)⁻¹ * (1 / 2 + 1 / (2 * (2 ^ k - 1) ^ 2)) ^ P *
(1 / 2 - 1 / (2 * (2 ^ k - 1) ^ 2)) ^ D`. -/
theorem plantedDist_fiberOfPair_eq {n m k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {v : Fin m → Fin n} {σ : Fin n → ℤ} (hval : IsValidPair v σ) :
    (plantedDist n m k).real (fiberOfPair hk v σ) =
      (((n : ℝ) ^ m)⁻¹) *
        ((1 / 2 + 1 / (2 * ((2 : ℝ) ^ k - 1) ^ 2)) ^ pairSameCount n σ) *
        ((1 / 2 - 1 / (2 * ((2 : ℝ) ^ k - 1) ^ 2)) ^ pairDiffCount n σ) := by
  classical
  let _ := isProbabilityMeasure_unifDist (m := m) hkn
  let _ := isProbabilityMeasure_plantedDist (m := m) hk hkn
  have hEpos := expectedSatCountUnif_pos n m hk
  have h2k_sub_ne : (2 : ℝ) ^ k - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
    linarith
  rw [← coe_filter_firstVarSeq_eq_fiberOfPair hk v σ, ← sum_measureReal_singleton]
  simp_rw [plantedDist_real_singleton_eq_mul_unifDist hk hkn,
    mul_comm _ ((unifDist n m k).real _),
    mul_div_assoc', ← Finset.sum_div, sum_unifDist_mul_satCount_fiberOfPair hk hkn hval,
    unifDist_fiberOfPair_eq hk hkn hval]
  have h_bias_pos :
      (1 / 2 : ℝ) * (1 + pairBias k) = 1 / 2 + 1 / (2 * ((2 : ℝ) ^ k - 1) ^ 2) := by
    rw [pairBias_def]
    field_simp [h2k_sub_ne]
  have h_bias_neg :
      (1 / 2 : ℝ) * (1 - pairBias k) = 1 / 2 - 1 / (2 * ((2 : ℝ) ^ k - 1) ^ 2) := by
    rw [pairBias_def]
    field_simp [h2k_sub_ne]
  rw [pow_add, ← h_bias_pos, ← h_bias_neg, mul_pow, mul_pow]
  field_simp [hEpos.ne']

end MarginalAndFiberLaws

end Papers.arxiv_1401_2205
