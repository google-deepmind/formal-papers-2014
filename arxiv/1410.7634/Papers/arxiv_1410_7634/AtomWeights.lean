module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Tephnadze, "A note on the strong
   convergence of two-dimensional Walsh-Fourier series", arXiv:1410.7634 (v1),
   https://arxiv.org/abs/1410.7634v1. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1410_7634.Defs
import Mathlib.Analysis.PSeries

/-!
# Strong-Convergence Weights, Block Cauchy-Schwarz Bounds, and $L^2$/Fubini Helpers

Provides the logarithmic weights, elementary series convergence, dyadic block Cauchy--Schwarz
bounds, coordinate-swap symmetry, $L^2$ contraction bridges, and fiber-projection estimates used in
the atomic strong-convergence proof for `arXiv:1410.7634v1`.

## Main declarations

- `logWeight`, `invTerm`, `summable_inv_mul_log_sq`: weight `(m * (log (m + 1))^2)` and
  summability of `∑' n, 1 / ((n + 1) * (log (n + 2))^2)`.
- `sum_Ico_mul_eq`, `sum_block_four_inv_logWeight_le`, `sum_block_cs_bound`: dyadic block
  reindexing and Cauchy--Schwarz bounds for sums over `[2^N, Q * 2^N)`.
- `setIntegral_norm_le_sqrt_measure_mul_sqrt_integral_sq`, `integral_split_four`,
  `integral_norm_partialSum2D_swap`, `fiberProj_memLp`, `integral_Zcompl_norm_walshDirichlet_le`:
  Cauchy--Schwarz, four-region decomposition, coordinate-swap symmetry, fiber integrability, and
  1D Walsh--Dirichlet bounds.

## Source correspondence

Internal prerequisite infrastructure for `Papers/arxiv_1410_7634/AtomBounds.lean` and
`Papers/arxiv_1410_7634/GoginavaGogoladze.lean` (`main.tex`
L223--228, Theorem G / Eq. (6)).
-/

public section

open Filter MeasureTheory Set Topology PaperLib
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_1410_7634

/-! ### Section 1: Logarithmic weight bounds and block Cauchy-Schwarz inequalities -/

/-- Strong-convergence denominator weight `m * (log (m + 1))^2`. -/
noncomputable def logWeight (m : ℕ) : ℝ := (m : ℝ) * Real.log ((m : ℝ) + 1) ^ 2

/-- Definitional unfolding of `logWeight`. -/
theorem logWeight_def (m : ℕ) : logWeight m = (m : ℝ) * Real.log ((m : ℝ) + 1) ^ 2 := by rfl

/-- Positivity of `logWeight m` for every `m ≥ 1`. -/
theorem logWeight_pos {m : ℕ} (hm : 1 ≤ m) : 0 < logWeight m := by
  have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rw [logWeight_def]
  exact mul_pos (by positivity) (sq_pos_of_pos (Real.log_pos (by linarith)))

/-- Reciprocal strong-convergence weight `1 / logWeight (n + 1)` for `n : ℕ`. -/
noncomputable def invTerm (n : ℕ) : ℝ := 1 / logWeight (n + 1)

/-- Definitional unfolding of `invTerm`. -/
theorem invTerm_def (n : ℕ) : invTerm n = 1 / logWeight (n + 1) := by rfl

/-- Nonnegativity of `invTerm n` for every `n : ℕ`. -/
theorem invTerm_nonneg (n : ℕ) : 0 ≤ invTerm n := by
  rw [invTerm_def]
  exact div_nonneg zero_le_one (logWeight_pos (Nat.succ_pos n)).le

private lemma sum_Ico_dyadic_block {α : Type*} [AddCommMonoid α] (f : ℕ → α) (K : ℕ) :
    ∑ m ∈ Finset.Ico 1 (2 ^ K), f m =
      ∑ k ∈ Finset.range K, ∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), f m := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ← ih]
    exact (Finset.sum_Ico_consecutive f Nat.one_le_two_pow
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ K))).symm

/-- Summability of `1 / ((n + 1) * (log (n + 2))^2)` over `n : ℕ`. -/
theorem summable_inv_mul_log_sq : Summable invTerm := by
  let S : ℝ := (1 / Real.log 2 ^ 2) * (1 + ∑' k : ℕ, 1 / (k : ℝ) ^ 2)
  refine summable_of_sum_range_le (c := S) invTerm_nonneg fun K ↦ ?_
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK_le : K + 1 ≤ 2 ^ (K + 1) := by
    have := Nat.lt_pow_self (a := 2) (n := K + 1) (by norm_num); omega
  have hsub : ∑ n ∈ Finset.range K, invTerm n ≤
      ∑ m ∈ Finset.Ico 1 (2 ^ (K + 1)), 1 / logWeight m := by
    rw [← show ∑ m ∈ Finset.Ico 1 (K + 1), 1 / logWeight m = ∑ n ∈ Finset.range K, invTerm n by
      rw [Finset.sum_Ico_eq_sum_range]
      simp only [invTerm_def, Nat.add_sub_cancel, add_comm]]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hK_le) fun m _ _ ↦
      div_nonneg zero_le_one (by
        by_cases hm : 1 ≤ m
        · exact (logWeight_pos hm).le
        · simp [show m = 0 by omega, logWeight_def])
  rw [sum_Ico_dyadic_block (fun m ↦ 1 / logWeight m) (K + 1),
    Finset.sum_range_eq_add_Ico _ (Nat.succ_pos K)] at hsub
  have hk0 : ∑ m ∈ Finset.Ico (2 ^ 0) (2 ^ (0 + 1)), 1 / logWeight m = 1 / Real.log 2 ^ 2 := by
    simp [logWeight_def, show (Finset.Ico 1 2 : Finset ℕ) = {1} by decide]; norm_num
  have hk_pos : ∀ k ∈ Finset.Ico 1 (K + 1),
      ∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), 1 / logWeight m ≤
        (1 / Real.log 2 ^ 2) * (1 / (k : ℝ) ^ 2) := fun k hk ↦ by
    have hk1 : 1 ≤ k := (Finset.mem_Ico.1 hk).1
    have hterm : ∀ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
        1 / logWeight m ≤ 1 / ((2 ^ k : ℝ) * ((k : ℝ) * Real.log 2) ^ 2) := fun m hm ↦ by
      have hm_cast : (2 ^ k : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Ico.1 hm).1
      have hlog_ge : (k : ℝ) * Real.log 2 ≤ Real.log ((m : ℝ) + 1) := by
        rw [← Real.log_pow]; exact Real.log_le_log (by positivity) (by linarith)
      have hkl : 0 < (k : ℝ) * Real.log 2 := mul_pos (by positivity) hlog2
      rw [logWeight_def]
      exact one_div_le_one_div_of_le (by positivity)
        (mul_le_mul hm_cast (sq_le_sq' (by linarith) hlog_ge) (by positivity) (by positivity))
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
      show 2 ^ (k + 1) - 2 ^ k = 2 ^ k by rw [pow_succ, mul_two, Nat.add_sub_cancel]]
    push_cast
    have h1 : (2 : ℝ) ^ k ≠ 0 := by positivity
    have h2 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have h3 : Real.log 2 ≠ 0 := hlog2.ne'
    field_simp
  have hps : Summable (fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.2 (by norm_num)
  have hsum_tail := (Finset.sum_le_sum hk_pos).trans ((Finset.mul_sum _ _ _).symm.le.trans
    (mul_le_mul_of_nonneg_left (hps.sum_le_tsum _ fun _ _ ↦ by positivity) (by positivity)))
  linarith [hsub, hk0, hsum_tail]

/-- Dyadic-block reindexing identity for sums over `Finset.Ico M (Q * M)`. -/
theorem sum_Ico_mul_eq {α : Type*} [AddCommMonoid α] (f : ℕ → α) (Q M : ℕ) :
    ∑ q ∈ Finset.Ico 1 Q, ∑ r ∈ Finset.range M, f (q * M + r) =
      ∑ m ∈ Finset.Ico M (Q * M), f m := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    by_cases hQ : Q = 0
    · subst hQ; simp
    · have hQ1 : 1 ≤ Q := Nat.pos_of_ne_zero hQ
      rw [Finset.sum_Ico_succ_top hQ1, ih, Nat.succ_mul,
        ← Finset.sum_Ico_consecutive f (Nat.le_mul_of_pos_left M hQ1) (Nat.le_add_right _ _)]
      congr 1; rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]

private lemma logWeight_ge_block_of_ge {N q r : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q) :
    (2 ^ N : ℝ) * logWeight q ≤ logWeight (q * 2 ^ N + r) := by
  have h2N : 2 ≤ 2 ^ N := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hN)
  have hm_cast : (q : ℝ) * (2 ^ N : ℝ) ≤ ((q * 2 ^ N + r : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_add_right (q * 2 ^ N) r
  have harg_ge : (q : ℝ) + 1 ≤ ((q * 2 ^ N + r : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by nlinarith : q + 1 ≤ q * 2 ^ N + r + 1)
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hlog_ge : Real.log ((q : ℝ) + 1) ≤ Real.log (((q * 2 ^ N + r : ℕ) : ℝ) + 1) :=
    Real.log_le_log (by linarith) harg_ge
  have hlog_pos : 0 < Real.log ((q : ℝ) + 1) := Real.log_pos (by linarith)
  simp only [logWeight_def]
  calc (2 ^ N : ℝ) * ((q : ℝ) * Real.log ((q : ℝ) + 1) ^ 2)
      = ((q : ℝ) * (2 ^ N : ℝ)) * Real.log ((q : ℝ) + 1) ^ 2 := by ring
    _ ≤ ((q * 2 ^ N + r : ℕ) : ℝ) * Real.log (((q * 2 ^ N + r : ℕ) : ℝ) + 1) ^ 2 :=
        mul_le_mul hm_cast (sq_le_sq' (by linarith) hlog_ge) (by positivity) (by positivity)

private lemma logWeight_ge_radix_of_ge {N q r : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q) :
    (q : ℝ) * (2 ^ N : ℝ) * ((N : ℝ) * Real.log 2) ^ 2 ≤ logWeight (q * 2 ^ N + r) := by
  have hm_ge : (q : ℝ) * (2 ^ N : ℝ) ≤ ((q * 2 ^ N + r : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_add_right (q * 2 ^ N) r
  have harg_ge : (2 ^ N : ℝ) ≤ ((q * 2 ^ N + r : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by nlinarith [Nat.le_mul_of_pos_left (2 ^ N) hq] :
      2 ^ N ≤ q * 2 ^ N + r + 1)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog_ge : (N : ℝ) * Real.log 2 ≤ Real.log (((q * 2 ^ N + r : ℕ) : ℝ) + 1) := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) harg_ge
  rw [logWeight_def]
  exact mul_le_mul hm_ge (sq_le_sq' (by nlinarith) hlog_ge) (by positivity) (by positivity)

/-- Uniform bound on block sums of `4 / logWeight (q * 2^N + r)` (`N ≥ 1`). -/
theorem sum_block_four_inv_logWeight_le {N : ℕ} (hN : 1 ≤ N) (Q : ℕ) :
    ∑ q ∈ Finset.Ico 1 Q, ∑ r ∈ Finset.range (2 ^ N), (4 : ℝ) / logWeight (q * 2 ^ N + r) ≤
      4 * ∑' n : ℕ, invTerm n := by
  have hq_bound : ∀ q ∈ Finset.Ico 1 Q,
      ∑ r ∈ Finset.range (2 ^ N), (4 : ℝ) / logWeight (q * 2 ^ N + r) ≤ 4 * invTerm (q - 1) :=
    fun q hq ↦ by
      have hq1 : 1 ≤ q := (Finset.mem_Ico.1 hq).1
      refine (Finset.sum_le_sum fun _ _ ↦ div_le_div_of_nonneg_left (by norm_num)
        (mul_pos (by positivity) (logWeight_pos hq1))
        (logWeight_ge_block_of_ge hN hq1)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, invTerm_def, Nat.sub_add_cancel hq1]
      push_cast; have : (2 : ℝ) ^ N ≠ 0 := by positivity
      field_simp
  refine (Finset.sum_le_sum hq_bound).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  by_cases hQ : Q ≤ 1
  · rw [Finset.Ico_eq_empty_of_le hQ, Finset.sum_empty]; exact tsum_nonneg invTerm_nonneg
  · have hsub : Finset.Ico 1 Q = (Finset.range (Q - 1)).map ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext q; simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨q - 1, by omega, by omega⟩, fun ⟨k, hk, he⟩ ↦ by omega⟩
    rw [hsub, Finset.sum_map]; simp only [Function.Embedding.coeFn_mk, Nat.succ_sub_one]
    exact summable_inv_mul_log_sq.sum_le_tsum _ fun n _ ↦ invTerm_nonneg n

/-- Block Cauchy--Schwarz estimate for sums weighted by `((N + 1) ^ k * a q) / logWeight`. -/
theorem sum_block_cs_bound {N Q k : ℕ} (hN : 1 ≤ N) (hk : k ≤ 2) {a u : ℕ → ℝ}
    (ha_nn : ∀ q, 0 ≤ a q) (ha_sq : ∑ q ∈ Finset.Ico 1 Q, a q ^ 2 ≤ 16)
    (hu_le : ∀ q ∈ Finset.Ico 1 Q, ∀ r ∈ Finset.range (2 ^ N),
      u (q * 2 ^ N + r) ≤ ((N + 1 : ℕ) : ℝ) ^ k * a q) :
    ∑ q ∈ Finset.Ico 1 Q, ∑ r ∈ Finset.range (2 ^ N),
        u (q * 2 ^ N + r) / logWeight (q * 2 ^ N + r) ≤
      (4 * (2 : ℝ) ^ k / Real.log 2 ^ 2) * Real.sqrt (∑' q : ℕ, 1 / (q : ℝ) ^ 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hq_term : ∀ q ∈ Finset.Ico 1 Q,
      ∑ r ∈ Finset.range (2 ^ N), u (q * 2 ^ N + r) / logWeight (q * 2 ^ N + r) ≤
        (((N + 1 : ℕ) : ℝ) ^ k / ((N : ℝ) * Real.log 2) ^ 2) * ((1 / (q : ℝ)) * a q) :=
    fun q hq ↦ by
      have hq1 : 1 ≤ q := (Finset.mem_Ico.1 hq).1
      refine (Finset.sum_le_sum fun r hr ↦ div_le_div₀ (mul_nonneg (by positivity) (ha_nn q))
        (hu_le q hq r hr) (by positivity) (logWeight_ge_radix_of_ge hN hq1)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast
      have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
      have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
      have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
      have hl_ne : Real.log 2 ≠ 0 := hlog2.ne'
      field_simp
  have hN_frac :
      ((N + 1 : ℕ) : ℝ) ^ k / ((N : ℝ) * Real.log 2) ^ 2 ≤ (2 : ℝ) ^ k / Real.log 2 ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; push_cast
    have hpow : ((N : ℝ) + 1) ^ k ≤ (2 : ℝ) ^ k * (N : ℝ) ^ 2 :=
      (pow_le_pow_left₀ (a := (N : ℝ) + 1) (b := 2 * (N : ℝ)) (by positivity)
        (by linarith) k).trans (by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN1 hk) (by positivity))
    calc ((N : ℝ) + 1) ^ k * Real.log 2 ^ 2
        ≤ ((2 : ℝ) ^ k * (N : ℝ) ^ 2) * Real.log 2 ^ 2 :=
          mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
      _ = (2 : ℝ) ^ k * ((N : ℝ) * Real.log 2) ^ 2 := by ring
  have hps : Summable (fun q : ℕ ↦ 1 / (q : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.2 (by norm_num)
  have hS_nn : 0 ≤ ∑' q : ℕ, 1 / (q : ℝ) ^ 2 := tsum_nonneg fun _ ↦ by positivity
  have h1 : ∑ q ∈ Finset.Ico 1 Q, (1 / (q : ℝ)) ^ 2 ≤ ∑' q : ℕ, 1 / (q : ℝ) ^ 2 :=
    (Finset.sum_congr rfl fun _ _ ↦ by ring).trans_le
      (hps.sum_le_tsum _ fun _ _ ↦ by positivity)
  have hcs_sq :=
    (Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico 1 Q) (fun q : ℕ ↦ 1 / (q : ℝ)) a).trans
      (mul_le_mul h1 ha_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hS_nn)
  have hcs := Real.sqrt_le_sqrt hcs_sq
  rw [Real.sqrt_sq (Finset.sum_nonneg fun q _ ↦ mul_nonneg (by positivity) (ha_nn q)),
    Real.sqrt_mul hS_nn, show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hcs
  calc ∑ q ∈ Finset.Ico 1 Q, ∑ r ∈ Finset.range (2 ^ N),
        u (q * 2 ^ N + r) / logWeight (q * 2 ^ N + r)
      ≤ (((N + 1 : ℕ) : ℝ) ^ k / ((N : ℝ) * Real.log 2) ^ 2) *
          ∑ q ∈ Finset.Ico 1 Q, (1 / (q : ℝ)) * a q :=
        (Finset.sum_le_sum hq_term).trans_eq (Finset.mul_sum _ _ _).symm
    _ ≤ ((2 : ℝ) ^ k / Real.log 2 ^ 2) * (Real.sqrt (∑' q : ℕ, 1 / (q : ℝ) ^ 2) * 4) :=
        mul_le_mul hN_frac hcs (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (ha_nn _))
          (by positivity)
    _ = (4 * (2 : ℝ) ^ k / Real.log 2 ^ 2) * Real.sqrt (∑' q : ℕ, 1 / (q : ℝ) ^ 2) := by ring

/-! ### Section 2: `Defs`/`Vilenkin` bridges, Cauchy-Schwarz, swap, and 1D projections -/

/-- Real product Haar measure of `I_N ×ˢ I_N` equals `((2 ^ N : ℝ) ^ 2)⁻¹`. -/
theorem walshHaar2_real_Z_sq (N : ℕ) :
    walshHaar2.real (dyadicOriginInterval N ×ˢ dyadicOriginInterval N) = ((2 ^ N : ℝ) ^ 2)⁻¹ := by
  rw [dyadicOriginInterval_def, ← Vilenkin.squareCylinder_zero_eq, walshHaar2_def,
    Vilenkin.haarProd_real_squareCylinder walshBase_ge_two N 0, walshBase_radix]; push_cast; rfl

/-- Measurability of `partialSum2D M N f`. -/
theorem measurable_partialSum2D (M N : ℕ) (f : WalshGroup × WalshGroup → ℂ) :
    Measurable (partialSum2D M N f) := by
  rw [show partialSum2D M N f = Vilenkin.partialSum2D walshBase walshBase_ge_two M N f from
    funext (partialSum2D_def M N f)]
  exact Vilenkin.measurable_partialSum2D walshBase walshBase_ge_two M N f

/-- Integrability of `partialSum2D M N f` with respect to `walshHaar2`. -/
theorem integrable_partialSum2D (M N : ℕ) (f : WalshGroup × WalshGroup → ℂ) :
    Integrable (partialSum2D M N f) walshHaar2 := by
  rw [show partialSum2D M N f = Vilenkin.partialSum2D walshBase walshBase_ge_two M N f from
    funext (partialSum2D_def M N f), walshHaar2_def]
  exact Vilenkin.integrable_partialSum2D walshBase walshBase_ge_two M N f

/-- Every partial sum `partialSum2D M N f` lies in `L²(walshHaar2)`. -/
theorem memLp_partialSum2D (M N : ℕ) (f : WalshGroup × WalshGroup → ℂ) :
    MemLp (partialSum2D M N f) 2 walshHaar2 := by
  refine MemLp.of_bound (measurable_partialSum2D M N f).aestronglyMeasurable
    (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range N, ‖walshCoeff2D f i j‖)
    (Eventually.of_forall fun p ↦ ?_)
  rw [partialSum2D_eq_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j _ ↦ by
      rw [norm_mul, norm_mul, norm_walsh, norm_walsh, mul_one, mul_one]))

/-- `L²` contraction for rectangular partial sums `partialSum2D M N f`. -/
theorem integral_norm_partialSum2D_sq_le (M N : ℕ) {f : WalshGroup × WalshGroup → ℂ}
    (hf : MemLp f 2 walshHaar2) :
    ∫ p, ‖partialSum2D M N f p‖ ^ 2 ∂walshHaar2 ≤ ∫ p, ‖f p‖ ^ 2 ∂walshHaar2 := by
  simp_rw [partialSum2D_def, walshHaar2_def]
  exact Vilenkin.integral_norm_partialSum2D_sq_le walshBase_ge_two M N
    (by rw [← walshHaar2_def]; exact hf)

/-- Every function in `MemHardy2D 1` is `walshHaar2`-integrable. -/
theorem memHardy2D_integrable {f : WalshGroup × WalshGroup → ℂ} (hf : MemHardy2D 1 f) :
    Integrable f walshHaar2 := by
  rw [walshHaar2_def]
  exact Vilenkin.MemHardy2D.integrable (by rw [← memHardy2D_def]; exact hf)

/-- The `L¹(G²)` norm of `f ∈ MemHardy2D 1` is bounded by `hardyNorm2D 1 f`. -/
theorem integral_norm_le_hardyNorm2D_one {f : WalshGroup × WalshGroup → ℂ} (hf : MemHardy2D 1 f) :
    ∫ p, ‖f p‖ ∂walshHaar2 ≤ hardyNorm2D 1 f := by
  rw [walshHaar2_def, hardyNorm2D_def]
  exact Vilenkin.integral_norm_le_hardyNorm2D_one walshBase_ge_two
    (by rw [← memHardy2D_def]; exact hf)

/-- Scalar homogeneity of `partialSum2D M N`. -/
theorem partialSum2D_smul (M N : ℕ) (c : ℂ) (f : WalshGroup × WalshGroup → ℂ)
    (p : WalshGroup × WalshGroup) :
    partialSum2D M N (c • f) p = c * partialSum2D M N f p := by
  rw [partialSum2D_def, Vilenkin.partialSum2D_smul, partialSum2D_def]

/-- Pointwise bound `‖S_{M, N} f(p)‖ ≤ M * N * ‖f‖_1`. -/
theorem norm_partialSum2D_le_of_integral_norm_le (M N : ℕ)
    {f : WalshGroup × WalshGroup → ℂ} (p : WalshGroup × WalshGroup) :
    ‖partialSum2D M N f p‖ ≤ (M : ℝ) * (N : ℝ) * ∫ q, ‖f q‖ ∂walshHaar2 := by
  rw [partialSum2D_eq_sum]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i ∈ Finset.range M,
        ‖∑ j ∈ Finset.range N, walshCoeff2D f i j * (walsh i p.1 * walsh j p.2)‖
      ≤ ∑ _i ∈ Finset.range M, ∑ _j ∈ Finset.range N, ∫ q, ‖f q‖ ∂walshHaar2 :=
        Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
          rw [norm_mul, norm_mul, norm_walsh, norm_walsh, mul_one, mul_one,
            walshCoeff2D_def, walshHaar2_def]
          exact Vilenkin.norm_fourierCoeff2D_le walshBase walshBase_ge_two f i j)
    _ = (M : ℝ) * (N : ℝ) * ∫ q, ‖f q‖ ∂walshHaar2 := by simp [mul_assoc]

/-- Set-integral Cauchy--Schwarz bound `∫_S ‖f‖ ≤ √(μ(S)) * √(∫ ‖f‖²)`. -/
theorem setIntegral_norm_le_sqrt_measure_mul_sqrt_integral_sq {α : Type*}
    [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {S : Set α}
    (hS : MeasurableSet S) {f : α → ℂ} (hf : MemLp f 2 μ) :
    ∫ x in S, ‖f x‖ ∂μ ≤ Real.sqrt (μ.real S) * Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  let A : ℝ := μ.real S; let B : ℝ := ∫ x in S, ‖f x‖ ^ 2 ∂μ; let C : ℝ := ∫ x in S, ‖f x‖ ∂μ
  have hA_nn : 0 ≤ A := measureReal_nonneg
  have hC_nn : 0 ≤ C := setIntegral_nonneg hS fun _ _ ↦ norm_nonneg _
  have hf1 : Integrable (fun x ↦ ‖f x‖) μ := (hf.integrable one_le_two).norm
  have hf2 : Integrable (fun x ↦ ‖f x‖ ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using hf.norm.integrable_sq
  have hB_le : B ≤ ∫ x, ‖f x‖ ^ 2 ∂μ :=
    setIntegral_le_integral hf2 (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hsq_le : C ^ 2 ≤ A * B := by
    by_cases hA0 : A = 0
    · have hμS : μ S = 0 := (measureReal_eq_zero_iff (μ := μ) (s := S)).1 hA0
      simp [show C = 0 by simp [C, hμS], hA0]
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      let t : ℝ := C / A
      have hnonneg : 0 ≤ ∫ x in S, (t - ‖f x‖) ^ 2 ∂μ :=
        setIntegral_nonneg hS fun _ _ ↦ sq_nonneg _
      have hint_sub : IntegrableOn (fun x ↦ t ^ 2 - 2 * t * ‖f x‖) S μ :=
        (integrableOn_const (C := t ^ 2) (hs := measure_ne_top μ S)).sub
          (hf1.integrableOn.const_mul (2 * t))
      have hexp : ∫ x in S, (t - ‖f x‖) ^ 2 ∂μ = A * t ^ 2 - 2 * C * t + B := by
        rw [show (fun x ↦ (t - ‖f x‖) ^ 2) = fun x ↦ (t ^ 2 - 2 * t * ‖f x‖) + ‖f x‖ ^ 2 from
            funext fun x ↦ by ring,
          integral_add hint_sub hf2.integrableOn,
          integral_sub (integrableOn_const (C := t ^ 2) (hs := measure_ne_top μ S))
            (hf1.integrableOn.const_mul (2 * t)),
          setIntegral_const, smul_eq_mul, integral_const_mul]
        dsimp only [A, B, C]; ring
      rw [hexp, show A * t ^ 2 - 2 * C * t + B = B - C ^ 2 / A by
        dsimp only [t]; field_simp; ring] at hnonneg
      exact ((div_le_iff₀ hA_pos).1 (sub_nonneg.1 hnonneg)).trans_eq (mul_comm B A)
  have hsqrt := Real.sqrt_le_sqrt (hsq_le.trans (mul_le_mul_of_nonneg_left hB_le hA_nn))
  rwa [Real.sqrt_sq hC_nn, Real.sqrt_mul hA_nn] at hsqrt

/-- Four-region decomposition of an integrable function on `WalshGroup × WalshGroup` along `Z`. -/
theorem integral_split_four (Z : Set WalshGroup) (hZ : MeasurableSet Z)
    {φ : WalshGroup × WalshGroup → ℝ} (hφ : Integrable φ walshHaar2) :
    ∫ p, φ p ∂walshHaar2 =
      (∫ p in Z ×ˢ Z, φ p ∂walshHaar2) + (∫ p in Zᶜ ×ˢ Z, φ p ∂walshHaar2) +
        (∫ p in Z ×ˢ Zᶜ, φ p ∂walshHaar2) + (∫ p in Zᶜ ×ˢ Zᶜ, φ p ∂walshHaar2) := by
  have h1 : ∫ p, φ p ∂walshHaar2 =
      (∫ p in Z ×ˢ Set.univ, φ p ∂walshHaar2) + (∫ p in Zᶜ ×ˢ Set.univ, φ p ∂walshHaar2) := by
    rw [← show (Z ×ˢ (Set.univ : Set WalshGroup))ᶜ = Zᶜ ×ˢ (Set.univ : Set WalshGroup) by
      ext p; simp]
    exact (integral_add_compl (hZ.prod MeasurableSet.univ) hφ).symm
  have hs1 : ∫ p in Z ×ˢ Set.univ, φ p ∂walshHaar2 =
      (∫ p in Z ×ˢ Z, φ p ∂walshHaar2) + (∫ p in Z ×ˢ Zᶜ, φ p ∂walshHaar2) := by
    rw [show Z ×ˢ (Set.univ : Set WalshGroup) = (Z ×ˢ Z) ∪ (Z ×ˢ Zᶜ) by
      ext p; simp only [Set.mem_prod, Set.mem_univ, and_true, Set.mem_union, Set.mem_compl_iff]
      tauto]
    exact setIntegral_union (Set.disjoint_left.2 fun _ h1 h2 ↦ h2.2 h1.2)
      (hZ.prod hZ.compl) hφ.integrableOn hφ.integrableOn
  have hs2 : ∫ p in Zᶜ ×ˢ Set.univ, φ p ∂walshHaar2 =
      (∫ p in Zᶜ ×ˢ Z, φ p ∂walshHaar2) + (∫ p in Zᶜ ×ˢ Zᶜ, φ p ∂walshHaar2) := by
    rw [show Zᶜ ×ˢ (Set.univ : Set WalshGroup) = (Zᶜ ×ˢ Z) ∪ (Zᶜ ×ˢ Zᶜ) by
      ext p; simp only [Set.mem_prod, Set.mem_univ, and_true, Set.mem_union, Set.mem_compl_iff]
      tauto]
    exact setIntegral_union (Set.disjoint_left.2 fun _ h1 h2 ↦ h2.2 h1.2)
      (hZ.compl.prod hZ.compl) hφ.integrableOn hφ.integrableOn
  rw [h1, hs1, hs2]; ring

private lemma walshCoeff2D_swap (b : WalshGroup × WalshGroup → ℂ) (j i : ℕ) :
    walshCoeff2D (fun p ↦ b (p.2, p.1)) j i = walshCoeff2D b i j := by
  rw [walshCoeff2D_eq_integral, walshCoeff2D_eq_integral, walshHaar2_eq_prod]
  have hmp : MeasurePreserving (MeasurableEquiv.prodComm :
      WalshGroup × WalshGroup ≃ᵐ WalshGroup × WalshGroup)
      (walshHaar.prod walshHaar) (walshHaar.prod walshHaar) := Measure.measurePreserving_swap
  rw [← hmp.integral_comp' (g := fun p : WalshGroup × WalshGroup ↦
    b p * (walsh i p.1 * walsh j p.2))]
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  change b (p.2, p.1) * (walsh j p.1 * walsh i p.2) = b (p.2, p.1) * (walsh i p.2 * walsh j p.1)
  ring

/-- Symmetry of the `L¹` norm of `partialSum2D m m b` between `Z ×ˢ Zᶜ` and `Zᶜ ×ˢ Z`. -/
theorem integral_norm_partialSum2D_swap {Z : Set WalshGroup} (hZ : MeasurableSet Z)
    (m : ℕ) (b : WalshGroup × WalshGroup → ℂ) :
    ∫ p in Z ×ˢ Zᶜ, ‖partialSum2D m m b p‖ ∂walshHaar2 =
      ∫ p in Zᶜ ×ˢ Z, ‖partialSum2D m m (fun q ↦ b (q.2, q.1)) p‖ ∂walshHaar2 := by
  rw [walshHaar2_eq_prod]
  have hmp : MeasurePreserving (MeasurableEquiv.prodComm :
      WalshGroup × WalshGroup ≃ᵐ WalshGroup × WalshGroup)
      (walshHaar.prod walshHaar) (walshHaar.prod walshHaar) := Measure.measurePreserving_swap
  have hpre : (MeasurableEquiv.prodComm :
      WalshGroup × WalshGroup → WalshGroup × WalshGroup) ⁻¹' (Zᶜ ×ˢ Z) = Z ×ˢ Zᶜ := by
    ext p; change (p.2 ∉ Z ∧ p.1 ∈ Z) ↔ (p.1 ∈ Z ∧ p.2 ∉ Z); tauto
  rw [← hpre, ← hmp.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding
    (fun p ↦ ‖partialSum2D m m (fun q ↦ b (q.2, q.1)) p‖)]
  refine setIntegral_congr_fun (hpre ▸ hZ.prod hZ.compl) fun p _ ↦ congrArg norm ?_
  change partialSum2D m m b p = partialSum2D m m (fun q ↦ b (q.2, q.1)) (p.2, p.1)
  rw [partialSum2D_eq_sum, partialSum2D_eq_sum, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [walshCoeff2D_swap]; dsimp only; ring

/-- Every 1D Walsh partial sum lies in `L²(walshHaar)`. -/
theorem memLp_partialSum1D (N : ℕ) (f : WalshGroup → ℂ) :
    MemLp (Vilenkin.partialSum walshBase walshBase_ge_two N f) 2 walshHaar := by
  refine MemLp.of_bound ?_
    (∑ k ∈ Finset.range N, ‖Vilenkin.fourierCoeff walshBase walshBase_ge_two f k‖)
    (Eventually.of_forall fun x ↦ ?_)
  · rw [walshHaar_def]
    exact (Vilenkin.measurable_partialSum walshBase walshBase_ge_two N f).aestronglyMeasurable
  · rw [Vilenkin.partialSum_def]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
      rw [norm_mul, Vilenkin.norm_vilenkinFun, mul_one])

/-- `L²(walshHaar)` membership for Walsh fiber projections of bounded measurable 2D functions. -/
theorem fiberProj_memLp {B : ℝ} {b : WalshGroup × WalshGroup → ℂ} (hb_meas : Measurable b)
    (hb_bdd : ∀ p, ‖b p‖ ≤ B) (k : ℕ) :
    MemLp (fun t ↦ ∫ s, b (s, t) * star (walsh k s) ∂walshHaar) 2 walshHaar := by
  have hw : Measurable fun s ↦ star (walsh k s) := (continuous_star (R := ℂ)).measurable.comp
    (by rw [funext (walsh_def k)]; exact Vilenkin.measurable_vilenkinFun walshBase k)
  have hmeas : StronglyMeasurable (fun t ↦ ∫ s, b (s, t) * star (walsh k s) ∂walshHaar) := by
    rw [walshHaar_def]
    exact StronglyMeasurable.integral_prod_left
      (hb_meas.mul (hw.comp measurable_fst)).stronglyMeasurable
  refine MemLp.of_bound hmeas.aestronglyMeasurable (max B 0) (Eventually.of_forall fun t ↦ ?_)
  have hint_s : Integrable (fun s ↦ ‖b (s, t) * star (walsh k s)‖) walshHaar :=
    Integrable.of_bound
      ((hb_meas.comp (measurable_id.prodMk measurable_const)).mul hw).norm.aestronglyMeasurable
      (max B 0) (Eventually.of_forall fun s ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_star, norm_walsh, mul_one]
        exact (hb_bdd (s, t)).trans (le_max_left B 0))
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono hint_s (integrable_const (max B 0)) fun s ↦ ?_).trans_eq (by simp))
  rw [norm_mul, norm_star, norm_walsh, mul_one]; exact (hb_bdd (s, t)).trans (le_max_left B 0)

/-- Upper bound `∫_{Zᶜ} ‖D_r(x)‖ dμ(x) ≤ N + 1` whenever `r < 2^N`. -/
theorem integral_Zcompl_norm_walshDirichlet_le (Z : Set WalshGroup) {N r : ℕ}
    (hr : r < 2 ^ N) :
    ∫ x in Zᶜ, ‖walshDirichlet r x‖ ∂walshHaar ≤ ((N + 1 : ℕ) : ℝ) := by
  have hD_int : Integrable (fun x ↦ ‖walshDirichlet r x‖) walshHaar := by
    rw [walshHaar_def]
    exact (Vilenkin.integrable_dirichletKernel walshBase walshBase_ge_two r).norm.congr
      (Eventually.of_forall fun x ↦ by dsimp only; rw [walshDirichlet_def])
  calc ∫ x in Zᶜ, ‖walshDirichlet r x‖ ∂walshHaar
      ≤ ∫ x, ‖walshDirichlet r x‖ ∂walshHaar :=
        setIntegral_le_integral hD_int (Eventually.of_forall fun _ ↦ norm_nonneg _)
    _ = lebesgueConst r := (lebesgueConst_eq_integral r).symm
    _ ≤ (binaryVariation r : ℝ) := (lebesgueConst_two_sided r).2
    _ ≤ ((N + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by
          rw [binaryVariation_def]; exact Vilenkin.binaryVariation_le_of_lt_two_pow hr)

/-- Every rectangular partial sum `S_{M, N}` with `M, N ≥ 1` fixes the constant function `1`. -/
theorem partialSum2D_const_one {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (p : WalshGroup × WalshGroup) :
    partialSum2D M N (fun _ ↦ (1 : ℂ)) p = 1 := by
  have hfc : ∀ i j : ℕ,
      walshCoeff2D (fun _ ↦ (1 : ℂ)) i j = if i = 0 ∧ j = 0 then 1 else 0 := fun i j ↦ by
    have h1 : (fun _ : WalshGroup × WalshGroup ↦ (1 : ℂ)) =
        fun q ↦ Vilenkin.vilenkinFun walshBase 0 q.1 * Vilenkin.vilenkinFun walshBase 0 q.2 := by
      ext q; simp [Vilenkin.vilenkinFun_zero]
    rw [walshCoeff2D_def, h1, Vilenkin.fourierCoeff2D_prod_vilenkinFun]
  rw [partialSum2D_eq_sum]
  rw [Finset.sum_eq_single 0 (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by
    simp [hfc i j, hi]) (fun hnot ↦ absurd (Finset.mem_range.2 hM) hnot)]
  rw [Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [hfc 0 j, hj])
    (fun hnot ↦ absurd (Finset.mem_range.2 hN) hnot)]
  simp [hfc 0 0]

end Papers.arxiv_1410_7634
