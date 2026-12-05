module

/- Source paper provenance (adapted work):
Adapted (AI-generated Lean 4 formalization) from: George Tephnadze, "On the maximal operators of
Riesz logarithmic means of Vilenkin-Fourier series", arXiv:1410.7975 (v1),
https://arxiv.org/abs/1410.7975. Dedicated to the public domain under the Creative Commons Public
Domain Dedication (CC-PDDC, https://creativecommons.org/licenses/publicdomain/), provided without
warranties. Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_1410_7975.Boundedness

import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Divergence Sharpness and Main Results for Maximal Riesz Logarithmic Operators

Sharpness and divergence theorems for weighted maximal Riesz logarithmic operators on Vilenkin
martingale Hardy spaces, Walsh–Paley counterexample to purely mean-zero atomic decomposition of the
constant martingale $1$, and a joint mixed-radix benchmark instantiating all boundedness and
unboundedness regimes simultaneously for `arXiv:1410.7975v1`.

## Main declarations

* `Papers.«arxiv-1410.7975».walshPaley_const_one_not_sum_meanZeroAtom_partialSum`:
  counterexample on the Walsh–Paley group showing that $1 \in H_p(G_m)$ admits no pointwise series
  $\sum_k \mu_k S_{M_n} a_k$ of purely mean-zero $p$-atoms.
* `Papers.«arxiv-1410.7975».exists_gt_eLpNorm_vilenkinPhiRieszLogMax_half`,
  `Papers.«arxiv-1410.7975».not_exists_eLpNorm_vilenkinPhiRieszLogMax_half_le`:
  divergence of $T_\varphi f = \sup_{n \ge 1} |R_n f| / \varphi(n)$ from $H_{1/2}(G_m)$ to
  $L_{1/2}(G_m)$ whenever $\limsup_{n \to \infty} \log(n + 1) / \varphi(n) = +\infty$.
* `Papers.«arxiv-1410.7975».exists_gt_mul_vilenkinMeasure_vilenkinPhiRieszLogMax_gt`,
  `Papers.«arxiv-1410.7975».exists_gt_eLorentzNorm_vilenkinPhiRieszLogMax`,
  `Papers.«arxiv-1410.7975».not_exists_eLorentzNorm_vilenkinPhiRieszLogMax_le`:
  weak-type divergence of $T_\varphi$ from $H_p(G_m)$ to $L_{p, \infty}(G_m)$ ($0 < p < 1 / 2$)
  whenever $\limsup_{n \to \infty} (n + 1)^{1/p - 2} / (\log(n + 1) \varphi(n)) = +\infty$.
* `Papers.«arxiv-1410.7975».mixedRadix_rieszLogMax_joint_nonvacuity`:
  joint witness on $m = (2, 3, 2, 3, \dots)$ at $p = 1 / 4$, $\varphi \equiv 1$, and
  $f_0^{(r)} = E_r(\psi_1)$ simultaneously instantiating all boundedness and sharpness theorems.

## Source correspondence

* `arXiv:1410.7975v1`, Section 4, Lemma 1 (Equation (7), lines 441–460): Section 1.
* `arXiv:1410.7975v1`, Section 3, Theorem 2(b) (Equation (5), lines 399–415) & Section 5
  (Equations (16)–(22), lines 635–752): Section 3.
* `arXiv:1410.7975v1`, Section 3, Theorem 3(b) (Equation (6), lines 422–437) & Section 5
  (lines 819–856): Section 4.

## Formalization Notes

* Section 4, Lemma 1 (Equation (7)): since $S_{M_0} a_k = \int_{G_m} a_k \, d\mu = 0$ for every
  mean-zero $p$-atom, no series $\sum_k \mu_k S_{M_n} a_k$ of mean-zero $p$-atoms represents
  $f \equiv 1 \in H_p(G_m)$ (`walshPaley_const_one_not_sum_meanZeroAtom_partialSum`).
* Section 5, Proofs of Theorems 2(b) and 3(b) (lines 635–643 and 819–828): selecting an integer via
  $M_{2 n_k} \le \lambda_k < M_{2 n_k + 1}$ misses $\limsup$ witnesses in odd shells
  $[M_{2 j + 1}, M_{2 j + 2})$. Selecting the unique $N$ with $M_N \le \lambda < M_{N + 1}$ and
  $n_0 = \lfloor (N - 1) / 2 \rfloor$ (resp. $M_N + 1 \le \lambda \le M_{N + 1}$) handles both
  parities via monotonicity of $\varphi$ without modifying either theorem statement.
-/

@[expose] public section

namespace Papers.arxiv_1410_7975

open VilenkinHarmonic MeasureTheory Measure Set Finset Filter
open scoped BigOperators ENNReal NNReal Topology Function

/-! ### 1. Counterexample for Mean-Zero Partial-Sum Series on the Walsh–Paley Group -/

/-- Counterexample witness on the Walsh–Paley group `m₂ = fun _ ↦ 2` (`2 ≤ m₂ k ≤ 2`): for every
`p : ℝ`, the real-valued constant martingale `fun _ _ ↦ (1 : ℂ)` belongs to
`MemVilenkinHardy m₂ p`, yet admits no pointwise representation
`1 = ∑' k, μseq k * S_{M_n}(a k)(x)` using mean-zero `p`-atoms (`IsMeanZeroVilenkinAtom`), whether
with complex or real scalar weights. -/
theorem walshPaley_const_one_not_sum_meanZeroAtom_partialSum (p : ℝ) :
    let m₂ := fun _ : ℕ ↦ 2
    MemVilenkinHardy m₂ p (fun _ _ ↦ 1) ∧
    (∀ n x, ((fun (_ : ℕ) (_ : VilenkinGroup m₂) ↦ (1 : ℂ)) n x).im = 0) ∧
    (¬ ∃ (a : ℕ → VilenkinGroup m₂ → ℂ) (μseq : ℕ → ℂ),
      (∀ k, IsMeanZeroVilenkinAtom m₂ p (a k)) ∧
      ∀ n x, (1 : ℂ) = ∑' k, μseq k * vilenkinPartialSum m₂ (vilenkinModulus m₂ n) (a k) x) ∧
    (¬ ∃ (a : ℕ → VilenkinGroup m₂ → ℂ) (μseq : ℕ → ℝ),
      (∀ k, IsMeanZeroVilenkinAtom m₂ p (a k)) ∧
      ∀ n x, (1 : ℂ) =
        ∑' k, (μseq k : ℂ) * vilenkinPartialSum m₂ (vilenkinModulus m₂ n) (a k) x) := by
  intro m₂
  have hno_complex : ¬ ∃ (a : ℕ → VilenkinGroup m₂ → ℂ) (μseq : ℕ → ℂ),
      (∀ k, IsMeanZeroVilenkinAtom m₂ p (a k)) ∧
      ∀ n x, (1 : ℂ) = ∑' k, μseq k * vilenkinPartialSum m₂ (vilenkinModulus m₂ n) (a k) x := by
    rintro ⟨a, μseq, ha, hrep⟩
    have h0 := hrep 0 0
    have hterm : ∀ k, μseq k * vilenkinPartialSum m₂ (vilenkinModulus m₂ 0) (a k) 0 = 0 :=
      fun k ↦ by
        rw [vilenkinPartialSum_vilenkinModulus_eq_vilenkinIntervalAvg 0 (ha k).integrable 0,
          vilenkinIntervalAvg_zero, (ha k).integral_eq_zero, mul_zero]
    simp_rw [hterm, tsum_zero] at h0; exact one_ne_zero h0
  refine ⟨memVilenkinHardy_const m₂ p 1, fun _ _ ↦ Complex.one_im, hno_complex, ?_⟩
  rintro ⟨a, μseq, ha, hrep⟩; exact hno_complex ⟨a, fun k ↦ (μseq k : ℂ), ha, hrep⟩

/-! ### 2. Dirichlet-Difference Test Martingales and `EReal` `limsup` Helpers -/

private lemma exists_ge_of_ereal_limsup_eq_top {u : ℕ → ℝ}
    (h : Filter.limsup (fun n : ℕ ↦ (u n : EReal)) atTop = ⊤) (L : ℝ) (N₀ : ℕ) :
    ∃ n ≥ N₀, L < u n := by
  have hlt : (L : EReal) < Filter.limsup (fun n : ℕ ↦ (u n : EReal)) atTop :=
    h ▸ EReal.coe_lt_top L
  obtain ⟨n, hn, hLn⟩ := Filter.frequently_atTop.mp
    (Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) hlt) N₀
  exact ⟨n, hn, EReal.coe_lt_coe_iff.mp hLn⟩

private lemma ereal_limsup_eq_top_of_forall_exists_ge {u : ℕ → ℝ}
    (h : ∀ (K : ℝ) (N₀ : ℕ), ∃ n ≥ N₀, K ≤ u n) :
    Filter.limsup (fun n : ℕ ↦ (u n : EReal)) atTop = ⊤ := by
  have hle : ∀ K : ℝ, (K : EReal) ≤ Filter.limsup (fun n : ℕ ↦ (u n : EReal)) atTop := fun K ↦
    Filter.le_limsup_of_frequently_le (Filter.frequently_atTop.mpr fun N₀ ↦
      let ⟨n, hn, hKn⟩ := h K N₀; ⟨n, hn, EReal.coe_le_coe_iff.mpr hKn⟩)
  generalize Filter.limsup (fun n : ℕ ↦ (u n : EReal)) atTop = L at hle
  induction L using EReal.rec with
  | bot => exact absurd (hle 0) (by simp)
  | coe r => have := EReal.coe_le_coe_iff.mp (hle (r + 1)); linarith
  | top => rfl

private lemma vilenkinModulus_le_pow_bound {m : ℕ → ℕ} {B : ℕ} (hB : ∀ j, m j ≤ B) (k : ℕ) :
    vilenkinModulus m k ≤ B ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', vilenkinModulus_succ]; exact Nat.mul_le_mul (hB k) ih
private lemma harmonic_real_pos_of_ge_one {n : ℕ} (hn : 1 ≤ n) : (0 : ℝ) < (harmonic n : ℝ) := by
  have h1 : (1 : ℚ) ≤ harmonic n := by
    rw [harmonic_eq_sum_Icc]; exact le_trans (by simp)
      (Finset.single_le_sum (fun _ _ ↦ by positivity) (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩))
  exact zero_lt_one.trans_le (by exact_mod_cast h1)

private lemma harmonic_real_nonneg' (n : ℕ) : (0 : ℝ) ≤ (harmonic n : ℝ) := by
  rw [harmonic_eq_sum_Icc]; push_cast; exact Finset.sum_nonneg fun _ _ ↦ by positivity

private noncomputable def dirichletDiff (m : ℕ → ℕ) (A : ℕ) :
    VilenkinGroup m → ℂ :=
  fun x ↦ vilenkinDirichletKernel m (vilenkinModulus m (A + 1)) x -
    vilenkinDirichletKernel m (vilenkinModulus m A) x

private noncomputable def dirichletDiffMartingale (m : ℕ → ℕ) (A : ℕ) :
    ℕ → VilenkinGroup m → ℂ :=
  fun r ↦ vilenkinIntervalAvg m r (dirichletDiff m A)

private lemma dirichletDiffMartingale_apply (m : ℕ → ℕ) (A r : ℕ)
    (x : VilenkinGroup m) :
    dirichletDiffMartingale m A r x = vilenkinIntervalAvg m r (dirichletDiff m A) x := rfl

private lemma measurable_dirichletDiff (m : ℕ → ℕ) [∀ k, NeZero (m k)] (A : ℕ) :
    Measurable (dirichletDiff m A) :=
  (continuous_vilenkinDirichletKernel m _).measurable.sub
    (continuous_vilenkinDirichletKernel m _).measurable

private lemma dirichletDiff_eq_zero_of_notMem {m : ℕ → ℕ} [∀ k, NeZero (m k)] {A : ℕ}
    {x : VilenkinGroup m} (hx : x ∉ vilenkinZeroInterval m A) :
    dirichletDiff m A x = 0 := by
  have hx1 : x ∉ vilenkinZeroInterval m (A + 1) :=
    fun h ↦ hx (vilenkinZeroInterval_subset_of_le (Nat.le_succ A) h)
  rw [dirichletDiff, vilenkinDirichletKernel_vilenkinModulus,
    vilenkinDirichletKernel_vilenkinModulus, ite_eq_right hx1, ite_eq_right hx, sub_self]

private lemma norm_dirichletDiff_le {m : ℕ → ℕ} {B : ℕ} (hm : ∀ k, 2 ≤ m k) (hB : ∀ k, m k ≤ B)
    [∀ k, NeZero (m k)] (A : ℕ) (x : VilenkinGroup m) :
    ‖dirichletDiff m A x‖ ≤ (B : ℝ) * (vilenkinModulus m A : ℝ) := by
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by
    have : 2 ≤ B := (hm 0).trans (hB 0); exact_mod_cast (by omega : 1 ≤ B)
  have hM_le : vilenkinModulus m A ≤ vilenkinModulus m (A + 1) :=
    vilenkinModulus_mono m (Nat.le_succ A)
  have hM_succ : (vilenkinModulus m (A + 1) : ℝ) ≤ (B : ℝ) * (vilenkinModulus m A : ℝ) := by
    exact_mod_cast vilenkinModulus_succ_le hB A
  by_cases hx : x ∈ vilenkinZeroInterval m A
  · by_cases hx1 : x ∈ vilenkinZeroInterval m (A + 1)
    · simp only [dirichletDiff, vilenkinDirichletKernel_vilenkinModulus, hx, hx1, ↓reduceIte]
      rw [← Nat.cast_sub hM_le, Complex.norm_natCast]
      exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans hM_succ
    · simp only [dirichletDiff, vilenkinDirichletKernel_vilenkinModulus, hx, hx1, ↓reduceIte,
        zero_sub, norm_neg, Complex.norm_natCast]
      nlinarith [Nat.cast_nonneg (α := ℝ) (vilenkinModulus m A)]
  · rw [dirichletDiff_eq_zero_of_notMem hx, norm_zero]; positivity

private lemma integrable_dirichletDiff {m : ℕ → ℕ} {B : ℕ} (hm : ∀ k, 2 ≤ m k) (hB : ∀ k, m k ≤ B)
    [∀ k, NeZero (m k)] (A : ℕ) : Integrable (dirichletDiff m A) (vilenkinMeasure m) :=
  Integrable.of_bound (measurable_dirichletDiff m A).aestronglyMeasurable _
    (ae_of_all _ (norm_dirichletDiff_le hm hB A))

private lemma integral_vilenkinDirichletKernel_pos {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    [∀ k, NeZero (m k)] {K : ℕ} (hK : 1 ≤ K) :
    ∫ x, vilenkinDirichletKernel m K x ∂(vilenkinMeasure m) = 1 := by
  have hint : ∀ j : ℕ, Integrable (vilenkinChar m j) (vilenkinMeasure m) := fun j ↦
    Integrable.of_bound (measurable_vilenkinChar m j).aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ (norm_vilenkinChar m j x).le)
  have heq : vilenkinDirichletKernel m K = fun x ↦ ∑ j ∈ Finset.range K, vilenkinChar m j x := by
    ext x; exact vilenkinDirichletKernel_def m K x
  rw [heq, integral_finsetSum _ fun j _ ↦ hint j]
  simp_rw [integral_vilenkinChar hm]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr hK)]

private lemma setIntegral_dirichletDiff_zeroInterval {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    [∀ k, NeZero (m k)] (A : ℕ) :
    ∫ x in vilenkinZeroInterval m A, dirichletDiff m A x ∂(vilenkinMeasure m) = 0 := by
  have hintK : ∀ K : ℕ, Integrable (vilenkinDirichletKernel m K) (vilenkinMeasure m) := fun K ↦
    (continuous_vilenkinDirichletKernel m K).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ dirichletDiff_eq_zero_of_notMem hx]
  change ∫ x, (vilenkinDirichletKernel m (vilenkinModulus m (A + 1)) x -
      vilenkinDirichletKernel m (vilenkinModulus m A) x) ∂(vilenkinMeasure m) = 0
  rw [integral_sub (hintK _) (hintK _),
    integral_vilenkinDirichletKernel_pos hm (vilenkinModulus_pos m (A + 1)),
    integral_vilenkinDirichletKernel_pos hm (vilenkinModulus_pos m A), sub_self]

private lemma dirichletDiffMartingale_hardy_props {m : ℕ → ℕ} {B : ℕ}
    (hm : ∀ k, 2 ≤ m k) (hB : ∀ k, m k ≤ B) [∀ k, NeZero (m k)] {p : ℝ} (hp₀ : 0 < p) (A : ℕ) :
    MemVilenkinHardy m p (dirichletDiffMartingale m A) ∧
    eVilenkinHardyNorm m p (dirichletDiffMartingale m A) ≠ 0 ∧
    eVilenkinHardyNorm m p (dirichletDiffMartingale m A) ≤
      ENNReal.ofReal ((B : ℝ) * (vilenkinModulus m A : ℝ) ^ (1 - 1 / p)) := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := by
    have : 2 ≤ B := (hm 0).trans (hB 0); exact_mod_cast (by omega : 0 < B)
  have hMA_pos : (0 : ℝ) < (vilenkinModulus m A : ℝ) := Nat.cast_pos.mpr (vilenkinModulus_pos m A)
  set s : ℝ := (B : ℝ) * (vilenkinModulus m A : ℝ) ^ (1 - 1 / p)
  have hs_pos : 0 < s := by dsimp only [s]; positivity
  let a : VilenkinGroup m → ℂ := ((s⁻¹ : ℝ) : ℂ) • dirichletDiff m A
  have ha_atom : IsMeanZeroVilenkinAtom m p a := by
    rw [isMeanZeroVilenkinAtom_iff]
    refine ⟨(measurable_dirichletDiff m A).const_smul _, A, 0, ?_, ?_, ?_⟩
    · intro x hx; rw [← vilenkinZeroInterval_def] at hx
      simp [a, dirichletDiff_eq_zero_of_notMem hx]
    · rw [← vilenkinZeroInterval_def]
      simp only [a, Pi.smul_apply, smul_eq_mul, integral_const_mul,
        setIntegral_dirichletDiff_zeroInterval hm A, mul_zero]
    · intro x
      simp only [a, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]
      refine (mul_le_mul_of_nonneg_left (norm_dirichletDiff_le hm hB A x)
        (inv_nonneg.mpr hs_pos.le)).trans_eq ?_
      have hs_mul : s * (vilenkinModulus m A : ℝ) ^ (1 / p) =
          (B : ℝ) * (vilenkinModulus m A : ℝ) := by
        dsimp only [s]; rw [mul_assoc, ← Real.rpow_add hMA_pos, sub_add_cancel, Real.rpow_one]
      rw [← hs_mul, inv_mul_cancel_left₀ hs_pos.ne']
  have hf_eq : dirichletDiffMartingale m A = (s : ℂ) • (fun r ↦ vilenkinIntervalAvg m r a) := by
    ext r x; rw [dirichletDiffMartingale_apply, Pi.smul_apply]
    have hfun_eq : dirichletDiff m A = (s : ℂ) • a := by
      ext y; simp only [a, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul,
        mul_inv_cancel₀ hs_pos.ne', Complex.ofReal_one, one_mul]
    rw [hfun_eq, vilenkinIntervalAvg_smul]
  have hmem : MemVilenkinHardy m p (dirichletDiffMartingale m A) := by
    rw [hf_eq]
    exact (memVilenkinHardy_vilenkinIntervalAvg_of_isMeanZeroVilenkinAtom m hp₀ ha_atom).smul _
  have hle : eVilenkinHardyNorm m p (dirichletDiffMartingale m A) ≤ ENNReal.ofReal s := by
    rw [hf_eq, eVilenkinHardyNorm_smul, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg hs_pos.le]
    exact (mul_le_mul_of_nonneg_left
      (eVilenkinHardyNorm_vilenkinIntervalAvg_le_one_of_isMeanZeroVilenkinAtom m hp₀ ha_atom)
      zero_le).trans_eq (mul_one _)
  have hne : eVilenkinHardyNorm m p (dirichletDiffMartingale m A) ≠ 0 := by
    have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp₀).ne'
    have hmax_meas : AEStronglyMeasurable
        (vilenkinMartingaleMax (dirichletDiffMartingale m A)) (vilenkinMeasure m) :=
      (measurable_vilenkinMartingaleMax_of_martingale hmem.1).aestronglyMeasurable
    have hpt : ∀ x ∈ vilenkinZeroInterval m (A + 1),
        (1 : ℝ≥0∞) ≤ vilenkinMartingaleMax (dirichletDiffMartingale m A) x := fun x hx ↦ by
      have hInt_eq : vilenkinInterval m (A + 1) x = vilenkinZeroInterval m (A + 1) := by
        rw [vilenkinZeroInterval_def] at hx ⊢; exact vilenkinInterval_eq_of_mem hx
      have hconst_on : EqOn (dirichletDiff m A)
          (fun _ ↦ ((vilenkinModulus m (A + 1) - vilenkinModulus m A : ℕ) : ℂ))
          (vilenkinZeroInterval m (A + 1)) := fun y hy ↦ by
        have hyA : y ∈ vilenkinZeroInterval m A :=
          vilenkinZeroInterval_subset_of_le (Nat.le_succ A) hy
        simp only [dirichletDiff, vilenkinDirichletKernel_vilenkinModulus, hy, hyA, ↓reduceIte]
        rw [Nat.cast_sub (vilenkinModulus_mono m (Nat.le_succ A))]
      have hval : dirichletDiffMartingale m A (A + 1) x =
          ((vilenkinModulus m (A + 1) - vilenkinModulus m A : ℕ) : ℂ) := by
        rw [dirichletDiffMartingale_apply, vilenkinIntervalAvg_def, hInt_eq,
          setIntegral_congr_fun (measurableSet_vilenkinZeroInterval m (A + 1)) hconst_on,
          setIntegral_const, vilenkinZeroInterval_def, measureReal_def,
          vilenkinMeasure_vilenkinInterval, ENNReal.toReal_inv, ENNReal.toReal_natCast,
          Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, ← mul_assoc,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (vilenkinModulus_pos m (A + 1)).ne'), one_mul]
      have hdiff_ge1 : 1 ≤ vilenkinModulus m (A + 1) - vilenkinModulus m A := by
        rw [vilenkinModulus_succ]
        have := Nat.mul_le_mul_right (vilenkinModulus m A) (hm A)
        have := vilenkinModulus_pos m A; omega
      refine le_trans ?_ (le_vilenkinMartingaleMax (dirichletDiffMartingale m A) (A + 1) x)
      rw [hval, ← ofReal_norm, Complex.norm_natCast]
      exact ENNReal.one_le_ofReal.mpr (by exact_mod_cast hdiff_ge1)
    have hpos_int : 0 < ∫⁻ x, vilenkinMartingaleMax (dirichletDiffMartingale m A) x ^ p
        ∂(vilenkinMeasure m) := by
      have h1 : ∫⁻ _ in vilenkinZeroInterval m (A + 1), (1 : ℝ≥0∞) ∂(vilenkinMeasure m) ≤
          ∫⁻ x in vilenkinZeroInterval m (A + 1),
            vilenkinMartingaleMax (dirichletDiffMartingale m A) x ^ p ∂(vilenkinMeasure m) :=
        setLIntegral_mono' (measurableSet_vilenkinZeroInterval m (A + 1)) fun x hx ↦ by
          simpa using ENNReal.rpow_le_rpow (hpt x hx) hp₀.le
      refine lt_of_lt_of_le ?_ (h1.trans (setLIntegral_le_lintegral _ _))
      rw [setLIntegral_const, one_mul, vilenkinZeroInterval_def, vilenkinMeasure_vilenkinInterval]
      exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
    rw [eVilenkinHardyNorm_def,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top hmax_meas,
      ENNReal.toReal_ofReal hp₀.le]
    simp_rw [eNorm_eq_self]
    exact (ENNReal.rpow_pos hpos_int
      (ne_top_of_lt (by
        have hlt := hmem.2
        rw [eVilenkinHardyNorm_def,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top hmax_meas,
          ENNReal.toReal_ofReal hp₀.le] at hlt
        simp_rw [eNorm_eq_self] at hlt
        exact (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hp₀)).mp hlt))).ne'
  exact ⟨hmem, hne, hle⟩

private lemma vilenkinPartialSum_vilenkinDirichletKernel {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j)
    [∀ j, NeZero (m j)] (K k : ℕ) (x : VilenkinGroup m) :
    vilenkinPartialSum m k (vilenkinDirichletKernel m K) x =
      vilenkinDirichletKernel m (min k K) x := by
  have hcoeff : ∀ i : ℕ,
      vilenkinFourierCoeff m (vilenkinDirichletKernel m K) i = if i < K then 1 else 0 := fun i ↦ by
    have hint : ∀ j : ℕ, Integrable (fun t ↦ vilenkinChar m j t * star (vilenkinChar m i t))
        (vilenkinMeasure m) := fun j ↦
      Integrable.of_bound
        ((measurable_vilenkinChar m j).mul
          (continuous_vilenkinChar m i).star.measurable).aestronglyMeasurable
        1 (ae_of_all _ fun t ↦ by
          rw [norm_mul, norm_star, norm_vilenkinChar, norm_vilenkinChar, mul_one])
    rw [vilenkinFourierCoeff_def]
    have hfun : (fun t ↦ vilenkinDirichletKernel m K t * star (vilenkinChar m i t)) =
        fun t ↦ ∑ j ∈ Finset.range K, vilenkinChar m j t * star (vilenkinChar m i t) := by
      ext t; rw [vilenkinDirichletKernel_def, Finset.sum_mul]
    rw [hfun, integral_finsetSum _ fun j _ ↦ hint j]
    simp_rw [integral_vilenkinChar_mul_star hm]
    rw [Finset.sum_ite_eq']; simp only [Finset.mem_range]
  rw [vilenkinPartialSum_def, vilenkinDirichletKernel_def]; simp_rw [hcoeff]
  calc ∑ i ∈ Finset.range k, (if i < K then (1 : ℂ) else 0) * vilenkinChar m i x
      = ∑ i ∈ Finset.range (min k K), (if i < K then (1 : ℂ) else 0) * vilenkinChar m i x :=
        (Finset.sum_subset (Finset.range_mono (min_le_left k K)) fun i hi hni ↦ by
          have hik : i < k := Finset.mem_range.mp hi
          have hnot : ¬ (i < K) := fun h ↦ hni (Finset.mem_range.mpr (lt_min hik h))
          simp [hnot]).symm
    _ = ∑ i ∈ Finset.range (min k K), vilenkinChar m i x :=
        Finset.sum_congr rfl fun i hi ↦ by
          simp [(Finset.mem_range.mp hi).trans_le (min_le_right k K)]

private lemma vilenkinPartialSum_dirichletDiff_eq {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j)
    [∀ j, NeZero (m j)] (A k : ℕ) (x : VilenkinGroup m) :
    vilenkinPartialSum m k (dirichletDiff m A) x =
      vilenkinDirichletKernel m (min k (vilenkinModulus m (A + 1))) x -
        vilenkinDirichletKernel m (min k (vilenkinModulus m A)) x := by
  have hintK : ∀ K i : ℕ, Integrable
      (fun t ↦ vilenkinDirichletKernel m K t * star (vilenkinChar m i t)) (vilenkinMeasure m) :=
    fun K i ↦ ((continuous_vilenkinDirichletKernel m K).mul
      (continuous_vilenkinChar m i).star).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hsub : ∀ i : ℕ, vilenkinFourierCoeff m (dirichletDiff m A) i =
      vilenkinFourierCoeff m (vilenkinDirichletKernel m (vilenkinModulus m (A + 1))) i -
        vilenkinFourierCoeff m (vilenkinDirichletKernel m (vilenkinModulus m A)) i := fun i ↦ by
    simp only [vilenkinFourierCoeff_def, dirichletDiff, sub_mul]
    exact integral_sub (hintK _ i) (hintK _ i)
  rw [vilenkinPartialSum_def, ← vilenkinPartialSum_vilenkinDirichletKernel hm,
    ← vilenkinPartialSum_vilenkinDirichletKernel hm, vilenkinPartialSum_def,
    vilenkinPartialSum_def, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hsub i, sub_mul]

private lemma vilenkinPartialSum_dirichletDiff_eq_zero_of_le {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j)
    [∀ j, NeZero (m j)] {A k : ℕ} (hk : k ≤ vilenkinModulus m A) (x : VilenkinGroup m) :
    vilenkinPartialSum m k (dirichletDiff m A) x = 0 := by
  rw [vilenkinPartialSum_dirichletDiff_eq hm,
    min_eq_left (hk.trans (vilenkinModulus_mono m (Nat.le_succ A))), min_eq_left hk, sub_self]

private lemma vilenkinPartialSum_dirichletDiff_add {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j)
    [∀ j, NeZero (m j)] (A : ℕ) {j : ℕ} (hj : j ≤ vilenkinModulus m A) (x : VilenkinGroup m) :
    vilenkinPartialSum m (vilenkinModulus m A + j) (dirichletDiff m A) x =
      vilenkinChar m (vilenkinModulus m A) x * vilenkinDirichletKernel m j x := by
  have hle : vilenkinModulus m A + j ≤ vilenkinModulus m (A + 1) := by
    rw [vilenkinModulus_succ]; have := hm A; nlinarith
  rw [vilenkinPartialSum_dirichletDiff_eq hm, min_eq_left hle,
    min_eq_right (Nat.le_add_right _ _), vilenkinDirichletKernel_vilenkinModulus_add_sub hj x]

private lemma norm_rieszLogMean_dirichletDiffMartingale_add {m : ℕ → ℕ} {B : ℕ}
    (hm : ∀ j, 2 ≤ m j) (hB : ∀ j, m j ≤ B) [∀ j, NeZero (m j)] (A : ℕ) {J : ℕ}
    (hJM : J ≤ vilenkinModulus m A) {x : VilenkinGroup m}
    (hx : ∀ j ∈ Finset.Icc 1 J, vilenkinDirichletKernel m j x = (j : ℂ)) :
    ‖vilenkinMartingaleRieszLogMean m (vilenkinModulus m A + J)
      (dirichletDiffMartingale m A) x‖ =
      (harmonic (vilenkinModulus m A + J) : ℝ)⁻¹ *
        ∑ j ∈ Finset.Icc 1 J, (j : ℝ) / ((vilenkinModulus m A + j : ℕ) : ℝ) := by
  set M_A := vilenkinModulus m A
  set q := M_A + J
  have hfun : dirichletDiffMartingale m A = fun r ↦ vilenkinIntervalAvg m r (dirichletDiff m A) :=
    rfl
  rw [hfun, vilenkinMartingaleRieszLogMean_vilenkinIntervalAvg hm q
    (integrable_dirichletDiff hm hB A) x, vilenkinRieszLogMean_def]
  have hsplit : Finset.Icc 1 q = Finset.Icc 1 M_A ∪ Finset.Icc (M_A + 1) q := by
    ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 M_A) (Finset.Icc (M_A + 1) q) :=
    Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
      have := (Finset.mem_Icc.mp hk1).2; have := (Finset.mem_Icc.mp hk2).1; omega
  have hzero : ∑ k ∈ Finset.Icc 1 M_A,
      (k : ℂ)⁻¹ * vilenkinPartialSum m k (dirichletDiff m A) x = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [vilenkinPartialSum_dirichletDiff_eq_zero_of_le hm (Finset.mem_Icc.mp hk).2 x, mul_zero]
  have hbij : ∑ k ∈ Finset.Icc (M_A + 1) q,
      (k : ℂ)⁻¹ * vilenkinPartialSum m k (dirichletDiff m A) x =
      vilenkinChar m M_A x *
        ((∑ j ∈ Finset.Icc 1 J, (j : ℝ) / ((M_A + j : ℕ) : ℝ) : ℝ) : ℂ) := by
    have himg : Finset.Icc (M_A + 1) q = (Finset.Icc 1 J).image (fun j ↦ M_A + j) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_image, q]
      exact ⟨fun _ ↦ ⟨k - M_A, ⟨by omega, by omega⟩, by omega⟩, fun ⟨_, _, _⟩ ↦ by omega⟩
    rw [himg, Finset.sum_image (fun _ _ _ _ hab ↦ by omega),
      Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [vilenkinPartialSum_dirichletDiff_add hm A ((Finset.mem_Icc.mp hj).2.trans hJM) x,
      hx j hj, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast, div_eq_mul_inv]
    ring
  rw [hsplit, Finset.sum_union hdisj, hzero, zero_add, hbij, ← mul_assoc, norm_mul, norm_mul,
    norm_inv, Complex.norm_real, Real.norm_of_nonneg (harmonic_real_nonneg' q),
    norm_vilenkinChar, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]

private lemma sq_div_two_le_sum_Icc (K : ℕ) :
    (K : ℝ) ^ 2 / 2 ≤ ∑ j ∈ Finset.Icc 1 K, (j : ℝ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hsplit : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]; push_cast; nlinarith

/-! ### 3. Critical Divergence on $H_{1/2}(G_m) \to L_{1/2}(G_m)$ -/

section CriticalDivergence

variable {m : ℕ → ℕ} {B : ℕ} (hm : ∀ k, 2 ≤ m k) (hB : ∀ k, m k ≤ B)
include hm hB

/-- **Critical divergence witness for `vilenkinPhiRieszLogMax` on $H_{1/2}(G_m) \to L_{1/2}(G_m)$**:
on any bounded Vilenkin group (`2 ≤ m k ≤ B`), if `φ : ℕ → ℝ` satisfies `φ n ≥ 1` and is
monotone nondecreasing on `{n | 1 ≤ n}` with
`limsup_{n → ∞} (log (n + 1) / φ n) = ⊤`, then for every constant `C : ℝ` there exists a nonzero
martingale `f ∈ H_{1/2}(G_m)` with `C * ‖f‖_{H_{1/2}} < ‖T_φ f‖_{L_{1/2}}`. -/
theorem exists_gt_eLpNorm_vilenkinPhiRieszLogMax_half {φ : ℕ → ℝ}
    (hφ_ge : ∀ n ≥ 1, 1 ≤ φ n) (hφ_mono : ∀ ⦃a b : ℕ⦄, 1 ≤ a → a ≤ b → φ a ≤ φ b)
    (hφ_limsup : Filter.limsup
      (fun n : ℕ ↦ ((Real.log ((n : ℝ) + 1) / φ n : ℝ) : EReal)) atTop = ⊤) (C : ℝ) :
    ∃ f : ℕ → VilenkinGroup m → ℂ,
      MemVilenkinHardy m (1 / 2) f ∧ eVilenkinHardyNorm m (1 / 2) f ≠ 0 ∧
      ENNReal.ofReal C * eVilenkinHardyNorm m (1 / 2) f <
        eLpNorm (vilenkinPhiRieszLogMax m φ f) (ENNReal.ofReal (1 / 2)) (vilenkinMeasure m) := by
  have : ∀ k, NeZero (m k) := fun k ↦ ⟨by have := hm k; omega⟩
  have hB2 : 2 ≤ B := (hm 0).trans (hB 0)
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hlogB : 0 < Real.log (B : ℝ) :=
    Real.log_pos (by exact_mod_cast Nat.lt_of_lt_of_le one_lt_two hB2)
  set C' : ℝ := max C 1
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  set K : ℝ := 32 * (1 + 3 * Real.log (B : ℝ)) * (B : ℝ) * C'
  obtain ⟨lam, hlam_ge, hlam_big⟩ := exists_ge_of_ereal_limsup_eq_top hφ_limsup
    (6 * Real.log (B : ℝ) * K) (vilenkinModulus m 3)
  have hex_gt : ∃ k : ℕ, lam < vilenkinModulus m k :=
    ⟨lam, (Nat.lt_pow_self one_lt_two).trans_le (two_pow_le_vilenkinModulus hm lam)⟩
  classical
  let k₀ : ℕ := Nat.find hex_gt
  have hk₀_spec : lam < vilenkinModulus m k₀ := Nat.find_spec hex_gt
  have hk₀_ge4 : 4 ≤ k₀ := by
    by_contra hlt; push Not at hlt
    exact not_lt_of_ge ((vilenkinModulus_mono m (by omega : k₀ ≤ 3)).trans hlam_ge) hk₀_spec
  let N : ℕ := k₀ - 1
  have hN_ge3 : 3 ≤ N := by omega
  have hMN_le_lam : vilenkinModulus m N ≤ lam := by
    by_contra hgt; push Not at hgt; exact Nat.find_min hex_gt (by omega : N < k₀) hgt
  have hlam_lt_MN1 : lam < vilenkinModulus m (N + 1) := by
    rwa [show N + 1 = k₀ by omega]
  let n₀ : ℕ := (N - 1) / 2
  have hn₀_ge1 : 1 ≤ n₀ := by omega
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr hn₀_ge1
  let A : ℕ := 2 * n₀
  have hMA1_le_lam : vilenkinModulus m (A + 1) ≤ lam :=
    (vilenkinModulus_mono m (by omega : A + 1 ≤ N)).trans hMN_le_lam
  have hφ_MA1_pos : 0 < φ (vilenkinModulus m (A + 1)) :=
    lt_of_lt_of_le zero_lt_one (hφ_ge _ (vilenkinModulus_pos m (A + 1)))
  have hφ_le_lam : φ (vilenkinModulus m (A + 1)) ≤ φ lam :=
    hφ_mono (vilenkinModulus_pos m (A + 1)) hMA1_le_lam
  have hlog_lam_le : Real.log ((lam : ℝ) + 1) ≤ 6 * Real.log (B : ℝ) * (n₀ : ℝ) := by
    have hlam1_le : (lam : ℝ) + 1 ≤ (B : ℝ) ^ (N + 1) := by
      have h1 : lam + 1 ≤ B ^ (N + 1) :=
        hlam_lt_MN1.trans_le (vilenkinModulus_le_pow_bound hB (N + 1))
      exact_mod_cast h1
    have hN1_le : ((N + 1 : ℕ) : ℝ) ≤ 6 * (n₀ : ℝ) := by exact_mod_cast (by omega : N + 1 ≤ 6 * n₀)
    calc Real.log ((lam : ℝ) + 1)
        ≤ Real.log ((B : ℝ) ^ (N + 1)) := Real.log_le_log (by positivity) hlam1_le
      _ = ((N + 1 : ℕ) : ℝ) * Real.log (B : ℝ) := Real.log_pow (B : ℝ) (N + 1)
      _ ≤ 6 * (n₀ : ℝ) * Real.log (B : ℝ) := mul_le_mul_of_nonneg_right hN1_le hlogB.le
      _ = 6 * Real.log (B : ℝ) * (n₀ : ℝ) := by ring
  have hratio_gt : K < (n₀ : ℝ) / φ (vilenkinModulus m (A + 1)) := by
    have h1 : 6 * Real.log (B : ℝ) * K <
        (6 * Real.log (B : ℝ) * (n₀ : ℝ)) / φ (vilenkinModulus m (A + 1)) :=
      hlam_big.trans_le (div_le_div₀ (by positivity) hlog_lam_le hφ_MA1_pos hφ_le_lam)
    rw [mul_div_assoc] at h1; exact (mul_lt_mul_iff_right₀ (by positivity)).mp h1
  let f : ℕ → VilenkinGroup m → ℂ := dirichletDiffMartingale m A
  obtain ⟨hf_mem, hf_ne0, hf_norm_le⟩ :=
    dirichletDiffMartingale_hardy_props hm hB (by norm_num : (0 : ℝ) < 1 / 2) A
  refine ⟨f, hf_mem, hf_ne0, ?_⟩
  have hMA_pos : (0 : ℝ) < (vilenkinModulus m A : ℝ) := Nat.cast_pos.mpr (vilenkinModulus_pos m A)
  have hf_norm_le' : eVilenkinHardyNorm m (1 / 2) f ≤
      ENNReal.ofReal ((B : ℝ) * (vilenkinModulus m A : ℝ)⁻¹) :=
    hf_norm_le.trans_eq (by rw [show (1 : ℝ) - 1 / (1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one])
  set D : ℝ := (1 + 3 * Real.log (B : ℝ)) * (n₀ : ℝ) *
    φ (vilenkinModulus m (A + 1)) * (vilenkinModulus m A : ℝ)
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  let E : ℕ → Set (VilenkinGroup m) := fun s ↦
    vilenkinZeroInterval m (2 * s) \ vilenkinZeroInterval m (2 * s + 1)
  have hE_meas : ∀ s, MeasurableSet (E s) := fun s ↦
    (measurableSet_vilenkinZeroInterval m (2 * s)).diff
      (measurableSet_vilenkinZeroInterval m (2 * s + 1))
  have hE_disj : Set.PairwiseDisjoint (↑(Finset.range n₀) : Set ℕ) E := fun s₁ _ s₂ _ hne ↦ by
    rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
    · exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
        hx₁.2 (vilenkinZeroInterval_subset_of_le (by omega : 2 * s₁ + 1 ≤ 2 * s₂) hx₂.1)
    · exact (hne rfl).elim
    · exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
        hx₂.2 (vilenkinZeroInterval_subset_of_le (by omega : 2 * s₂ + 1 ≤ 2 * s₁) hx₁.1)
  have hshell_lb : ∀ s ∈ Finset.range n₀,
      ENNReal.ofReal (1 / (4 * D ^ (1 / 2 : ℝ))) ≤
        ∫⁻ x in E s, vilenkinPhiRieszLogMax m φ f x ^ (1 / 2 : ℝ) ∂(vilenkinMeasure m) :=
    fun s hs ↦ by
      have hs_lt : s < n₀ := Finset.mem_range.mp hs
      have hM2s_le_MA : vilenkinModulus m (2 * s) ≤ vilenkinModulus m A :=
        vilenkinModulus_mono m (by omega : 2 * s ≤ A)
      let q : ℕ := vilenkinModulus m A + vilenkinModulus m (2 * s)
      have hq_ge1 : 1 ≤ q := Nat.le_add_right_of_le (vilenkinModulus_pos m A)
      have hq_le_MA1 : q ≤ vilenkinModulus m (A + 1) := by
        dsimp only [q]; rw [vilenkinModulus_succ]; have := hm A; nlinarith
      have hφq_pos : 0 < φ q := lt_of_lt_of_le zero_lt_one (hφ_ge q hq_ge1)
      have hφq_le : φ q ≤ φ (vilenkinModulus m (A + 1)) := hφ_mono hq_ge1 hq_le_MA1
      have hharm_pos : 0 < (harmonic q : ℝ) := harmonic_real_pos_of_ge_one hq_ge1
      have hharm_le : (harmonic q : ℝ) ≤ (1 + 3 * Real.log (B : ℝ)) * (n₀ : ℝ) := by
        have hq_le_pow : (q : ℝ) ≤ (B : ℝ) ^ (A + 1) := by
          exact_mod_cast hq_le_MA1.trans (vilenkinModulus_le_pow_bound hB (A + 1))
        have hn₀_ge1_r : (1 : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hn₀_ge1
        have hA1_le : ((A + 1 : ℕ) : ℝ) ≤ 3 * (n₀ : ℝ) := by
          exact_mod_cast (by omega : A + 1 ≤ 3 * n₀)
        calc (harmonic q : ℝ)
            ≤ 1 + Real.log (q : ℝ) := harmonic_le_one_add_log q
          _ ≤ 1 + Real.log ((B : ℝ) ^ (A + 1)) :=
              add_le_add_right (Real.log_le_log (by positivity) hq_le_pow) 1
          _ = 1 + ((A + 1 : ℕ) : ℝ) * Real.log (B : ℝ) := by rw [Real.log_pow]
          _ ≤ (n₀ : ℝ) + 3 * (n₀ : ℝ) * Real.log (B : ℝ) :=
              add_le_add hn₀_ge1_r (mul_le_mul_of_nonneg_right hA1_le hlogB.le)
          _ = (1 + 3 * Real.log (B : ℝ)) * (n₀ : ℝ) := by ring
      have hM2s_pos : (0 : ℝ) < (vilenkinModulus m (2 * s) : ℝ) :=
        Nat.cast_pos.mpr (vilenkinModulus_pos m (2 * s))
      have hpt_shell : ∀ x ∈ E s,
          ENNReal.ofReal ((vilenkinModulus m (2 * s) : ℝ) / (2 * D ^ (1 / 2 : ℝ))) ≤
            vilenkinPhiRieszLogMax m φ f x ^ (1 / 2 : ℝ) := fun x hx ↦ by
        have hnorm_eq := norm_rieszLogMean_dirichletDiffMartingale_add hm hB A hM2s_le_MA (x := x)
          fun j hj ↦ vilenkinDirichletKernel_eq_natCast_of_mem (Finset.mem_Icc.mp hj).2 hx.1
        have hsum_lb : (vilenkinModulus m (2 * s) : ℝ) ^ 2 / (4 * (vilenkinModulus m A : ℝ)) ≤
            ∑ j ∈ Finset.Icc 1 (vilenkinModulus m (2 * s)),
              (j : ℝ) / ((vilenkinModulus m A + j : ℕ) : ℝ) := by
          have hterm_lb : ∀ j ∈ Finset.Icc 1 (vilenkinModulus m (2 * s)),
              (j : ℝ) / (2 * (vilenkinModulus m A : ℝ)) ≤
                (j : ℝ) / ((vilenkinModulus m A + j : ℕ) : ℝ) := fun j hj ↦ by
            have hj_le : j ≤ vilenkinModulus m A := (Finset.mem_Icc.mp hj).2.trans hM2s_le_MA
            exact div_le_div_of_nonneg_left (Nat.cast_nonneg j)
              (Nat.cast_pos.mpr (by have := vilenkinModulus_pos m A; omega))
              (by exact_mod_cast (by omega : vilenkinModulus m A + j ≤ 2 * vilenkinModulus m A))
          calc (vilenkinModulus m (2 * s) : ℝ) ^ 2 / (4 * (vilenkinModulus m A : ℝ))
              = ((vilenkinModulus m (2 * s) : ℝ) ^ 2 / 2) / (2 * (vilenkinModulus m A : ℝ)) := by
                ring
            _ ≤ (∑ j ∈ Finset.Icc 1 (vilenkinModulus m (2 * s)), (j : ℝ)) /
                  (2 * (vilenkinModulus m A : ℝ)) :=
                div_le_div_of_nonneg_right (sq_div_two_le_sum_Icc _) (by positivity)
            _ = ∑ j ∈ Finset.Icc 1 (vilenkinModulus m (2 * s)),
                  (j : ℝ) / (2 * (vilenkinModulus m A : ℝ)) := Finset.sum_div _ _ _
            _ ≤ _ := Finset.sum_le_sum hterm_lb
        have hT_lb : (vilenkinModulus m (2 * s) : ℝ) ^ 2 / (4 * D) ≤
            ‖vilenkinMartingaleRieszLogMean m q f x‖ / φ q := by
          rw [hnorm_eq, inv_mul_eq_div, div_div]
          have hden : 4 * (vilenkinModulus m A : ℝ) * ((harmonic q : ℝ) * φ q) ≤ 4 * D := by
            calc 4 * (vilenkinModulus m A : ℝ) * ((harmonic q : ℝ) * φ q)
                ≤ 4 * (vilenkinModulus m A : ℝ) *
                    (((1 + 3 * Real.log (B : ℝ)) * (n₀ : ℝ)) * φ (vilenkinModulus m (A + 1))) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul hharm_le hφq_le hφq_pos.le (by positivity)) (by positivity)
              _ = 4 * D := by dsimp only [D]; ring
          calc (vilenkinModulus m (2 * s) : ℝ) ^ 2 / (4 * D)
              ≤ (vilenkinModulus m (2 * s) : ℝ) ^ 2 /
                  (4 * (vilenkinModulus m A : ℝ) * ((harmonic q : ℝ) * φ q)) :=
                div_le_div_of_nonneg_left (sq_nonneg _)
                  (mul_pos (mul_pos (by norm_num) hMA_pos) (mul_pos hharm_pos hφq_pos)) hden
            _ = ((vilenkinModulus m (2 * s) : ℝ) ^ 2 / (4 * (vilenkinModulus m A : ℝ))) /
                  ((harmonic q : ℝ) * φ q) := by rw [div_div]
            _ ≤ _ := div_le_div_of_nonneg_right hsum_lb (mul_nonneg hharm_pos.le hφq_pos.le)
        have hpt1 : ENNReal.ofReal ((vilenkinModulus m (2 * s) : ℝ) ^ 2 / (4 * D)) ≤
            vilenkinPhiRieszLogMax m φ f x := by
          refine (ENNReal.ofReal_le_ofReal hT_lb).trans ?_
          rw [ENNReal.ofReal_div_of_pos hφq_pos, ofReal_norm]
          exact le_vilenkinPhiRieszLogMax m φ f hq_ge1 x
        refine (ENNReal.rpow_le_rpow hpt1 (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq' ?_
        rw [ENNReal.ofReal_rpow_of_pos (div_pos (sq_pos_of_pos hM2s_pos) (by positivity))]
        congr 1
        rw [Real.div_rpow (sq_nonneg _) (by positivity),
          ← Real.rpow_two (vilenkinModulus m (2 * s) : ℝ), ← Real.rpow_mul hM2s_pos.le,
          show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one,
          Real.mul_rpow (by norm_num) hD_pos.le,
          show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two,
          show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
      have hmeas_lb := inv_two_mul_vilenkinModulus_le_vilenkinMeasure_sdiff m (hm (2 * s))
      have hmeas_ofReal : ENNReal.ofReal ((2 * (vilenkinModulus m (2 * s) : ℝ))⁻¹) ≤
          vilenkinMeasure m (E s) := by
        refine le_trans ?_ hmeas_lb
        rw [ENNReal.ofReal_inv_of_pos (mul_pos zero_lt_two hM2s_pos),
          ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
      calc ENNReal.ofReal (1 / (4 * D ^ (1 / 2 : ℝ)))
          = ENNReal.ofReal ((vilenkinModulus m (2 * s) : ℝ) / (2 * D ^ (1 / 2 : ℝ))) *
              ENNReal.ofReal ((2 * (vilenkinModulus m (2 * s) : ℝ))⁻¹) := by
            rw [← ENNReal.ofReal_mul (div_nonneg hM2s_pos.le (by positivity))]; congr 1
            field_simp [hM2s_pos.ne']; ring
        _ ≤ ENNReal.ofReal ((vilenkinModulus m (2 * s) : ℝ) / (2 * D ^ (1 / 2 : ℝ))) *
              vilenkinMeasure m (E s) := mul_le_mul_right hmeas_ofReal _
        _ = ∫⁻ _ in E s,
              ENNReal.ofReal ((vilenkinModulus m (2 * s) : ℝ) / (2 * D ^ (1 / 2 : ℝ)))
              ∂(vilenkinMeasure m) := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ x in E s, vilenkinPhiRieszLogMax m φ f x ^ (1 / 2 : ℝ) ∂(vilenkinMeasure m) :=
            setLIntegral_mono' (hE_meas s) hpt_shell
  have hint_lb : ENNReal.ofReal ((n₀ : ℝ) / (4 * D ^ (1 / 2 : ℝ))) ≤
      ∫⁻ x, vilenkinPhiRieszLogMax m φ f x ^ (1 / 2 : ℝ) ∂(vilenkinMeasure m) := by
    calc ENNReal.ofReal ((n₀ : ℝ) / (4 * D ^ (1 / 2 : ℝ)))
        = ∑ _s ∈ Finset.range n₀, ENNReal.ofReal (1 / (4 * D ^ (1 / 2 : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg n₀), mul_one_div]
      _ ≤ ∑ s ∈ Finset.range n₀,
            ∫⁻ x in E s, vilenkinPhiRieszLogMax m φ f x ^ (1 / 2 : ℝ) ∂(vilenkinMeasure m) :=
          Finset.sum_le_sum hshell_lb
      _ = ∫⁻ x in ⋃ s ∈ Finset.range n₀, E s,
            vilenkinPhiRieszLogMax m φ f x ^ (1 / 2 : ℝ) ∂(vilenkinMeasure m) :=
          (lintegral_biUnion_finset hE_disj (fun s _ ↦ hE_meas s) _).symm
      _ ≤ ∫⁻ x, vilenkinPhiRieszLogMax m φ f x ^ (1 / 2 : ℝ) ∂(vilenkinMeasure m) :=
          setLIntegral_le_lintegral _ _
  have heLp_lb : ENNReal.ofReal
      (((n₀ : ℝ) / φ (vilenkinModulus m (A + 1))) / (16 * (1 + 3 * Real.log (B : ℝ))) *
        (vilenkinModulus m A : ℝ)⁻¹) ≤
      eLpNorm (vilenkinPhiRieszLogMax m φ f) (ENNReal.ofReal (1 / 2)) (vilenkinMeasure m) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
      ENNReal.ofReal_ne_top (measurable_vilenkinPhiRieszLogMax m φ f).aestronglyMeasurable,
      ENNReal.toReal_ofReal (by norm_num), show (1 / (1 / 2 : ℝ)) = 2 by norm_num]
    simp_rw [eNorm_eq_self]
    refine (ENNReal.rpow_le_rpow hint_lb zero_le_two).trans_eq' ?_
    rw [ENNReal.ofReal_rpow_of_pos (div_pos hn₀_pos (by positivity))]; congr 1
    rw [Real.rpow_two, div_pow, mul_pow, ← Real.rpow_two (D ^ (1 / 2 : ℝ)),
      ← Real.rpow_mul hD_pos.le, show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one]
    dsimp only [D]
    field_simp [hn₀_pos.ne', hφ_MA1_pos.ne', hMA_pos.ne',
      (show (0 : ℝ) < 1 + 3 * Real.log (B : ℝ) by positivity).ne']
    ring
  have hstrict_real : C' * ((B : ℝ) * (vilenkinModulus m A : ℝ)⁻¹) <
      ((n₀ : ℝ) / φ (vilenkinModulus m (A + 1))) / (16 * (1 + 3 * Real.log (B : ℝ))) *
        (vilenkinModulus m A : ℝ)⁻¹ := by
    rw [← mul_assoc]; refine mul_lt_mul_of_pos_right ?_ (inv_pos.mpr hMA_pos)
    rw [lt_div_iff₀ (by positivity)]
    have hK_pos : 0 < K := by dsimp only [K]; positivity
    have hK_eq : C' * (B : ℝ) * (16 * (1 + 3 * Real.log (B : ℝ))) = K / 2 := by
      dsimp only [K]; ring
    linarith
  calc ENNReal.ofReal C * eVilenkinHardyNorm m (1 / 2) f
      ≤ ENNReal.ofReal C' * ENNReal.ofReal ((B : ℝ) * (vilenkinModulus m A : ℝ)⁻¹) :=
        mul_le_mul (ENNReal.ofReal_le_ofReal (le_max_left C 1)) hf_norm_le' zero_le zero_le
    _ = ENNReal.ofReal (C' * ((B : ℝ) * (vilenkinModulus m A : ℝ)⁻¹)) :=
        (ENNReal.ofReal_mul hC'_pos.le).symm
    _ < ENNReal.ofReal
          (((n₀ : ℝ) / φ (vilenkinModulus m (A + 1))) / (16 * (1 + 3 * Real.log (B : ℝ))) *
            (vilenkinModulus m A : ℝ)⁻¹) :=
        ENNReal.ofReal_lt_ofReal_iff (mul_pos (div_pos (div_pos hn₀_pos hφ_MA1_pos) (by positivity))
          (inv_pos.mpr hMA_pos)) |>.mpr hstrict_real
    _ ≤ eLpNorm (vilenkinPhiRieszLogMax m φ f) (ENNReal.ofReal (1 / 2)) (vilenkinMeasure m) :=
        heLp_lb
/-- **Unboundedness of $T_\varphi : H_{1/2}(G_m) \to L_{1/2}(G_m)$**:
under the same hypotheses on `m, B, φ`, no real constant `C` bounds
`eLpNorm (vilenkinPhiRieszLogMax m φ f) (1 / 2) μ ≤ ENNReal.ofReal C * ‖f‖_{H_{1/2}}` across all
`f ∈ H_{1/2}(G_m)`. -/
theorem not_exists_eLpNorm_vilenkinPhiRieszLogMax_half_le {φ : ℕ → ℝ}
    (hφ_ge : ∀ n ≥ 1, 1 ≤ φ n) (hφ_mono : ∀ ⦃a b : ℕ⦄, 1 ≤ a → a ≤ b → φ a ≤ φ b)
    (hφ_limsup : Filter.limsup
      (fun n : ℕ ↦ ((Real.log ((n : ℝ) + 1) / φ n : ℝ) : EReal)) atTop = ⊤) :
    ¬ ∃ C : ℝ, ∀ f : ℕ → VilenkinGroup m → ℂ, MemVilenkinHardy m (1 / 2) f →
      eLpNorm (vilenkinPhiRieszLogMax m φ f) (ENNReal.ofReal (1 / 2)) (vilenkinMeasure m) ≤
        ENNReal.ofReal C * eVilenkinHardyNorm m (1 / 2) f := by
  rintro ⟨C, hC⟩
  obtain ⟨f, hf, _, hgt⟩ :=
    exists_gt_eLpNorm_vilenkinPhiRieszLogMax_half hm hB hφ_ge hφ_mono hφ_limsup C
  exact not_le_of_gt hgt (hC f hf)
end CriticalDivergence

/-! ### 4. Subcritical Weak-Type Divergence ($0 < p < 1 / 2$) -/

section SubcriticalDivergence

variable {m : ℕ → ℕ} {B : ℕ} (hm : ∀ k, 2 ≤ m k) (hB : ∀ k, m k ≤ B)
variable {p : ℝ} (hp₀ : 0 < p) (hp₂ : p < 1 / 2)
include hm hB hp₀ hp₂

/-- **Subcritical superlevel tail-measure divergence witness ($0 < p < 1 / 2$)**:
on any bounded Vilenkin group (`2 ≤ m k ≤ B`), if `0 < p < 1 / 2` and `φ : ℕ → ℝ` satisfies
`φ n ≥ 1` and is monotone nondecreasing on `{n | 1 ≤ n}` with
`limsup_{n → ∞} ((n + 1)^(1 / p - 2) / (log (n + 1) * φ n)) = ⊤`, then for every constant `C : ℝ`
there exist a nonzero martingale `f ∈ H_p(G_m)` and a threshold `τ > 0` such that
`C * ‖f‖_{H_p} < τ * μ {x | τ < T_φ f(x)} ^ (1 / p)`. -/
theorem exists_gt_mul_vilenkinMeasure_vilenkinPhiRieszLogMax_gt {φ : ℕ → ℝ}
    (hφ_ge : ∀ n ≥ 1, 1 ≤ φ n) (hφ_mono : ∀ ⦃a b : ℕ⦄, 1 ≤ a → a ≤ b → φ a ≤ φ b)
    (hφ_limsup : Filter.limsup (fun n : ℕ ↦
      ((((n : ℝ) + 1) ^ (1 / p - 2) /
        (Real.log ((n : ℝ) + 1) * φ n) : ℝ) : EReal)) atTop = ⊤) (C : ℝ) :
    ∃ (f : ℕ → VilenkinGroup m → ℂ) (τ : ℝ),
      0 < τ ∧ MemVilenkinHardy m p f ∧ eVilenkinHardyNorm m p f ≠ 0 ∧
      ENNReal.ofReal C * eVilenkinHardyNorm m p f <
        ENNReal.ofReal τ *
          vilenkinMeasure m
            {x | ENNReal.ofReal τ < vilenkinPhiRieszLogMax m φ f x} ^ (1 / p) := by
  have : ∀ k, NeZero (m k) := fun k ↦ ⟨by have := hm k; omega⟩
  have hB2 : 2 ≤ B := (hm 0).trans (hB 0)
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hr : 0 < 1 / p - 2 := by rw [sub_pos, lt_div_iff₀ hp₀]; linarith
  set C' : ℝ := max C 1
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  set c_bp : ℝ := (((B : ℝ) + 1) ^ (-(1 / p - 2))) / (4 * ((Real.log 2)⁻¹ + 1) * (B : ℝ))
  have hc_bp_pos : 0 < c_bp := by dsimp only [c_bp]; positivity
  set K : ℝ := 2 * C' / c_bp
  obtain ⟨lam, hlam_ge, hlam_big⟩ := exists_ge_of_ereal_limsup_eq_top hφ_limsup K 2
  have hex_ge : ∃ k : ℕ, lam ≤ vilenkinModulus m k :=
    ⟨lam, (Nat.lt_pow_self one_lt_two).le.trans (two_pow_le_vilenkinModulus hm lam)⟩
  classical
  let k₀ : ℕ := Nat.find hex_ge
  have hk₀_spec : lam ≤ vilenkinModulus m k₀ := Nat.find_spec hex_ge
  have hk₀_ge1 : 1 ≤ k₀ := by
    by_contra hlt; push Not at hlt
    have hk0 : k₀ = 0 := by omega
    rw [hk0, vilenkinModulus_zero] at hk₀_spec; omega
  let N : ℕ := k₀ - 1
  have hMN1_ge_lam : lam ≤ vilenkinModulus m (N + 1) := by rwa [show N + 1 = k₀ by omega]
  have hMN_lt_lam : vilenkinModulus m N < lam := by
    by_contra hle; push Not at hle; exact Nat.find_min hex_ge (by omega : N < k₀) hle
  let q : ℕ := vilenkinModulus m N + 1
  have hq_le_lam : q ≤ lam := hMN_lt_lam
  have hq_ge2 : 2 ≤ q := by have := vilenkinModulus_pos m N; omega
  have hφq_pos : 0 < φ q := lt_of_lt_of_le zero_lt_one (hφ_ge q (by omega))
  have hφ_lam_pos : 0 < φ lam := lt_of_lt_of_le zero_lt_one (hφ_ge lam (by omega))
  have hφq_le : φ q ≤ φ lam := hφ_mono (by omega) hq_le_lam
  have hharm_pos : 0 < (harmonic q : ℝ) := harmonic_real_pos_of_ge_one (by omega)
  have hlog_lam_pos : 0 < Real.log ((lam : ℝ) + 1) :=
    Real.log_pos (by linarith [show (2 : ℝ) ≤ (lam : ℝ) by exact_mod_cast hlam_ge])
  have hharm_le : (harmonic q : ℝ) ≤ ((Real.log 2)⁻¹ + 1) * Real.log ((lam : ℝ) + 1) := by
    have hq_ge2_r : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge2
    have hlog2_le_q : Real.log 2 ≤ Real.log (q : ℝ) := Real.log_le_log zero_lt_two hq_ge2_r
    have hlog_q_le_lam : Real.log (q : ℝ) ≤ Real.log ((lam : ℝ) + 1) :=
      Real.log_le_log (by positivity)
        (by linarith [show (q : ℝ) ≤ (lam : ℝ) by exact_mod_cast hq_le_lam])
    have h1_le : 1 ≤ (Real.log 2)⁻¹ * Real.log (q : ℝ) :=
      (inv_mul_cancel₀ hlog2.ne').symm.trans_le
        (mul_le_mul_of_nonneg_left hlog2_le_q (inv_nonneg.mpr hlog2.le))
    calc (harmonic q : ℝ)
        ≤ 1 + Real.log (q : ℝ) := harmonic_le_one_add_log q
      _ ≤ (Real.log 2)⁻¹ * Real.log (q : ℝ) + Real.log (q : ℝ) := add_le_add_left h1_le _
      _ = ((Real.log 2)⁻¹ + 1) * Real.log (q : ℝ) := by ring
      _ ≤ ((Real.log 2)⁻¹ + 1) * Real.log ((lam : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hlog_q_le_lam (by positivity)
  let f : ℕ → VilenkinGroup m → ℂ := dirichletDiffMartingale m N
  obtain ⟨hf_mem, hf_ne0, hf_norm_le⟩ := dirichletDiffMartingale_hardy_props hm hB hp₀ N
  set τ : ℝ := (2 * (harmonic q : ℝ) * (q : ℝ) * φ q)⁻¹
  have hτ_pos : 0 < τ := by dsimp only [τ]; positivity
  have hpt_gt : ∀ x : VilenkinGroup m, ENNReal.ofReal τ < vilenkinPhiRieszLogMax m φ f x :=
    fun x ↦ by
      have hnorm_eq := norm_rieszLogMean_dirichletDiffMartingale_add hm hB N
        (vilenkinModulus_pos m N) (x := x) fun j hj ↦ by
          have hj1 : j = 1 := by have := Finset.mem_Icc.mp hj; omega
          subst hj1
          rw [vilenkinDirichletKernel_def, Finset.range_one, Finset.sum_singleton,
            vilenkinChar_zero]
          norm_num
      have hIcc1 : Finset.Icc 1 1 = {1} := rfl
      rw [hIcc1, Finset.sum_singleton, Nat.cast_one] at hnorm_eq
      have hval : ‖vilenkinMartingaleRieszLogMean m q f x‖ / φ q = 2 * τ := by
        rw [hnorm_eq]; dsimp only [q, τ]
        field_simp [hharm_pos.ne', hφq_pos.ne', (show (0 : ℝ) < ((vilenkinModulus m N + 1 : ℕ) : ℝ)
          by positivity).ne']
      refine (ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr
        (by linarith : τ < 2 * τ)).trans_le ?_
      rw [← hval, ENNReal.ofReal_div_of_pos hφq_pos, ofReal_norm]
      exact le_vilenkinPhiRieszLogMax m φ f (by omega : 1 ≤ q) x
  have huniv : {x | ENNReal.ofReal τ < vilenkinPhiRieszLogMax m φ f x} = Set.univ :=
    Set.eq_univ_of_forall hpt_gt
  have hMN_pos : (0 : ℝ) < (vilenkinModulus m N : ℝ) := Nat.cast_pos.mpr (vilenkinModulus_pos m N)
  have hlam1_le : (lam : ℝ) + 1 ≤ ((B : ℝ) + 1) * (vilenkinModulus m N : ℝ) := by
    have h1 : lam ≤ B * vilenkinModulus m N := hMN1_ge_lam.trans (vilenkinModulus_succ_le hB N)
    have h2 : (lam : ℝ) ≤ (B : ℝ) * (vilenkinModulus m N : ℝ) := by exact_mod_cast h1
    have h3 : (1 : ℝ) ≤ (vilenkinModulus m N : ℝ) := by exact_mod_cast vilenkinModulus_pos m N
    linarith
  have hMN_rpow_lb : ((B : ℝ) + 1) ^ (-(1 / p - 2)) * ((lam : ℝ) + 1) ^ (1 / p - 2) ≤
      (vilenkinModulus m N : ℝ) ^ (1 / p - 2) := by
    have hdiv : (((B : ℝ) + 1)⁻¹ * ((lam : ℝ) + 1)) ≤ (vilenkinModulus m N : ℝ) := by
      rw [inv_mul_eq_div, div_le_iff₀ (by positivity), mul_comm]; exact hlam1_le
    refine (Real.rpow_le_rpow (by positivity) hdiv hr.le).trans_eq' ?_
    rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by positivity),
      Real.rpow_neg (by positivity)]
  have hτ_lb : c_bp * (((lam : ℝ) + 1) ^ (1 / p - 2) / (Real.log ((lam : ℝ) + 1) * φ lam)) *
      ((B : ℝ) * (vilenkinModulus m N : ℝ) ^ (1 - 1 / p)) ≤ τ := by
    have hq_le_2MN : (q : ℝ) ≤ 2 * (vilenkinModulus m N : ℝ) := by
      have : q ≤ 2 * vilenkinModulus m N := by
        dsimp only [q]; have := vilenkinModulus_pos m N; omega
      exact_mod_cast this
    have hdenom_le : 2 * (harmonic q : ℝ) * (q : ℝ) * φ q ≤
        4 * ((Real.log 2)⁻¹ + 1) * Real.log ((lam : ℝ) + 1) * φ lam *
          (vilenkinModulus m N : ℝ) := by
      calc 2 * (harmonic q : ℝ) * (q : ℝ) * φ q
          = 2 * ((harmonic q : ℝ) * (q : ℝ)) * φ q := by ring
        _ ≤ 2 * ((((Real.log 2)⁻¹ + 1) * Real.log ((lam : ℝ) + 1)) *
              (2 * (vilenkinModulus m N : ℝ))) * φ lam :=
            mul_le_mul (mul_le_mul_of_nonneg_left
              (mul_le_mul hharm_le hq_le_2MN (Nat.cast_nonneg q) (by positivity)) zero_le_two)
              hφq_le hφq_pos.le (by positivity)
        _ = 4 * ((Real.log 2)⁻¹ + 1) * Real.log ((lam : ℝ) + 1) * φ lam *
              (vilenkinModulus m N : ℝ) := by ring
    refine le_trans ?_ (inv_anti₀ (by positivity) hdenom_le)
    have hexp_MN : (vilenkinModulus m N : ℝ) ^ (1 / p - 2) *
        (vilenkinModulus m N : ℝ) ^ (1 - 1 / p) = (vilenkinModulus m N : ℝ)⁻¹ := by
      rw [← Real.rpow_add hMN_pos, show (1 / p - 2) + (1 - 1 / p) = -1 by ring, Real.rpow_neg_one]
    calc c_bp * (((lam : ℝ) + 1) ^ (1 / p - 2) / (Real.log ((lam : ℝ) + 1) * φ lam)) *
          ((B : ℝ) * (vilenkinModulus m N : ℝ) ^ (1 - 1 / p))
        = ((((B : ℝ) + 1) ^ (-(1 / p - 2)) * ((lam : ℝ) + 1) ^ (1 / p - 2)) *
            (vilenkinModulus m N : ℝ) ^ (1 - 1 / p)) /
            (4 * ((Real.log 2)⁻¹ + 1) * Real.log ((lam : ℝ) + 1) * φ lam) := by
          dsimp only [c_bp]; field_simp [hB_pos.ne', hlog_lam_pos.ne', hφ_lam_pos.ne']
      _ ≤ ((vilenkinModulus m N : ℝ) ^ (1 / p - 2) *
            (vilenkinModulus m N : ℝ) ^ (1 - 1 / p)) /
            (4 * ((Real.log 2)⁻¹ + 1) * Real.log ((lam : ℝ) + 1) * φ lam) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hMN_rpow_lb (by positivity)) (by positivity)
      _ = (4 * ((Real.log 2)⁻¹ + 1) * Real.log ((lam : ℝ) + 1) * φ lam *
            (vilenkinModulus m N : ℝ))⁻¹ := by
          rw [hexp_MN, inv_eq_one_div, div_div, one_div]; congr 1; ring
  refine ⟨f, τ, hτ_pos, hf_mem, hf_ne0, ?_⟩
  rw [huniv, measure_univ, ENNReal.one_rpow, mul_one]
  have hstrict : C' * ((B : ℝ) * (vilenkinModulus m N : ℝ) ^ (1 - 1 / p)) < τ := by
    have hK_lt : C' < c_bp *
        (((lam : ℝ) + 1) ^ (1 / p - 2) / (Real.log ((lam : ℝ) + 1) * φ lam)) := by
      have h1 : c_bp * K < c_bp *
          (((lam : ℝ) + 1) ^ (1 / p - 2) / (Real.log ((lam : ℝ) + 1) * φ lam)) :=
        mul_lt_mul_of_pos_left hlam_big hc_bp_pos
      have h2 : c_bp * K = 2 * C' := by dsimp only [K]; field_simp [hc_bp_pos.ne']
      linarith
    exact (mul_lt_mul_of_pos_right hK_lt (by positivity)).trans_le hτ_lb
  calc ENNReal.ofReal C * eVilenkinHardyNorm m p f
      ≤ ENNReal.ofReal C' * ENNReal.ofReal ((B : ℝ) * (vilenkinModulus m N : ℝ) ^ (1 - 1 / p)) :=
        mul_le_mul (ENNReal.ofReal_le_ofReal (le_max_left C 1)) hf_norm_le zero_le zero_le
    _ = ENNReal.ofReal (C' * ((B : ℝ) * (vilenkinModulus m N : ℝ) ^ (1 - 1 / p))) :=
        (ENNReal.ofReal_mul hC'_pos.le).symm
    _ < ENNReal.ofReal τ := ENNReal.ofReal_lt_ofReal_iff hτ_pos |>.mpr hstrict

/-- **Subcritical Lorentz $(p, \infty)$ divergence witness ($0 < p < 1 / 2$)**:
for every `C : ℝ` there exists a nonzero `f ∈ H_p(G_m)` with
`C * ‖f‖_{H_p} < eLorentzNorm (T_φ f) p ∞ μ`. -/
theorem exists_gt_eLorentzNorm_vilenkinPhiRieszLogMax {φ : ℕ → ℝ}
    (hφ_ge : ∀ n ≥ 1, 1 ≤ φ n) (hφ_mono : ∀ ⦃a b : ℕ⦄, 1 ≤ a → a ≤ b → φ a ≤ φ b)
    (hφ_limsup : Filter.limsup (fun n : ℕ ↦
      ((((n : ℝ) + 1) ^ (1 / p - 2) /
        (Real.log ((n : ℝ) + 1) * φ n) : ℝ) : EReal)) atTop = ⊤) (C : ℝ) :
    ∃ f : ℕ → VilenkinGroup m → ℂ,
      MemVilenkinHardy m p f ∧ eVilenkinHardyNorm m p f ≠ 0 ∧
      ENNReal.ofReal C * eVilenkinHardyNorm m p f <
        eLorentzNorm (vilenkinPhiRieszLogMax m φ f) (ENNReal.ofReal p) ∞ (vilenkinMeasure m) := by
  obtain ⟨f, τ, hτ, hf_mem, hf_ne0, hgt⟩ :=
    exists_gt_mul_vilenkinMeasure_vilenkinPhiRieszLogMax_gt hm hB hp₀ hp₂ hφ_ge hφ_mono hφ_limsup C
  refine ⟨f, hf_mem, hf_ne0, hgt.trans_le ?_⟩
  rw [eLorentzNorm_top_right_eq_iSup_meas_lt _ (ENNReal.ofReal_pos.mpr hp₀).ne'
    ENNReal.ofReal_ne_top, ENNReal.toReal_inv, ENNReal.toReal_ofReal hp₀.le, ← one_div]
  simp_rw [eNorm_eq_self]
  exact le_iSup₂ (f := fun t (_ : 0 < t) ↦ ENNReal.ofReal t *
    vilenkinMeasure m {x | ENNReal.ofReal t < vilenkinPhiRieszLogMax m φ f x} ^ (1 / p)) τ hτ
/-- **Unboundedness of $T_\varphi : H_p(G_m) \to L_{p, \infty}(G_m)$ ($0 < p < 1 / 2$)**:
no real constant `C` bounds `eLorentzNorm (T_φ f) p ∞ μ ≤ ENNReal.ofReal C * ‖f‖_{H_p}` across all
`f ∈ H_p(G_m)`. -/
theorem not_exists_eLorentzNorm_vilenkinPhiRieszLogMax_le {φ : ℕ → ℝ}
    (hφ_ge : ∀ n ≥ 1, 1 ≤ φ n) (hφ_mono : ∀ ⦃a b : ℕ⦄, 1 ≤ a → a ≤ b → φ a ≤ φ b)
    (hφ_limsup : Filter.limsup (fun n : ℕ ↦
      ((((n : ℝ) + 1) ^ (1 / p - 2) /
        (Real.log ((n : ℝ) + 1) * φ n) : ℝ) : EReal)) atTop = ⊤) :
    ¬ ∃ C : ℝ, ∀ f : ℕ → VilenkinGroup m → ℂ, MemVilenkinHardy m p f →
      eLorentzNorm (vilenkinPhiRieszLogMax m φ f) (ENNReal.ofReal p) ∞ (vilenkinMeasure m) ≤
        ENNReal.ofReal C * eVilenkinHardyNorm m p f := by
  rintro ⟨C, hC⟩
  obtain ⟨f, hf, _, hgt⟩ :=
    exists_gt_eLorentzNorm_vilenkinPhiRieszLogMax hm hB hp₀ hp₂ hφ_ge hφ_mono hφ_limsup C
  exact not_le_of_gt hgt (hC f hf)
end SubcriticalDivergence

/-! ### 5. Joint Mixed-Radix Intended-Domain Non-Vacuity Benchmark -/

/-- Joint intended-domain non-vacuity benchmark on the genuinely mixed-radix bounded Vilenkin group
`m_alt k = if Even k then 2 else 3` (`2 ≤ m_alt k ≤ 3`, `m_alt 0 ≠ m_alt 1`), `p = 1 / 4`,
`φ = fun _ ↦ 1`, and `f₀ r = vilenkinIntervalAvg m_alt r (vilenkinChar m_alt 1)`: simultaneously
instantiates weak-type $(H_{1/2}, L_{1/2, \infty})$ boundedness of $R^*$, strong
$(H_{1/2}, L_{1/2})$ boundedness of $\widetilde{R}^*$, strong $(H_{1/4}, L_{1/4})$ boundedness of
$\widetilde{R}_{1/4}^*$, and both critical and subcritical divergence theorems for $T_1 = R^*$. -/
theorem mixedRadix_rieszLogMax_joint_nonvacuity :
    let m_alt : ℕ → ℕ := fun k ↦ if Even k then 2 else 3
    let φ : ℕ → ℝ := fun _ ↦ 1
    (∀ k, 2 ≤ m_alt k) ∧ (∀ k, m_alt k ≤ 3) ∧ m_alt 0 ≠ m_alt 1 ∧
    (∃ f₀ : ℕ → VilenkinGroup m_alt → ℂ,
      MemVilenkinHardy m_alt (1 / 2) f₀ ∧ eVilenkinHardyNorm m_alt (1 / 2) f₀ = 1 ∧
      MemVilenkinHardy m_alt (1 / 4) f₀ ∧ eVilenkinHardyNorm m_alt (1 / 4) f₀ = 1 ∧
      MemLorentz (vilenkinMartingaleRieszLogMax m_alt f₀) (ENNReal.ofReal (1 / 2)) ∞
        (vilenkinMeasure m_alt) ∧
      eLorentzNorm (vilenkinMartingaleRieszLogMax m_alt f₀) (ENNReal.ofReal (1 / 2)) ∞
        (vilenkinMeasure m_alt) ≤
          ENNReal.ofReal (2 * vilenkinWeiszFejerConst 3 ^ 2) *
            eVilenkinHardyNorm m_alt (1 / 2) f₀ ∧
      MemLp (vilenkinWeightedRieszLogMax m_alt f₀) (ENNReal.ofReal (1 / 2))
        (vilenkinMeasure m_alt) ∧
      eLpNorm (vilenkinWeightedRieszLogMax m_alt f₀) (ENNReal.ofReal (1 / 2))
        (vilenkinMeasure m_alt) ≤
          ENNReal.ofReal (vilenkinWeightedRieszLogConst 3) *
            eVilenkinHardyNorm m_alt (1 / 2) f₀ ∧
      MemLp (vilenkinSubcritRieszLogMax m_alt (1 / 4) f₀) (ENNReal.ofReal (1 / 4))
        (vilenkinMeasure m_alt) ∧
      eLpNorm (vilenkinSubcritRieszLogMax m_alt (1 / 4) f₀) (ENNReal.ofReal (1 / 4))
        (vilenkinMeasure m_alt) ≤
          ENNReal.ofReal (vilenkinSubcritRieszLogConst (1 / 4) 3) *
            eVilenkinHardyNorm m_alt (1 / 4) f₀) ∧
    (¬ ∃ C : ℝ, ∀ f : ℕ → VilenkinGroup m_alt → ℂ, MemVilenkinHardy m_alt (1 / 2) f →
      eLpNorm (vilenkinPhiRieszLogMax m_alt φ f) (ENNReal.ofReal (1 / 2))
        (vilenkinMeasure m_alt) ≤ ENNReal.ofReal C * eVilenkinHardyNorm m_alt (1 / 2) f) ∧
    (¬ ∃ C : ℝ, ∀ f : ℕ → VilenkinGroup m_alt → ℂ, MemVilenkinHardy m_alt (1 / 4) f →
      eLorentzNorm (vilenkinPhiRieszLogMax m_alt φ f) (ENNReal.ofReal (1 / 4)) ∞
        (vilenkinMeasure m_alt) ≤ ENNReal.ofReal C * eVilenkinHardyNorm m_alt (1 / 4) f) := by
  intro m_alt φ
  have hm_alt : ∀ k, 2 ≤ m_alt k := fun k ↦ by dsimp only [m_alt]; split_ifs <;> omega
  have hB_alt : ∀ k, m_alt k ≤ 3 := fun k ↦ by dsimp only [m_alt]; split_ifs <;> omega
  have : ∀ k, NeZero (m_alt k) := fun k ↦ ⟨by have := hm_alt k; omega⟩
  let ψ₁ : VilenkinGroup m_alt → ℂ := vilenkinChar m_alt 1
  let f₀ : ℕ → VilenkinGroup m_alt → ℂ := fun r ↦ vilenkinIntervalAvg m_alt r ψ₁
  have hatom : ∀ {q : ℝ}, 0 < q → IsMeanZeroVilenkinAtom m_alt q ψ₁ := fun _ ↦ by
    rw [isMeanZeroVilenkinAtom_iff]; refine ⟨measurable_vilenkinChar m_alt 1, 0, 0, ?_, ?_, ?_⟩
    · intro x hx; rw [vilenkinInterval_zero] at hx; exact (hx (Set.mem_univ x)).elim
    · rw [vilenkinInterval_zero, Measure.restrict_univ]
      simpa [ψ₁] using integral_vilenkinChar hm_alt 1
    · intro x; rw [vilenkinModulus_zero, Nat.cast_one, Real.one_rpow, norm_vilenkinChar]
  have hnorm_eq1 : ∀ {q : ℝ}, 0 < q → eVilenkinHardyNorm m_alt q f₀ = 1 := fun {q} hq ↦ by
    refine le_antisymm
      (eVilenkinHardyNorm_vilenkinIntervalAvg_le_one_of_isMeanZeroVilenkinAtom m_alt hq (hatom hq))
      ?_
    have hM1 : 1 < vilenkinModulus m_alt 1 := by
      rw [vilenkinModulus_succ, vilenkinModulus_zero]; have := hm_alt 0; omega
    have hf₀_1 : ∀ x, f₀ 1 x = ψ₁ x := fun x ↦ by
      dsimp only [f₀]; rw [← vilenkinPartialSum_vilenkinModulus_eq_vilenkinIntervalAvg 1
        (hatom hq).integrable x, vilenkinPartialSum_def]
      have hcoeff : ∀ k : ℕ, vilenkinFourierCoeff m_alt ψ₁ k = if 1 = k then 1 else 0 := fun k ↦ by
        rw [vilenkinFourierCoeff_def]; exact integral_vilenkinChar_mul_star hm_alt 1 k
      simp_rw [hcoeff, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr hM1)]
    have hconst1 : eLpNorm (fun _ : VilenkinGroup m_alt ↦ (1 : ℝ≥0∞)) (ENNReal.ofReal q)
        (vilenkinMeasure m_alt) = 1 := by
      rw [eLpNorm_const _ (ENNReal.ofReal_pos.mpr hq).ne' (NeZero.ne (vilenkinMeasure m_alt)),
        eNorm_eq_self, measure_univ, ENNReal.one_rpow, mul_one]
    rw [eVilenkinHardyNorm_def, ← hconst1]
    refine eLpNorm_mono_eNorm aestronglyMeasurable_const fun x ↦ ?_
    rw [eNorm_eq_self, eNorm_eq_self]
    have h1 := le_vilenkinMartingaleMax f₀ 1 x
    rwa [hf₀_1 x, ← ofReal_norm, norm_vilenkinChar, ENNReal.ofReal_one] at h1
  have hf₀_half : MemVilenkinHardy m_alt (1 / 2) f₀ :=
    memVilenkinHardy_vilenkinIntervalAvg_of_isMeanZeroVilenkinAtom m_alt (by norm_num)
      (hatom (by norm_num))
  have hf₀_quarter : MemVilenkinHardy m_alt (1 / 4) f₀ :=
    memVilenkinHardy_vilenkinIntervalAvg_of_isMeanZeroVilenkinAtom m_alt (by norm_num)
      (hatom (by norm_num))
  have hlimsup_crit : Filter.limsup
      (fun n : ℕ ↦ ((Real.log ((n : ℝ) + 1) / φ n : ℝ) : EReal)) atTop = ⊤ :=
    ereal_limsup_eq_top_of_forall_exists_ge fun K N₀ ↦ by
      let n : ℕ := max N₀ ⌈Real.exp K⌉₊
      refine ⟨n, le_max_left _ _, ?_⟩; dsimp only [φ]; rw [div_one]
      have h1 : Real.exp K ≤ (⌈Real.exp K⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈Real.exp K⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right _ _
      exact (Real.log_exp K).symm.trans_le (Real.log_le_log (Real.exp_pos K) (by linarith))
  have hlimsup_subcrit : Filter.limsup (fun n : ℕ ↦
      ((((n : ℝ) + 1) ^ (1 / (1 / 4 : ℝ) - 2) /
        (Real.log ((n : ℝ) + 1) * φ n) : ℝ) : EReal)) atTop = ⊤ :=
    ereal_limsup_eq_top_of_forall_exists_ge fun K N₀ ↦ by
      let n : ℕ := max (max N₀ 1) ⌈max K 0⌉₊
      refine ⟨n, (le_max_left N₀ 1).trans (le_max_left _ _), ?_⟩
      dsimp only [φ]; rw [mul_one, show (1 / (1 / 4 : ℝ) - 2) = 2 by norm_num, Real.rpow_two]
      have hn1 : 1 ≤ n := (le_max_right N₀ 1).trans (le_max_left _ _)
      have hlog_pos : 0 < Real.log ((n : ℝ) + 1) :=
        Real.log_pos (by linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn1])
      have hlog_le : Real.log ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
        linarith [Real.log_le_sub_one_of_pos (show 0 < (n : ℝ) + 1 by positivity)]
      have hdiv_ge : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 / Real.log ((n : ℝ) + 1) := by
        rw [le_div_iff₀ hlog_pos, sq]; exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
      have h2 : max K 0 ≤ (⌈max K 0⌉₊ : ℝ) := Nat.le_ceil _
      have h3 : (⌈max K 0⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right _ _
      exact (by linarith [le_max_left K 0] : K ≤ (n : ℝ) + 1).trans hdiv_ge
  refine ⟨hm_alt, hB_alt, by decide,
    ⟨f₀, hf₀_half, hnorm_eq1 (by norm_num), hf₀_quarter, hnorm_eq1 (by norm_num),
      memLorentz_vilenkinMartingaleRieszLogMax hm_alt hB_alt hf₀_half,
      eLorentzNorm_vilenkinMartingaleRieszLogMax_le hm_alt hB_alt hf₀_half,
      memLp_vilenkinWeightedRieszLogMax hm_alt hB_alt hf₀_half,
      eLpNorm_vilenkinWeightedRieszLogMax_le hm_alt hB_alt hf₀_half,
      memLp_vilenkinSubcritRieszLogMax hm_alt hB_alt (by norm_num) (by norm_num) hf₀_quarter,
      eLpNorm_vilenkinSubcritRieszLogMax_le hm_alt hB_alt (by norm_num) (by norm_num) hf₀_quarter⟩,
    not_exists_eLpNorm_vilenkinPhiRieszLogMax_half_le hm_alt hB_alt
      (fun _ _ ↦ le_rfl) (fun _ _ _ _ ↦ le_rfl) hlimsup_crit,
    not_exists_eLorentzNorm_vilenkinPhiRieszLogMax_le hm_alt hB_alt (by norm_num) (by norm_num)
      (fun _ _ ↦ le_rfl) (fun _ _ _ _ ↦ le_rfl) hlimsup_subcrit⟩
end Papers.arxiv_1410_7975
