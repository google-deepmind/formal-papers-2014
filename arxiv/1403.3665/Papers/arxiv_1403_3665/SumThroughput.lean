module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Sun, Gang Zhu, Chao Shen, Xuan Li,
   Zhangdui Zhong, "A Low-Complexity Algorithm for Throughput Maximization in Wireless Powered
   Communication Networks", arXiv:1403.3665 (v1), https://arxiv.org/abs/1403.3665. Original
   paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1403_3665.SystemModel

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Sum-Throughput Maximization in SISO WPCNs

This module formalizes Section III-A ("Time Allocation for Sum-Throughput Maximization",
`IGBSG_V7.tex:133-186`) of `arXiv:1403.3665v1`, establishing the joint concavity of the
sum-throughput objective, the Jensen-inequality inner uplink reduction and equal-SNR optimality
condition, the strict concavity of the single-variable reduced problem, the existence and
uniqueness of the Lambert-type parameter $z^* > 1$ solving $z^* \ln z^* - z^* + 1 = A$, and the
closed-form global optimality and uniqueness of Lemma 1.

## Main declarations

- `sumThroughput`: total uplink throughput $\sum_{i=1}^K R(\gamma_i, \tau_0, \tau_i)$.
- `concaveOn_sumThroughput`: joint concavity of `sumThroughput` on `TimeSimplex K`.
- `reducedSumThroughput`: single-variable reduced objective
  $f(\tau_0) = (1 - \tau_0) \log_2(1 + A \tau_0 / (1 - \tau_0))$.
- `sumThroughput_le_reduced`, `sumThroughput_eq_reduced_iff`, and `equal_snr_at_inner_opt`:
  Jensen's inequality inner upper bound and equal-SNR characterization.
- `strictConcaveOn_reducedSumThroughput`: strict concavity of `reducedSumThroughput A` on $[0, 1]$.
- `existsUnique_lambertZ` and `lambertZParam`: unique solution $z^* > 1$ to
  $z \ln z - z + 1 = A$.
- `optSumTimeZero`, `optSumTimeUser`, `sumThroughput_global_opt`, `sumThroughput_unique_opt`,
  and `signalThroughput_sum_le_opt`: closed-form optimal time allocation and global optimality
  (Lemma 1).

## Source correspondence

- `IGBSG_V7.tex:133-186` (Section III-A, Problem (6), Lemma 1, Eqs. (6)–(11), Remark 1)
-/

public section

namespace Papers.arxiv_1403_3665

open scoped BigOperators

/-- Total uplink sum-throughput $\sum_{i=1}^K R(\gamma_i, \tau_0, \tau_i)$ in bps/Hz
(`IGBSG_V7.tex:137-138`, `IGBSG_V7.tex:160`). -/
@[expose] noncomputable def sumThroughput {K : ℕ} (γ : Fin K → ℝ) (τ₀ : ℝ)
    (τ : Fin K → ℝ) : ℝ :=
  ∑ i : Fin K, userThroughput (γ i) τ₀ (τ i)

theorem sumThroughput_def {K : ℕ} (γ : Fin K → ℝ) (τ₀ : ℝ) (τ : Fin K → ℝ) :
    sumThroughput γ τ₀ τ = ∑ i : Fin K, userThroughput (γ i) τ₀ (τ i) := rfl

@[simp]
theorem sumThroughput_zero_left {K : ℕ} (γ : Fin K → ℝ) (τ : Fin K → ℝ) :
    sumThroughput γ 0 τ = 0 := by
  simp [sumThroughput_def]

@[simp]
theorem sumThroughput_zero_right {K : ℕ} (γ : Fin K → ℝ) (τ₀ : ℝ) :
    sumThroughput γ τ₀ 0 = 0 := by
  simp [sumThroughput_def]

/-- Nonnegativity of `sumThroughput` when $\gamma_i \ge 0$, $\tau_0 \ge 0$, and
$\tau_i \ge 0$. -/
theorem sumThroughput_nonneg {K : ℕ} {γ : Fin K → ℝ} {τ₀ : ℝ} {τ : Fin K → ℝ}
    (hγ : ∀ i, 0 ≤ γ i) (hτ₀ : 0 ≤ τ₀) (hτ : ∀ i, 0 ≤ τ i) :
    0 ≤ sumThroughput γ τ₀ τ :=
  Finset.sum_nonneg fun i _ ↦ userThroughput_nonneg (hγ i) hτ₀ (hτ i)

/-- Joint concavity of the sum-throughput objective $(\tau_0, \bm{\tau}) \mapsto
\sum_{i=1}^K R(\gamma_i, \tau_0, \tau_i)$ on `TimeSimplex K` when $\gamma_i \ge 0$
(Problem (6) convexity in Lemma 1, `IGBSG_V7.tex:135-145`, `IGBSG_V7.tex:155`). -/
theorem concaveOn_sumThroughput {K : ℕ} {γ : Fin K → ℝ} (hγ : ∀ i, 0 ≤ γ i) :
    ConcaveOn ℝ (TimeSimplex K) (fun p : ℝ × (Fin K → ℝ) ↦ sumThroughput γ p.1 p.2) := by
  refine ⟨convex_timeSimplex K, fun ⟨x1, x2⟩ hx ⟨y1, y2⟩ hy a b ha hb hab ↦ ?_⟩
  simp only [sumThroughput_def, Prod.smul_mk, Prod.mk_add_mk, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hxi : (x1, x2 i) ∈ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) := ⟨hx.1, hx.2.1 i⟩
  have hyi : (y1, y2 i) ∈ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) := ⟨hy.1, hy.2.1 i⟩
  simpa only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] using
    (concaveOn_userThroughput (hγ i)).2 hxi hyi ha hb hab

/-- Single-variable reduced sum-throughput function
$f(\tau_0) = R(A, \tau_0, 1 - \tau_0) = (1 - \tau_0) \log_2(1 + A \tau_0 / (1 - \tau_0))$
for $A = \sum_{i=1}^K \gamma_i$ (`IGBSG_V7.tex:176-179`). At $\tau_0 = 0$ and $\tau_0 = 1$,
this evaluates to $0$. -/
@[expose] noncomputable def reducedSumThroughput (A τ₀ : ℝ) : ℝ :=
  userThroughput A τ₀ (1 - τ₀)

theorem reducedSumThroughput_def (A τ₀ : ℝ) :
    reducedSumThroughput A τ₀ = userThroughput A τ₀ (1 - τ₀) := rfl

theorem reducedSumThroughput_eq (A τ₀ : ℝ) :
    reducedSumThroughput A τ₀ = (1 - τ₀) * Real.logb 2 (1 + A * τ₀ / (1 - τ₀)) := rfl

@[simp]
theorem reducedSumThroughput_zero (A : ℝ) : reducedSumThroughput A 0 = 0 := by
  simp [reducedSumThroughput_def]

@[simp]
theorem reducedSumThroughput_one (A : ℝ) : reducedSumThroughput A 1 = 0 := by
  simp [reducedSumThroughput_def]

/-- Nonnegativity of `reducedSumThroughput A τ₀` for $A \ge 0$ and $\tau_0 \in [0, 1]$. -/
theorem reducedSumThroughput_nonneg {A τ₀ : ℝ} (hA : 0 ≤ A) (hτ₀ : 0 ≤ τ₀) (hτ₁ : τ₀ ≤ 1) :
    0 ≤ reducedSumThroughput A τ₀ :=
  userThroughput_nonneg hA hτ₀ (sub_nonneg.mpr hτ₁)

/-- Strict positivity of `reducedSumThroughput A τ₀` for $A > 0$ and $\tau_0 \in (0, 1)$. -/
theorem reducedSumThroughput_pos {A τ₀ : ℝ} (hA : 0 < A) (hτ₀ : 0 < τ₀) (hτ₁ : τ₀ < 1) :
    0 < reducedSumThroughput A τ₀ :=
  userThroughput_pos hA hτ₀ (sub_pos.mpr hτ₁)

/-- Equality in Jensen's inequality for a strictly concave function on $[0, \infty)$ with strictly
positive weights forces all points to coincide with their weighted average. -/
private theorem strictConcave_sum_eq_all_eq {K : ℕ} {f : ℝ → ℝ}
    (hf : StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) f) {w x : Fin K → ℝ}
    (hw : ∀ i, 0 < w i) (hw_sum : ∑ i : Fin K, w i = 1) (hx : ∀ i, 0 ≤ x i)
    (heq : ∑ i : Fin K, w i * f (x i) = f (∑ i : Fin K, w i * x i)) (i : Fin K) :
    x i = ∑ j : Fin K, w j * x j := by
  by_contra hne
  set xbar : ℝ := ∑ j : Fin K, w j * x j
  have hwi_lt_one : w i < 1 := by
    by_contra hge
    have hle : w i ≤ 1 := hw_sum ▸
      Finset.single_le_sum (fun j _ ↦ (hw j).le) (Finset.mem_univ i)
    have hwi1 : w i = 1 := le_antisymm hle (not_lt.mp hge)
    have hsplit := Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)
    have hrest : ∑ j ∈ Finset.univ.erase i, w j * x j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hle0 := Finset.single_le_sum (fun k _ ↦ (hw k).le) hj
      have hwj0 : w j = 0 := by linarith [hw j]
      simp [hwj0]
    have hsplit2 := Finset.add_sum_erase Finset.univ (fun j ↦ w j * x j) (Finset.mem_univ i)
    rw [hwi1, one_mul, hrest, add_zero] at hsplit2
    exact hne hsplit2
  set rem : ℝ := 1 - w i
  have hrem_pos : 0 < rem := sub_pos.mpr hwi_lt_one
  have hrem_sum : ∑ j ∈ Finset.univ.erase i, w j = rem := by
    have hsplit := Finset.add_sum_erase Finset.univ w (Finset.mem_univ i); linarith
  set y : ℝ := (∑ j ∈ Finset.univ.erase i, w j * x j) / rem
  have hy_nonneg : 0 ≤ y := div_nonneg
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw j).le (hx j)) hrem_pos.le
  have hxbar_comb : w i * x i + rem * y = xbar := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ w j * x j) (Finset.mem_univ i)
    simp only [y, xbar, mul_div_cancel₀ _ hrem_pos.ne']; linarith
  have hxy_ne : x i ≠ y := fun hxy ↦ hne (by rw [← hxbar_comb, ← hxy]; ring)
  have hsc := hf.2 (hx i) hy_nonneg hxy_ne (hw i) hrem_pos (by simp [rem])
  simp only [smul_eq_mul, hxbar_comb] at hsc
  have hjensen_rem : ∑ j ∈ Finset.univ.erase i, (w j / rem) * f (x j) ≤
      f (∑ j ∈ Finset.univ.erase i, (w j / rem) * x j) := by
    refine hf.concaveOn.le_map_sum (fun j _ ↦ div_nonneg (hw j).le hrem_pos.le) ?_
      (fun j _ ↦ hx j)
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, hrem_sum, mul_inv_cancel₀ hrem_pos.ne']
  have hrem_le : ∑ j ∈ Finset.univ.erase i, w j * f (x j) ≤ rem * f y := by
    have h1 := mul_le_mul_of_nonneg_left hjensen_rem hrem_pos.le
    have hsum1 : rem * ∑ j ∈ Finset.univ.erase i, (w j / rem) * f (x j) =
        ∑ j ∈ Finset.univ.erase i, w j * f (x j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; field_simp [hrem_pos.ne']
    have hsum2 : ∑ j ∈ Finset.univ.erase i, (w j / rem) * x j = y := by
      simp only [y, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rwa [hsum1, hsum2] at h1
  have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ w j * f (x j)) (Finset.mem_univ i)
  linarith

/-- Combined Jensen upper bound and equality characterization for fixed $\tau_0 \in (0, 1)$. -/
private theorem sumThroughput_reduced_bound_aux {K : ℕ} [Nonempty (Fin K)] {γ : Fin K → ℝ}
    (hγ : ∀ i, 0 < γ i) {A τ₀ : ℝ} (hA : A = ∑ i : Fin K, γ i)
    (hτ₀ : 0 < τ₀) (hτ₁ : τ₀ < 1) {τ : Fin K → ℝ} (hτ : τ ∈ ulSimplex K τ₀) :
    sumThroughput γ τ₀ τ ≤ reducedSumThroughput A τ₀ ∧
      (sumThroughput γ τ₀ τ = reducedSumThroughput A τ₀ ↔
        ∀ i, τ i = (γ i / A) * (1 - τ₀)) := by
  have hA_pos : 0 < A := hA ▸ Finset.sum_pos (fun i _ ↦ hγ i) Finset.univ_nonempty
  have hrem_pos : 0 < 1 - τ₀ := sub_pos.mpr hτ₁
  set f : ℝ → ℝ := fun t ↦ Real.logb 2 (1 + t)
  have hf_sc : StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) f := by
    simpa [f] using strictConcaveOn_logb_one_add_mul zero_lt_one
  have hf_mono : StrictMonoOn f (Set.Ici (0 : ℝ)) := fun a ha b _ hab ↦
    Real.logb_lt_logb (by norm_num) (by linarith [show 0 ≤ a from ha]) (by linarith)
  set w : Fin K → ℝ := fun i ↦ τ i / (1 - τ₀)
  set x : Fin K → ℝ := fun i ↦ if τ i = 0 then 0 else γ i * τ₀ / τ i
  have hw_nonneg : ∀ i, 0 ≤ w i := fun i ↦ div_nonneg (hτ.1 i).1 hrem_pos.le
  have hx_nonneg : ∀ i, 0 ≤ x i := fun i ↦ by
    simp only [x]; split_ifs
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (hγ i).le hτ₀.le) (hτ.1 i).1
  have hsum_eq : sumThroughput γ τ₀ τ = (1 - τ₀) * ∑ i : Fin K, w i * f (x i) := by
    simp only [sumThroughput_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases (hτ.1 i).1.eq_or_lt with h0 | hpos
    · simp [userThroughput_def, w, ← h0]
    · simp only [userThroughput_def, w, x, hpos.ne', ↓reduceIte, f]; field_simp [hrem_pos.ne']
  have hwx_term : ∀ i, w i * x i ≤ γ i * τ₀ / (1 - τ₀) := by
    intro i; rcases (hτ.1 i).1.eq_or_lt with h0 | hpos
    · simp only [w, x, ← h0, ↓reduceIte, zero_div, mul_zero]
      exact div_nonneg (mul_nonneg (hγ i).le hτ₀.le) hrem_pos.le
    · exact (by simp only [w, x, hpos.ne', ↓reduceIte]; field_simp [hrem_pos.ne', hpos.ne'] :
        w i * x i = γ i * τ₀ / (1 - τ₀)).le
  have hwx_sum_le : ∑ i : Fin K, w i * x i ≤ A * τ₀ / (1 - τ₀) := by
    calc
      ∑ i : Fin K, w i * x i ≤ ∑ i : Fin K, γ i * τ₀ / (1 - τ₀) :=
        Finset.sum_le_sum fun i _ ↦ hwx_term i
      _ = A * τ₀ / (1 - τ₀) := by simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← hA]
  set W : ℝ := ∑ i : Fin K, w i
  have hW_nonneg : 0 ≤ W := Finset.sum_nonneg fun i _ ↦ hw_nonneg i
  have hW_le_one : W ≤ 1 := by
    simp only [W, w, div_eq_mul_inv, ← Finset.sum_mul]; exact (div_le_one hrem_pos).mpr hτ.2
  have hred_eq : reducedSumThroughput A τ₀ = (1 - τ₀) * f (A * τ₀ / (1 - τ₀)) := rfl
  have hred_pos : 0 < reducedSumThroughput A τ₀ := reducedSumThroughput_pos hA_pos hτ₀ hτ₁
  rcases hW_nonneg.eq_or_lt with hW0 | hW_pos
  · have hw0 : ∀ i, w i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hw_nonneg j).mp hW0.symm i (Finset.mem_univ i)
    have hτ0 : ∀ i, τ i = 0 := fun i ↦ by
      have hwi := hw0 i; simp only [w, div_eq_zero_iff, hrem_pos.ne', or_false] at hwi; exact hwi
    have hsum0 : sumThroughput γ τ₀ τ = 0 := by simp [sumThroughput_def, hτ0]
    refine ⟨by linarith, ⟨fun heq ↦ by linarith, fun hall ↦ ?_⟩⟩
    obtain ⟨i₀⟩ := ‹Nonempty (Fin K)›
    linarith [hall i₀, hτ0 i₀, mul_pos (div_pos (hγ i₀) hA_pos) hrem_pos]
  · set p : Fin K → ℝ := fun i ↦ w i / W
    have hp_sum : ∑ i : Fin K, p i = 1 := by
      simp only [p, div_eq_mul_inv, ← Finset.sum_mul, W, mul_inv_cancel₀ hW_pos.ne']
    have hjensen1 : ∑ i : Fin K, p i * f (x i) ≤ f (∑ i : Fin K, p i * x i) :=
      hf_sc.concaveOn.le_map_sum (fun i _ ↦ div_nonneg (hw_nonneg i) hW_pos.le) hp_sum
        (fun i _ ↦ hx_nonneg i)
    set y : ℝ := (∑ i : Fin K, w i * x i) / W
    have hy_nonneg : 0 ≤ y := div_nonneg
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw_nonneg i) (hx_nonneg i)) hW_pos.le
    have hpx_eq : ∑ i : Fin K, p i * x i = y := by
      simp only [p, y, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hstep1 : ∑ i : Fin K, w i * f (x i) ≤ W * f y := by
      have h1 := mul_le_mul_of_nonneg_left hjensen1 hW_pos.le
      have hlhs : W * ∑ i : Fin K, p i * f (x i) = ∑ i : Fin K, w i * f (x i) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [p]; field_simp [hW_pos.ne']
      rwa [hlhs, hpx_eq] at h1
    have hWy : W * y = ∑ i : Fin K, w i * x i := mul_div_cancel₀ _ hW_pos.ne'
    have hstep2 : W * f y ≤ f (∑ i : Fin K, w i * x i) := by
      have hconc := hf_sc.concaveOn.2 hy_nonneg (le_rfl : (0 : ℝ) ≤ 0) hW_pos.le
        (sub_nonneg.mpr hW_le_one) (add_sub_cancel W 1)
      have hf0 : f 0 = 0 := by simp [f]
      simpa only [smul_eq_mul, hf0, mul_zero, add_zero, hWy] using hconc
    have hstep3 : f (∑ i : Fin K, w i * x i) ≤ f (A * τ₀ / (1 - τ₀)) :=
      hf_mono.monotoneOn
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw_nonneg i) (hx_nonneg i))
        (div_nonneg (mul_nonneg hA_pos.le hτ₀.le) hrem_pos.le) hwx_sum_le
    have hle : sumThroughput γ τ₀ τ ≤ reducedSumThroughput A τ₀ := by
      rw [hsum_eq, hred_eq]
      exact mul_le_mul_of_nonneg_left (le_trans (le_trans hstep1 hstep2) hstep3) hrem_pos.le
    refine ⟨hle, ⟨fun heq ↦ ?_, fun hall ↦ ?_⟩⟩
    · have hchain_eq : ∑ i : Fin K, w i * f (x i) = f (A * τ₀ / (1 - τ₀)) := by
        rw [hsum_eq, hred_eq] at heq; exact mul_left_cancel₀ hrem_pos.ne' heq
      have hwx_eq : ∑ i : Fin K, w i * x i = A * τ₀ / (1 - τ₀) :=
        hf_mono.injOn
          (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw_nonneg i) (hx_nonneg i))
          (div_nonneg (mul_nonneg hA_pos.le hτ₀.le) hrem_pos.le) (by linarith)
      have hτ_pos : ∀ i, 0 < τ i := by
        intro i; by_contra hle0
        have h0 : τ i = 0 := le_antisymm (not_lt.mp hle0) (hτ.1 i).1
        have hlt_i : w i * x i < γ i * τ₀ / (1 - τ₀) := by
          simp only [w, x, h0, ↓reduceIte, zero_div, mul_zero]
          exact div_pos (mul_pos (hγ i) hτ₀) hrem_pos
        have hsum_lt := Finset.sum_lt_sum (fun j _ ↦ hwx_term j) ⟨i, Finset.mem_univ i, hlt_i⟩
        have hrhs : ∑ j : Fin K, γ j * τ₀ / (1 - τ₀) = A * τ₀ / (1 - τ₀) := by
          simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← hA]
        linarith
      have hy_pos : 0 < y :=
        pos_of_mul_pos_right (by rw [hWy, hwx_eq]; exact div_pos (mul_pos hA_pos hτ₀) hrem_pos)
          hW_pos.le
      have hW_eq_one : W = 1 := by
        by_contra hW_ne
        have hsc0 := hf_sc.2 hy_nonneg (le_rfl : (0 : ℝ) ≤ 0) hy_pos.ne' hW_pos
          (sub_pos.mpr (lt_of_le_of_ne hW_le_one hW_ne)) (add_sub_cancel W 1)
        have hf0 : f 0 = 0 := by simp [f]
        simp only [smul_eq_mul, hf0, mul_zero, add_zero, hWy] at hsc0; linarith
      intro i
      have hxi_eq := strictConcave_sum_eq_all_eq hf_sc
        (fun j ↦ div_pos (hτ_pos j) hrem_pos) hW_eq_one hx_nonneg (by linarith [hstep2]) i
      rw [hwx_eq] at hxi_eq; simp only [x, (hτ_pos i).ne', ↓reduceIte] at hxi_eq
      have hcross := (div_eq_div_iff (hτ_pos i).ne' hrem_pos.ne').mp hxi_eq
      have hcross2 : γ i * (1 - τ₀) = A * τ i := mul_right_cancel₀ hτ₀.ne' (by linarith)
      field_simp [hA_pos.ne']; linarith
    · simp only [sumThroughput_def, reducedSumThroughput_def, userThroughput_def]
      have hsub_eq : 1 - τ₀ = ∑ i : Fin K, (γ i / A) * (1 - τ₀) := by
        simp_rw [← Finset.sum_mul, div_eq_mul_inv, ← Finset.sum_mul, ← hA,
          mul_inv_cancel₀ hA_pos.ne', one_mul]
      calc
        ∑ i : Fin K, τ i * Real.logb 2 (1 + γ i * τ₀ / τ i)
          = ∑ i : Fin K, ((γ i / A) * (1 - τ₀)) * Real.logb 2 (1 + A * τ₀ / (1 - τ₀)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hall i]
            have hsnr : γ i * τ₀ / ((γ i / A) * (1 - τ₀)) = A * τ₀ / (1 - τ₀) := by
              field_simp [(hγ i).ne', hA_pos.ne', hrem_pos.ne']
            rw [hsnr]
        _ = (1 - τ₀) * Real.logb 2 (1 + A * τ₀ / (1 - τ₀)) := by rw [← Finset.sum_mul, ← hsub_eq]

/-- Jensen's inequality upper bound on the inner uplink sum-throughput maximization for a fixed
downlink WPT time $\tau_0 \in (0, 1)$ (`IGBSG_V7.tex:157-179`). -/
theorem sumThroughput_le_reduced {K : ℕ} [Nonempty (Fin K)] {γ : Fin K → ℝ}
    (hγ : ∀ i, 0 < γ i) {A τ₀ : ℝ} (hA : A = ∑ i : Fin K, γ i)
    (hτ₀ : 0 < τ₀) (hτ₁ : τ₀ < 1) {τ : Fin K → ℝ} (hτ : τ ∈ ulSimplex K τ₀) :
    sumThroughput γ τ₀ τ ≤ reducedSumThroughput A τ₀ :=
  (sumThroughput_reduced_bound_aux hγ hA hτ₀ hτ₁ hτ).1

/-- Equality characterization in the inner uplink sum-throughput maximization for
$\tau_0 \in (0, 1)$: the Jensen upper bound `reducedSumThroughput A τ₀` is attained if and only
if $\tau_i = (\gamma_i / A)(1 - \tau_0)$ for every user $i$ (`IGBSG_V7.tex:167-174`). -/
theorem sumThroughput_eq_reduced_iff {K : ℕ} [Nonempty (Fin K)] {γ : Fin K → ℝ}
    (hγ : ∀ i, 0 < γ i) {A τ₀ : ℝ} (hA : A = ∑ i : Fin K, γ i)
    (hτ₀ : 0 < τ₀) (hτ₁ : τ₀ < 1) {τ : Fin K → ℝ} (hτ : τ ∈ ulSimplex K τ₀) :
    sumThroughput γ τ₀ τ = reducedSumThroughput A τ₀ ↔
      ∀ i, τ i = (γ i / A) * (1 - τ₀) :=
  (sumThroughput_reduced_bound_aux hγ hA hτ₀ hτ₁ hτ).2

/-- At the inner optimal uplink allocation $\tau_i^* = (\gamma_i / A)(1 - \tau_0)$, every user
achieves equal effective SNR $\gamma_i \tau_0 / \tau_i^* = A \tau_0 / (1 - \tau_0)$
(Remark 1, `IGBSG_V7.tex:169-174`, `IGBSG_V7.tex:182-184`). -/
theorem equal_snr_at_inner_opt {K : ℕ} {γ : Fin K → ℝ} (hγ : ∀ i, 0 < γ i)
    {A τ₀ : ℝ} (hA : A = ∑ i : Fin K, γ i) (hτ₁ : τ₀ < 1)
    {τ : Fin K → ℝ} (hτ : ∀ i, τ i = (γ i / A) * (1 - τ₀)) (i : Fin K) :
    γ i * τ₀ / τ i = A * τ₀ / (1 - τ₀) := by
  have : Nonempty (Fin K) := ⟨i⟩
  have hA_pos : 0 < A := hA ▸ Finset.sum_pos (fun j _ ↦ hγ j) Finset.univ_nonempty
  have hrem_pos : 0 < 1 - τ₀ := sub_pos.mpr hτ₁
  rw [hτ i]; field_simp [(hγ i).ne', hA_pos.ne', hrem_pos.ne']

/-- Ordered strict concavity step for `reducedSumThroughput A` on $[0, 1]$ with $t_1 < t_2$. -/
private theorem strictConcaveOn_reducedSumThroughput_ordered {A t₁ t₂ a b : ℝ} (hA : 0 < A)
    (ht₁₀ : 0 ≤ t₁) (ht₂₁ : t₁ < t₂) (ht₂_le : t₂ ≤ 1)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    a * reducedSumThroughput A t₁ + b * reducedSumThroughput A t₂ <
      reducedSumThroughput A (a * t₁ + b * t₂) := by
  have hb_eq : b = 1 - a := by linarith
  have ha₁ : a < 1 := by linarith
  rcases ht₁₀.eq_or_lt with rfl | ht₁_pos
  · simp only [reducedSumThroughput_zero, mul_zero, zero_add]
    rcases ht₂_le.eq_or_lt with rfl | ht₂_lt
    · simp only [reducedSumThroughput_one, mul_zero]
      exact reducedSumThroughput_pos hA (by linarith) (by linarith)
    · have hsmul : b * reducedSumThroughput A t₂ =
          userThroughput A (b * t₂) (b * (1 - t₂)) := by
        rw [reducedSumThroughput_def, userThroughput_smul A hb.le t₂ (1 - t₂)]
      rw [hsmul, reducedSumThroughput_def]
      exact strictMonoOn_userThroughput_right hA (mul_pos hb ht₂₁)
        (mul_nonneg hb.le (sub_nonneg.mpr ht₂_lt.le))
        (sub_nonneg.mpr (by nlinarith)) (by nlinarith)
  · rcases ht₂_le.eq_or_lt with rfl | ht₂_lt
    · simp only [reducedSumThroughput_one, mul_zero, add_zero]
      have hsmul : a * reducedSumThroughput A t₁ =
          userThroughput A (a * t₁) (a * (1 - t₁)) := by
        rw [reducedSumThroughput_def, userThroughput_smul A ha.le t₁ (1 - t₁)]
      have hrem : 1 - (a * t₁ + b * 1) = a * (1 - t₁) := by linarith
      rw [hsmul, reducedSumThroughput_def, hrem]
      exact strictMonoOn_userThroughput_left hA (mul_pos ha (sub_pos.mpr ht₂₁))
        (mul_nonneg ha.le ht₁_pos.le)
        (add_nonneg (mul_nonneg ha.le ht₁_pos.le) (mul_nonneg hb.le zero_le_one)) (by linarith)
    · have hnonray : t₁ * (1 - t₂) ≠ t₂ * (1 - t₁) := fun h ↦ by linarith
      have hseg := strictConcaveOn_userThroughput_segment hA ht₁_pos
        (sub_pos.mpr (lt_trans ht₂₁ ht₂_lt)) (lt_trans ht₁_pos ht₂₁) (sub_pos.mpr ht₂_lt)
        hnonray ha ha₁
      have hrem : 1 - (a * t₁ + (1 - a) * t₂) = a * (1 - t₁) + (1 - a) * (1 - t₂) := by ring
      simpa only [reducedSumThroughput_def, hb_eq, hrem] using hseg

/-- Strict concavity of the reduced single-variable objective
$\tau_0 \mapsto (1 - \tau_0) \log_2(1 + A \tau_0 / (1 - \tau_0))$ on $[0, 1]$ for $A > 0$
(`IGBSG_V7.tex:176-180`). -/
theorem strictConcaveOn_reducedSumThroughput {A : ℝ} (hA : 0 < A) :
    StrictConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (reducedSumThroughput A) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact strictConcaveOn_reducedSumThroughput_ordered hA hx.1 hlt hy.2 ha hb hab
  · exact absurd rfl hxy
  · have h := strictConcaveOn_reducedSumThroughput_ordered hA hy.1 hgt hx.2 hb ha (by linarith)
    rw [add_comm (a * x) (b * y),
      add_comm (a * reducedSumThroughput A x) (b * reducedSumThroughput A y)]
    exact h

/-- Existence and uniqueness of the Lambert-type parameter $z^* > 1$ satisfying
$z^* \ln z^* - z^* + 1 = A$ for any $A > 0$ (Lemma 1, `IGBSG_V7.tex:150`). -/
theorem existsUnique_lambertZ {A : ℝ} (hA : 0 < A) :
    ∃! z : ℝ, 1 < z ∧ z * Real.log z - z + 1 = A := by
  set ψ : ℝ → ℝ := fun z ↦ z * Real.log z - z + 1
  have hderiv : ∀ z ∈ Set.Ioi (0 : ℝ), HasDerivAt ψ (Real.log z) z := by
    intro z hz; have hz_ne : z ≠ 0 := hz.ne'
    have h1 : HasDerivAt (fun x ↦ x * Real.log x - x) (1 * Real.log z + z * z⁻¹ - 1) z :=
      ((hasDerivAt_id z).mul (Real.hasDerivAt_log hz_ne)).sub (hasDerivAt_id z)
    convert h1.add_const (1 : ℝ) using 1
    simp [mul_inv_cancel₀ hz_ne]
  have hcont : ContinuousOn ψ (Set.Ici (1 : ℝ)) := fun z hz ↦
    (hderiv z (lt_of_lt_of_le zero_lt_one hz)).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn ψ (Set.Ici (1 : ℝ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 1) hcont fun z hz ↦ ?_
    rw [interior_Ici] at hz; rw [(hderiv z (lt_trans zero_lt_one hz)).deriv]; exact Real.log_pos hz
  have hψ1 : ψ 1 = 0 := by simp [ψ]
  set R : ℝ := 8 * A + 8
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hlogR_gt : (3 : ℝ) / 2 < Real.log R := by
    linarith [Real.log_lt_log (by norm_num : (0 : ℝ) < 8) (by linarith : (8 : ℝ) < R)]
  have hψR_gt : A < ψ R := by
    have hmul := mul_lt_mul_of_pos_left hlogR_gt (by linarith : 0 < R)
    simp only [ψ]; linarith
  obtain ⟨z, hz_icc, hz_eq⟩ := intermediate_value_Icc (by linarith : (1 : ℝ) ≤ R)
    (hcont.mono Set.Icc_subset_Ici_self) ⟨by linarith, hψR_gt.le⟩
  have hz_gt : 1 < z := lt_of_le_of_ne hz_icc.1 fun h1 ↦ by linarith [h1 ▸ hz_eq]
  exact ⟨z, ⟨hz_gt, hz_eq⟩, fun y ⟨hy_gt, hy_eq⟩ ↦
    hmono.injOn hy_gt.le hz_gt.le (hy_eq.trans hz_eq.symm)⟩

/-- Unique parameter $z^* > 1$ solving $z^* \ln z^* - z^* + 1 = A$ for $A > 0$
(Lemma 1, `IGBSG_V7.tex:150`). -/
noncomputable def lambertZParam (A : ℝ) (hA : 0 < A) : ℝ :=
  Classical.choose (existsUnique_lambertZ hA)

theorem lambertZParam_gt_one {A : ℝ} (hA : 0 < A) : 1 < lambertZParam A hA :=
  (Classical.choose_spec (existsUnique_lambertZ hA)).1.1

theorem lambertZParam_spec {A : ℝ} (hA : 0 < A) :
    lambertZParam A hA * Real.log (lambertZParam A hA) - lambertZParam A hA + 1 = A :=
  (Classical.choose_spec (existsUnique_lambertZ hA)).1.2

theorem lambertZParam_unique {A z : ℝ} (hA : 0 < A) (hz₁ : 1 < z)
    (hzeq : z * Real.log z - z + 1 = A) : z = lambertZParam A hA :=
  (Classical.choose_spec (existsUnique_lambertZ hA)).2 z ⟨hz₁, hzeq⟩

/-- Optimal downlink WPT time fraction $\tau_0^* = \frac{z^* - 1}{A + z^* - 1}$ for sum-throughput
maximization (Lemma 1, `IGBSG_V7.tex:146-150`). -/
noncomputable def optSumTimeZero {K : ℕ} [Nonempty (Fin K)] {γ : Fin K → ℝ}
    (hγ : ∀ i, 0 < γ i) : ℝ :=
  let A := ∑ i : Fin K, γ i
  let z := lambertZParam A (Finset.sum_pos (fun i _ ↦ hγ i) Finset.univ_nonempty)
  (z - 1) / (A + z - 1)

/-- Optimal uplink WIT time fraction $\tau_i^* = \frac{\gamma_i}{A + z^* - 1}$ for user $U_i$
in sum-throughput maximization (Lemma 1, `IGBSG_V7.tex:146-150`). -/
noncomputable def optSumTimeUser {K : ℕ} [Nonempty (Fin K)] {γ : Fin K → ℝ}
    (hγ : ∀ i, 0 < γ i) (i : Fin K) : ℝ :=
  let A := ∑ j : Fin K, γ j
  let z := lambertZParam A (Finset.sum_pos (fun j _ ↦ hγ j) Finset.univ_nonempty)
  γ i / (A + z - 1)

theorem optSumTimeZero_pos {K : ℕ} [Nonempty (Fin K)] {γ : Fin K → ℝ} (hγ : ∀ i, 0 < γ i) :
    0 < optSumTimeZero hγ := by
  dsimp only [optSumTimeZero]; set A := ∑ i : Fin K, γ i
  have hA : 0 < A := Finset.sum_pos (fun i _ ↦ hγ i) Finset.univ_nonempty
  have hz : 1 < lambertZParam A hA := lambertZParam_gt_one hA
  exact div_pos (by linarith) (by linarith)

theorem optSumTimeZero_lt_one {K : ℕ} [Nonempty (Fin K)] {γ : Fin K → ℝ} (hγ : ∀ i, 0 < γ i) :
    optSumTimeZero hγ < 1 := by
  dsimp only [optSumTimeZero]; set A := ∑ i : Fin K, γ i
  have hA : 0 < A := Finset.sum_pos (fun i _ ↦ hγ i) Finset.univ_nonempty
  have hz : 1 < lambertZParam A hA := lambertZParam_gt_one hA
  rw [div_lt_one (by linarith)]; linarith

theorem optSumTimeUser_pos {K : ℕ} [Nonempty (Fin K)] {γ : Fin K → ℝ} (hγ : ∀ i, 0 < γ i)
    (i : Fin K) : 0 < optSumTimeUser hγ i := by
  dsimp only [optSumTimeUser]; set A := ∑ i : Fin K, γ i
  have hA : 0 < A := Finset.sum_pos (fun i _ ↦ hγ i) Finset.univ_nonempty
  have hz : 1 < lambertZParam A hA := lambertZParam_gt_one hA
  exact div_pos (hγ i) (by linarith)

/-- The optimal time allocation $(\tau_0^*, \bm{\tau}^*)$ saturates the normalized total frame
duration constraint $\tau_0^* + \sum_{i=1}^K \tau_i^* = 1$ (`IGBSG_V7.tex:155`). -/
theorem optSumTime_sum_eq_one {K : ℕ} [Nonempty (Fin K)] {γ : Fin K → ℝ} (hγ : ∀ i, 0 < γ i) :
    optSumTimeZero hγ + ∑ i : Fin K, optSumTimeUser hγ i = 1 := by
  dsimp only [optSumTimeZero, optSumTimeUser]; set A := ∑ i : Fin K, γ i
  have hA : 0 < A := Finset.sum_pos (fun i _ ↦ hγ i) Finset.univ_nonempty
  have hz : 1 < lambertZParam A hA := lambertZParam_gt_one hA
  have hden : A + lambertZParam A hA - 1 ≠ 0 := by linarith
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  change (lambertZParam A hA - 1) * (A + lambertZParam A hA - 1)⁻¹ +
    A * (A + lambertZParam A hA - 1)⁻¹ = 1
  rw [← add_mul, mul_inv_eq_iff_eq_mul₀ hden]; ring

/-- Feasibility of $(\tau_0^*, \bm{\tau}^*)$ in the joint time-allocation simplex
`TimeSimplex K`. -/
theorem optSumTime_mem_timeSimplex {K : ℕ} [Nonempty (Fin K)] {γ : Fin K → ℝ}
    (hγ : ∀ i, 0 < γ i) :
    (optSumTimeZero hγ, optSumTimeUser hγ) ∈ TimeSimplex K :=
  ⟨(optSumTimeZero_pos hγ).le, fun i ↦ (optSumTimeUser_pos hγ i).le,
    (optSumTime_sum_eq_one hγ).le⟩

/-- Direct proportionality $\tau_i^* / \tau_j^* = \gamma_i / \gamma_j$ of the optimal uplink WIT
time fractions (Remark 1, `IGBSG_V7.tex:182-183`). -/
theorem optSumTimeUser_proportional {K : ℕ} [Nonempty (Fin K)] {γ : Fin K → ℝ}
    (hγ : ∀ i, 0 < γ i) (i j : Fin K) :
    optSumTimeUser hγ i * γ j = optSumTimeUser hγ j * γ i := by
  dsimp only [optSumTimeUser]; ring

/-- Equal effective SNR $\gamma_i \tau_0^* / \tau_i^* = z^* - 1$ achieved by every user at the
sum-throughput-optimal allocation (Remark 1, `IGBSG_V7.tex:169-174`, `IGBSG_V7.tex:182-183`). -/
theorem optSumTime_equal_snr {K : ℕ} [Nonempty (Fin K)] {γ : Fin K → ℝ}
    (hγ : ∀ i, 0 < γ i) (i : Fin K) :
    γ i * optSumTimeZero hγ / optSumTimeUser hγ i =
      lambertZParam (∑ j : Fin K, γ j)
        (Finset.sum_pos (fun j _ ↦ hγ j) Finset.univ_nonempty) - 1 := by
  dsimp only [optSumTimeZero, optSumTimeUser]; set A := ∑ i : Fin K, γ i
  have hA : 0 < A := Finset.sum_pos (fun i _ ↦ hγ i) Finset.univ_nonempty
  have hz : 1 < lambertZParam A hA := lambertZParam_gt_one hA
  have hden : A + lambertZParam A hA - 1 ≠ 0 := by linarith
  change γ i * ((lambertZParam A hA - 1) / (A + lambertZParam A hA - 1)) /
    (γ i / (A + lambertZParam A hA - 1)) = lambertZParam A hA - 1
  field_simp [(hγ i).ne', hden]

/-- Stationarity (zero first derivative) of `reducedSumThroughput A` at the interior maximizer
$\tau_0^* = (z^* - 1) / (A + z^* - 1)$. -/
private theorem hasDerivAt_reducedSumThroughput_opt {K : ℕ} [Nonempty (Fin K)] {γ : Fin K → ℝ}
    (hγ : ∀ i, 0 < γ i) :
    HasDerivAt (reducedSumThroughput (∑ i : Fin K, γ i)) 0 (optSumTimeZero hγ) := by
  set A := ∑ i : Fin K, γ i
  have hA : 0 < A := Finset.sum_pos (fun i _ ↦ hγ i) Finset.univ_nonempty
  set z := lambertZParam A hA
  have hz : 1 < z := lambertZParam_gt_one hA
  have hz_eq : z * Real.log z - z + 1 = A := lambertZParam_spec hA
  set t₀ : ℝ := optSumTimeZero hγ
  have hrem_pos : 0 < 1 - t₀ := sub_pos.mpr (optSumTimeZero_lt_one hγ)
  have harg_pos : 0 < 1 + A * t₀ / (1 - t₀) :=
    add_pos zero_lt_one (div_pos (mul_pos hA (optSumTimeZero_pos hγ)) hrem_pos)
  have h1 : HasDerivAt (fun x ↦ A * x) A t₀ := by simpa using (hasDerivAt_id t₀).const_mul A
  have h2 : HasDerivAt (fun x ↦ 1 - x) (-1) t₀ := by
    simpa using (hasDerivAt_id t₀).const_sub (1 : ℝ)
  have h3' : HasDerivAt (fun x ↦ 1 + A * x / (1 - x)) (A / (1 - t₀) ^ 2) t₀ := by
    convert (h1.div h2 hrem_pos.ne').const_add (1 : ℝ) using 1; ring
  have h4 : HasDerivAt (fun x ↦ Real.log (1 + A * x / (1 - x)))
      ((A / (1 - t₀) ^ 2) / (1 + A * t₀ / (1 - t₀))) t₀ := h3'.log harg_pos.ne'
  have hmul : HasDerivAt (fun x ↦ (1 - x) * Real.log (1 + A * x / (1 - x)))
      ((-1) * Real.log (1 + A * t₀ / (1 - t₀)) +
        (1 - t₀) * ((A / (1 - t₀) ^ 2) / (1 + A * t₀ / (1 - t₀)))) t₀ := h2.mul h4
  have h5 : HasDerivAt (reducedSumThroughput A)
      (((-1) * Real.log (1 + A * t₀ / (1 - t₀)) +
        (1 - t₀) * ((A / (1 - t₀) ^ 2) / (1 + A * t₀ / (1 - t₀)))) / Real.log 2) t₀ := by
    convert hmul.div_const (Real.log 2) using 1
    ext x
    simp only [reducedSumThroughput_eq, Real.logb]
    ring
  have hden : A + z - 1 ≠ 0 := by linarith
  have hrem_val : 1 - t₀ = A / (A + z - 1) := by
    change 1 - (z - 1) / (A + z - 1) = A / (A + z - 1); rw [one_sub_div hden]; ring
  have harg_val : 1 + A * t₀ / (1 - t₀) = z := by
    rw [hrem_val]; change 1 + A * ((z - 1) / (A + z - 1)) / (A / (A + z - 1)) = z
    have hdiv : A * ((z - 1) / (A + z - 1)) / (A / (A + z - 1)) = z - 1 := by
      field_simp [hA.ne', hden]
    linarith
  have hterm2 : (1 - t₀) * ((A / (1 - t₀) ^ 2) / (1 + A * t₀ / (1 - t₀))) = Real.log z := by
    rw [harg_val, hrem_val]
    have hquot : (A / (A + z - 1)) * ((A / (A / (A + z - 1)) ^ 2) / z) = (A + z - 1) / z := by
      field_simp [hA.ne', hden, (zero_lt_one.trans hz).ne']
    rw [hquot, show A + z - 1 = z * Real.log z by linarith]
    exact mul_div_cancel_left₀ (Real.log z) (zero_lt_one.trans hz).ne'
  convert h5 using 1
  rw [hterm2, harg_val]; simp

/-- Unique global maximality of `optSumTimeZero hγ` for `reducedSumThroughput A` on `[0, 1]`. -/
private theorem reducedSumThroughput_le_and_lt_opt {K : ℕ} [Nonempty (Fin K)] {γ : Fin K → ℝ}
    (hγ : ∀ i, 0 < γ i) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1) :
    reducedSumThroughput (∑ i : Fin K, γ i) t₀ ≤
      reducedSumThroughput (∑ i : Fin K, γ i) (optSumTimeZero hγ) ∧
    (t₀ ≠ optSumTimeZero hγ →
      reducedSumThroughput (∑ i : Fin K, γ i) t₀ <
        reducedSumThroughput (∑ i : Fin K, γ i) (optSumTimeZero hγ)) := by
  set A := ∑ i : Fin K, γ i
  have hA : 0 < A := Finset.sum_pos (fun i _ ↦ hγ i) Finset.univ_nonempty
  set tStar : ℝ := optSumTimeZero hγ
  have htStar_mem : tStar ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(optSumTimeZero_pos hγ).le, (optSumTimeZero_lt_one hγ).le⟩
  have hsc := strictConcaveOn_reducedSumThroughput hA
  have hderiv := hasDerivAt_reducedSumThroughput_opt hγ
  have hle : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      reducedSumThroughput A x ≤ reducedSumThroughput A tStar := by
    intro x hx; rcases eq_or_ne x tStar with rfl | hne
    · exact le_rfl
    · by_contra hgt; push Not at hgt
      set δ : ℝ := reducedSumThroughput A x - reducedSumThroughput A tStar
      have hδ : 0 < δ := sub_pos.mpr hgt
      have hlin : HasDerivAt (fun t : ℝ ↦ tStar + t * (x - tStar)) (x - tStar) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (x - tStar)).const_add tStar
      have hderiv' : HasDerivAt (reducedSumThroughput A) 0 (tStar + 0 * (x - tStar)) := by
        simpa using hderiv
      have hcomp : HasDerivAt (fun t : ℝ ↦ reducedSumThroughput A (tStar + t * (x - tStar)))
          0 0 := by
        simpa [Function.comp_def] using hderiv'.comp (0 : ℝ) hlin
      have hlim := hcomp.tendsto_slope_zero.mono_left
        (nhdsWithin_mono (0 : ℝ) fun t (ht : t ∈ Set.Ioi (0 : ℝ)) ↦
          Set.mem_compl_singleton_iff.mpr ht.ne')
      rw [Metric.tendsto_nhds] at hlim
      have hev := hlim δ hδ
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨r, hr_pos, hr_sub⟩ := hev
      set s : ℝ := min (1 / 2 : ℝ) (r / 2)
      have hs0 : 0 < s := lt_min (by norm_num) (half_pos hr_pos)
      have hs1 : s < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hdist_lt : dist s 0 < r := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hs0]
        exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr_pos)
      have hsl_lt : s⁻¹ * (reducedSumThroughput A (tStar + s * (x - tStar)) -
          reducedSumThroughput A tStar) < δ := by
        have h := hr_sub hdist_lt hs0
        simp only [Real.dist_eq, smul_eq_mul, zero_add, zero_mul, add_zero, sub_zero] at h
        exact lt_of_le_of_lt (le_abs_self _) h
      have hconc := hsc.2 htStar_mem hx hne.symm (sub_pos.mpr hs1) hs0 (sub_add_cancel 1 s)
      simp only [smul_eq_mul] at hconc
      rw [show (1 - s) * tStar + s * x = tStar + s * (x - tStar) by ring] at hconc
      have hstrict : δ < s⁻¹ * (reducedSumThroughput A (tStar + s * (x - tStar)) -
          reducedSumThroughput A tStar) := by
        rw [← div_eq_inv_mul, lt_div_iff₀ hs0]; dsimp only [δ]; linarith
      linarith
  refine ⟨hle t₀ ht₀, fun hne ↦ ?_⟩
  set mid : ℝ := (1 / 2 : ℝ) * t₀ + (1 / 2 : ℝ) * tStar
  have hmid_mem : mid ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [mid]
    exact ⟨by linarith [ht₀.1, htStar_mem.1], by linarith [ht₀.2, htStar_mem.2]⟩
  have hsc_mid := hsc.2 ht₀ htStar_mem hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hsc_mid
  change (1 / 2 : ℝ) * reducedSumThroughput A t₀ + (1 / 2 : ℝ) * reducedSumThroughput A tStar <
    reducedSumThroughput A mid at hsc_mid
  linarith [hle mid hmid_mem]

/-- Slice projection from `TimeSimplex K` into `ulSimplex K τ₀`. -/
private theorem timeSimplex_mem_ulSimplex {K : ℕ} {τ₀ : ℝ} {τ : Fin K → ℝ}
    (hsim : (τ₀, τ) ∈ TimeSimplex K) : τ ∈ ulSimplex K τ₀ :=
  ⟨fun i ↦ ⟨hsim.2.1 i, by
    linarith [hsim.1, hsim.2.2,
      Finset.single_le_sum (fun j _ ↦ hsim.2.1 j) (Finset.mem_univ i)]⟩, by linarith [hsim.2.2]⟩

/-- Value of `sumThroughput` at the optimal allocation equals `reducedSumThroughput A τ₀*`. -/
private theorem sumThroughput_opt_eq_reduced {K : ℕ} [Nonempty (Fin K)] {γ : Fin K → ℝ}
    (hγ : ∀ i, 0 < γ i) :
    sumThroughput γ (optSumTimeZero hγ) (optSumTimeUser hγ) =
      reducedSumThroughput (∑ i : Fin K, γ i) (optSumTimeZero hγ) := by
  set A := ∑ i : Fin K, γ i
  have hA : 0 < A := Finset.sum_pos (fun i _ ↦ hγ i) Finset.univ_nonempty
  set z := lambertZParam A hA
  have hz : 1 < z := lambertZParam_gt_one hA
  have hden : A + z - 1 ≠ 0 := by linarith
  refine (sumThroughput_eq_reduced_iff hγ rfl (optSumTimeZero_pos hγ)
    (optSumTimeZero_lt_one hγ) (timeSimplex_mem_ulSimplex (optSumTime_mem_timeSimplex hγ))).mpr
    fun i ↦ ?_
  change γ i / (A + z - 1) = (γ i / A) * (1 - (z - 1) / (A + z - 1))
  field_simp [hA.ne', hden]; ring

/-- Global optimality of $(\tau_0^*, \bm{\tau}^*)$ for sum-throughput maximization over
`TimeSimplex K` (Lemma 1, `IGBSG_V7.tex:144-151`). -/
theorem sumThroughput_global_opt {K : ℕ} [Nonempty (Fin K)] {γ : Fin K → ℝ}
    (hγ : ∀ i, 0 < γ i) {τ₀ : ℝ} {τ : Fin K → ℝ} (hsim : (τ₀, τ) ∈ TimeSimplex K) :
    sumThroughput γ τ₀ τ ≤ sumThroughput γ (optSumTimeZero hγ) (optSumTimeUser hγ) := by
  set A := ∑ i : Fin K, γ i
  have hA : 0 < A := Finset.sum_pos (fun i _ ↦ hγ i) Finset.univ_nonempty
  have hτ₀_le_one : τ₀ ≤ 1 := by
    linarith [hsim.2.2, Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hsim.2.1 i]
  rw [sumThroughput_opt_eq_reduced hγ]
  rcases hsim.1.eq_or_lt with rfl | hτ₀_pos
  · rw [sumThroughput_zero_left]
    exact (reducedSumThroughput_pos hA (optSumTimeZero_pos hγ) (optSumTimeZero_lt_one hγ)).le
  rcases hτ₀_le_one.eq_or_lt with rfl | hτ₀_lt
  · have hτ0 : ∀ i, τ i = 0 := fun i ↦ by
      have hle0 := Finset.single_le_sum (fun j _ ↦ hsim.2.1 j) (Finset.mem_univ i)
      linarith [hsim.2.2, hsim.2.1 i]
    have hzero : sumThroughput γ 1 τ = 0 := by simp [sumThroughput_def, hτ0]
    rw [hzero]
    exact (reducedSumThroughput_pos hA (optSumTimeZero_pos hγ) (optSumTimeZero_lt_one hγ)).le
  exact le_trans (sumThroughput_le_reduced hγ rfl hτ₀_pos hτ₀_lt (timeSimplex_mem_ulSimplex hsim))
    (reducedSumThroughput_le_and_lt_opt hγ ⟨hsim.1, hτ₀_le_one⟩).1

/-- Strict uniqueness of the optimal time allocation $(\tau_0^*, \bm{\tau}^*)$: every other
feasible allocation in `TimeSimplex K` achieves strictly lower sum-throughput (Lemma 1,
`IGBSG_V7.tex:144-151`). -/
theorem sumThroughput_unique_opt {K : ℕ} [Nonempty (Fin K)] {γ : Fin K → ℝ}
    (hγ : ∀ i, 0 < γ i) {τ₀ : ℝ} {τ : Fin K → ℝ} (hsim : (τ₀, τ) ∈ TimeSimplex K)
    (hne : (τ₀, τ) ≠ (optSumTimeZero hγ, optSumTimeUser hγ)) :
    sumThroughput γ τ₀ τ < sumThroughput γ (optSumTimeZero hγ) (optSumTimeUser hγ) := by
  refine lt_of_le_of_ne (sumThroughput_global_opt hγ hsim) fun heq ↦ hne ?_
  set A := ∑ i : Fin K, γ i
  have hA : 0 < A := Finset.sum_pos (fun i _ ↦ hγ i) Finset.univ_nonempty
  have hopt_pos : 0 < reducedSumThroughput A (optSumTimeZero hγ) :=
    reducedSumThroughput_pos hA (optSumTimeZero_pos hγ) (optSumTimeZero_lt_one hγ)
  rw [sumThroughput_opt_eq_reduced hγ] at heq
  have hτ₀_le_one : τ₀ ≤ 1 := by
    linarith [hsim.2.2, Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hsim.2.1 i]
  have hτ₀_pos : 0 < τ₀ := by
    rcases hsim.1.eq_or_lt with rfl | hpos
    · rw [sumThroughput_zero_left] at heq; linarith
    · exact hpos
  have hτ₀_lt : τ₀ < 1 := by
    rcases hτ₀_le_one.eq_or_lt with rfl | hlt
    · have hτ0 : ∀ i, τ i = 0 := fun i ↦ by
        have hle0 := Finset.single_le_sum (fun j _ ↦ hsim.2.1 j) (Finset.mem_univ i)
        linarith [hsim.2.2, hsim.2.1 i]
      have hzero : sumThroughput γ 1 τ = 0 := by simp [sumThroughput_def, hτ0]
      linarith
    · exact hlt
  have hul := timeSimplex_mem_ulSimplex hsim
  have hle_red := sumThroughput_le_reduced hγ rfl hτ₀_pos hτ₀_lt hul
  have hlt_opt := (reducedSumThroughput_le_and_lt_opt hγ ⟨hsim.1, hτ₀_le_one⟩).2
  have hτ₀_eq : τ₀ = optSumTimeZero hγ := by
    by_contra hne0; linarith [hlt_opt hne0]
  have hred_eq : sumThroughput γ τ₀ τ = reducedSumThroughput A τ₀ :=
    heq.trans (congrArg (reducedSumThroughput A) hτ₀_eq.symm)
  have hτ_eq_fun := (sumThroughput_eq_reduced_iff hγ rfl hτ₀_pos hτ₀_lt hul).mp hred_eq
  have hτ_eq : τ = optSumTimeUser hγ := by
    funext i
    rw [hτ_eq_fun i, hτ₀_eq]
    set z := lambertZParam A hA
    have hz : 1 < z := lambertZParam_gt_one hA
    have hden : A + z - 1 ≠ 0 := by linarith
    change (γ i / A) * (1 - (z - 1) / (A + z - 1)) = γ i / (A + z - 1)
    field_simp [hA.ne', hden]; ring
  exact Prod.ext hτ₀_eq hτ_eq

/-- End-to-end sum-throughput bound for physical WPCN signal transmissions in Problem (6)
(`IGBSG_V7.tex:135-150`): for any feasible time allocation $(\tau_0, \bm{\tau}) \in
\mathrm{TimeSimplex}\ K$ and harvested energies $0 \le E_i \le \tau_0 \xi_i h_i P_{\max}$, the
achieved sum signal throughput is bounded above by the optimal sum throughput at
$(\tau_0^*, \bm{\tau}^*)$. -/
theorem signalThroughput_sum_le_opt {K : ℕ} [Nonempty (Fin K)] (P : WpcnParams K)
    {τ₀ : ℝ} {τ E : Fin K → ℝ} (hsim : (τ₀, τ) ∈ TimeSimplex K)
    (hE₀ : ∀ i, 0 ≤ E i) (hE_ub : ∀ i, E i ≤ harvestedEnergyBound P τ₀ i) :
    ∑ i : Fin K, signalThroughput P (τ i) (E i) i ≤
      sumThroughput P.snrFactor (optSumTimeZero P.snrFactor_pos)
        (optSumTimeUser P.snrFactor_pos) := by
  calc
    ∑ i : Fin K, signalThroughput P (τ i) (E i) i
      ≤ sumThroughput P.snrFactor τ₀ τ :=
        Finset.sum_le_sum fun i _ ↦
          signalThroughput_le_userThroughput P (hsim.2.1 i) (hE₀ i) (hE_ub i)
    _ ≤ sumThroughput P.snrFactor (optSumTimeZero P.snrFactor_pos)
          (optSumTimeUser P.snrFactor_pos) :=
        sumThroughput_global_opt P.snrFactor_pos hsim

end Papers.arxiv_1403_3665
