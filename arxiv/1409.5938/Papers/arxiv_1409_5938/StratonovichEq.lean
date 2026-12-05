module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anhui Gu, Yangrong Li, Jia Li, "A random
   attractor for stochastic porous media equations on infinite lattices", arXiv:1409.5938v2,
   https://arxiv.org/abs/1409.5938. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Basic
public import Papers.arxiv_1409_5938.StochasticRDS
import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Brownian
import PaperLib.Probability.StochasticProcess.Modification
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Stratonovich Integral Equation Verification for the Conjugated Flow

Verification that the exponentially conjugated random dynamical system `conjugatedPorousRDS` solves
the Stratonovich lattice integral equation Eq. (3.4) along every `γ`-Hölder sample path with
`1 / 3 < γ` (`temperedWienerMeasure`-almost every `ω : TemperedWienerPath`), under standard
Lean axioms (`arXiv:1409.5938v2`, Section 3).

## Main declarations

* `quadraticVariation_dyadic_porousOU_tendsto_zero`: vanishing of the dyadic/uniform quadratic
  variation of the smooth transformed trajectory `v`.
* `ae_memHolderOn_temperedWienerMeasure`: `temperedWienerMeasure`-almost every sample path
  belongs to `MemHolderOn (3 / 8)` on `[0, T]`.
* `conjugatedPorousRDS_stratonovich_integral_eq`,
  `ae_conjugatedPorousRDS_stratonovich_integral_eq`: uniform-partition midpoint Riemann–Stieltjes
  convergence of the Stratonovich stochastic integral and (`temperedWienerMeasure`-a.e.)
  verification of Eq. (3.4).

## Source correspondence

* Stratonovich equation Eq. (3.4) and Section 3 exponential change-of-variables display
  (`Porous_Media_lattice_v2-arxiv.tex`, lines 426–466, 668–687).
-/

public section

noncomputable section

open Filter MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_1409_5938

/-- Vanishing of the quadratic variation of the smooth transformed trajectory `v` on uniform
partitions `[0, t]` as the mesh `t / (N + 1) → 0`. -/
theorem quadraticVariation_dyadic_porousOU_tendsto_zero {p c₁ c₂ : ℝ} (Φ : ℝ → ℝ)
    (hΦ : HasCond0 Φ p c₁ c₂) (lam : ℝ) (hlam : 0 < lam) (α : ℝ) (g : L2Z)
    (ω : TemperedWienerPath) (v₀ : L2Z) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1),
        ‖porousRDS Φ hΦ lam hlam α g ((t * ((k + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)).toNNReal)
              ω v₀ -
            porousRDS Φ hΦ lam hlam α g ((t * (k : ℝ) / ((N + 1 : ℕ) : ℝ)).toNNReal)
              ω v₀‖ ^ 2)
      atTop (𝓝 0) := by
  let v : ℝ → L2Z := fun s ↦ porousRDS Φ hΦ lam hlam α g s.toNNReal ω v₀
  have hsol := isPorousSolutionOn_porousRDS Φ hΦ lam hlam α g ht ω v₀
  have hv_spec : ContinuousOn v (Set.Icc 0 t) ∧ v 0 = v₀ ∧
      ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivWithinAt v
        (porousDrift Φ hΦ lam α g (ouVar (temperedWienerShift s ω)) (v s)) (Set.Icc 0 t) s :=
    (isPorousSolutionOn_iff Φ hΦ lam α g _ v₀ t v).mp hsol
  have hF_cont : ContinuousOn
      (fun s ↦ porousDrift Φ hΦ lam α g (ouVar (temperedWienerShift s ω)) (v s))
      (Set.Icc 0 t) :=
    continuousOn_porousDrift_comp Φ hΦ lam α g
      (continuous_ouVar_temperedWienerShift ω).continuousOn hv_spec.1
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hF_cont
  let M : ℝ := max 0 M₀
  have hM_nn : 0 ≤ M := le_max_left _ _
  have hint_eq := ((isPorousSolutionOn_iff_integral Φ hΦ lam α g v₀ ht
    (continuous_ouVar_temperedWienerShift ω).continuousOn v).mp hsol).2
  have hlip : ∀ s₁ s₂ : ℝ, s₁ ∈ Set.Icc 0 t → s₂ ∈ Set.Icc 0 t → s₁ ≤ s₂ →
      ‖v s₂ - v s₁‖ ≤ M * (s₂ - s₁) := fun s₁ s₂ hs₁ hs₂ hs₁₂ ↦ by
    have hs_sub : Set.Icc s₁ s₂ ⊆ Set.Icc 0 t := Set.Icc_subset_Icc hs₁.1 hs₂.2
    have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      ((hF_cont.mono (Set.Icc_subset_Icc_right (hs₁₂.trans hs₂.2))).intervalIntegrable_of_Icc
        hs₁.1)
      ((hF_cont.mono hs_sub).intervalIntegrable_of_Icc hs₁₂)
    have hdiff : v s₂ - v s₁ =
        ∫ s in s₁..s₂, porousDrift Φ hΦ lam α g (ouVar (temperedWienerShift s ω)) (v s) := by
      rw [hint_eq s₂ hs₂, hint_eq s₁ hs₁, add_sub_add_left_eq_sub, ← hadj, add_sub_cancel_left]
    rw [hdiff]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
      (a := s₁) (b := s₂)
      (f := fun s ↦ porousDrift Φ hΦ lam α g (ouVar (temperedWienerShift s ω)) (v s))
      fun s hs ↦ by
        rw [Set.uIoc_of_le hs₁₂] at hs
        exact (hM₀ s ⟨hs₁.1.trans hs.1.le, hs.2.trans hs₂.2⟩).trans (le_max_right _ _)
    simpa [abs_of_nonneg (sub_nonneg.mpr hs₁₂), mul_comm] using hnorm
  have hlim_up : Tendsto (fun N : ℕ ↦ (M * t) ^ 2 / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_up
    (fun N ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) fun N ↦ ?_
  have hN1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hstep : ∀ k ∈ Finset.range (N + 1),
      ‖v (t * ((k + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) -
        v (t * (k : ℝ) / ((N + 1 : ℕ) : ℝ))‖ ^ 2 ≤
      (M * t / ((N + 1 : ℕ) : ℝ)) ^ 2 := fun k hk ↦ by
    have hk_lt : k < N + 1 := Finset.mem_range.mp hk
    have hs1_mem : t * (k : ℝ) / ((N + 1 : ℕ) : ℝ) ∈ Set.Icc 0 t := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hN1]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk_lt.le) ht.le
    have hs2_mem : t * ((k + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) ∈ Set.Icc 0 t := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hN1]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk_lt) ht.le
    have hs12 : t * (k : ℝ) / ((N + 1 : ℕ) : ℝ) ≤
        t * ((k + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) := by
      gcongr; exact_mod_cast Nat.le_succ k
    have hdiff_s : t * ((k + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) -
        t * (k : ℝ) / ((N + 1 : ℕ) : ℝ) = t / ((N + 1 : ℕ) : ℝ) := by
      push_cast; ring
    have h1 := hlip _ _ hs1_mem hs2_mem hs12
    rw [hdiff_s] at h1
    exact pow_le_pow_left₀ (norm_nonneg _) (h1.trans_eq (by ring)) 2
  calc ∑ k ∈ Finset.range (N + 1),
        ‖v (t * ((k + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) -
          v (t * (k : ℝ) / ((N + 1 : ℕ) : ℝ))‖ ^ 2
      ≤ ∑ _ ∈ Finset.range (N + 1), (M * t / ((N + 1 : ℕ) : ℝ)) ^ 2 :=
        Finset.sum_le_sum hstep
    _ = ((N + 1 : ℕ) : ℝ) * (M * t / ((N + 1 : ℕ) : ℝ)) ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = (M * t) ^ 2 / ((N + 1 : ℕ) : ℝ) := by
        field_simp

private lemma unifPart_mem {t : ℝ} (ht : 0 ≤ t) {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    t * (k : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) t := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hn_pos]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk) ht

private lemma unifPart_mono (n k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    t * (k : ℝ) / (n : ℝ) ≤ t * ((k + 1 : ℕ) : ℝ) / (n : ℝ) := by
  gcongr
  exact_mod_cast Nat.le_succ k

private lemma unifPart_diff (t : ℝ) (n k : ℕ) :
    t * ((k + 1 : ℕ) : ℝ) / (n : ℝ) - t * (k : ℝ) / (n : ℝ) = t / (n : ℝ) := by
  push_cast
  ring

private lemma unifPart_mesh_lt {t δ : ℝ} (hδ : 0 < δ) {N₀ N : ℕ} (hN₀ : t / δ < (N₀ : ℝ))
    (hN : N₀ ≤ N) : t / ((N + 1 : ℕ) : ℝ) < δ := by
  have hn_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hlt1 : t / δ < ((N + 1 : ℕ) : ℝ) :=
    hN₀.trans_le (by exact_mod_cast (hN.trans (Nat.le_succ N)))
  rw [div_lt_iff₀ hn_pos]
  rw [div_lt_iff₀ hδ] at hlt1
  linarith

private lemma eventually_unifPart_mesh_lt {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop,
      (∀ k ≤ N + 1, t * (k : ℝ) / ((N + 1 : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) t) ∧
        (∀ k : ℕ, t * (k : ℝ) / ((N + 1 : ℕ) : ℝ) ≤
          t * ((k + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) ∧
        (∀ k : ℕ, t * ((k + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) -
          t * (k : ℝ) / ((N + 1 : ℕ) : ℝ) = t / ((N + 1 : ℕ) : ℝ)) ∧
        t / ((N + 1 : ℕ) : ℝ) < δ := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (t / δ)
  rw [eventually_atTop]
  exact ⟨N₀, fun N hN ↦ ⟨fun k hk ↦ unifPart_mem ht (Nat.succ_pos N) hk,
    fun k ↦ unifPart_mono (N + 1) k ht, fun k ↦ unifPart_diff t (N + 1) k,
    unifPart_mesh_lt hδ hN₀ hN⟩⟩

private lemma tendsto_stieltjes_midpoint_of_hasDeriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} {f' : ℝ → E} {t : ℝ} (ht : 0 < t)
    (hf_cont : ContinuousOn f (Set.Icc 0 t)) (hf'_cont : ContinuousOn f' (Set.Icc 0 t))
    (hf_deriv : ∀ s ∈ Set.Icc 0 t, HasDerivWithinAt f (f' s) (Set.Icc 0 t) s)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Icc 0 t)) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1),
        ((g (t * ((k + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) +
            g (t * (k : ℝ) / ((N + 1 : ℕ) : ℝ))) / 2) •
          (f (t * ((k + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) -
            f (t * (k : ℝ) / ((N + 1 : ℕ) : ℝ))))
      atTop (𝓝 (∫ s in (0 : ℝ)..t, g s • f' s)) := by
  have hint_f : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t →
      f b - f a = ∫ s in a..b, f' s := fun a b ha hab hb ↦ by
    have hsub : Set.Icc a b ⊆ Set.Icc 0 t := Set.Icc_subset_Icc ha hb
    have hder : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x := fun x hx ↦
      (hf_deriv x ⟨ha.trans hx.1.le, hx.2.le.trans hb⟩).hasDerivAt
        (Icc_mem_nhds (ha.trans_lt hx.1) (hx.2.trans_le hb))
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hf_cont.mono hsub) hder
      ((hf'_cont.mono hsub).intervalIntegrable_of_Icc hab)).symm
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hf'_cont
  let M : ℝ := max 1 M₀
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 M₀)
  have huc : UniformContinuousOn g (Set.Icc 0 t) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg_cont
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε' : 0 < ε / (M * t + 1) := by positivity
  obtain ⟨δ, hδ, huc_δ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (M * t + 1)) hε'
  filter_upwards [eventually_unifPart_mesh_lt ht.le hδ] with N ⟨hp_mem, hp_mono, hp_diff, hmesh_lt⟩
  let n : ℕ := N + 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let p : ℕ → ℝ := fun k ↦ t * (k : ℝ) / (n : ℝ)
  have htel : (∑ k ∈ Finset.range n, ∫ s in p k..p (k + 1), g s • f' s) =
      ∫ s in (0 : ℝ)..t, g s • f' s := by
    have hint_gf : ∀ k < n,
        IntervalIntegrable (fun s ↦ g s • f' s) MeasureTheory.volume (p k) (p (k + 1)) :=
      fun k hk ↦
        ((hg_cont.smul hf'_cont).mono (Set.Icc_subset_Icc (hp_mem k hk.le).1
          (hp_mem (k + 1) hk).2)).intervalIntegrable_of_Icc (hp_mono k)
    have hsum := intervalIntegral.sum_integral_adjacent_intervals hint_gf
    rw [show p 0 = 0 by simp [p], show p n = t by dsimp only [p]; field_simp] at hsum
    exact hsum
  have hterm : ∀ k ∈ Finset.range n,
      ((g (p (k + 1)) + g (p k)) / 2) • (f (p (k + 1)) - f (p k)) -
        (∫ s in p k..p (k + 1), g s • f' s) =
      ∫ s in p k..p (k + 1), ((g (p (k + 1)) + g (p k)) / 2 - g s) • f' s := by
    intro k hk
    have hk_lt : k < n := Finset.mem_range.mp hk
    have ha := (hp_mem k hk_lt.le).1
    have hb := (hp_mem (k + 1) hk_lt).2
    have hsub := Set.Icc_subset_Icc ha hb
    have hint_f'_smul : IntervalIntegrable (fun s ↦ ((g (p (k + 1)) + g (p k)) / 2) • f' s)
        MeasureTheory.volume (p k) (p (k + 1)) :=
      ((continuousOn_const.smul (hf'_cont.mono hsub)).intervalIntegrable_of_Icc (hp_mono k))
    have hint_gf : IntervalIntegrable (fun s ↦ g s • f' s) MeasureTheory.volume (p k) (p (k + 1)) :=
      ((hg_cont.smul hf'_cont).mono hsub).intervalIntegrable_of_Icc (hp_mono k)
    rw [hint_f (p k) (p (k + 1)) ha (hp_mono k) hb, ← intervalIntegral.integral_smul,
      ← intervalIntegral.integral_sub hint_f'_smul hint_gf]
    exact intervalIntegral.integral_congr fun s _ ↦ (sub_smul _ _ _).symm
  have hnorm_term : ∀ k ∈ Finset.range n,
      ‖∫ s in p k..p (k + 1), ((g (p (k + 1)) + g (p k)) / 2 - g s) • f' s‖ ≤
        (ε / (M * t + 1)) * M * (t / (n : ℝ)) := by
    intro k hk
    have hk_lt : k < n := Finset.mem_range.mp hk
    have ha := (hp_mem k hk_lt.le).1
    have hb := (hp_mem (k + 1) hk_lt).2
    have hbd : ∀ s ∈ Set.uIoc (p k) (p (k + 1)),
        ‖((g (p (k + 1)) + g (p k)) / 2 - g s) • f' s‖ ≤ (ε / (M * t + 1)) * M := by
      intro s hs
      rw [Set.uIoc_of_le (hp_mono k)] at hs
      have hs_mem : s ∈ Set.Icc 0 t := ⟨ha.trans hs.1.le, hs.2.trans hb⟩
      have hd1 : dist (p (k + 1)) s < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.2)]
        exact (sub_le_sub_left hs.1.le _).trans_lt (by rw [hp_diff k]; exact hmesh_lt)
      have hd2 : dist (p k) s < δ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.1.le)]
        exact (sub_le_sub_right hs.2 _).trans_lt (by rw [hp_diff k]; exact hmesh_lt)
      have hg1 : |g (p (k + 1)) - g s| < ε / (M * t + 1) :=
        Real.dist_eq _ _ ▸ huc_δ _ (hp_mem (k + 1) hk_lt) s hs_mem hd1
      have hg2 : |g (p k) - g s| < ε / (M * t + 1) :=
        Real.dist_eq _ _ ▸ huc_δ _ (hp_mem k hk_lt.le) s hs_mem hd2
      have hmid : |(g (p (k + 1)) + g (p k)) / 2 - g s| ≤ ε / (M * t + 1) := by
        have havg : (g (p (k + 1)) + g (p k)) / 2 - g s =
            ((g (p (k + 1)) - g s) + (g (p k) - g s)) / 2 := by ring
        rw [havg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have htri := abs_add_le (g (p (k + 1)) - g s) (g (p k) - g s)
        linarith
      have hf's : ‖f' s‖ ≤ M := (hM₀ s hs_mem).trans (le_max_right 1 M₀)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hmid hf's (norm_nonneg _) hε'.le
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rwa [abs_of_nonneg (sub_nonneg.mpr (hp_mono k)), hp_diff k] at hnorm
  rw [dist_eq_norm, ← htel, ← Finset.sum_sub_distrib]
  have hsum_eq : ∑ k ∈ Finset.range n,
      (((g (p (k + 1)) + g (p k)) / 2) • (f (p (k + 1)) - f (p k)) -
        ∫ s in p k..p (k + 1), g s • f' s) =
      ∑ k ∈ Finset.range n,
        ∫ s in p k..p (k + 1), ((g (p (k + 1)) + g (p k)) / 2 - g s) • f' s :=
    Finset.sum_congr rfl hterm
  have hbound : ‖∑ k ∈ Finset.range n,
      (((g (p (k + 1)) + g (p k)) / 2) • (f (p (k + 1)) - f (p k)) -
        ∫ s in p k..p (k + 1), g s • f' s)‖ ≤ (ε / (M * t + 1)) * (M * t) := by
    rw [hsum_eq]
    calc ‖∑ k ∈ Finset.range n,
            ∫ s in p k..p (k + 1), ((g (p (k + 1)) + g (p k)) / 2 - g s) • f' s‖
        ≤ ∑ k ∈ Finset.range n,
            ‖∫ s in p k..p (k + 1), ((g (p (k + 1)) + g (p k)) / 2 - g s) • f' s‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _ ∈ Finset.range n, (ε / (M * t + 1)) * M * (t / (n : ℝ)) :=
          Finset.sum_le_sum hnorm_term
      _ = (n : ℝ) * ((ε / (M * t + 1)) * M * (t / (n : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = (ε / (M * t + 1)) * (M * t) := by
          field_simp [hn_pos.ne']
  have hlt_eps : (ε / (M * t + 1)) * (M * t) < ε := by
    have hden : (0 : ℝ) < M * t + 1 := by positivity
    rw [mul_comm, ← mul_div_assoc, div_lt_iff₀ hden]
    nlinarith
  exact hbound.trans_lt hlt_eps

private lemma tendsto_stieltjes_midpoint_left_of_hasDeriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → ℝ} {f' : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hf_cont : ContinuousOn f (Set.Icc 0 t)) (hf'_cont : ContinuousOn f' (Set.Icc 0 t))
    (hf_deriv : ∀ s ∈ Set.Icc 0 t, HasDerivWithinAt f (f' s) (Set.Icc 0 t) s)
    {g : ℝ → E} (hg_cont : ContinuousOn g (Set.Icc 0 t)) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1),
        ((f (t * ((k + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) -
            f (t * (k : ℝ) / ((N + 1 : ℕ) : ℝ))) / 2) •
          (g (t * ((k + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) +
            g (t * (k : ℝ) / ((N + 1 : ℕ) : ℝ))))
      atTop (𝓝 (∫ s in (0 : ℝ)..t, f' s • g s)) := by
  have hint_f : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t →
      f b - f a = ∫ s in a..b, f' s := fun a b ha hab hb ↦ by
    have hsub : Set.Icc a b ⊆ Set.Icc 0 t := Set.Icc_subset_Icc ha hb
    have hder : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x := fun x hx ↦
      (hf_deriv x ⟨ha.trans hx.1.le, hx.2.le.trans hb⟩).hasDerivAt
        (Icc_mem_nhds (ha.trans_lt hx.1) (hx.2.trans_le hb))
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hf_cont.mono hsub) hder
      ((hf'_cont.mono hsub).intervalIntegrable_of_Icc hab)).symm
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hf'_cont
  let M : ℝ := max 1 M₀
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 M₀)
  have huc : UniformContinuousOn g (Set.Icc 0 t) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg_cont
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε' : 0 < ε / (M * t + 1) := by positivity
  obtain ⟨δ, hδ, huc_δ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (M * t + 1)) hε'
  filter_upwards [eventually_unifPart_mesh_lt ht.le hδ] with N ⟨hp_mem, hp_mono, hp_diff, hmesh_lt⟩
  let n : ℕ := N + 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let p : ℕ → ℝ := fun k ↦ t * (k : ℝ) / (n : ℝ)
  have htel : (∑ k ∈ Finset.range n, ∫ s in p k..p (k + 1), f' s • g s) =
      ∫ s in (0 : ℝ)..t, f' s • g s := by
    have hint_fg : ∀ k < n,
        IntervalIntegrable (fun s ↦ f' s • g s) MeasureTheory.volume (p k) (p (k + 1)) :=
      fun k hk ↦
        ((hf'_cont.smul hg_cont).mono (Set.Icc_subset_Icc (hp_mem k hk.le).1
          (hp_mem (k + 1) hk).2)).intervalIntegrable_of_Icc (hp_mono k)
    have hsum := intervalIntegral.sum_integral_adjacent_intervals hint_fg
    rw [show p 0 = 0 by simp [p], show p n = t by dsimp only [p]; field_simp] at hsum
    exact hsum
  have hterm : ∀ k ∈ Finset.range n,
      ((f (p (k + 1)) - f (p k)) / 2) • (g (p (k + 1)) + g (p k)) -
        (∫ s in p k..p (k + 1), f' s • g s) =
      ∫ s in p k..p (k + 1), f' s • ((2⁻¹ : ℝ) • (g (p (k + 1)) + g (p k)) - g s) := by
    intro k hk
    have hk_lt : k < n := Finset.mem_range.mp hk
    have ha := (hp_mem k hk_lt.le).1
    have hb := (hp_mem (k + 1) hk_lt).2
    have hsub := Set.Icc_subset_Icc ha hb
    let mid : E := (2⁻¹ : ℝ) • (g (p (k + 1)) + g (p k))
    have hint_f'_mid : IntervalIntegrable (fun s ↦ f' s • mid)
        MeasureTheory.volume (p k) (p (k + 1)) :=
      (((hf'_cont.mono hsub).smul continuousOn_const).intervalIntegrable_of_Icc (hp_mono k))
    have hint_fg : IntervalIntegrable (fun s ↦ f' s • g s) MeasureTheory.volume (p k) (p (k + 1)) :=
      ((hf'_cont.smul hg_cont).mono hsub).intervalIntegrable_of_Icc (hp_mono k)
    have hmid_smul : ((f (p (k + 1)) - f (p k)) / 2) • (g (p (k + 1)) + g (p k)) =
        (f (p (k + 1)) - f (p k)) • mid := by
      dsimp only [mid]
      rw [smul_smul, div_eq_mul_inv]
    have hmid_int : (f (p (k + 1)) - f (p k)) • mid =
        ∫ s in p k..p (k + 1), f' s • mid := by
      rw [hint_f (p k) (p (k + 1)) ha (hp_mono k) hb,
        intervalIntegral.integral_smul_const (μ := MeasureTheory.volume)
          (a := p k) (b := p (k + 1)) f' mid]
    rw [hmid_smul, hmid_int, ← intervalIntegral.integral_sub hint_f'_mid hint_fg]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp only [mid]
    rw [← smul_sub]
  have hnorm_term : ∀ k ∈ Finset.range n,
      ‖∫ s in p k..p (k + 1), f' s • ((2⁻¹ : ℝ) • (g (p (k + 1)) + g (p k)) - g s)‖ ≤
        (ε / (M * t + 1)) * M * (t / (n : ℝ)) := by
    intro k hk
    have hk_lt : k < n := Finset.mem_range.mp hk
    have ha := (hp_mem k hk_lt.le).1
    have hb := (hp_mem (k + 1) hk_lt).2
    have hbd : ∀ s ∈ Set.uIoc (p k) (p (k + 1)),
        ‖f' s • ((2⁻¹ : ℝ) • (g (p (k + 1)) + g (p k)) - g s)‖ ≤
          (ε / (M * t + 1)) * M := by
      intro s hs
      rw [Set.uIoc_of_le (hp_mono k)] at hs
      have hs_mem : s ∈ Set.Icc 0 t := ⟨ha.trans hs.1.le, hs.2.trans hb⟩
      have hd1 : dist (p (k + 1)) s < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.2)]
        exact (sub_le_sub_left hs.1.le _).trans_lt (by rw [hp_diff k]; exact hmesh_lt)
      have hd2 : dist (p k) s < δ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.1.le)]
        exact (sub_le_sub_right hs.2 _).trans_lt (by rw [hp_diff k]; exact hmesh_lt)
      have hg1 : ‖g (p (k + 1)) - g s‖ < ε / (M * t + 1) := by
        simpa only [dist_eq_norm] using huc_δ _ (hp_mem (k + 1) hk_lt) s hs_mem hd1
      have hg2 : ‖g (p k) - g s‖ < ε / (M * t + 1) := by
        simpa only [dist_eq_norm] using huc_δ _ (hp_mem k hk_lt.le) s hs_mem hd2
      have hmid : ‖(2⁻¹ : ℝ) • (g (p (k + 1)) + g (p k)) - g s‖ ≤ ε / (M * t + 1) := by
        have havg : (2⁻¹ : ℝ) • (g (p (k + 1)) + g (p k)) - g s =
            (2⁻¹ : ℝ) • ((g (p (k + 1)) - g s) + (g (p k) - g s)) := by
          have hhalf : (2⁻¹ : ℝ) • g s + (2⁻¹ : ℝ) • g s = g s := by
            rw [← add_smul]; norm_num
          calc (2⁻¹ : ℝ) • (g (p (k + 1)) + g (p k)) - g s
              = (2⁻¹ : ℝ) • g (p (k + 1)) + (2⁻¹ : ℝ) • g (p k) -
                  ((2⁻¹ : ℝ) • g s + (2⁻¹ : ℝ) • g s) := by rw [smul_add, hhalf]
            _ = ((2⁻¹ : ℝ) • g (p (k + 1)) - (2⁻¹ : ℝ) • g s) +
                  ((2⁻¹ : ℝ) • g (p k) - (2⁻¹ : ℝ) • g s) := by abel
            _ = (2⁻¹ : ℝ) • ((g (p (k + 1)) - g s) + (g (p k) - g s)) := by
                  simp only [smul_add, smul_sub]
        rw [havg, norm_smul, Real.norm_of_nonneg (by positivity)]
        have htri := norm_add_le (g (p (k + 1)) - g s) (g (p k) - g s)
        linarith
      have hf's : |f' s| ≤ M := by
        simpa only [Real.norm_eq_abs] using (hM₀ s hs_mem).trans (le_max_right 1 M₀)
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul hmid hf's (abs_nonneg _) hε'.le
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rwa [abs_of_nonneg (sub_nonneg.mpr (hp_mono k)), hp_diff k] at hnorm
  rw [dist_eq_norm, ← htel, ← Finset.sum_sub_distrib]
  have hsum_eq : ∑ k ∈ Finset.range n,
      (((f (p (k + 1)) - f (p k)) / 2) • (g (p (k + 1)) + g (p k)) -
        ∫ s in p k..p (k + 1), f' s • g s) =
      ∑ k ∈ Finset.range n,
        ∫ s in p k..p (k + 1), f' s • ((2⁻¹ : ℝ) • (g (p (k + 1)) + g (p k)) - g s) :=
    Finset.sum_congr rfl hterm
  have hbound : ‖∑ k ∈ Finset.range n,
      (((f (p (k + 1)) - f (p k)) / 2) • (g (p (k + 1)) + g (p k)) -
        ∫ s in p k..p (k + 1), f' s • g s)‖ ≤ (ε / (M * t + 1)) * (M * t) := by
    rw [hsum_eq]
    calc ‖∑ k ∈ Finset.range n,
            ∫ s in p k..p (k + 1), f' s • ((2⁻¹ : ℝ) • (g (p (k + 1)) + g (p k)) - g s)‖
        ≤ ∑ k ∈ Finset.range n,
            ‖∫ s in p k..p (k + 1), f' s • ((2⁻¹ : ℝ) • (g (p (k + 1)) + g (p k)) - g s)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _ ∈ Finset.range n, (ε / (M * t + 1)) * M * (t / (n : ℝ)) :=
          Finset.sum_le_sum hnorm_term
      _ = (n : ℝ) * ((ε / (M * t + 1)) * M * (t / (n : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = (ε / (M * t + 1)) * (M * t) := by
          field_simp [hn_pos.ne']
  have hlt_eps : (ε / (M * t + 1)) * (M * t) < ε := by
    have hden : (0 : ℝ) < M * t + 1 := by positivity
    rw [mul_comm, ← mul_div_assoc, div_lt_iff₀ hden]
    nlinarith
  exact hbound.trans_lt hlt_eps

/-- **Hölder regularity under `temperedWienerMeasure`**: `temperedWienerMeasure`-almost every path
`ω : TemperedWienerPath` is `(3 / 8)`-Hölder on `[0, T]` for every `T : ℝ≥0`. -/
theorem ae_memHolderOn_temperedWienerMeasure (T : ℝ≥0) :
    ∀ᵐ ω : TemperedWienerPath ∂temperedWienerMeasure,
      MemHolderOn (3 / 8 : ℝ≥0) (fun s : ℝ ↦ ω s) (Set.Icc 0 (T : ℝ)) := by
  have hpre : IsPreBrownianReal (fun (t : ℝ≥0) (ω : TwoSidedWienerPath) ↦ ω (t : ℝ))
      twoSidedWienerMeasure :=
    isBrownianReal_pos_twoSidedWienerMeasure.toIsPreBrownianReal
  have hind : (fun (t : ℝ≥0) (ω : TwoSidedWienerPath) ↦ ω (t : ℝ)) ≡ᵐ[twoSidedWienerMeasure]
      hpre.mk (fun (t : ℝ≥0) (ω : TwoSidedWienerPath) ↦ ω (t : ℝ)) :=
    (hpre.isModification_mk).indistinguishable_of_continuous
      (Filter.Eventually.of_forall fun ω ↦ (map_continuous ω).comp NNReal.continuous_coe)
      (Filter.Eventually.of_forall (hpre.continuous_mk))
  have hae_wiener : ∀ᵐ ω : TwoSidedWienerPath ∂twoSidedWienerMeasure,
      MemHolderOn (3 / 8 : ℝ≥0) (fun s : ℝ ↦ ω s) (Set.Icc 0 (T : ℝ)) := by
    filter_upwards [hind] with ω hω
    obtain ⟨C, hC⟩ :=
      hpre.memHolderOn_mk_Icc ω (by norm_num : (0 : ℝ) < ((3 / 8 : ℝ≥0) : ℝ))
        (by norm_num : ((3 / 8 : ℝ≥0) : ℝ) < 1 / 2) T
    refine ⟨C, fun s hs r hr ↦ ?_⟩
    rw [edist_dist, edist_dist]
    have hs_mk : ω s = hpre.mk (fun (u : ℝ≥0) (ω' : TwoSidedWienerPath) ↦ ω' (u : ℝ))
        s.toNNReal ω := by
      have := hω s.toNNReal
      rwa [Real.coe_toNNReal s hs.1] at this
    have hr_mk : ω r = hpre.mk (fun (u : ℝ≥0) (ω' : TwoSidedWienerPath) ↦ ω' (u : ℝ))
        r.toNNReal ω := by
      have := hω r.toNNReal
      rwa [Real.coe_toNNReal r hr.1] at this
    change ENNReal.ofReal (dist (ω s) (ω r)) ≤
      (C : ℝ≥0∞) * ENNReal.ofReal (dist s r) ^ ((3 / 8 : ℝ≥0) : ℝ)
    rw [hs_mk, hr_mk]
    have hhs : s.toNNReal ∈ Set.Icc 0 T := ⟨s.toNNReal.2, Real.toNNReal_le_iff_le_coe.mpr hs.2⟩
    have hhr : r.toNNReal ∈ Set.Icc 0 T := ⟨r.toNNReal.2, Real.toNNReal_le_iff_le_coe.mpr hr.2⟩
    have hhold := hC s.toNNReal hhs r.toNNReal hhr
    rw [edist_dist, edist_dist] at hhold
    have hed : dist s.toNNReal r.toNNReal = dist s r := by
      change dist (s.toNNReal : ℝ) (r.toNNReal : ℝ) = dist s r
      rw [Real.coe_toNNReal s hs.1, Real.coe_toNNReal r hr.1]
    rw [hed] at hhold
    exact hhold
  have hmp : MeasurePreserving TemperedWienerPath.toTwoSided
      temperedWienerMeasure twoSidedWienerMeasure := by
    refine ⟨TemperedWienerPath.measurable_toTwoSided, ?_⟩
    rw [temperedWienerMeasure_def, TemperedWienerPath.measurableEmbedding_toTwoSided.map_comap,
      TemperedWienerPath.range_toTwoSided]
    exact Measure.restrict_eq_self_of_ae_mem ae_mem_temperedWienerSet
  exact hmp.quasiMeasurePreserving.ae hae_wiener

private lemma sum_sub_prod_midpoint_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℕ → ℝ) (b : ℕ → E) (n : ℕ) :
    (∑ k ∈ Finset.range n, ((a (k + 1) - a k) / 2) • (b (k + 1) + b k)) +
        (∑ k ∈ Finset.range n, ((a (k + 1) + a k) / 2) • (b (k + 1) - b k)) =
      a n • b n - a 0 • b 0 := by
  have hterm : ∀ k : ℕ,
      ((a (k + 1) - a k) / 2) • (b (k + 1) + b k) +
        ((a (k + 1) + a k) / 2) • (b (k + 1) - b k) =
      a (k + 1) • b (k + 1) - a k • b k := fun k ↦ by
    rw [smul_add, smul_sub, sub_div, add_div, sub_smul, add_smul]
    module
  rw [← Finset.sum_add_distrib]
  simp_rw [hterm]
  exact Finset.sum_range_sub (fun k ↦ a k • b k) n

private lemma abs_exp_sub_exp_sub_midpoint_mul_le (α z₀ z₁ M : ℝ)
    (hz₀ : |α * z₀| ≤ M) (hz₁ : |α * z₁| ≤ M) :
    |Real.exp (α * z₁) - Real.exp (α * z₀) -
        (α * ((Real.exp (α * z₁) + Real.exp (α * z₀)) / 2)) * (z₁ - z₀)| ≤
      (Real.exp M * |α| ^ 3 / 2) * |z₁ - z₀| ^ 3 := by
  let d : ℝ := z₁ - z₀
  let f : ℝ → ℝ := fun r ↦ Real.exp (α * r)
  have hf_diff : ∀ r : ℝ, HasDerivAt f (α * Real.exp (α * r)) r := fun r ↦
    (((hasDerivAt_id r).const_mul α).exp).congr_deriv (by simp [id_eq]; ring)
  let h : ℝ → ℝ := fun s ↦ f (z₀ + s * d) - f z₀ -
    (s * d / 2) * (α * f (z₀ + s * d) + α * f z₀)
  have hh0 : h 0 = 0 := by simp [h]
  have hh1 : h 1 = Real.exp (α * z₁) - Real.exp (α * z₀) -
      (α * ((Real.exp (α * z₁) + Real.exp (α * z₀)) / 2)) * (z₁ - z₀) := by
    simp only [h, f, d, one_mul, add_sub_cancel]
    ring
  have hderiv : ∀ s : ℝ, HasDerivAt h
      ((d / 2) * (α * f (z₀ + s * d) - α * f z₀) -
        (s * α ^ 2 * d ^ 2 / 2) * Real.exp (α * (z₀ + s * d))) s := fun s ↦ by
    have hs_lin : HasDerivAt (fun u : ℝ ↦ z₀ + u * d) d s := by
      simpa using ((hasDerivAt_id s).mul_const d).const_add z₀
    have hf_comp : HasDerivAt (fun u : ℝ ↦ f (z₀ + u * d))
        (α * Real.exp (α * (z₀ + s * d)) * d) s := by
      simpa [Function.comp_def] using (hf_diff (z₀ + s * d)).comp s hs_lin
    have hlin2 : HasDerivAt (fun u : ℝ ↦ u * d / 2) (d / 2) s := by
      simpa using ((hasDerivAt_id s).mul_const d).div_const 2
    have hsum_comp : HasDerivAt (fun u : ℝ ↦ α * f (z₀ + u * d) + α * f z₀)
        (α * (α * Real.exp (α * (z₀ + s * d)) * d)) s := by
      simpa using (hf_comp.const_mul α).add_const (α * f z₀)
    have hprod := hlin2.mul hsum_comp
    have hsub := (hf_comp.sub_const (f z₀)).sub hprod
    refine hsub.congr_deriv ?_
    dsimp only [f]
    ring
  have hbd_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖(d / 2) * (α * f (z₀ + s * d) - α * f z₀) -
        (s * α ^ 2 * d ^ 2 / 2) * Real.exp (α * (z₀ + s * d))‖ ≤
        (Real.exp M * |α| ^ 3 / 2) * |d| ^ 3 := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    have hs1 : s ≤ 1 := hs.2
    have hmid_mem : ∀ u ∈ Set.Icc (0 : ℝ) 1, |α * (z₀ + u * d)| ≤ M := fun u hu ↦ by
      have heq : α * (z₀ + u * d) = (1 - u) * (α * z₀) + u * (α * z₁) := by
        dsimp only [d]; ring
      rw [heq]
      have hu1 : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
      have hu0 : 0 ≤ u := hu.1
      calc |(1 - u) * (α * z₀) + u * (α * z₁)|
          ≤ |(1 - u) * (α * z₀)| + |u * (α * z₁)| := abs_add_le _ _
        _ = (1 - u) * |α * z₀| + u * |α * z₁| := by
            rw [abs_mul (1 - u), abs_mul u, abs_of_nonneg hu1, abs_of_nonneg hu0]
        _ ≤ (1 - u) * M + u * M := by gcongr
        _ = M := by ring
    rcases eq_or_lt_of_le hs0 with rfl | hs_pos
    · simp only [zero_mul, add_zero, sub_self, mul_zero, zero_div, norm_zero]
      positivity
    · let g₁ : ℝ → ℝ := fun u ↦ α * f (z₀ + u * d)
      have hg₁_deriv : ∀ u : ℝ, HasDerivAt g₁ (α ^ 2 * d * Real.exp (α * (z₀ + u * d))) u :=
        fun u ↦ by
          have hs_lin : HasDerivAt (fun w : ℝ ↦ z₀ + w * d) d u := by
            simpa using ((hasDerivAt_id u).mul_const d).const_add z₀
          have hfc : HasDerivAt (fun w : ℝ ↦ f (z₀ + w * d))
              (α * Real.exp (α * (z₀ + u * d)) * d) u := by
            simpa [Function.comp_def] using (hf_diff (z₀ + u * d)).comp u hs_lin
          exact (hfc.const_mul α).congr_deriv (by ring)
      have hg₁_cont : ContinuousOn g₁ (Set.Icc 0 s) :=
        fun u _ ↦ (hg₁_deriv u).continuousAt.continuousWithinAt
      obtain ⟨η, ⟨hη0, hηs⟩, hslope⟩ := exists_hasDerivAt_eq_slope g₁
        (fun u ↦ α ^ 2 * d * Real.exp (α * (z₀ + u * d))) hs_pos hg₁_cont
        fun u _ ↦ hg₁_deriv u
      have hg₁_sub : α * f (z₀ + s * d) - α * f z₀ =
          s * α ^ 2 * d * Real.exp (α * (z₀ + η * d)) := by
        have h1 : g₁ s - g₁ 0 = α ^ 2 * d * Real.exp (α * (z₀ + η * d)) * (s - 0) := by
          rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hs_pos.ne')]
        simpa [g₁, sub_zero] using h1.trans (by ring)
      have hdiff_expr : (d / 2) * (α * f (z₀ + s * d) - α * f z₀) -
            (s * α ^ 2 * d ^ 2 / 2) * Real.exp (α * (z₀ + s * d)) =
          (s * α ^ 2 * d ^ 2 / 2) * (Real.exp (α * (z₀ + η * d)) -
            Real.exp (α * (z₀ + s * d))) := by
        rw [hg₁_sub]; ring
      have hη1 : η ∈ Set.Icc (0 : ℝ) 1 := ⟨hη0.le, hηs.le.trans hs1⟩
      have hexp_diff : |Real.exp (α * (z₀ + η * d)) - Real.exp (α * (z₀ + s * d))| ≤
          Real.exp M * |α| * |d| := by
        let φ : ℝ → ℝ := fun u ↦ Real.exp (α * (z₀ + u * d))
        have hφ_deriv : ∀ u : ℝ, HasDerivAt φ (α * d * Real.exp (α * (z₀ + u * d))) u :=
          fun u ↦ by
            have hl : HasDerivAt (fun w : ℝ ↦ α * (z₀ + w * d)) (α * d) u := by
              have hw : HasDerivAt (fun w : ℝ ↦ z₀ + w * d) d u := by
                simpa using ((hasDerivAt_id u).mul_const d).const_add z₀
              exact hw.const_mul α
            exact (hl.exp).congr_deriv (by ring)
        have hφ_bd : ∀ u ∈ Set.Icc (0 : ℝ) 1,
            ‖α * d * Real.exp (α * (z₀ + u * d))‖ ≤ Real.exp M * |α| * |d| := fun u hu ↦ by
          have hexp_u : Real.exp (α * (z₀ + u * d)) ≤ Real.exp M :=
            Real.exp_le_exp.mpr ((le_abs_self _).trans (hmid_mem u hu))
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
          calc |α| * |d| * Real.exp (α * (z₀ + u * d))
              ≤ |α| * |d| * Real.exp M := mul_le_mul_of_nonneg_left hexp_u (by positivity)
            _ = Real.exp M * |α| * |d| := by ring
        have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun u _ ↦ (hφ_deriv u).hasDerivWithinAt) hφ_bd (convex_Icc 0 1) hs hη1
        have hdist : ‖η - s‖ ≤ 1 := by
          rw [Real.norm_eq_abs, abs_sub_le_iff]
          constructor <;> linarith [hη1.1, hη1.2, hs0, hs1]
        have h1 : |φ η - φ s| ≤ Real.exp M * |α| * |d| * ‖η - s‖ := by
          simpa [Real.norm_eq_abs] using hm
        exact h1.trans (mul_le_of_le_one_right (by positivity) hdist)
      have hs_le1 : s * |α| ^ 2 * |d| ^ 2 / 2 ≤ |α| ^ 2 * |d| ^ 2 / 2 := by
        have h1 : s * (|α| ^ 2 * |d| ^ 2) ≤ 1 * (|α| ^ 2 * |d| ^ 2) :=
          mul_le_mul_of_nonneg_right hs1 (by positivity)
        linarith
      have hmid_calc : |s * α ^ 2 * d ^ 2 / 2| = s * |α| ^ 2 * |d| ^ 2 / 2 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_mul,
          abs_of_nonneg hs0, abs_pow α 2, abs_pow d 2]
      rw [Real.norm_eq_abs, hdiff_expr, abs_mul, hmid_calc]
      calc (s * |α| ^ 2 * |d| ^ 2 / 2) *
              |Real.exp (α * (z₀ + η * d)) - Real.exp (α * (z₀ + s * d))|
          ≤ (|α| ^ 2 * |d| ^ 2 / 2) * (Real.exp M * |α| * |d|) :=
            mul_le_mul hs_le1 hexp_diff (abs_nonneg _) (by positivity)
        _ = (Real.exp M * |α| ^ 3 / 2) * |d| ^ 3 := by ring
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ ↦ (hderiv s).hasDerivWithinAt) hbd_deriv (convex_Icc 0 1)
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hmvh : |h 1 - h 0| ≤ (Real.exp M * |α| ^ 3 / 2) * |d| ^ 3 * |1 - 0| := by
    simpa [Real.norm_eq_abs] using hmv
  simpa [hh0, hh1] using hmvh

private lemma tendsto_cross_stieltjes_zero {z e : ℝ → ℝ} {v v' : ℝ → L2Z} {t : ℝ} (ht : 0 < t)
    (hz_cont : ContinuousOn z (Set.Icc 0 t)) (he_cont : ContinuousOn e (Set.Icc 0 t))
    (hv_cont : ContinuousOn v (Set.Icc 0 t)) (hv'_cont : ContinuousOn v' (Set.Icc 0 t))
    (hv_deriv : ∀ s ∈ Set.Icc 0 t, HasDerivWithinAt v (v' s) (Set.Icc 0 t) s) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1),
        ((z (t * ((k + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) -
            z (t * (k : ℝ) / ((N + 1 : ℕ) : ℝ))) *
          ((e (t * ((k + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) -
              e (t * (k : ℝ) / ((N + 1 : ℕ) : ℝ))) / 4)) •
          (v (t * ((k + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) -
            v (t * (k : ℝ) / ((N + 1 : ℕ) : ℝ))))
      atTop (𝓝 0) := by
  obtain ⟨Mv₀, hMv₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hv'_cont
  let Mv : ℝ := max 0 Mv₀
  have hMv_nn : 0 ≤ Mv := le_max_left _ _
  have hint_v : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t → v b - v a = ∫ s in a..b, v' s :=
    fun a b ha hab hb ↦ by
      have hsub := Set.Icc_subset_Icc ha hb
      have hder : ∀ x ∈ Set.Ioo a b, HasDerivAt v (v' x) x := fun x hx ↦
        (hv_deriv x ⟨ha.trans hx.1.le, hx.2.le.trans hb⟩).hasDerivAt
          (Icc_mem_nhds (ha.trans_lt hx.1) (hx.2.trans_le hb))
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hv_cont.mono hsub) hder
        ((hv'_cont.mono hsub).intervalIntegrable_of_Icc hab)).symm
  have hv_lip : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t → ‖v b - v a‖ ≤ Mv * (b - a) :=
    fun a b ha hab hb ↦ by
      rw [hint_v a b ha hab hb]
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := Mv) (a := a) (b := b)
        (f := v') fun s hs ↦ by
          rw [Set.uIoc_of_le hab] at hs
          exact (hMv₀ s ⟨ha.trans hs.1.le, hs.2.trans hb⟩).trans (le_max_right _ _)
      simpa [abs_of_nonneg (sub_nonneg.mpr hab), mul_comm] using hnorm
  obtain ⟨Mz₀, hMz₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hz_cont
  let Mz : ℝ := max 0 Mz₀
  have hMz_nn : 0 ≤ Mz := le_max_left _ _
  have huc_e : UniformContinuousOn e (Set.Icc 0 t) :=
    isCompact_Icc.uniformContinuousOn_of_continuous he_cont
  rw [Metric.tendsto_nhds]
  intro ε hε
  let K : ℝ := (2 * Mz) * Mv * t / 4 + 1
  have hK_pos : 0 < K := by positivity
  obtain ⟨δ, hδ, huc_δ⟩ := Metric.uniformContinuousOn_iff.mp huc_e (ε / K) (by positivity)
  filter_upwards [eventually_unifPart_mesh_lt ht.le hδ] with N ⟨hp_mem, hp_mono, hp_diff, hmesh_lt⟩
  let n : ℕ := N + 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let p_pt : ℕ → ℝ := fun k ↦ t * (k : ℝ) / (n : ℝ)
  have hterm_le : ∀ k ∈ Finset.range n,
      ‖((z (p_pt (k + 1)) - z (p_pt k)) * ((e (p_pt (k + 1)) - e (p_pt k)) / 4)) •
          (v (p_pt (k + 1)) - v (p_pt k))‖ ≤
        ((2 * Mz) * (ε / K) / 4) * (Mv * (t / (n : ℝ))) := fun k hk ↦ by
    have hk_lt : k < n := Finset.mem_range.mp hk
    have hm1 := hp_mem (k + 1) hk_lt
    have hm0 := hp_mem k hk_lt.le
    have hz_diff : |z (p_pt (k + 1)) - z (p_pt k)| ≤ 2 * Mz := by
      have hz1 : |z (p_pt (k + 1))| ≤ Mz :=
        (Real.norm_eq_abs _ ▸ hMz₀ _ hm1).trans (le_max_right _ _)
      have hz0 : |z (p_pt k)| ≤ Mz :=
        (Real.norm_eq_abs _ ▸ hMz₀ _ hm0).trans (le_max_right _ _)
      calc |z (p_pt (k + 1)) - z (p_pt k)|
          ≤ |z (p_pt (k + 1))| + |z (p_pt k)| := abs_sub _ _
        _ ≤ Mz + Mz := add_le_add hz1 hz0
        _ = 2 * Mz := (two_mul Mz).symm
    have he_diff : |e (p_pt (k + 1)) - e (p_pt k)| ≤ ε / K := by
      have hdist_k : dist (p_pt (k + 1)) (p_pt k) < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hp_mono k)), hp_diff k]
        exact hmesh_lt
      exact le_of_lt (Real.dist_eq _ _ ▸ huc_δ _ hm1 _ hm0 hdist_k)
    have hv_diff : ‖v (p_pt (k + 1)) - v (p_pt k)‖ ≤ Mv * (t / (n : ℝ)) := by
      have h := hv_lip (p_pt k) (p_pt (k + 1)) hm0.1 (hp_mono k) hm1.2
      rwa [hp_diff k] at h
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have he_div : |e (p_pt (k + 1)) - e (p_pt k)| / 4 ≤ (ε / K) / 4 :=
      div_le_div_of_nonneg_right he_diff (by norm_num)
    have hprod1 : |z (p_pt (k + 1)) - z (p_pt k)| * (|e (p_pt (k + 1)) - e (p_pt k)| / 4) ≤
        (2 * Mz) * ((ε / K) / 4) :=
      mul_le_mul hz_diff he_div (by positivity) (by positivity)
    exact (mul_le_mul hprod1 hv_diff (norm_nonneg _) (by positivity)).trans_eq (by ring)
  rw [dist_zero_right]
  have hsum_bd : ‖∑ k ∈ Finset.range n,
        ((z (p_pt (k + 1)) - z (p_pt k)) * ((e (p_pt (k + 1)) - e (p_pt k)) / 4)) •
          (v (p_pt (k + 1)) - v (p_pt k))‖ ≤
      (ε / K) * ((2 * Mz) * Mv * t / 4) := by
    calc ‖∑ k ∈ Finset.range n,
            ((z (p_pt (k + 1)) - z (p_pt k)) * ((e (p_pt (k + 1)) - e (p_pt k)) / 4)) •
              (v (p_pt (k + 1)) - v (p_pt k))‖
        ≤ ∑ k ∈ Finset.range n,
            ‖((z (p_pt (k + 1)) - z (p_pt k)) * ((e (p_pt (k + 1)) - e (p_pt k)) / 4)) •
              (v (p_pt (k + 1)) - v (p_pt k))‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ Finset.range n, ((2 * Mz) * (ε / K) / 4) * (Mv * (t / (n : ℝ))) :=
          Finset.sum_le_sum hterm_le
      _ = (n : ℝ) * (((2 * Mz) * (ε / K) / 4) * (Mv * (t / (n : ℝ)))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = (ε / K) * ((2 * Mz) * Mv * t / 4) := by field_simp [hn_pos.ne']
  refine hsum_bd.trans_lt ?_
  rw [mul_comm, ← mul_div_assoc, div_lt_iff₀ hK_pos]
  dsimp only [K]
  nlinarith

private lemma tendsto_exp_err_stieltjes_zero (ω : TemperedWienerPath) {α t : ℝ} (ht : 0 < t)
    (hα : α ≠ 0) {v : ℝ → L2Z} (hv_cont : ContinuousOn v (Set.Icc 0 t))
    {γ : ℝ≥0} (hγ : 1 / 3 < (γ : ℝ))
    (hω_hold : MemHolderOn γ (fun s : ℝ ↦ ω s) (Set.Icc 0 t)) :
    let z : ℝ → ℝ := fun s ↦ ouVar (temperedWienerShift s ω)
    let e : ℝ → ℝ := fun s ↦ Real.exp (α * z s)
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1),
        ((e (t * ((k + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) -
            e (t * (k : ℝ) / ((N + 1 : ℕ) : ℝ)) -
          α * ((e (t * ((k + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) +
            e (t * (k : ℝ) / ((N + 1 : ℕ) : ℝ))) / 2) *
            (z (t * ((k + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) -
              z (t * (k : ℝ) / ((N + 1 : ℕ) : ℝ)))) / (2 * α)) •
          (v (t * ((k + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) +
            v (t * (k : ℝ) / ((N + 1 : ℕ) : ℝ))))
      atTop (𝓝 0) := by
  intro z e
  let y : ℝ → ℝ := fun s ↦ z s - ω s
  have hz_cont : Continuous z := continuous_ouVar_temperedWienerShift ω
  have hy_deriv : ∀ s : ℝ, HasDerivAt y (-z s) s := fun s ↦
    hasDerivAt_ouVar_sub_eval ω s
  let γ' : ℝ≥0 := min γ 1
  have hγ'_gt : (1 / 3 : ℝ) < (γ' : ℝ) := lt_min hγ (by norm_num)
  have hγ'_le1 : (γ' : ℝ) ≤ 1 := min_le_right _ _
  have hω_hold' : MemHolderOn γ' (fun s : ℝ ↦ ω s) (Set.Icc 0 t) :=
    hω_hold.of_le (min_le_left _ _) (isCompact_Icc (a := (0 : ℝ)) (b := t)).isBounded
  rcases memHolderOn_iff.mp hω_hold' with ⟨Cω, hCω⟩
  obtain ⟨Mz_abs₀, hMz_abs₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuousOn_const (c := α)).mul hz_cont.continuousOn)
  obtain ⟨Mv_sup₀, hMv_sup₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hv_cont
  let Mz_abs : ℝ := max 0 Mz_abs₀
  let Mv_sup : ℝ := max 0 Mv_sup₀
  have hz_mem_y : ∃ My : ℝ, 0 ≤ My ∧ ∀ a b : ℝ, a ∈ Set.Icc 0 t → b ∈ Set.Icc 0 t →
      |y b - y a| ≤ My * |b - a| := by
    obtain ⟨My₀, hMy₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hz_cont.neg.continuousOn
    refine ⟨max 0 My₀, le_max_left _ _, fun a b ha hb ↦ ?_⟩
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ ↦ (hy_deriv s).hasDerivWithinAt)
      (fun s hs ↦ (hMy₀ s hs).trans (le_max_right (0 : ℝ) My₀)) (convex_Icc 0 t) ha hb
    simpa [Real.norm_eq_abs] using hm
  rcases hz_mem_y with ⟨My, hMy_nn, hy_lip⟩
  have hω_sub_hold : ∀ a b : ℝ, a ∈ Set.Icc 0 t → b ∈ Set.Icc 0 t →
      |ω b - ω a| ≤ (Cω : ℝ) * |b - a| ^ (γ' : ℝ) := fun a b ha hb ↦ by
    have hed := hCω.edist_le hb ha
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq] at hed
    have hpow : ENNReal.ofReal |b - a| ^ (γ' : ℝ) = ENNReal.ofReal (|b - a| ^ (γ' : ℝ)) :=
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (b - a)) γ'.2
    rw [hpow, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg Cω)] at hed
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hed
  have h_lip_y_rpow : ∀ a b : ℝ, a ∈ Set.Icc 0 t → b ∈ Set.Icc 0 t →
      |b - a| ≤ t ^ (1 - (γ' : ℝ)) * |b - a| ^ (γ' : ℝ) := fun a b ha hb ↦ by
    rcases eq_or_ne (b - a) 0 with h0 | hne
    · simp only [h0, abs_zero]
      positivity
    · have hab_pos : 0 < |b - a| := abs_pos.mpr hne
      have hab_le_t : |b - a| ≤ t := by
        rw [abs_sub_le_iff]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
      have h1 : |b - a| ^ (1 - (γ' : ℝ)) ≤ t ^ (1 - (γ' : ℝ)) :=
        Real.rpow_le_rpow hab_pos.le hab_le_t (sub_nonneg.mpr hγ'_le1)
      have hrpow : |b - a| ^ (1 - (γ' : ℝ)) * |b - a| ^ (γ' : ℝ) = |b - a| := by
        rw [← Real.rpow_add hab_pos, sub_add_cancel, Real.rpow_one]
      calc |b - a| = |b - a| ^ (1 - (γ' : ℝ)) * |b - a| ^ (γ' : ℝ) := hrpow.symm
        _ ≤ t ^ (1 - (γ' : ℝ)) * |b - a| ^ (γ' : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hab_pos.le _)
  let K_z : ℝ := (Cω : ℝ) + My * t ^ (1 - (γ' : ℝ))
  have hz_hold : ∀ a b : ℝ, a ∈ Set.Icc 0 t → b ∈ Set.Icc 0 t →
      |z b - z a| ≤ K_z * |b - a| ^ (γ' : ℝ) := fun a b ha hb ↦ by
    have hsplit : z b - z a = (ω b - ω a) + (y b - y a) := by dsimp only [y]; ring
    rw [hsplit]
    calc |(ω b - ω a) + (y b - y a)|
        ≤ |ω b - ω a| + |y b - y a| := abs_add_le _ _
      _ ≤ (Cω : ℝ) * |b - a| ^ (γ' : ℝ) + My * (t ^ (1 - (γ' : ℝ)) * |b - a| ^ (γ' : ℝ)) :=
          add_le_add (hω_sub_hold a b ha hb)
            ((hy_lip a b ha hb).trans (mul_le_mul_of_nonneg_left (h_lip_y_rpow a b ha hb) hMy_nn))
      _ = K_z * |b - a| ^ (γ' : ℝ) := by dsimp only [K_z]; ring
  let C_err : ℝ := ((Real.exp Mz_abs * |α| ^ 3 / 2) * K_z ^ 3 * (2 * Mv_sup) / (2 * |α|)) *
    t ^ (3 * (γ' : ℝ))
  have hC_err_nn : 0 ≤ C_err := by positivity
  have hexp_pos : 0 < 3 * (γ' : ℝ) - 1 := by linarith
  have hlim_up : Tendsto (fun N : ℕ ↦ C_err * ((N + 1 : ℕ) : ℝ) ^ (-(3 * (γ' : ℝ) - 1)))
      atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hexp_pos).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).const_mul C_err
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_up
    (fun _ ↦ norm_nonneg _) fun N ↦ ?_
  let n : ℕ := N + 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let p_pt : ℕ → ℝ := fun k ↦ t * (k : ℝ) / (n : ℝ)
  have hp_mem : ∀ k ≤ n, p_pt k ∈ Set.Icc (0 : ℝ) t := fun k hk ↦
    unifPart_mem ht.le (Nat.succ_pos N) hk
  have hp_diff : ∀ k : ℕ, |p_pt (k + 1) - p_pt k| = t / (n : ℝ) := fun k ↦ by
    have h : p_pt (k + 1) - p_pt k = t / (n : ℝ) := unifPart_diff t n k
    rw [h, abs_of_pos (div_pos ht hn_pos)]
  have hterm_le : ∀ k ∈ Finset.range n,
      ‖((e (p_pt (k + 1)) - e (p_pt k) -
          α * ((e (p_pt (k + 1)) + e (p_pt k)) / 2) *
            (z (p_pt (k + 1)) - z (p_pt k))) / (2 * α)) •
          (v (p_pt (k + 1)) + v (p_pt k))‖ ≤
        C_err * (n : ℝ) ^ (-(3 * (γ' : ℝ))) := fun k hk ↦ by
    have hk_lt : k < n := Finset.mem_range.mp hk
    have hm1 := hp_mem (k + 1) hk_lt
    have hm0 := hp_mem k hk_lt.le
    have hM0 : |α * z (p_pt k)| ≤ Mz_abs :=
      (Real.norm_eq_abs _ ▸ hMz_abs₀ _ hm0).trans (le_max_right _ _)
    have hM1 : |α * z (p_pt (k + 1))| ≤ Mz_abs :=
      (Real.norm_eq_abs _ ▸ hMz_abs₀ _ hm1).trans (le_max_right _ _)
    have hexp_err := abs_exp_sub_exp_sub_midpoint_mul_le α (z (p_pt k)) (z (p_pt (k + 1)))
      Mz_abs hM0 hM1
    have hz_k := hz_hold (p_pt k) (p_pt (k + 1)) hm0 hm1
    rw [hp_diff k] at hz_k
    have hz_pow : |z (p_pt (k + 1)) - z (p_pt k)| ^ 3 ≤
        K_z ^ 3 * (t / (n : ℝ)) ^ (3 * (γ' : ℝ)) := by
      calc |z (p_pt (k + 1)) - z (p_pt k)| ^ 3
          ≤ (K_z * (t / (n : ℝ)) ^ (γ' : ℝ)) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hz_k 3
        _ = K_z ^ 3 * ((t / (n : ℝ)) ^ (γ' : ℝ)) ^ 3 := by ring
        _ = K_z ^ 3 * (t / (n : ℝ)) ^ (3 * (γ' : ℝ)) := by
            rw [← Real.rpow_natCast ((t / (n : ℝ)) ^ (γ' : ℝ)) 3,
              ← Real.rpow_mul (by positivity), Nat.cast_ofNat, mul_comm (γ' : ℝ) 3]
    have hv_sum : ‖v (p_pt (k + 1)) + v (p_pt k)‖ ≤ 2 * Mv_sup := by
      have hv1 : ‖v (p_pt (k + 1))‖ ≤ Mv_sup := (hMv_sup₀ _ hm1).trans (le_max_right _ _)
      have hv0 : ‖v (p_pt k)‖ ≤ Mv_sup := (hMv_sup₀ _ hm0).trans (le_max_right _ _)
      exact (norm_add_le _ _).trans (by linarith)
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hstep1 : |e (p_pt (k + 1)) - e (p_pt k) -
          α * ((e (p_pt (k + 1)) + e (p_pt k)) / 2) *
            (z (p_pt (k + 1)) - z (p_pt k))| / (2 * |α|) ≤
        ((Real.exp Mz_abs * |α| ^ 3 / 2) * K_z ^ 3 / (2 * |α|)) *
          (t / (n : ℝ)) ^ (3 * (γ' : ℝ)) := by
      have hnum : |e (p_pt (k + 1)) - e (p_pt k) -
            α * ((e (p_pt (k + 1)) + e (p_pt k)) / 2) *
              (z (p_pt (k + 1)) - z (p_pt k))| ≤
          (Real.exp Mz_abs * |α| ^ 3 / 2) * (K_z ^ 3 * (t / (n : ℝ)) ^ (3 * (γ' : ℝ))) :=
        hexp_err.trans (mul_le_mul_of_nonneg_left hz_pow (by positivity))
      exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by ring)
    have hrpow_tn : (t / (n : ℝ)) ^ (3 * (γ' : ℝ)) =
        t ^ (3 * (γ' : ℝ)) * (n : ℝ) ^ (-(3 * (γ' : ℝ))) := by
      rw [Real.div_rpow ht.le hn_pos.le, Real.rpow_neg hn_pos.le, div_eq_mul_inv]
    calc |e (p_pt (k + 1)) - e (p_pt k) -
            α * ((e (p_pt (k + 1)) + e (p_pt k)) / 2) *
              (z (p_pt (k + 1)) - z (p_pt k))| / (2 * |α|) *
            ‖v (p_pt (k + 1)) + v (p_pt k)‖
        ≤ (((Real.exp Mz_abs * |α| ^ 3 / 2) * K_z ^ 3 / (2 * |α|)) *
              (t / (n : ℝ)) ^ (3 * (γ' : ℝ))) * (2 * Mv_sup) :=
            mul_le_mul hstep1 hv_sum (norm_nonneg _) (by positivity)
      _ = C_err * (n : ℝ) ^ (-(3 * (γ' : ℝ))) := by
            rw [hrpow_tn]; dsimp only [C_err]; ring
  calc ‖∑ k ∈ Finset.range n,
          ((e (p_pt (k + 1)) - e (p_pt k) -
            α * ((e (p_pt (k + 1)) + e (p_pt k)) / 2) *
              (z (p_pt (k + 1)) - z (p_pt k))) / (2 * α)) •
            (v (p_pt (k + 1)) + v (p_pt k))‖
      ≤ ∑ k ∈ Finset.range n,
          ‖((e (p_pt (k + 1)) - e (p_pt k) -
            α * ((e (p_pt (k + 1)) + e (p_pt k)) / 2) *
              (z (p_pt (k + 1)) - z (p_pt k))) / (2 * α)) •
            (v (p_pt (k + 1)) + v (p_pt k))‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ Finset.range n, C_err * (n : ℝ) ^ (-(3 * (γ' : ℝ))) :=
        Finset.sum_le_sum hterm_le
    _ = C_err * ((n : ℝ) * (n : ℝ) ^ (-(3 * (γ' : ℝ)))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ = C_err * (n : ℝ) ^ (-(3 * (γ' : ℝ) - 1)) := by
        congr 1
        conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos]
        congr 1
        ring

/-- **Stratonovich integral identity (Eq. (3.4))**: along every `γ`-Hölder sample path
`ω : TemperedWienerPath` with `1 / 3 < γ` on `[0, t]` (which holds `temperedWienerMeasure`-a.e.,
see `ae_memHolderOn_temperedWienerMeasure`), for
`u s = conjugatedPorousRDS Φ hΦ lam hlam α g s.toNNReal ω u₀`, the uniform-partition Stratonovich
midpoint Riemann–Stieltjes sums `∑_{k=0}^N ((ω(t_{k+1}) - ω(t_k)) / 2) • (u t_{k+1} + u t_k)`
converge to `strat ∈ L2Z` satisfying Eq. (3.4):
`u t - u₀ = ∫_0^t (-opA (phiMap Φ hΦ (u s)) - lam • (u s + powSignMap p hΦ.one_lt_p (u s)) + g) ds +
α • strat`. -/
theorem conjugatedPorousRDS_stratonovich_integral_eq {p c₁ c₂ : ℝ} (Φ : ℝ → ℝ)
    (hΦ : HasCond0 Φ p c₁ c₂) (lam : ℝ) (hlam : 0 < lam) (α : ℝ) (g : L2Z)
    (ω : TemperedWienerPath) (u₀ : L2Z) {t : ℝ} (ht : 0 < t)
    {γ : ℝ≥0} (hγ : 1 / 3 < (γ : ℝ))
    (hω_hold : MemHolderOn γ (fun s : ℝ ↦ ω s) (Set.Icc 0 t)) :
    let u : ℝ → L2Z := fun s ↦
      conjugatedPorousRDS Φ hΦ lam hlam α g s.toNNReal ω u₀
    ∃ strat : L2Z,
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1),
          ((ω (t * ((k + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) -
              ω (t * (k : ℝ) / ((N + 1 : ℕ) : ℝ))) / 2) •
            (u (t * ((k + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) +
              u (t * (k : ℝ) / ((N + 1 : ℕ) : ℝ))))
        atTop (𝓝 strat) ∧
      u t - u₀ =
        (∫ s in (0 : ℝ)..t,
          (-opA (phiMap Φ hΦ (u s)) -
            lam • (u s + powSignMap p hΦ.one_lt_p (u s)) + g)) +
          α • strat := by
  intro u
  let v₀ : L2Z := Real.exp (-α * ouVar ω) • u₀
  let v : ℝ → L2Z := fun s ↦ porousRDS Φ hΦ lam hlam α g s.toNNReal ω v₀
  let z : ℝ → ℝ := fun s ↦ ouVar (temperedWienerShift s ω)
  let e : ℝ → ℝ := fun s ↦ Real.exp (α * z s)
  let y : ℝ → ℝ := fun s ↦ z s - ω s
  have hz_cont : Continuous z := continuous_ouVar_temperedWienerShift ω
  have he_cont : Continuous e := Real.continuous_exp.comp (continuous_const.mul hz_cont)
  have hsol := isPorousSolutionOn_porousRDS Φ hΦ lam hlam α g ht ω v₀
  have hv_spec : ContinuousOn v (Set.Icc 0 t) ∧ v 0 = v₀ ∧
      ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivWithinAt v
        (porousDrift Φ hΦ lam α g (z s) (v s)) (Set.Icc 0 t) s :=
    (isPorousSolutionOn_iff Φ hΦ lam α g z v₀ t v).mp hsol
  let v' : ℝ → L2Z := fun s ↦ porousDrift Φ hΦ lam α g (z s) (v s)
  have hv'_cont : ContinuousOn v' (Set.Icc 0 t) :=
    continuousOn_porousDrift_comp Φ hΦ lam α g hz_cont.continuousOn hv_spec.1
  have hu_eq : ∀ s : ℝ, 0 ≤ s → u s = e s • v s := fun s hs ↦ by
    dsimp only [u, e, v, z, v₀]
    rw [conjugatedPorousRDS_apply, Real.coe_toNNReal s hs]
  have hu_cont : ContinuousOn u (Set.Icc 0 t) :=
    (he_cont.continuousOn.smul hv_spec.1).congr fun s hs ↦ hu_eq s hs.1
  let rhs : ℝ → L2Z := fun s ↦
    -opA (phiMap Φ hΦ (u s)) - lam • (u s + powSignMap p hΦ.one_lt_p (u s)) + g
  have hrhs_cont : ContinuousOn rhs (Set.Icc 0 t) := by
    have hphi : ContinuousOn (fun s ↦ phiMap Φ hΦ (u s)) (Set.Icc 0 t) := by
      have hlip : Continuous (phiMap Φ hΦ) := by
        rw [continuous_iff_continuousAt]; intro x
        rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
        have hp1 : 0 ≤ p - 1 := sub_nonneg.mpr hΦ.one_lt_p.le
        have hc : Continuous (fun w : L2Z ↦ c₁ * (1 + (‖w‖ + ‖x‖) ^ (p - 1)) * ‖w - x‖) :=
          (continuous_const.mul (continuous_const.add
            ((continuous_norm.add continuous_const).rpow_const fun _ ↦ Or.inr hp1))).mul
            (continuous_id.sub continuous_const).norm
        exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun w ↦ norm_phiMap_sub_le Φ hΦ w x)
          (by simpa using hc.tendsto x)
      exact hlip.comp_continuousOn hu_cont
    have hpows : ContinuousOn (fun s ↦ powSignMap p hΦ.one_lt_p (u s)) (Set.Icc 0 t) := by
      have hlip : Continuous (powSignMap p hΦ.one_lt_p) := by
        rw [continuous_iff_continuousAt]; intro x
        rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
        have hp1 : 0 ≤ p - 1 := sub_nonneg.mpr hΦ.one_lt_p.le
        have hc : Continuous (fun w : L2Z ↦ p * (max ‖w‖ ‖x‖) ^ (p - 1) * ‖w - x‖) :=
          (continuous_const.mul ((continuous_norm.max continuous_const).rpow_const
            fun _ ↦ Or.inr hp1)).mul (continuous_id.sub continuous_const).norm
        exact squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun w ↦ norm_powSignMap_sub_le p hΦ.one_lt_p w x)
          (by simpa using hc.tendsto x)
      exact hlip.comp_continuousOn hu_cont
    have hA : ContinuousOn (fun s ↦ -opA (phiMap Φ hΦ (u s))) (Set.Icc 0 t) :=
      (opA.continuous.comp_continuousOn hphi).neg
    have hlin : ContinuousOn (fun s ↦ lam • (u s + powSignMap p hΦ.one_lt_p (u s)))
        (Set.Icc 0 t) :=
      (continuousOn_const (c := lam)).smul (hu_cont.add hpows)
    exact (hA.sub hlin).add continuousOn_const
  have hint_ev : ∀ s ∈ Set.Icc (0 : ℝ) t,
      e s • v' s - (α * z s) • u s = rhs s := fun s hs ↦ by
    have he_pos : 0 < e s := Real.exp_pos _
    have he_cancel : e s * Real.exp (-α * z s) = 1 := by
      dsimp only [e]; rw [← Real.exp_add]; simp
    have hpow_smul : (e s) • powSignMap p hΦ.one_lt_p (v s) =
        (e s ^ (-(p - 1))) • powSignMap p hΦ.one_lt_p (u s) := by
      rw [hu_eq s hs.1]
      ext i
      rw [lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        powSignMap_apply, powSignMap_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        abs_mul, abs_of_pos he_pos, Real.mul_rpow he_pos.le (abs_nonneg _),
        Real.rpow_neg he_pos.le]
      have hne : e s ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos he_pos _).ne'
      field_simp
    dsimp only [v', rhs]
    rw [porousDrift_apply, smul_add, smul_sub, smul_add, smul_neg, smul_smul, he_cancel, one_smul,
      smul_smul, smul_smul, ← hu_eq s hs.1, smul_smul, he_cancel, one_smul]
    rw [show (e s * (lam * Real.exp (α * (p - 1) * z s))) • powSignMap p hΦ.one_lt_p (v s) =
        (lam * Real.exp (α * (p - 1) * z s)) • (e s • powSignMap p hΦ.one_lt_p (v s)) by
      rw [smul_smul]; ring_nf]
    rw [hpow_smul, smul_smul,
      show lam * Real.exp (α * (p - 1) * z s) * e s ^ (-(p - 1)) =
        lam * (Real.exp (α * (p - 1) * z s) * e s ^ (-(p - 1))) by ring]
    have he_p : Real.exp (α * (p - 1) * z s) * e s ^ (-(p - 1)) = 1 := by
      have h1 : Real.exp (α * (p - 1) * z s) = e s ^ (p - 1) := by
        dsimp only [e]; rw [← Real.exp_mul]; congr 1; ring
      rw [h1, Real.rpow_neg he_pos.le]
      have hne : e s ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos he_pos _).ne'
      field_simp
    rw [he_p, mul_one]
    rw [show (e s * (α * z s - lam)) • v s = (α * z s - lam) • u s by
      rw [hu_eq s hs.1, smul_smul]; ring_nf]
    rw [smul_add, sub_smul]
    module
  have hy_deriv : ∀ s : ℝ, HasDerivAt y (-z s) s := fun s ↦
    hasDerivAt_ouVar_sub_eval ω s
  have hy_cont : ContinuousOn y (Set.Icc 0 t) :=
    fun s _ ↦ (hy_deriv s).continuousAt.continuousWithinAt
  have hu0 : u 0 = u₀ := by
    rw [hu_eq 0 le_rfl]
    simp only [e, z, temperedWienerShift_zero, v, Real.toNNReal_zero, porousRDS_zero, v₀,
      smul_smul, ← Real.exp_add]
    simp
  have hS_y : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1),
        ((y (t * ((k + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) -
            y (t * (k : ℝ) / ((N + 1 : ℕ) : ℝ))) / 2) •
          (u (t * ((k + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) +
            u (t * (k : ℝ) / ((N + 1 : ℕ) : ℝ))))
      atTop (𝓝 (∫ s in (0 : ℝ)..t, (-z s) • u s)) :=
    tendsto_stieltjes_midpoint_left_of_hasDeriv ht hy_cont hz_cont.neg.continuousOn
      (fun s _ ↦ (hy_deriv s).hasDerivWithinAt) hu_cont
  by_cases hα : α = 0
  · subst hα
    have hu_eq_v : ∀ s ∈ Set.Icc (0 : ℝ) t, u s = v s := fun s hs ↦ by
      rw [hu_eq s hs.1]; simp [e]
    have hv'_eq_rhs : ∀ s ∈ Set.Icc (0 : ℝ) t, v' s = rhs s := fun s hs ↦ by
      simpa [e, zero_mul] using hint_ev s hs
    have hint_u : u t - u₀ = ∫ s in (0 : ℝ)..t, rhs s := by
      have hint_v := ((isPorousSolutionOn_iff_integral Φ hΦ lam 0 g v₀ ht
        hz_cont.continuousOn v).mp hsol).2 t ⟨ht.le, le_rfl⟩
      rw [hu_eq_v t ⟨ht.le, le_rfl⟩, hint_v, show v₀ = u₀ by simp [v₀], add_sub_cancel_left]
      exact intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le ht.le] at hs; exact hv'_eq_rhs s hs
    have hS_z : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1),
          ((z (t * ((k + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) -
              z (t * (k : ℝ) / ((N + 1 : ℕ) : ℝ))) / 2) •
            (u (t * ((k + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) +
              u (t * (k : ℝ) / ((N + 1 : ℕ) : ℝ))))
        atTop (𝓝 (z t • u t - z 0 • u 0 - ∫ s in (0 : ℝ)..t, z s • rhs s)) := by
      have htel_z := fun N : ℕ ↦
        sum_sub_prod_midpoint_eq (fun k ↦ z (t * (k : ℝ) / ((N + 1 : ℕ) : ℝ)))
          (fun k ↦ u (t * (k : ℝ) / ((N + 1 : ℕ) : ℝ))) (N + 1)
      have hmid_rhs : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1),
            ((z (t * ((k + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) +
                z (t * (k : ℝ) / ((N + 1 : ℕ) : ℝ))) / 2) •
              (u (t * ((k + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) -
                u (t * (k : ℝ) / ((N + 1 : ℕ) : ℝ))))
          atTop (𝓝 (∫ s in (0 : ℝ)..t, z s • rhs s)) := by
        have hder_u : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivWithinAt u (rhs s) (Set.Icc 0 t) s :=
          fun s hs ↦ ((hv_spec.2.2 s hs).congr hu_eq_v (hu_eq_v s hs)).congr_deriv
            (hv'_eq_rhs s hs)
        exact tendsto_stieltjes_midpoint_of_hasDeriv ht hu_cont hrhs_cont hder_u
          hz_cont.continuousOn
      refine (tendsto_const_nhds.sub hmid_rhs).congr fun N ↦ ?_
      have ht_N : t * ((N : ℝ) + 1) / ((N : ℝ) + 1) = t := by
        have hne : ((N : ℝ) + 1) ≠ 0 := by positivity
        field_simp
      have h0_N : t * ((0 : ℕ) : ℝ) / ((N : ℝ) + 1) = 0 := by simp
      have heqN := htel_z N
      simp only [Nat.cast_add, Nat.cast_one] at heqN ⊢
      rw [ht_N, h0_N] at heqN
      exact (eq_sub_of_add_eq heqN).symm
    refine ⟨(z t • u t - z 0 • u 0 - ∫ s in (0 : ℝ)..t, z s • rhs s) -
        ∫ s in (0 : ℝ)..t, (-z s) • u s, ?_, ?_⟩
    · refine (hS_z.sub hS_y).congr fun N ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← sub_smul]
      congr 1; dsimp only [y]; ring
    · rw [zero_smul, add_zero]; exact hint_u
  · have hS_cross := tendsto_cross_stieltjes_zero ht hz_cont.continuousOn he_cont.continuousOn
      hv_spec.1 hv'_cont hv_spec.2.2
    have hS_err_e := tendsto_exp_err_stieltjes_zero ω ht hα hv_spec.1 hγ hω_hold
    have hS_mid_v : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1),
          ((e (t * ((k + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) +
              e (t * (k : ℝ) / ((N + 1 : ℕ) : ℝ))) / 2) •
            (v (t * ((k + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) -
              v (t * (k : ℝ) / ((N + 1 : ℕ) : ℝ))))
        atTop (𝓝 (∫ s in (0 : ℝ)..t, e s • v' s)) :=
      tendsto_stieltjes_midpoint_of_hasDeriv ht hv_spec.1 hv'_cont hv_spec.2.2
        he_cont.continuousOn
    have hS_e_part : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1),
          ((e (t * ((k + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) -
              e (t * (k : ℝ) / ((N + 1 : ℕ) : ℝ))) / 2) •
            (v (t * ((k + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) +
              v (t * (k : ℝ) / ((N + 1 : ℕ) : ℝ))))
        atTop (𝓝 (e t • v t - e 0 • v 0 - ∫ s in (0 : ℝ)..t, e s • v' s)) := by
      have htel_e := fun N : ℕ ↦
        sum_sub_prod_midpoint_eq (fun k ↦ e (t * (k : ℝ) / ((N + 1 : ℕ) : ℝ)))
          (fun k ↦ v (t * (k : ℝ) / ((N + 1 : ℕ) : ℝ))) (N + 1)
      refine (tendsto_const_nhds.sub hS_mid_v).congr fun N ↦ ?_
      have ht_N : t * ((N : ℝ) + 1) / ((N : ℝ) + 1) = t := by
        have hne : ((N : ℝ) + 1) ≠ 0 := by positivity
        field_simp
      have h0_N : t * ((0 : ℕ) : ℝ) / ((N : ℝ) + 1) = 0 := by simp
      have heqN := htel_e N
      simp only [Nat.cast_add, Nat.cast_one] at heqN ⊢
      rw [ht_N, h0_N] at heqN
      exact (eq_sub_of_add_eq heqN).symm
    let strat_z : L2Z := α⁻¹ • (e t • v t - e 0 • v 0 - ∫ s in (0 : ℝ)..t, e s • v' s)
    let strat : L2Z := strat_z - ∫ s in (0 : ℝ)..t, (-z s) • u s
    refine ⟨strat, ?_, ?_⟩
    · have hcomb := ((hS_e_part.const_smul α⁻¹).sub hS_err_e).add hS_cross
      have hS_z : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1),
            ((z (t * ((k + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) -
                z (t * (k : ℝ) / ((N + 1 : ℕ) : ℝ))) / 2) •
              (u (t * ((k + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) +
                u (t * (k : ℝ) / ((N + 1 : ℕ) : ℝ))))
          atTop (𝓝 strat_z) := by
        rw [show strat_z = α⁻¹ • (e t • v t - e 0 • v 0 - ∫ s in (0 : ℝ)..t, e s • v' s) -
            0 + 0 by simp [strat_z]]
        refine hcomb.congr fun N ↦ ?_
        rw [Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hp0 : 0 ≤ t * (k : ℝ) / ((N + 1 : ℕ) : ℝ) := by positivity
        have hp1 : 0 ≤ t * ((k + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) := by positivity
        rw [hu_eq _ hp1, hu_eq _ hp0]
        set e₁ := e (t * ((k + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ))
        set e₀ := e (t * (k : ℝ) / ((N + 1 : ℕ) : ℝ))
        set z₁ := z (t * ((k + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ))
        set z₀ := z (t * (k : ℝ) / ((N + 1 : ℕ) : ℝ))
        set v₁ := v (t * ((k + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ))
        set v₀' := v (t * (k : ℝ) / ((N + 1 : ℕ) : ℝ))
        have hstep_alg :
            α⁻¹ • (((e₁ - e₀) / 2) • (v₁ + v₀')) -
              (((e₁ - e₀ - α * ((e₁ + e₀) / 2) * (z₁ - z₀)) / (2 * α)) • (v₁ + v₀')) +
              (((z₁ - z₀) * ((e₁ - e₀) / 4)) • (v₁ - v₀')) =
            ((z₁ - z₀) / 2) • (e₁ • v₁ + e₀ • v₀') := by
          have h1 : α⁻¹ * ((e₁ - e₀) / 2) -
              (e₁ - e₀ - α * ((e₁ + e₀) / 2) * (z₁ - z₀)) / (2 * α) +
              (z₁ - z₀) * ((e₁ - e₀) / 4) = ((z₁ - z₀) / 2) * e₁ := by
            field_simp [hα]; ring
          have h2 : α⁻¹ * ((e₁ - e₀) / 2) -
              (e₁ - e₀ - α * ((e₁ + e₀) / 2) * (z₁ - z₀)) / (2 * α) -
              (z₁ - z₀) * ((e₁ - e₀) / 4) = ((z₁ - z₀) / 2) * e₀ := by
            field_simp [hα]; ring
          rw [smul_smul, smul_add, smul_add, smul_sub, smul_add, smul_smul, smul_smul]
          rw [← h1, ← h2]
          module
        change α⁻¹ • (((e₁ - e₀) / 2) • (v₁ + v₀')) -
            (((e₁ - e₀ - α * ((e₁ + e₀) / 2) * (z₁ - z₀)) / (2 * α)) • (v₁ + v₀')) +
            (((z₁ - z₀) * ((e₁ - e₀) / 4)) • (v₁ - v₀')) =
          ((z₁ - z₀) / 2) • (e₁ • v₁ + e₀ • v₀')
        exact hstep_alg
      exact (hS_z.sub hS_y).congr fun N ↦ by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← sub_smul]; congr 1; dsimp only [y]; ring
    · have hu_ev_int : ∫ s in (0 : ℝ)..t, rhs s =
          (∫ s in (0 : ℝ)..t, e s • v' s) - ∫ s in (0 : ℝ)..t, (α * z s) • u s := by
        have hint1 : IntervalIntegrable (fun s ↦ e s • v' s) MeasureTheory.volume 0 t :=
          (he_cont.continuousOn.smul hv'_cont).intervalIntegrable_of_Icc ht.le
        have hint2 : IntervalIntegrable (fun s ↦ (α * z s) • u s) MeasureTheory.volume 0 t :=
          ((continuousOn_const.mul hz_cont.continuousOn).smul hu_cont).intervalIntegrable_of_Icc
            ht.le
        rw [← intervalIntegral.integral_sub hint1 hint2]
        exact intervalIntegral.integral_congr fun s hs ↦ by
          rw [Set.uIcc_of_le ht.le] at hs; exact (hint_ev s hs).symm
      have hint_z_split : (∫ s in (0 : ℝ)..t, (α * z s) • u s) =
          (-α) • ∫ s in (0 : ℝ)..t, (-z s) • u s := by
        rw [← intervalIntegral.integral_smul]
        exact intervalIntegral.integral_congr fun s _ ↦ by
          rw [smul_smul]; congr 1; ring
      rw [hu_eq t ht.le, ← hu0, hu_eq 0 le_rfl]
      dsimp only [strat, strat_z, rhs]
      rw [hu_ev_int, hint_z_split, smul_sub, smul_smul, mul_inv_cancel₀ hα, one_smul]
      module

/-- **Almost-sure Stratonovich integral equation (Eq. (3.4))**: for every `t > 0` and
initial datum `u₀ : L2Z`, `temperedWienerMeasure`-almost every trajectory
`ω : TemperedWienerPath` is `(3 / 8)`-Hölder continuous on `[0, t]`, so the uniform-partition
Stratonovich midpoint Riemann–Stieltjes sums converge in `L2Z` to `strat` satisfying
Eq. (3.4). -/
theorem ae_conjugatedPorousRDS_stratonovich_integral_eq {p c₁ c₂ : ℝ} (Φ : ℝ → ℝ)
    (hΦ : HasCond0 Φ p c₁ c₂) (lam : ℝ) (hlam : 0 < lam) (α : ℝ) (g : L2Z)
    (u₀ : L2Z) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ ω : TemperedWienerPath ∂temperedWienerMeasure,
      let u : ℝ → L2Z := fun s ↦
        conjugatedPorousRDS Φ hΦ lam hlam α g s.toNNReal ω u₀
      ∃ strat : L2Z,
        Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1),
            ((ω (t * ((k + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) -
                ω (t * (k : ℝ) / ((N + 1 : ℕ) : ℝ))) / 2) •
              (u (t * ((k + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) +
                u (t * (k : ℝ) / ((N + 1 : ℕ) : ℝ))))
          atTop (𝓝 strat) ∧
        u t - u₀ =
          (∫ s in (0 : ℝ)..t,
            (-opA (phiMap Φ hΦ (u s)) -
              lam • (u s + powSignMap p hΦ.one_lt_p (u s)) + g)) +
            α • strat := by
  have hγ : (1 / 3 : ℝ) < ((3 / 8 : ℝ≥0) : ℝ) := by norm_num
  filter_upwards [ae_memHolderOn_temperedWienerMeasure t.toNNReal] with ω hω
  have hhold : MemHolderOn (3 / 8 : ℝ≥0) (fun s : ℝ ↦ ω s) (Set.Icc 0 t) := by
    simpa only [Real.coe_toNNReal t ht.le] using hω
  exact conjugatedPorousRDS_stratonovich_integral_eq Φ hΦ lam hlam α g ω u₀ ht hγ hhold

end Papers.arxiv_1409_5938
