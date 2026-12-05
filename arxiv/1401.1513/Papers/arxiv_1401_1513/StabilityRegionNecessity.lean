module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karim G. Seddik, "On the Stability of
   Random Multiple Access with Feedback Exploitation and Queue Priority", arXiv:1401.1513 (v1),
   https://arxiv.org/abs/1401.1513. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1401_1513.StabilityRegionSufficiency
public import Papers.arxiv_1401_1513.Indistinguishability
public import PaperLib.Probability.MarkovChain.LyapunovTransience

/-!
# Necessity and Complete Stability Region Characterization (Lemma 3.3)

This module proves the necessity direction of Lemma 3.3 (Eqs. (6)–(9), `paper.tex:201-231`) of
Seddik (2014), `arXiv:1401.1513v1`, and packages the complete characterization of
$\mathcal{R}(\mathbf{p})$:

* **Necessity (`isTransient_initTwoQueueState_of_not_mem_closure_priorityStabilityRegion`)**:
  whenever $(\lambda_1, \lambda_2) \in (0, 1)^2 \setminus \overline{\mathcal{R}(\mathbf{p})}$
  with $0 < p_1, p_2 \le 1$, `initTwoQueueState` is transient for `origKernel`, proved via
  kernel indistinguishability on queue-positivity regions and exponential-Markov supermartingale
  escape bounds for Dominant Systems 1, 2, and 3.
* **Boundary transience (`isTransient_initTwoQueueState_of_p1_zero_or_p2_zero`)**:
  whenever $p_1 = 0$ or $p_2 = 0$ and $(\lambda_1, \lambda_2) \in (0, 1)^2$, `initTwoQueueState`
  is transient for `origKernel`.
* **Combined characterization (`lemma3_priorityStabilityRegion`)**: packages irreducibility,
  aperiodicity, ambient positive recurrence inside $\mathcal{R}(\mathbf{p})$, and
  communicating-class
  transience outside $\overline{\mathcal{R}(\mathbf{p})}$, together with unconditional
  non-degenerate witnesses.
-/

@[expose] public section

namespace Papers.arxiv_1401_1513

open Finset Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal BigOperators

/-! ### 1. Exponential-Markov supermartingale escape bounds -/

private lemma summable_and_tsum_kernel_real {α : Type*} [MeasurableSpace α]
    [Countable α] [MeasurableSingletonClass α] (κ : Kernel α α) [IsMarkovKernel κ] (x : α) :
    Summable (fun z : α ↦ (κ x).real {z}) ∧ ∑' z : α, (κ x).real {z} = 1 := by
  have h1 : ∑' z : α, κ x {z} = 1 := by
    simpa only [Set.indicator_univ, measure_univ] using
      Measure.tsum_indicator_apply_singleton (κ x) Set.univ MeasurableSet.univ
  have hs := ENNReal.summable_toReal (h1 ▸ ENNReal.one_ne_top)
  refine ⟨hs, ENNReal.ofReal_eq_one.mp ?_⟩
  rw [ENNReal.ofReal_tsum_of_nonneg (f := fun z ↦ (κ x).real {z})
    (fun _ ↦ ENNReal.toReal_nonneg) hs]
  refine (tsum_congr fun z ↦ ?_).trans h1
  rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top (κ x) {z})]

private lemma lintegral_prefix_step_le
    {α : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (κ : Kernel α α) [IsMarkovKernel κ] (y : α) (n : ℕ)
    (G : (Fin (n + 1) → α) → ℝ≥0∞) (H : α → α → ℝ≥0∞)
    (hstep : ∀ x : α, ∑' z : α, H x z * κ x {z} ≤ 1) :
    ∫⁻ ω, G (fun i : Fin (n + 1) ↦ ω i.1) * H (ω n) (ω (n + 1))
      ∂markovChainLaw (Measure.dirac y) κ ≤
      ∫⁻ ω, G (fun i : Fin (n + 1) ↦ ω i.1) ∂markovChainLaw (Measure.dirac y) κ := by
  let finProj : (ℕ → α) → (Fin (n + 1) → α) := fun ω i ↦ ω i.1
  let pairProj : (ℕ → α) → (Fin (n + 1) → α) × α := fun ω ↦ (finProj ω, ω (n + 1))
  set μ := markovChainLaw (Measure.dirac y) κ
  have hmap_pair : ∫⁻ ω, G (finProj ω) * H (ω n) (ω (n + 1)) ∂μ =
      ∫⁻ p : (Fin (n + 1) → α) × α, G p.1 * H (p.1 (Fin.last n)) p.2 ∂(μ.map pairProj) := by
    rw [lintegral_map Measurable.of_discrete (by fun_prop)]; rfl
  have hmap_fin : ∫⁻ ω, G (finProj ω) ∂μ = ∫⁻ v : Fin (n + 1) → α, G v ∂(μ.map finProj) := by
    rw [lintegral_map Measurable.of_discrete (by fun_prop)]
  rw [hmap_pair, hmap_fin, markovChainLaw_map_prefix_succ_eq_compProd (Measure.dirac y) κ n,
    lintegral_countable', lintegral_countable']
  refine (tsum_prod (f := fun (v : Fin (n + 1) → α) (z : α) ↦
    G v * H (v (Fin.last n)) z *
      ((μ.map finProj) ⊗ₘ κ.comap (fun w : Fin (n + 1) → α ↦ w (Fin.last n))
        (measurable_pi_apply (Fin.last n))) {(v, z)})).trans_le ?_
  refine tsum_le_tsum fun v ↦ ?_
  have hca (z : α) : ((μ.map finProj) ⊗ₘ κ.comap (fun w : Fin (n + 1) → α ↦
      w (Fin.last n)) (measurable_pi_apply (Fin.last n))) {(v, z)} =
      (μ.map finProj) {v} * κ (v (Fin.last n)) {z} := by
    rw [← Set.singleton_prod_singleton,
      Measure.compProd_apply_prod (measurableSet_singleton v) (measurableSet_singleton z),
      Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
      Kernel.comap_apply]
  simp_rw [hca]
  have hpull (z : α) : G v * H (v (Fin.last n)) z * ((μ.map finProj) {v} *
      κ (v (Fin.last n)) {z}) =
      (G v * (μ.map finProj) {v}) * (H (v (Fin.last n)) z * κ (v (Fin.last n)) {z}) := by ring
  simp_rw [hpull, ENNReal.tsum_mul_left]
  simpa only [mul_one] using mul_le_mul_right (hstep (v (Fin.last n))) _

private theorem markovChainLaw_exists_sub_linear_le
    {α : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (κ : Kernel α α) [IsMarkovKernel κ] {f : α → ℝ} {ε d : ℝ}
    (hε : 0 < ε) (hd : 0 < d)
    (hjump : ∀ x z, 0 < (κ x).real {z} → |f z - f x| ≤ d)
    (hdrift : ∀ x, ε ≤ ∑' z, (κ x).real {z} * (f z - f x))
    (y : α) (M₀ : ℝ) :
    (markovChainLaw (Measure.dirac y) κ)
      {ω | ∃ k : ℕ, f (ω k) ≤ M₀ + (ε / 2) * (k : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-expTiltTheta (ε / 2) d * (f y - M₀)) /
        (1 - Real.exp (-expTiltTheta (ε / 2) d * (ε / 4)))) := by
  set θ : ℝ := expTiltTheta (ε / 2) d
  set δ : ℝ := θ * (ε / 4)
  set μ := markovChainLaw (Measure.dirac y) κ
  have hε2 : 0 < ε / 2 := half_pos hε
  have hθ : 0 < θ := expTiltTheta_pos hε2 hd
  have hδ : 0 < δ := mul_pos hθ (by linarith)
  let W : ℕ → (ℕ → α) → ℝ≥0∞ := fun k ω ↦
    ENNReal.ofReal (Real.exp (δ * (k : ℝ) - θ * (f (ω k) - (ε / 2) * (k : ℝ) - f y)))
  have hW_int : ∀ k : ℕ, ∫⁻ ω, W k ω ∂μ ≤ 1 := by
    intro k; induction k with
    | zero =>
      have heq : ∫⁻ ω, W 0 ω ∂μ = ∫⁻ _, (1 : ℝ≥0∞) ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [markovChainLaw_dirac_ae_apply_zero κ y] with ω hω
        simp [W, hω]
      rw [heq, lintegral_const, measure_univ, one_mul]
    | succ k ih =>
      let G : (Fin (k + 1) → α) → ℝ≥0∞ := fun v ↦
        ENNReal.ofReal (Real.exp (δ * (k : ℝ) - θ * (f (v (Fin.last k)) - (ε / 2) * (k : ℝ) - f y)))
      let H : α → α → ℝ≥0∞ := fun x z ↦
        ENNReal.ofReal (Real.exp (δ + θ * (ε / 2) - θ * (f z - f x)))
      have hdecomp (ω : ℕ → α) :
          W (k + 1) ω = G (fun i : Fin (k + 1) ↦ ω i.1) * H (ω k) (ω (k + 1)) := by
        dsimp only [W, G, H]
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        congr 2; simp only [Nat.cast_add, Nat.cast_one, Fin.val_last]; ring
      have hstep (x : α) : ∑' z : α, H x z * κ x {z} ≤ 1 := by
        have hterm (z : α) : H x z * κ x {z} =
            ENNReal.ofReal (Real.exp (δ + θ * (ε / 2)) *
              ((κ x).real {z} * Real.exp (-θ * (f z - f x)))) := by
          dsimp only [H]
          rw [Measure.real_def, ← ENNReal.ofReal_toReal (measure_ne_top (κ x) {z}),
            ← ENNReal.ofReal_mul (Real.exp_nonneg _),
            ENNReal.ofReal_toReal (measure_ne_top (κ x) {z})]
          congr 1
          rw [show δ + θ * (ε / 2) - θ * (f z - f x) =
            (δ + θ * (ε / 2)) + (-θ * (f z - f x)) by ring, Real.exp_add]
          ring
        simp_rw [hterm]
        obtain ⟨hsp, _⟩ := summable_and_tsum_kernel_real κ x
        have hs_exp : Summable fun z ↦ (κ x).real {z} * Real.exp (-θ * (f z - f x)) :=
          Summable.of_norm_bounded (hsp.mul_right (Real.exp (θ * d))) fun z ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg,
              abs_of_pos (Real.exp_pos _)]
            by_cases hp : 0 < (κ x).real {z}
            · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) measureReal_nonneg
              have := (abs_le.mp (hjump x z hp)).1; nlinarith
            · have hp0 : (κ x).real {z} = 0 := le_antisymm (not_lt.mp hp) measureReal_nonneg
              simp [hp0]
        rw [← ENNReal.ofReal_tsum_of_nonneg
          (fun _ ↦ mul_nonneg (Real.exp_nonneg _)
            (mul_nonneg measureReal_nonneg (Real.exp_nonneg _)))
          (hs_exp.mul_left _), tsum_mul_left, ENNReal.ofReal_le_one]
        have hmgf := tsum_exp_neg_mul_le_of_drift κ hε2 hd hjump x (hdrift x)
        have hsq := expTiltTheta_sq_mul_sq_le hε2 hd
        change θ ^ 2 * d ^ 2 ≤ θ * (ε / 2 / 2) at hsq
        have hle_exp : 1 - θ * ε + θ ^ 2 * d ^ 2 ≤ Real.exp (-(δ + θ * (ε / 2))) :=
          (show 1 - θ * ε + θ ^ 2 * d ^ 2 ≤ -(δ + θ * (ε / 2)) + 1 by
            dsimp only [δ]; linarith).trans (Real.add_one_le_exp _)
        calc Real.exp (δ + θ * (ε / 2)) * ∑' z, (κ x).real {z} * Real.exp (-θ * (f z - f x))
            ≤ Real.exp (δ + θ * (ε / 2)) * Real.exp (-(δ + θ * (ε / 2))) :=
              mul_le_mul_of_nonneg_left (hmgf.trans hle_exp) (Real.exp_nonneg _)
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      exact (lintegral_congr hdecomp).trans_le ((lintegral_prefix_step_le κ y k G H hstep).trans ih)
  have hk_bound (k : ℕ) : μ {ω | f (ω k) ≤ M₀ + (ε / 2) * (k : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-θ * (f y - M₀)) * (Real.exp (-δ)) ^ k) := by
    let c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (δ * (k : ℝ) + θ * (f y - M₀)))
    have hsub : {ω | f (ω k) ≤ M₀ + (ε / 2) * (k : ℝ)} ⊆ {ω | c ≤ W k ω} := by
      intro ω hω
      change f (ω k) ≤ M₀ + (ε / 2) * (k : ℝ) at hω
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have hmul_le : θ * (f (ω k) - (ε / 2) * (k : ℝ) - f y) ≤ θ * (M₀ - f y) :=
        mul_le_mul_of_nonneg_left (by linarith) hθ.le
      linarith
    have hWk_meas : Measurable (W k) := by
      change Measurable ((fun s : α ↦
        ENNReal.ofReal (Real.exp (δ * (k : ℝ) - θ * (f s - (ε / 2) * (k : ℝ) - f y)))) ∘
        fun ω : ℕ → α ↦ ω k)
      exact Measurable.of_discrete.comp (measurable_pi_apply k)
    have hmul := (mul_meas_ge_le_lintegral₀ hWk_meas.aemeasurable c).trans (hW_int k)
    have hinv : μ {ω | c ≤ W k ω} ≤ c⁻¹ := by
      simpa only [mul_one] using
        (ENNReal.mul_le_iff_le_inv (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
          ENNReal.ofReal_ne_top).mp hmul
    refine (measure_mono hsub).trans (hinv.trans ?_)
    dsimp only [c]
    rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg, ← Real.exp_nat_mul,
      ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hlin : -(δ * (k : ℝ) + θ * (f y - M₀)) = -θ * (f y - M₀) + (k : ℝ) * -δ := by ring
    linarith
  have hunion : {ω : ℕ → α | ∃ k : ℕ, f (ω k) ≤ M₀ + (ε / 2) * (k : ℝ)} =
      ⋃ k : ℕ, {ω | f (ω k) ≤ M₀ + (ε / 2) * (k : ℝ)} := by ext ω; simp
  rw [hunion]
  refine (measure_iUnion_le _).trans ((tsum_le_tsum hk_bound).trans ?_)
  have hr : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hs : Summable fun k : ℕ ↦ Real.exp (-θ * (f y - M₀)) * (Real.exp (-δ)) ^ k :=
    (summable_geometric_of_lt_one (Real.exp_nonneg _) hr).mul_left _
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun _ ↦ mul_nonneg (Real.exp_nonneg _) (pow_nonneg (Real.exp_nonneg _) _)) hs,
    tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_nonneg _) hr, div_eq_mul_inv]
  simp only [δ, neg_mul, le_rfl]

private theorem markovChainLaw_exists_ge_linear_le
    {α : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (κ : Kernel α α) [IsMarkovKernel κ] {g : α → ℝ} {d r : ℝ}
    (hd : 0 < d) (hr : 0 < r)
    (hjump : ∀ x z, 0 < (κ x).real {z} → |g z - g x| ≤ d)
    (hdrift : ∀ x, 1 < g x → ∑' z, (κ x).real {z} * (g z - g x) ≤ 0)
    {y : α} (hy : g y ≤ 1) {B₀ : ℝ} (hB₀ : 1 < B₀) :
    (markovChainLaw (Measure.dirac y) κ)
      {ω | ∃ k : ℕ, B₀ + r * (k : ℝ) ≤ g (ω k)} ≤
      ENNReal.ofReal (Real.exp (-expTiltTheta r d * (B₀ - 1 - d)) /
        ((1 - Real.exp (-expTiltTheta r d * r)) *
          (1 - Real.exp (-expTiltTheta r d * (r / 2))))) := by
  classical
  set θ : ℝ := expTiltTheta r d
  set η : ℝ := θ * (r / 2)
  set μ := markovChainLaw (Measure.dirac y) κ
  have hr2 : 0 < r / 2 := half_pos hr
  have hθ : 0 < θ := expTiltTheta_pos hr hd
  have hη : 0 < η := mul_pos hθ hr2
  let E : ℕ × ℕ → Set (ℕ → α) := fun p ↦
    {ω | g (ω p.1) ≤ 1 ∧ (∀ j ∈ Finset.Ioc p.1 (p.1 + 1 + p.2), 1 < g (ω j)) ∧
      B₀ + r * ((p.1 + 1 + p.2 : ℕ) : ℝ) ≤ g (ω (p.1 + 1 + p.2))}
  have hE_bound (m t : ℕ) : μ (E (m, t)) ≤
      ENNReal.ofReal (Real.exp (-θ * (B₀ - 1 - d)) *
        (Real.exp (-θ * r)) ^ m * (Real.exp (-η)) ^ (t + 1)) := by
    let ind : ℕ → (ℕ → α) → ℝ≥0∞ := fun s ω ↦
      ∏ j ∈ Finset.Ioc m (m + s), if 1 < g (ω j) then 1 else 0
    let W : ℕ → (ℕ → α) → ℝ≥0∞ := fun s ω ↦
      (if g (ω m) ≤ 1 then 1 else 0) * ind s ω *
        ENNReal.ofReal (Real.exp (-η * ((s + 1 : ℕ) : ℝ) + θ * (g (ω (m + 1 + s)) - g (ω m))))
    have hW_int : ∀ s : ℕ, ∫⁻ ω, W s ω ∂μ ≤ ENNReal.ofReal (Real.exp (θ * d)) := by
      intro s; induction s with
      | zero =>
        let G : (Fin (m + 1) → α) → ℝ≥0∞ := fun v ↦
          if g (v (Fin.last m)) ≤ 1 then ENNReal.ofReal (Real.exp (θ * d)) else 0
        let H : α → α → ℝ≥0∞ := fun x z ↦
          ENNReal.ofReal (Real.exp (-η - θ * d + θ * (g z - g x)))
        have hdecomp (ω : ℕ → α) :
            W 0 ω = G (fun i : Fin (m + 1) ↦ ω i.1) * H (ω m) (ω (m + 1)) := by
          dsimp only [W, ind, G, H]
          simp only [add_zero, Finset.Ioc_self, Finset.prod_empty, mul_one, Fin.val_last]
          by_cases hm : g (ω m) ≤ 1
          · simp only [hm, ↓reduceIte, one_mul]
            rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]; congr 2; push_cast; ring
          · simp [hm]
        have hstep0 (x : α) : ∑' z : α, H x z * κ x {z} ≤ 1 := by
          obtain ⟨hsp, hp1⟩ := summable_and_tsum_kernel_real κ x
          have hterm (z : α) : H x z * κ x {z} =
              ENNReal.ofReal ((κ x).real {z} * Real.exp (-η - θ * d + θ * (g z - g x))) := by
            dsimp only [H]
            rw [Measure.real_def, ← ENNReal.ofReal_toReal (measure_ne_top (κ x) {z}),
              ← ENNReal.ofReal_mul (Real.exp_nonneg _),
              ENNReal.ofReal_toReal (measure_ne_top (κ x) {z}), mul_comm]
          simp_rw [hterm]
          have hs_b : Summable fun z ↦ (κ x).real {z} * Real.exp (-η - θ * d + θ * (g z - g x)) :=
            Summable.of_norm_bounded (hsp.mul_right 1) fun z ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg,
                abs_of_pos (Real.exp_pos _), mul_one]
              by_cases hp : 0 < (κ x).real {z}
              · refine (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr ?_)
                  measureReal_nonneg).trans_eq (mul_one _)
                have := (abs_le.mp (hjump x z hp)).2; nlinarith
              · have hp0 : (κ x).real {z} = 0 := le_antisymm (not_lt.mp hp) measureReal_nonneg
                simp [hp0]
          rw [← ENNReal.ofReal_tsum_of_nonneg
            (fun _ ↦ mul_nonneg measureReal_nonneg (Real.exp_nonneg _)) hs_b, ENNReal.ofReal_le_one]
          calc ∑' z, (κ x).real {z} * Real.exp (-η - θ * d + θ * (g z - g x))
              ≤ ∑' z, (κ x).real {z} := by
                refine hs_b.tsum_le_tsum (fun z ↦ ?_) hsp
                by_cases hp : 0 < (κ x).real {z}
                · refine (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr ?_)
                    measureReal_nonneg).trans_eq (mul_one _)
                  have := (abs_le.mp (hjump x z hp)).2; nlinarith
                · have hp0 : (κ x).real {z} = 0 := le_antisymm (not_lt.mp hp) measureReal_nonneg
                  simp [hp0]
            _ = 1 := hp1
        calc ∫⁻ ω, W 0 ω ∂μ
            = ∫⁻ ω, G (fun i : Fin (m + 1) ↦ ω i.1) * H (ω m) (ω (m + 1)) ∂μ :=
              lintegral_congr hdecomp
          _ ≤ ∫⁻ ω, G (fun i : Fin (m + 1) ↦ ω i.1) ∂μ := lintegral_prefix_step_le κ y m G H hstep0
          _ ≤ ∫⁻ _, ENNReal.ofReal (Real.exp (θ * d)) ∂μ :=
              lintegral_mono fun ω ↦ by dsimp only [G]; split_ifs <;> simp
          _ = ENNReal.ofReal (Real.exp (θ * d)) := by rw [lintegral_const, measure_univ, mul_one]
      | succ s ih =>
        let G : (Fin (m + 1 + s + 1) → α) → ℝ≥0∞ := fun v ↦
          (if g (v ⟨m, by omega⟩) ≤ 1 then 1 else 0) *
            (∏ j ∈ (Finset.Ioc m (m + s)).attach,
              if 1 < g (v ⟨j.1, by have := (Finset.mem_Ioc.mp j.2).2; omega⟩) then 1 else 0) *
            ENNReal.ofReal (Real.exp (-η * ((s + 1 : ℕ) : ℝ) +
              θ * (g (v (Fin.last (m + 1 + s))) - g (v ⟨m, by omega⟩))))
        let H : α → α → ℝ≥0∞ := fun x z ↦
          if 1 < g x then ENNReal.ofReal (Real.exp (-η + θ * (g z - g x))) else 0
        have hG_eq (ω : ℕ → α) : G (fun i : Fin (m + 1 + s + 1) ↦ ω i.1) = W s ω := by
          dsimp only [G, W, ind]
          rw [Finset.prod_attach (Finset.Ioc m (m + s))
            (fun j ↦ if 1 < g (ω j) then (1 : ℝ≥0∞) else 0), Fin.val_last]
        have hdecomp (ω : ℕ → α) :
            W (s + 1) ω = G (fun i : Fin (m + 1 + s + 1) ↦ ω i.1) *
              H (ω (m + 1 + s)) (ω (m + 1 + s + 1)) := by
          rw [hG_eq]
          dsimp only [W, ind, H]
          have hIoc : Finset.Ioc m (m + (s + 1)) =
              insert (m + 1 + s) (Finset.Ioc m (m + s)) := by
            ext j; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          have hnotmem : m + 1 + s ∉ Finset.Ioc m (m + s) := by
            simp only [Finset.mem_Ioc]; omega
          rw [hIoc, Finset.prod_insert hnotmem]
          by_cases hgt : 1 < g (ω (m + 1 + s))
          · simp only [hgt, ↓reduceIte, one_mul, mul_assoc]
            congr 2
            rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
            congr 2; simp only [Nat.cast_add, Nat.cast_one, Nat.add_assoc]; ring
          · simp [hgt]
        have hstep1 (x : α) : ∑' z : α, H x z * κ x {z} ≤ 1 := by
          by_cases hgt : 1 < g x
          · simp only [H, hgt, ↓reduceIte]
            have hterm (z : α) : ENNReal.ofReal (Real.exp (-η + θ * (g z - g x))) * κ x {z} =
                ENNReal.ofReal (Real.exp (-η) * ((κ x).real {z} * Real.exp (θ * (g z - g x)))) := by
              rw [Measure.real_def, ← ENNReal.ofReal_toReal (measure_ne_top (κ x) {z}),
                ← ENNReal.ofReal_mul (Real.exp_nonneg _),
                ENNReal.ofReal_toReal (measure_ne_top (κ x) {z})]
              congr 1; rw [Real.exp_add]; ring
            simp_rw [hterm]
            obtain ⟨hsp, _⟩ := summable_and_tsum_kernel_real κ x
            have hs_exp : Summable fun z ↦ (κ x).real {z} * Real.exp (θ * (g z - g x)) :=
              Summable.of_norm_bounded (hsp.mul_right (Real.exp (θ * d))) fun z ↦ by
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg,
                  abs_of_pos (Real.exp_pos _)]
                by_cases hp : 0 < (κ x).real {z}
                · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) measureReal_nonneg
                  have := (abs_le.mp (hjump x z hp)).2; nlinarith
                · have hp0 : (κ x).real {z} = 0 := le_antisymm (not_lt.mp hp) measureReal_nonneg
                  simp [hp0]
            rw [← ENNReal.ofReal_tsum_of_nonneg
              (fun _ ↦ mul_nonneg (Real.exp_nonneg _)
                (mul_nonneg measureReal_nonneg (Real.exp_nonneg _)))
              (hs_exp.mul_left _), tsum_mul_left, ENNReal.ofReal_le_one]
            have hdrift_neg : 0 ≤ ∑' z, (κ x).real {z} * (-g z - -g x) := by
              have heq : (fun z ↦ (κ x).real {z} * (-g z - -g x)) =
                  fun z ↦ -((κ x).real {z} * (g z - g x)) := funext fun z ↦ by ring
              rw [heq, tsum_neg]
              exact neg_nonneg.mpr (hdrift x hgt)
            have hmgf := tsum_exp_neg_mul_le_of_drift κ hr hd
              (fun a b hp ↦ by
                rw [show -g b - -g a = g a - g b by ring, abs_sub_comm]
                exact hjump a b hp) x hdrift_neg
            have hmgf_rw : ∑' z, (κ x).real {z} * Real.exp (θ * (g z - g x)) ≤
                1 - θ * 0 + θ ^ 2 * d ^ 2 := by
              convert hmgf using 2
              ext z; congr 1; dsimp only [θ]; congr 1; ring
            have hmgf' : ∑' z, (κ x).real {z} * Real.exp (θ * (g z - g x)) ≤ Real.exp η := by
              have hsq := expTiltTheta_sq_mul_sq_le hr hd
              change θ ^ 2 * d ^ 2 ≤ θ * (r / 2) at hsq
              exact hmgf_rw.trans ((show 1 - θ * 0 + θ ^ 2 * d ^ 2 ≤ η + 1 by
                dsimp only [η]; linarith).trans (Real.add_one_le_exp _))
            calc Real.exp (-η) * ∑' z, (κ x).real {z} * Real.exp (θ * (g z - g x))
                ≤ Real.exp (-η) * Real.exp η := mul_le_mul_of_nonneg_left hmgf' (Real.exp_nonneg _)
              _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
          · simp [H, hgt]
        calc ∫⁻ ω, W (s + 1) ω ∂μ
            = ∫⁻ ω, G (fun i : Fin (m + 1 + s + 1) ↦ ω i.1) *
                H (ω (m + 1 + s)) (ω (m + 1 + s + 1)) ∂μ := lintegral_congr hdecomp
          _ ≤ ∫⁻ ω, G (fun i : Fin (m + 1 + s + 1) ↦ ω i.1) ∂μ :=
              lintegral_prefix_step_le κ y (m + 1 + s) G H hstep1
          _ = ∫⁻ ω, W s ω ∂μ := lintegral_congr hG_eq
          _ ≤ ENNReal.ofReal (Real.exp (θ * d)) := ih
    let c : ℝ≥0∞ :=
      ENNReal.ofReal (Real.exp (θ * (B₀ - 1) + θ * r * (m : ℝ) + η * ((t + 1 : ℕ) : ℝ)))
    have hsub : E (m, t) ⊆ {ω | c ≤ W t ω} := by
      intro ω ⟨hm_le, hIoc, hge⟩
      dsimp only at hm_le hIoc hge
      change c ≤ W t ω
      have hind1 : ind t ω = 1 := Finset.prod_eq_one fun j hj ↦
        ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (hIoc j (by
          simp only [Finset.mem_Ioc] at hj ⊢; omega)))
      dsimp only [W, c]
      rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hm_le hnot), hind1, one_mul, one_mul]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have hk_cast : ((m + 1 + t : ℕ) : ℝ) = (m : ℝ) + ((t + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hk_cast] at hge
      have hdiff_ge : (B₀ - 1) + r * (m : ℝ) + r * ((t + 1 : ℕ) : ℝ) ≤
          g (ω (m + 1 + t)) - g (ω m) := by linarith
      have : θ * ((B₀ - 1) + r * (m : ℝ) + r * ((t + 1 : ℕ) : ℝ)) ≤
          θ * (g (ω (m + 1 + t)) - g (ω m)) := mul_le_mul_of_nonneg_left hdiff_ge hθ.le
      dsimp only [η]; nlinarith
    have hWt_meas : Measurable (W t) := by
      let f_fin : (Fin (m + 1 + t + 1) → α) → ℝ≥0∞ := fun v ↦
        (if g (v ⟨m, by omega⟩) ≤ 1 then 1 else 0) *
          (∏ j ∈ (Finset.Ioc m (m + t)).attach,
            if 1 < g (v ⟨j.1, by have := (Finset.mem_Ioc.mp j.2).2; omega⟩) then 1 else 0) *
          ENNReal.ofReal (Real.exp (-η * ((t + 1 : ℕ) : ℝ) +
            θ * (g (v (Fin.last (m + 1 + t))) - g (v ⟨m, by omega⟩))))
      have heq : W t = f_fin ∘ fun (ω : ℕ → α) (i : Fin (m + 1 + t + 1)) ↦ ω i.1 := by
        ext ω; dsimp only [Function.comp_apply, f_fin, W, ind]
        rw [Finset.prod_attach (Finset.Ioc m (m + t))
          (fun j ↦ if 1 < g (ω j) then (1 : ℝ≥0∞) else 0), Fin.val_last]
      rw [heq]
      exact Measurable.of_discrete.comp (by fun_prop)
    have hmul := (mul_meas_ge_le_lintegral₀ hWt_meas.aemeasurable c).trans (hW_int t)
    have hinv : μ {ω | c ≤ W t ω} ≤ c⁻¹ * ENNReal.ofReal (Real.exp (θ * d)) :=
      (ENNReal.mul_le_iff_le_inv (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
        ENNReal.ofReal_ne_top).mp hmul
    refine (measure_mono hsub).trans (hinv.trans ?_)
    dsimp only [c]
    rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, ← Real.exp_nat_mul,
      ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hlin : -(θ * (B₀ - 1) + θ * r * (m : ℝ) + η * ((t + 1 : ℕ) : ℝ)) + θ * d =
        -θ * (B₀ - 1 - d) + (m : ℝ) * (-θ * r) + ((t + 1 : ℕ) : ℝ) * -η := by ring
    linarith
  have hae_sub : ∀ᵐ ω ∂μ, ω ∈ {ω | ∃ k : ℕ, B₀ + r * (k : ℝ) ≤ g (ω k)} →
      ω ∈ ⋃ p : ℕ × ℕ, E p := by
    filter_upwards [markovChainLaw_dirac_ae_apply_zero κ y] with ω hω0 ⟨k, hk⟩
    let S := (Finset.range (k + 1)).filter (fun j ↦ g (ω j) ≤ 1)
    have h0S : 0 ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ k), by rwa [hω0]⟩
    let m := S.max' ⟨0, h0S⟩
    have hmS : m ∈ S := Finset.max'_mem S ⟨0, h0S⟩
    have hm_le_k : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hmS).1)
    have hm_ne_k : m ≠ k := fun heq ↦ by
      have h1 := (Finset.mem_filter.mp hmS).2
      have h2 : 1 < g (ω k) := by
        have : 0 ≤ r * (k : ℝ) := mul_nonneg hr.le (Nat.cast_nonneg _)
        linarith
      linarith [heq ▸ h1]
    have hm_lt_k : m < k := lt_of_le_of_ne hm_le_k hm_ne_k
    let t := k - m - 1
    have hmt : m + 1 + t = k := by omega
    refine Set.mem_iUnion.mpr ⟨(m, t), (Finset.mem_filter.mp hmS).2, fun j hj ↦ ?_, by rwa [hmt]⟩
    rw [hmt] at hj
    obtain ⟨hmj, hjk⟩ := Finset.mem_Ioc.mp hj
    by_contra hle; push Not at hle
    exact not_lt_of_ge (Finset.le_max' S j
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hjk), hle⟩)) hmj
  refine (measure_mono_ae hae_sub).trans ((measure_iUnion_le E).trans ?_)
  have hr1 : Real.exp (-θ * r) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hr2' : Real.exp (-η) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hs_t : Summable fun t : ℕ ↦ (Real.exp (-η)) ^ (t + 1) := by
    simpa [pow_succ'] using
      (summable_geometric_of_lt_one (Real.exp_nonneg _) hr2').mul_left (Real.exp (-η))
  have hs_prod : Summable fun p : ℕ × ℕ ↦
      Real.exp (-θ * (B₀ - 1 - d)) * (Real.exp (-θ * r)) ^ p.1 * (Real.exp (-η)) ^ (p.2 + 1) := by
    have h1 : Summable fun m : ℕ ↦ Real.exp (-θ * (B₀ - 1 - d)) * (Real.exp (-θ * r)) ^ m :=
      (summable_geometric_of_lt_one (Real.exp_nonneg _) hr1).mul_left _
    simpa [mul_assoc] using h1.mul_of_nonneg hs_t
      (fun _ ↦ mul_nonneg (Real.exp_nonneg _) (pow_nonneg (Real.exp_nonneg _) _))
      (fun _ ↦ pow_nonneg (Real.exp_nonneg _) _)
  refine (tsum_le_tsum fun p : ℕ × ℕ ↦ hE_bound p.1 p.2).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun p : ℕ × ℕ ↦ mul_nonneg (mul_nonneg (Real.exp_nonneg _) (pow_nonneg (Real.exp_nonneg _) _))
      (pow_nonneg (Real.exp_nonneg _) _)) hs_prod]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hs_prod.tsum_prod]; dsimp only
  have hη_eq : -θ * (r / 2) = -η := by dsimp only [η]; ring
  have hinner (b : ℕ) :
      (∑' c : ℕ, Real.exp (-θ * (B₀ - 1 - d)) * (Real.exp (-θ * r)) ^ b *
        (Real.exp (-η)) ^ (c + 1)) =
      (Real.exp (-θ * (B₀ - 1 - d)) * Real.exp (-η) * (1 - Real.exp (-η))⁻¹) *
        (Real.exp (-θ * r)) ^ b := by
    have heq : (fun c : ℕ ↦ Real.exp (-θ * (B₀ - 1 - d)) * (Real.exp (-θ * r)) ^ b *
        (Real.exp (-η)) ^ (c + 1)) =
        fun c : ℕ ↦ (Real.exp (-θ * (B₀ - 1 - d)) * Real.exp (-η) * (Real.exp (-θ * r)) ^ b) *
          (Real.exp (-η)) ^ c := by
      ext c; rw [pow_succ']; ring
    rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_nonneg _) hr2']
    ring
  rw [hη_eq, tsum_congr hinner, tsum_mul_left,
    tsum_geometric_of_lt_one (Real.exp_nonneg _) hr1, div_eq_mul_inv, mul_inv]
  have hle_one : Real.exp (-η) ≤ 1 := hr2'.le
  have hnonneg : 0 ≤ Real.exp (-θ * (B₀ - 1 - d)) *
      (1 - Real.exp (-η))⁻¹ * (1 - Real.exp (-θ * r))⁻¹ :=
    mul_nonneg (mul_nonneg (Real.exp_nonneg _) (inv_nonneg.mpr (sub_nonneg.mpr hle_one)))
      (inv_nonneg.mpr (sub_nonneg.mpr hr1.le))
  calc (Real.exp (-θ * (B₀ - 1 - d)) * Real.exp (-η) * (1 - Real.exp (-η))⁻¹) *
        (1 - Real.exp (-θ * r))⁻¹
      = Real.exp (-η) * (Real.exp (-θ * (B₀ - 1 - d)) *
          (1 - Real.exp (-η))⁻¹ * (1 - Real.exp (-θ * r))⁻¹) := by ring
    _ ≤ 1 * (Real.exp (-θ * (B₀ - 1 - d)) *
          (1 - Real.exp (-η))⁻¹ * (1 - Real.exp (-θ * r))⁻¹) :=
        mul_le_mul_of_nonneg_right hle_one hnonneg
    _ = Real.exp (-θ * (B₀ - 1 - d)) *
          ((1 - Real.exp (-θ * r))⁻¹ * (1 - Real.exp (-η))⁻¹) := by ring

private lemma tendsto_exp_sub_div_atTop_zero {θ c r : ℝ} (hθ : 0 < θ) :
    Tendsto (fun K : ℕ ↦ Real.exp (-θ * ((K : ℝ) - c)) / r) atTop (nhds 0) := by
  have hlin : Tendsto (fun K : ℕ ↦ -θ * ((K : ℝ) - c)) atTop atBot := by
    simp_rw [neg_mul]
    exact Filter.tendsto_neg_atTop_atBot.comp
      ((tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := -c))).const_mul_atTop hθ)
  simpa using (Real.tendsto_exp_atBot.comp hlin).div_const r

private lemma stay_pos_of_compl_lt_half {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (μ : Measure (ℕ → α)) [IsProbabilityMeasure μ]
    (B : Set α) (hcompl : μ {ω : ℕ → α | ∀ k : ℕ, ω k ∈ B}ᶜ < 1 / 2) :
    (1 / 2 : ℝ≥0∞) < μ {ω : ℕ → α | ∀ k : ℕ, ω k ∈ B} := by
  have hmeas : MeasurableSet {ω : ℕ → α | ∀ k : ℕ, ω k ∈ B} := by
    have heq : {ω : ℕ → α | ∀ k : ℕ, ω k ∈ B} = ⋂ k : ℕ, (fun ω : ℕ → α ↦ ω k) ⁻¹' B := by
      ext ω; simp
    rw [heq]
    exact MeasurableSet.iInter fun k ↦ (measurable_pi_apply k) (Set.to_countable B).measurableSet
  have hsum : μ {ω : ℕ → α | ∀ k : ℕ, ω k ∈ B} + μ {ω : ℕ → α | ∀ k : ℕ, ω k ∈ B}ᶜ = 1 := by
    rw [measure_add_measure_compl hmeas, measure_univ]
  by_contra hle; push Not at hle
  have hlt := ENNReal.add_lt_add_of_le_of_lt (measure_ne_top _ _) hle hcompl
  have h1 : (1 : ℝ≥0∞) = 1 / 2 + 1 / 2 := (ENNReal.add_halves 1).symm
  rw [hsum, ← h1] at hlt
  exact lt_irrefl _ hlt

private lemma two_ofReal_quarter_eq_half :
    ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) = (1 / 2 : ℝ≥0∞) := by
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num, one_div,
    ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat, one_div]

/-! ### 2. Necessity branches for Dominant Systems 1 and 2 -/

/-- **Supercritical Dominant System 1 (`Q₂` overloaded) necessity witness (Lemma 3.3):**
when `λ₁, λ₂ ∈ (0, 1)`, `0 < p₁, p₂ ≤ 1`, $\lambda_1 \le \frac{p_1}{1 + p_1 p_2}$, and
$\lambda_2 > p_2 (1 - \lambda_1 - \lambda_1 p_2)$, `initTwoQueueState` is transient for
`origKernel`. -/
theorem isTransient_initTwoQueueState_of_dom1_q2_supercritical
    {lam1 lam2 p1 p2 : unitInterval}
    (hl1 : (lam1 : ℝ) ∈ Set.Ioo 0 1) (hl2 : (lam2 : ℝ) ∈ Set.Ioo 0 1)
    (hp1 : 0 < (p1 : ℝ)) (hp2 : 0 < (p2 : ℝ))
    (hcrit1 : (lam1 : ℝ) ≤ (p1 : ℝ) / (1 + (p1 : ℝ) * (p2 : ℝ)))
    (hcrit2 : (p2 : ℝ) * (1 - (lam1 : ℝ) - (lam1 : ℝ) * (p2 : ℝ)) < (lam2 : ℝ)) :
    (origKernel lam1 lam2 p1 p2).IsTransient initTwoQueueState := by
  set ε2 : ℝ := (lam2 : ℝ) - (p2 : ℝ) * (1 - (lam1 : ℝ) - (lam1 : ℝ) * (p2 : ℝ))
  have hε2 : 0 < ε2 := sub_pos.mpr hcrit2
  set θ1 : ℝ := expTiltTheta (ε2 / 2) 4
  set d1 : ℝ := 1 - Real.exp (-θ1 * (ε2 / 4))
  have hθ1 : 0 < θ1 := expTiltTheta_pos (half_pos hε2) (by norm_num)
  set r2 : ℝ := ε2 / 4
  have hr2 : 0 < r2 := by positivity
  set θ2 : ℝ := expTiltTheta r2 2
  set d2 : ℝ := (1 - Real.exp (-θ2 * r2)) * (1 - Real.exp (-θ2 * (r2 / 2)))
  have hθ2 : 0 < θ2 := expTiltTheta_pos hr2 (by norm_num)
  obtain ⟨K1, hK1⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp (tendsto_exp_sub_div_atTop_zero (c := 0) (r := d1) hθ1)).2
      (1 / 4) (by norm_num))
  obtain ⟨K2, hK2⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp (tendsto_exp_sub_div_atTop_zero (c := 3) (r := d2) hθ2)).2
      (1 / 4) (by norm_num))
  let K : ℕ := max (max (2 * K1 + 1) (4 * K2 + 9)) 1
  let y : TwoQueueState := ⟨0, K, .firstTx⟩
  let B : Set TwoQueueState := {s | 1 ≤ s.q2}
  set μ := markovChainLaw (Measure.dirac y) (dom1Kernel lam1 lam2 p1 p2)
  have hboundA : μ {ω | ∃ k : ℕ, dom1LyapL1 p2 (ω k) ≤
      ((K : ℝ) + 1) / 2 + (ε2 / 2) * (k : ℝ)} < ENNReal.ofReal (1 / 4) := by
    refine (markovChainLaw_exists_sub_linear_le (dom1Kernel lam1 lam2 p1 p2)
      hε2 (by norm_num : (0 : ℝ) < 4)
      (fun x z hp ↦ by
        rw [dom1Kernel_real_singleton, dom1Transition_def] at hp
        obtain ⟨a, _, rfl⟩ := exists_eq_of_innovationTransition_pos hp
          (slotWeight_unitInterval_hyps lam1 lam2 p1 p2).1
        exact dom1LyapL1_diff_le_four p2 (dom1SlotStep_q1_abs_le x a) (dom1SlotStep_q2_abs_le x a))
      (fun x ↦ by
        simp_rw [dom1Kernel_real_singleton, dom1Transition_def]
        rw [tsum_innovationTransition_mul]; exact dom1LyapL1_dom1_drift_ge x)
      y (((K : ℝ) + 1) / 2)).trans_lt ?_
    rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    have hfy : dom1LyapL1 p2 y = (K : ℝ) + 1 := by simp [y, dom1LyapL1_def]
    have hdiff : dom1LyapL1 p2 y - ((K : ℝ) + 1) / 2 = ((K : ℝ) + 1) / 2 := by linarith
    rw [hdiff]
    have hK_ge : K1 ≤ (K + 1) / 2 := by omega
    have hcast : (K1 : ℝ) ≤ ((K : ℝ) + 1) / 2 := by
      have : (K1 : ℝ) ≤ (((K + 1) / 2 : ℕ) : ℝ) := Nat.cast_le.mpr hK_ge
      have hdiv : (((K + 1) / 2 : ℕ) : ℝ) ≤ ((K : ℝ) + 1) / 2 := by
        have := Nat.cast_div_le (m := K + 1) (n := 2) (α := ℝ); push_cast at this; linarith
      linarith
    have hK1_lt : Real.exp (-θ1 * ((K1 : ℝ) - 0)) / d1 < 1 / 4 := hK1 K1 le_rfl
    exact (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (by linarith) (by linarith)))
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))).trans_lt hK1_lt
  have hboundB : μ {ω | ∃ k : ℕ, (((K : ℝ) - 1) / 4) + r2 * (k : ℝ) ≤
      dom1LyapL2 p1 p2 (ω k)} < ENNReal.ofReal (1 / 4) := by
    have hB0 : 1 < ((K : ℝ) - 1) / 4 := by
      have : (9 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 9 ≤ K by omega)
      linarith
    refine (markovChainLaw_exists_ge_linear_le (dom1Kernel lam1 lam2 p1 p2)
      (by norm_num : (0 : ℝ) < 2) hr2
      (fun x z hp ↦ by
        rw [dom1Kernel_real_singleton, dom1Transition_def] at hp
        obtain ⟨a, _, rfl⟩ := exists_eq_of_innovationTransition_pos hp
          (slotWeight_unitInterval_hyps lam1 lam2 p1 p2).1
        exact dom1LyapL2_diff_le_two p1 p2 (dom1SlotStep_q1_abs_le x a))
      (fun x hx ↦ by
        have hq1 : 1 ≤ x.q1 := by
          by_contra h0; push Not at h0
          rw [dom1LyapL2_def] at hx
          have : (x.q1 : ℝ) = 0 := Nat.cast_eq_zero.mpr (by omega)
          split_ifs at hx <;> linarith [(dom1_coeff_bounds p1 p2).1]
        simp_rw [dom1Kernel_real_singleton, dom1Transition_def]
        rw [tsum_innovationTransition_mul]
        exact (dom1LyapL2_drift_of_pos_q1 hq1).trans_le (sub_nonpos.mpr hcrit1))
      (by simp [y, dom1LyapL2_def]) hB0).trans_lt ?_
    rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    have hK_ge : K2 ≤ (K - 9) / 4 := by omega
    have hcast : (K2 : ℝ) ≤ ((K : ℝ) - 9) / 4 := by
      have : (K2 : ℝ) ≤ (((K - 9) / 4 : ℕ) : ℝ) := Nat.cast_le.mpr hK_ge
      have hdiv : (((K - 9) / 4 : ℕ) : ℝ) ≤ ((K : ℝ) - 9) / 4 := by
        have h9 : 9 ≤ K := by omega
        have := Nat.cast_div_le (m := K - 9) (n := 4) (α := ℝ); rw [Nat.cast_sub h9] at this
        push_cast at this; linarith
      linarith
    have hsub_ge : (K2 : ℝ) - 3 ≤ ((K : ℝ) - 1) / 4 - 1 - 2 := by linarith
    have hd2_pos : 0 < d2 := mul_pos
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith)))
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith)))
    have hK2_lt : Real.exp (-θ2 * ((K2 : ℝ) - 3)) / d2 < 1 / 4 := hK2 K2 le_rfl
    exact (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hsub_ge (by linarith))) hd2_pos.le).trans_lt hK2_lt
  have hcompl_sub : {ω : ℕ → TwoQueueState | ∀ k : ℕ, ω k ∈ B}ᶜ ⊆
      {ω | ∃ k : ℕ, dom1LyapL1 p2 (ω k) ≤ ((K : ℝ) + 1) / 2 + (ε2 / 2) * (k : ℝ)} ∪
        {ω | ∃ k : ℕ, (((K : ℝ) - 1) / 4) + r2 * (k : ℝ) ≤ dom1LyapL2 p1 p2 (ω k)} := by
    intro ω hω
    simp only [B, mem_compl_iff, mem_ofPred_eq, not_forall, not_le] at hω
    obtain ⟨k, hk⟩ := hω
    have hq2_zero : (ω k).q2 = 0 := by omega
    have hL1_le : dom1LyapL1 p2 (ω k) ≤ 2 * dom1LyapL2 p1 p2 (ω k) + 1 := by
      obtain ⟨_, hc1⟩ := dom1_coeff_bounds p1 p2
      rw [dom1LyapL1_def, dom1LyapL2_def, hq2_zero]; simp only [Nat.cast_zero, add_zero]
      have hp2_c : (p2 : ℝ) * (1 + (p2 : ℝ)) ≤ 2 := by nlinarith [p2.2.1, p2.2.2]
      have hq1_nn : (0 : ℝ) ≤ ((ω k).q1 : ℝ) := Nat.cast_nonneg _
      split_ifs <;> nlinarith [p2.2.1]
    by_cases hA : dom1LyapL1 p2 (ω k) ≤ ((K : ℝ) + 1) / 2 + (ε2 / 2) * (k : ℝ)
    · exact Or.inl ⟨k, hA⟩
    · refine Or.inr ⟨k, ?_⟩; dsimp only [r2]; linarith
  have hcompl_lt : μ {ω : ℕ → TwoQueueState | ∀ k : ℕ, ω k ∈ B}ᶜ < 1 / 2 :=
    (measure_mono hcompl_sub).trans_lt ((measure_union_le _ _).trans_lt
      ((ENNReal.add_lt_add hboundA hboundB).trans_eq two_ofReal_quarter_eq_half))
  exact isTransient_initTwoQueueState_origKernel_of_stay_mem_pos hl1 hl2 hp1 hp2
    (dom1Kernel lam1 lam2 p1 p2) (by simp [initTwoQueueState_def, B])
    (fun s hs ↦ origKernel_eq_dom1Kernel_of_pos lam1 lam2 p1 p2 hs)
    (by simp [B]; omega) (reaches_zero_q2_origKernel hl1 hl2 hp1 hp2 K)
    ((by norm_num : (0 : ℝ≥0∞) < 1 / 2).trans (stay_pos_of_compl_lt_half μ B hcompl_lt))

private noncomputable def dom2PullbackKernel (lam1 lam2 p1 p2 : unitInterval) :
    Kernel TwoQueueState TwoQueueState where
  toFun s := (dom2Kernel lam1 lam2 p1 p2 s.toDom2State).map Dom2State.toTwoQueueState
  measurable' := Measurable.of_discrete

private instance instIsMarkovKernelDom2Pullback (lam1 lam2 p1 p2 : unitInterval) :
    IsMarkovKernel (dom2PullbackKernel lam1 lam2 p1 p2) where
  isProbabilityMeasure s := ⟨by
    dsimp only [dom2PullbackKernel, Kernel.coe_mk]
    rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩

private lemma dom2PullbackKernel_eq_origKernel_of_pos {lam1 lam2 p1 p2 : unitInterval}
    {s : TwoQueueState} (hq1 : 1 ≤ s.q1) :
    dom2PullbackKernel lam1 lam2 p1 p2 s = origKernel lam1 lam2 p1 p2 s := by
  dsimp only [dom2PullbackKernel, Kernel.coe_mk]
  rw [dom2Kernel_toDom2State_eq_map_origKernel_of_pos lam1 lam2 p1 p2 hq1,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  have hid : Dom2State.toTwoQueueState ∘ TwoQueueState.toDom2State = id :=
    funext Dom2State.toTwoQueueState_toDom2State
  rw [hid, Measure.map_id]

private lemma dom2PullbackKernel_stay_q1_eq {lam1 lam2 p1 p2 : unitInterval} (K : ℕ) :
    (markovChainLaw (Measure.dirac (⟨K, 0, .firstTx⟩ : TwoQueueState))
      (dom2PullbackKernel lam1 lam2 p1 p2)) {ω | ∀ k : ℕ, 1 ≤ (ω k).q1} =
    (markovChainLaw (Measure.dirac ((⟨K, 0, .firstTx⟩ : TwoQueueState).toDom2State))
      (dom2Kernel lam1 lam2 p1 p2)) {ω | ∀ k : ℕ, 1 ≤ (ω k).q1} := by
  let E1 : ℕ → Set (ℕ → TwoQueueState) := fun n ↦ {ω | ∀ k ≤ n, 1 ≤ (ω k).q1}
  let E2 : ℕ → Set (ℕ → Dom2State) := fun n ↦ {ω | ∀ k ≤ n, 1 ≤ (ω k).q1}
  have hprefix (n : ℕ) :
      (markovChainLaw (Measure.dirac (⟨K, 0, .firstTx⟩ : TwoQueueState))
        (dom2PullbackKernel lam1 lam2 p1 p2)) (E1 n) =
      (markovChainLaw (Measure.dirac ((⟨K, 0, .firstTx⟩ : TwoQueueState).toDom2State))
        (dom2Kernel lam1 lam2 p1 p2)) (E2 n) := by
    let S1 : Set (Fin (n + 1) → TwoQueueState) := {w | ∀ i, 1 ≤ (w i).q1}
    let S2 : Set (Fin (n + 1) → Dom2State) := {w | ∀ i, 1 ≤ (w i).q1}
    let S2_sub : Set S2 := {w : S2 | ∀ i, (w.1 i).phase ≠ .retransmitDummy}
    have hmap1 : (markovChainLaw (Measure.dirac (⟨K, 0, .firstTx⟩ : TwoQueueState))
        (dom2PullbackKernel lam1 lam2 p1 p2)) (E1 n) =
        ∑' w : S1, ((Measure.dirac (⟨K, 0, .firstTx⟩ : TwoQueueState)) {w.1 0} *
          ∏ i : Fin n, (dom2PullbackKernel lam1 lam2 p1 p2) (w.1 i.castSucc) {w.1 i.succ}) := by
      have hpre : E1 n = (fun ω (i : Fin (n + 1)) ↦ ω i.1) ⁻¹' S1 := by
        ext ω; simp only [E1, S1, mem_ofPred_eq, Set.mem_preimage]
        exact ⟨fun h i ↦ h i.1 (Nat.lt_succ_iff.mp i.2), fun h k hk ↦ h ⟨k, Nat.lt_succ_of_le hk⟩⟩
      have hS1_bi : S1 = ⋃ u ∈ S1, ({u} : Set (Fin (n + 1) → TwoQueueState)) :=
        (Set.biUnion_of_singleton S1).symm
      rw [hpre, ← Measure.map_apply (by fun_prop) (Set.to_countable S1).measurableSet]
      conv_lhs => rw [hS1_bi]
      rw [measure_biUnion (Set.to_countable S1)
        (fun u _ v _ huv ↦ Set.disjoint_singleton.mpr huv) (fun u _ ↦ measurableSet_singleton u)]
      exact tsum_congr fun w : S1 ↦ markovChainLaw_map_prefix_apply_singleton
        (Measure.dirac (⟨K, 0, .firstTx⟩ : TwoQueueState))
        (dom2PullbackKernel lam1 lam2 p1 p2) n w.1
    have hmap2 : (markovChainLaw (Measure.dirac ((⟨K, 0, .firstTx⟩ : TwoQueueState).toDom2State))
        (dom2Kernel lam1 lam2 p1 p2)) (E2 n) =
        ∑' w : S2, ((Measure.dirac ((⟨K, 0, .firstTx⟩ : TwoQueueState).toDom2State)) {w.1 0} *
          ∏ i : Fin n, (dom2Kernel lam1 lam2 p1 p2) (w.1 i.castSucc) {w.1 i.succ}) := by
      have hpre : E2 n = (fun ω (i : Fin (n + 1)) ↦ ω i.1) ⁻¹' S2 := by
        ext ω; simp only [E2, S2, mem_ofPred_eq, Set.mem_preimage]
        exact ⟨fun h i ↦ h i.1 (Nat.lt_succ_iff.mp i.2), fun h k hk ↦ h ⟨k, Nat.lt_succ_of_le hk⟩⟩
      have hS2_bi : S2 = ⋃ u ∈ S2, ({u} : Set (Fin (n + 1) → Dom2State)) :=
        (Set.biUnion_of_singleton S2).symm
      rw [hpre, ← Measure.map_apply (by fun_prop) (Set.to_countable S2).measurableSet]
      conv_lhs => rw [hS2_bi]
      rw [measure_biUnion (Set.to_countable S2)
        (fun u _ v _ huv ↦ Set.disjoint_singleton.mpr huv) (fun u _ ↦ measurableSet_singleton u)]
      exact tsum_congr fun w : S2 ↦ markovChainLaw_map_prefix_apply_singleton
        (Measure.dirac ((⟨K, 0, .firstTx⟩ : TwoQueueState).toDom2State))
        (dom2Kernel lam1 lam2 p1 p2) n w.1
    rw [hmap1, hmap2]
    let e : S1 ≃ S2_sub :=
      { toFun := fun w ↦ ⟨⟨fun i ↦ (w.1 i).toDom2State, fun i ↦ w.2 i⟩, fun i ↦ by
          have hne (s : TwoQueueState) : s.toDom2State.phase ≠ .retransmitDummy := by
            rcases s with ⟨q1, q2, ph⟩; cases ph <;> exact fun h ↦ by cases h
          exact hne (w.1 i)⟩
        invFun := fun w ↦ ⟨fun i ↦ (w.1.1 i).toTwoQueueState, fun i ↦ w.1.2 i⟩
        left_inv := fun w ↦ Subtype.ext (funext fun i ↦ Dom2State.toTwoQueueState_toDom2State _)
        right_inv := fun w ↦ Subtype.ext (Subtype.ext (funext fun i ↦
          Dom2State.toDom2State_toTwoQueueState (w.2 i))) }
    have heq_sub :
        (∑' w : S2_sub,
          ((Measure.dirac ((⟨K, 0, .firstTx⟩ : TwoQueueState).toDom2State)) {w.1.1 0} *
            ∏ i : Fin n, (dom2Kernel lam1 lam2 p1 p2) (w.1.1 i.castSucc) {w.1.1 i.succ})) =
        (∑' w : S2, ((Measure.dirac ((⟨K, 0, .firstTx⟩ : TwoQueueState).toDom2State)) {w.1 0} *
          ∏ i : Fin n, (dom2Kernel lam1 lam2 p1 p2) (w.1 i.castSucc) {w.1 i.succ})) := by
      refine tsum_subtype_eq_of_support_subset
        (f := fun w : S2 ↦
          (Measure.dirac ((⟨K, 0, .firstTx⟩ : TwoQueueState).toDom2State)) {w.1 0} *
            ∏ i : Fin n, (dom2Kernel lam1 lam2 p1 p2) (w.1 i.castSucc) {w.1 i.succ})
        (s := S2_sub) ?_
      intro w hw; simp only [Function.mem_support, ne_eq] at hw
      intro i
      refine Fin.induction ?_ (fun j ih ↦ ?_) i
      · by_cases h0 : w.1 0 = (⟨K, 0, .firstTx⟩ : TwoQueueState).toDom2State
        · have hph0 : ((⟨K, 0, .firstTx⟩ : TwoQueueState).toDom2State).phase = .firstTx := rfl
          rw [h0, hph0]; exact fun h ↦ by cases h
        · exact False.elim (hw (by simp [Measure.dirac_apply' _ (measurableSet_singleton _), h0]))
      · by_contra hret
        have hp0 : (dom2Kernel lam1 lam2 p1 p2 (w.1 j.castSucc)) {w.1 j.succ} = 0 := by
          rw [dom2Kernel_apply_singleton, dom2Transition_def, innovationTransition_eq_sum_ite,
            ENNReal.ofReal_eq_zero]
          refine Finset.sum_nonpos fun a _ ↦ ?_
          split_ifs with hstep
          · have hq1_pos : 1 ≤ (w.1 j.succ).q1 := w.2 j.succ
            rw [← hstep] at hq1_pos hret
            rcases hcast : w.1 j.castSucc with ⟨q1, q2, ph⟩
            rw [hcast] at hq1_pos hret
            rcases a with ⟨a1, a2, t1, t2⟩
            cases ph with
            | firstTx =>
              cases a1 <;> cases a2 <;> cases t1 <;> cases t2 <;>
                simp only [dom2SlotStep_def] at hq1_pos hret
              all_goals
                cases hq2 : decide (0 < q2) <;> simp [hq2] at hq1_pos hret
              all_goals omega
            | retransmitReal => simp only [dom2SlotStep_def] at hret; simp at hret
            | retransmitDummy => simp only [dom2SlotStep_def] at hret; simp at hret
          · exact le_rfl
        have hprod0 :
            (∏ i : Fin n, (dom2Kernel lam1 lam2 p1 p2) (w.1 i.castSucc) {w.1 i.succ}) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) hp0
        exact hw (mul_eq_zero_of_right _ hprod0)
    rw [← heq_sub, ← e.tsum_eq]
    refine tsum_congr fun w ↦ ?_
    have hdir : (Measure.dirac (⟨K, 0, .firstTx⟩ : TwoQueueState)) {w.1 0} =
        (Measure.dirac ((⟨K, 0, .firstTx⟩ : TwoQueueState).toDom2State)) {(e w).1.1 0} := by
      simp only [e, Equiv.coe_fn_mk, Measure.dirac_apply' _ (measurableSet_singleton _)]
      by_cases h0 : w.1 0 = ⟨K, 0, .firstTx⟩
      · simp [h0]
      · have h0' : (w.1 0).toDom2State ≠ (⟨K, 0, .firstTx⟩ : TwoQueueState).toDom2State :=
          fun h ↦ h0 (by simpa using congrArg Dom2State.toTwoQueueState h)
        simp [h0, h0']
    rw [hdir]; congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hq1 : 1 ≤ (w.1 i.castSucc).q1 := w.2 i.castSucc
    dsimp only [e, Equiv.coe_fn_mk]
    rw [dom2PullbackKernel_eq_origKernel_of_pos hq1,
      dom2Kernel_toDom2State_eq_map_origKernel_of_pos lam1 lam2 p1 p2 hq1,
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
    congr 1; ext s
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h : s = w.1 i.succ ↦ congrArg TwoQueueState.toDom2State h,
      fun h : s.toDom2State = (w.1 i.succ).toDom2State ↦ by
        simpa using congrArg Dom2State.toTwoQueueState h⟩
  have hE1_meas (n : ℕ) : MeasurableSet (E1 n) := by
    have hEq : E1 n = ⋂ k ∈ Finset.range (n + 1),
        (fun ω : ℕ → TwoQueueState ↦ ω k) ⁻¹' {s | 1 ≤ s.q1} := by
      ext ω; simp only [E1, mem_ofPred_eq, mem_iInter, Finset.mem_range, Set.mem_preimage]
      exact ⟨fun h k hk ↦ h k (Nat.lt_succ_iff.mp hk), fun h k hk ↦ h k (Nat.lt_succ_of_le hk)⟩
    rw [hEq]; exact MeasurableSet.biInter (Finset.countable_toSet (Finset.range (n + 1)))
      fun k _ ↦ (measurable_pi_apply k) (Set.to_countable _).measurableSet
  have hE2_meas (n : ℕ) : MeasurableSet (E2 n) := by
    have hEq : E2 n = ⋂ k ∈ Finset.range (n + 1),
        (fun ω : ℕ → Dom2State ↦ ω k) ⁻¹' {u | 1 ≤ u.q1} := by
      ext ω; simp only [E2, mem_ofPred_eq, mem_iInter, Finset.mem_range, Set.mem_preimage]
      exact ⟨fun h k hk ↦ h k (Nat.lt_succ_iff.mp hk), fun h k hk ↦ h k (Nat.lt_succ_of_le hk)⟩
    rw [hEq]; exact MeasurableSet.biInter (Finset.countable_toSet (Finset.range (n + 1)))
      fun k _ ↦ (measurable_pi_apply k) (Set.to_countable _).measurableSet
  have ht1 := tendsto_measure_iInter_atTop
    (μ := markovChainLaw (Measure.dirac (⟨K, 0, .firstTx⟩ : TwoQueueState))
      (dom2PullbackKernel lam1 lam2 p1 p2))
    (fun n ↦ (hE1_meas n).nullMeasurableSet) (fun m n hmn ω hω k hk ↦ hω k (hk.trans hmn))
    ⟨0, measure_ne_top _ _⟩
  have ht2 := tendsto_measure_iInter_atTop
    (μ := markovChainLaw (Measure.dirac ((⟨K, 0, .firstTx⟩ : TwoQueueState).toDom2State))
      (dom2Kernel lam1 lam2 p1 p2))
    (fun n ↦ (hE2_meas n).nullMeasurableSet) (fun m n hmn ω hω k hk ↦ hω k (hk.trans hmn))
    ⟨0, measure_ne_top _ _⟩
  have hI1 : (⋂ n : ℕ, E1 n) = {ω : ℕ → TwoQueueState | ∀ k : ℕ, 1 ≤ (ω k).q1} := by
    ext ω; simp only [E1, mem_iInter, mem_ofPred_eq]
    exact ⟨fun h k ↦ h k k le_rfl, fun h n k _ ↦ h k⟩
  have hI2 : (⋂ n : ℕ, E2 n) = {ω : ℕ → Dom2State | ∀ k : ℕ, 1 ≤ (ω k).q1} := by
    ext ω; simp only [E2, mem_iInter, mem_ofPred_eq]
    exact ⟨fun h k ↦ h k k le_rfl, fun h n k _ ↦ h k⟩
  have hfn : (fun n ↦ (markovChainLaw (Measure.dirac (⟨K, 0, .firstTx⟩ : TwoQueueState))
        (dom2PullbackKernel lam1 lam2 p1 p2)) (E1 n)) =
      (fun n ↦ (markovChainLaw (Measure.dirac ((⟨K, 0, .firstTx⟩ : TwoQueueState).toDom2State))
        (dom2Kernel lam1 lam2 p1 p2)) (E2 n)) := funext hprefix
  change Tendsto (fun n ↦ (markovChainLaw (Measure.dirac (⟨K, 0, .firstTx⟩ : TwoQueueState))
    (dom2PullbackKernel lam1 lam2 p1 p2)) (E1 n)) atTop _ at ht1
  rw [hfn] at ht1
  rw [← hI1, ← hI2]
  exact tendsto_nhds_unique ht1 ht2

/-- **Supercritical Dominant System 2 (`Q₁` overloaded) necessity witness (Lemma 3.3):**
when `λ₁, λ₂ ∈ (0, 1)`, `0 < p₁ < 1`, `0 < p₂ ≤ 1`,
$\lambda_2 \le \frac{p_2 (1 - p_1)}{1 + p_1 p_2}$, and
$\lambda_1 > \frac{p_1 (1 - p_1 - \lambda_2 p_1)}{1 - p_1}$, `initTwoQueueState` is transient for
`origKernel`. -/
theorem isTransient_initTwoQueueState_of_dom2_q1_supercritical
    {lam1 lam2 p1 p2 : unitInterval}
    (hl1 : (lam1 : ℝ) ∈ Set.Ioo 0 1) (hl2 : (lam2 : ℝ) ∈ Set.Ioo 0 1)
    (hp1 : 0 < (p1 : ℝ)) (hp1_lt : (p1 : ℝ) < 1) (hp2 : 0 < (p2 : ℝ))
    (hcrit2 : (lam2 : ℝ) ≤ (p2 : ℝ) * (1 - (p1 : ℝ)) / (1 + (p1 : ℝ) * (p2 : ℝ)))
    (hcrit1 : (p1 : ℝ) * (1 - (p1 : ℝ) - (lam2 : ℝ) * (p1 : ℝ)) / (1 - (p1 : ℝ)) < (lam1 : ℝ)) :
    (origKernel lam1 lam2 p1 p2).IsTransient initTwoQueueState := by
  have hp1_sub : 0 < 1 - (p1 : ℝ) := sub_pos.mpr hp1_lt
  set ε1 : ℝ := (1 - (p1 : ℝ)) * (lam1 : ℝ) + (p1 : ℝ) ^ 2 * (lam2 : ℝ) -
    (1 - (p1 : ℝ)) * (p1 : ℝ)
  have hε1 : 0 < ε1 := by
    have h1 := (div_lt_iff₀ hp1_sub).mp hcrit1; dsimp only [ε1]; nlinarith
  set θ1 : ℝ := expTiltTheta (ε1 / 2) 3
  set d1 : ℝ := 1 - Real.exp (-θ1 * (ε1 / 4))
  have hθ1 : 0 < θ1 := expTiltTheta_pos (half_pos hε1) (by norm_num)
  set r2 : ℝ := ε1 / 2
  have hr2 : 0 < r2 := half_pos hε1
  set θ2 : ℝ := expTiltTheta r2 2
  set d2 : ℝ := (1 - Real.exp (-θ2 * r2)) * (1 - Real.exp (-θ2 * (r2 / 2)))
  have hθ2 : 0 < θ2 := expTiltTheta_pos hr2 (by norm_num)
  obtain ⟨K1, hK1⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp (tendsto_exp_sub_div_atTop_zero (c := 0) (r := d1) hθ1)).2
      (1 / 4) (by norm_num))
  obtain ⟨K2, hK2⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp (tendsto_exp_sub_div_atTop_zero (c := 3) (r := d2) hθ2)).2
      (1 / 4) (by norm_num))
  obtain ⟨K0, hK0⟩ := exists_nat_gt ((max (2 * K1 + 1) (2 * K2 + 5)) / (1 - (p1 : ℝ)))
  let K : ℕ := max K0 1
  let y : TwoQueueState := ⟨K, 0, .firstTx⟩
  set μ := markovChainLaw (Measure.dirac y.toDom2State) (dom2Kernel lam1 lam2 p1 p2)
  have hK0' : max (2 * (K1 : ℝ) + 1) (2 * (K2 : ℝ) + 5) / (1 - (p1 : ℝ)) < (K0 : ℝ) := by
    exact_mod_cast hK0
  have h1 : max (2 * (K1 : ℝ) + 1) (2 * (K2 : ℝ) + 5) < (K0 : ℝ) * (1 - (p1 : ℝ)) :=
    (div_lt_iff₀ hp1_sub).mp hK0'
  have h3 : (K0 : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (le_max_left K0 1)
  have hK_gt1 : 2 * (K1 : ℝ) + 1 < (1 - (p1 : ℝ)) * (K : ℝ) := by
    have h2 : 2 * (K1 : ℝ) + 1 ≤ max (2 * (K1 : ℝ) + 1) (2 * (K2 : ℝ) + 5) := le_max_left _ _
    nlinarith
  have hK_gt2 : 2 * (K2 : ℝ) + 5 < (1 - (p1 : ℝ)) * (K : ℝ) := by
    have h2 : 2 * (K2 : ℝ) + 5 ≤ max (2 * (K1 : ℝ) + 1) (2 * (K2 : ℝ) + 5) := le_max_right _ _
    nlinarith
  have hboundA : μ {ω | ∃ k : ℕ, dom2LyapW1 p1 (ω k) ≤
      ((1 - (p1 : ℝ)) * (K : ℝ)) / 2 + (ε1 / 2) * (k : ℝ)} < ENNReal.ofReal (1 / 4) := by
    refine (markovChainLaw_exists_sub_linear_le (dom2Kernel lam1 lam2 p1 p2)
      hε1 (by norm_num : (0 : ℝ) < 3)
      (fun u v hp ↦ by
        rw [dom2Kernel_real_singleton, dom2Transition_def] at hp
        obtain ⟨a, _, rfl⟩ := exists_eq_of_innovationTransition_pos hp
          (slotWeight_unitInterval_hyps lam1 lam2 p1 p2).1
        exact dom2LyapW1_diff_le_three p1 (dom2SlotStep_q1_abs_le u a) (dom2SlotStep_q2_abs_le u a))
      (fun u ↦ by
        simp_rw [dom2Kernel_real_singleton, dom2Transition_def]
        rw [tsum_innovationTransition_mul]
        exact (show ε1 = (1 - (p1 : ℝ)) * (lam1 : ℝ) + (p1 : ℝ) ^ 2 * (lam2 : ℝ) -
          (p1 : ℝ) * (1 - (p1 : ℝ)) by dsimp only [ε1]; ring).trans_le
          (dom2LyapW1_dom2_drift_ge (lam1 := lam1) (lam2 := lam2) (p1 := p1) (p2 := p2) u))
      y.toDom2State (((1 - (p1 : ℝ)) * (K : ℝ)) / 2)).trans_lt ?_
    rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    have hy2 : y.toDom2State = ⟨K, 0, .firstTx⟩ := rfl
    have hfy : dom2LyapW1 p1 y.toDom2State = (1 - (p1 : ℝ)) * (K : ℝ) := by
      rw [hy2, dom2LyapW1_def]; simp
    have hdiff : dom2LyapW1 p1 y.toDom2State - ((1 - (p1 : ℝ)) * (K : ℝ)) / 2 =
        ((1 - (p1 : ℝ)) * (K : ℝ)) / 2 := by linarith
    rw [hdiff]
    have hK1_lt : Real.exp (-θ1 * ((K1 : ℝ) - 0)) / d1 < 1 / 4 := hK1 K1 le_rfl
    exact (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (by linarith) (by linarith)))
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))).trans_lt hK1_lt
  have hboundB : μ {ω | ∃ k : ℕ, (((1 - (p1 : ℝ)) * (K : ℝ)) / 2 - 1) + r2 * (k : ℝ) ≤
      dom2LyapW2 p1 p2 (ω k)} < ENNReal.ofReal (1 / 4) := by
    have hK2_nn : (0 : ℝ) ≤ (K2 : ℝ) := Nat.cast_nonneg _
    have hB0 : 1 < ((1 - (p1 : ℝ)) * (K : ℝ)) / 2 - 1 := by linarith
    have hyW2 : dom2LyapW2 p1 p2 y.toDom2State ≤ 1 := by
      have hy2 : y.toDom2State = ⟨K, 0, .firstTx⟩ := rfl
      rw [hy2, dom2LyapW2_def]; simp
    refine (markovChainLaw_exists_ge_linear_le (dom2Kernel lam1 lam2 p1 p2)
      (by norm_num : (0 : ℝ) < 2) hr2
      (fun u v hp ↦ by
        rw [dom2Kernel_real_singleton, dom2Transition_def] at hp
        obtain ⟨a, _, rfl⟩ := exists_eq_of_innovationTransition_pos hp
          (slotWeight_unitInterval_hyps lam1 lam2 p1 p2).1
        exact dom2LyapW2_diff_le_two p1 p2 (dom2SlotStep_q2_abs_le u a))
      (fun u hu ↦ by
        have hq2 : 1 ≤ u.q2 := by
          by_contra h0; push Not at h0
          obtain ⟨_, hc1⟩ := dom2_coeff_bounds p1 p2
          rw [dom2LyapW2_def] at hu
          have : (u.q2 : ℝ) = 0 := Nat.cast_eq_zero.mpr (by omega)
          rcases u with ⟨q1, q2, ph⟩; cases ph <;> linarith
        simp_rw [dom2Kernel_real_singleton, dom2Transition_def]
        rw [tsum_innovationTransition_mul, dom2LyapW2_dom2_drift_eq hq2]
        exact sub_nonpos.mpr hcrit2)
      hyW2 hB0).trans_lt ?_
    rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    have hsub_ge : (K2 : ℝ) - 3 ≤ (((1 - (p1 : ℝ)) * (K : ℝ)) / 2 - 1) - 1 - 2 := by linarith
    have hd2_pos : 0 < d2 := mul_pos
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith)))
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith)))
    have hK2_lt : Real.exp (-θ2 * ((K2 : ℝ) - 3)) / d2 < 1 / 4 := hK2 K2 le_rfl
    exact (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hsub_ge (by linarith))) hd2_pos.le).trans_lt hK2_lt
  have hcompl_sub : {ω : ℕ → Dom2State | ∀ k : ℕ, 1 ≤ (ω k).q1}ᶜ ⊆
      {ω | ∃ k : ℕ, dom2LyapW1 p1 (ω k) ≤ ((1 - (p1 : ℝ)) * (K : ℝ)) / 2 + (ε1 / 2) * (k : ℝ)} ∪
        {ω | ∃ k : ℕ, (((1 - (p1 : ℝ)) * (K : ℝ)) / 2 - 1) + r2 * (k : ℝ) ≤
          dom2LyapW2 p1 p2 (ω k)} := by
    intro ω hω
    simp only [mem_compl_iff, mem_ofPred_eq, not_forall, not_le] at hω
    obtain ⟨k, hk⟩ := hω
    have hq1_zero : (ω k).q1 = 0 := by omega
    have hW1_le : dom2LyapW1 p1 (ω k) ≤ dom2LyapW2 p1 p2 (ω k) + 1 := by
      obtain ⟨hc0, _⟩ := dom2_coeff_bounds p1 p2
      rw [dom2LyapW1_def, dom2LyapW2_def, hq1_zero]; simp only [Nat.cast_zero, mul_zero, zero_add]
      have hsq1 : (p1 : ℝ) ^ 2 ≤ 1 := by nlinarith [p1.2.1, p1.2.2]
      have hq2_nn : (0 : ℝ) ≤ ((ω k).q2 : ℝ) := Nat.cast_nonneg _
      cases (ω k).phase <;> nlinarith [p1.2.1, p1.2.2]
    by_cases hA : dom2LyapW1 p1 (ω k) ≤ ((1 - (p1 : ℝ)) * (K : ℝ)) / 2 + (ε1 / 2) * (k : ℝ)
    · exact Or.inl ⟨k, hA⟩
    · refine Or.inr ⟨k, ?_⟩; dsimp only [r2]; linarith
  have hcompl_lt : μ {ω : ℕ → Dom2State | ∀ k : ℕ, 1 ≤ (ω k).q1}ᶜ < 1 / 2 :=
    (measure_mono hcompl_sub).trans_lt ((measure_union_le _ _).trans_lt
      ((ENNReal.add_lt_add hboundA hboundB).trans_eq two_ofReal_quarter_eq_half))
  have hstay_orig : (1 / 2 : ℝ≥0∞) <
      (markovChainLaw (Measure.dirac y) (dom2PullbackKernel lam1 lam2 p1 p2))
        {ω : ℕ → TwoQueueState | ∀ k : ℕ, 1 ≤ (ω k).q1} := by
    rw [dom2PullbackKernel_stay_q1_eq K]
    exact stay_pos_of_compl_lt_half μ {u : Dom2State | 1 ≤ u.q1} hcompl_lt
  exact isTransient_initTwoQueueState_origKernel_of_stay_mem_pos hl1 hl2 hp1 hp2
    (dom2PullbackKernel lam1 lam2 p1 p2) (B := {s : TwoQueueState | 1 ≤ s.q1})
    (by simp [initTwoQueueState_def])
    (fun s hs ↦ (dom2PullbackKernel_eq_origKernel_of_pos hs).symm)
    (le_max_right K0 1) (reaches_q1_zero_origKernel hl1 hl2 hp1_lt hp2 K)
    ((by norm_num : (0 : ℝ≥0∞) < 1 / 2).trans hstay_orig)

/-! ### 3. Necessity outside the closure of $\mathcal{R}(\mathbf{p})$ -/

private lemma tendsto_shrink_pair (lam1 lam2 : ℝ) :
    Tendsto (fun n : ℕ ↦ ((1 - 1 / ((n : ℝ) + 2)) * lam1, (1 - 1 / ((n : ℝ) + 2)) * lam2))
      atTop (nhds (lam1, lam2)) := by
  have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (nhds 0) := by
    have hcomp : (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) =
        (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) ∘ fun n : ℕ ↦ n + 1 := by
      ext n; simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
    rw [hcomp]
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub h0
  simpa using (h1.mul_const lam1).prodMk_nhds (h1.mul_const lam2)

private lemma shrink_factor_mem_Ioo (n : ℕ) : (1 : ℝ) - 1 / ((n : ℝ) + 2) ∈ Set.Ioo 0 1 := by
  have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
  exact ⟨by rw [sub_pos, div_lt_one (by linarith)]; linarith, sub_lt_self 1 (by positivity)⟩

/-- **Necessity of Lemma 3.3:** whenever `λ₁, λ₂ ∈ (0, 1)`, `0 < p₁, p₂ ≤ 1`, and
`(λ₁, λ₂) ∉ closure (priorityStabilityRegion p1 p2)`, `initTwoQueueState` is transient for
`origKernel`. -/
theorem isTransient_initTwoQueueState_of_not_mem_closure_priorityStabilityRegion
    {lam1 lam2 p1 p2 : unitInterval}
    (hl1 : (lam1 : ℝ) ∈ Set.Ioo 0 1) (hl2 : (lam2 : ℝ) ∈ Set.Ioo 0 1)
    (hp1 : 0 < (p1 : ℝ)) (hp2 : 0 < (p2 : ℝ))
    (hnot : ((lam1 : ℝ), (lam2 : ℝ)) ∉ closure (priorityStabilityRegion p1 p2)) :
    (origKernel lam1 lam2 p1 p2).IsTransient initTwoQueueState := by
  by_cases h1 : (lam1 : ℝ) ≤ (p1 : ℝ) / (1 + (p1 : ℝ) * (p2 : ℝ))
  · have h2 : (p2 : ℝ) * (1 - (lam1 : ℝ) - (lam1 : ℝ) * (p2 : ℝ)) < (lam2 : ℝ) := by
      by_contra hle; push Not at hle
      refine hnot (mem_closure_of_tendsto (tendsto_shrink_pair (lam1 : ℝ) (lam2 : ℝ))
        (Filter.Eventually.of_forall fun n ↦ ?_))
      obtain ⟨ha0, ha1⟩ := shrink_factor_mem_Ioo n
      set α : ℝ := 1 - 1 / ((n : ℝ) + 2)
      rw [mem_priorityStabilityRegion_iff]
      refine ⟨⟨mul_pos ha0 hl1.1, by nlinarith [hl1.1, hl1.2]⟩,
        ⟨mul_pos ha0 hl2.1, by nlinarith [hl2.1, hl2.2]⟩, Or.inl ⟨?_, ?_⟩⟩
      · have : α * (lam1 : ℝ) < 1 * (lam1 : ℝ) := mul_lt_mul_of_pos_right ha1 hl1.1; linarith
      · have hmon : (p2 : ℝ) * (1 - (lam1 : ℝ) - (lam1 : ℝ) * (p2 : ℝ)) ≤
            (p2 : ℝ) * (1 - α * (lam1 : ℝ) - (α * (lam1 : ℝ)) * (p2 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ hp2.le
          have h1 : α * (lam1 : ℝ) ≤ (lam1 : ℝ) := by nlinarith [hl1.1, ha1]
          have h2 : (α * (lam1 : ℝ)) * (p2 : ℝ) ≤ (lam1 : ℝ) * (p2 : ℝ) :=
            mul_le_mul_of_nonneg_right h1 hp2.le
          linarith
        have hlt : α * (lam2 : ℝ) < (lam2 : ℝ) := by nlinarith [hl2.1, ha1]
        linarith
    exact isTransient_initTwoQueueState_of_dom1_q2_supercritical hl1 hl2 hp1 hp2 h1 h2
  · push Not at h1
    by_cases h2 : (p2 : ℝ) * (1 - (p1 : ℝ)) / (1 + (p1 : ℝ) * (p2 : ℝ)) < (lam2 : ℝ)
    · exact isTransient_initTwoQueueState_of_dom3_supercritical hl1 hl2 hp1 hp2 h1 h2
    · push Not at h2
      have hp1_lt : (p1 : ℝ) < 1 := by
        by_contra hge
        have hp1_eq : (p1 : ℝ) = 1 := le_antisymm p1.2.2 (not_lt.mp hge)
        rw [hp1_eq] at h2; simp at h2; linarith [hl2.1]
      have hp1_sub : 0 < 1 - (p1 : ℝ) := sub_pos.mpr hp1_lt
      have h1' : (p1 : ℝ) * (1 - (p1 : ℝ) - (lam2 : ℝ) * (p1 : ℝ)) /
          (1 - (p1 : ℝ)) < (lam1 : ℝ) := by
        by_contra hle; push Not at hle
        refine hnot (mem_closure_of_tendsto (tendsto_shrink_pair (lam1 : ℝ) (lam2 : ℝ))
          (Filter.Eventually.of_forall fun n ↦ ?_))
        obtain ⟨ha0, ha1⟩ := shrink_factor_mem_Ioo n
        set α : ℝ := 1 - 1 / ((n : ℝ) + 2)
        rw [mem_priorityStabilityRegion_iff]
        refine ⟨⟨mul_pos ha0 hl1.1, by nlinarith [hl1.1, hl1.2]⟩,
          ⟨mul_pos ha0 hl2.1, by nlinarith [hl2.1, hl2.2]⟩, Or.inr ⟨?_, ?_⟩⟩
        · have : α * (lam2 : ℝ) < 1 * (lam2 : ℝ) := mul_lt_mul_of_pos_right ha1 hl2.1; linarith
        · have hmon : (p1 : ℝ) * (1 - (p1 : ℝ) - (lam2 : ℝ) * (p1 : ℝ)) / (1 - (p1 : ℝ)) ≤
              (p1 : ℝ) * (1 - (p1 : ℝ) - (α * (lam2 : ℝ)) * (p1 : ℝ)) / (1 - (p1 : ℝ)) := by
            refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hp1.le) hp1_sub.le
            have h1 : α * (lam2 : ℝ) ≤ (lam2 : ℝ) := by nlinarith [hl2.1, ha1]
            have h2 : (α * (lam2 : ℝ)) * (p1 : ℝ) ≤ (lam2 : ℝ) * (p1 : ℝ) :=
              mul_le_mul_of_nonneg_right h1 hp1.le
            linarith
          have hlt : α * (lam1 : ℝ) < (lam1 : ℝ) := by nlinarith [hl1.1, ha1]
          linarith
      exact isTransient_initTwoQueueState_of_dom2_q1_supercritical hl1 hl2 hp1 hp1_lt hp2 h2 h1'

/-! ### 4. Boundary transience when `p₁ = 0` or `p₂ = 0` -/

private lemma origKernel_step_pos {lam1 lam2 p1 p2 : unitInterval}
    {s : TwoQueueState} {a : SlotInnovation} (ha : 0 < slotWeight lam1 lam2 p1 p2 a) :
    (origKernel lam1 lam2 p1 p2).Reaches s (origSlotStep s a) := by
  refine Kernel.reaches_of_pos ?_
  rw [origKernel_apply_singleton, origTransition_def, innovationTransition_apply,
    ENNReal.ofReal_pos]
  refine lt_of_lt_of_le (by simp [ha]) (single_le_sum (fun b _ ↦ ?_) (mem_univ a))
  exact Set.indicator_nonneg (fun _ _ ↦ (slotWeight_unitInterval_hyps lam1 lam2 p1 p2).1 b) _

private lemma not_reaches_of_slotStep_invariant {lam1 lam2 p1 p2 : unitInterval}
    {B : Set TwoQueueState}
    (hinv : ∀ s ∈ B, ∀ a : SlotInnovation, 0 < slotWeight lam1 lam2 p1 p2 a →
      origSlotStep s a ∈ B)
    {u t : TwoQueueState} (hu : u ∈ B) (ht : t ∉ B) :
    ¬ (origKernel lam1 lam2 p1 p2).Reaches u t := by
  intro hreach
  obtain ⟨n, hn⟩ := (Kernel.reaches_def u t).mp hreach
  suffices ∀ m : ℕ, ∀ x y : TwoQueueState, x ∈ B →
      0 < ((origKernel lam1 lam2 p1 p2) ^ m) x {y} → y ∈ B from
    ht (this n u t hu hn)
  intro m; induction m with
  | zero =>
    intro x y hx hy
    rw [pow_zero, Kernel.one_def, Kernel.id_apply,
      Measure.dirac_apply' _ (measurableSet_singleton y)] at hy
    by_cases hxy : y = x
    · rwa [hxy]
    · simp [hxy] at hy
  | succ m ih =>
    intro x y hx hy
    have hcomp : ((origKernel lam1 lam2 p1 p2) ^ (m + 1)) x {y} =
        ((origKernel lam1 lam2 p1 p2 ^ m) ∘ₖ origKernel lam1 lam2 p1 p2) x {y} := rfl
    rw [hcomp, Kernel.comp_apply,
      Measure.bind_apply (measurableSet_singleton y)
        (origKernel lam1 lam2 p1 p2 ^ m).aemeasurable,
      lintegral_countable'] at hy
    by_contra hbad
    have hzero : ∀ v : TwoQueueState,
        ((origKernel lam1 lam2 p1 p2 ^ m) v) {y} * (origKernel lam1 lam2 p1 p2) x {v} = 0 := by
      intro v
      by_cases hxv : 0 < (origKernel lam1 lam2 p1 p2) x {v}
      · rw [origKernel_apply_singleton, origTransition_def, ENNReal.ofReal_pos] at hxv
        obtain ⟨a, ha_pos, rfl⟩ := exists_eq_of_innovationTransition_pos hxv
          (slotWeight_unitInterval_hyps lam1 lam2 p1 p2).1
        have hvB : origSlotStep x a ∈ B := hinv x hx a ha_pos
        have hvy0 : ((origKernel lam1 lam2 p1 p2 ^ m) (origSlotStep x a)) {y} = 0 := by
          by_contra hne
          exact hbad (ih (origSlotStep x a) y hvB (pos_iff_ne_zero.mpr hne))
        simp [hvy0]
      · simp [nonpos_iff_eq_zero.mp (not_lt.mp hxv)]
    simp_rw [hzero] at hy; simp at hy

/-- **Boundary transience when `p₁ = 0` or `p₂ = 0`:** whenever `λ₁, λ₂ ∈ (0, 1)` and at least one
access probability vanishes (`p₁ = 0` or `p₂ = 0`), `initTwoQueueState` is transient for
`origKernel`. -/
theorem isTransient_initTwoQueueState_of_p1_zero_or_p2_zero
    {lam1 lam2 p1 p2 : unitInterval}
    (hl1 : (lam1 : ℝ) ∈ Set.Ioo 0 1) (hl2 : (lam2 : ℝ) ∈ Set.Ioo 0 1)
    (hp : (p1 : ℝ) = 0 ∨ (p2 : ℝ) = 0) :
    (origKernel lam1 lam2 p1 p2).IsTransient initTwoQueueState := by
  rw [Kernel.isTransient_iff]
  intro hrec
  rcases hp with hp1 | hp2
  · let B₁ : Set TwoQueueState := {s | 1 ≤ s.q1 ∧ s.phase = .firstTx}
    have hinv : ∀ s ∈ B₁, ∀ a : SlotInnovation, 0 < slotWeight lam1 lam2 p1 p2 a →
        origSlotStep s a ∈ B₁ := by
      rintro ⟨q1, q2, ph⟩ ⟨hq1, hph⟩ ⟨a1, a2, t1, t2⟩ ha
      dsimp only at hq1 hph
      subst hph
      have ht1 : t1 = false := by
        cases t1 with
        | false => rfl
        | true =>
          simp only [slotWeight_def, bernoulliWeight_true, hp1, mul_zero, zero_mul] at ha
          exact absurd ha (lt_irrefl 0)
      subst ht1
      cases htx2 : decide (0 < q2 + if a2 then 1 else 0) && t2 <;>
        simp only [B₁, Set.mem_ofPred_eq, origSlotStep_def, Bool.and_false, htx2] <;>
        exact ⟨Nat.le_trans hq1 (Nat.le_add_right _ _), trivial⟩
    have hreach : (origKernel lam1 lam2 p1 p2).Reaches initTwoQueueState ⟨1, 0, .firstTx⟩ := by
      have ht2 : ∃ t2 : Bool, 0 < bernoulliWeight (p2 : ℝ) t2 := by
        by_cases hlt : (p2 : ℝ) < 1
        · exact ⟨false, by simpa using sub_pos.mpr hlt⟩
        · have hp2_eq : (p2 : ℝ) = 1 := le_antisymm p2.2.2 (not_lt.mp hlt)
          exact ⟨true, by simp [hp2_eq]⟩
      obtain ⟨t2, ht2_pos⟩ := ht2
      have hw : 0 < slotWeight lam1 lam2 p1 p2 (true, false, false, t2) := by
        rw [slotWeight_def]
        simp only [bernoulliWeight_true, bernoulliWeight_false, hp1, sub_zero, mul_one]
        exact mul_pos (mul_pos hl1.1 (sub_pos.mpr hl2.2)) ht2_pos
      have hstep := origKernel_step_pos (s := initTwoQueueState) hw
      simpa [initTwoQueueState_def, origSlotStep_def] using hstep
    exact not_reaches_of_slotStep_invariant hinv
      (u := ⟨1, 0, .firstTx⟩) (t := initTwoQueueState) ⟨le_rfl, rfl⟩
      (by simp [B₁, initTwoQueueState_def]) (hrec.reaches_of_reaches hreach)
  · let B₂ : Set TwoQueueState := {s | 1 ≤ s.q2}
    have hinv : ∀ s ∈ B₂, ∀ a : SlotInnovation, 0 < slotWeight lam1 lam2 p1 p2 a →
        origSlotStep s a ∈ B₂ := by
      rintro ⟨q1, q2, ph⟩ hq2 ⟨a1, a2, t1, t2⟩ ha
      dsimp only [B₂, Set.mem_ofPred_eq] at hq2 ⊢
      have ht2 : t2 = false := by
        cases t2 with
        | false => rfl
        | true =>
          simp only [slotWeight_def, bernoulliWeight_true, hp2, mul_zero] at ha
          exact absurd ha (lt_irrefl 0)
      subst ht2
      cases ph with
      | retransmit =>
        simp only [origSlotStep_def]
        exact Nat.le_trans hq2 (Nat.le_add_right _ _)
      | firstTx =>
        cases htx1 : decide (0 < q1 + if a1 then 1 else 0) && t1 <;>
          simp only [origSlotStep_def, Bool.and_false, htx1] <;>
          exact Nat.le_trans hq2 (Nat.le_add_right _ _)
    have hreach : (origKernel lam1 lam2 p1 p2).Reaches initTwoQueueState ⟨0, 1, .firstTx⟩ := by
      have ht1 : ∃ t1 : Bool, 0 < bernoulliWeight (p1 : ℝ) t1 := by
        by_cases hlt : (p1 : ℝ) < 1
        · exact ⟨false, by simpa using sub_pos.mpr hlt⟩
        · have hp1_eq : (p1 : ℝ) = 1 := le_antisymm p1.2.2 (not_lt.mp hlt)
          exact ⟨true, by simp [hp1_eq]⟩
      obtain ⟨t1, ht1_pos⟩ := ht1
      have hw : 0 < slotWeight lam1 lam2 p1 p2 (false, true, t1, false) := by
        rw [slotWeight_def]
        simp only [bernoulliWeight_true, bernoulliWeight_false, hp2, sub_zero, mul_one]
        exact mul_pos (mul_pos (sub_pos.mpr hl1.2) hl2.1) ht1_pos
      have hstep := origKernel_step_pos (s := initTwoQueueState) hw
      simpa [initTwoQueueState_def, origSlotStep_def] using hstep
    exact not_reaches_of_slotStep_invariant hinv
      (u := ⟨0, 1, .firstTx⟩) (t := initTwoQueueState) (by simp [B₂])
      (by simp [B₂, initTwoQueueState_def]) (hrec.reaches_of_reaches hreach)

/-! ### 5. Combined stability-region characterization (Lemma 3.3, `paper.tex:201-231`) -/

/-- **Fixed-vector stability region characterization:** for `0 < p₁, p₂ ≤ 1` and arrival rates
`(λ₁, λ₂) ∈ (0, 1)²`:
1. The restriction of `origKernel` to `origCommunicatingClass` is irreducible.
2. The restriction of `origKernel` to `origCommunicatingClass` is aperiodic.
3. If `(λ₁, λ₂) ∈ priorityStabilityRegion p1 p2`, every state in `origCommunicatingClass` is
   positive recurrent for `origKernel`.
4. If `(λ₁, λ₂) ∉ closure (priorityStabilityRegion p1 p2)`, every state in `origCommunicatingClass`
   is transient for `origKernel`. -/
theorem lemma3_priorityStabilityRegion
    {lam1 lam2 p1 p2 : unitInterval}
    (hl1 : (lam1 : ℝ) ∈ Set.Ioo 0 1) (hl2 : (lam2 : ℝ) ∈ Set.Ioo 0 1)
    (hp1 : 0 < (p1 : ℝ)) (hp2 : 0 < (p2 : ℝ)) :
    Kernel.IsIrreducible Measure.count
      ((origKernel lam1 lam2 p1 p2).subtype
        ((origKernel lam1 lam2 p1 p2).measurableSet_communicatingClass initTwoQueueState)) ∧
    ((origKernel lam1 lam2 p1 p2).subtype
      ((origKernel lam1 lam2 p1 p2).measurableSet_communicatingClass
        initTwoQueueState)).IsAperiodic ∧
    (((lam1 : ℝ), (lam2 : ℝ)) ∈ priorityStabilityRegion p1 p2 →
      ∀ s ∈ origCommunicatingClass lam1 lam2 p1 p2,
        (origKernel lam1 lam2 p1 p2).IsPositiveRecurrent s) ∧
    (((lam1 : ℝ), (lam2 : ℝ)) ∉ closure (priorityStabilityRegion p1 p2) →
      ∀ s ∈ origCommunicatingClass lam1 lam2 p1 p2,
        (origKernel lam1 lam2 p1 p2).IsTransient s) :=
  ⟨isIrreducible_origKernel_communicatingClass lam1 lam2 p1 p2,
   isAperiodic_origKernel_communicatingClass hl1 hl2 hp1 hp2,
   fun hmem ↦ isPositiveRecurrent_origKernel_of_mem_priorityStabilityRegion
     hl1 hl2 hp1 hp2 hmem,
   fun hnot s hs ↦
     ((Kernel.mem_communicatingClass_iff initTwoQueueState s).mp hs).isTransient_iff.mp
       (isTransient_initTwoQueueState_of_not_mem_closure_priorityStabilityRegion
         hl1 hl2 hp1 hp2 hnot)⟩

/-! ### 6. Unconditional non-degenerate witnesses -/

/-- Unconditional non-degenerate witness for the positive-recurrent regime at interior parameters
`(p₁, p₂, λ₁, λ₂) = (1/2, 1/2, 1/8, 1/8)`: `origKernel` restricted to `origCommunicatingClass` is
irreducible and aperiodic, and every state in `origCommunicatingClass` (including both
`initTwoQueueState` and the non-initial state `⟨1, 1, .firstTx⟩`) is positive recurrent. -/
theorem exists_nontrivial_lemma3_positiveRecurrent :
    ∃ p1 p2 lam1 lam2 : unitInterval,
      (p1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (p2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (lam1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (lam2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      ((lam1 : ℝ), (lam2 : ℝ)) ∈ priorityStabilityRegion p1 p2 ∧
      Kernel.IsIrreducible Measure.count
        ((origKernel lam1 lam2 p1 p2).subtype
          ((origKernel lam1 lam2 p1 p2).measurableSet_communicatingClass initTwoQueueState)) ∧
      ((origKernel lam1 lam2 p1 p2).subtype
        ((origKernel lam1 lam2 p1 p2).measurableSet_communicatingClass
          initTwoQueueState)).IsAperiodic ∧
      (∀ s ∈ origCommunicatingClass lam1 lam2 p1 p2,
        (origKernel lam1 lam2 p1 p2).IsPositiveRecurrent s) ∧
      ∃ s : TwoQueueState, s ≠ initTwoQueueState ∧
        s ∈ origCommunicatingClass lam1 lam2 p1 p2 ∧
        (origKernel lam1 lam2 p1 p2).IsPositiveRecurrent s := by
  let p1 : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let p2 : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let lam1 : unitInterval := ⟨1 / 8, by norm_num, by norm_num⟩
  let lam2 : unitInterval := ⟨1 / 8, by norm_num, by norm_num⟩
  have hp1 : (p1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [p1], by norm_num [p1]⟩
  have hp2 : (p2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [p2], by norm_num [p2]⟩
  have hl1 : (lam1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [lam1], by norm_num [lam1]⟩
  have hl2 : (lam2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [lam2], by norm_num [lam2]⟩
  have hmem : ((lam1 : ℝ), (lam2 : ℝ)) ∈ priorityStabilityRegion p1 p2 := by
    rw [mem_priorityStabilityRegion_iff]
    refine ⟨hl1, hl2, Or.inl ?_⟩
    rw [dom1StableParams_iff]
    constructor <;> norm_num [p1, p2, lam1, lam2]
  obtain ⟨hirr, haper, hpos, _⟩ := lemma3_priorityStabilityRegion hl1 hl2 hp1.1 hp2.1
  have hpos' := hpos hmem
  have hs_mem : (⟨1, 1, .firstTx⟩ : TwoQueueState) ∈ origCommunicatingClass lam1 lam2 p1 p2 := by
    rw [Kernel.mem_communicatingClass_iff, Kernel.communicates_def]
    exact ⟨reaches_diag_origKernel hl1 hl2 hp1.1 hp2.1 1,
      reaches_initTwoQueueState_origKernel hl1 hl2 hp1.1 hp2.1 ⟨1, 1, .firstTx⟩⟩
  exact ⟨p1, p2, lam1, lam2, hp1, hp2, hl1, hl2, hmem, hirr, haper, hpos',
    ⟨1, 1, .firstTx⟩, by decide, hs_mem, hpos' ⟨1, 1, .firstTx⟩ hs_mem⟩

/-- Unconditional non-degenerate witness for the transient regime at interior parameters
`(p₁, p₂, λ₁, λ₂) = (1/2, 1/2, 3/4, 3/4)`: `(λ₁, λ₂)` lies outside
`closure (priorityStabilityRegion p1 p2)`, `origKernel` restricted to `origCommunicatingClass` is
irreducible and aperiodic, and every state in `origCommunicatingClass` (including both
`initTwoQueueState` and the non-initial state `⟨1, 1, .firstTx⟩`) is transient. -/
theorem exists_nontrivial_lemma3_transient :
    ∃ p1 p2 lam1 lam2 : unitInterval,
      (p1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (p2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (lam1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (lam2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      ((lam1 : ℝ), (lam2 : ℝ)) ∉ closure (priorityStabilityRegion p1 p2) ∧
      Kernel.IsIrreducible Measure.count
        ((origKernel lam1 lam2 p1 p2).subtype
          ((origKernel lam1 lam2 p1 p2).measurableSet_communicatingClass initTwoQueueState)) ∧
      ((origKernel lam1 lam2 p1 p2).subtype
        ((origKernel lam1 lam2 p1 p2).measurableSet_communicatingClass
          initTwoQueueState)).IsAperiodic ∧
      (∀ s ∈ origCommunicatingClass lam1 lam2 p1 p2,
        (origKernel lam1 lam2 p1 p2).IsTransient s) ∧
      ∃ s : TwoQueueState, s ≠ initTwoQueueState ∧
        s ∈ origCommunicatingClass lam1 lam2 p1 p2 ∧
        (origKernel lam1 lam2 p1 p2).IsTransient s := by
  let p1 : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let p2 : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let lam1 : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  let lam2 : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  have hp1 : (p1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [p1], by norm_num [p1]⟩
  have hp2 : (p2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [p2], by norm_num [p2]⟩
  have hl1 : (lam1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [lam1], by norm_num [lam1]⟩
  have hl2 : (lam2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [lam2], by norm_num [lam2]⟩
  have hnot : ((lam1 : ℝ), (lam2 : ℝ)) ∉ closure (priorityStabilityRegion p1 p2) := by
    intro hcl
    have hopen : IsOpen (Set.Ioi (1 / 2 : ℝ) ×ˢ Set.Ioi (1 / 2 : ℝ)) :=
      isOpen_Ioi.prod isOpen_Ioi
    have hmemU : ((lam1 : ℝ), (lam2 : ℝ)) ∈ Set.Ioi (1 / 2 : ℝ) ×ˢ Set.Ioi (1 / 2 : ℝ) :=
      ⟨by norm_num [lam1], by norm_num [lam2]⟩
    obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hreg⟩ := mem_closure_iff.mp hcl _ hopen hmemU
    obtain ⟨_, _, h1 | h2⟩ := mem_priorityStabilityRegion_iff.mp hreg
    · rw [dom1StableParams_iff] at h1
      have hlt : x < 1 / 2 := h1.1.trans (by norm_num [p1, p2])
      linarith [Set.mem_Ioi.mp hx]
    · rw [dom2StableParams_iff] at h2
      have hlt : y < 1 / 2 := h2.1.trans (by norm_num [p1, p2])
      linarith [Set.mem_Ioi.mp hy]
  obtain ⟨hirr, haper, _, htrans⟩ := lemma3_priorityStabilityRegion hl1 hl2 hp1.1 hp2.1
  have htrans' := htrans hnot
  have hs_mem : (⟨1, 1, .firstTx⟩ : TwoQueueState) ∈ origCommunicatingClass lam1 lam2 p1 p2 := by
    rw [Kernel.mem_communicatingClass_iff, Kernel.communicates_def]
    exact ⟨reaches_diag_origKernel hl1 hl2 hp1.1 hp2.1 1,
      reaches_initTwoQueueState_origKernel hl1 hl2 hp1.1 hp2.1 ⟨1, 1, .firstTx⟩⟩
  exact ⟨p1, p2, lam1, lam2, hp1, hp2, hl1, hl2, hnot, hirr, haper, htrans',
    ⟨1, 1, .firstTx⟩, by decide, hs_mem, htrans' ⟨1, 1, .firstTx⟩ hs_mem⟩

end Papers.arxiv_1401_1513
