module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Tephnadze, "A note on the strong
   convergence of two-dimensional Walsh-Fourier series", arXiv:1410.7634 (v1),
   https://arxiv.org/abs/1410.7634v1. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1410_7634.AtomWeights

/-!
# Uniform Strong-Convergence Bound for 2D Walsh-Hardy 1-Atoms

Proves the uniform atomic strong-convergence estimate `exists_const_forall_isPAtom2D` for
two-dimensional dyadic `1`-atoms on `WalshGroup × WalshGroup`, separating into the constant atom
`a ≡ 1`, the level-`0` localized atom case, and the four-region convolution/Bessel analysis for
localized atoms at scales `N ≥ 1`.

## Main declarations

- `exists_const_forall_isPAtom2D`: uniform bound
  `∑' n, ‖S_{n+1, n+1} a‖_1 / ((n + 1) * (log (n + 2))^2) ≤ C_atom` across all 2D `1`-atoms `a`.

## Source correspondence

Atomic strong-convergence estimate supporting Theorem G (Eq. (6)) in
`main.tex` (L223--228, `arXiv:1410.7634v1`).
-/

public section

open Filter MeasureTheory Set Topology PaperLib
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_1410_7634

private lemma atom_localized_zero_sum_le {a : WalshGroup × WalshGroup → ℂ}
    (ha_int : Integrable a walshHaar2) {p₀ : WalshGroup × WalshGroup}
    {I : Set (WalshGroup × WalshGroup)}
    (hI_lb : walshHaar2 (Vilenkin.squareCylinder walshBase 0 p₀) /
      (walshBase 0 * walshBase 0 : ℝ≥0∞) ≤ walshHaar2 I)
    (ha_norm : eLpNorm a ∞ walshHaar2 ≤ (walshHaar2 I) ^ (-(1 / 1 : ℝ))) :
    Summable (fun n : ℕ ↦ (∫ p, ‖partialSum2D (n + 1) (n + 1) a p‖ ∂walshHaar2) /
      logWeight (n + 1)) ∧
      (∑' n : ℕ, (∫ p, ‖partialSum2D (n + 1) (n + 1) a p‖ ∂walshHaar2) /
        logWeight (n + 1)) ≤ 4 * ∑' n : ℕ, invTerm n := by
  have hI_ge : (4 : ℝ≥0∞)⁻¹ ≤ walshHaar2 I := by
    have hsq : walshHaar2 (Vilenkin.squareCylinder walshBase 0 p₀) = 1 := by
      rw [walshHaar2_def, Vilenkin.haarProd_squareCylinder, walshBase_radix]; simp
    have hb0 : (walshBase 0 : ℝ≥0∞) = 2 := rfl
    rw [hsq, hb0] at hI_lb
    simpa [show (2 : ℝ≥0∞) * 2 = 4 by norm_num, ENNReal.div_eq_inv_mul] using hI_lb
  have ha_ess : eLpNorm a ∞ walshHaar2 ≤ 4 := by
    refine ha_norm.trans ?_
    rw [div_one, ENNReal.rpow_neg_one]
    exact (ENNReal.inv_le_inv.2 hI_ge).trans_eq (inv_inv 4)
  have ha_ae : ∀ᵐ p ∂walshHaar2, ‖a p‖ ≤ 4 :=
    (ae_le_eLpNormEssSup (f := a) (μ := walshHaar2)).mono fun p hp ↦ by
      rw [← ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 4), ofReal_norm,
        show ENNReal.ofReal 4 = (4 : ℝ≥0∞) by norm_num]
      exact hp.trans (eLpNormEssSup_le_eLpNorm_top.trans ha_ess)
  have ha_memLp : MemLp a 2 walshHaar2 := MemLp.of_bound ha_int.aestronglyMeasurable 4 ha_ae
  have ha_sq : ∫ p, ‖a p‖ ^ 2 ∂walshHaar2 ≤ 16 :=
    (integral_mono_ae (by simpa only [Real.norm_eq_abs, sq_abs] using ha_memLp.norm.integrable_sq)
      (integrable_const (16 : ℝ)) (ha_ae.mono fun p hp ↦ by
        have : 0 ≤ ‖a p‖ := norm_nonneg _; nlinarith)).trans_eq (by simp)
  have hps_le : ∀ n : ℕ, ∫ p, ‖partialSum2D (n + 1) (n + 1) a p‖ ∂walshHaar2 ≤ 4 := fun n ↦ by
    have h1 := setIntegral_norm_le_sqrt_measure_mul_sqrt_integral_sq MeasurableSet.univ
      (memLp_partialSum2D (n + 1) (n + 1) a)
    rw [Measure.restrict_univ, show walshHaar2.real Set.univ = 1 by simp [Measure.real_def],
      Real.sqrt_one, one_mul] at h1
    exact h1.trans ((Real.sqrt_le_sqrt ((integral_norm_partialSum2D_sq_le (n + 1) (n + 1)
      ha_memLp).trans ha_sq)).trans_eq (by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]))
  have hbound : ∀ n : ℕ,
      (∫ p, ‖partialSum2D (n + 1) (n + 1) a p‖ ∂walshHaar2) / logWeight (n + 1) ≤
        4 * invTerm n := fun n ↦ by
    rw [invTerm_def, mul_one_div]
    exact div_le_div_of_nonneg_right (hps_le n) (logWeight_pos (Nat.succ_pos n)).le
  have hsum : Summable (fun n : ℕ ↦
      (∫ p, ‖partialSum2D (n + 1) (n + 1) a p‖ ∂walshHaar2) / logWeight (n + 1)) :=
    (summable_inv_mul_log_sq.mul_left 4).of_nonneg_of_le
      (fun n ↦ div_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)
        (logWeight_pos (Nat.succ_pos n)).le) hbound
  exact ⟨hsum, (hsum.tsum_le_tsum hbound (summable_inv_mul_log_sq.mul_left 4)).trans_eq
    tsum_mul_left⟩

private lemma partialSum2D_of_zeroCylinder_notMem_left {N q r : ℕ} (hr : r < 2 ^ N)
    {B : ℝ} {b : WalshGroup × WalshGroup → ℂ} (hb_meas : Measurable b)
    (hb_bdd : ∀ p, ‖b p‖ ≤ B)
    (hb_supp : ∀ p ∉ dyadicOriginInterval N ×ˢ dyadicOriginInterval N, b p = 0)
    (g : WalshGroup → ℂ)
    (hg_eq : ∀ t, g t = ∫ s, b (s, t) * star (walsh (q * 2 ^ N) s) ∂walshHaar)
    {x : WalshGroup} (hx : x ∉ dyadicOriginInterval N) (y : WalshGroup) :
    partialSum2D (q * 2 ^ N + r) (q * 2 ^ N + r) b (x, y) =
      walsh (q * 2 ^ N) x * walshDirichlet r x *
        Vilenkin.partialSum walshBase walshBase_ge_two (q * 2 ^ N + r) g y := by
  let m := q * 2 ^ N + r
  have hb_int : Integrable b walshHaar2 :=
    Integrable.of_bound hb_meas.aestronglyMeasurable B (Eventually.of_forall hb_bdd)
  have hg_int : Integrable g walshHaar := by
    rw [show g = fun t ↦ ∫ s, b (s, t) * star (walsh (q * 2 ^ N) s) ∂walshHaar from funext hg_eq]
    exact (fiberProj_memLp hb_meas hb_bdd (q * 2 ^ N)).integrable one_le_two
  have hsub : ∀ z : WalshGroup, Measurable fun s ↦ z - s := fun z ↦ by
    simpa [sub_eq_add_neg, Function.comp_def] using (measurable_const_add z).comp measurable_neg
  have hD : ∀ z : WalshGroup, Measurable fun s ↦ Vilenkin.dirichletKernel walshBase m (z - s) :=
    fun z ↦ by
      rw [funext (Vilenkin.dirichletKernel_def walshBase m)]
      exact Finset.measurable_sum _ fun k _ ↦
        (Vilenkin.measurable_vilenkinFun walshBase k).comp (hsub z)
  have hDm : ∀ z, ‖Vilenkin.dirichletKernel walshBase m z‖ ≤ (m : ℝ) := fun z ↦ by
    rw [Vilenkin.dirichletKernel_def]
    exact (norm_sum_le _ _).trans (by simp [Vilenkin.norm_vilenkinFun])
  have hprod_int : Integrable (fun p : WalshGroup × WalshGroup ↦
      b p * (Vilenkin.dirichletKernel walshBase m (x - p.1) *
        Vilenkin.dirichletKernel walshBase m (y - p.2))) (walshHaar.prod walshHaar) :=
    Integrable.of_bound
      (hb_meas.mul (((hD x).comp measurable_fst).mul
        ((hD y).comp measurable_snd))).aestronglyMeasurable
      ((max B 0) * ((m : ℝ) * (m : ℝ))) (Eventually.of_forall fun p ↦ by
        rw [norm_mul, norm_mul]
        exact mul_le_mul ((hb_bdd p).trans (le_max_left B 0))
          (mul_le_mul (hDm _) (hDm _) (norm_nonneg _) (Nat.cast_nonneg _))
          (by positivity) (le_max_right B 0))
  rw [partialSum2D_def, Vilenkin.partialSum2D_eq_integral_dirichletKernel walshBase_ge_two m m
    (by rw [← walshHaar2_def]; exact hb_int) (x, y),
    ← walshHaar2_def, walshHaar2_eq_prod, integral_prod_symm _ hprod_int]
  have hinner : ∀ t : WalshGroup,
      (∫ s, b (s, t) * (Vilenkin.dirichletKernel walshBase m (x - s) *
        Vilenkin.dirichletKernel walshBase m (y - t)) ∂walshHaar) =
        (walsh (q * 2 ^ N) x * walshDirichlet r x) *
          (g t * Vilenkin.dirichletKernel walshBase m (y - t)) := fun t ↦ by
    have hpt : (fun s ↦ b (s, t) * (Vilenkin.dirichletKernel walshBase m (x - s) *
          Vilenkin.dirichletKernel walshBase m (y - t))) = fun s ↦
        (walsh (q * 2 ^ N) x * walshDirichlet r x *
          Vilenkin.dirichletKernel walshBase m (y - t)) *
          (b (s, t) * star (walsh (q * 2 ^ N) s)) := by
      ext s
      by_cases hs : s ∈ dyadicOriginInterval N ∧ t ∈ dyadicOriginInterval N
      · have hdir := Vilenkin.dirichletKernel_sub_of_mem_zeroCylinder_of_notMem walshBase_ge_two q
          (by rwa [walshBase_radix]) (by rwa [← dyadicOriginInterval_def])
          (by rw [← dyadicOriginInterval_def]; exact hs.1)
        rw [walshBase_radix] at hdir; dsimp only [m]
        rw [hdir, walsh_def, walsh_def, walshDirichlet_def]; ring
      · simp [hb_supp (s, t) fun hmem ↦ hs ⟨hmem.1, hmem.2⟩]
    rw [hpt, integral_const_mul, hg_eq t]; ring
  simp_rw [hinner, integral_const_mul]; congr 1
  rw [walshHaar_def, ← Vilenkin.partialSum_eq_integral_dirichletKernel walshBase_ge_two m
    (by rw [← walshHaar_def]; exact hg_int) y]

private lemma sum_R2_bound {N Q : ℕ} (hN : 1 ≤ N) {B : ℝ}
    {b : WalshGroup × WalshGroup → ℂ} (hb_meas : Measurable b) (hb_bdd : ∀ p, ‖b p‖ ≤ B)
    (hb_supp : ∀ p ∉ dyadicOriginInterval N ×ˢ dyadicOriginInterval N, b p = 0)
    (hb_sq : ∫ p, ‖b p‖ ^ 2 ∂walshHaar2 ≤ 16 * (2 ^ N : ℝ) ^ 2) :
    ∑ q ∈ Finset.Ico 1 Q, ∑ r ∈ Finset.range (2 ^ N),
        (∫ p in (dyadicOriginInterval N)ᶜ ×ˢ dyadicOriginInterval N,
          ‖partialSum2D (q * 2 ^ N + r) (q * 2 ^ N + r) b p‖ ∂walshHaar2) /
          logWeight (q * 2 ^ N + r) ≤
      (8 / Real.log 2 ^ 2) * Real.sqrt (∑' q : ℕ, 1 / (q : ℝ) ^ 2) := by
  let Z := dyadicOriginInterval N
  have hZ : MeasurableSet Z := measurableSet_dyadicOriginInterval N
  let g : ℕ → WalshGroup → ℂ := fun q t ↦ ∫ s, b (s, t) * star (walsh (q * 2 ^ N) s) ∂walshHaar
  let a : ℕ → ℝ := fun q ↦ Real.sqrt ((2 ^ N : ℝ)⁻¹ * ∫ t, ‖g q t‖ ^ 2 ∂walshHaar)
  have hbes_fib : ∑ q ∈ Finset.Ico 1 Q, ∫ t, ‖g q t‖ ^ 2 ∂walshHaar ≤
      (2 ^ N : ℝ)⁻¹ * ∫ p, ‖b p‖ ^ 2 ∂walshHaar2 := by
    have hpt : ∀ t, ∑ q ∈ Finset.Ico 1 Q, ‖g q t‖ ^ 2 ≤
        (2 ^ N : ℝ)⁻¹ * ∫ x, ‖b (x, t)‖ ^ 2 ∂walshHaar := fun t ↦ by
      let bt : WalshGroup → ℂ := fun x ↦ b (x, t)
      have hbt_memLp : MemLp bt 2 (Vilenkin.haarMeasure walshBase walshBase_ge_two) :=
        MemLp.of_bound (hb_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
          (max B 0) (Eventually.of_forall fun x ↦ (hb_bdd (x, t)).trans (le_max_left B 0))
      have hbt_supp : ∀ x ∉ Vilenkin.zeroCylinder walshBase N, bt x = 0 := fun x hx ↦
        hb_supp (x, t) fun hmem ↦ hx (by rw [← dyadicOriginInterval_def]; exact hmem.1)
      have hbes := Vilenkin.bessel_radix_zeroCylinder walshBase_ge_two N hbt_supp hbt_memLp
        (Finset.Ico 1 Q)
      rw [walshBase_radix, ← walshHaar_def] at hbes; push_cast at hbes
      have heq : ∀ q, ‖g q t‖ ^ 2 = ‖∫ x in Vilenkin.zeroCylinder walshBase N,
          bt x * star (Vilenkin.vilenkinFun walshBase (q * 2 ^ N) x) ∂walshHaar‖ ^ 2 :=
        fun q ↦ by
          congr 2; dsimp only [g]
          rw [← integral_indicator (Vilenkin.measurableSet_zeroCylinder walshBase N)]
          exact integral_congr_ae (Eventually.of_forall fun x ↦ by
            by_cases hx : x ∈ Vilenkin.zeroCylinder walshBase N
            · simp [hx, walsh_def, bt]
            · simp [hx, hbt_supp x hx, bt])
      simp_rw [heq]; exact hbes
    have hg_sq : ∀ q, Integrable (fun t ↦ ‖g q t‖ ^ 2) walshHaar := fun q ↦ by
      simpa only [Real.norm_eq_abs, sq_abs] using
        (fiberProj_memLp hb_meas hb_bdd (q * 2 ^ N)).norm.integrable_sq
    have hb_sq_int : Integrable (fun p ↦ ‖b p‖ ^ 2) (walshHaar.prod walshHaar) :=
      Integrable.of_bound (hb_meas.norm.pow_const 2).aestronglyMeasurable ((max B 0) ^ 2)
        (Eventually.of_forall fun p ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) ((hb_bdd p).trans (le_max_left B 0)) 2)
    calc ∑ q ∈ Finset.Ico 1 Q, ∫ t, ‖g q t‖ ^ 2 ∂walshHaar
        = ∫ t, ∑ q ∈ Finset.Ico 1 Q, ‖g q t‖ ^ 2 ∂walshHaar :=
          (integral_finsetSum _ fun q _ ↦ hg_sq q).symm
      _ ≤ ∫ t, (2 ^ N : ℝ)⁻¹ * ∫ x, ‖b (x, t)‖ ^ 2 ∂walshHaar ∂walshHaar :=
          integral_mono (integrable_finsetSum _ fun q _ ↦ hg_sq q)
            (hb_sq_int.integral_prod_right.const_mul _) hpt
      _ = (2 ^ N : ℝ)⁻¹ * ∫ p, ‖b p‖ ^ 2 ∂walshHaar2 := by
          rw [integral_const_mul, walshHaar2_eq_prod, integral_prod_symm _ hb_sq_int]
  have ha_sq : ∑ q ∈ Finset.Ico 1 Q, a q ^ 2 ≤ 16 := by
    have hsq_eq : ∀ q, a q ^ 2 = (2 ^ N : ℝ)⁻¹ * ∫ t, ‖g q t‖ ^ 2 ∂walshHaar := fun q ↦
      Real.sq_sqrt (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _))
    simp_rw [hsq_eq, ← Finset.mul_sum]
    calc (2 ^ N : ℝ)⁻¹ * ∑ q ∈ Finset.Ico 1 Q, ∫ t, ‖g q t‖ ^ 2 ∂walshHaar
        ≤ (2 ^ N : ℝ)⁻¹ * ((2 ^ N : ℝ)⁻¹ * ∫ p, ‖b p‖ ^ 2 ∂walshHaar2) :=
          mul_le_mul_of_nonneg_left hbes_fib (by positivity)
      _ ≤ (2 ^ N : ℝ)⁻¹ * ((2 ^ N : ℝ)⁻¹ * (16 * (2 ^ N : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hb_sq (by positivity)) (by positivity)
      _ = 16 := by
          have : (2 : ℝ) ^ N ≠ 0 := by positivity
          field_simp
  have hu_le : ∀ q ∈ Finset.Ico 1 Q, ∀ r ∈ Finset.range (2 ^ N),
      (∫ p in Zᶜ ×ˢ Z, ‖partialSum2D (q * 2 ^ N + r) (q * 2 ^ N + r) b p‖ ∂walshHaar2) ≤
        ((N + 1 : ℕ) : ℝ) ^ 1 * a q := fun q _ r hr ↦ by
    have hr' := Finset.mem_range.1 hr
    let m := q * 2 ^ N + r
    have hcongr : ∫ p in Zᶜ ×ˢ Z, ‖partialSum2D m m b p‖ ∂walshHaar2 =
        ∫ p in Zᶜ ×ˢ Z, ‖walshDirichlet r p.1‖ *
          ‖Vilenkin.partialSum walshBase walshBase_ge_two m (g q) p.2‖ ∂walshHaar2 :=
      setIntegral_congr_fun (hZ.compl.prod hZ) fun p hp ↦ by
        rw [partialSum2D_of_zeroCylinder_notMem_left hr' hb_meas hb_bdd hb_supp (g q)
          (fun _ ↦ rfl) hp.1 p.2, norm_mul, norm_mul, norm_walsh, one_mul]
    rw [hcongr, walshHaar2_eq_prod, MeasureTheory.setIntegral_prod_mul
      (fun x ↦ ‖walshDirichlet r x‖)
      (fun y ↦ ‖Vilenkin.partialSum walshBase walshBase_ge_two m (g q) y‖) Zᶜ Z, pow_one]
    have hS_le : ∫ y in Z,
        ‖Vilenkin.partialSum walshBase walshBase_ge_two m (g q) y‖ ∂walshHaar ≤ a q := by
      have hcs := setIntegral_norm_le_sqrt_measure_mul_sqrt_integral_sq hZ
        (memLp_partialSum1D m (g q))
      rw [walshHaar_real_dyadicOriginInterval N, ← Real.sqrt_mul (by positivity)] at hcs
      refine hcs.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (by positivity)))
      rw [walshHaar_def]
      exact Vilenkin.integral_norm_partialSum_sq_le walshBase_ge_two m
        (by rw [← walshHaar_def]; exact fiberProj_memLp hb_meas hb_bdd (q * 2 ^ N))
    exact mul_le_mul (integral_Zcompl_norm_walshDirichlet_le Z hr') hS_le
      (setIntegral_nonneg hZ fun _ _ ↦ norm_nonneg _) (by positivity)
  dsimp only [Z] at hu_le
  have hcs := sum_block_cs_bound hN (by norm_num : 1 ≤ 2)
    (u := fun m ↦ ∫ p in (dyadicOriginInterval N)ᶜ ×ˢ dyadicOriginInterval N,
      ‖partialSum2D m m b p‖ ∂walshHaar2)
    (fun _ ↦ Real.sqrt_nonneg _) ha_sq hu_le
  rwa [pow_one, show 4 * (2 : ℝ) / Real.log 2 ^ 2 = 8 / Real.log 2 ^ 2 by ring] at hcs

private lemma partialSum2D_of_zeroCylinder_notMem_both {N q r : ℕ} (hr : r < 2 ^ N)
    {B : ℝ} {b : WalshGroup × WalshGroup → ℂ} (hb_meas : Measurable b)
    (hb_bdd : ∀ p, ‖b p‖ ≤ B)
    (hb_supp : ∀ p ∉ dyadicOriginInterval N ×ˢ dyadicOriginInterval N, b p = 0)
    {x y : WalshGroup} (hx : x ∉ dyadicOriginInterval N) (hy : y ∉ dyadicOriginInterval N) :
    partialSum2D (q * 2 ^ N + r) (q * 2 ^ N + r) b (x, y) =
      walsh (q * 2 ^ N) x * walsh (q * 2 ^ N) y * walshDirichlet r x * walshDirichlet r y *
        walshCoeff2D b (q * 2 ^ N) (q * 2 ^ N) := by
  let m := q * 2 ^ N + r
  have hb_int : Integrable b walshHaar2 :=
    Integrable.of_bound hb_meas.aestronglyMeasurable (max B 0)
      (Eventually.of_forall fun p ↦ (hb_bdd p).trans (le_max_left B 0))
  rw [partialSum2D_def, Vilenkin.partialSum2D_eq_integral_dirichletKernel walshBase_ge_two m m
    (by rw [← walshHaar2_def]; exact hb_int) (x, y), ← walshHaar2_def]
  have hpt : (fun p : WalshGroup × WalshGroup ↦
      b p * (Vilenkin.dirichletKernel walshBase m (x - p.1) *
        Vilenkin.dirichletKernel walshBase m (y - p.2))) = fun p ↦
      (walsh (q * 2 ^ N) x * walsh (q * 2 ^ N) y * walshDirichlet r x * walshDirichlet r y) *
        (b p * (star (Vilenkin.vilenkinFun walshBase (q * 2 ^ N) p.1) *
          star (Vilenkin.vilenkinFun walshBase (q * 2 ^ N) p.2))) := by
    ext p
    by_cases hp : p ∈ dyadicOriginInterval N ×ˢ dyadicOriginInterval N
    · have hd1 := Vilenkin.dirichletKernel_sub_of_mem_zeroCylinder_of_notMem walshBase_ge_two q
        (x := x) (s := p.1) (by rwa [walshBase_radix]) (by rwa [← dyadicOriginInterval_def])
        (by rw [← dyadicOriginInterval_def]; exact hp.1)
      have hd2 := Vilenkin.dirichletKernel_sub_of_mem_zeroCylinder_of_notMem walshBase_ge_two q
        (x := y) (s := p.2) (by rwa [walshBase_radix]) (by rwa [← dyadicOriginInterval_def])
        (by rw [← dyadicOriginInterval_def]; exact hp.2)
      rw [walshBase_radix] at hd1 hd2; dsimp only [m]
      rw [hd1, hd2, walsh_def, walsh_def, walshDirichlet_def, walshDirichlet_def]; ring
    · simp [hb_supp p hp]
  rw [hpt, integral_const_mul, walshCoeff2D_def, Vilenkin.fourierCoeff2D_def, walshHaar2_def]

private lemma sum_R4_bound {N Q : ℕ} (hN : 1 ≤ N) {B : ℝ}
    {b : WalshGroup × WalshGroup → ℂ} (hb_meas : Measurable b) (hb_bdd : ∀ p, ‖b p‖ ≤ B)
    (hb_supp : ∀ p ∉ dyadicOriginInterval N ×ˢ dyadicOriginInterval N, b p = 0)
    (hb_sq : ∫ p, ‖b p‖ ^ 2 ∂walshHaar2 ≤ 16 * (2 ^ N : ℝ) ^ 2) :
    ∑ q ∈ Finset.Ico 1 Q, ∑ r ∈ Finset.range (2 ^ N),
        (∫ p in (dyadicOriginInterval N)ᶜ ×ˢ (dyadicOriginInterval N)ᶜ,
          ‖partialSum2D (q * 2 ^ N + r) (q * 2 ^ N + r) b p‖ ∂walshHaar2) /
          logWeight (q * 2 ^ N + r) ≤
      (16 / Real.log 2 ^ 2) * Real.sqrt (∑' q : ℕ, 1 / (q : ℝ) ^ 2) := by
  let Z := dyadicOriginInterval N
  have hZ : MeasurableSet Z := measurableSet_dyadicOriginInterval N
  let d : ℕ → ℝ := fun q ↦ ‖walshCoeff2D b (q * 2 ^ N) (q * 2 ^ N)‖
  have hb_memLp : MemLp b 2 (Vilenkin.haarProd walshBase walshBase_ge_two) :=
    MemLp.of_bound hb_meas.aestronglyMeasurable (max B 0)
      (Eventually.of_forall fun p ↦ (hb_bdd p).trans (le_max_left B 0))
  have hd_sq : ∑ q ∈ Finset.Ico 1 Q, d q ^ 2 ≤ 16 := by
    have hbes := Vilenkin.bessel_diag_radix_squareCylinder walshBase_ge_two (fun p hp ↦
      hb_supp p fun hmem ↦
        hp (by rwa [Vilenkin.squareCylinder_zero_eq, ← dyadicOriginInterval_def]))
      hb_memLp (Finset.Ico 1 Q)
    rw [walshBase_radix] at hbes; push_cast at hbes
    calc ∑ q ∈ Finset.Ico 1 Q, d q ^ 2
        ≤ (2 ^ N : ℝ)⁻¹ ^ 2 * ∫ p, ‖b p‖ ^ 2 ∂walshHaar2 := by
          simpa only [d, walshCoeff2D_def, walshHaar2_def] using hbes
      _ ≤ (2 ^ N : ℝ)⁻¹ ^ 2 * (16 * (2 ^ N : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hb_sq (by positivity)
      _ = 16 := by
          have : (2 : ℝ) ^ N ≠ 0 := by positivity
          field_simp
  have hpt_le : ∀ q ∈ Finset.Ico 1 Q, ∀ r ∈ Finset.range (2 ^ N),
      (∫ p in Zᶜ ×ˢ Zᶜ, ‖partialSum2D (q * 2 ^ N + r) (q * 2 ^ N + r) b p‖ ∂walshHaar2) ≤
        ((N + 1 : ℕ) : ℝ) ^ 2 * d q := fun q _ r hr ↦ by
    have hr' := Finset.mem_range.1 hr
    have hcongr : ∫ p in Zᶜ ×ˢ Zᶜ,
        ‖partialSum2D (q * 2 ^ N + r) (q * 2 ^ N + r) b p‖ ∂walshHaar2 =
        ∫ p in Zᶜ ×ˢ Zᶜ, ‖walshDirichlet r p.1‖ * ‖walshDirichlet r p.2‖ * d q ∂walshHaar2 :=
      setIntegral_congr_fun (hZ.compl.prod hZ.compl) fun p hp ↦ by
        rw [partialSum2D_of_zeroCylinder_notMem_both hr' hb_meas hb_bdd hb_supp hp.1 hp.2]
        simp only [d, norm_mul, norm_walsh, mul_one, one_mul]
    rw [hcongr, integral_mul_const, walshHaar2_eq_prod, MeasureTheory.setIntegral_prod_mul
      (fun x ↦ ‖walshDirichlet r x‖) (fun y ↦ ‖walshDirichlet r y‖) Zᶜ Zᶜ, sq]
    have hD_le := integral_Zcompl_norm_walshDirichlet_le Z hr'
    exact mul_le_mul_of_nonneg_right (mul_le_mul hD_le hD_le
      (setIntegral_nonneg hZ.compl fun _ _ ↦ norm_nonneg _) (by positivity)) (norm_nonneg _)
  simpa [show (4 * (2 : ℝ) ^ 2 / Real.log 2 ^ 2) = 16 / Real.log 2 ^ 2 by norm_num] using
    sum_block_cs_bound hN (le_rfl : 2 ≤ 2)
      (u := fun m ↦ ∫ p in Zᶜ ×ˢ Zᶜ, ‖partialSum2D m m b p‖ ∂walshHaar2)
      (fun _ ↦ norm_nonneg _) hd_sq hpt_le

private noncomputable def atomBoundConst : ℝ :=
  4 * ∑' n : ℕ, invTerm n + (32 / Real.log 2 ^ 2) * Real.sqrt (∑' q : ℕ, 1 / (q : ℝ) ^ 2)

private lemma atomBoundConst_pos : 0 < atomBoundConst := by
  have h1 : 0 < ∑' n : ℕ, invTerm n :=
    lt_of_lt_of_le
      (by rw [invTerm_def 0]; exact div_pos zero_lt_one (logWeight_pos (Nat.succ_pos 0)))
      (summable_inv_mul_log_sq.le_tsum 0 fun k _ ↦ invTerm_nonneg k)
  have h2 : 0 ≤ (32 / Real.log 2 ^ 2) * Real.sqrt (∑' q : ℕ, 1 / (q : ℝ) ^ 2) := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity
  dsimp only [atomBoundConst]; linarith

private lemma atom_localized_pos_sum_le {a : WalshGroup × WalshGroup → ℂ}
    (ha_int : Integrable a walshHaar2) {N : ℕ} (hN : 1 ≤ N)
    {p₀ : WalshGroup × WalshGroup} {I : Set (WalshGroup × WalshGroup)}
    (hI_meas : MeasurableSet I) (hI_sub : I ⊆ Vilenkin.squareCylinder walshBase N p₀)
    (hI_lb : walshHaar2 (Vilenkin.squareCylinder walshBase N p₀) /
      (walshBase N * walshBase N : ℝ≥0∞) ≤ walshHaar2 I)
    (ha_supp : ∀ q ∉ I, a q = 0) (ha_set : ∫ q in I, a q ∂walshHaar2 = 0)
    (ha_norm : eLpNorm a ∞ walshHaar2 ≤ (walshHaar2 I) ^ (-(1 / 1 : ℝ))) :
    Summable (fun n : ℕ ↦ (∫ p, ‖partialSum2D (n + 1) (n + 1) a p‖ ∂walshHaar2) /
      logWeight (n + 1)) ∧
      (∑' n : ℕ, (∫ p, ‖partialSum2D (n + 1) (n + 1) a p‖ ∂walshHaar2) /
        logWeight (n + 1)) ≤ atomBoundConst := by
  classical
  let Z := dyadicOriginInterval N
  have hZ : MeasurableSet Z := measurableSet_dyadicOriginInterval N
  let B : ℝ := 4 * (2 ^ N : ℝ) ^ 2
  have ha_mean : ∫ q, a q ∂walshHaar2 = 0 := by
    rw [← Set.indicator_eq_self.2 (fun q hq ↦ by_contra fun hn ↦ hq (ha_supp q hn)),
      integral_indicator hI_meas, ha_set]
  have hzero_low : ∀ m ≤ 2 ^ N, ∫ p, ‖partialSum2D m m a p‖ ∂walshHaar2 = 0 := fun m hm ↦ by
    have hps0 : ∀ p, partialSum2D m m a p = 0 := fun p ↦ by
      rw [partialSum2D_eq_sum]
      refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ ?_
      rw [walshCoeff2D_def, Vilenkin.fourierCoeff2D_eq_zero_of_subset_squareCylinder
        walshBase_ge_two (fun q hq ↦ ha_supp q fun hqI ↦ hq (hI_sub hqI))
        (by rw [← walshHaar2_def]; exact ha_mean)
        (by rw [walshBase_radix]; exact (Finset.mem_range.1 hi).trans_le hm)
        (by rw [walshBase_radix]; exact (Finset.mem_range.1 hj).trans_le hm), zero_mul]
    simp [hps0]
  let a' : WalshGroup × WalshGroup → ℂ := fun q ↦ a (q + p₀)
  have hmp_add : MeasurePreserving (fun q : WalshGroup × WalshGroup ↦ q + p₀)
      walshHaar2 walshHaar2 := by
    rw [show (fun q : WalshGroup × WalshGroup ↦ q + p₀) = fun q ↦ p₀ + q from
      funext fun q ↦ add_comm q p₀, walshHaar2_def]
    exact MeasureTheory.measurePreserving_add_left
      (Vilenkin.haarProd walshBase walshBase_ge_two) p₀
  have ha'_int : Integrable a' walshHaar2 :=
    (hmp_add.integrable_comp_emb (MeasurableEquiv.addRight p₀).measurableEmbedding).2 ha_int
  have ha'_supp : ∀ q ∉ Z ×ˢ Z, a' q = 0 := fun q hq ↦ ha_supp (q + p₀) fun hI_mem ↦ by
    have hsq := Vilenkin.mem_squareCylinder_iff.1 (hI_sub hI_mem)
    exact hq ⟨by simpa [Z, dyadicOriginInterval_def, Vilenkin.mem_zeroCylinder_iff] using
        fun k hk ↦ Vilenkin.mem_cylinder_iff.1 hsq.1 k hk,
      by simpa [Z, dyadicOriginInterval_def, Vilenkin.mem_zeroCylinder_iff] using
        fun k hk ↦ Vilenkin.mem_cylinder_iff.1 hsq.2 k hk⟩
  have ha'_ess : eLpNorm a' ∞ walshHaar2 ≤ ENNReal.ofReal B := by
    change eLpNorm (a ∘ fun q : WalshGroup × WalshGroup ↦ q + p₀) ∞ walshHaar2 ≤ _
    rw [eLpNorm_comp_measurePreserving ha_int.aestronglyMeasurable hmp_add]
    refine ha_norm.trans ?_; rw [div_one, ENNReal.rpow_neg_one]
    have hsq_meas : walshHaar2 (Vilenkin.squareCylinder walshBase N p₀) =
        ((2 ^ N : ℝ≥0∞) ^ 2)⁻¹ := by
      rw [walshHaar2_def, Vilenkin.haarProd_squareCylinder, walshBase_radix]
      simp [ENNReal.inv_pow]
    rw [hsq_meas] at hI_lb
    have hbN : (walshBase N : ℝ≥0∞) = 2 := rfl
    have hinv_le : (4 * ((2 ^ N : ℝ≥0∞) ^ 2))⁻¹ ≤ walshHaar2 I := le_trans (by
      rw [ENNReal.div_eq_inv_mul, hbN, show (2 : ℝ≥0∞) * 2 = 4 by norm_num, mul_comm,
        ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inr (by norm_num)),
        mul_comm ((2 ^ N : ℝ≥0∞) ^ 2) 4]) hI_lb
    calc (walshHaar2 I)⁻¹ ≤ (4 * ((2 ^ N : ℝ≥0∞) ^ 2))⁻¹⁻¹ := ENNReal.inv_le_inv.2 hinv_le
      _ = 4 * ((2 ^ N : ℝ≥0∞) ^ 2) := inv_inv _
      _ = ENNReal.ofReal B := by
          dsimp only [B]
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by positivity)]
          norm_num
  let f₀ : WalshGroup × WalshGroup → ℂ := ha'_int.aestronglyMeasurable.mk a'
  have hf₀_meas : Measurable f₀ := ha'_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf₀_ae : f₀ =ᵐ[walshHaar2] a' := ha'_int.aestronglyMeasurable.ae_eq_mk.symm
  have ha'_ae_bdd : ∀ᵐ q ∂walshHaar2, ‖a' q‖ ≤ B :=
    (ae_le_eLpNormEssSup (f := a') (μ := walshHaar2)).mono fun q hq ↦ by
      rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ B), ofReal_norm]
      exact hq.trans (eLpNormEssSup_le_eLpNorm_top.trans ha'_ess)
  let b : WalshGroup × WalshGroup → ℂ := fun q ↦ if q ∈ Z ×ˢ Z ∧ ‖f₀ q‖ ≤ B then f₀ q else 0
  have hb_meas : Measurable b :=
    Measurable.ite ((hZ.prod hZ).inter (measurableSet_le hf₀_meas.norm measurable_const))
      hf₀_meas measurable_const
  have hb_bdd : ∀ q, ‖b q‖ ≤ B := fun q ↦ by
    dsimp only [b]; split_ifs with hq
    · exact hq.2
    · simp [show 0 ≤ B by positivity]
  have hb_supp : ∀ q ∉ Z ×ˢ Z, b q = 0 := fun q hq ↦ by
    dsimp only [b]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 hq
  have hb_ae : b =ᵐ[walshHaar2] a' := by
    filter_upwards [hf₀_ae, ha'_ae_bdd] with q hq1 hq2
    dsimp only [b]
    by_cases hmem : q ∈ Z ×ˢ Z
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨hmem, by rwa [hq1]⟩ hn), hq1]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hmem), ha'_supp q hmem]
  have hb_sq : ∫ p, ‖b p‖ ^ 2 ∂walshHaar2 ≤ 16 * (2 ^ N : ℝ) ^ 2 := by
    have hb_sq_int : Integrable (fun p ↦ ‖b p‖ ^ 2) walshHaar2 :=
      Integrable.of_bound (hb_meas.norm.pow_const 2).aestronglyMeasurable (B ^ 2)
        (Eventually.of_forall fun p ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hb_bdd p) 2)
    have hpt : ∀ p, ‖b p‖ ^ 2 ≤ (Z ×ˢ Z).indicator (fun _ ↦ B ^ 2) p := fun p ↦ by
      by_cases hp : p ∈ Z ×ˢ Z
      · rw [Set.indicator_of_mem hp]; exact pow_le_pow_left₀ (norm_nonneg _) (hb_bdd p) 2
      · rw [Set.indicator_of_notMem hp, hb_supp p hp, norm_zero, zero_pow (by norm_num)]
    calc ∫ p, ‖b p‖ ^ 2 ∂walshHaar2
        ≤ ∫ p, (Z ×ˢ Z).indicator (fun _ ↦ B ^ 2) p ∂walshHaar2 :=
          integral_mono hb_sq_int ((integrable_const (B ^ 2)).indicator (hZ.prod hZ)) hpt
      _ = walshHaar2.real (Z ×ˢ Z) * B ^ 2 := by
          rw [integral_indicator (hZ.prod hZ), setIntegral_const, smul_eq_mul]
      _ = 16 * (2 ^ N : ℝ) ^ 2 := by
          rw [walshHaar2_real_Z_sq N]; dsimp only [B]
          have : (2 : ℝ) ^ N ≠ 0 := by positivity
          field_simp; norm_num
  have hint_eq : ∀ m : ℕ,
      ∫ p, ‖partialSum2D m m a p‖ ∂walshHaar2 = ∫ p, ‖partialSum2D m m b p‖ ∂walshHaar2 :=
    fun m ↦ by
      simp_rw [walshHaar2_def, partialSum2D_def]
      rw [← Vilenkin.integral_norm_partialSum2D_translate walshBase walshBase_ge_two m m a p₀]
      exact integral_congr_ae (Eventually.of_forall fun p ↦ congrArg norm
        (Vilenkin.partialSum2D_congr_ae walshBase_ge_two m m
          (by rw [← walshHaar2_def]; exact hb_ae) p).symm)
  have hsum_bound : ∀ K : ℕ,
      ∑ n ∈ Finset.range K,
        (∫ p, ‖partialSum2D (n + 1) (n + 1) a p‖ ∂walshHaar2) / logWeight (n + 1) ≤
          atomBoundConst := fun K ↦ by
    let Q := K / 2 ^ N + 2
    have hK_le : K + 1 ≤ Q * 2 ^ N := by
      have := Nat.lt_div_mul_add (a := K) (b := 2 ^ N) (by positivity)
      have : 1 ≤ 2 ^ N := Nat.one_le_two_pow; dsimp only [Q]; nlinarith
    have h1_le : ∑ n ∈ Finset.range K,
        (∫ p, ‖partialSum2D (n + 1) (n + 1) a p‖ ∂walshHaar2) / logWeight (n + 1) ≤
          ∑ q ∈ Finset.Ico 1 Q, ∑ r ∈ Finset.range (2 ^ N),
            (∫ p, ‖partialSum2D (q * 2 ^ N + r) (q * 2 ^ N + r) b p‖ ∂walshHaar2) /
              logWeight (q * 2 ^ N + r) := by
      rw [sum_Ico_mul_eq (fun m ↦ (∫ p, ‖partialSum2D m m b p‖ ∂walshHaar2) / logWeight m)]
      calc ∑ n ∈ Finset.range K,
            (∫ p, ‖partialSum2D (n + 1) (n + 1) a p‖ ∂walshHaar2) / logWeight (n + 1)
          = ∑ m ∈ Finset.Ico 1 (K + 1),
              (∫ p, ‖partialSum2D m m a p‖ ∂walshHaar2) / logWeight m := by
            rw [Finset.sum_Ico_eq_sum_range]
            exact Finset.sum_congr rfl fun n _ ↦ by rw [add_comm]
        _ ≤ ∑ m ∈ Finset.Ico 1 (Q * 2 ^ N),
              (∫ p, ‖partialSum2D m m a p‖ ∂walshHaar2) / logWeight m :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hK_le) fun m hm _ ↦
              div_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)
                (logWeight_pos (Finset.mem_Ico.1 hm).1).le
        _ = ∑ m ∈ Finset.Ico (2 ^ N) (Q * 2 ^ N),
              (∫ p, ‖partialSum2D m m b p‖ ∂walshHaar2) / logWeight m := by
            rw [← Finset.sum_Ico_consecutive _ Nat.one_le_two_pow
              (Nat.le_mul_of_pos_left (2 ^ N) (by positivity)),
              Finset.sum_eq_zero fun m hm ↦ by
                rw [hzero_low m (Finset.mem_Ico.1 hm).2.le, zero_div],
              zero_add]
            exact Finset.sum_congr rfl fun m _ ↦ by rw [hint_eq m]
    let u1 : ℕ → ℝ := fun m ↦ (∫ p in Z ×ˢ Z, ‖partialSum2D m m b p‖ ∂walshHaar2) / logWeight m
    let u2 : ℕ → ℝ := fun m ↦ (∫ p in Zᶜ ×ˢ Z, ‖partialSum2D m m b p‖ ∂walshHaar2) / logWeight m
    let u3 : ℕ → ℝ := fun m ↦ (∫ p in Z ×ˢ Zᶜ, ‖partialSum2D m m b p‖ ∂walshHaar2) / logWeight m
    let u4 : ℕ → ℝ := fun m ↦ (∫ p in Zᶜ ×ˢ Zᶜ, ‖partialSum2D m m b p‖ ∂walshHaar2) / logWeight m
    have hsplit_m : ∀ m : ℕ,
        (∫ p, ‖partialSum2D m m b p‖ ∂walshHaar2) / logWeight m = u1 m + u2 m + u3 m + u4 m :=
      fun m ↦ by
        rw [integral_split_four Z hZ (integrable_partialSum2D m m b).norm]
        dsimp only [u1, u2, u3, u4]; ring
    simp_rw [hsplit_m, Finset.sum_add_distrib] at h1_le
    have hR1 : ∑ q ∈ Finset.Ico 1 Q, ∑ r ∈ Finset.range (2 ^ N), u1 (q * 2 ^ N + r) ≤
        4 * ∑' n : ℕ, invTerm n := by
      have hle_four : ∀ m : ℕ, ∫ p in Z ×ˢ Z, ‖partialSum2D m m b p‖ ∂walshHaar2 ≤ 4 := fun m ↦ by
        have hcs := setIntegral_norm_le_sqrt_measure_mul_sqrt_integral_sq (hZ.prod hZ)
          (memLp_partialSum2D m m b)
        have h2 := (integral_norm_partialSum2D_sq_le m m (MemLp.of_bound
          hb_meas.aestronglyMeasurable B (Eventually.of_forall hb_bdd))).trans hb_sq
        refine hcs.trans ?_
        rw [walshHaar2_real_Z_sq N, Real.sqrt_inv, Real.sqrt_sq (by positivity)]
        refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h2) (by positivity)).trans_eq ?_
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity),
          show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        have : (2 : ℝ) ^ N ≠ 0 := by positivity
        field_simp
      refine (Finset.sum_le_sum fun q hq ↦ Finset.sum_le_sum fun r _ ↦
        div_le_div_of_nonneg_right (hle_four _) (logWeight_pos (Nat.le_trans
          (Nat.mul_pos (Finset.mem_Ico.1 hq).1 (Nat.two_pow_pos N))
          (Nat.le_add_right _ _))).le).trans (sum_block_four_inv_logWeight_le hN Q)
    have hR2 : ∑ q ∈ Finset.Ico 1 Q, ∑ r ∈ Finset.range (2 ^ N), u2 (q * 2 ^ N + r) ≤
        (8 / Real.log 2 ^ 2) * Real.sqrt (∑' q : ℕ, 1 / (q : ℝ) ^ 2) :=
      sum_R2_bound hN hb_meas hb_bdd hb_supp hb_sq
    have hR3 : ∑ q ∈ Finset.Ico 1 Q, ∑ r ∈ Finset.range (2 ^ N), u3 (q * 2 ^ N + r) ≤
        (8 / Real.log 2 ^ 2) * Real.sqrt (∑' q : ℕ, 1 / (q : ℝ) ^ 2) := by
      let b_swap : WalshGroup × WalshGroup → ℂ := fun p ↦ b (p.2, p.1)
      have hbs_sq : ∫ p, ‖b_swap p‖ ^ 2 ∂walshHaar2 ≤ 16 * (2 ^ N : ℝ) ^ 2 := by
        rw [walshHaar2_eq_prod]
        have hmp : MeasurePreserving (MeasurableEquiv.prodComm :
            WalshGroup × WalshGroup ≃ᵐ WalshGroup × WalshGroup)
            (walshHaar.prod walshHaar) (walshHaar.prod walshHaar) :=
          Measure.measurePreserving_swap
        have heq := hmp.integral_comp' (g := fun p : WalshGroup × WalshGroup ↦ ‖b p‖ ^ 2)
        change ∫ p, ‖b_swap p‖ ^ 2 ∂walshHaar.prod walshHaar = _ at heq
        rw [heq, ← walshHaar2_eq_prod]; exact hb_sq
      simp_rw [show ∀ m, u3 m =
        (∫ p in Zᶜ ×ˢ Z, ‖partialSum2D m m b_swap p‖ ∂walshHaar2) / logWeight m from
        fun m ↦ by dsimp only [u3, b_swap]; rw [integral_norm_partialSum2D_swap hZ m b]]
      exact sum_R2_bound hN (hb_meas.comp measurable_swap) (fun p ↦ hb_bdd (p.2, p.1))
        (fun p hp ↦ hb_supp (p.2, p.1) fun hmem ↦ hp ⟨hmem.2, hmem.1⟩) hbs_sq
    have hR4 : ∑ q ∈ Finset.Ico 1 Q, ∑ r ∈ Finset.range (2 ^ N), u4 (q * 2 ^ N + r) ≤
        (16 / Real.log 2 ^ 2) * Real.sqrt (∑' q : ℕ, 1 / (q : ℝ) ^ 2) :=
      sum_R4_bound hN hb_meas hb_bdd hb_supp hb_sq
    have hR234 : (∑ q ∈ Finset.Ico 1 Q, ∑ r ∈ Finset.range (2 ^ N), u2 (q * 2 ^ N + r)) +
        (∑ q ∈ Finset.Ico 1 Q, ∑ r ∈ Finset.range (2 ^ N), u3 (q * 2 ^ N + r)) +
        (∑ q ∈ Finset.Ico 1 Q, ∑ r ∈ Finset.range (2 ^ N), u4 (q * 2 ^ N + r)) ≤
        (32 / Real.log 2 ^ 2) * Real.sqrt (∑' q : ℕ, 1 / (q : ℝ) ^ 2) :=
      (add_le_add (add_le_add hR2 hR3) hR4).trans_eq (by ring)
    dsimp only [atomBoundConst] at *; linarith [h1_le, hR1, hR234]
  have hnn : ∀ n : ℕ,
      0 ≤ (∫ p, ‖partialSum2D (n + 1) (n + 1) a p‖ ∂walshHaar2) / logWeight (n + 1) := fun n ↦
    div_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) (logWeight_pos (Nat.succ_pos n)).le
  exact ⟨summable_of_sum_range_le hnn hsum_bound, Real.tsum_le_of_sum_range_le hnn hsum_bound⟩

/-- Uniform strong-convergence bound across all 2D `1`-atoms on `WalshGroup × WalshGroup`. -/
theorem exists_const_forall_isPAtom2D :
    ∃ C_atom : ℝ, 0 < C_atom ∧
      ∀ a : WalshGroup × WalshGroup → ℂ,
        Vilenkin.IsPAtom2D walshBase walshBase_ge_two 1 a →
          Summable (fun n : ℕ ↦ (∫ p, ‖partialSum2D (n + 1) (n + 1) a p‖ ∂walshHaar2) /
            logWeight (n + 1)) ∧
          (∑' n : ℕ, (∫ p, ‖partialSum2D (n + 1) (n + 1) a p‖ ∂walshHaar2) /
            logWeight (n + 1)) ≤ C_atom := by
  refine ⟨atomBoundConst, atomBoundConst_pos, fun a ha ↦ ?_⟩
  have htail : 0 ≤ (32 / Real.log 2 ^ 2) * Real.sqrt (∑' q : ℕ, 1 / (q : ℝ) ^ 2) := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity
  rcases (Vilenkin.isPAtom2D_iff).1 ha with
    ⟨_, ha_int, ha1 | ⟨N, p₀, I, hI_meas, hI_sub, hI_lb, ha_supp, ha_set, ha_norm⟩⟩
  · have ha_eq : a = fun _ ↦ 1 := funext ha1
    have hterm : ∀ n : ℕ,
        (∫ p, ‖partialSum2D (n + 1) (n + 1) a p‖ ∂walshHaar2) / logWeight (n + 1) = invTerm n :=
      fun n ↦ by
        simp [show ∀ p, partialSum2D (n + 1) (n + 1) a p = 1 from fun p ↦ by
          rw [ha_eq]; exact partialSum2D_const_one (Nat.succ_pos n) (Nat.succ_pos n) p, invTerm_def]
    simp_rw [hterm]
    exact ⟨summable_inv_mul_log_sq, by
      have : 0 ≤ ∑' n : ℕ, invTerm n := tsum_nonneg invTerm_nonneg
      dsimp only [atomBoundConst]; linarith⟩
  · rw [← walshHaar2_def] at ha_int hI_lb ha_set ha_norm
    by_cases hN : N = 0
    · subst hN
      obtain ⟨hs, hle⟩ := atom_localized_zero_sum_le ha_int hI_lb ha_norm
      exact ⟨hs, hle.trans (by dsimp only [atomBoundConst]; linarith)⟩
    · exact atom_localized_pos_sum_le ha_int (Nat.pos_of_ne_zero hN) hI_meas hI_sub hI_lb
        ha_supp ha_set ha_norm

end Papers.arxiv_1410_7634
