module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Tephnadze, "A note on the
   Vilenkin-Fourier coefficients", arXiv:1410.7075 (v1), https://arxiv.org/abs/1410.7075, DOI:
   https://doi.org/10.1515/gmj-2013-0007. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Fourier.VilenkinSystem.AtomicDecomposition
public import Papers.arxiv_1410_7075.Sharpness

/-!
# Upper Bound for Vilenkin--Fourier Coefficients in $H_p(G_m)$

This module formalizes Tephnadze's upper bound theorem (Theorem 1(a)) from George Tephnadze,
*A note on the Vilenkin-Fourier coefficients* (`arXiv:1410.7075v1`): for every bounded Vilenkin
system $m$ (`[IsBoundedVilenkinSeq m]`), every $0 < p < 1$, and every martingale
$f \in H_p(G_m)$, there exists an explicit constant $c_p'(m) > 0$ depending only on $m$ and $p$
such that for all $n \ge 1$,
$$\|\widehat{f}(n)\| \le c_p'(m)\, n^{1/p - 1}\, \|f\|_{H_p(G_m)}.$$

Following Tephnadze's proof, we define the scaled partial-sum maximal operator
$$\widetilde{S_p^*}(f)(x) := \sup_{n \in \mathbb{N}}
  \frac{\|S_n f(x)\|}{(n + 1)^{1/p - 1}},$$
establish its Borel measurability, subadditivity, real scalar homogeneity, and levelwise $L^1$
lower semicontinuity, prove its $L^\infty(G_m) \to L^\infty(G_m)$ bound via the Dirichlet kernel
$L^1$ estimate and Bernoulli's inequality, prove the uniform off-support $L^p$ bound on zero-mean
simple $p$-atoms via the shell decomposition of $I_N(z)^c$, deduce
$\widetilde{S_p^*} : H_p(G_m) \to L^p(G_m)$ from Weisz's sublinear atomic interpolation theorem
(`PaperLib.VilenkinSystem.eLpNorm_le_of_sublinear_on_atoms_ennreal`), and conclude Theorem 1(a)
together with concrete instantiations on `PaperLib.VilenkinSystem.walshSeq` and
`PaperLib.VilenkinSystem.mixedVilenkinSeq` at $p = 1/2$.

## Main declarations

* `Papers.«arxiv-1410.7075».tildeVilenkinMaximal`,
  `Papers.«arxiv-1410.7075».measurable_tildeVilenkinMaximal`,
  `Papers.«arxiv-1410.7075».tildeVilenkinMaximal_add_le`,
  `Papers.«arxiv-1410.7075».tildeVilenkinMaximal_smul`,
  `Papers.«arxiv-1410.7075».tildeVilenkinMaximal_le_liminf`: Tephnadze's scaled partial-sum
  maximal operator $\widetilde{S_p^*}$ and its sublinearity and Fatou properties.
* `Papers.«arxiv-1410.7075».tildeVilenkinMaximalLinfConst`,
  `Papers.«arxiv-1410.7075».eLpNorm_tildeVilenkinMaximal_top_le`: $L^\infty(G_m) \to L^\infty(G_m)$
  boundedness of $\widetilde{S_p^*}$ for $0 < p < 1$.
* `Papers.«arxiv-1410.7075».norm_vilenkinPartialSum_atom_div_rpow_le`,
  `Papers.«arxiv-1410.7075».tildeVilenkinMaximalAtomConst`,
  `Papers.«arxiv-1410.7075».lintegral_tildeVilenkinMaximal_rpow_compl_le`: uniform off-support
  $L^p$ bound on zero-mean simple $p$-atoms.
* `Papers.«arxiv-1410.7075».tildeVilenkinMaximalOpConst`,
  `Papers.«arxiv-1410.7075».eLpNorm_tildeVilenkinMaximal_le`: boundedness of
  $\widetilde{S_p^*} : H_p(G_m) \to L^p(G_m)$ for $0 < p < 1$.
* `Papers.«arxiv-1410.7075».tephnadzeUpperSuccConst`,
  `Papers.«arxiv-1410.7075».tephnadzeUpperConst`,
  `Papers.«arxiv-1410.7075».norm_vilenkinMartingaleFourierCoeff_le_succ_rpow`,
  `Papers.«arxiv-1410.7075».norm_vilenkinMartingaleFourierCoeff_le_rpow`: Theorem 1(a) in both
  $(n + 1)^{1/p - 1}$ ($n \in \mathbb{N}$) and $n^{1/p - 1}$ ($n \ge 1$) forms.
* `Papers.«arxiv-1410.7075».norm_vilenkinMartingaleFourierCoeff_walshSeq_half_le`,
  `Papers.«arxiv-1410.7075».norm_vilenkinMartingaleFourierCoeff_mixedVilenkinSeq_half_le`,
  `Papers.«arxiv-1410.7075».exists_walshSeq_half_upperBound_witness`,
  `Papers.«arxiv-1410.7075».exists_mixedVilenkinSeq_half_upperBound_witness`: concrete
  non-vacuity instantiations on `PaperLib.VilenkinSystem.walshSeq` and
  `PaperLib.VilenkinSystem.mixedVilenkinSeq` at $p = 1/2$.

## Source correspondence

Reference: `main.tex` (`arXiv:1410.7075v1`, Theorem 1(a) and
compiled equations `(8)`, `(9)`, `(10)`, `(11)`).

* Definition of $\widetilde{S_p^*}$ — `Papers.«arxiv-1410.7075».tildeVilenkinMaximal`.
* Equations `(8)` and `(9)` —
  `Papers.«arxiv-1410.7075».norm_vilenkinDirichletKernel_sub_le`,
  `Papers.«arxiv-1410.7075».setIntegral_norm_vilenkinDirichletKernel_sub_le`.
* Equation `(10)` — `Papers.«arxiv-1410.7075».norm_vilenkinPartialSum_atom_div_rpow_le`,
  `Papers.«arxiv-1410.7075».lintegral_tildeVilenkinMaximal_rpow_compl_le`.
* Equation `(11)` — `Papers.«arxiv-1410.7075».ofReal_norm_vilenkinMartingaleFourierCoeff_div_le`,
  `Papers.«arxiv-1410.7075».norm_vilenkinMartingaleFourierCoeff_div_le`.
* Theorem 1(a) — `Papers.«arxiv-1410.7075».norm_vilenkinMartingaleFourierCoeff_le_succ_rpow`,
  `Papers.«arxiv-1410.7075».norm_vilenkinMartingaleFourierCoeff_le_rpow`.
-/

namespace Papers.arxiv_1410_7075

open scoped ENNReal Topology
open MeasureTheory PaperLib.VilenkinSystem

public section

/-! ### Scaled Partial-Sum Maximal Operator $\widetilde{S_p^*}$ -/

/-- Tephnadze's scaled Vilenkin partial-sum maximal operator
$\widetilde{S_p^*}(f)(x) := \sup_{n \in \mathbb{N}} \|S_n f(x)\| / (n + 1)^{1/p - 1}$, valued in
$\mathbb{R}_{\ge 0}^\infty$. -/
@[expose] noncomputable def tildeVilenkinMaximal (m : ℕ → ℕ) (p : ℝ) (f : VilenkinMartingale m)
    (x : VilenkinGroup m) : ℝ≥0∞ :=
  ⨆ n : ℕ, ENNReal.ofReal
    (‖vilenkinMartingalePartialSum m n f x‖ / ((n : ℝ) + 1) ^ (1 / p - 1))

/-- Definitional equation for `tildeVilenkinMaximal`. -/
theorem tildeVilenkinMaximal_def (m : ℕ → ℕ) (p : ℝ) (f : VilenkinMartingale m)
    (x : VilenkinGroup m) :
    tildeVilenkinMaximal m p f x =
      ⨆ n : ℕ, ENNReal.ofReal
        (‖vilenkinMartingalePartialSum m n f x‖ / ((n : ℝ) + 1) ^ (1 / p - 1)) := rfl

/-- Pointwise lower bound on `tildeVilenkinMaximal` by any single scaled partial sum. -/
theorem le_tildeVilenkinMaximal (m : ℕ → ℕ) (p : ℝ) (f : VilenkinMartingale m) (n : ℕ)
    (x : VilenkinGroup m) :
    ENNReal.ofReal (‖vilenkinMartingalePartialSum m n f x‖ / ((n : ℝ) + 1) ^ (1 / p - 1)) ≤
      tildeVilenkinMaximal m p f x :=
  le_iSup (fun k : ℕ ↦ ENNReal.ofReal
    (‖vilenkinMartingalePartialSum m k f x‖ / ((k : ℝ) + 1) ^ (1 / p - 1))) n

section MaximalProperties

variable {m : ℕ → ℕ}

/-- Evaluation of `tildeVilenkinMaximal` on the zero martingale. -/
@[simp] theorem tildeVilenkinMaximal_zero [IsVilenkinSeq m] (p : ℝ) (x : VilenkinGroup m) :
    tildeVilenkinMaximal m p 0 x = 0 := by
  simp [tildeVilenkinMaximal_def, vilenkinMartingalePartialSum_zero]

/-- Borel measurability of `tildeVilenkinMaximal m p f` on `VilenkinGroup m`. -/
@[fun_prop] theorem measurable_tildeVilenkinMaximal (m : ℕ → ℕ) (p : ℝ)
    (f : VilenkinMartingale m) : Measurable (tildeVilenkinMaximal m p f) := by
  rw [funext (tildeVilenkinMaximal_def m p f)]
  refine Measurable.iSup fun n ↦ ENNReal.measurable_ofReal.comp (Measurable.div_const ?_ _)
  refine Measurable.norm ?_
  rw [funext (vilenkinMartingalePartialSum_def m n f)]
  exact Finset.measurable_sum _ fun i _ ↦
    measurable_const.mul (measurable_vilenkinChar m i)

/-- `AEStronglyMeasurable` instance for `tildeVilenkinMaximal m p f`. -/
theorem aestronglyMeasurable_tildeVilenkinMaximal (m : ℕ → ℕ) (p : ℝ)
    (f : VilenkinMartingale m) :
    AEStronglyMeasurable (tildeVilenkinMaximal m p f) (vilenkinMeasure m) :=
  (measurable_tildeVilenkinMaximal m p f).aestronglyMeasurable

/-- Subadditivity of `tildeVilenkinMaximal` under martingale addition. -/
theorem tildeVilenkinMaximal_add_le [IsVilenkinSeq m] (p : ℝ) (f g : VilenkinMartingale m)
    (x : VilenkinGroup m) :
    tildeVilenkinMaximal m p (f + g) x ≤
      tildeVilenkinMaximal m p f x + tildeVilenkinMaximal m p g x := by
  rw [tildeVilenkinMaximal_def]
  refine iSup_le fun n ↦ ?_
  have hd_nonneg : 0 ≤ ((n : ℝ) + 1) ^ (1 / p - 1) := Real.rpow_nonneg (by positivity) _
  have hnorm : ‖vilenkinMartingalePartialSum m n (f + g) x‖ ≤
      ‖vilenkinMartingalePartialSum m n f x‖ + ‖vilenkinMartingalePartialSum m n g x‖ := by
    rw [vilenkinMartingalePartialSum_add]
    exact norm_add_le _ _
  have hdiv : ‖vilenkinMartingalePartialSum m n (f + g) x‖ / ((n : ℝ) + 1) ^ (1 / p - 1) ≤
      ‖vilenkinMartingalePartialSum m n f x‖ / ((n : ℝ) + 1) ^ (1 / p - 1) +
        ‖vilenkinMartingalePartialSum m n g x‖ / ((n : ℝ) + 1) ^ (1 / p - 1) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right hnorm hd_nonneg
  exact (ENNReal.ofReal_le_ofReal hdiv).trans
    ((ENNReal.ofReal_add (by positivity) (by positivity)).trans_le
      (add_le_add (le_tildeVilenkinMaximal m p f n x) (le_tildeVilenkinMaximal m p g n x)))

/-- Positive homogeneity of `tildeVilenkinMaximal` under real scalar multiplication. -/
theorem tildeVilenkinMaximal_smul [IsVilenkinSeq m] (p r : ℝ) (f : VilenkinMartingale m)
    (x : VilenkinGroup m) :
    tildeVilenkinMaximal m p (r • f) x = ENNReal.ofReal |r| * tildeVilenkinMaximal m p f x := by
  rw [tildeVilenkinMaximal_def, tildeVilenkinMaximal_def, ENNReal.mul_iSup]
  refine iSup_congr fun n ↦ ?_
  rw [vilenkinMartingalePartialSum_real_smul, norm_smul, Real.norm_eq_abs, mul_div_assoc,
    ENNReal.ofReal_mul (abs_nonneg r)]

/-- Levelwise $L^1$ convergence of Vilenkin martingales implies convergence of every
Vilenkin--Fourier coefficient. -/
theorem tendsto_vilenkinMartingaleFourierCoeff_of_tendsto_integral [IsVilenkinSeq m]
    (f : VilenkinMartingale m) (fK : ℕ → VilenkinMartingale m)
    (hL1 : ∀ n, Filter.Tendsto (fun K ↦ ∫ x, ‖fK K n x - f n x‖ ∂vilenkinMeasure m)
      Filter.atTop (𝓝 0)) (i : ℕ) :
    Filter.Tendsto (fun K ↦ vilenkinMartingaleFourierCoeff m (fK K) i)
      Filter.atTop (𝓝 (vilenkinMartingaleFourierCoeff m f i)) := by
  have hi : i < vilenkinModulus m i := lt_vilenkinModulus_self i
  rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun K ↦ ?_) (hL1 i)
  rw [vilenkinMartingaleFourierCoeff_eq_of_lt (fK K) hi,
    vilenkinMartingaleFourierCoeff_eq_of_lt f hi,
    ← vilenkinFourierCoeff_sub ((fK K).integrable i) (f.integrable i) i]
  exact norm_vilenkinFourierCoeff_le_integral_norm m (fK K i - f i) i

/-- Levelwise $L^1$ convergence of Vilenkin martingales implies pointwise convergence of every
partial sum $S_N f_K(x) \to S_N f(x)$. -/
theorem tendsto_vilenkinMartingalePartialSum_of_tendsto_integral [IsVilenkinSeq m]
    (f : VilenkinMartingale m) (fK : ℕ → VilenkinMartingale m)
    (hL1 : ∀ n, Filter.Tendsto (fun K ↦ ∫ x, ‖fK K n x - f n x‖ ∂vilenkinMeasure m)
      Filter.atTop (𝓝 0)) (N : ℕ) (x : VilenkinGroup m) :
    Filter.Tendsto (fun K ↦ vilenkinMartingalePartialSum m N (fK K) x)
      Filter.atTop (𝓝 (vilenkinMartingalePartialSum m N f x)) := by
  simp_rw [vilenkinMartingalePartialSum_def]
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    exact ih.add
      ((tendsto_vilenkinMartingaleFourierCoeff_of_tendsto_integral f fK hL1 N).mul_const _)

/-- Lower semicontinuity (Fatou property) of `tildeVilenkinMaximal` under levelwise $L^1$
convergence. -/
theorem tildeVilenkinMaximal_le_liminf [IsVilenkinSeq m] (p : ℝ)
    (f : VilenkinMartingale m) (fK : ℕ → VilenkinMartingale m)
    (hL1 : ∀ n, Filter.Tendsto (fun K ↦ ∫ x, ‖fK K n x - f n x‖ ∂vilenkinMeasure m)
      Filter.atTop (𝓝 0)) (x : VilenkinGroup m) :
    tildeVilenkinMaximal m p f x ≤
      Filter.liminf (fun K ↦ tildeVilenkinMaximal m p (fK K) x) Filter.atTop := by
  rw [tildeVilenkinMaximal_def]
  refine iSup_le fun N ↦ ?_
  have htend : Filter.Tendsto
      (fun K ↦ ENNReal.ofReal
        (‖vilenkinMartingalePartialSum m N (fK K) x‖ / ((N : ℝ) + 1) ^ (1 / p - 1)))
      Filter.atTop
      (𝓝 (ENNReal.ofReal
        (‖vilenkinMartingalePartialSum m N f x‖ / ((N : ℝ) + 1) ^ (1 / p - 1)))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (((tendsto_vilenkinMartingalePartialSum_of_tendsto_integral f fK hL1 N x).norm).div_const _)
  rw [← htend.liminf_eq]
  exact Filter.liminf_le_liminf
    (Filter.Eventually.of_forall fun K ↦ le_tildeVilenkinMaximal m p (fK K) N x)

end MaximalProperties

/-! ### $L^\infty(G_m) \to L^\infty(G_m)$ Boundedness of $\widetilde{S_p^*}$ ($0 < p < 1$) -/

/-- Explicit $L^\infty(G_m) \to L^\infty(G_m)$ operator constant for $\widetilde{S_p^*}$ when
$0 < p < 1$:
$A_\infty(m, p) := 1 + M + \frac{M}{2^{1/p - 1} - 1}$, where $M = \sup_k m_k$. -/
@[expose] noncomputable def tildeVilenkinMaximalLinfConst (m : ℕ → ℕ) (p : ℝ) : ℝ :=
  1 + (vilenkinSupBound m : ℝ) + (vilenkinSupBound m : ℝ) / ((2 : ℝ) ^ (1 / p - 1) - 1)

/-- Definitional equation for `tildeVilenkinMaximalLinfConst`. -/
theorem tildeVilenkinMaximalLinfConst_def (m : ℕ → ℕ) (p : ℝ) :
    tildeVilenkinMaximalLinfConst m p =
      1 + (vilenkinSupBound m : ℝ) + (vilenkinSupBound m : ℝ) / ((2 : ℝ) ^ (1 / p - 1) - 1) := rfl

/-- Positivity of `tildeVilenkinMaximalLinfConst m p` for $0 < p < 1$. -/
theorem tildeVilenkinMaximalLinfConst_pos {m : ℕ → ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < tildeVilenkinMaximalLinfConst m p := by
  have hexp_pos : 0 < 1 / p - 1 := sub_pos.2 (one_lt_one_div hp0 hp1)
  have hden_pos : 0 < (2 : ℝ) ^ (1 / p - 1) - 1 :=
    sub_pos.2 (Real.one_lt_rpow (by norm_num) hexp_pos)
  rw [tildeVilenkinMaximalLinfConst_def]
  have h1 : 0 ≤ (vilenkinSupBound m : ℝ) := Nat.cast_nonneg _
  have h2 : 0 ≤ (vilenkinSupBound m : ℝ) / ((2 : ℝ) ^ (1 / p - 1) - 1) :=
    div_nonneg h1 hden_pos.le
  linarith

private lemma dirichlet_order_ratio_le {m : ℕ → ℕ} [IsBoundedVilenkinSeq m] {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) {n : ℕ} (hn : 0 < n) :
    (1 + (vilenkinSupBound m : ℝ) * ((vilenkinOrder m n : ℝ) + 1)) /
      ((n : ℝ) + 1) ^ (1 / p - 1) ≤ tildeVilenkinMaximalLinfConst m p := by
  have hexp_pos : 0 < 1 / p - 1 := sub_pos.2 (one_lt_one_div hp0 hp1)
  set α : ℝ := 1 / p - 1
  set r : ℕ := vilenkinOrder m n
  set B : ℝ := (vilenkinSupBound m : ℝ)
  set q : ℝ := (2 : ℝ) ^ α
  have hq_gt_one : 1 < q := Real.one_lt_rpow (by norm_num) hexp_pos
  set d : ℝ := q - 1
  have hd_pos : 0 < d := sub_pos.2 hq_gt_one
  have h2r_le : (2 : ℝ) ^ r ≤ (n : ℝ) + 1 := by
    have hnat : 2 ^ r ≤ n + 1 :=
      ((two_pow_le_vilenkinModulus r).trans (vilenkinModulus_vilenkinOrder_le hn)).trans
        (Nat.le_succ n)
    exact_mod_cast hnat
  have hqr_le_rpow : q ^ r ≤ ((n : ℝ) + 1) ^ α := by
    calc
      q ^ r = ((2 : ℝ) ^ α) ^ (r : ℝ) := (Real.rpow_natCast _ r).symm
      _ = (2 : ℝ) ^ (α * (r : ℝ)) := (Real.rpow_mul (by norm_num) α (r : ℝ)).symm
      _ = (2 : ℝ) ^ ((r : ℝ) * α) := by rw [mul_comm]
      _ = ((2 : ℝ) ^ (r : ℝ)) ^ α := Real.rpow_mul (by norm_num) (r : ℝ) α
      _ = ((2 : ℝ) ^ r) ^ α := by rw [Real.rpow_natCast]
      _ ≤ ((n : ℝ) + 1) ^ α := Real.rpow_le_rpow (by positivity) h2r_le hexp_pos.le
  have hbern : 1 + d * (r : ℝ) ≤ q ^ r := by
    simpa [d, add_sub_cancel, mul_comm] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ d) r
  have hqr_ge_one : 1 ≤ q ^ r := one_le_pow₀ hq_gt_one.le
  have hqr_pos : 0 < q ^ r := lt_of_lt_of_le zero_lt_one hqr_ge_one
  have hr_div_le : (r : ℝ) / q ^ r ≤ 1 / d := by
    rw [div_le_div_iff₀ hqr_pos hd_pos, one_mul]
    linarith
  have hnum_nonneg : 0 ≤ 1 + B * ((r : ℝ) + 1) := by positivity
  calc
    (1 + B * ((r : ℝ) + 1)) / ((n : ℝ) + 1) ^ α
        ≤ (1 + B * ((r : ℝ) + 1)) / q ^ r :=
      div_le_div_of_nonneg_left hnum_nonneg hqr_pos hqr_le_rpow
    _ = (1 + B) / q ^ r + B * ((r : ℝ) / q ^ r) := by ring
    _ ≤ (1 + B) / 1 + B * (1 / d) :=
      add_le_add (div_le_div_of_nonneg_left (by positivity) zero_lt_one hqr_ge_one)
        (mul_le_mul_of_nonneg_left hr_div_le (by positivity))
    _ = tildeVilenkinMaximalLinfConst m p := by
      rw [div_one, tildeVilenkinMaximalLinfConst_def]
      dsimp only [B, d, q, α]
      ring

private lemma norm_vilenkinPartialSum_le_eLpNorm_top_mul {m : ℕ → ℕ} [IsVilenkinSeq m]
    {g : VilenkinGroup m → ℂ} (hg_meas : Measurable g)
    (hg_top : MemLp g ⊤ (vilenkinMeasure m)) (hg_int : Integrable g (vilenkinMeasure m))
    (n : ℕ) (x : VilenkinGroup m) :
    ‖vilenkinPartialSum m n g x‖ ≤
      (eLpNorm g ⊤ (vilenkinMeasure m)).toReal *
        ∫ t, ‖vilenkinDirichletKernel m n t‖ ∂vilenkinMeasure m := by
  rw [vilenkinPartialSum_eq_integral_sub_dirichletKernel hg_int n x]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hmp := vilenkinMeasure_measurePreserving_sub_left (m := m) x
  have hsub_meas : Measurable (fun t : VilenkinGroup m ↦ x - t) :=
    measurable_const.sub measurable_id
  have heq_top : eLpNorm (fun t ↦ g (x - t)) ⊤ (vilenkinMeasure m) =
      eLpNorm g ⊤ (vilenkinMeasure m) := by
    have h1 := eLpNorm_map_measure (μ := vilenkinMeasure m) (p := ⊤)
      hg_meas.aestronglyMeasurable hmp.measurable.aemeasurable
    rw [hmp.map_eq] at h1
    exact h1.symm
  have hae_bound : ∀ᵐ t ∂vilenkinMeasure m,
      ‖g (x - t) * vilenkinDirichletKernel m n t‖ ≤
        (eLpNorm g ⊤ (vilenkinMeasure m)).toReal * ‖vilenkinDirichletKernel m n t‖ := by
    have hcomp_meas : AEStronglyMeasurable (fun t ↦ g (x - t)) (vilenkinMeasure m) :=
      (hg_meas.comp hsub_meas).aestronglyMeasurable
    filter_upwards [eNorm_ae_le_eLpNormEssSup (fun t ↦ g (x - t)) (vilenkinMeasure m)] with t ht
    rw [← eLpNorm_exponent_top hcomp_meas, heq_top] at ht
    have hgt : ‖g (x - t)‖ ≤ (eLpNorm g ⊤ (vilenkinMeasure m)).toReal := by
      simpa using ENNReal.toReal_mono hg_top.eLpNorm_ne_top ht
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hgt (norm_nonneg _)
  have hint_lhs : Integrable (fun t ↦ ‖g (x - t) * vilenkinDirichletKernel m n t‖)
      (vilenkinMeasure m) := by
    refine Integrable.mono' ((integrable_vilenkinDirichletKernel n).norm.const_mul
      (eLpNorm g ⊤ (vilenkinMeasure m)).toReal) ?_ (hae_bound.mono fun t ht ↦ by simpa using ht)
    exact ((hg_meas.comp hsub_meas).mul (measurable_vilenkinDirichletKernel m n)).norm
      |>.aestronglyMeasurable
  have hint_rhs : Integrable
      (fun t ↦ (eLpNorm g ⊤ (vilenkinMeasure m)).toReal * ‖vilenkinDirichletKernel m n t‖)
      (vilenkinMeasure m) :=
    (integrable_vilenkinDirichletKernel n).norm.const_mul _
  exact (integral_mono_ae hint_lhs hint_rhs hae_bound).trans_eq (integral_const_mul _ _)

/-- Partial-sum $L^\infty$ bound in terms of `vilenkinOrder`: for $g \in L^\infty(G_m)$ and
$n \ge 1$, $\|S_n g(x)\| \le \|g\|_{L^\infty} (1 + M (\mathrm{ord}_m(n) + 1))$. -/
theorem norm_vilenkinPartialSum_le_eLpNorm_top_mul_vilenkinOrder {m : ℕ → ℕ}
    [IsBoundedVilenkinSeq m] {g : VilenkinGroup m → ℂ} (hg_meas : Measurable g)
    (hg_top : MemLp g ⊤ (vilenkinMeasure m)) {n : ℕ} (hn : 0 < n) (x : VilenkinGroup m) :
    ‖vilenkinPartialSum m n g x‖ ≤
      (eLpNorm g ⊤ (vilenkinMeasure m)).toReal *
        (1 + (vilenkinSupBound m : ℝ) * ((vilenkinOrder m n : ℝ) + 1)) := by
  have hg_int : Integrable g (vilenkinMeasure m) :=
    memLp_one_iff_integrable.1 (hg_top.mono_exponent le_top)
  exact (norm_vilenkinPartialSum_le_eLpNorm_top_mul hg_meas hg_top hg_int n x).trans
    (mul_le_mul_of_nonneg_left (integral_norm_vilenkinDirichletKernel_le_vilenkinOrder hn)
      ENNReal.toReal_nonneg)

/-- Pointwise $L^\infty$ bound for $\widetilde{S_p^*}$ ($0 < p < 1$) on $L^\infty(G_m)$ functions:
$\widetilde{S_p^*}(g)(x) \le \mathrm{ofReal}(A_\infty(m, p)) \|g\|_{L^\infty(G_m)}$ everywhere on
$G_m$. -/
theorem tildeVilenkinMaximal_ofIntegrable_le {m : ℕ → ℕ} [IsBoundedVilenkinSeq m] {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) {g : VilenkinGroup m → ℂ} (hg_meas : Measurable g)
    (hg_top : MemLp g ⊤ (vilenkinMeasure m)) (hg_int : Integrable g (vilenkinMeasure m))
    (x : VilenkinGroup m) :
    tildeVilenkinMaximal m p (VilenkinMartingale.ofIntegrable m g hg_int) x ≤
      ENNReal.ofReal (tildeVilenkinMaximalLinfConst m p) * eLpNorm g ⊤ (vilenkinMeasure m) := by
  have hA_nonneg : 0 ≤ tildeVilenkinMaximalLinfConst m p :=
    (tildeVilenkinMaximalLinfConst_pos hp0 hp1).le
  rw [← ENNReal.ofReal_toReal hg_top.eLpNorm_ne_top, ← ENNReal.ofReal_mul hA_nonneg,
    tildeVilenkinMaximal_def]
  refine iSup_le fun n ↦ ENNReal.ofReal_le_ofReal ?_
  rw [vilenkinMartingalePartialSum_ofIntegrable hg_int n]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [vilenkinPartialSum_zero, norm_zero, zero_div]
    exact mul_nonneg hA_nonneg ENNReal.toReal_nonneg
  · have hps := norm_vilenkinPartialSum_le_eLpNorm_top_mul_vilenkinOrder hg_meas hg_top hn x
    have hden_pos : 0 < ((n : ℝ) + 1) ^ (1 / p - 1) := by positivity
    calc
      ‖vilenkinPartialSum m n g x‖ / ((n : ℝ) + 1) ^ (1 / p - 1)
          ≤ ((eLpNorm g ⊤ (vilenkinMeasure m)).toReal *
              (1 + (vilenkinSupBound m : ℝ) * ((vilenkinOrder m n : ℝ) + 1))) /
              ((n : ℝ) + 1) ^ (1 / p - 1) :=
        div_le_div_of_nonneg_right hps hden_pos.le
      _ = (eLpNorm g ⊤ (vilenkinMeasure m)).toReal *
            ((1 + (vilenkinSupBound m : ℝ) * ((vilenkinOrder m n : ℝ) + 1)) /
              ((n : ℝ) + 1) ^ (1 / p - 1)) := by ring
      _ ≤ (eLpNorm g ⊤ (vilenkinMeasure m)).toReal * tildeVilenkinMaximalLinfConst m p :=
        mul_le_mul_of_nonneg_left (dirichlet_order_ratio_le hp0 hp1 hn) ENNReal.toReal_nonneg
      _ = tildeVilenkinMaximalLinfConst m p * (eLpNorm g ⊤ (vilenkinMeasure m)).toReal :=
        mul_comm _ _

/-- $L^\infty(G_m) \to L^\infty(G_m)$ boundedness of Tephnadze's maximal operator
$\widetilde{S_p^*}$ for $0 < p < 1$. -/
theorem eLpNorm_tildeVilenkinMaximal_top_le {m : ℕ → ℕ} [IsBoundedVilenkinSeq m] {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (g : VilenkinGroup m → ℂ) (hg_meas : Measurable g)
    (hg_top : MemLp g ⊤ (vilenkinMeasure m)) :
    eLpNorm (tildeVilenkinMaximal m p (VilenkinMartingale.ofIntegrable m g
      (memLp_one_iff_integrable.1 (hg_top.mono_exponent le_top)))) ⊤ (vilenkinMeasure m) ≤
      ENNReal.ofReal (tildeVilenkinMaximalLinfConst m p) * eLpNorm g ⊤ (vilenkinMeasure m) := by
  rw [eLpNorm_exponent_top (aestronglyMeasurable_tildeVilenkinMaximal m p _)]
  exact essSup_le_of_ae_le _
    (Filter.Eventually.of_forall (tildeVilenkinMaximal_ofIntegrable_le hp0 hp1 hg_meas hg_top _))

/-! ### Off-Support $L^p$ Bound on Zero-Mean Simple $p$-Atoms (Equations `(8)`, `(9)`, `(10)`) -/

section AtomEstimate

variable {m : ℕ → ℕ}

/-- Coset shell stability: if $0 \le s < N$, $t \in I_N(z)$, and $x \in I_s(z) \setminus
I_{s+1}(z)$, then $x - t \in I_s(0) \setminus I_{s+1}(0)$. -/
theorem sub_mem_vilenkinShell_of_mem_interval {s N : ℕ} {z x t : VilenkinGroup m} (hs : s < N)
    (ht : t ∈ vilenkinInterval m N z)
    (hx : x ∈ vilenkinInterval m s z \ vilenkinInterval m (s + 1) z) :
    x - t ∈ vilenkinZeroInterval m s \ vilenkinZeroInterval m (s + 1) := by
  have hx' : x - z ∈ vilenkinZeroInterval m s \ vilenkinZeroInterval m (s + 1) :=
    ⟨mem_vilenkinInterval_iff_sub_mem_zero.1 hx.1,
      fun hmem ↦ hx.2 (mem_vilenkinInterval_iff_sub_mem_zero.2 hmem)⟩
  have ht' : t - z ∈ vilenkinZeroInterval m N := mem_vilenkinInterval_iff_sub_mem_zero.1 ht
  simpa [sub_sub_sub_cancel_right] using sub_mem_shell_of_mem_zeroInterval hs ht' hx'

/-- Equation `(8)` shifted to coset shells: for $s < N$, $t \in I_N(z)$, and
$x \in I_s(z) \setminus I_{s+1}(z)$, $\|D_n(x - t)\| \le M \cdot M_s$. -/
theorem norm_vilenkinDirichletKernel_sub_le [IsBoundedVilenkinSeq m] (n : ℕ) {s N : ℕ}
    {z x t : VilenkinGroup m} (hs : s < N) (ht : t ∈ vilenkinInterval m N z)
    (hx : x ∈ vilenkinInterval m s z \ vilenkinInterval m (s + 1) z) :
    ‖vilenkinDirichletKernel m n (x - t)‖ ≤
      (vilenkinSupBound m : ℝ) * (vilenkinModulus m s : ℝ) :=
  norm_vilenkinDirichletKernel_le_supBound_mul n s
    (sub_mem_vilenkinShell_of_mem_interval hs ht hx)

/-- Equation `(9)`: for $s < N$ and $x \in I_s(z) \setminus I_{s+1}(z)$,
$\int_{I_N(z)} \|D_n(x - t)\|\, d\mu_m(t) \le M \cdot M_s / M_N$. -/
theorem setIntegral_norm_vilenkinDirichletKernel_sub_le [IsBoundedVilenkinSeq m] (n : ℕ)
    {s N : ℕ} {z x : VilenkinGroup m} (hs : s < N)
    (hx : x ∈ vilenkinInterval m s z \ vilenkinInterval m (s + 1) z) :
    ∫ t in vilenkinInterval m N z, ‖vilenkinDirichletKernel m n (x - t)‖ ∂vilenkinMeasure m ≤
      (vilenkinSupBound m : ℝ) * (vilenkinModulus m s : ℝ) / (vilenkinModulus m N : ℝ) := by
  have hint_on : IntegrableOn (fun t ↦ ‖vilenkinDirichletKernel m n (x - t)‖)
      (vilenkinInterval m N z) (vilenkinMeasure m) :=
    (((vilenkinMeasure_measurePreserving_sub_left x).integrable_comp
      (measurable_vilenkinDirichletKernel m n).aestronglyMeasurable).2
        (integrable_vilenkinDirichletKernel n)).norm.integrableOn
  have hmono := setIntegral_mono_on hint_on (integrableOn_const (hs := measure_ne_top _ _))
    (measurableSet_vilenkinInterval N z)
    (fun t ht ↦ norm_vilenkinDirichletKernel_sub_le n hs ht hx)
  refine hmono.trans_eq ?_
  rw [setIntegral_const, measureReal_vilenkinInterval, smul_eq_mul, mul_comm, div_eq_mul_inv]

/-- Equation `(10)`: for every zero-mean simple $p$-atom $a$ on $I_N(z)$ ($0 < p < 1$), every
$n \in \mathbb{N}$, and every $x \in I_s(z) \setminus I_{s+1}(z)$ with $s < N$,
$\|S_n a(x)\| / (n + 1)^{1/p - 1} \le M \cdot M_s$. -/
theorem norm_vilenkinPartialSum_atom_div_rpow_le [IsBoundedVilenkinSeq m] {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {N s : ℕ} {z x : VilenkinGroup m} {a : VilenkinGroup m → ℂ}
    (ha : IsZeroMeanSimpleAtomOn m p N z a) (hs : s < N)
    (hx : x ∈ vilenkinInterval m s z \ vilenkinInterval m (s + 1) z) (n : ℕ) :
    ‖vilenkinPartialSum m n a x‖ / ((n : ℝ) + 1) ^ (1 / p - 1) ≤
      (vilenkinSupBound m : ℝ) * (vilenkinModulus m s : ℝ) := by
  rcases le_or_gt n (vilenkinModulus m N) with hle | hgt
  · rw [ha.vilenkinPartialSum_eq_zero_of_le hle x, norm_zero, zero_div]
    positivity
  · have hexp_pos : 0 < 1 / p - 1 := sub_pos.2 (one_lt_one_div hp0 hp1)
    have hMN_pos : (0 : ℝ) < (vilenkinModulus m N : ℝ) :=
      Nat.cast_pos.2 (vilenkinModulus_pos N)
    have hMN_le_n : (vilenkinModulus m N : ℝ) ≤ (n : ℝ) + 1 := by
      have : vilenkinModulus m N ≤ n + 1 := hgt.le.trans (Nat.le_succ n)
      exact_mod_cast this
    have hden_le : (vilenkinModulus m N : ℝ) ^ (1 / p - 1) ≤ ((n : ℝ) + 1) ^ (1 / p - 1) :=
      Real.rpow_le_rpow hMN_pos.le hMN_le_n hexp_pos.le
    have ha_def := ha
    rw [isZeroMeanSimpleAtomOn_def] at ha_def
    have hsupp_prod : ∀ t ∉ vilenkinInterval m N z,
        a t * vilenkinDirichletKernel m n (x - t) = 0 := fun t ht ↦ by
      have hat : a t = 0 := by
        by_contra hne
        exact ht (ha_def.2.1 (Function.mem_support.2 hne))
      simp [hat]
    have hps_eq : vilenkinPartialSum m n a x =
        ∫ t in vilenkinInterval m N z,
          a t * vilenkinDirichletKernel m n (x - t) ∂vilenkinMeasure m := by
      rw [vilenkinPartialSum_eq_integral_dirichletKernel ha.integrable n x,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_prod]
    have ha_top := ha_def.2.2.2
    rw [measureReal_vilenkinInterval, neg_div, Real.inv_rpow hMN_pos.le,
      Real.rpow_neg hMN_pos.le, inv_inv] at ha_top
    have hae_a : ∀ᵐ t ∂(vilenkinMeasure m).restrict (vilenkinInterval m N z),
        ‖a t * vilenkinDirichletKernel m n (x - t)‖ ≤
          (vilenkinModulus m N : ℝ) ^ (1 / p) * ‖vilenkinDirichletKernel m n (x - t)‖ := by
      refine ae_restrict_of_ae ?_
      filter_upwards [eNorm_ae_le_eLpNormEssSup a (vilenkinMeasure m)] with t ht
      rw [← eLpNorm_exponent_top ha_def.1.aestronglyMeasurable] at ht
      have hle_t : ‖a t‖ ≤ (vilenkinModulus m N : ℝ) ^ (1 / p) := by
        have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (ht.trans ha_top)
        rwa [toReal_eNorm, ENNReal.toReal_ofReal (Real.rpow_nonneg hMN_pos.le _)] at h1
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hle_t (norm_nonneg _)
    have hint_rhs : IntegrableOn
        (fun t ↦ (vilenkinModulus m N : ℝ) ^ (1 / p) * ‖vilenkinDirichletKernel m n (x - t)‖)
        (vilenkinInterval m N z) (vilenkinMeasure m) :=
      Integrable.const_mul
        (((vilenkinMeasure_measurePreserving_sub_left x).integrable_comp
          (measurable_vilenkinDirichletKernel m n).aestronglyMeasurable).2
            (integrable_vilenkinDirichletKernel n)).norm.integrableOn _
    have hint_lhs : IntegrableOn
        (fun t ↦ ‖a t * vilenkinDirichletKernel m n (x - t)‖)
        (vilenkinInterval m N z) (vilenkinMeasure m) := by
      refine Integrable.mono' hint_rhs ?_ (hae_a.mono fun t ht ↦ by simpa using ht)
      exact (ha_def.1.mul ((continuous_vilenkinDirichletKernel m n).comp
        (continuous_const.sub continuous_id)).measurable).norm.aestronglyMeasurable
    have hnorm_ps : ‖vilenkinPartialSum m n a x‖ ≤
        (vilenkinModulus m N : ℝ) ^ (1 / p) *
          ((vilenkinSupBound m : ℝ) * (vilenkinModulus m s : ℝ) /
            (vilenkinModulus m N : ℝ)) := by
      rw [hps_eq]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine ((integral_mono_ae hint_lhs hint_rhs hae_a).trans_eq
        (integral_const_mul _ _)).trans ?_
      exact mul_le_mul_of_nonneg_left
        (setIntegral_norm_vilenkinDirichletKernel_sub_le n hs hx) (by positivity)
    have hpow_identity :
        (vilenkinModulus m N : ℝ) ^ (1 / p) / (vilenkinModulus m N : ℝ) ^ (1 / p - 1) =
          (vilenkinModulus m N : ℝ) := by
      rw [← Real.rpow_sub hMN_pos, sub_sub_cancel, Real.rpow_one]
    calc
      ‖vilenkinPartialSum m n a x‖ / ((n : ℝ) + 1) ^ (1 / p - 1)
          ≤ ‖vilenkinPartialSum m n a x‖ / (vilenkinModulus m N : ℝ) ^ (1 / p - 1) :=
        div_le_div_of_nonneg_left (norm_nonneg _) (Real.rpow_pos_of_pos hMN_pos _) hden_le
      _ ≤ ((vilenkinModulus m N : ℝ) ^ (1 / p) *
            ((vilenkinSupBound m : ℝ) * (vilenkinModulus m s : ℝ) /
              (vilenkinModulus m N : ℝ))) /
            (vilenkinModulus m N : ℝ) ^ (1 / p - 1) :=
        div_le_div_of_nonneg_right hnorm_ps (Real.rpow_nonneg hMN_pos.le _)
      _ = ((vilenkinModulus m N : ℝ) ^ (1 / p) / (vilenkinModulus m N : ℝ) ^ (1 / p - 1)) *
            ((vilenkinSupBound m : ℝ) * (vilenkinModulus m s : ℝ) /
              (vilenkinModulus m N : ℝ)) := by ring
      _ = (vilenkinModulus m N : ℝ) *
            ((vilenkinSupBound m : ℝ) * (vilenkinModulus m s : ℝ) /
              (vilenkinModulus m N : ℝ)) := by rw [hpow_identity]
      _ = (vilenkinSupBound m : ℝ) * (vilenkinModulus m s : ℝ) :=
        mul_div_cancel₀ _ hMN_pos.ne'

/-- Pointwise shell bound for $\widetilde{S_p^*}(a)$ on $I_s(z) \setminus I_{s+1}(z)$ ($s < N$). -/
theorem tildeVilenkinMaximal_atom_le_on_shell [IsBoundedVilenkinSeq m] {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {N s : ℕ} {z x : VilenkinGroup m} {a : VilenkinGroup m → ℂ}
    (ha : IsZeroMeanSimpleAtomOn m p N z a) (hs : s < N)
    (hx : x ∈ vilenkinInterval m s z \ vilenkinInterval m (s + 1) z) :
    tildeVilenkinMaximal m p (VilenkinMartingale.ofIntegrable m a ha.integrable) x ≤
      ENNReal.ofReal ((vilenkinSupBound m : ℝ) * (vilenkinModulus m s : ℝ)) := by
  rw [tildeVilenkinMaximal_def]
  refine iSup_le fun n ↦ ENNReal.ofReal_le_ofReal ?_
  rw [vilenkinMartingalePartialSum_ofIntegrable ha.integrable n]
  exact norm_vilenkinPartialSum_atom_div_rpow_le hp0 hp1 ha hs hx n

end AtomEstimate

/-- Explicit uniform off-support $L^p$ constant for $\widetilde{S_p^*}$ on zero-mean simple
$p$-atoms when $0 < p < 1$:
$c_p(m) := \frac{M^p}{1 - 2^{p - 1}}$, where $M = \sup_k m_k$. -/
@[expose] noncomputable def tildeVilenkinMaximalAtomConst (m : ℕ → ℕ) (p : ℝ) : ℝ :=
  (vilenkinSupBound m : ℝ) ^ p / (1 - (2 : ℝ) ^ (p - 1))

/-- Definitional equation for `tildeVilenkinMaximalAtomConst`. -/
theorem tildeVilenkinMaximalAtomConst_def (m : ℕ → ℕ) (p : ℝ) :
    tildeVilenkinMaximalAtomConst m p =
      (vilenkinSupBound m : ℝ) ^ p / (1 - (2 : ℝ) ^ (p - 1)) := rfl

/-- Positivity of `tildeVilenkinMaximalAtomConst m p` for bounded Vilenkin sequences and
$p < 1$. -/
theorem tildeVilenkinMaximalAtomConst_pos {m : ℕ → ℕ} [IsBoundedVilenkinSeq m] {p : ℝ}
    (hp1 : p < 1) : 0 < tildeVilenkinMaximalAtomConst m p := by
  have hM_pos : (0 : ℝ) < (vilenkinSupBound m : ℝ) :=
    Nat.cast_pos.2 (vilenkinSupBound_pos (m := m))
  have h2_lt : (2 : ℝ) ^ (p - 1) < 1 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (sub_lt_zero.2 hp1)
  rw [tildeVilenkinMaximalAtomConst_def]
  exact div_pos (Real.rpow_pos_of_pos hM_pos p) (sub_pos.2 h2_lt)

/-- Uniform off-support $L^p$ bound for Tephnadze's maximal operator $\widetilde{S_p^*}$ on
every zero-mean simple $p$-atom ($0 < p < 1$):
$\int_{I_N(z)^c} \widetilde{S_p^*}(a)(x)^p\, d\mu_m(x) \le \mathrm{ofReal}(c_p(m))$. -/
theorem lintegral_tildeVilenkinMaximal_rpow_compl_le {m : ℕ → ℕ} [IsBoundedVilenkinSeq m]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (N : ℕ) (z : VilenkinGroup m)
    (a : VilenkinGroup m → ℂ) (ha : IsZeroMeanSimpleAtomOn m p N z a) :
    ∫⁻ x in (vilenkinInterval m N z)ᶜ,
      (tildeVilenkinMaximal m p (VilenkinMartingale.ofIntegrable m a ha.integrable) x) ^ p
        ∂vilenkinMeasure m ≤
      ENNReal.ofReal (tildeVilenkinMaximalAtomConst m p) := by
  let fa := VilenkinMartingale.ofIntegrable m a ha.integrable
  let S : ℕ → Set (VilenkinGroup m) := fun s ↦ vilenkinInterval m s z \ vilenkinInterval m (s + 1) z
  have hcompl : (vilenkinInterval m N z)ᶜ = ⋃ s ∈ Finset.range N, S s := by
    ext x
    have h0 := Set.ext_iff.1 (compl_vilenkinZeroInterval_eq_biUnion_shells (m := m) N) (x - z)
    simpa [S, mem_vilenkinInterval_iff_sub_mem_zero, sub_eq_zero] using h0
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ) S := by
    intro s₁ hs₁ s₂ hs₂ hne
    change Disjoint (S s₁) (S s₂)
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hx₁' : x - z ∈ vilenkinZeroInterval m s₁ \ vilenkinZeroInterval m (s₁ + 1) :=
      ⟨mem_vilenkinInterval_iff_sub_mem_zero.1 hx₁.1,
        fun hm ↦ hx₁.2 (mem_vilenkinInterval_iff_sub_mem_zero.2 hm)⟩
    have hx₂' : x - z ∈ vilenkinZeroInterval m s₂ \ vilenkinZeroInterval m (s₂ + 1) :=
      ⟨mem_vilenkinInterval_iff_sub_mem_zero.1 hx₂.1,
        fun hm ↦ hx₂.2 (mem_vilenkinInterval_iff_sub_mem_zero.2 hm)⟩
    exact Set.disjoint_left.1 (pairwiseDisjoint_vilenkinShells (m := m) N hs₁ hs₂ hne) hx₁' hx₂'
  have hmeas_S : ∀ s : ℕ, MeasurableSet (S s) := fun s ↦
    (measurableSet_vilenkinInterval s z).diff (measurableSet_vilenkinInterval (s + 1) z)
  have hsum_shells :
      ∫⁻ x in ⋃ s ∈ Finset.range N, S s, (tildeVilenkinMaximal m p fa x) ^ p ∂vilenkinMeasure m =
        ∑ s ∈ Finset.range N,
          ∫⁻ x in S s, (tildeVilenkinMaximal m p fa x) ^ p ∂vilenkinMeasure m := by
    rw [Measure.restrict_biUnion_finset hdisj hmeas_S, lintegral_sum_measure, tsum_fintype]
    exact Finset.sum_attach (Finset.range N)
      (fun s ↦ ∫⁻ x in S s, (tildeVilenkinMaximal m p fa x) ^ p ∂vilenkinMeasure m)
  rw [hcompl, hsum_shells]
  have hM_pos : (0 : ℝ) < (vilenkinSupBound m : ℝ) :=
    Nat.cast_pos.2 (vilenkinSupBound_pos (m := m))
  have h2_lt : (2 : ℝ) ^ (p - 1) < 1 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (sub_lt_zero.2 hp1)
  have hshell_le : ∀ s ∈ Finset.range N,
      ∫⁻ x in S s, (tildeVilenkinMaximal m p fa x) ^ p ∂vilenkinMeasure m ≤
        ENNReal.ofReal ((vilenkinSupBound m : ℝ) ^ p * ((2 : ℝ) ^ (p - 1)) ^ s) := by
    intro s hs
    have hsN : s < N := Finset.mem_range.1 hs
    have hMs_pos : (0 : ℝ) < (vilenkinModulus m s : ℝ) :=
      Nat.cast_pos.2 (vilenkinModulus_pos s)
    have hpt : ∀ x ∈ S s, (tildeVilenkinMaximal m p fa x) ^ p ≤
        ENNReal.ofReal (((vilenkinSupBound m : ℝ) * (vilenkinModulus m s : ℝ)) ^ p) :=
      fun x hx ↦
        (ENNReal.rpow_le_rpow (tildeVilenkinMaximal_atom_le_on_shell hp0 hp1 ha hsN hx) hp0.le)
          |>.trans_eq (ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le)
    have hmeas_le : vilenkinMeasure m (S s) ≤ (vilenkinModulus m s : ℝ≥0∞)⁻¹ :=
      (measure_mono Set.sdiff_subset).trans_eq (vilenkinMeasure_vilenkinInterval s z)
    have hrpow_s : (vilenkinModulus m s : ℝ) ^ (p - 1) ≤ ((2 : ℝ) ^ (p - 1)) ^ s := by
      have h2s : (2 : ℝ) ^ s ≤ (vilenkinModulus m s : ℝ) := by
        exact_mod_cast two_pow_le_vilenkinModulus (m := m) s
      calc
        (vilenkinModulus m s : ℝ) ^ (p - 1)
            ≤ ((2 : ℝ) ^ s) ^ (p - 1) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) h2s (sub_lt_zero.2 hp1).le
        _ = ((2 : ℝ) ^ (s : ℝ)) ^ (p - 1) := by rw [Real.rpow_natCast]
        _ = (2 : ℝ) ^ ((s : ℝ) * (p - 1)) := (Real.rpow_mul (by norm_num) (s : ℝ) (p - 1)).symm
        _ = (2 : ℝ) ^ ((p - 1) * (s : ℝ)) := by rw [mul_comm]
        _ = ((2 : ℝ) ^ (p - 1)) ^ (s : ℝ) := Real.rpow_mul (by norm_num) (p - 1) (s : ℝ)
        _ = ((2 : ℝ) ^ (p - 1)) ^ s := Real.rpow_natCast _ s
    calc
      ∫⁻ x in S s, (tildeVilenkinMaximal m p fa x) ^ p ∂vilenkinMeasure m
          ≤ ∫⁻ _ in S s,
              ENNReal.ofReal (((vilenkinSupBound m : ℝ) * (vilenkinModulus m s : ℝ)) ^ p)
                ∂vilenkinMeasure m :=
        setLIntegral_mono' (hmeas_S s) hpt
      _ = ENNReal.ofReal (((vilenkinSupBound m : ℝ) * (vilenkinModulus m s : ℝ)) ^ p) *
            vilenkinMeasure m (S s) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (((vilenkinSupBound m : ℝ) * (vilenkinModulus m s : ℝ)) ^ p) *
            (vilenkinModulus m s : ℝ≥0∞)⁻¹ :=
        mul_le_mul_of_nonneg_left hmeas_le bot_le
      _ = ENNReal.ofReal ((vilenkinSupBound m : ℝ) ^ p * (vilenkinModulus m s : ℝ) ^ (p - 1)) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hMs_pos,
          ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow hM_pos.le hMs_pos.le,
          mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hMs_pos, sub_eq_add_neg]
      _ ≤ ENNReal.ofReal ((vilenkinSupBound m : ℝ) ^ p * ((2 : ℝ) ^ (p - 1)) ^ s) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hrpow_s (by positivity))
  refine (Finset.sum_le_sum hshell_le).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity), ← Finset.mul_sum]
  refine ENNReal.ofReal_le_ofReal ?_
  have hgeom_sum : ∑ s ∈ Finset.range N, ((2 : ℝ) ^ (p - 1)) ^ s ≤ (1 - (2 : ℝ) ^ (p - 1))⁻¹ := by
    refine ((summable_geometric_of_lt_one (by positivity) h2_lt).sum_le_tsum
      (Finset.range N) (fun _ _ ↦ by positivity)).trans_eq ?_
    exact tsum_geometric_of_lt_one (by positivity) h2_lt
  calc
    (vilenkinSupBound m : ℝ) ^ p * ∑ s ∈ Finset.range N, ((2 : ℝ) ^ (p - 1)) ^ s
        ≤ (vilenkinSupBound m : ℝ) ^ p * (1 - (2 : ℝ) ^ (p - 1))⁻¹ :=
      mul_le_mul_of_nonneg_left hgeom_sum (by positivity)
    _ = tildeVilenkinMaximalAtomConst m p := by
      rw [tildeVilenkinMaximalAtomConst_def, div_eq_mul_inv]

/-! ### Boundedness of $\widetilde{S_p^*} : H_p(G_m) \to L^p(G_m)$ and Theorem 1(a) -/

/-- Explicit $H_p(G_m) \to L^p(G_m)$ operator constant for Tephnadze's maximal operator
$\widetilde{S_p^*}$ ($0 < p < 1$). -/
@[expose] noncomputable def tildeVilenkinMaximalOpConst (m : ℕ → ℕ) (p : ℝ) : ℝ :=
  ((tildeVilenkinMaximalLinfConst m p ^ p + tildeVilenkinMaximalAtomConst m p) *
    (1 + 2 * 6 ^ p * (vilenkinSupBound m : ℝ) / (2 ^ p - 1))) ^ (1 / p)

/-- Definitional equation for `tildeVilenkinMaximalOpConst`. -/
theorem tildeVilenkinMaximalOpConst_def (m : ℕ → ℕ) (p : ℝ) :
    tildeVilenkinMaximalOpConst m p =
      ((tildeVilenkinMaximalLinfConst m p ^ p + tildeVilenkinMaximalAtomConst m p) *
        (1 + 2 * 6 ^ p * (vilenkinSupBound m : ℝ) / (2 ^ p - 1))) ^ (1 / p) := rfl

/-- Positivity of `tildeVilenkinMaximalOpConst m p` for bounded Vilenkin sequences and
$0 < p < 1$. -/
theorem tildeVilenkinMaximalOpConst_pos {m : ℕ → ℕ} [IsBoundedVilenkinSeq m] {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) : 0 < tildeVilenkinMaximalOpConst m p := by
  have h1 : 0 < tildeVilenkinMaximalLinfConst m p ^ p + tildeVilenkinMaximalAtomConst m p :=
    add_pos (Real.rpow_pos_of_pos (tildeVilenkinMaximalLinfConst_pos hp0 hp1) p)
      (tildeVilenkinMaximalAtomConst_pos hp1)
  have hden : 0 < (2 : ℝ) ^ p - 1 := sub_pos.2 (Real.one_lt_rpow (by norm_num) hp0)
  have h2 : 0 < 1 + 2 * 6 ^ p * (vilenkinSupBound m : ℝ) / (2 ^ p - 1) := by
    have : 0 ≤ 2 * 6 ^ p * (vilenkinSupBound m : ℝ) / (2 ^ p - 1) :=
      div_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) hden.le
    linarith
  rw [tildeVilenkinMaximalOpConst_def]
  exact Real.rpow_pos_of_pos (mul_pos h1 h2) (1 / p)

/-- Boundedness of Tephnadze's scaled maximal operator $\widetilde{S_p^*} : H_p(G_m) \to L^p(G_m)$
for $0 < p < 1$, obtained via Weisz's sublinear atomic interpolation theorem (`Theorem W 2`). -/
theorem eLpNorm_tildeVilenkinMaximal_le {m : ℕ → ℕ} [IsBoundedVilenkinSeq m] {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {f : VilenkinMartingale m} (hf : MemMartingaleHp m f p) :
    eLpNorm (tildeVilenkinMaximal m p f) (ENNReal.ofReal p) (vilenkinMeasure m) ≤
      ENNReal.ofReal (tildeVilenkinMaximalOpConst m p) * vilenkinHardyENorm m p f ∧
    (eLpNorm (tildeVilenkinMaximal m p f) (ENNReal.ofReal p) (vilenkinMeasure m)).toReal ≤
      tildeVilenkinMaximalOpConst m p * vilenkinHardyNorm m p f := by
  simpa [tildeVilenkinMaximalOpConst_def] using
    eLpNorm_le_of_sublinear_on_atoms_ennreal hp0 hp1.le (tildeVilenkinMaximal m p)
      (aestronglyMeasurable_tildeVilenkinMaximal m p)
      (fun g₁ g₂ _ _ ↦ Filter.Eventually.of_forall (tildeVilenkinMaximal_add_le p g₁ g₂))
      (fun r g _ ↦ Filter.Eventually.of_forall (tildeVilenkinMaximal_smul p r g))
      (fun g gK _ _ hL1 ↦ Filter.Eventually.of_forall (tildeVilenkinMaximal_le_liminf p g gK hL1))
      (tildeVilenkinMaximalLinfConst_pos hp0 hp1).le
      (eLpNorm_tildeVilenkinMaximal_top_le hp0 hp1)
      (tildeVilenkinMaximalAtomConst_pos hp1).le
      (lintegral_tildeVilenkinMaximal_rpow_compl_le hp0 hp1)
      hf

/-- Equation `(11)` in $\mathbb{R}_{\ge 0}^\infty$: for every martingale $f$, $0 < p < 1$,
$n \in \mathbb{N}$, and $x \in G_m$,
$\mathrm{ofReal}(\|\widehat{f}(n)\| / (n + 1)^{1/p - 1}) \le
\mathrm{ofReal}(1 + 2^{1/p - 1})\, \widetilde{S_p^*}(f)(x)$. -/
theorem ofReal_norm_vilenkinMartingaleFourierCoeff_div_le (m : ℕ → ℕ) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (f : VilenkinMartingale m) (n : ℕ) (x : VilenkinGroup m) :
    ENNReal.ofReal
        (‖vilenkinMartingaleFourierCoeff m f n‖ / ((n : ℝ) + 1) ^ (1 / p - 1)) ≤
      ENNReal.ofReal (1 + (2 : ℝ) ^ (1 / p - 1)) * tildeVilenkinMaximal m p f x := by
  have hexp_pos : 0 < 1 / p - 1 := sub_pos.2 (one_lt_one_div hp0 hp1)
  have hdiff : vilenkinMartingalePartialSum m (n + 1) f x -
      vilenkinMartingalePartialSum m n f x =
      vilenkinMartingaleFourierCoeff m f n * vilenkinChar m n x := by
    simp [vilenkinMartingalePartialSum_def, Finset.sum_range_succ]
  have hnorm_coeff : ‖vilenkinMartingaleFourierCoeff m f n‖ ≤
      ‖vilenkinMartingalePartialSum m (n + 1) f x‖ +
        ‖vilenkinMartingalePartialSum m n f x‖ := by
    calc
      ‖vilenkinMartingaleFourierCoeff m f n‖
          = ‖vilenkinMartingaleFourierCoeff m f n * vilenkinChar m n x‖ := by
        rw [norm_mul, norm_vilenkinChar, mul_one]
      _ = ‖vilenkinMartingalePartialSum m (n + 1) f x -
            vilenkinMartingalePartialSum m n f x‖ := by rw [hdiff]
      _ ≤ ‖vilenkinMartingalePartialSum m (n + 1) f x‖ +
            ‖vilenkinMartingalePartialSum m n f x‖ := norm_sub_le _ _
  have hsucc_le : ((n + 1 : ℕ) : ℝ) + 1 ≤ 2 * ((n : ℝ) + 1) := by
    push_cast; linarith
  have hden_succ_le : (((n + 1 : ℕ) : ℝ) + 1) ^ (1 / p - 1) ≤
      (2 : ℝ) ^ (1 / p - 1) * ((n : ℝ) + 1) ^ (1 / p - 1) :=
    (Real.rpow_le_rpow (by positivity) hsucc_le hexp_pos.le).trans_eq
      (Real.mul_rpow (by norm_num) (by positivity))
  have hden_pos : 0 < ((n : ℝ) + 1) ^ (1 / p - 1) := by positivity
  have hden_succ_pos : 0 < (((n + 1 : ℕ) : ℝ) + 1) ^ (1 / p - 1) := by positivity
  have hterm1 : ‖vilenkinMartingalePartialSum m (n + 1) f x‖ / ((n : ℝ) + 1) ^ (1 / p - 1) ≤
      (2 : ℝ) ^ (1 / p - 1) *
        (‖vilenkinMartingalePartialSum m (n + 1) f x‖ /
          (((n + 1 : ℕ) : ℝ) + 1) ^ (1 / p - 1)) := by
    rw [div_le_iff₀ hden_pos]
    calc
      ‖vilenkinMartingalePartialSum m (n + 1) f x‖
          = (‖vilenkinMartingalePartialSum m (n + 1) f x‖ /
              (((n + 1 : ℕ) : ℝ) + 1) ^ (1 / p - 1)) *
              (((n + 1 : ℕ) : ℝ) + 1) ^ (1 / p - 1) :=
            (div_mul_cancel₀ _ hden_succ_pos.ne').symm
      _ ≤ (‖vilenkinMartingalePartialSum m (n + 1) f x‖ /
              (((n + 1 : ℕ) : ℝ) + 1) ^ (1 / p - 1)) *
              ((2 : ℝ) ^ (1 / p - 1) * ((n : ℝ) + 1) ^ (1 / p - 1)) :=
            mul_le_mul_of_nonneg_left hden_succ_le (by positivity)
      _ = (2 : ℝ) ^ (1 / p - 1) *
            (‖vilenkinMartingalePartialSum m (n + 1) f x‖ /
              (((n + 1 : ℕ) : ℝ) + 1) ^ (1 / p - 1)) *
            ((n : ℝ) + 1) ^ (1 / p - 1) := by ring
  have hdiv : ‖vilenkinMartingaleFourierCoeff m f n‖ / ((n : ℝ) + 1) ^ (1 / p - 1) ≤
      (2 : ℝ) ^ (1 / p - 1) *
          (‖vilenkinMartingalePartialSum m (n + 1) f x‖ /
            (((n + 1 : ℕ) : ℝ) + 1) ^ (1 / p - 1)) +
        ‖vilenkinMartingalePartialSum m n f x‖ / ((n : ℝ) + 1) ^ (1 / p - 1) := by
    calc
      ‖vilenkinMartingaleFourierCoeff m f n‖ / ((n : ℝ) + 1) ^ (1 / p - 1)
          ≤ (‖vilenkinMartingalePartialSum m (n + 1) f x‖ +
              ‖vilenkinMartingalePartialSum m n f x‖) / ((n : ℝ) + 1) ^ (1 / p - 1) :=
        div_le_div_of_nonneg_right hnorm_coeff hden_pos.le
      _ = ‖vilenkinMartingalePartialSum m (n + 1) f x‖ / ((n : ℝ) + 1) ^ (1 / p - 1) +
            ‖vilenkinMartingalePartialSum m n f x‖ / ((n : ℝ) + 1) ^ (1 / p - 1) :=
        add_div _ _ _
      _ ≤ _ := add_le_add_left hterm1 _
  calc
    ENNReal.ofReal (‖vilenkinMartingaleFourierCoeff m f n‖ / ((n : ℝ) + 1) ^ (1 / p - 1))
        ≤ ENNReal.ofReal
            ((2 : ℝ) ^ (1 / p - 1) *
                (‖vilenkinMartingalePartialSum m (n + 1) f x‖ /
                  (((n + 1 : ℕ) : ℝ) + 1) ^ (1 / p - 1)) +
              ‖vilenkinMartingalePartialSum m n f x‖ / ((n : ℝ) + 1) ^ (1 / p - 1)) :=
      ENNReal.ofReal_le_ofReal hdiv
    _ = ENNReal.ofReal ((2 : ℝ) ^ (1 / p - 1)) *
          ENNReal.ofReal
            (‖vilenkinMartingalePartialSum m (n + 1) f x‖ /
              (((n + 1 : ℕ) : ℝ) + 1) ^ (1 / p - 1)) +
        ENNReal.ofReal
          (‖vilenkinMartingalePartialSum m n f x‖ / ((n : ℝ) + 1) ^ (1 / p - 1)) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (1 / p - 1)) * tildeVilenkinMaximal m p f x +
          1 * tildeVilenkinMaximal m p f x := by
      rw [one_mul]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (le_tildeVilenkinMaximal m p f (n + 1) x) bot_le)
        (le_tildeVilenkinMaximal m p f n x)
    _ = ENNReal.ofReal (1 + (2 : ℝ) ^ (1 / p - 1)) * tildeVilenkinMaximal m p f x := by
      rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, add_comm, add_mul]

/-- Equation `(11)` in real-valued form whenever $\widetilde{S_p^*}(f)(x) < \infty$. -/
theorem norm_vilenkinMartingaleFourierCoeff_div_le (m : ℕ → ℕ) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (f : VilenkinMartingale m) (n : ℕ) {x : VilenkinGroup m}
    (hx : tildeVilenkinMaximal m p f x ≠ ⊤) :
    ‖vilenkinMartingaleFourierCoeff m f n‖ / ((n : ℝ) + 1) ^ (1 / p - 1) ≤
      (1 + (2 : ℝ) ^ (1 / p - 1)) * (tildeVilenkinMaximal m p f x).toReal := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx)
    (ofReal_norm_vilenkinMartingaleFourierCoeff_div_le m hp0 hp1 f n x)
  rwa [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)] at h

/-- Explicit constant $c_p(m) := (1 + 2^{1/p - 1})\, C_{\mathrm{op}}(m, p)$ for the
$(n + 1)^{1/p - 1}$ Vilenkin--Fourier coefficient upper bound valid for all $n \in \mathbb{N}$
($0 < p < 1$). -/
@[expose] noncomputable def tephnadzeUpperSuccConst (m : ℕ → ℕ) (p : ℝ) : ℝ :=
  (1 + (2 : ℝ) ^ (1 / p - 1)) * tildeVilenkinMaximalOpConst m p

/-- Definitional equation for `tephnadzeUpperSuccConst`. -/
theorem tephnadzeUpperSuccConst_def (m : ℕ → ℕ) (p : ℝ) :
    tephnadzeUpperSuccConst m p =
      (1 + (2 : ℝ) ^ (1 / p - 1)) * tildeVilenkinMaximalOpConst m p := rfl

/-- Positivity of `tephnadzeUpperSuccConst m p` for bounded Vilenkin sequences and
$0 < p < 1$. -/
theorem tephnadzeUpperSuccConst_pos {m : ℕ → ℕ} [IsBoundedVilenkinSeq m] {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) : 0 < tephnadzeUpperSuccConst m p :=
  mul_pos (by positivity) (tildeVilenkinMaximalOpConst_pos hp0 hp1)

/-- Vilenkin--Fourier coefficient upper bound with $(n + 1)^{1/p - 1}$ valid for all
$n \in \mathbb{N}$ ($0 < p < 1$, including $n = 0$):
$\|\widehat{f}(n)\| \le c_p(m)\, (n + 1)^{1/p - 1}\, \|f\|_{H_p(G_m)}$. -/
theorem norm_vilenkinMartingaleFourierCoeff_le_succ_rpow {m : ℕ → ℕ} [IsBoundedVilenkinSeq m]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {f : VilenkinMartingale m} (hf : MemMartingaleHp m f p)
    (n : ℕ) :
    ‖vilenkinMartingaleFourierCoeff m f n‖ ≤
      tephnadzeUpperSuccConst m p * ((n : ℝ) + 1) ^ (1 / p - 1) * vilenkinHardyNorm m p f := by
  let q : ℝ := ‖vilenkinMartingaleFourierCoeff m f n‖ / ((n : ℝ) + 1) ^ (1 / p - 1)
  let c₀ : ℝ := 1 + (2 : ℝ) ^ (1 / p - 1)
  have hq_nonneg : 0 ≤ q := by positivity
  have hc₀_pos : 0 < c₀ := by positivity
  have hconst_le : ENNReal.ofReal q ≤
      eLpNorm (tildeVilenkinMaximal m p f) (ENNReal.ofReal p) (vilenkinMeasure m) *
        ENNReal.ofReal c₀ := by
    have hconst_eq : eLpNorm (fun _ : VilenkinGroup m ↦ ENNReal.ofReal q) (ENNReal.ofReal p)
        (vilenkinMeasure m) = ENNReal.ofReal q := by
      rw [eLpNorm_const _ (ENNReal.ofReal_pos.2 hp0).ne'
        (IsProbabilityMeasure.ne_zero (vilenkinMeasure m)),
        measure_univ, ENNReal.one_rpow, mul_one, eNorm_eq_self]
    have hsmul_eq : eLpNorm (fun x ↦ tildeVilenkinMaximal m p f x * ENNReal.ofReal c₀)
        (ENNReal.ofReal p) (vilenkinMeasure m) =
        eLpNorm (tildeVilenkinMaximal m p f) (ENNReal.ofReal p) (vilenkinMeasure m) *
          ENNReal.ofReal c₀ := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
          ENNReal.ofReal_ne_top
          ((aestronglyMeasurable_tildeVilenkinMaximal m p f).aemeasurable.mul_const
            _).aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
          ENNReal.ofReal_ne_top
          (aestronglyMeasurable_tildeVilenkinMaximal m p f),
        ENNReal.toReal_ofReal hp0.le]
      simp_rw [eNorm_eq_self, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
      rw [lintegral_mul_const'' _
          ((aestronglyMeasurable_tildeVilenkinMaximal m p f).aemeasurable.pow_const p),
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hp0.le),
        ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
    rw [← hconst_eq, ← hsmul_eq]
    refine eLpNorm_mono_eNorm aestronglyMeasurable_const fun x ↦ ?_
    simp only [eNorm_eq_self]
    exact (ofReal_norm_vilenkinMartingaleFourierCoeff_div_le m hp0 hp1 f n x).trans_eq
      (mul_comm _ _)
  have hop := (eLpNorm_tildeVilenkinMaximal_le hp0 hp1 hf).1
  have hfin_f : vilenkinHardyENorm m p f < ⊤ := by
    rw [memMartingaleHp_def] at hf
    exact hf.2
  have hfin : ENNReal.ofReal (tildeVilenkinMaximalOpConst m p) * vilenkinHardyENorm m p f *
      ENNReal.ofReal c₀ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_f.ne) ENNReal.ofReal_ne_top
  have hreal : q ≤ tephnadzeUpperSuccConst m p * vilenkinHardyNorm m p f := by
    have h1 := ENNReal.toReal_mono hfin
      (hconst_le.trans (mul_le_mul_of_nonneg_right hop bot_le))
    rw [ENNReal.toReal_ofReal hq_nonneg, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (tildeVilenkinMaximalOpConst_pos hp0 hp1).le,
      ENNReal.toReal_ofReal hc₀_pos.le, ← vilenkinHardyNorm_def] at h1
    rw [tephnadzeUpperSuccConst_def]
    dsimp only [c₀] at h1
    linarith
  have hden_pos : 0 < ((n : ℝ) + 1) ^ (1 / p - 1) := by positivity
  calc
    ‖vilenkinMartingaleFourierCoeff m f n‖
        = q * ((n : ℝ) + 1) ^ (1 / p - 1) := (div_mul_cancel₀ _ hden_pos.ne').symm
    _ ≤ (tephnadzeUpperSuccConst m p * vilenkinHardyNorm m p f) *
          ((n : ℝ) + 1) ^ (1 / p - 1) :=
      mul_le_mul_of_nonneg_right hreal hden_pos.le
    _ = tephnadzeUpperSuccConst m p * ((n : ℝ) + 1) ^ (1 / p - 1) *
          vilenkinHardyNorm m p f := by ring

/-- Explicit constant $c_p'(m) := 2^{1/p - 1}\, c_p(m)$ for Tephnadze's Theorem 1(a)
Vilenkin--Fourier coefficient upper bound for all $n \ge 1$ ($0 < p < 1$). -/
@[expose] noncomputable def tephnadzeUpperConst (m : ℕ → ℕ) (p : ℝ) : ℝ :=
  (2 : ℝ) ^ (1 / p - 1) * tephnadzeUpperSuccConst m p

/-- Definitional equation for `tephnadzeUpperConst`. -/
theorem tephnadzeUpperConst_def (m : ℕ → ℕ) (p : ℝ) :
    tephnadzeUpperConst m p = (2 : ℝ) ^ (1 / p - 1) * tephnadzeUpperSuccConst m p := rfl

/-- Positivity of `tephnadzeUpperConst m p` for bounded Vilenkin sequences and $0 < p < 1$. -/
theorem tephnadzeUpperConst_pos {m : ℕ → ℕ} [IsBoundedVilenkinSeq m] {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) : 0 < tephnadzeUpperConst m p :=
  mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (tephnadzeUpperSuccConst_pos hp0 hp1)

/-- **Theorem 1(a) (Tephnadze, 2013)**: for every bounded Vilenkin system $m$, every $0 < p < 1$,
and every martingale $f \in H_p(G_m)$, all Vilenkin--Fourier coefficients with $n \ge 1$ satisfy
$$\|\widehat{f}(n)\| \le c_p'(m)\, n^{1/p - 1}\, \|f\|_{H_p(G_m)},$$
where $c_p'(m) = \mathrm{tephnadzeUpperConst}(m, p) > 0$ depends only on $m$ and $p$. -/
theorem norm_vilenkinMartingaleFourierCoeff_le_rpow {m : ℕ → ℕ} [IsBoundedVilenkinSeq m] {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) {f : VilenkinMartingale m} (hf : MemMartingaleHp m f p)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖vilenkinMartingaleFourierCoeff m f n‖ ≤
      tephnadzeUpperConst m p * (n : ℝ) ^ (1 / p - 1) * vilenkinHardyNorm m p f := by
  have hexp_pos : 0 < 1 / p - 1 := sub_pos.2 (one_lt_one_div hp0 hp1)
  have hsucc : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
    exact_mod_cast (by omega : n + 1 ≤ 2 * n)
  have hrpow_le : ((n : ℝ) + 1) ^ (1 / p - 1) ≤
      (2 : ℝ) ^ (1 / p - 1) * (n : ℝ) ^ (1 / p - 1) :=
    (Real.rpow_le_rpow (by positivity) hsucc hexp_pos.le).trans_eq
      (Real.mul_rpow (by norm_num) (Nat.cast_nonneg n))
  have hc_nonneg : 0 ≤ tephnadzeUpperSuccConst m p := (tephnadzeUpperSuccConst_pos hp0 hp1).le
  have hnorm_nonneg : 0 ≤ vilenkinHardyNorm m p f := by
    rw [vilenkinHardyNorm_def]
    exact ENNReal.toReal_nonneg
  calc
    ‖vilenkinMartingaleFourierCoeff m f n‖
        ≤ tephnadzeUpperSuccConst m p * ((n : ℝ) + 1) ^ (1 / p - 1) *
            vilenkinHardyNorm m p f :=
      norm_vilenkinMartingaleFourierCoeff_le_succ_rpow hp0 hp1 hf n
    _ ≤ tephnadzeUpperSuccConst m p * ((2 : ℝ) ^ (1 / p - 1) * (n : ℝ) ^ (1 / p - 1)) *
          vilenkinHardyNorm m p f :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hrpow_le hc_nonneg) hnorm_nonneg
    _ = tephnadzeUpperConst m p * (n : ℝ) ^ (1 / p - 1) * vilenkinHardyNorm m p f := by
      rw [tephnadzeUpperConst_def]
      ring

/-! ### Concrete Intended-Domain Non-Vacuity Instantiations at $p = 1/2$ -/

/-- Concrete instantiation of Theorem 1(a) on the dyadic Walsh system `walshSeq` at $p = 1/2$:
for every $f \in H_{1/2}(G_{\mathrm{walsh}})$ and $n \ge 1$,
$\|\widehat{f}(n)\| \le c_{1/2}'(\mathrm{walshSeq})\, n\, \|f\|_{H_{1/2}}$. -/
theorem norm_vilenkinMartingaleFourierCoeff_walshSeq_half_le
    {f : VilenkinMartingale walshSeq} (hf : MemMartingaleHp walshSeq f (1 / 2)) {n : ℕ}
    (hn : 1 ≤ n) :
    ‖vilenkinMartingaleFourierCoeff walshSeq f n‖ ≤
      tephnadzeUpperConst walshSeq (1 / 2) * (n : ℝ) * vilenkinHardyNorm walshSeq (1 / 2) f := by
  have hexp : (1 : ℝ) / (1 / 2 : ℝ) - 1 = 1 := by norm_num
  have h := norm_vilenkinMartingaleFourierCoeff_le_rpow (m := walshSeq) (p := 1 / 2)
    (by norm_num) (by norm_num) hf hn
  rwa [hexp, Real.rpow_one] at h

/-- Concrete instantiation of Theorem 1(a) on the periodic mixed-radix Vilenkin system
`mixedVilenkinSeq` at $p = 1/2$: for every $f \in H_{1/2}(G_{\mathrm{mixed}})$ and $n \ge 1$,
$\|\widehat{f}(n)\| \le c_{1/2}'(\mathrm{mixedVilenkinSeq})\, n\, \|f\|_{H_{1/2}}$. -/
theorem norm_vilenkinMartingaleFourierCoeff_mixedVilenkinSeq_half_le
    {f : VilenkinMartingale mixedVilenkinSeq} (hf : MemMartingaleHp mixedVilenkinSeq f (1 / 2))
    {n : ℕ} (hn : 1 ≤ n) :
    ‖vilenkinMartingaleFourierCoeff mixedVilenkinSeq f n‖ ≤
      tephnadzeUpperConst mixedVilenkinSeq (1 / 2) * (n : ℝ) *
        vilenkinHardyNorm mixedVilenkinSeq (1 / 2) f := by
  have hexp : (1 : ℝ) / (1 / 2 : ℝ) - 1 = 1 := by norm_num
  have h := norm_vilenkinMartingaleFourierCoeff_le_rpow (m := mixedVilenkinSeq) (p := 1 / 2)
    (by norm_num) (by norm_num) hf hn
  rwa [hexp, Real.rpow_one] at h

private lemma hardyNorm_pos_of_frequently_pos_coeff {m : ℕ → ℕ} [IsBoundedVilenkinSeq m] {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) {f : VilenkinMartingale m} (hf : MemMartingaleHp m f p)
    (hfreq : ∀ C : ℝ, ∃ᶠ n in Filter.atTop,
      C ≤ ‖vilenkinMartingaleFourierCoeff m f n‖ / Real.log ((n : ℝ) + 1)) :
    0 < vilenkinHardyNorm m p f := by
  by_contra hle
  have hzero : vilenkinHardyNorm m p f = 0 :=
    le_antisymm (not_lt.1 hle) (by rw [vilenkinHardyNorm_def]; exact ENNReal.toReal_nonneg)
  obtain ⟨n, hnC, hn_ge⟩ := ((hfreq 1).and_eventually (Filter.eventually_ge_atTop 1)).exists
  have hlog_pos : 0 < Real.log ((n : ℝ) + 1) := by
    refine Real.log_pos ?_
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
    linarith
  have hcoeff_pos : 0 < ‖vilenkinMartingaleFourierCoeff m f n‖ :=
    (div_pos_iff_of_pos_right hlog_pos).1 (lt_of_lt_of_le zero_lt_one hnC)
  have hupp := norm_vilenkinMartingaleFourierCoeff_le_rpow hp0 hp1 hf hn_ge
  rw [hzero, mul_zero] at hupp
  linarith

/-- Non-vacuity witness on `walshSeq` at $p = 1/2$: there exists a nontrivial real-valued
zero-mean martingale $f_0 \in H_{1/2}(G_{\mathrm{walsh}})$ with strictly positive $H_{1/2}$
quasinorm satisfying Theorem 1(a) for all $n \ge 1$. -/
theorem exists_walshSeq_half_upperBound_witness :
    ∃ f₀ : VilenkinMartingale walshSeq, MemMartingaleHp walshSeq f₀ (1 / 2) ∧
      f₀.IsRealValued ∧ f₀.IsZeroMean ∧
      0 < tephnadzeUpperConst walshSeq (1 / 2) ∧
      0 < vilenkinHardyNorm walshSeq (1 / 2) f₀ ∧
      ∀ n : ℕ, 1 ≤ n →
        ‖vilenkinMartingaleFourierCoeff walshSeq f₀ n‖ ≤
          tephnadzeUpperConst walshSeq (1 / 2) * (n : ℝ) *
            vilenkinHardyNorm walshSeq (1 / 2) f₀ := by
  obtain ⟨f₀, hmem, hreal, hzm, hfreq⟩ := exists_walshSeq_half_log_martingale
  exact ⟨f₀, hmem, hreal, hzm,
    tephnadzeUpperConst_pos (m := walshSeq) (p := 1 / 2) (by norm_num) (by norm_num),
    hardyNorm_pos_of_frequently_pos_coeff (by norm_num) (by norm_num) hmem hfreq,
    fun _ hn ↦ norm_vilenkinMartingaleFourierCoeff_walshSeq_half_le hmem hn⟩

/-- Non-vacuity witness on `mixedVilenkinSeq` at $p = 1/2$: there exists a nontrivial real-valued
zero-mean martingale $f_0 \in H_{1/2}(G_{\mathrm{mixed}})$ with strictly positive $H_{1/2}$
quasinorm satisfying Theorem 1(a) for all $n \ge 1$. -/
theorem exists_mixedVilenkinSeq_half_upperBound_witness :
    ∃ f₀ : VilenkinMartingale mixedVilenkinSeq, MemMartingaleHp mixedVilenkinSeq f₀ (1 / 2) ∧
      f₀.IsRealValued ∧ f₀.IsZeroMean ∧
      0 < tephnadzeUpperConst mixedVilenkinSeq (1 / 2) ∧
      0 < vilenkinHardyNorm mixedVilenkinSeq (1 / 2) f₀ ∧
      ∀ n : ℕ, 1 ≤ n →
        ‖vilenkinMartingaleFourierCoeff mixedVilenkinSeq f₀ n‖ ≤
          tephnadzeUpperConst mixedVilenkinSeq (1 / 2) * (n : ℝ) *
            vilenkinHardyNorm mixedVilenkinSeq (1 / 2) f₀ := by
  obtain ⟨f₀, hmem, hreal, hzm, hfreq⟩ := exists_mixedVilenkinSeq_half_log_martingale
  exact ⟨f₀, hmem, hreal, hzm,
    tephnadzeUpperConst_pos (m := mixedVilenkinSeq) (p := 1 / 2) (by norm_num) (by norm_num),
    hardyNorm_pos_of_frequently_pos_coeff (by norm_num) (by norm_num) hmem hfreq,
    fun _ hn ↦ norm_vilenkinMartingaleFourierCoeff_mixedVilenkinSeq_half_le hmem hn⟩

end

end Papers.arxiv_1410_7075
