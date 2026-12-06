module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Tephnadze, "A note on the
   Vilenkin-Fourier coefficients", arXiv:1410.7075 (v1), https://arxiv.org/abs/1410.7075, DOI:
   https://doi.org/10.1515/gmj-2013-0007. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Fourier.VilenkinSystem.Martingale

/-!
# Sharpness of the Vilenkin--Fourier Coefficient Bound in $H_p(G_m)$

This module formalizes the sharpness construction and Theorem 1(b) from George Tephnadze,
*A note on the Vilenkin-Fourier coefficients* (`arXiv:1410.7075v1`): for every bounded Vilenkin
system $m$, $0 < p < 1$, and nondecreasing nonnegative weight $\Phi : \mathbb{N} \to \mathbb{R}$
satisfying $\limsup_{n \to \infty} n^{1/p - 1} / \Phi(n) = \infty$, there exists a real-valued
zero-mean martingale $f_0 \in H_p(G_m)$ such that
$\limsup_{n \to \infty} |\widehat{f_0}(n)| / \Phi(n) = \infty$.

Following Tephnadze's block-atom construction (after Blahota, Gát, and Goginava), we transfer the
unboundedness condition from arbitrary indices $n$ to the generalized place-value moduli $M_\alpha$
via $M_{|n|} \le n < M_{|n|+1} \le M \cdot M_{|n|}$, extract $(\alpha_k)$ with
$\sum_{k=0}^\infty (\Phi(M_{\alpha_k}) / M_{\alpha_k}^{1/p - 1})^{p/2} < \infty$, build the
zero-mean simple $p$-atoms $a_\alpha(x) = \frac{M_\alpha^{1/p - 1}}{M}(D_{M_{\alpha+1}}(x) -
D_{M_\alpha}(x))$, form $f^{(A)} = \sum_{\alpha_k < A} w_k a_{\alpha_k}$, verify $f \in H_p(G_m)$
and its block Fourier coefficients $\widehat{f}(j)$, and deduce all three canonical forms of
Theorem 1(b) together with concrete witnesses on `PaperLib.VilenkinSystem.walshSeq` and
`PaperLib.VilenkinSystem.mixedVilenkinSeq` at $p = 1/2$.

## Main declarations

* `Papers.arxiv_1410_7075.frequently_pos_rpow_div_vilenkinModulus`,
  `Papers.arxiv_1410_7075.exists_strictMono_summable_rpow_vilenkinModulus`: subsequence
  extraction along generalized place-value moduli $M_{\alpha_k}$.
* `Papers.arxiv_1410_7075.vilenkinBlockAtom`: Tephnadze's block $p$-atom $a_\alpha$ supported on
  $I_\alpha(0)$ with exact Fourier coefficients and partial-sum stabilization
  (`Papers.arxiv_1410_7075.vilenkinPartialSum_vilenkinModulus_vilenkinBlockAtom`).
* `Papers.arxiv_1410_7075.vilenkinBlockMartingale`,
  `Papers.arxiv_1410_7075.memMartingaleHp_vilenkinBlockMartingale`,
  `Papers.arxiv_1410_7075.vilenkinMartingaleFourierCoeff_vilenkinBlockMartingale`: the block-atom
  martingale, its $H_p(G_m)$ membership for $0 < p \le 1$, and its block Fourier formula.
* `Papers.arxiv_1410_7075.exists_memMartingaleHp_limsup_ennreal_vilenkinFourierCoeff_div_eq_top`,
  `Papers.arxiv_1410_7075.exists_memMartingaleHp_limsup_ereal_vilenkinFourierCoeff_div_eq_top`,
  `Papers.arxiv_1410_7075.exists_memMartingaleHp_frequently_le_vilenkinFourierCoeff_div`:
  Theorem 1(b) (`main.tex:320-331`) in `ℝ≥0∞` limsup, `EReal` limsup, and real-ratio
  `Filter.atTop` forms.
* `Papers.arxiv_1410_7075.exists_walshSeq_half_log_martingale`,
  `Papers.arxiv_1410_7075.exists_mixedVilenkinSeq_half_log_martingale`,
  `Papers.arxiv_1410_7075.exists_mixedVilenkinSeq_half_sqrt_martingale`: concrete non-vacuity
  witnesses at $p = 1/2$ on `PaperLib.VilenkinSystem.walshSeq` and
  `PaperLib.VilenkinSystem.mixedVilenkinSeq`.

## Source correspondence

Reference: `main.tex` (`arXiv:1410.7075v1`, Theorem 1(b) at `main.tex:320-331` and
compiled equations `(12)`–`(15)`).

* Equation `(12)` (`main.tex:434`) and Equation `(13)` (`main.tex:442`) —
  `Papers.arxiv_1410_7075.frequently_pos_rpow_div_vilenkinModulus`,
  `Papers.arxiv_1410_7075.exists_strictMono_summable_rpow_vilenkinModulus`.
* Block $p$-atom (`main.tex:459-492`) and Equation `(14)` (`main.tex:469`) —
  `Papers.arxiv_1410_7075.vilenkinBlockAtom`,
  `Papers.arxiv_1410_7075.support_vilenkinBlockAtom`,
  `Papers.arxiv_1410_7075.setIntegral_vilenkinBlockAtom`,
  `Papers.arxiv_1410_7075.norm_vilenkinBlockAtom_le`,
  `Papers.arxiv_1410_7075.isZeroMeanSimpleAtomOn_vilenkinBlockAtom`,
  `Papers.arxiv_1410_7075.vilenkinPartialSum_vilenkinModulus_vilenkinBlockAtom`.
* Block martingale (`main.tex:447-466`) and Equation `(15)` (`main.tex:496`) —
  `Papers.arxiv_1410_7075.vilenkinBlockMartingale`,
  `Papers.arxiv_1410_7075.memMartingaleHp_vilenkinBlockMartingale`,
  `Papers.arxiv_1410_7075.vilenkinMartingaleFourierCoeff_vilenkinBlockMartingale`,
  `Papers.arxiv_1410_7075.vilenkinMartingaleFourierCoeff_vilenkinBlockMartingale_tephnadze`.
* Theorem 1(b) (`main.tex:320-331`) —
  `Papers.arxiv_1410_7075.exists_memMartingaleHp_limsup_ennreal_vilenkinFourierCoeff_div_eq_top`,
  `Papers.arxiv_1410_7075.exists_memMartingaleHp_limsup_ereal_vilenkinFourierCoeff_div_eq_top`,
  `Papers.arxiv_1410_7075.exists_memMartingaleHp_frequently_le_vilenkinFourierCoeff_div`.
-/

namespace Papers.arxiv_1410_7075

open MeasureTheory PaperLib.VilenkinSystem
open scoped ENNReal Topology

public section

/-! ### Modulus Subsequence Extraction -/

/-- Transferring unboundedness of $n^{1/p - 1} / \Phi(n)$ from natural numbers $n$ to Vilenkin
moduli $M_\alpha$ using $M_{|n|} \le n < M_{|n|+1} \le (\sup_j m_j) M_{|n|}$ and monotonicity of
$\Phi$. -/
theorem frequently_pos_rpow_div_vilenkinModulus {m : ℕ → ℕ} [IsBoundedVilenkinSeq m]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {Φ : ℕ → ℝ} (hΦ_mono : Monotone Φ)
    (h : ∀ C : ℝ, ∃ᶠ n in Filter.atTop, 0 < Φ n ∧ C ≤ (n : ℝ) ^ (1 / p - 1) / Φ n) :
    ∀ C : ℝ, ∃ᶠ α in Filter.atTop,
      0 < Φ (vilenkinModulus m α) ∧
        C ≤ (vilenkinModulus m α : ℝ) ^ (1 / p - 1) / Φ (vilenkinModulus m α) := by
  have hexp_pos : 0 < 1 / p - 1 := sub_pos.2 (one_lt_one_div hp0 hp1)
  have hMsup_pos : (0 : ℝ) < (vilenkinSupBound m : ℝ) :=
    Nat.cast_pos.2 (vilenkinSupBound_pos (m := m))
  have hMpow_pos : 0 < (vilenkinSupBound m : ℝ) ^ (1 / p - 1) := Real.rpow_pos_of_pos hMsup_pos _
  obtain ⟨N₀, hN₀_pos, _⟩ := (h 0).exists
  intro C
  rw [Filter.frequently_atTop]
  intro A
  obtain ⟨n, ⟨hΦn_pos, hnC⟩, hn_ge⟩ :=
    ((h (C * (vilenkinSupBound m : ℝ) ^ (1 / p - 1))).and_eventually
      (Filter.eventually_ge_atTop (vilenkinModulus m (max A N₀)))).exists
  have hn_pos : 0 < n := lt_of_lt_of_le (vilenkinModulus_pos (m := m) (max A N₀)) hn_ge
  let α : ℕ := vilenkinOrder m n
  have hmax_le : max A N₀ ≤ α := by
    have hlt := strictMono_vilenkinModulus.lt_iff_lt.1
      (hn_ge.trans_lt (lt_vilenkinModulus_vilenkinOrder_succ hn_pos))
    omega
  have hΦα_pos : 0 < Φ (vilenkinModulus m α) := hN₀_pos.trans_le <| hΦ_mono <|
    ((le_max_right A N₀).trans hmax_le).trans (lt_vilenkinModulus_self (m := m) α).le
  have hn_le_mul : (n : ℝ) ≤ (vilenkinSupBound m : ℝ) * (vilenkinModulus m α : ℝ) := by
    exact_mod_cast (lt_vilenkinModulus_vilenkinOrder_succ hn_pos).le.trans
      (vilenkinModulus_succ_le_supBound_mul (m := m) α)
  have hrpow_le : (n : ℝ) ^ (1 / p - 1) ≤
      (vilenkinSupBound m : ℝ) ^ (1 / p - 1) * (vilenkinModulus m α : ℝ) ^ (1 / p - 1) :=
    (Real.rpow_le_rpow (Nat.cast_nonneg _) hn_le_mul hexp_pos.le).trans_eq
      (Real.mul_rpow hMsup_pos.le (Nat.cast_nonneg _))
  have hratio_le : (n : ℝ) ^ (1 / p - 1) / Φ n ≤ (vilenkinSupBound m : ℝ) ^ (1 / p - 1) *
      ((vilenkinModulus m α : ℝ) ^ (1 / p - 1) / Φ (vilenkinModulus m α)) :=
    (div_le_div_of_nonneg_right hrpow_le hΦn_pos.le).trans <|
      (div_le_div_of_nonneg_left (by positivity) hΦα_pos
        (hΦ_mono (vilenkinModulus_vilenkinOrder_le hn_pos))).trans_eq (by ring)
  exact ⟨α, (le_max_left A N₀).trans hmax_le, hΦα_pos,
    le_of_mul_le_mul_left (by rw [mul_comm]; exact hnC.trans hratio_le) hMpow_pos⟩

/-- Extraction of a strictly increasing positive subsequence $(\alpha_k)_{k \in \mathbb{N}}$ of
modulus indices such that $\Phi(M_{\alpha_k}) > 0$,
$\sum_{k=0}^\infty (\Phi(M_{\alpha_k}) / M_{\alpha_k}^{1/p - 1})^{p/2} < \infty$, and
$M_{\alpha_k}^{1/p - 1} / \Phi(M_{\alpha_k}) \to \infty$. -/
theorem exists_strictMono_summable_rpow_vilenkinModulus {m : ℕ → ℕ} [IsBoundedVilenkinSeq m]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {Φ : ℕ → ℝ} (hΦ_mono : Monotone Φ)
    (h : ∀ C : ℝ, ∃ᶠ n in Filter.atTop, 0 < Φ n ∧ C ≤ (n : ℝ) ^ (1 / p - 1) / Φ n) :
    ∃ α : ℕ → ℕ, StrictMono α ∧ (∀ k, 0 < α k) ∧
      (∀ k, 0 < Φ (vilenkinModulus m (α k))) ∧
      Summable (fun k : ℕ ↦
        (Φ (vilenkinModulus m (α k)) / (vilenkinModulus m (α k) : ℝ) ^ (1 / p - 1)) ^ (p / 2)) ∧
      Filter.Tendsto
        (fun k : ℕ ↦ (vilenkinModulus m (α k) : ℝ) ^ (1 / p - 1) / Φ (vilenkinModulus m (α k)))
        Filter.atTop Filter.atTop := by
  classical
  have hfreq := frequently_pos_rpow_div_vilenkinModulus (m := m) hp0 hp1 hΦ_mono h
  let R : ℕ → ℝ := fun a ↦ (vilenkinModulus m a : ℝ) ^ (1 / p - 1) / Φ (vilenkinModulus m a)
  let T : ℕ → ℝ := fun k ↦ max (k : ℝ) ((2 : ℝ) ^ ((2 / p) * ((k + 1 : ℕ) : ℝ)))
  have hstep : ∀ k prev : ℕ, ∃ a, prev < a ∧ 0 < Φ (vilenkinModulus m a) ∧ T k ≤ R a := by
    intro k prev
    obtain ⟨a, ha_ge, hpos, hle⟩ := (Filter.frequently_atTop.1 (hfreq (T k))) (prev + 1)
    exact ⟨a, by omega, hpos, hle⟩
  let α : ℕ → ℕ := Nat.rec (Classical.choose (hstep 0 0)) fun k prev ↦
    Classical.choose (hstep (k + 1) prev)
  have hα0 := Classical.choose_spec (hstep 0 0)
  have hα_succ : ∀ k, α k < α (k + 1) ∧ 0 < Φ (vilenkinModulus m (α (k + 1))) ∧
      T (k + 1) ≤ R (α (k + 1)) := fun k ↦ Classical.choose_spec (hstep (k + 1) (α k))
  have hα_strict : StrictMono α := strictMono_nat_of_lt_succ fun k ↦ (hα_succ k).1
  have hα_spec : ∀ k, 0 < Φ (vilenkinModulus m (α k)) ∧ T k ≤ R (α k) := fun k ↦ by
    cases k with
    | zero => exact ⟨hα0.2.1, hα0.2.2⟩
    | succ k => exact ⟨(hα_succ k).2.1, (hα_succ k).2.2⟩
  have hsum : Summable (fun k : ℕ ↦
      (Φ (vilenkinModulus m (α k)) / (vilenkinModulus m (α k) : ℝ) ^ (1 / p - 1)) ^ (p / 2)) := by
    refine Summable.of_nonneg_of_le (fun k ↦ Real.rpow_nonneg (div_nonneg (hα_spec k).1.le
      (Real.rpow_pos_of_pos (Nat.cast_pos.2 (vilenkinModulus_pos (α k))) _).le) _) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one (r := 1 / 2) (by norm_num) (by norm_num)).mul_left
        (1 / 2 : ℝ))
    have hdiv_le : Φ (vilenkinModulus m (α k)) / (vilenkinModulus m (α k) : ℝ) ^ (1 / p - 1) ≤
        (2 : ℝ) ^ (-((2 / p) * ((k + 1 : ℕ) : ℝ))) := by
      rw [show Φ (vilenkinModulus m (α k)) / (vilenkinModulus m (α k) : ℝ) ^ (1 / p - 1) =
        (R (α k))⁻¹ from (inv_div _ _).symm, Real.rpow_neg (by norm_num)]
      exact inv_anti₀ (by positivity) ((le_max_right (k : ℝ) _).trans (hα_spec k).2)
    calc
      (Φ (vilenkinModulus m (α k)) / (vilenkinModulus m (α k) : ℝ) ^ (1 / p - 1)) ^ (p / 2)
          ≤ ((2 : ℝ) ^ (-((2 / p) * ((k + 1 : ℕ) : ℝ)))) ^ (p / 2) :=
        Real.rpow_le_rpow (div_nonneg (hα_spec k).1.le (by positivity)) hdiv_le (by positivity)
      _ = (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_mul (by norm_num)]; congr 1; field_simp [hp0.ne']
      _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow, pow_succ', one_div, mul_comm]
  exact ⟨α, hα_strict, fun k ↦ hα0.1.trans_le (hα_strict.monotone (Nat.zero_le k)),
    fun k ↦ (hα_spec k).1, hsum,
    Filter.tendsto_atTop_mono (fun k ↦ (le_max_left (k : ℝ) _).trans (hα_spec k).2)
      tendsto_natCast_atTop_atTop⟩

/-! ### Tephnadze Block Atoms and Partial Sum Stabilization -/

/-- Tephnadze's block $p$-atom at index $\alpha \in \mathbb{N}$ on `VilenkinGroup m`:
$a_\alpha(x) := \frac{M_\alpha^{1/p - 1}}{M}(D_{M_{\alpha+1}}(x) - D_{M_\alpha}(x))$, where
$M = \sup_k m_k$ is `vilenkinSupBound m`. -/
@[expose]
noncomputable def vilenkinBlockAtom (m : ℕ → ℕ) (p : ℝ) (α : ℕ) (x : VilenkinGroup m) : ℂ :=
  (((vilenkinModulus m α : ℝ) ^ (1 / p - 1) / (vilenkinSupBound m : ℝ) : ℝ) : ℂ) *
    (vilenkinDirichletKernel m (vilenkinModulus m (α + 1)) x -
      vilenkinDirichletKernel m (vilenkinModulus m α) x)

/-- Definitional unfolding lemma for `vilenkinBlockAtom`. -/
theorem vilenkinBlockAtom_def (m : ℕ → ℕ) (p : ℝ) (α : ℕ) (x : VilenkinGroup m) :
    vilenkinBlockAtom m p α x =
      (((vilenkinModulus m α : ℝ) ^ (1 / p - 1) / (vilenkinSupBound m : ℝ) : ℝ) : ℂ) *
        (vilenkinDirichletKernel m (vilenkinModulus m (α + 1)) x -
          vilenkinDirichletKernel m (vilenkinModulus m α) x) := rfl

section BlockAtomAPI

variable {m : ℕ → ℕ}

/-- Every block atom `vilenkinBlockAtom m p α` is continuous on `VilenkinGroup m`. -/
@[fun_prop] theorem continuous_vilenkinBlockAtom (m : ℕ → ℕ) (p : ℝ) (α : ℕ) :
    Continuous (vilenkinBlockAtom m p α) := by
  rw [funext (vilenkinBlockAtom_def m p α)]; fun_prop

/-- Every block atom `vilenkinBlockAtom m p α` is Borel measurable on `VilenkinGroup m`. -/
@[fun_prop] theorem measurable_vilenkinBlockAtom (m : ℕ → ℕ) (p : ℝ) (α : ℕ) :
    Measurable (vilenkinBlockAtom m p α) := by
  rw [funext (vilenkinBlockAtom_def m p α)]; fun_prop

/-- Every block atom `vilenkinBlockAtom m p α` is Haar integrable on `VilenkinGroup m`. -/
theorem integrable_vilenkinBlockAtom [IsVilenkinSeq m] (p : ℝ) (α : ℕ) :
    Integrable (vilenkinBlockAtom m p α) (vilenkinMeasure m) := by
  rw [funext (vilenkinBlockAtom_def m p α)]
  exact ((integrable_vilenkinDirichletKernel (m := m) _).sub
    (integrable_vilenkinDirichletKernel (m := m) _)).const_mul _

/-- Every block atom `vilenkinBlockAtom m p α` is real-valued everywhere on `VilenkinGroup m`. -/
theorem im_vilenkinBlockAtom_eq_zero [IsVilenkinSeq m] (p : ℝ) (α : ℕ) (x : VilenkinGroup m) :
    (vilenkinBlockAtom m p α x).im = 0 := by
  have him : ∀ n, (vilenkinDirichletKernel m (vilenkinModulus m n) x).im = 0 := fun n ↦ by
    rw [vilenkinDirichletKernel_vilenkinModulus]; split_ifs <;> simp
  simp only [vilenkinBlockAtom_def, Complex.mul_im, Complex.ofReal_im, zero_mul, add_zero,
    Complex.sub_im, him (α + 1), him α, sub_zero, mul_zero]

/-- Exact support equality $\mathrm{supp}(a_\alpha) = I_\alpha(0)$ for a bounded Vilenkin
system. -/
theorem support_vilenkinBlockAtom [IsBoundedVilenkinSeq m] (p : ℝ) (α : ℕ) :
    Function.support (vilenkinBlockAtom m p α) = vilenkinZeroInterval m α := by
  ext x
  rw [Function.mem_support, vilenkinBlockAtom_def]
  have hc_pos : 0 < (vilenkinModulus m α : ℝ) ^ (1 / p - 1) / (vilenkinSupBound m : ℝ) :=
    div_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 (vilenkinModulus_pos α)) _)
      (Nat.cast_pos.2 (vilenkinSupBound_pos (m := m)))
  rw [mul_ne_zero_iff, and_iff_right (Complex.ofReal_ne_zero.2 hc_pos.ne'),
    vilenkinDirichletKernel_vilenkinModulus, vilenkinDirichletKernel_vilenkinModulus]
  by_cases hxα : x ∈ vilenkinZeroInterval m α
  · simp only [hxα, ↓reduceIte, iff_true]
    by_cases hx1 : x ∈ vilenkinZeroInterval m (α + 1)
    · simp only [hx1, ↓reduceIte, sub_ne_zero]
      exact_mod_cast (strictMono_vilenkinModulus (m := m) (Nat.lt_succ_self α)).ne'
    · simp only [hx1, ↓reduceIte, zero_sub, neg_ne_zero]
      exact Nat.cast_ne_zero.2 (vilenkinModulus_ne_zero α)
  · have hx1 : x ∉ vilenkinZeroInterval m (α + 1) :=
      fun hmem ↦ hxα (vilenkinZeroInterval_anti (Nat.le_succ α) hmem)
    simp [hxα, hx1]

private lemma vilenkinFourierCoeff_vilenkinDirichletKernel [IsVilenkinSeq m] (N j : ℕ) :
    vilenkinFourierCoeff m (vilenkinDirichletKernel m N) j = if j < N then 1 else 0 := by
  simp_rw [vilenkinFourierCoeff_def, vilenkinDirichletKernel_def, Finset.sum_mul]
  rw [integral_finsetSum]
  · simp_rw [integral_vilenkinChar_mul_star, Finset.sum_ite_eq', Finset.mem_range]
  · intro k _
    exact (integrable_vilenkinChar k).norm.mono'
      ((measurable_vilenkinChar m k).mul
        (continuous_star.measurable.comp (measurable_vilenkinChar m j))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by simp)

/-- Exact Fourier coefficients of `vilenkinBlockAtom m p α`: constant
$M_\alpha^{1/p - 1} / M$ on $[M_\alpha, M_{\alpha+1})$ and $0$ outside. -/
theorem vilenkinFourierCoeff_vilenkinBlockAtom [IsVilenkinSeq m] (p : ℝ) (α j : ℕ) :
    vilenkinFourierCoeff m (vilenkinBlockAtom m p α) j =
      if vilenkinModulus m α ≤ j ∧ j < vilenkinModulus m (α + 1) then
        (((vilenkinModulus m α : ℝ) ^ (1 / p - 1) / (vilenkinSupBound m : ℝ) : ℝ) : ℂ)
      else 0 := by
  have hfun : vilenkinBlockAtom m p α =
      (((vilenkinModulus m α : ℝ) ^ (1 / p - 1) / (vilenkinSupBound m : ℝ) : ℝ) : ℂ) •
        (vilenkinDirichletKernel m (vilenkinModulus m (α + 1)) -
          vilenkinDirichletKernel m (vilenkinModulus m α)) :=
    funext fun x ↦ vilenkinBlockAtom_def m p α x
  rw [hfun, vilenkinFourierCoeff_smul,
    vilenkinFourierCoeff_sub (integrable_vilenkinDirichletKernel _)
      (integrable_vilenkinDirichletKernel _),
    vilenkinFourierCoeff_vilenkinDirichletKernel, vilenkinFourierCoeff_vilenkinDirichletKernel]
  have hle : vilenkinModulus m α ≤ vilenkinModulus m (α + 1) := vilenkinModulus_mono (Nat.le_succ α)
  by_cases h1 : vilenkinModulus m α ≤ j <;> by_cases h2 : j < vilenkinModulus m (α + 1)
  · simp only [h1, h2, Nat.not_lt.2 h1, and_self, ↓reduceIte, sub_zero, mul_one]
  · simp only [h1, h2, Nat.not_lt.2 (hle.trans (Nat.not_lt.1 h2)), and_false, ↓reduceIte,
      sub_self, mul_zero]
  · simp only [h1, h2, Nat.lt_of_not_le h1, false_and, ↓reduceIte, sub_self, mul_zero]
  · exact absurd ((Nat.lt_of_not_le h1).trans_le hle) h2

/-- Zero-mean property $\int_{I_\alpha(0)} a_\alpha \, d\mu_m = 0$. -/
theorem setIntegral_vilenkinBlockAtom [IsVilenkinSeq m] (p : ℝ) (α : ℕ) :
    ∫ x in vilenkinZeroInterval m α, vilenkinBlockAtom m p α x ∂vilenkinMeasure m = 0 := by
  have hout : ∀ x ∉ vilenkinZeroInterval m α, vilenkinBlockAtom m p α x = 0 := fun x hx ↦ by
    have hx1 : x ∉ vilenkinZeroInterval m (α + 1) :=
      fun hmem ↦ hx (vilenkinZeroInterval_anti (Nat.le_succ α) hmem)
    rw [vilenkinBlockAtom_def, vilenkinDirichletKernel_vilenkinModulus,
      vilenkinDirichletKernel_vilenkinModulus]
    simp [hx, hx1]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hout]
  have hfc := vilenkinFourierCoeff_vilenkinBlockAtom (m := m) p α 0
  have hMpos : 0 < vilenkinModulus m α := vilenkinModulus_pos α
  simp only [show ¬ (vilenkinModulus m α ≤ 0 ∧ 0 < vilenkinModulus m (α + 1)) by omega,
    ↓reduceIte] at hfc
  simpa [vilenkinFourierCoeff_def] using hfc

/-- Uniform $L^\infty$ bound $\|a_\alpha(x)\| \le M_\alpha^{1/p}$ on `VilenkinGroup m`. -/
theorem norm_vilenkinBlockAtom_le [IsBoundedVilenkinSeq m] (p : ℝ) (α : ℕ)
    (x : VilenkinGroup m) :
    ‖vilenkinBlockAtom m p α x‖ ≤ (vilenkinModulus m α : ℝ) ^ (1 / p) := by
  have hMα_pos : (0 : ℝ) < (vilenkinModulus m α : ℝ) := Nat.cast_pos.2 (vilenkinModulus_pos α)
  have hMsup_pos : (0 : ℝ) < (vilenkinSupBound m : ℝ) :=
    Nat.cast_pos.2 (vilenkinSupBound_pos (m := m))
  have hker_le : ‖vilenkinDirichletKernel m (vilenkinModulus m (α + 1)) x -
      vilenkinDirichletKernel m (vilenkinModulus m α) x‖ ≤
      (vilenkinModulus m (α + 1) : ℝ) := by
    rw [vilenkinDirichletKernel_vilenkinModulus, vilenkinDirichletKernel_vilenkinModulus]
    have hle : (vilenkinModulus m α : ℝ) ≤ (vilenkinModulus m (α + 1) : ℝ) := by
      exact_mod_cast vilenkinModulus_mono (m := m) (Nat.le_succ α)
    by_cases hx1 : x ∈ vilenkinZeroInterval m (α + 1)
    · simp only [hx1, vilenkinZeroInterval_anti (Nat.le_succ α) hx1, ↓reduceIte]
      rw [show ((vilenkinModulus m (α + 1) : ℂ) - (vilenkinModulus m α : ℂ)) =
        (((vilenkinModulus m (α + 1) : ℝ) - (vilenkinModulus m α : ℝ) : ℝ) : ℂ) by
          push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 hle)]
      linarith
    · by_cases hx0 : x ∈ vilenkinZeroInterval m α
      · simp only [hx1, hx0, ↓reduceIte, zero_sub, norm_neg, Complex.norm_natCast]; exact hle
      · simp only [hx1, hx0, ↓reduceIte, sub_zero, norm_zero]; positivity
  have hsucc_le : (vilenkinModulus m (α + 1) : ℝ) ≤
      (vilenkinSupBound m : ℝ) * (vilenkinModulus m α : ℝ) := by
    exact_mod_cast vilenkinModulus_succ_le_supBound_mul (m := m) α
  rw [vilenkinBlockAtom_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc
    (vilenkinModulus m α : ℝ) ^ (1 / p - 1) / (vilenkinSupBound m : ℝ) *
        ‖vilenkinDirichletKernel m (vilenkinModulus m (α + 1)) x -
          vilenkinDirichletKernel m (vilenkinModulus m α) x‖
        ≤ (vilenkinModulus m α : ℝ) ^ (1 / p - 1) / (vilenkinSupBound m : ℝ) *
            ((vilenkinSupBound m : ℝ) * (vilenkinModulus m α : ℝ)) :=
      mul_le_mul_of_nonneg_left (hker_le.trans hsucc_le) (by positivity)
    _ = (vilenkinModulus m α : ℝ) ^ (1 / p - 1) * (vilenkinModulus m α : ℝ) := by
      field_simp [hMsup_pos.ne']
    _ = (vilenkinModulus m α : ℝ) ^ (1 / p) := by
      conv_lhs => rhs; rw [← Real.rpow_one (vilenkinModulus m α : ℝ)]
      rw [← Real.rpow_add hMα_pos, sub_add_cancel]

/-- Every block atom `vilenkinBlockAtom m p α` is a zero-mean simple $p$-atom on $I_\alpha(0)$. -/
theorem isZeroMeanSimpleAtomOn_vilenkinBlockAtom [IsBoundedVilenkinSeq m] (p : ℝ) (α : ℕ) :
    IsZeroMeanSimpleAtomOn m p α 0 (vilenkinBlockAtom m p α) :=
  IsZeroMeanSimpleAtomOn.of_pointwise (measurable_vilenkinBlockAtom m p α)
    (by rw [← vilenkinZeroInterval_def, support_vilenkinBlockAtom])
    (by rw [← vilenkinZeroInterval_def]; exact setIntegral_vilenkinBlockAtom p α)
    (norm_vilenkinBlockAtom_le p α)

/-- Every block atom `vilenkinBlockAtom m p α` is a simple $p$-atom. -/
theorem isSimpleAtom_vilenkinBlockAtom [IsBoundedVilenkinSeq m] (p : ℝ) (α : ℕ) :
    IsSimpleAtom m p (vilenkinBlockAtom m p α) := by
  rw [isSimpleAtom_def, isZeroMeanSimpleAtom_def]
  exact Or.inl ⟨α, 0, isZeroMeanSimpleAtomOn_vilenkinBlockAtom p α⟩

/-- Partial-sum stabilization along place-value moduli $M_A$: $S_{M_A} a_\alpha = a_\alpha$ when
$\alpha < A$ and $0$ otherwise. -/
@[simp] theorem vilenkinPartialSum_vilenkinModulus_vilenkinBlockAtom [IsVilenkinSeq m]
    (p : ℝ) (A α : ℕ) (x : VilenkinGroup m) :
    vilenkinPartialSum m (vilenkinModulus m A) (vilenkinBlockAtom m p α) x =
      if α < A then vilenkinBlockAtom m p α x else 0 := by
  rw [vilenkinPartialSum_def]
  simp_rw [vilenkinFourierCoeff_vilenkinBlockAtom, ite_mul, zero_mul]
  split_ifs with hαA
  · have hM_le : vilenkinModulus m (α + 1) ≤ vilenkinModulus m A := vilenkinModulus_mono hαA
    have hM0_le : vilenkinModulus m α ≤ vilenkinModulus m (α + 1) :=
      vilenkinModulus_mono (Nat.le_succ α)
    have hf : (Finset.range (vilenkinModulus m A)).filter
        (fun j ↦ vilenkinModulus m α ≤ j ∧ j < vilenkinModulus m (α + 1)) =
        Finset.Ico (vilenkinModulus m α) (vilenkinModulus m (α + 1)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [← Finset.sum_filter, hf, ← Finset.mul_sum, vilenkinBlockAtom_def,
      vilenkinDirichletKernel_def, vilenkinDirichletKernel_def,
      ← Finset.sum_range_add_sum_Ico _ hM0_le, add_sub_cancel_left]
  · refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_lt : j < vilenkinModulus m α :=
      (Finset.mem_range.1 hj).trans_le (vilenkinModulus_mono (Nat.not_lt.1 hαA))
    simp only [show ¬ (vilenkinModulus m α ≤ j ∧ j < vilenkinModulus m (α + 1)) by omega,
      ↓reduceIte]

/-- Conditional-expectation stabilization for `vilenkinBlockAtom m p α`. -/
@[simp] theorem vilenkinCondExp_vilenkinBlockAtom [IsVilenkinSeq m] (p : ℝ) (A α : ℕ)
    (x : VilenkinGroup m) :
    vilenkinCondExp m A (vilenkinBlockAtom m p α) x =
      if α < A then vilenkinBlockAtom m p α x else 0 := by
  rw [vilenkinCondExp_eq_vilenkinPartialSum_vilenkinModulus (integrable_vilenkinBlockAtom p α) A x,
    vilenkinPartialSum_vilenkinModulus_vilenkinBlockAtom]

end BlockAtomAPI

/-! ### Constructed Sharpness Martingale and Block Fourier Formula -/

private lemma measurable_finset_sum_filtration {m : ℕ → ℕ} {ι : Type*} (s : Finset ι)
    (A : ℕ) (f : ι → VilenkinGroup m → ℂ)
    (hf : ∀ i ∈ s, Measurable[vilenkinFiltration m A] (f i)) :
    Measurable[vilenkinFiltration m A] (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
      funext fun x ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Tephnadze's block-atom martingale $f^{(A)}(x) = \sum_{\alpha_k < A} w_k a_{\alpha_k}(x)$
associated with a strictly increasing subsequence $\alpha : \mathbb{N} \to \mathbb{N}$ and real
weights $w : \mathbb{N} \to \mathbb{R}$. -/
@[expose] noncomputable def vilenkinBlockMartingale (m : ℕ → ℕ) [IsBoundedVilenkinSeq m] (p : ℝ)
    (α : ℕ → ℕ) (hα : StrictMono α) (w : ℕ → ℝ) : VilenkinMartingale m where
  toFun A x := ∑ k ∈ (Finset.range A).filter (fun k ↦ α k < A),
    (w k : ℂ) * vilenkinBlockAtom m p (α k) x
  measurable_level A := by
    refine measurable_finset_sum_filtration _ A _ fun k hk ↦ ?_
    have hcond : vilenkinBlockAtom m p (α k) =
        vilenkinCondExp m A (vilenkinBlockAtom m p (α k)) := by
      ext x; simp only [vilenkinCondExp_vilenkinBlockAtom, (Finset.mem_filter.1 hk).2, ↓reduceIte]
    rw [hcond]
    exact (measurable_vilenkinCondExp_filtration A _).const_mul (w k : ℂ)
  condExp_level A B hAB := by
    change vilenkinCondExp m A (fun x ↦ ∑ k ∈ (Finset.range B).filter (fun k ↦ α k < B),
        ((w k : ℂ) • vilenkinBlockAtom m p (α k)) x) = _
    rw [vilenkinCondExp_finset_sum _ fun k _ ↦ (integrable_vilenkinBlockAtom p (α k)).smul _]
    ext x
    simp_rw [vilenkinCondExp_smul, Pi.smul_apply, smul_eq_mul, vilenkinCondExp_vilenkinBlockAtom,
      mul_ite, mul_zero, ← Finset.sum_filter]
    congr 1; ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun ⟨_, hkA⟩ ↦ ⟨hkA.trans_le' (hα.id_le k), hkA⟩,
      fun ⟨hkA, hαA⟩ ↦ ⟨⟨hkA.trans_le hAB, hαA.trans_le hAB⟩, hαA⟩⟩

/-- Definitional unfolding lemma for `vilenkinBlockMartingale`. -/
theorem vilenkinBlockMartingale_def (m : ℕ → ℕ) [IsBoundedVilenkinSeq m] (p : ℝ)
    (α : ℕ → ℕ) (hα : StrictMono α) (w : ℕ → ℝ) (A : ℕ) (x : VilenkinGroup m) :
    vilenkinBlockMartingale m p α hα w A x =
      ∑ k ∈ (Finset.range A).filter (fun k ↦ α k < A),
        (w k : ℂ) * vilenkinBlockAtom m p (α k) x := rfl

/-- Level evaluation of `vilenkinBlockMartingale m p α hα w` as a finite block-atom sum. -/
@[simp, grind =] theorem vilenkinBlockMartingale_apply (m : ℕ → ℕ) [IsBoundedVilenkinSeq m]
    (p : ℝ) (α : ℕ → ℕ) (hα : StrictMono α) (w : ℕ → ℝ) (A : ℕ) (x : VilenkinGroup m) :
    vilenkinBlockMartingale m p α hα w A x =
      ∑ k ∈ (Finset.range A).filter (fun k ↦ α k < A),
        (w k : ℂ) * vilenkinBlockAtom m p (α k) x := rfl

section BlockMartingaleAPI

variable {m : ℕ → ℕ} [IsBoundedVilenkinSeq m]

/-- Every block martingale `vilenkinBlockMartingale m p α hα w` is real-valued. -/
theorem isRealValued_vilenkinBlockMartingale (p : ℝ) (α : ℕ → ℕ) (hα : StrictMono α)
    (w : ℕ → ℝ) : (vilenkinBlockMartingale m p α hα w).IsRealValued := by
  rw [VilenkinMartingale.isRealValued_iff]
  intro A x
  rw [vilenkinBlockMartingale_apply, Complex.im_sum]
  exact Finset.sum_eq_zero fun k _ ↦ by simp [im_vilenkinBlockAtom_eq_zero]

/-- Every block martingale `vilenkinBlockMartingale m p α hα w` has zero mean ($f^{(0)} \equiv 0$).
-/
theorem isZeroMean_vilenkinBlockMartingale (p : ℝ) (α : ℕ → ℕ) (hα : StrictMono α)
    (w : ℕ → ℝ) : (vilenkinBlockMartingale m p α hα w).IsZeroMean := by
  rw [VilenkinMartingale.isZeroMean_iff]; intro x; simp [vilenkinBlockMartingale_apply]

/-- Infinite atomic-series representation $f^{(A)}(x) = \sum_{k=0}^\infty w_k
S_{M_A} a_{\alpha_k}(x)$ of `vilenkinBlockMartingale`. -/
theorem hasSum_vilenkinBlockMartingale (p : ℝ) (α : ℕ → ℕ) (hα : StrictMono α) (w : ℕ → ℝ)
    (A : ℕ) (x : VilenkinGroup m) :
    HasSum (fun k ↦ (w k : ℂ) *
        vilenkinPartialSum m (vilenkinModulus m A) (vilenkinBlockAtom m p (α k)) x)
      (vilenkinBlockMartingale m p α hα w A x) := by
  let s : Finset ℕ := (Finset.range A).filter (fun k ↦ α k < A)
  have hzero : ∀ k ∉ s, (w k : ℂ) *
      vilenkinPartialSum m (vilenkinModulus m A) (vilenkinBlockAtom m p (α k)) x = 0 := by
    intro k hk
    have hnot : ¬ α k < A := fun hlt ↦ hk (Finset.mem_filter.2
      ⟨Finset.mem_range.2 ((hα.id_le k).trans_lt hlt), hlt⟩)
    simp only [vilenkinPartialSum_vilenkinModulus_vilenkinBlockAtom, hnot, ↓reduceIte, mul_zero]
  have heq : ∑ k ∈ s, (w k : ℂ) *
      vilenkinPartialSum m (vilenkinModulus m A) (vilenkinBlockAtom m p (α k)) x =
      vilenkinBlockMartingale m p α hα w A x := by
    rw [vilenkinBlockMartingale_apply]
    exact Finset.sum_congr rfl fun k hk ↦ by
      simp only [vilenkinPartialSum_vilenkinModulus_vilenkinBlockAtom,
        (Finset.mem_filter.1 hk).2, ↓reduceIte]
  exact heq ▸ hasSum_sum_of_ne_finset_zero hzero

private lemma tsum_rpow_le_tsum {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (b : ℕ → ℝ≥0∞) :
    (∑' k, b k) ^ p ≤ ∑' k, b k ^ p := by
  have hfin : ∀ N : ℕ, (∑ k ∈ Finset.range N, b k) ^ p ≤ ∑ k ∈ Finset.range N, b k ^ p := by
    intro N; induction N with
    | zero => simp [ENNReal.zero_rpow_of_pos hp0]
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      exact (ENNReal.rpow_add_le_add_rpow _ _ hp0.le hp1).trans (add_le_add ih le_rfl)
  exact le_of_tendsto_of_tendsto' ((ENNReal.tendsto_nat_tsum b).ennrpow_const p)
    (ENNReal.tendsto_nat_tsum fun k ↦ b k ^ p) hfin

/-- Hardy $p$-quasinorm bound $\|f\|_{H_p}^p \le \sum_{k=0}^\infty |w_k|^p$ for
$0 < p \le 1$. -/
theorem rpow_vilenkinHardyENorm_vilenkinBlockMartingale_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (α : ℕ → ℕ) (hα : StrictMono α) (w : ℕ → ℝ) :
    vilenkinHardyENorm m p (vilenkinBlockMartingale m p α hα w) ^ p ≤
      ∑' k : ℕ, ENNReal.ofReal (|w k| ^ p) := by
  let f := vilenkinBlockMartingale m p α hα w
  let fa : ℕ → VilenkinMartingale m := fun k ↦
    VilenkinMartingale.ofIntegrable m (vilenkinBlockAtom m p (α k))
      (isSimpleAtom_vilenkinBlockAtom p (α k)).integrable
  have hmax_le : ∀ x : VilenkinGroup m, vilenkinMaximal m f x ≤
      ∑' k : ℕ, ENNReal.ofReal |w k| * vilenkinMaximal m (fa k) x := fun x ↦ by
    rw [vilenkinMaximal_def]
    refine iSup_le fun A ↦ ?_
    rw [vilenkinBlockMartingale_apply]
    refine (eNorm_sum_le _ _).trans ((Finset.sum_le_sum fun k hk ↦ ?_).trans (sum_le_tsum _))
    have hfa_eq : vilenkinBlockAtom m p (α k) x = fa k A x := by
      simp [fa, VilenkinMartingale.ofIntegrable_apply, vilenkinCondExp_vilenkinBlockAtom,
        (Finset.mem_filter.1 hk).2]
    rw [eNorm_mul, hfa_eq, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (le_vilenkinMaximal (fa k) A x) (by positivity)
  rw [vilenkinHardyENorm_eq_lintegral_rpow hp0, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
    ENNReal.rpow_one]
  calc
    ∫⁻ x, vilenkinMaximal m f x ^ p ∂vilenkinMeasure m
        ≤ ∫⁻ x, (∑' k : ℕ, ENNReal.ofReal |w k| * vilenkinMaximal m (fa k) x) ^ p
            ∂vilenkinMeasure m :=
      lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (hmax_le x) hp0.le
    _ ≤ ∫⁻ x, ∑' k : ℕ, (ENNReal.ofReal |w k| * vilenkinMaximal m (fa k) x) ^ p
            ∂vilenkinMeasure m := lintegral_mono fun x ↦ tsum_rpow_le_tsum hp0 hp1 _
    _ = ∑' k : ℕ, ∫⁻ x, (ENNReal.ofReal |w k| * vilenkinMaximal m (fa k) x) ^ p
            ∂vilenkinMeasure m :=
      lintegral_tsum fun k ↦
        ((measurable_const.mul (measurable_vilenkinMaximal m (fa k))).pow_const p).aemeasurable
    _ = ∑' k : ℕ, ENNReal.ofReal (|w k| ^ p) * (vilenkinHardyENorm m p (fa k) ^ p) :=
      tsum_congr fun k ↦ by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
        rw [lintegral_const_mul _ ((measurable_vilenkinMaximal m (fa k)).pow_const p),
          ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le,
          vilenkinHardyENorm_eq_lintegral_rpow hp0, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
          ENNReal.rpow_one]
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (|w k| ^ p) := tsum_le_tsum fun k ↦ by
      have h1 : vilenkinHardyENorm m p (fa k) ^ p ≤ 1 := by
        simpa using ENNReal.rpow_le_rpow
          ((isSimpleAtom_vilenkinBlockAtom (m := m) p (α k)).vilenkinHardyENorm_le_one hp0) hp0.le
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (mul_one _)

/-- Hardy space membership `vilenkinBlockMartingale m p α hα w ∈ H_p(G_m)` whenever $0 < p \le 1$
and $\sum_{k=0}^\infty |w_k|^p < \infty$. -/
theorem memMartingaleHp_vilenkinBlockMartingale {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (α : ℕ → ℕ) (hα : StrictMono α) (w : ℕ → ℝ) (hsum : Summable (fun k : ℕ ↦ |w k| ^ p)) :
    MemMartingaleHp m (vilenkinBlockMartingale m p α hα w) p := by
  rw [memMartingaleHp_def]
  refine ⟨hp0, ?_⟩
  have hpow_lt : vilenkinHardyENorm m p (vilenkinBlockMartingale m p α hα w) ^ p < ⊤ := by
    refine (rpow_vilenkinHardyENorm_vilenkinBlockMartingale_le hp0 hp1 α hα w).trans_lt ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum]
    exact ENNReal.ofReal_lt_top
  have hlt := ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 hp0.le) hpow_lt.ne
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at hlt

/-- Exact Fourier coefficient formula for `vilenkinBlockMartingale m p α hα w`: on each dyadic
block $[M_{\alpha_k}, M_{\alpha_k+1})$, $\widehat{f}(j) = w_k M_{\alpha_k}^{1/p - 1} / M$,
and outside $\bigcup_{k=0}^\infty [M_{\alpha_k}, M_{\alpha_k+1})$, $\widehat{f}(j) = 0$. -/
theorem vilenkinMartingaleFourierCoeff_vilenkinBlockMartingale (p : ℝ) (α : ℕ → ℕ)
    (hα : StrictMono α) (w : ℕ → ℝ) (j : ℕ) :
    (∀ k, vilenkinModulus m (α k) ≤ j → j < vilenkinModulus m (α k + 1) →
      vilenkinMartingaleFourierCoeff m (vilenkinBlockMartingale m p α hα w) j =
        (w k : ℂ) * (((vilenkinModulus m (α k) : ℝ) ^ (1 / p - 1) /
          (vilenkinSupBound m : ℝ) : ℝ) : ℂ)) ∧
    ((∀ k, ¬ (vilenkinModulus m (α k) ≤ j ∧ j < vilenkinModulus m (α k + 1))) →
      vilenkinMartingaleFourierCoeff m (vilenkinBlockMartingale m p α hα w) j = 0) := by
  let f := vilenkinBlockMartingale m p α hα w
  have hjA : j < vilenkinModulus m j := lt_vilenkinModulus_self j
  have hcoeff : vilenkinMartingaleFourierCoeff m f j =
      ∑ k ∈ (Finset.range j).filter (fun k ↦ α k < j),
        (w k : ℂ) * vilenkinFourierCoeff m (vilenkinBlockAtom m p (α k)) j := by
    rw [vilenkinMartingaleFourierCoeff_eq_of_lt f hjA,
      show f j = fun x ↦ ∑ k ∈ (Finset.range j).filter (fun k ↦ α k < j),
        ((w k : ℂ) • vilenkinBlockAtom m p (α k)) x from
        funext (vilenkinBlockMartingale_apply m p α hα w j),
      vilenkinFourierCoeff_def]
    simp_rw [Finset.sum_mul]
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl fun k _ ↦ by
        simpa only [vilenkinFourierCoeff_def, Pi.smul_apply, smul_eq_mul, mul_assoc] using
          integral_const_mul (w k : ℂ)
            (fun x ↦ vilenkinBlockAtom m p (α k) x * star (vilenkinChar m j x))
    · intro k _
      exact ((integrable_vilenkinBlockAtom p (α k)).smul (w k : ℂ)).norm.mono'
        ((((measurable_vilenkinBlockAtom m p (α k)).const_smul (w k : ℂ)).mul
          (continuous_star.measurable.comp (measurable_vilenkinChar m j))).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x ↦ by
          rw [norm_mul, norm_star, norm_vilenkinChar, mul_one])
  constructor
  · intro k hk_lo hk_hi
    have hαk_lt : α k < j := strictMono_vilenkinModulus.lt_iff_lt.1 (hk_lo.trans_lt hjA)
    have hk_mem : k ∈ (Finset.range j).filter (fun i ↦ α i < j) :=
      Finset.mem_filter.2 ⟨Finset.mem_range.2 ((hα.id_le k).trans_lt hαk_lt), hαk_lt⟩
    rw [hcoeff, Finset.sum_eq_single k]
    · simp only [vilenkinFourierCoeff_vilenkinBlockAtom, hk_lo, hk_hi, and_self, ↓reduceIte]
    · intro i _ hik
      have hnot : ¬ (vilenkinModulus m (α i) ≤ j ∧ j < vilenkinModulus m (α i + 1)) := by
        rintro ⟨hi_lo, hi_hi⟩
        rcases lt_or_gt_of_ne hik with hik_lt | hik_gt
        · have hMle := vilenkinModulus_mono (m := m) (show α i + 1 ≤ α k from hα hik_lt); omega
        · have hMle := vilenkinModulus_mono (m := m) (show α k + 1 ≤ α i from hα hik_gt); omega
      simp only [vilenkinFourierCoeff_vilenkinBlockAtom, hnot, ↓reduceIte, mul_zero]
    · intro hnot; exact (hnot hk_mem).elim
  · intro hnone
    rw [hcoeff]
    exact Finset.sum_eq_zero fun k _ ↦ by
      simp only [vilenkinFourierCoeff_vilenkinBlockAtom, hnone k, ↓reduceIte, mul_zero]

/-- Specialization of `vilenkinMartingaleFourierCoeff_vilenkinBlockMartingale` to Tephnadze's
weights $w_k = (\Phi(M_{\alpha_k}) / M_{\alpha_k}^{1/p - 1})^{1/2}$. -/
theorem vilenkinMartingaleFourierCoeff_vilenkinBlockMartingale_tephnadze (p : ℝ) (α : ℕ → ℕ)
    (hα : StrictMono α) (Φ : ℕ → ℝ) (hΦ : ∀ k, 0 ≤ Φ (vilenkinModulus m (α k))) (j : ℕ) :
    let w : ℕ → ℝ := fun k ↦
      (Φ (vilenkinModulus m (α k)) / (vilenkinModulus m (α k) : ℝ) ^ (1 / p - 1)) ^ ((1 : ℝ) / 2)
    (∀ k, vilenkinModulus m (α k) ≤ j → j < vilenkinModulus m (α k + 1) →
      vilenkinMartingaleFourierCoeff m (vilenkinBlockMartingale m p α hα w) j =
        (((1 / (vilenkinSupBound m : ℝ)) *
          (vilenkinModulus m (α k) : ℝ) ^ ((1 / p - 1) / 2) *
          (Φ (vilenkinModulus m (α k))) ^ ((1 : ℝ) / 2) : ℝ) : ℂ)) ∧
    ((∀ k, ¬ (vilenkinModulus m (α k) ≤ j ∧ j < vilenkinModulus m (α k + 1))) →
      vilenkinMartingaleFourierCoeff m (vilenkinBlockMartingale m p α hα w) j = 0) := by
  intro w
  obtain ⟨hmem, hnot⟩ := vilenkinMartingaleFourierCoeff_vilenkinBlockMartingale (m := m) p α hα w j
  refine ⟨fun k hk_lo hk_hi ↦ ?_, hnot⟩
  rw [hmem k hk_lo hk_hi]
  norm_cast
  have hMα_pos : (0 : ℝ) < (vilenkinModulus m (α k) : ℝ) :=
    Nat.cast_pos.2 (vilenkinModulus_pos (α k))
  dsimp only [w]
  rw [Real.div_rpow (hΦ k) (Real.rpow_pos_of_pos hMα_pos _).le, ← Real.rpow_mul hMα_pos.le,
    show (1 / p - 1) * ((1 : ℝ) / 2) = (1 / p - 1) / 2 by ring]
  have hpow_sq : (vilenkinModulus m (α k) : ℝ) ^ (1 / p - 1) =
      (vilenkinModulus m (α k) : ℝ) ^ ((1 / p - 1) / 2) *
        (vilenkinModulus m (α k) : ℝ) ^ ((1 / p - 1) / 2) := by
    rw [← Real.rpow_add hMα_pos]; ring_nf
  conv_lhs => rhs; lhs; rw [hpow_sq]
  field_simp [(Real.rpow_pos_of_pos hMα_pos _).ne']

end BlockMartingaleAPI

/-! ### Theorem 1(b): Sharpness of the $O(n^{1/p - 1})$ Coefficient Bound -/

private lemma limsup_ereal_eq_top_of_frequently_le {u : ℕ → ℝ}
    (hfreq : ∀ C : ℝ, ∃ᶠ n : ℕ in Filter.atTop, C ≤ u n) :
    Filter.limsup (fun n : ℕ ↦ (u n : EReal)) Filter.atTop = ⊤ := by
  refine eq_top_iff.2 ?_
  by_contra hlt
  rw [not_le, lt_top_iff_ne_top] at hlt
  set L := Filter.limsup (fun n : ℕ ↦ (u n : EReal)) Filter.atTop
  have hle_L : ∀ C : ℝ, (C : EReal) ≤ L := fun C ↦
    Filter.le_limsup_of_frequently_le ((hfreq C).mono fun _ hn ↦ EReal.coe_le_coe_iff.2 hn)
  have hbot : L ≠ ⊥ := fun h0 ↦ (EReal.bot_lt_coe 0).not_ge (h0 ▸ hle_L 0)
  have hreal_L : ((L.toReal + 1 : ℝ) : EReal) ≤ L := hle_L (L.toReal + 1)
  conv_rhs at hreal_L => rw [← EReal.coe_toReal hlt hbot]
  rw [EReal.coe_le_coe_iff] at hreal_L
  linarith

private lemma exists_memMartingaleHp_frequently_pos_vilenkinFourierCoeff_div
    {m : ℕ → ℕ} [IsBoundedVilenkinSeq m] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {Φ : ℕ → ℝ} (hΦ_mono : Monotone Φ)
    (h : ∀ C : ℝ, ∃ᶠ n in Filter.atTop, 0 < Φ n ∧ C ≤ (n : ℝ) ^ (1 / p - 1) / Φ n) :
    ∃ f₀ : VilenkinMartingale m, MemMartingaleHp m f₀ p ∧ f₀.IsRealValued ∧ f₀.IsZeroMean ∧
      ∀ C : ℝ, ∃ᶠ n in Filter.atTop,
        0 < Φ n ∧ C ≤ ‖vilenkinMartingaleFourierCoeff m f₀ n‖ / Φ n := by
  obtain ⟨α, hα, _, hΦ_pos, hsum_p2, htend⟩ :=
    exists_strictMono_summable_rpow_vilenkinModulus (m := m) hp0 hp1 hΦ_mono h
  let w : ℕ → ℝ := fun k ↦
    (Φ (vilenkinModulus m (α k)) / (vilenkinModulus m (α k) : ℝ) ^ (1 / p - 1)) ^ ((1 : ℝ) / 2)
  have hsum_w : Summable (fun k : ℕ ↦ |w k| ^ p) := hsum_p2.congr fun k ↦ by
    have hq_nonneg : 0 ≤ Φ (vilenkinModulus m (α k)) /
        (vilenkinModulus m (α k) : ℝ) ^ (1 / p - 1) := div_nonneg (hΦ_pos k).le
      (Real.rpow_pos_of_pos (Nat.cast_pos.2 (vilenkinModulus_pos (α k))) _).le
    rw [abs_of_nonneg (Real.rpow_nonneg hq_nonneg _), ← Real.rpow_mul hq_nonneg,
      show ((1 : ℝ) / 2) * p = p / 2 by ring]
  let f₀ := vilenkinBlockMartingale m p α hα w
  refine ⟨f₀, memMartingaleHp_vilenkinBlockMartingale hp0 hp1.le α hα w hsum_w,
    isRealValued_vilenkinBlockMartingale p α hα w,
    isZeroMean_vilenkinBlockMartingale p α hα w, fun C ↦ ?_⟩
  have htend_sqrt := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
    htend).const_mul_atTop (one_div_pos.2 (Nat.cast_pos.2 (vilenkinSupBound_pos (m := m))))
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨K, hK⟩ := (Filter.tendsto_atTop_atTop.1 htend_sqrt) C
  let k : ℕ := max K N
  let n : ℕ := vilenkinModulus m (α k)
  have hteph := (vilenkinMartingaleFourierCoeff_vilenkinBlockMartingale_tephnadze p α hα Φ
    (fun i ↦ (hΦ_pos i).le) n).1 k le_rfl (strictMono_vilenkinModulus (Nat.lt_succ_self (α k)))
  have hnorm_eq : ‖vilenkinMartingaleFourierCoeff m f₀ n‖ / Φ n =
      (1 / (vilenkinSupBound m : ℝ)) * ((vilenkinModulus m (α k) : ℝ) ^ (1 / p - 1) /
        Φ (vilenkinModulus m (α k))) ^ ((1 : ℝ) / 2) := by
    change ‖vilenkinMartingaleFourierCoeff m (vilenkinBlockMartingale m p α hα w) n‖ / Φ n = _
    have hMα_pos : (0 : ℝ) < (vilenkinModulus m (α k) : ℝ) :=
      Nat.cast_pos.2 (vilenkinModulus_pos (α k))
    rw [hteph, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by positivity)
        (Real.rpow_nonneg hMα_pos.le _)) (Real.rpow_nonneg (hΦ_pos k).le _)),
      Real.div_rpow (Real.rpow_pos_of_pos hMα_pos _).le (hΦ_pos k).le,
      ← Real.rpow_mul hMα_pos.le, show (1 / p - 1) * ((1 : ℝ) / 2) = (1 / p - 1) / 2 by ring]
    have hΦ_eq : Φ (vilenkinModulus m (α k)) =
        (Φ (vilenkinModulus m (α k))) ^ ((1 : ℝ) / 2) *
          (Φ (vilenkinModulus m (α k))) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add (hΦ_pos k)]; norm_num
    dsimp only [n]; conv_lhs => rhs; rw [hΦ_eq]
    field_simp [(Real.rpow_pos_of_pos (hΦ_pos k) _).ne']
  refine ⟨n, (le_max_right K N).trans ((hα.id_le k).trans (lt_vilenkinModulus_self (α k)).le),
    hΦ_pos k, ?_⟩
  rw [hnorm_eq]; exact hK k (le_max_left K N)

/-- **Theorem 1(b) (`ℝ≥0∞` `Filter.limsup` form, `main.tex:320-331`)**: for every bounded Vilenkin
system $m$, $0 < p < 1$, and nondecreasing nonnegative $\Phi : \mathbb{N} \to \mathbb{R}$
satisfying $\limsup_{n \to \infty} n^{1/p - 1} / \Phi(n) = \infty$ in $\mathbb{R}_{\ge 0}^\infty$,
there exists a real-valued zero-mean martingale $f_0 \in H_p(G_m)$ with
$\limsup_{n \to \infty} \|\widehat{f_0}(n)\| / \Phi(n) = \infty$. -/
theorem exists_memMartingaleHp_limsup_ennreal_vilenkinFourierCoeff_div_eq_top
    {m : ℕ → ℕ} [IsBoundedVilenkinSeq m] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {Φ : ℕ → ℝ}
    (hΦ_mono : Monotone Φ) (hΦ_nonneg : ∀ n, 0 ≤ Φ n)
    (hlim : Filter.limsup
      (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ (1 / p - 1)) / ENNReal.ofReal (Φ n))
      Filter.atTop = ⊤) :
    ∃ f₀ : VilenkinMartingale m, MemMartingaleHp m f₀ p ∧ f₀.IsRealValued ∧ f₀.IsZeroMean ∧
      Filter.limsup
        (fun n : ℕ ↦
          ENNReal.ofReal ‖vilenkinMartingaleFourierCoeff m f₀ n‖ / ENNReal.ofReal (Φ n))
        Filter.atTop = ⊤ := by
  by_cases hpos : ∃ N₀, 0 < Φ N₀
  · obtain ⟨N₀, hN₀⟩ := hpos
    have hfreq : ∀ C : ℝ, ∃ᶠ n in Filter.atTop, 0 < Φ n ∧ C ≤ (n : ℝ) ^ (1 / p - 1) / Φ n := by
      intro C
      have hlt : ENNReal.ofReal (max C 1) < Filter.limsup
          (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ (1 / p - 1)) / ENNReal.ofReal (Φ n))
          Filter.atTop := hlim ▸ ENNReal.ofReal_lt_top
      refine ((Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) hlt).and_eventually
        (Filter.eventually_ge_atTop (max N₀ 1))).mono fun n ⟨hn_lt, hn_ge⟩ ↦ ?_
      have hΦn_pos : 0 < Φ n := hN₀.trans_le (hΦ_mono ((le_max_left N₀ 1).trans hn_ge))
      rw [← ENNReal.ofReal_div_of_pos hΦn_pos, ENNReal.ofReal_lt_ofReal_iff (div_pos
        (Real.rpow_pos_of_pos (Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one
          ((le_max_right N₀ 1).trans hn_ge))) _) hΦn_pos)] at hn_lt
      exact ⟨hΦn_pos, (le_max_left C 1).trans hn_lt.le⟩
    obtain ⟨f₀, hmem, hreal, hzm, hf₀⟩ :=
      exists_memMartingaleHp_frequently_pos_vilenkinFourierCoeff_div (m := m) hp0 hp1 hΦ_mono hfreq
    refine ⟨f₀, hmem, hreal, hzm, eq_top_iff.2 ?_⟩
    by_contra hlt_top
    rw [not_le, lt_top_iff_ne_top] at hlt_top
    set L := Filter.limsup (fun n : ℕ ↦
      ENNReal.ofReal ‖vilenkinMartingaleFourierCoeff m f₀ n‖ / ENNReal.ofReal (Φ n)) Filter.atTop
    have hbad : ENNReal.ofReal (L.toReal + 1) ≤ L :=
      Filter.le_limsup_of_frequently_le ((hf₀ (L.toReal + 1)).mono fun n ⟨hΦn, hle⟩ ↦ by
        rw [← ENNReal.ofReal_div_of_pos hΦn]; exact ENNReal.ofReal_le_ofReal hle)
    conv_rhs at hbad => rw [← ENNReal.ofReal_toReal hlt_top]
    rw [ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hbad
    linarith
  · have hΦ_zero : ∀ n, Φ n = 0 := fun n ↦ le_antisymm (not_lt.1 fun h ↦ hpos ⟨n, h⟩) (hΦ_nonneg n)
    let α : ℕ → ℕ := fun k ↦ k + 1
    have hα : StrictMono α := fun _ _ hab ↦ Nat.add_lt_add_right hab 1
    let w : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (-((k : ℝ) + 1) / p)
    have hsum : Summable (fun k : ℕ ↦ |w k| ^ p) :=
      ((summable_geometric_of_lt_one (r := 1 / 2) (by norm_num) (by norm_num)).mul_left
        (1 / 2 : ℝ)).congr fun k ↦ by
          rw [abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _), ← Real.rpow_mul (by norm_num),
            show (-((k : ℝ) + 1) / p) * p = -((k + 1 : ℕ) : ℝ) by push_cast; field_simp [hp0.ne'],
            Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow, pow_succ', one_div,
            mul_comm]
    let f₀ := vilenkinBlockMartingale m p α hα w
    refine ⟨f₀, memMartingaleHp_vilenkinBlockMartingale hp0 hp1.le α hα w hsum,
      isRealValued_vilenkinBlockMartingale p α hα w,
      isZeroMean_vilenkinBlockMartingale p α hα w,
      eq_top_iff.2 (Filter.le_limsup_of_frequently_le ?_)⟩
    rw [Filter.frequently_atTop]
    intro N
    let n : ℕ := vilenkinModulus m (α N)
    have hcoeff := (vilenkinMartingaleFourierCoeff_vilenkinBlockMartingale p α hα w n).1 N
      le_rfl (strictMono_vilenkinModulus (Nat.lt_succ_self (α N)))
    have hnorm_pos : 0 < ‖vilenkinMartingaleFourierCoeff m f₀ n‖ := by
      change 0 < ‖vilenkinMartingaleFourierCoeff m (vilenkinBlockMartingale m p α hα w) n‖
      rw [hcoeff]
      have hw_pos : 0 < w N := Real.rpow_pos_of_pos (by norm_num) _
      have hfac_pos : 0 < (vilenkinModulus m (α N) : ℝ) ^ (1 / p - 1) /
          (vilenkinSupBound m : ℝ) :=
        div_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 (vilenkinModulus_pos (α N))) _)
          (Nat.cast_pos.2 (vilenkinSupBound_pos (m := m)))
      norm_cast
      rw [Real.norm_of_nonneg (mul_pos hw_pos hfac_pos).le]
      exact mul_pos hw_pos hfac_pos
    refine ⟨n, (hα.id_le N).trans (lt_vilenkinModulus_self (α N)).le, le_of_eq ?_⟩
    rw [hΦ_zero n, ENNReal.ofReal_zero, ENNReal.div_zero (ENNReal.ofReal_pos.2 hnorm_pos).ne']

/-- **Theorem 1(b) (real-ratio `Filter.atTop` form, `main.tex:320-331`)**: for every bounded
Vilenkin system $m$, $0 < p < 1$, and nondecreasing nonnegative $\Phi : \mathbb{N} \to \mathbb{R}$
such that $n^{1/p - 1} / \Phi(n)$ is unbounded above along `Filter.atTop`, there exists a
real-valued zero-mean martingale $f_0 \in H_p(G_m)$ whose Fourier coefficients satisfy
$\forall C : \mathbb{R},\ \exists^\infty n,\ C \le \|\widehat{f_0}(n)\| / \Phi(n)$. -/
theorem exists_memMartingaleHp_frequently_le_vilenkinFourierCoeff_div
    {m : ℕ → ℕ} [IsBoundedVilenkinSeq m] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {Φ : ℕ → ℝ}
    (hΦ_mono : Monotone Φ) (hΦ_nonneg : ∀ n, 0 ≤ Φ n)
    (hlim : ∀ C : ℝ, ∃ᶠ n : ℕ in Filter.atTop, C ≤ (n : ℝ) ^ (1 / p - 1) / Φ n) :
    ∃ f₀ : VilenkinMartingale m, MemMartingaleHp m f₀ p ∧ f₀.IsRealValued ∧ f₀.IsZeroMean ∧
      ∀ C : ℝ, ∃ᶠ n in Filter.atTop, C ≤ ‖vilenkinMartingaleFourierCoeff m f₀ n‖ / Φ n := by
  have hfreq : ∀ C : ℝ, ∃ᶠ (n : ℕ) in Filter.atTop,
      0 < Φ n ∧ C ≤ (n : ℝ) ^ (1 / p - 1) / Φ n := fun C ↦
    (hlim (max C 1)).mono fun n hn ↦ by
      have hpos_div : 0 < (n : ℝ) ^ (1 / p - 1) / Φ n :=
        lt_of_lt_of_le zero_lt_one ((le_max_right C 1).trans hn)
      have hΦ_ne : Φ n ≠ 0 := fun h0 ↦ by simp [h0] at hpos_div
      exact ⟨lt_of_le_of_ne (hΦ_nonneg n) hΦ_ne.symm, (le_max_left C 1).trans hn⟩
  obtain ⟨f₀, hmem, hreal, hzm, hf₀⟩ :=
    exists_memMartingaleHp_frequently_pos_vilenkinFourierCoeff_div (m := m) hp0 hp1 hΦ_mono hfreq
  exact ⟨f₀, hmem, hreal, hzm, fun C ↦ (hf₀ C).mono fun _ h ↦ h.2⟩

/-- **Theorem 1(b) (`EReal` `Filter.limsup` form, `main.tex:320-331`)**: for every bounded Vilenkin
system $m$, $0 < p < 1$, and nondecreasing nonnegative $\Phi : \mathbb{N} \to \mathbb{R}$
satisfying $\limsup_{n \to \infty} n^{1/p - 1} / \Phi(n) = \infty$ in `EReal`, there exists a
real-valued zero-mean martingale $f_0 \in H_p(G_m)$ with
$\limsup_{n \to \infty} \|\widehat{f_0}(n)\| / \Phi(n) = \infty$ in `EReal`. -/
theorem exists_memMartingaleHp_limsup_ereal_vilenkinFourierCoeff_div_eq_top
    {m : ℕ → ℕ} [IsBoundedVilenkinSeq m] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {Φ : ℕ → ℝ}
    (hΦ_mono : Monotone Φ) (hΦ_nonneg : ∀ n, 0 ≤ Φ n)
    (hlim : Filter.limsup
      (fun n : ℕ ↦ (((n : ℝ) ^ (1 / p - 1) / Φ n : ℝ) : EReal)) Filter.atTop = ⊤) :
    ∃ f₀ : VilenkinMartingale m, MemMartingaleHp m f₀ p ∧ f₀.IsRealValued ∧ f₀.IsZeroMean ∧
      Filter.limsup
        (fun n : ℕ ↦ ((‖vilenkinMartingaleFourierCoeff m f₀ n‖ / Φ n : ℝ) : EReal))
        Filter.atTop = ⊤ := by
  have hfreq : ∀ C : ℝ, ∃ᶠ (n : ℕ) in Filter.atTop, C ≤ (n : ℝ) ^ (1 / p - 1) / Φ n := fun C ↦
    (Filter.frequently_lt_of_lt_limsup (by isBoundedDefault)
      (hlim ▸ EReal.coe_lt_top C)).mono fun _ hn ↦ (EReal.coe_lt_coe_iff.1 hn).le
  obtain ⟨f₀, hmem, hreal, hzm, hf₀⟩ :=
    exists_memMartingaleHp_frequently_le_vilenkinFourierCoeff_div (m := m) hp0 hp1 hΦ_mono
      hΦ_nonneg hfreq
  exact ⟨f₀, hmem, hreal, hzm, limsup_ereal_eq_top_of_frequently_le hf₀⟩

/-! ### Concrete Intended-Domain Non-Vacuity Witnesses -/

private lemma monotone_log_add_one : Monotone (fun n : ℕ ↦ Real.log ((n : ℝ) + 1)) :=
  fun _ _ hab ↦ Real.log_le_log (by positivity) (by gcongr)

private lemma nonneg_log_add_one (n : ℕ) : 0 ≤ Real.log ((n : ℝ) + 1) :=
  Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])

private lemma le_sqrt_nat_of_le {C : ℝ} {N k : ℕ} (hk : max N (Nat.ceil (max C 1) ^ 2) ≤ k) :
    max C 1 ≤ Real.sqrt (k : ℝ) := by
  calc
    max C 1 ≤ (Nat.ceil (max C 1) : ℝ) := Nat.le_ceil _
    _ = Real.sqrt (((Nat.ceil (max C 1) ^ 2 : ℕ) : ℝ)) := by
      push_cast; exact (Real.sqrt_sq (Nat.cast_nonneg _)).symm
    _ ≤ Real.sqrt (k : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast (le_max_right N _).trans hk)

private lemma div_sqrt_nat_eq {k : ℕ} (hk : 0 < k) :
    (k : ℝ) / Real.sqrt (k : ℝ) = Real.sqrt (k : ℝ) := by
  have hk_real : 0 < (k : ℝ) := Nat.cast_pos.2 hk
  have hsqrt_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.2 hk_real
  conv_lhs => lhs; rw [← Real.mul_self_sqrt hk_real.le]
  field_simp [hsqrt_pos.ne']

private lemma frequently_le_half_log_add_one :
    ∀ C : ℝ, ∃ᶠ (n : ℕ) in Filter.atTop,
      C ≤ (n : ℝ) ^ (1 / (1 / 2 : ℝ) - 1) / Real.log ((n : ℝ) + 1) := by
  intro C
  rw [Filter.frequently_atTop]
  intro N
  let k : ℕ := max N (Nat.ceil (max (4 * C) 1) ^ 2)
  have hk_pos : 0 < k := lt_of_lt_of_le (by positivity) (le_max_right N _)
  have hk_real : 0 < (k : ℝ) := Nat.cast_pos.2 hk_pos
  have hsqrt_le : Real.sqrt ((k : ℝ) + 1) ≤ 2 * Real.sqrt (k : ℝ) := by
    have h1 : (k : ℝ) + 1 ≤ 4 * (k : ℝ) := by
      linarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk_pos]
    calc
      Real.sqrt ((k : ℝ) + 1) ≤ Real.sqrt (4 * (k : ℝ)) := Real.sqrt_le_sqrt h1
      _ = 2 * Real.sqrt (k : ℝ) := by
        rw [show (4 : ℝ) * (k : ℝ) = 2 ^ 2 * (k : ℝ) by ring, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (by norm_num)]
  have hlog_le : Real.log ((k : ℝ) + 1) ≤ 4 * Real.sqrt (k : ℝ) := by
    let u := Real.sqrt ((k : ℝ) + 1)
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by positivity) : 0 < u)
    calc
      Real.log ((k : ℝ) + 1) = Real.log (u ^ 2) := by rw [Real.sq_sqrt (by positivity)]
      _ = 2 * Real.log u := Real.log_pow u 2
      _ ≤ 2 * (2 * Real.sqrt (k : ℝ)) := by linarith [h1, hsqrt_le]
      _ = 4 * Real.sqrt (k : ℝ) := by ring
  have hlog_pos : 0 < Real.log ((k : ℝ) + 1) :=
    Real.log_pos (by linarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk_pos])
  have h4C : 4 * C ≤ Real.sqrt (k : ℝ) :=
    (le_max_left (4 * C) 1).trans (le_sqrt_nat_of_le (le_rfl : k ≤ k))
  refine ⟨k, le_max_left _ _, ?_⟩
  rw [show (k : ℝ) ^ (1 / (1 / 2 : ℝ) - 1) = (k : ℝ) by norm_num]
  have hdiv : Real.sqrt (k : ℝ) / 4 ≤ (k : ℝ) / Real.log ((k : ℝ) + 1) := by
    calc
      Real.sqrt (k : ℝ) / 4 = ((k : ℝ) / Real.sqrt (k : ℝ)) / 4 := by rw [div_sqrt_nat_eq hk_pos]
      _ = (k : ℝ) / (4 * Real.sqrt (k : ℝ)) := by ring
      _ ≤ (k : ℝ) / Real.log ((k : ℝ) + 1) := div_le_div_of_nonneg_left hk_real.le hlog_pos hlog_le
  linarith

/-- Concrete non-vacuity witness on the dyadic Walsh system `walshSeq` at $p = 1/2$ with
$\Phi(n) = \log(n + 1)$ (satisfying $\Phi(0) = 0$ and $\Phi(n) > 0$ for $n \ge 1$). -/
theorem exists_walshSeq_half_log_martingale :
    ∃ f₀ : VilenkinMartingale walshSeq, MemMartingaleHp walshSeq f₀ (1 / 2) ∧
      f₀.IsRealValued ∧ f₀.IsZeroMean ∧
      ∀ C : ℝ, ∃ᶠ n in Filter.atTop,
        C ≤ ‖vilenkinMartingaleFourierCoeff walshSeq f₀ n‖ / Real.log ((n : ℝ) + 1) :=
  exists_memMartingaleHp_frequently_le_vilenkinFourierCoeff_div (m := walshSeq)
    (p := 1 / 2) (by norm_num) (by norm_num) monotone_log_add_one nonneg_log_add_one
    frequently_le_half_log_add_one

/-- Concrete non-vacuity witness on the periodic mixed-radix Vilenkin system `mixedVilenkinSeq` at
$p = 1/2$ with $\Phi(n) = \log(n + 1)$. -/
theorem exists_mixedVilenkinSeq_half_log_martingale :
    ∃ f₀ : VilenkinMartingale mixedVilenkinSeq, MemMartingaleHp mixedVilenkinSeq f₀ (1 / 2) ∧
      f₀.IsRealValued ∧ f₀.IsZeroMean ∧
      ∀ C : ℝ, ∃ᶠ n in Filter.atTop,
        C ≤ ‖vilenkinMartingaleFourierCoeff mixedVilenkinSeq f₀ n‖ / Real.log ((n : ℝ) + 1) :=
  exists_memMartingaleHp_frequently_le_vilenkinFourierCoeff_div (m := mixedVilenkinSeq)
    (p := 1 / 2) (by norm_num) (by norm_num) monotone_log_add_one nonneg_log_add_one
    frequently_le_half_log_add_one

/-- Concrete non-vacuity witness on `mixedVilenkinSeq` at $p = 1/2$ with $\Phi(n) = \sqrt{n}$ in
`EReal` `Filter.limsup` form. -/
theorem exists_mixedVilenkinSeq_half_sqrt_martingale :
    ∃ f₀ : VilenkinMartingale mixedVilenkinSeq, MemMartingaleHp mixedVilenkinSeq f₀ (1 / 2) ∧
      f₀.IsRealValued ∧ f₀.IsZeroMean ∧
      Filter.limsup
        (fun n : ℕ ↦
          ((‖vilenkinMartingaleFourierCoeff mixedVilenkinSeq f₀ n‖ / Real.sqrt n : ℝ) : EReal))
        Filter.atTop = ⊤ := by
  refine exists_memMartingaleHp_limsup_ereal_vilenkinFourierCoeff_div_eq_top
    (m := mixedVilenkinSeq) (p := 1 / 2) (by norm_num) (by norm_num)
    (fun _ _ hab ↦ Real.sqrt_le_sqrt (Nat.cast_le.2 hab)) (fun n ↦ Real.sqrt_nonneg n) ?_
  refine limsup_ereal_eq_top_of_frequently_le fun C ↦ ?_
  rw [Filter.frequently_atTop]
  intro N
  let k : ℕ := max N (Nat.ceil (max C 1) ^ 2)
  have hk_pos : 0 < k := lt_of_lt_of_le (by positivity) (le_max_right N _)
  refine ⟨k, le_max_left _ _, ?_⟩
  rw [show (k : ℝ) ^ (1 / (1 / 2 : ℝ) - 1) = (k : ℝ) by norm_num, div_sqrt_nat_eq hk_pos]
  exact (le_max_left C 1).trans (le_sqrt_nat_of_le (le_rfl : k ≤ k))

end

end Papers.arxiv_1410_7075
