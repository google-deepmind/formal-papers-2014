module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Tephnadze, "A note on the
   Vilenkin-Fourier coefficients", arXiv:1410.7075 (v1), https://arxiv.org/abs/1410.7075, DOI:
   https://doi.org/10.1515/gmj-2013-0007. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

import Papers.arxiv_1410_7075.Sharpness
public import Papers.arxiv_1410_7075.UpperBound

/-!
# Formalization of George Tephnadze, *A note on the Vilenkin-Fourier coefficients*
(`arXiv:1410.7075v1`)

This root module re-exports the complete Lean 4 formalization of George Tephnadze, *A note on the
Vilenkin-Fourier coefficients* (`arXiv:1410.7075v1`, DOI `10.1515/gmj-2013-0007`), carried out
unconditionally under standard Lean axioms on top of the reusable Vilenkin harmonic analysis
and martingale Hardy space modules in `PaperLib.Analysis.Fourier.VilenkinSystem.*`:

* `Papers/arxiv_1410_7075/Sharpness.lean` — block-atom sharpness construction and Theorem 1(b)
  (`main.tex:320-331`), showing that for every bounded Vilenkin system $m$, every $0 < p < 1$, and
  every nondecreasing nonnegative weight $\Phi : \mathbb{N} \to \mathbb{R}$ with
  $\limsup_{n \to \infty} n^{1/p - 1} / \Phi(n) = \infty$, there exists a real-valued zero-mean
  martingale $f_0 \in H_p(G_m)$ satisfying
  $\limsup_{n \to \infty} \|\widehat{f_0}(n)\| / \Phi(n) = \infty$.
* `Papers/arxiv_1410_7075/UpperBound.lean` — the scaled partial-sum maximal operator
  $\widetilde{S_p^*}$ (`main.tex:335-337`), its $L^\infty(G_m) \to L^\infty(G_m)$ boundedness,
  its uniform off-support $L^p$ bound on zero-mean simple $p$-atoms, its $H_p(G_m) \to L^p(G_m)$
  boundedness via Weisz's sublinear atomic interpolation theorem, Theorem 1(a)
  (`main.tex:310-318`) establishing
  $\|\widehat{f}(n)\| \le c_p'(m)\, n^{1/p - 1}\, \|f\|_{H_p(G_m)}$ for all $n \ge 1$ and
  $\|\widehat{f}(n)\| \le c_p(m)\, (n + 1)^{1/p - 1}\, \|f\|_{H_p(G_m)}$ for all $n \in \mathbb{N}$,
  and counterexamples demonstrating the necessity of $1 \le n$ and of $m$-dependence.

## Main declarations

* `Papers.arxiv_1410_7075.tephnadze_theorem_1`: combined statement of Theorem 1(a)
  (`main.tex:310-318`) and Theorem 1(b) (`main.tex:320-331`) from `main.tex`.

## Source correspondence

Reference: `main.tex` (`arXiv:1410.7075v1`, Theorem 1 at `main.tex:310-331`).

* Theorem 1 (`main.tex:310-331`) — `Papers.arxiv_1410_7075.tephnadze_theorem_1`.
* Theorem 1(a) (`main.tex:310-318`) —
  `Papers.arxiv_1410_7075.norm_vilenkinMartingaleFourierCoeff_le_rpow`,
  `Papers.arxiv_1410_7075.norm_vilenkinMartingaleFourierCoeff_le_succ_rpow`,
  `Papers.arxiv_1410_7075.exists_memMartingaleHp_const_one_not_le_rpow_zero`,
  `Papers.arxiv_1410_7075.not_exists_const_indep_of_boundedVilenkinSeq_half`.
* Theorem 1(b) (`main.tex:320-331`) —
  `Papers.arxiv_1410_7075.exists_memMartingaleHp_limsup_ereal_vilenkinFourierCoeff_div_eq_top`,
  `Papers.arxiv_1410_7075.exists_memMartingaleHp_limsup_ennreal_vilenkinFourierCoeff_div_eq_top`,
  `Papers.arxiv_1410_7075.exists_memMartingaleHp_frequently_le_vilenkinFourierCoeff_div`.
-/

open scoped ENNReal Topology

namespace Papers.arxiv_1410_7075

public section

open MeasureTheory PaperLib.VilenkinSystem

/-- **Theorem 1 (Tephnadze, 2013, `main.tex:310-331`)**: complete characterization of the sharp
decay/growth rate of Vilenkin--Fourier coefficients in martingale Hardy spaces $H_p(G_m)$
($0 < p < 1$) on a bounded Vilenkin group $G_m$:
(a) (`main.tex:310-318`) There exists an explicit constant $c_p'(m) > 0$ depending only on $m$ and
$p$ such that every $f \in H_p(G_m)$ satisfies
$\|\widehat{f}(n)\| \le c_p'(m)\, n^{1/p - 1}\, \|f\|_{H_p(G_m)}$ for all $n \ge 1$ (and
$\|\widehat{f}(n)\| \le c_p(m)\, (n + 1)^{1/p - 1}\, \|f\|_{H_p(G_m)}$ for all $n \in \mathbb{N}$).
(b) (`main.tex:320-331`) Conversely, for any nondecreasing nonnegative weight
$\Phi : \mathbb{N} \to \mathbb{R}$ with
$\limsup_{n \to \infty} n^{1/p - 1} / \Phi(n) = \infty$, there exists a real-valued zero-mean
martingale $f_0 \in H_p(G_m)$ with
$\limsup_{n \to \infty} \|\widehat{f_0}(n)\| / \Phi(n) = \infty$. -/
theorem tephnadze_theorem_1 {m : ℕ → ℕ} [IsBoundedVilenkinSeq m] {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) :
    (∀ (f : VilenkinMartingale m) (_ : MemMartingaleHp m f p),
      (∀ n : ℕ, 1 ≤ n →
        ‖vilenkinMartingaleFourierCoeff m f n‖ ≤
          tephnadzeUpperConst m p * (n : ℝ) ^ (1 / p - 1) * vilenkinHardyNorm m p f) ∧
      (∀ n : ℕ,
        ‖vilenkinMartingaleFourierCoeff m f n‖ ≤
          tephnadzeUpperSuccConst m p * ((n : ℝ) + 1) ^ (1 / p - 1) * vilenkinHardyNorm m p f)) ∧
    (∀ (Φ : ℕ → ℝ) (_ : Monotone Φ) (_ : ∀ n, 0 ≤ Φ n),
      Filter.limsup
        (fun n : ℕ ↦ (((n : ℝ) ^ (1 / p - 1) / Φ n : ℝ) : EReal)) Filter.atTop = ⊤ →
      ∃ f₀ : VilenkinMartingale m, MemMartingaleHp m f₀ p ∧ f₀.IsRealValued ∧ f₀.IsZeroMean ∧
        Filter.limsup
          (fun n : ℕ ↦ ((‖vilenkinMartingaleFourierCoeff m f₀ n‖ / Φ n : ℝ) : EReal))
          Filter.atTop = ⊤) :=
  ⟨fun _ hf ↦ ⟨fun _ hn ↦ norm_vilenkinMartingaleFourierCoeff_le_rpow hp0 hp1 hf hn,
    fun n ↦ norm_vilenkinMartingaleFourierCoeff_le_succ_rpow hp0 hp1 hf n⟩,
   fun _ hΦ_mono hΦ_nonneg hlim ↦
     exists_memMartingaleHp_limsup_ereal_vilenkinFourierCoeff_div_eq_top hp0 hp1 hΦ_mono
       hΦ_nonneg hlim⟩

end

end Papers.arxiv_1410_7075
