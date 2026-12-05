module

/- Source paper provenance (adapted work):
Adapted (AI-generated Lean 4 formalization) from: George Tephnadze, "On the maximal operators of
Riesz logarithmic means of Vilenkin-Fourier series", arXiv:1410.7975 (v1),
https://arxiv.org/abs/1410.7975. Dedicated to the public domain under the Creative Commons Public
Domain Dedication (CC-PDDC, https://creativecommons.org/licenses/publicdomain/), provided without
warranties. Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Analysis.Vilenkin.MaximalFejer
public import Papers.arxiv_1410_7975.Kernels

/-!
# Atomic Characterization and Boundedness of Maximal Riesz Logarithmic Operators

Partial-sum atomic characterization of the Vilenkin martingale Hardy spaces $H_p(G_m)$
($0 < p \le 1$), weak-type $(H_{1/2}(G_m), L_{1/2, \infty}(G_m))$ boundedness of $R^*$, critical
$(H_{1/2}(G_m), L_{1/2}(G_m))$ boundedness of $\widetilde{R}^*$, and subcritical
$(H_p(G_m), L_p(G_m))$ boundedness of $\widetilde{R}_p^*$ ($0 < p < 1 / 2$) on bounded Vilenkin
groups $G_m = \prod_{k \in \mathbb{N}} \mathbb{Z}_{m_k}$ ($2 \le m_k \le B$) for
`arXiv:1410.7975v1`.

## Main declarations

* `Papers.«arxiv-1410.7975».vilenkinAtomicPartialSumNorms`,
  `Papers.«arxiv-1410.7975».exists_isSimpleVilenkinAtom_partialSum_of_memVilenkinHardy`,
  `Papers.«arxiv-1410.7975».exists_real_isSimpleVilenkinAtom_partialSum_of_memVilenkinHardy`,
  `Papers.«arxiv-1410.7975».memVilenkinHardy_iff_exists_isSimpleVilenkinAtom_partialSum`,
  `Papers.«arxiv-1410.7975».memVilenkinHardy_iff_exists_real_isSimpleVilenkinAtom_partialSum`,
  `Papers.«arxiv-1410.7975».vilenkinHardyNorm_le_sInf_vilenkinAtomicPartialSumNorms`,
  `Papers.«arxiv-1410.7975».sInf_vilenkinAtomicPartialSumNorms_le`: partial-sum atomic
  decomposition of $H_p(G_m)$ ($0 < p \le 1$), real-valued refinement, and infimum quasi-norm
  equivalence.
* `Papers.«arxiv-1410.7975».mul_vilenkinMeasure_vilenkinMartingaleRieszLogMax_gt_le`,
  `Papers.«arxiv-1410.7975».eLorentzNorm_vilenkinMartingaleRieszLogMax_le`,
  `Papers.«arxiv-1410.7975».memLorentz_vilenkinMartingaleRieszLogMax`,
  `Papers.«arxiv-1410.7975».exists_eLorentzNorm_vilenkinMartingaleRieszLogMax_le`:
  weak-type $(H_{1/2}(G_m), L_{1/2, \infty}(G_m))$ boundedness of $R^*$.
* `Papers.«arxiv-1410.7975».vilenkinWeightedRieszLogConst`,
  `Papers.«arxiv-1410.7975».eLpNorm_vilenkinWeightedRieszLogMax_le`,
  `Papers.«arxiv-1410.7975».memLp_vilenkinWeightedRieszLogMax`,
  `Papers.«arxiv-1410.7975».exists_eLpNorm_vilenkinWeightedRieszLogMax_le`:
  strong $(H_{1/2}(G_m), L_{1/2}(G_m))$ boundedness of $\widetilde{R}^*$.
* `Papers.«arxiv-1410.7975».vilenkinSubcritRieszLogConst`,
  `Papers.«arxiv-1410.7975».eLpNorm_vilenkinSubcritRieszLogMax_le`,
  `Papers.«arxiv-1410.7975».memLp_vilenkinSubcritRieszLogMax`,
  `Papers.«arxiv-1410.7975».exists_eLpNorm_vilenkinSubcritRieszLogMax_le`:
  strong $(H_p(G_m), L_p(G_m))$ boundedness of $\widetilde{R}_p^*$ ($0 < p < 1 / 2$).

## Source correspondence

* `arXiv:1410.7975v1`, Section 4, Lemma 1 (Equation (7), lines 441–460): Section 1 declarations.
* `arXiv:1410.7975v1`, Section 3, Theorem 1 (lines 384–387) & Section 5 (Equations (10)–(11),
  lines 546–560): Section 2.
* `arXiv:1410.7975v1`, Section 3, Theorem 2(a) (lines 395–398) & Section 5 (Equations (12)–(15),
  lines 561–633): Section 4 declarations.
* `arXiv:1410.7975v1`, Section 3, Theorem 3(a) (lines 416–420) & Section 5 (Equations (23)–(25),
  lines 753–817): Section 5 declarations.

## Formalization Notes

* Section 4, Lemma 1 (Equation (7)): Section 2 (lines 375–380) defines a $p$-atom with
  $\int_I a \, d\mu = 0$, whereas Lemma 1 characterizes all $f \in H_p(G_m)$ ($0 < p \le 1$) via
  $\sum_{k=0}^\infty \mu_k S_{M_n} a_k = f^{(n)}$. Since
  $S_{M_0} a_k = S_1 a_k = \int_{G_m} a_k \, d\mu = 0$ for every mean-zero $p$-atom $a_k$,
  martingales with nonzero initial expectation require adjoining the constant simple atom
  $a \equiv 1$ (`IsSimpleVilenkinAtom`).
-/

@[expose] public section

namespace Papers.arxiv_1410_7975

open VilenkinHarmonic MeasureTheory Measure Set Finset Filter
open scoped BigOperators ENNReal NNReal Topology Function

/-! ### 1. Partial-Sum Atomic Characterization of $H_p(G_m)$ -/

/-- The set of $\ell^p$ quasi-norms `(∑' k, ‖μseq k‖ ^ p) ^ (1 / p)` over all representations of
`f` as a pointwise series `f n x = ∑' k, μseq k * S_{M_n}(a_k)(x)` of simple Vilenkin `p`-atoms. -/
def vilenkinAtomicPartialSumNorms (m : ℕ → ℕ) (p : ℝ) (f : ℕ → VilenkinGroup m → ℂ) : Set ℝ :=
  {r : ℝ | ∃ (a : ℕ → VilenkinGroup m → ℂ) (μseq : ℕ → ℂ),
    (∀ k, IsSimpleVilenkinAtom m p (a k)) ∧ Summable (fun k ↦ ‖μseq k‖ ^ p) ∧
    (∀ n x, f n x = ∑' k, μseq k * vilenkinPartialSum m (vilenkinModulus m n) (a k) x) ∧
    r = (∑' k, ‖μseq k‖ ^ p) ^ (1 / p)}

theorem vilenkinAtomicPartialSumNorms_def (m : ℕ → ℕ) (p : ℝ) (f : ℕ → VilenkinGroup m → ℂ) :
    vilenkinAtomicPartialSumNorms m p f = {r : ℝ | ∃ (a : ℕ → VilenkinGroup m → ℂ) (μseq : ℕ → ℂ),
      (∀ k, IsSimpleVilenkinAtom m p (a k)) ∧ Summable (fun k ↦ ‖μseq k‖ ^ p) ∧
      (∀ n x, f n x = ∑' k, μseq k * vilenkinPartialSum m (vilenkinModulus m n) (a k) x) ∧
      r = (∑' k, ‖μseq k‖ ^ p) ^ (1 / p)} := rfl

@[simp, grind =] theorem mem_vilenkinAtomicPartialSumNorms_iff {m : ℕ → ℕ} {p : ℝ}
    {f : ℕ → VilenkinGroup m → ℂ} {r : ℝ} :
    r ∈ vilenkinAtomicPartialSumNorms m p f ↔
      ∃ (a : ℕ → VilenkinGroup m → ℂ) (μseq : ℕ → ℂ),
        (∀ k, IsSimpleVilenkinAtom m p (a k)) ∧ Summable (fun k ↦ ‖μseq k‖ ^ p) ∧
        (∀ n x, f n x = ∑' k, μseq k * vilenkinPartialSum m (vilenkinModulus m n) (a k) x) ∧
        r = (∑' k, ‖μseq k‖ ^ p) ^ (1 / p) := Iff.rfl

/-- `vilenkinAtomicPartialSumNorms m p f` is bounded below by `0`. -/
theorem bddBelow_vilenkinAtomicPartialSumNorms (m : ℕ → ℕ) (p : ℝ)
    (f : ℕ → VilenkinGroup m → ℂ) : BddBelow (vilenkinAtomicPartialSumNorms m p f) := by
  refine ⟨0, ?_⟩; rintro r ⟨_, _, _, _, _, rfl⟩
  exact Real.rpow_nonneg (tsum_nonneg fun _ ↦ by positivity) _

section AtomicPartialSum

variable {m : ℕ → ℕ} {B : ℕ} (hm : ∀ k, 2 ≤ m k) (hB : ∀ k, m k ≤ B)
variable {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
include hm hB hp₀ hp₁

/-- Every martingale `f ∈ H_p(G_m)` (`0 < p ≤ 1`, `2 ≤ m k ≤ B`) decomposes as a pointwise series
`f n x = ∑' k, μseq k * S_{M_n}(a k)(x)` of simple Vilenkin `p`-atoms with explicit $\ell^p$
quasi-norm bound `≤ vilenkinAtomicConst p B * vilenkinHardyNorm m p f`. -/
theorem exists_isSimpleVilenkinAtom_partialSum_of_memVilenkinHardy
    {f : ℕ → VilenkinGroup m → ℂ} (hf : MemVilenkinHardy m p f) :
    ∃ (a : ℕ → VilenkinGroup m → ℂ) (μseq : ℕ → ℂ),
      (∀ k, IsSimpleVilenkinAtom m p (a k)) ∧ Summable (fun k ↦ ‖μseq k‖ ^ p) ∧
      (∑' k, ‖μseq k‖ ^ p) ^ (1 / p) ≤ vilenkinAtomicConst p B * vilenkinHardyNorm m p f ∧
      ∀ n x, f n x = ∑' k, μseq k * vilenkinPartialSum m (vilenkinModulus m n) (a k) x := by
  have : ∀ k, NeZero (m k) := fun k ↦ ⟨by have := hm k; omega⟩
  obtain ⟨a, μseq, ha, hμ, hbound, hrep⟩ :=
    exists_isSimpleVilenkinAtom_tsum_of_memVilenkinHardy hm hB hp₀ hp₁ hf
  refine ⟨a, μseq, ha, hμ, hbound, fun n x ↦ (hrep n x).trans (tsum_congr fun k ↦ ?_)⟩
  rw [vilenkinPartialSum_vilenkinModulus_eq_vilenkinIntervalAvg n (ha k).integrable x]

/-- Every real-valued martingale `f ∈ H_p(G_m)` (`0 < p ≤ 1`, `2 ≤ m k ≤ B`, `(f n x).im = 0`)
decomposes as `f n x = ∑' k, (μseq k : ℂ) * S_{M_n}(a k)(x)` with real-valued simple Vilenkin
`p`-atoms and real scalars `μseq : ℕ → ℝ`. -/
theorem exists_real_isSimpleVilenkinAtom_partialSum_of_memVilenkinHardy
    {f : ℕ → VilenkinGroup m → ℂ} (hf : MemVilenkinHardy m p f) (hre : ∀ n x, (f n x).im = 0) :
    ∃ (a : ℕ → VilenkinGroup m → ℂ) (μseq : ℕ → ℝ),
      (∀ k, IsSimpleVilenkinAtom m p (a k)) ∧ (∀ k x, (a k x).im = 0) ∧
      Summable (fun k ↦ |μseq k| ^ p) ∧
      (∑' k, |μseq k| ^ p) ^ (1 / p) ≤ vilenkinAtomicConst p B * vilenkinHardyNorm m p f ∧
      ∀ n x, f n x = ∑' k, (μseq k : ℂ) * vilenkinPartialSum m (vilenkinModulus m n) (a k) x := by
  have : ∀ k, NeZero (m k) := fun k ↦ ⟨by have := hm k; omega⟩
  obtain ⟨a, μseq, ha, ha_im, hμ, hbound, hrep⟩ :=
    exists_real_isSimpleVilenkinAtom_tsum_of_memVilenkinHardy hm hB hp₀ hp₁ hf hre
  refine ⟨a, μseq, ha, ha_im, hμ, hbound, fun n x ↦ (hrep n x).trans (tsum_congr fun k ↦ ?_)⟩
  rw [vilenkinPartialSum_vilenkinModulus_eq_vilenkinIntervalAvg n (ha k).integrable x]

/-- **Partial-sum atomic characterization of $H_p(G_m)$**:
for a bounded Vilenkin sequence (`2 ≤ m k ≤ B`) and `0 < p ≤ 1`, a sequence `f` belongs to
`MemVilenkinHardy m p` if and only if there exist simple Vilenkin `p`-atoms `a k` and an $\ell^p$
coefficient sequence `μseq` such that `f n x = ∑' k, μseq k * S_{M_n}(a k)(x)` for all `n, x`. -/
theorem memVilenkinHardy_iff_exists_isSimpleVilenkinAtom_partialSum
    {f : ℕ → VilenkinGroup m → ℂ} :
    MemVilenkinHardy m p f ↔
      ∃ (a : ℕ → VilenkinGroup m → ℂ) (μseq : ℕ → ℂ),
        (∀ k, IsSimpleVilenkinAtom m p (a k)) ∧ Summable (fun k ↦ ‖μseq k‖ ^ p) ∧
        ∀ n x, f n x = ∑' k, μseq k * vilenkinPartialSum m (vilenkinModulus m n) (a k) x := by
  have : ∀ k, NeZero (m k) := fun k ↦ ⟨by have := hm k; omega⟩
  rw [memVilenkinHardy_iff_exists_isSimpleVilenkinAtom_tsum hm hB hp₀ hp₁]
  refine exists_congr fun a ↦ exists_congr fun μseq ↦ and_congr_right fun ha ↦
    and_congr_right fun _ ↦ forall₂_congr fun n x ↦ ?_
  have hcongr : (∑' k, μseq k * vilenkinIntervalAvg m n (a k) x) =
      ∑' k, μseq k * vilenkinPartialSum m (vilenkinModulus m n) (a k) x :=
    tsum_congr fun k ↦ by
      rw [vilenkinPartialSum_vilenkinModulus_eq_vilenkinIntervalAvg n (ha k).integrable x]
  rw [hcongr]

/-- **Real-valued partial-sum atomic characterization of $H_p(G_m)$**:
for a bounded Vilenkin sequence (`2 ≤ m k ≤ B`), `0 < p ≤ 1`, and a real-valued sequence `f`
(`∀ n x, (f n x).im = 0`), `MemVilenkinHardy m p f` holds if and only if `f` admits a pointwise
modulus-partial-sum series of real-valued simple Vilenkin `p`-atoms with real $\ell^p$ weights. -/
theorem memVilenkinHardy_iff_exists_real_isSimpleVilenkinAtom_partialSum
    {f : ℕ → VilenkinGroup m → ℂ} (hre : ∀ n x, (f n x).im = 0) :
    MemVilenkinHardy m p f ↔
      ∃ (a : ℕ → VilenkinGroup m → ℂ) (μseq : ℕ → ℝ),
        (∀ k, IsSimpleVilenkinAtom m p (a k)) ∧ (∀ k x, (a k x).im = 0) ∧
        Summable (fun k ↦ |μseq k| ^ p) ∧
        ∀ n x, f n x = ∑' k, (μseq k : ℂ) * vilenkinPartialSum m (vilenkinModulus m n) (a k) x := by
  refine ⟨fun hf ↦ ?_, fun ⟨a, μseq, ha, _, hμ, hrep⟩ ↦ ?_⟩
  · obtain ⟨a, μseq, ha, ha_im, hμ, _, hrep⟩ :=
      exists_real_isSimpleVilenkinAtom_partialSum_of_memVilenkinHardy hm hB hp₀ hp₁ hf hre
    exact ⟨a, μseq, ha, ha_im, hμ, hrep⟩
  · rw [memVilenkinHardy_iff_exists_isSimpleVilenkinAtom_partialSum hm hB hp₀ hp₁]
    exact ⟨a, fun k ↦ (μseq k : ℂ), ha,
      by simpa only [Complex.norm_real, Real.norm_eq_abs] using hμ, hrep⟩

/-- For every `f ∈ H_p(G_m)` (`0 < p ≤ 1`, `2 ≤ m k ≤ B`), `vilenkinAtomicPartialSumNorms m p f`
is nonempty. -/
theorem nonempty_vilenkinAtomicPartialSumNorms {f : ℕ → VilenkinGroup m → ℂ}
    (hf : MemVilenkinHardy m p f) : (vilenkinAtomicPartialSumNorms m p f).Nonempty := by
  obtain ⟨a, μseq, ha, hμ, _, hrep⟩ :=
    exists_isSimpleVilenkinAtom_partialSum_of_memVilenkinHardy hm hB hp₀ hp₁ hf
  exact ⟨(∑' k, ‖μseq k‖ ^ p) ^ (1 / p), a, μseq, ha, hμ, hrep, rfl⟩

/-- Lower atomic quasi-norm equivalence bound:
`vilenkinHardyNorm m p f ≤ sInf (vilenkinAtomicPartialSumNorms m p f)` for `f ∈ H_p(G_m)`. -/
theorem vilenkinHardyNorm_le_sInf_vilenkinAtomicPartialSumNorms {f : ℕ → VilenkinGroup m → ℂ}
    (hf : MemVilenkinHardy m p f) :
    vilenkinHardyNorm m p f ≤ sInf (vilenkinAtomicPartialSumNorms m p f) := by
  have : ∀ k, NeZero (m k) := fun k ↦ ⟨by have := hm k; omega⟩
  refine le_csInf (nonempty_vilenkinAtomicPartialSumNorms hm hB hp₀ hp₁ hf) ?_
  rintro r ⟨a, μseq, ha, hμ, hrep, rfl⟩
  have hf_eq : f = fun n x ↦ ∑' k, μseq k * vilenkinIntervalAvg m n (a k) x := by
    ext n x; exact (hrep n x).trans (tsum_congr fun k ↦ by
      rw [vilenkinPartialSum_vilenkinModulus_eq_vilenkinIntervalAvg n (ha k).integrable x])
  rw [hf_eq]; exact vilenkinHardyNorm_tsum_vilenkinIntervalAvg_le m hp₀ hp₁ hμ ha

/-- Upper atomic quasi-norm equivalence bound:
`sInf (vilenkinAtomicPartialSumNorms m p f) ≤ vilenkinAtomicConst p B * vilenkinHardyNorm m p f`
for `f ∈ H_p(G_m)`. -/
theorem sInf_vilenkinAtomicPartialSumNorms_le {f : ℕ → VilenkinGroup m → ℂ}
    (hf : MemVilenkinHardy m p f) :
    sInf (vilenkinAtomicPartialSumNorms m p f) ≤
      vilenkinAtomicConst p B * vilenkinHardyNorm m p f := by
  obtain ⟨a, μseq, ha, hμ, hbound, hrep⟩ :=
    exists_isSimpleVilenkinAtom_partialSum_of_memVilenkinHardy hm hB hp₀ hp₁ hf
  exact (csInf_le (bddBelow_vilenkinAtomicPartialSumNorms m p f)
    ⟨a, μseq, ha, hμ, hrep, rfl⟩).trans hbound

end AtomicPartialSum

/-! ### 2. Weak-Type $(H_{1/2}, L_{1/2, \infty})$ Boundedness of $R^*$ -/

section WeakTypeHalf

variable {m : ℕ → ℕ} {B : ℕ} (hm : ∀ k, 2 ≤ m k) (hB : ∀ k, m k ≤ B)
include hm hB

/-- **Weak-type $(H_{1/2}, L_{1/2, \infty})$ tail inequality for $R^*$**:
for every martingale `f ∈ H_{1/2}(G_m)` on a bounded Vilenkin group (`2 ≤ m k ≤ B`) and every
`t > 0`, `t ^ (1 / 2) * μ {x | t < R^* f(x)} ≤ 2 ^ (1 / 2) * C_W(B) * ‖f‖_{H_{1/2}} ^ (1 / 2)`. -/
theorem mul_vilenkinMeasure_vilenkinMartingaleRieszLogMax_gt_le
    {f : ℕ → VilenkinGroup m → ℂ} (hf : MemVilenkinHardy m (1 / 2) f) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (t ^ (1 / 2 : ℝ)) *
        vilenkinMeasure m {x | ENNReal.ofReal t < vilenkinMartingaleRieszLogMax m f x} ≤
      ENNReal.ofReal ((2 : ℝ) ^ (1 / 2 : ℝ) * vilenkinWeiszFejerConst B) *
        eVilenkinHardyNorm m (1 / 2) f ^ (1 / 2 : ℝ) := by
  have hsub : {x | ENNReal.ofReal t < vilenkinMartingaleRieszLogMax m f x} ⊆
      {x | ENNReal.ofReal (t / 2) < vilenkinMartingaleFejerMax m f x} := fun x hx ↦ by
    have hdom := hx.trans_le (vilenkinMartingaleRieszLogMax_le_two_mul_fejerMax m f x)
    have hrew : ENNReal.ofReal t = ENNReal.ofReal 2 * ENNReal.ofReal (t / 2) := by
      rw [← ENNReal.ofReal_mul zero_le_two, mul_div_cancel₀ _ two_ne_zero]
    rw [hrew, ENNReal.ofReal_ofNat] at hdom
    exact (ENNReal.mul_lt_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).mp hdom
  have hfej := mul_vilenkinMeasure_vilenkinMartingaleFejerMax_gt_le hm hB hf (half_pos ht)
  have hsplit : ENNReal.ofReal (t ^ (1 / 2 : ℝ)) =
      ENNReal.ofReal ((2 : ℝ) ^ (1 / 2 : ℝ)) * ENNReal.ofReal ((t / 2) ^ (1 / 2 : ℝ)) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow zero_le_two (half_pos ht).le,
      mul_div_cancel₀ _ two_ne_zero]
  calc ENNReal.ofReal (t ^ (1 / 2 : ℝ)) *
        vilenkinMeasure m {x | ENNReal.ofReal t < vilenkinMartingaleRieszLogMax m f x}
      ≤ ENNReal.ofReal ((2 : ℝ) ^ (1 / 2 : ℝ)) *
          (ENNReal.ofReal ((t / 2) ^ (1 / 2 : ℝ)) *
            vilenkinMeasure m {x | ENNReal.ofReal (t / 2) < vilenkinMartingaleFejerMax m f x}) := by
        rw [hsplit, mul_assoc]; exact mul_le_mul_right (mul_le_mul_right (measure_mono hsub) _) _
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (1 / 2 : ℝ) * vilenkinWeiszFejerConst B) *
          eVilenkinHardyNorm m (1 / 2) f ^ (1 / 2 : ℝ) := by
        rw [ENNReal.ofReal_mul (by positivity), mul_assoc]; exact mul_le_mul_right hfej _

/-- **Lorentz $(1/2, \infty)$ quasi-norm bound for $R^*$**:
for every martingale `f ∈ H_{1/2}(G_m)` on a bounded Vilenkin group (`2 ≤ m k ≤ B`),
`eLorentzNorm (R^* f) (1 / 2) ∞ μ ≤ (2 * C_W(B) ^ 2) * eVilenkinHardyNorm m (1 / 2) f`. -/
theorem eLorentzNorm_vilenkinMartingaleRieszLogMax_le
    {f : ℕ → VilenkinGroup m → ℂ} (hf : MemVilenkinHardy m (1 / 2) f) :
    eLorentzNorm (vilenkinMartingaleRieszLogMax m f) (ENNReal.ofReal (1 / 2)) ∞
        (vilenkinMeasure m) ≤
      ENNReal.ofReal (2 * vilenkinWeiszFejerConst B ^ 2) * eVilenkinHardyNorm m (1 / 2) f := by
  have hp0 : ENNReal.ofReal (1 / 2 : ℝ) ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hexp : ((ENNReal.ofReal (1 / 2 : ℝ))⁻¹).toReal = 2 := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  rw [eLorentzNorm_top_right_eq_iSup_meas_lt _ hp0 ENNReal.ofReal_ne_top, hexp]
  simp_rw [eNorm_eq_self]; refine iSup₂_le fun t (ht : 0 < t) ↦ ?_
  have hsq := ENNReal.rpow_le_rpow
    (mul_vilenkinMeasure_vilenkinMartingaleRieszLogMax_gt_le hm hB hf ht) zero_le_two
  have hc_pos : 0 < (2 : ℝ) ^ (1 / 2 : ℝ) * vilenkinWeiszFejerConst B :=
    mul_pos (by positivity) (vilenkinWeiszFejerConst_pos B)
  have hc_sq : ((2 : ℝ) ^ (1 / 2 : ℝ) * vilenkinWeiszFejerConst B) ^ (2 : ℝ) =
      2 * vilenkinWeiszFejerConst B ^ 2 := by
    rw [Real.rpow_two, mul_pow, ← Real.rpow_two ((2 : ℝ) ^ (1 / 2 : ℝ)),
      ← Real.rpow_mul zero_le_two]; norm_num
  rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
    ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos ht _), ← Real.rpow_mul ht.le,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one,
    ENNReal.ofReal_rpow_of_pos hc_pos, hc_sq,
    ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at hsq
  exact hsq

/-- **Lorentz $(1/2, \infty)$ membership of $R^* f$**:
for every martingale `f ∈ H_{1/2}(G_m)` on a bounded Vilenkin group (`2 ≤ m k ≤ B`),
`vilenkinMartingaleRieszLogMax m f` belongs to `L_{1/2, ∞}(G_m)`. -/
theorem memLorentz_vilenkinMartingaleRieszLogMax
    {f : ℕ → VilenkinGroup m → ℂ} (hf : MemVilenkinHardy m (1 / 2) f) :
    MemLorentz (vilenkinMartingaleRieszLogMax m f) (ENNReal.ofReal (1 / 2)) ∞
      (vilenkinMeasure m) :=
  memLorentz_iff.mpr ⟨(measurable_vilenkinMartingaleRieszLogMax m f).aestronglyMeasurable,
    (eLorentzNorm_vilenkinMartingaleRieszLogMax_le hm hB hf).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2)⟩

/-- Uniform $(H_{1/2}(G_m), L_{1/2, \infty}(G_m))$ boundedness of `vilenkinMartingaleRieszLogMax` on
any bounded Vilenkin group (`2 ≤ m k ≤ B`). -/
theorem exists_eLorentzNorm_vilenkinMartingaleRieszLogMax_le :
    ∃ C > (0 : ℝ), ∀ f : ℕ → VilenkinGroup m → ℂ, MemVilenkinHardy m (1 / 2) f →
      MemLorentz (vilenkinMartingaleRieszLogMax m f) (ENNReal.ofReal (1 / 2)) ∞
        (vilenkinMeasure m) ∧
      eLorentzNorm (vilenkinMartingaleRieszLogMax m f) (ENNReal.ofReal (1 / 2)) ∞
        (vilenkinMeasure m) ≤ ENNReal.ofReal C * eVilenkinHardyNorm m (1 / 2) f :=
  ⟨2 * vilenkinWeiszFejerConst B ^ 2, by have := vilenkinWeiszFejerConst_pos B; positivity,
    fun _ hf ↦ ⟨memLorentz_vilenkinMartingaleRieszLogMax hm hB hf,
      eLorentzNorm_vilenkinMartingaleRieszLogMax_le hm hB hf⟩⟩

end WeakTypeHalf

/-! ### 3. Geometric Shell and Atomic-Reduction Helpers -/

private lemma sum_le_ofReal_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ≥0∞} {g : ι → ℝ}
    (hg : ∀ i ∈ s, 0 ≤ g i) (h : ∀ i ∈ s, f i ≤ ENNReal.ofReal (g i)) :
    ∑ i ∈ s, f i ≤ ENNReal.ofReal (∑ i ∈ s, g i) := by
  rw [ENNReal.ofReal_sum_of_nonneg hg]; exact Finset.sum_le_sum h

private lemma sum_range_pow_le_inv_one_sub {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) (K : ℕ) :
    ∑ j ∈ Finset.range K, θ ^ j ≤ (1 - θ)⁻¹ := by
  have hsub : 0 < 1 - θ := sub_pos.mpr hθ₁
  induction K with
  | zero => simp [hsub.le]
  | succ K ih =>
    have heq : ∑ j ∈ Finset.range K, θ ^ (j + 1) = θ * ∑ j ∈ Finset.range K, θ ^ j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ pow_succ' θ _
    rw [Finset.sum_range_succ', pow_zero, heq]
    exact (add_le_add_left (mul_le_mul_of_nonneg_left ih hθ₀) 1).trans_eq
      (by field_simp [hsub.ne']; ring)

private lemma modulus_div_le_half_pow {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j) {k l : ℕ} (hkl : k ≤ l) :
    (vilenkinModulus m k : ℝ) / (vilenkinModulus m l : ℝ) ≤ (1 / 2 : ℝ) ^ (l - k) := by
  have : ∀ j, NeZero (m j) := fun j ↦ ⟨by have := hm j; omega⟩
  have hMl : (0 : ℝ) < (vilenkinModulus m l : ℝ) := Nat.cast_pos.mpr (vilenkinModulus_pos m l)
  have h2 : (2 : ℝ) ^ (l - k) * (vilenkinModulus m k : ℝ) ≤ (vilenkinModulus m l : ℝ) := by
    exact_mod_cast two_pow_sub_mul_vilenkinModulus_le hm hkl
  rw [div_le_iff₀ hMl, one_div, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]; linarith

private lemma modulus_div_rpow_le {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j) {k l : ℕ} (hkl : k ≤ l)
    {s : ℝ} (hs : 0 ≤ s) :
    ((vilenkinModulus m k : ℝ) / (vilenkinModulus m l : ℝ)) ^ s ≤
      ((1 / 2 : ℝ) ^ s) ^ (l - k) := by
  refine (Real.rpow_le_rpow (by positivity) (modulus_div_le_half_pow hm hkl) hs).trans_eq ?_
  rw [← Real.rpow_natCast ((1 / 2 : ℝ)), ← Real.rpow_mul (by positivity),
    mul_comm ((l - k : ℕ) : ℝ), Real.rpow_mul (by positivity), Real.rpow_natCast]

private lemma mul_mul_rpow_mul_inv_right {K a b : ℝ} (hK : 0 ≤ K) (ha : 0 < a) (hb : 0 < b)
    (p : ℝ) : (K * a * b) ^ p * b⁻¹ = K ^ p * (a / b) ^ (1 - p) * (a⁻¹) ^ (1 - 2 * p) := by
  rw [Real.mul_rpow (mul_nonneg hK ha.le) hb.le, Real.mul_rpow hK ha.le,
    Real.div_rpow ha.le hb.le, Real.inv_rpow ha.le, ← Real.rpow_neg ha.le,
    ← Real.rpow_neg_one b, mul_assoc (K ^ p * a ^ p), ← Real.rpow_add hb,
    div_eq_mul_inv, ← Real.rpow_neg hb.le]
  have ha_eq : a ^ p = a ^ (1 - p) * a ^ (-(1 - 2 * p)) := by
    rw [← Real.rpow_add ha]; congr 1; ring
  rw [ha_eq, show p + -1 = -(1 - p) by ring]; ring

private lemma mul_mul_rpow_mul_inv_mid {K a b : ℝ} (hK : 0 ≤ K) (ha : 0 < a) (hb : 0 < b)
    (p : ℝ) : (K * b * a) ^ p * b⁻¹ = K ^ p * b ^ (2 * p - 1) * (a / b) ^ p := by
  rw [Real.mul_rpow (mul_nonneg hK hb.le) ha.le, Real.mul_rpow hK hb.le,
    Real.div_rpow ha.le hb.le]
  have hb_eq : b ^ p * b⁻¹ = b ^ (2 * p - 1) * (b ^ p)⁻¹ := by
    rw [← Real.rpow_neg_one b, ← Real.rpow_add hb, ← Real.rpow_neg hb.le, ← Real.rpow_add hb]
    congr 1; ring
  calc K ^ p * b ^ p * a ^ p * b⁻¹ = K ^ p * (b ^ p * b⁻¹) * a ^ p := by ring
    _ = _ := by rw [hb_eq, div_eq_mul_inv]; ring

private lemma sum_Ico_const_mul_rpow_sub_le {C θ : ℝ} (hC : 0 ≤ C) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    {u : ℕ → ℝ} (k N : ℕ) (hu : ∀ l ∈ Finset.Ico (k + 1) N, u l ≤ C * θ ^ (l - k)) :
    ∑ l ∈ Finset.Ico (k + 1) N, u l ≤ C * (1 - θ)⁻¹ := by
  have himg : ∑ l ∈ Finset.Ico (k + 1) N, θ ^ (l - k) ≤ ∑ j ∈ Finset.range N, θ ^ j := by
    rw [← Finset.sum_image (f := fun j ↦ θ ^ j) (g := fun l ↦ l - k) fun a ha b hb hab ↦ by
      dsimp only at hab; have := (Finset.mem_Ico.mp ha).1; have := (Finset.mem_Ico.mp hb).1; omega]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ by
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hj
      have := (Finset.mem_Ico.mp hl).2; exact Finset.mem_range.mpr (by omega))
      fun _ _ _ ↦ pow_nonneg hθ₀ _
  refine (Finset.sum_le_sum hu).trans ?_; rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (himg.trans (sum_range_pow_le_inv_one_sub hθ₀ hθ₁ N)) hC

private lemma sum_range_const_mul_rpow_sub_le {C θ : ℝ} (hC : 0 ≤ C) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    {u : ℕ → ℝ} (N : ℕ) (hu : ∀ k ∈ Finset.range N, u k ≤ C * θ ^ (N - k)) :
    ∑ k ∈ Finset.range N, u k ≤ C * (1 - θ)⁻¹ := by
  have himg : ∑ k ∈ Finset.range N, θ ^ (N - k) ≤ ∑ j ∈ Finset.range (N + 1), θ ^ j := by
    rw [← Finset.sum_image (f := fun j ↦ θ ^ j) (g := fun k ↦ N - k) fun a ha b hb hab ↦ by
      dsimp only at hab; have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_range.mpr (by omega)) fun _ _ _ ↦ pow_nonneg hθ₀ _
  refine (Finset.sum_le_sum hu).trans ?_; rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (himg.trans (sum_range_pow_le_inv_one_sub hθ₀ hθ₁ (N + 1))) hC

private lemma setLIntegral_compl_vilenkinInterval_shift {m : ℕ → ℕ} [∀ j, NeZero (m j)]
    (N : ℕ) (z : VilenkinGroup m) {G G' : VilenkinGroup m → ℝ≥0∞}
    (hG' : Measurable G') (hshift : ∀ x, G x = G' (-z + x)) (p : ℝ) :
    ∫⁻ x in (vilenkinInterval m N z)ᶜ, G x ^ p ∂(vilenkinMeasure m) =
      ∫⁻ y in (vilenkinZeroInterval m N)ᶜ, G' y ^ p ∂(vilenkinMeasure m) := by
  have hadd : Measurable (fun x : VilenkinGroup m ↦ -z + x) :=
    Measurable.of_eval fun j ↦
      (Measurable.of_discrete (f := fun u : ZMod (m j) ↦ -z j + u)).comp (measurable_pi_apply j)
  have hpre : (fun x : VilenkinGroup m ↦ -z + x) ⁻¹' (vilenkinZeroInterval m N)ᶜ =
      (vilenkinInterval m N z)ᶜ := by
    ext x; simp only [Set.mem_preimage, Set.mem_compl_iff, vilenkinZeroInterval_def]
    have hp := Set.ext_iff.mp (preimage_add_left_vilenkinInterval m N 0 (-z)) x
    simp only [Set.mem_preimage, sub_neg_eq_add, zero_add] at hp; rw [hp]
  have hmap := setLIntegral_map (μ := vilenkinMeasure m)
    (measurableSet_vilenkinZeroInterval m N).compl (hG'.pow_const p) hadd
  rw [(measurePreserving_add_left_vilenkinMeasure m (-z)).map_eq, hpre] at hmap
  exact (setLIntegral_congr_fun (measurableSet_vilenkinInterval m N z).compl
    fun x _ ↦ by rw [hshift x]).trans hmap.symm

private lemma setLIntegral_rpow_le_of_le_on_shell {m : ℕ → ℕ} [∀ j, NeZero (m j)]
    {r : ℕ} {w : VilenkinGroup m} {G' : VilenkinGroup m → ℝ≥0∞} {U p : ℝ}
    (hp₀ : 0 < p) (hU : 0 ≤ U) (hpt : ∀ y ∈ vilenkinInterval m r w, G' y ≤ ENNReal.ofReal U) :
    ∫⁻ y in vilenkinInterval m r w, G' y ^ p ∂(vilenkinMeasure m) ≤
      ENNReal.ofReal (U ^ p * (vilenkinModulus m r : ℝ)⁻¹) := by
  have hMr_pos : (0 : ℝ) < (vilenkinModulus m r : ℝ) := Nat.cast_pos.mpr (vilenkinModulus_pos m r)
  have hpt' : ∀ y ∈ vilenkinInterval m r w, G' y ^ p ≤ ENNReal.ofReal (U ^ p) := fun y hy ↦
    (ENNReal.rpow_le_rpow (hpt y hy) hp₀.le).trans_eq (ENNReal.ofReal_rpow_of_nonneg hU hp₀.le)
  refine (setLIntegral_mono' (measurableSet_vilenkinInterval m r w) hpt').trans_eq ?_
  rw [setLIntegral_const, vilenkinMeasure_vilenkinInterval,
    ENNReal.ofReal_mul (Real.rpow_nonneg hU p), ENNReal.ofReal_inv_of_pos hMr_pos,
    ENNReal.ofReal_natCast]

private lemma setLIntegral_compl_zeroInterval_rpow_le_sum {m : ℕ → ℕ} {B N : ℕ}
    (hm : ∀ j, 2 ≤ m j) (hB : ∀ j, m j ≤ B) {p : ℝ} (hp₀ : 0 < p)
    {G' : VilenkinGroup m → ℝ≥0∞} {U₂ : ℕ → ℕ → ℝ} {U₁ : ℕ → ℝ}
    (hU₂_nn : ∀ k l, 0 ≤ U₂ k l) (hU₁_nn : ∀ k, 0 ≤ U₁ k)
    (hpt₂ : ∀ k ∈ Finset.range N, ∀ l ∈ Finset.Ico (k + 1) N,
      ∀ xk ∈ Finset.Ico 1 (m k), ∀ xl ∈ Finset.Ico 1 (m l),
      ∀ y ∈ vilenkinInterval m (l + 1)
        ((xk : ℕ) • vilenkinBasisElem m k + (xl : ℕ) • vilenkinBasisElem m l),
      G' y ≤ ENNReal.ofReal (U₂ k l))
    (hpt₁ : ∀ k ∈ Finset.range N, ∀ xk ∈ Finset.Ico 1 (m k),
      ∀ y ∈ vilenkinInterval m N ((xk : ℕ) • vilenkinBasisElem m k),
      G' y ≤ ENNReal.ofReal (U₁ k)) :
    ∫⁻ y in (vilenkinZeroInterval m N)ᶜ, G' y ^ p ∂(vilenkinMeasure m) ≤
      ENNReal.ofReal ((B : ℝ) ^ 2 *
        (∑ k ∈ Finset.range N, ∑ l ∈ Finset.Ico (k + 1) N,
          U₂ k l ^ p * (vilenkinModulus m l : ℝ)⁻¹) +
        (B : ℝ) * ∑ k ∈ Finset.range N, U₁ k ^ p * (vilenkinModulus m N : ℝ)⁻¹) := by
  have : ∀ j, NeZero (m j) := fun j ↦ ⟨by have := hm j; omega⟩
  rw [setLIntegral_compl_vilenkinZeroInterval_eq_sum]
  let w₂ : ℕ → ℕ → ℝ := fun k l ↦ U₂ k l ^ p * (vilenkinModulus m l : ℝ)⁻¹
  let w₁ : ℕ → ℝ := fun k ↦ U₁ k ^ p * (vilenkinModulus m N : ℝ)⁻¹
  have hw₂_nn : ∀ k l, 0 ≤ w₂ k l := fun k l ↦ by
    have := hU₂_nn k l; dsimp only [w₂]; positivity
  have hw₁_nn : ∀ k, 0 ≤ w₁ k := fun k ↦ by have := hU₁_nn k; dsimp only [w₁]; positivity
  have htwo : (∑ k ∈ Finset.range N, ∑ l ∈ Finset.Ico (k + 1) N,
      ∑ xk ∈ Finset.Ico 1 (m k), ∑ xl ∈ Finset.Ico 1 (m l),
        ∫⁻ y in vilenkinInterval m (l + 1)
          ((xk : ℕ) • vilenkinBasisElem m k + (xl : ℕ) • vilenkinBasisElem m l),
          G' y ^ p ∂(vilenkinMeasure m)) ≤
      ENNReal.ofReal ((B : ℝ) ^ 2 *
        ∑ k ∈ Finset.range N, ∑ l ∈ Finset.Ico (k + 1) N, w₂ k l) := by
    refine (sum_le_ofReal_sum_finset _ (fun k _ ↦ Finset.sum_nonneg fun l _ ↦
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hw₂_nn k l) fun k hk ↦
      sum_le_ofReal_sum_finset _ (fun l _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ hw₂_nn k l) fun l hl ↦
      sum_le_ofReal_sum_finset _ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hw₂_nn k l) fun xk hxk ↦
      sum_le_ofReal_sum_finset _ (fun _ _ ↦ hw₂_nn k l) fun xl hxl ↦ ?_).trans
        (ENNReal.ofReal_le_ofReal ?_)
    · refine (setLIntegral_rpow_le_of_le_on_shell hp₀ (hU₂_nn k l)
        (hpt₂ k hk l hl xk hxk xl hxl)).trans (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul_of_nonneg_left
        (inv_anti₀ (Nat.cast_pos.mpr (vilenkinModulus_pos m l))
          (by exact_mod_cast vilenkinModulus_mono m (Nat.le_succ l)))
        (Real.rpow_nonneg (hU₂_nn k l) p)
    · rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun l _ ↦ ?_
      rw [Finset.sum_const, Finset.sum_const, Nat.card_Ico, Nat.card_Ico, nsmul_eq_mul,
        nsmul_eq_mul, ← mul_assoc]
      have hmk : ((m k - 1 : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast (Nat.sub_le _ 1).trans (hB k)
      have hml : ((m l - 1 : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast (Nat.sub_le _ 1).trans (hB l)
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul hmk hml (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans_eq (sq (B : ℝ)).symm)
        (hw₂_nn k l)
  have hone : (∑ k ∈ Finset.range N, ∑ xk ∈ Finset.Ico 1 (m k),
      ∫⁻ y in vilenkinInterval m N ((xk : ℕ) • vilenkinBasisElem m k),
        G' y ^ p ∂(vilenkinMeasure m)) ≤
      ENNReal.ofReal ((B : ℝ) * ∑ k ∈ Finset.range N, w₁ k) := by
    refine (sum_le_ofReal_sum_finset _ (fun k _ ↦ Finset.sum_nonneg fun _ _ ↦ hw₁_nn k) fun k hk ↦
      sum_le_ofReal_sum_finset _ (fun _ _ ↦ hw₁_nn k) fun xk hxk ↦
        setLIntegral_rpow_le_of_le_on_shell hp₀ (hU₁_nn k) (hpt₁ k hk xk hxk)).trans
        (ENNReal.ofReal_le_ofReal ?_)
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hmk : ((m k - 1 : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast (Nat.sub_le _ 1).trans (hB k)
    exact mul_le_mul_of_nonneg_right hmk (hw₁_nn k)
  exact (add_le_add htwo hone).trans_eq (ENNReal.ofReal_add
    (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦ hw₂_nn k l))
    (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun k _ ↦ hw₁_nn k))).symm

private lemma eLpNorm_rieszRatioMax_le_of_zeroInterval_bound
    {m : ℕ → ℕ} {B : ℕ} (hm : ∀ k, 2 ≤ m k) (hB : ∀ k, m k ≤ B)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {T : (ℕ → VilenkinGroup m → ℂ) → VilenkinGroup m → ℝ≥0∞}
    (w d : ℕ → ℝ) (hw_nn : ∀ n ≥ 1, 0 ≤ w n) (hd_pos : ∀ n ≥ 1, 0 < d n)
    {W_ratio : ℝ} (hW : 0 ≤ W_ratio) (hw_le : ∀ n ≥ 1, w n / d n ≤ W_ratio)
    (hT_meas : ∀ g, Measurable (T g))
    (hT_avg : ∀ {a : VilenkinGroup m → ℂ}, Integrable a (vilenkinMeasure m) → ∀ x,
      T (fun n ↦ vilenkinIntervalAvg m n a) x =
        ⨆ (n : ℕ) (_ : 1 ≤ n),
          ENNReal.ofReal (w n) * ‖vilenkinRieszLogMean m n a x‖ₑ / ENNReal.ofReal (d n))
    (hT_sub : ∀ {f : ℕ → VilenkinGroup m → ℂ},
      Martingale f (vilenkinFiltration m) (vilenkinMeasure m) →
      ∀ (a : ℕ → VilenkinGroup m → ℂ) (μseq : ℕ → ℂ),
        (∀ j, IsSimpleVilenkinAtom m p (a j)) → Summable (fun j ↦ ‖μseq j‖ ^ p) →
        (∀ n x, f n x = ∑' j, μseq j * vilenkinIntervalAvg m n (a j) x) →
        ∀ x, T f x ≤ ∑' j, ‖μseq j‖ₑ * T (fun n ↦ vilenkinIntervalAvg m n (a j)) x)
    {A₁ S : ℝ} (hA₁ : 0 ≤ A₁) (hS : 0 ≤ S)
    (hconst_pt : ∀ x, T (fun _ _ ↦ 1) x ≤ ENNReal.ofReal A₁)
    (hzero_compl : ∀ (N : ℕ) (a' : VilenkinGroup m → ℂ),
      Integrable a' (vilenkinMeasure m) → (∀ u ∉ vilenkinZeroInterval m N, a' u = 0) →
      ∫ u in vilenkinZeroInterval m N, a' u ∂(vilenkinMeasure m) = 0 →
      (∀ u, ‖a' u‖ ≤ (vilenkinModulus m N : ℝ) ^ (1 / p)) →
      ∫⁻ y in (vilenkinZeroInterval m N)ᶜ,
        (⨆ (n : ℕ) (_ : 1 ≤ n),
          ENNReal.ofReal (w n) * ‖vilenkinRieszLogMean m n a' y‖ₑ / ENNReal.ofReal (d n)) ^ p
        ∂(vilenkinMeasure m) ≤ ENNReal.ofReal S)
    {f : ℕ → VilenkinGroup m → ℂ} (hf : MemVilenkinHardy m p f) :
    let A_on : ℝ := W_ratio * (2 * (9 / 4 * (B : ℝ) ^ 2 + 3 / 2))
    eLpNorm (T f) (ENNReal.ofReal p) (vilenkinMeasure m) ≤
      ENNReal.ofReal (max A₁ ((A_on ^ p + S) ^ (1 / p)) * vilenkinAtomicConst p B) *
        eVilenkinHardyNorm m p f := by
  intro A_on
  have : ∀ k, NeZero (m k) := fun k ↦ ⟨by have := hm k; omega⟩
  set A₀ : ℝ := S ^ (1 / p)
  have hA₀_rpow : A₀ ^ p = S := by
    dsimp only [A₀]; rw [← Real.rpow_mul hS, one_div_mul_cancel hp₀.ne', Real.rpow_one]
  refine (eLpNorm_le_of_onSupport_and_compl_atom_bound (A_on := A_on) (A₀ := A₀) (A₁ := A₁)
    hm hB hp₀ hp₁ hf (hT_meas f).aestronglyMeasurable (fun _ _ ↦ (hT_meas _).aestronglyMeasurable)
    (fun a μseq ha hμ hrep ↦ Eventually.of_forall (hT_sub hf.1 a μseq ha hμ hrep))
    (by dsimp only [A_on]; positivity) (by dsimp only [A₀]; positivity) hA₁ ?_ ?_ ?_).trans_eq
      (by rw [hA₀_rpow])
  · refine (eLpNorm_mono_eNorm (g := fun _ ↦ ENNReal.ofReal A₁)
      (hT_meas _).aestronglyMeasurable fun x ↦ ?_).trans ?_
    · rw [eNorm_eq_self, eNorm_eq_self]; exact hconst_pt x
    · rw [eLpNorm_const _ (ENNReal.ofReal_pos.mpr hp₀).ne' (NeZero.ne (vilenkinMeasure m)),
        eNorm_eq_self, measure_univ, ENNReal.one_rpow, mul_one]
  · intro a N _ hma _ _ hbdd x _
    have ha_int : Integrable a (vilenkinMeasure m) :=
      Integrable.of_bound hma.aestronglyMeasurable _ (ae_of_all _ hbdd)
    rw [hT_avg ha_int x]; refine iSup₂_le fun n hn1 ↦ ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (hw_nn n hn1),
      ← ENNReal.ofReal_div_of_pos (hd_pos n hn1)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc w n * ‖vilenkinRieszLogMean m n a x‖ / d n
        = (w n / d n) * ‖vilenkinRieszLogMean m n a x‖ := by ring
      _ ≤ W_ratio * (2 * (9 / 4 * (B : ℝ) ^ 2 + 3 / 2) * (vilenkinModulus m N : ℝ) ^ (1 / p)) :=
          mul_le_mul (hw_le n hn1) (norm_vilenkinRieszLogMean_le_of_norm_le hm hB n ha_int hbdd x)
            (norm_nonneg _) hW
      _ = A_on * (vilenkinModulus m N : ℝ) ^ (1 / p) := by dsimp only [A_on]; ring
  · intro a N z hma hsupp hmean hbdd
    have ha_int : Integrable a (vilenkinMeasure m) :=
      Integrable.of_bound hma.aestronglyMeasurable _ (ae_of_all _ hbdd)
    obtain ⟨hma', hsupp', hmean', hbdd'⟩ :=
      isMeanZeroVilenkinAtom_comp_add_of_support hma hsupp hmean hbdd
    have ha'_int : Integrable (fun u ↦ a (u + z)) (vilenkinMeasure m) :=
      Integrable.of_bound hma'.aestronglyMeasurable _ (ae_of_all _ hbdd')
    let G' : VilenkinGroup m → ℝ≥0∞ := fun y ↦
      ⨆ (n : ℕ) (_ : 1 ≤ n),
        ENNReal.ofReal (w n) * ‖vilenkinRieszLogMean m n (fun u ↦ a (u + z)) y‖ₑ /
          ENNReal.ofReal (d n)
    have hG'_meas : Measurable G' :=
      .iSup fun n ↦ .iSup fun _ ↦
        ((measurable_vilenkinRieszLogMean m n _).eNorm.const_mul _).div_const _
    have hshift : ∀ x, T (fun n ↦ vilenkinIntervalAvg m n a) x = G' (-z + x) := fun x ↦ by
      rw [hT_avg ha_int x]; refine iSup_congr fun n ↦ iSup_congr fun _ ↦ ?_
      rw [vilenkinRieszLogMean_comp_add_right n a z (-z + x)]
      have hcancel : -z + x + z = x := by abel
      rw [hcancel]
    rw [setLIntegral_compl_vilenkinInterval_shift N z hG'_meas hshift p, hA₀_rpow]
    exact hzero_compl N _ ha'_int hsupp' hmean' hbdd'

/-! ### 4. Critical $(H_{1/2}, L_{1/2})$ Boundedness of $\widetilde{R}^*$ -/

/-- Explicit $(H_{1/2}(G_m), L_{1/2}(G_m))$ operator constant for `vilenkinWeightedRieszLogMax` on
a bounded Vilenkin group with `m k ≤ B`. -/
noncomputable def vilenkinWeightedRieszLogConst (B : ℕ) : ℝ :=
  let c₀ : ℝ := 11 / 8 * (B : ℝ) ^ 2 + (B : ℝ)
  let A_on : ℝ := (Real.log 2)⁻¹ * (2 * (9 / 4 * (B : ℝ) ^ 2 + 3 / 2))
  let S₀ : ℝ := ((B : ℝ) ^ 2 * (4 * c₀ / (Real.log 2) ^ 2) ^ (1 / 2 : ℝ) +
      (B : ℝ) * (4 * c₀ / Real.log 2) ^ (1 / 2 : ℝ)) * (1 - (1 / 2 : ℝ) ^ (1 / 2 : ℝ))⁻¹
  max (Real.log 2)⁻¹ ((A_on ^ (1 / 2 : ℝ) + S₀) ^ (1 / (1 / 2 : ℝ))) *
    vilenkinAtomicConst (1 / 2) B

/-- Unfolding equation for `vilenkinWeightedRieszLogConst`. -/
theorem vilenkinWeightedRieszLogConst_def (B : ℕ) :
    vilenkinWeightedRieszLogConst B =
      let c₀ : ℝ := 11 / 8 * (B : ℝ) ^ 2 + (B : ℝ)
      let A_on : ℝ := (Real.log 2)⁻¹ * (2 * (9 / 4 * (B : ℝ) ^ 2 + 3 / 2))
      let S₀ : ℝ := ((B : ℝ) ^ 2 * (4 * c₀ / (Real.log 2) ^ 2) ^ (1 / 2 : ℝ) +
          (B : ℝ) * (4 * c₀ / Real.log 2) ^ (1 / 2 : ℝ)) * (1 - (1 / 2 : ℝ) ^ (1 / 2 : ℝ))⁻¹
      max (Real.log 2)⁻¹ ((A_on ^ (1 / 2 : ℝ) + S₀) ^ (1 / (1 / 2 : ℝ))) *
        vilenkinAtomicConst (1 / 2) B := rfl
/-- Strict positivity of `vilenkinWeightedRieszLogConst B` for every `B : ℕ`. -/
theorem vilenkinWeightedRieszLogConst_pos (B : ℕ) : 0 < vilenkinWeightedRieszLogConst B := by
  rw [vilenkinWeightedRieszLogConst_def]; dsimp only
  exact mul_pos ((inv_pos.mpr (Real.log_pos one_lt_two)).trans_le (le_max_left _ _))
    (vilenkinAtomicConst_pos (by norm_num) B)

private lemma setLIntegral_compl_weightedRieszLogMax_zeroInterval_le
    {m : ℕ → ℕ} {B N : ℕ} (hm : ∀ k, 2 ≤ m k) (hB : ∀ k, m k ≤ B)
    {a' : VilenkinGroup m → ℂ} (ha'_int : Integrable a' (vilenkinMeasure m))
    (hsupp' : ∀ u ∉ vilenkinZeroInterval m N, a' u = 0)
    (hmean' : ∫ u in vilenkinZeroInterval m N, a' u ∂(vilenkinMeasure m) = 0)
    (hbdd' : ∀ u, ‖a' u‖ ≤ (vilenkinModulus m N : ℝ) ^ (1 / (1 / 2 : ℝ))) :
    let c₀ : ℝ := 11 / 8 * (B : ℝ) ^ 2 + (B : ℝ)
    ∫⁻ y in (vilenkinZeroInterval m N)ᶜ,
        (⨆ (n : ℕ) (_ : 1 ≤ n),
          ENNReal.ofReal 1 * ‖vilenkinRieszLogMean m n a' y‖ₑ /
            ENNReal.ofReal (Real.log ((n : ℝ) + 1))) ^ (1 / 2 : ℝ) ∂(vilenkinMeasure m) ≤
      ENNReal.ofReal (((B : ℝ) ^ 2 * (4 * c₀ / (Real.log 2) ^ 2) ^ (1 / 2 : ℝ) +
        (B : ℝ) * (4 * c₀ / Real.log 2) ^ (1 / 2 : ℝ)) * (1 - (1 / 2 : ℝ) ^ (1 / 2 : ℝ))⁻¹) := by
  intro c₀
  have : ∀ j, NeZero (m j) := fun j ↦ ⟨by have := hm j; omega⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hbdd_sq : ∀ u, ‖a' u‖ ≤ (vilenkinModulus m N : ℝ) ^ 2 := fun u ↦ by
    simpa [show (1 / (1 / 2 : ℝ)) = 2 by norm_num, Real.rpow_two] using hbdd' u
  set θ : ℝ := (1 / 2 : ℝ) ^ (1 / 2 : ℝ)
  have hθ₀ : 0 ≤ θ := by positivity
  have hθ₁ : θ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  rcases eq_or_ne N 0 with rfl | hN0
  · rw [vilenkinZeroInterval_zero, Set.compl_univ, Measure.restrict_empty, lintegral_zero_measure]
    exact zero_le
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
  have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  set K₂ : ℝ := 4 * c₀ / (Real.log 2) ^ 2
  set K₁ : ℝ := 4 * c₀ / Real.log 2
  have hK₂_nn : 0 ≤ K₂ := by dsimp only [K₂, c₀]; positivity
  have hK₁_nn : 0 ≤ K₁ := by dsimp only [K₁, c₀]; positivity
  have hvanish : ∀ n ≤ vilenkinModulus m N, ∀ y, vilenkinRieszLogMean m n a' y = 0 :=
    fun n hn y ↦ vilenkinRieszLogMean_eq_zero_of_le_of_support_vilenkinInterval hn
      (by rwa [← vilenkinZeroInterval_def]) (by rwa [← vilenkinZeroInterval_def]) y
  let U₂ : ℕ → ℕ → ℝ := fun k l ↦
    (K₂ / ((N : ℝ) ^ 2)) * (vilenkinModulus m k : ℝ) * (vilenkinModulus m l : ℝ)
  let U₁ : ℕ → ℝ := fun k ↦ K₁ * (vilenkinModulus m N : ℝ) * (vilenkinModulus m k : ℝ)
  refine (setLIntegral_compl_zeroInterval_rpow_le_sum hm hB (by norm_num : (0 : ℝ) < 1 / 2)
    (U₂ := U₂) (U₁ := U₁)
    (fun _ _ ↦ by dsimp only [U₂]; positivity) (fun _ ↦ by dsimp only [U₁]; positivity)
    (fun k _ l hl xk hxk xl hxl y hy ↦ iSup₂_le fun n hn1 ↦ ?_)
    (fun k hk xk hxk y hy ↦ iSup₂_le fun n hn1 ↦ ?_)).trans (ENNReal.ofReal_le_ofReal ?_)
  · rw [ENNReal.ofReal_one, one_mul]
    rcases le_or_gt n (vilenkinModulus m N) with hn | hn
    · rw [hvanish n hn y]; simp
    · rw [← ofReal_norm, ← ENNReal.ofReal_div_of_pos
        (Real.log_pos (by linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn1]))]
      refine ENNReal.ofReal_le_ofReal ((norm_vilenkinRieszLogMean_div_log_le_of_mem_twoJump
        hm hB (Nat.lt_of_succ_le (Finset.mem_Ico.mp hl).1) (Finset.mem_Ico.mp hl).2
        (Finset.mem_Ico.mp hxk).1 (Finset.mem_Ico.mp hxk).2
        (Finset.mem_Ico.mp hxl).1 (Finset.mem_Ico.mp hxl).2
        hy ha'_int hsupp' hmean' hbdd_sq hn).trans_eq ?_)
      dsimp only [U₂, K₂, c₀]; ring
  · rw [ENNReal.ofReal_one, one_mul]
    rcases le_or_gt n (vilenkinModulus m N) with hn | hn
    · rw [hvanish n hn y]; simp
    · rw [← ofReal_norm, ← ENNReal.ofReal_div_of_pos
        (Real.log_pos (by linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn1]))]
      exact ENNReal.ofReal_le_ofReal
        ((norm_vilenkinRieszLogMean_div_log_le_of_mem_singleJump hm hB (Finset.mem_range.mp hk)
          (Finset.mem_Ico.mp hxk).1 (Finset.mem_Ico.mp hxk).2 hy ha'_int hsupp' hmean'
          hbdd_sq hn).trans (div_le_self (by positivity) (by exact_mod_cast hN1)))
  · have hsum₂ : ∑ k ∈ Finset.range N, ∑ l ∈ Finset.Ico (k + 1) N,
        U₂ k l ^ (1 / 2 : ℝ) * (vilenkinModulus m l : ℝ)⁻¹ ≤ K₂ ^ (1 / 2 : ℝ) * (1 - θ)⁻¹ := by
      have hKN : (K₂ / (N : ℝ) ^ 2) ^ (1 / 2 : ℝ) = K₂ ^ (1 / 2 : ℝ) / (N : ℝ) := by
        rw [Real.div_rpow hK₂_nn (sq_nonneg _), ← Real.rpow_two (N : ℝ),
          ← Real.rpow_mul hN_rpos.le, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
      have hinner : ∀ k ∈ Finset.range N, ∑ l ∈ Finset.Ico (k + 1) N,
          U₂ k l ^ (1 / 2 : ℝ) * (vilenkinModulus m l : ℝ)⁻¹ ≤
            (K₂ ^ (1 / 2 : ℝ) / (N : ℝ)) * (1 - θ)⁻¹ := fun k _ ↦
        sum_Ico_const_mul_rpow_sub_le (by positivity) hθ₀ hθ₁ k N fun l hl ↦ by
          rw [mul_mul_rpow_mul_inv_right (by positivity)
              (Nat.cast_pos.mpr (vilenkinModulus_pos m k))
              (Nat.cast_pos.mpr (vilenkinModulus_pos m l)) (1 / 2), hKN]
          simp only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
            show (1 : ℝ) - 2 * (1 / 2) = 0 by norm_num, Real.rpow_zero, mul_one]
          exact mul_le_mul_of_nonneg_left
            (modulus_div_rpow_le hm (Nat.lt_of_succ_le (Finset.mem_Ico.mp hl).1).le (by norm_num))
            (by positivity)
      refine (Finset.sum_le_sum hinner).trans_eq ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hN_rpos.ne']
    have hsum₁ : ∑ k ∈ Finset.range N, U₁ k ^ (1 / 2 : ℝ) * (vilenkinModulus m N : ℝ)⁻¹ ≤
        K₁ ^ (1 / 2 : ℝ) * (1 - θ)⁻¹ :=
      sum_range_const_mul_rpow_sub_le (Real.rpow_nonneg hK₁_nn _) hθ₀ hθ₁ N fun k hk ↦ by
        rw [mul_mul_rpow_mul_inv_mid hK₁_nn (Nat.cast_pos.mpr (vilenkinModulus_pos m k))
            (Nat.cast_pos.mpr (vilenkinModulus_pos m N)) (1 / 2)]
        simp only [show 2 * (1 / 2 : ℝ) - 1 = 0 by norm_num, Real.rpow_zero, mul_one]
        exact mul_le_mul_of_nonneg_left
          (modulus_div_rpow_le hm (Finset.mem_range.mp hk).le (by norm_num)) (by positivity)
    calc (B : ℝ) ^ 2 * ∑ k ∈ Finset.range N, _ + (B : ℝ) * ∑ k ∈ Finset.range N, _
        ≤ (B : ℝ) ^ 2 * (K₂ ^ (1 / 2 : ℝ) * (1 - θ)⁻¹) +
            (B : ℝ) * (K₁ ^ (1 / 2 : ℝ) * (1 - θ)⁻¹) :=
          add_le_add (mul_le_mul_of_nonneg_left hsum₂ (sq_nonneg _))
            (mul_le_mul_of_nonneg_left hsum₁ (Nat.cast_nonneg _))
      _ = _ := by ring

section CriticalHalf

variable {m : ℕ → ℕ} {B : ℕ} (hm : ∀ k, 2 ≤ m k) (hB : ∀ k, m k ≤ B)
include hm hB

/-- **Critical $(H_{1/2}, L_{1/2})$ quasi-norm bound for $\widetilde{R}^*$**:
for every martingale `f ∈ H_{1/2}(G_m)` on a bounded Vilenkin group (`2 ≤ m k ≤ B`),
`eLpNorm (R̃^* f) (1 / 2) μ ≤ vilenkinWeightedRieszLogConst B * eVilenkinHardyNorm m (1 / 2) f`. -/
theorem eLpNorm_vilenkinWeightedRieszLogMax_le
    {f : ℕ → VilenkinGroup m → ℂ} (hf : MemVilenkinHardy m (1 / 2) f) :
    eLpNorm (vilenkinWeightedRieszLogMax m f) (ENNReal.ofReal (1 / 2)) (vilenkinMeasure m) ≤
      ENNReal.ofReal (vilenkinWeightedRieszLogConst B) * eVilenkinHardyNorm m (1 / 2) f := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1sub : 0 < 1 - (1 / 2 : ℝ) ^ (1 / 2 : ℝ) :=
    sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num))
  refine (eLpNorm_rieszRatioMax_le_of_zeroInterval_bound hm hB
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (T := vilenkinWeightedRieszLogMax m) (fun _ ↦ 1) (fun n ↦ Real.log ((n : ℝ) + 1))
    (fun _ _ ↦ zero_le_one)
    (fun n hn1 ↦ Real.log_pos (by linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn1]))
    (inv_nonneg.mpr hlog2.le)
    (fun n hn1 ↦ by
      rw [one_div]; exact inv_anti₀ hlog2
        (Real.log_le_log zero_lt_two (by linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn1])))
    (measurable_vilenkinWeightedRieszLogMax m)
    (fun ha_int x ↦ by
      rw [vilenkinWeightedRieszLogMax_apply]; refine iSup_congr fun n ↦ iSup_congr fun _ ↦ ?_
      rw [ENNReal.ofReal_one, one_mul,
        vilenkinMartingaleRieszLogMean_vilenkinIntervalAvg hm n ha_int x])
    (fun hmf a μseq ha hμ hrep x ↦
      vilenkinWeightedRieszLogMax_le_tsum_of_isSimpleVilenkinAtom
        hm (by norm_num) (by norm_num) hμ ha hmf hrep x)
    (inv_nonneg.mpr hlog2.le) (by positivity)
    (fun x ↦ (vilenkinWeightedRieszLogMax_const_le hm 1 x).trans_eq <| by
      rw [eNorm_one, one_div, ENNReal.ofReal_inv_of_pos hlog2])
    (fun _ _ ha' hs' hm' hb' ↦
      setLIntegral_compl_weightedRieszLogMax_zeroInterval_le hm hB ha' hs' hm' hb')
    hf).trans_eq ?_
  rw [vilenkinWeightedRieszLogConst_def]

/-- **$L_{1/2}(G_m)$ membership of $\widetilde{R}^* f$**:
for `f ∈ H_{1/2}(G_m)` (`2 ≤ m k ≤ B`), `MemLp (R̃^* f) (ENNReal.ofReal (1 / 2)) μ`. -/
theorem memLp_vilenkinWeightedRieszLogMax {f : ℕ → VilenkinGroup m → ℂ}
    (hf : MemVilenkinHardy m (1 / 2) f) :
    MemLp (vilenkinWeightedRieszLogMax m f) (ENNReal.ofReal (1 / 2)) (vilenkinMeasure m) :=
  (eLpNorm_vilenkinWeightedRieszLogMax_le hm hB hf).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2)
/-- Uniform $(H_{1/2}(G_m), L_{1/2}(G_m))$ boundedness of `vilenkinWeightedRieszLogMax`. -/
theorem exists_eLpNorm_vilenkinWeightedRieszLogMax_le :
    ∃ C > (0 : ℝ), ∀ f : ℕ → VilenkinGroup m → ℂ, MemVilenkinHardy m (1 / 2) f →
      MemLp (vilenkinWeightedRieszLogMax m f) (ENNReal.ofReal (1 / 2)) (vilenkinMeasure m) ∧
      eLpNorm (vilenkinWeightedRieszLogMax m f) (ENNReal.ofReal (1 / 2)) (vilenkinMeasure m) ≤
        ENNReal.ofReal C * eVilenkinHardyNorm m (1 / 2) f :=
  ⟨vilenkinWeightedRieszLogConst B, vilenkinWeightedRieszLogConst_pos B, fun _ hf ↦
    ⟨memLp_vilenkinWeightedRieszLogMax hm hB hf, eLpNorm_vilenkinWeightedRieszLogMax_le hm hB hf⟩⟩
end CriticalHalf

/-! ### 5. Subcritical $(H_p, L_p)$ Boundedness of $\widetilde{R}_p^*$ ($0 < p < 1 / 2$) -/

/-- Explicit $(H_p, L_p)$ operator constant for `vilenkinSubcritRieszLogMax` (`0 < p < 1 / 2`). -/
noncomputable def vilenkinSubcritRieszLogConst (p : ℝ) (B : ℕ) : ℝ :=
  let c₁ : ℝ := 4 * (11 / 8 * (B : ℝ) ^ 2 + (B : ℝ)); let r : ℝ := 1 / p - 2
  let α : ℝ := (1 - 2 * p) / p * Real.log 2
  let A_on : ℝ := r⁻¹ * (2 * (9 / 4 * (B : ℝ) ^ 2 + 3 / 2))
  let S_p : ℝ := (B : ℝ) ^ 2 * c₁ ^ p *
      (1 - (1 / 2 : ℝ) ^ (1 - p))⁻¹ * (1 - (1 / 2 : ℝ) ^ (1 - 2 * p))⁻¹ +
      (B : ℝ) * c₁ ^ p * ((r⁻¹ + Real.log (B : ℝ)) / α) ^ p * (1 - (1 / 2 : ℝ) ^ p)⁻¹
  max r⁻¹ ((A_on ^ p + S_p) ^ (1 / p)) * vilenkinAtomicConst p B
/-- Unfolding equation for `vilenkinSubcritRieszLogConst`. -/
theorem vilenkinSubcritRieszLogConst_def (p : ℝ) (B : ℕ) :
    vilenkinSubcritRieszLogConst p B =
      let c₁ : ℝ := 4 * (11 / 8 * (B : ℝ) ^ 2 + (B : ℝ)); let r : ℝ := 1 / p - 2
      let α : ℝ := (1 - 2 * p) / p * Real.log 2
      let A_on : ℝ := r⁻¹ * (2 * (9 / 4 * (B : ℝ) ^ 2 + 3 / 2))
      let S_p : ℝ := (B : ℝ) ^ 2 * c₁ ^ p *
          (1 - (1 / 2 : ℝ) ^ (1 - p))⁻¹ * (1 - (1 / 2 : ℝ) ^ (1 - 2 * p))⁻¹ +
          (B : ℝ) * c₁ ^ p * ((r⁻¹ + Real.log (B : ℝ)) / α) ^ p * (1 - (1 / 2 : ℝ) ^ p)⁻¹
      max r⁻¹ ((A_on ^ p + S_p) ^ (1 / p)) * vilenkinAtomicConst p B := rfl
/-- Strict positivity of `vilenkinSubcritRieszLogConst p B` for `0 < p < 1 / 2`. -/
theorem vilenkinSubcritRieszLogConst_pos {p : ℝ} (hp₀ : 0 < p) (hp₂ : p < 1 / 2) (B : ℕ) :
    0 < vilenkinSubcritRieszLogConst p B := by
  rw [vilenkinSubcritRieszLogConst_def]; dsimp only
  have hr : 0 < 1 / p - 2 := by rw [sub_pos, lt_div_iff₀ hp₀]; linarith
  exact mul_pos ((inv_pos.mpr hr).trans_le (le_max_left _ _)) (vilenkinAtomicConst_pos hp₀ B)

private lemma log_div_rpow_le_inv_sub_two {p : ℝ} (hp₀ : 0 < p) (hp₂ : p < 1 / 2) (n : ℕ) :
    Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ (1 / p - 2) ≤ (1 / p - 2)⁻¹ := by
  have hr : 0 < 1 / p - 2 := by rw [sub_pos, lt_div_iff₀ hp₀]; linarith
  have hu_pos : 0 < (n : ℝ) + 1 := by positivity
  have hur_pos : 0 < ((n : ℝ) + 1) ^ (1 / p - 2) := Real.rpow_pos_of_pos hu_pos _
  rw [div_le_iff₀ hur_pos, inv_mul_eq_div, le_div_iff₀ hr, mul_comm,
    ← Real.log_rpow hu_pos (1 / p - 2)]; linarith [Real.log_le_sub_one_of_pos hur_pos]

private lemma n_rpow_mul_modulus_decay_le {m : ℕ → ℕ} {B N : ℕ}
    (hm : ∀ j, 2 ≤ m j) (hB : ∀ j, m j ≤ B) {p : ℝ} (hp₀ : 0 < p) (hp₂ : p < 1 / 2)
    (hN1 : 1 ≤ N) :
    (((1 / p - 2)⁻¹ + (N : ℝ) * Real.log (B : ℝ)) ^ p) *
      (vilenkinModulus m N : ℝ) ^ (2 * p - 1) ≤
      (((1 / p - 2)⁻¹ + Real.log (B : ℝ)) / ((1 - 2 * p) / p * Real.log 2)) ^ p := by
  have : ∀ j, NeZero (m j) := fun j ↦ ⟨by have := hm j; omega⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogB : 0 < Real.log (B : ℝ) :=
    Real.log_pos (by exact_mod_cast Nat.lt_of_lt_of_le one_lt_two ((hm 0).trans (hB 0)))
  have hr : 0 < 1 / p - 2 := by rw [sub_pos, lt_div_iff₀ hp₀]; linarith
  have h12p : 0 < 1 - 2 * p := by linarith
  set α : ℝ := (1 - 2 * p) / p * Real.log 2
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hlin : (1 / p - 2)⁻¹ + (N : ℝ) * Real.log (B : ℝ) ≤
      ((1 / p - 2)⁻¹ + Real.log (B : ℝ)) * (N : ℝ) := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    nlinarith [inv_pos.mpr hr]
  have hexp_eq : Real.exp (α * (N : ℝ)) = ((2 : ℝ) ^ N) ^ ((1 - 2 * p) / p) := by
    dsimp only [α]
    rw [show (1 - 2 * p) / p * Real.log 2 * (N : ℝ) =
      Real.log ((2 : ℝ) ^ N) * ((1 - 2 * p) / p) by rw [Real.log_pow]; ring]
    exact (Real.rpow_def_of_pos (by positivity) _).symm
  have hN_le : (N : ℝ) ≤ α⁻¹ * ((2 : ℝ) ^ N) ^ ((1 - 2 * p) / p) := by
    rw [inv_mul_eq_div, le_div_iff₀ hα_pos, mul_comm (N : ℝ) α, ← hexp_eq]
    linarith [Real.add_one_le_exp (α * (N : ℝ))]
  have hNrpow : (N : ℝ) ^ p ≤ α ^ (-p) * ((2 : ℝ) ^ N) ^ (1 - 2 * p) := by
    refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hN_le hp₀.le).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hα_pos.le,
      Real.rpow_neg hα_pos.le, ← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hp₀.ne']
  have hMN_pos : (0 : ℝ) < (vilenkinModulus m N : ℝ) := Nat.cast_pos.mpr (vilenkinModulus_pos m N)
  have hMN_decay : (vilenkinModulus m N : ℝ) ^ (2 * p - 1) ≤ (((2 : ℝ) ^ N) ^ (1 - 2 * p))⁻¹ := by
    rw [show 2 * p - 1 = -(1 - 2 * p) by ring, Real.rpow_neg hMN_pos.le]
    exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast two_pow_le_vilenkinModulus hm N) h12p.le)
  calc (((1 / p - 2)⁻¹ + (N : ℝ) * Real.log (B : ℝ)) ^ p) *
        (vilenkinModulus m N : ℝ) ^ (2 * p - 1)
      ≤ ((((1 / p - 2)⁻¹ + Real.log (B : ℝ)) ^ p) * (N : ℝ) ^ p) *
          (((2 : ℝ) ^ N) ^ (1 - 2 * p))⁻¹ := by
        rw [← Real.mul_rpow (by positivity) (Nat.cast_nonneg _)]
        exact mul_le_mul (Real.rpow_le_rpow (by positivity) hlin hp₀.le) hMN_decay
          (by positivity) (by positivity)
    _ ≤ (((1 / p - 2)⁻¹ + Real.log (B : ℝ)) ^ p) *
          ((α ^ (-p) * ((2 : ℝ) ^ N) ^ (1 - 2 * p)) * (((2 : ℝ) ^ N) ^ (1 - 2 * p))⁻¹) := by
        rw [mul_assoc]; gcongr
    _ = (((1 / p - 2)⁻¹ + Real.log (B : ℝ)) / α) ^ p := by
        have h2N_ne : (((2 : ℝ) ^ N) ^ (1 - 2 * p)) ≠ 0 := by positivity
        rw [mul_assoc (α ^ (-p)), mul_inv_cancel₀ h2N_ne, mul_one, Real.rpow_neg hα_pos.le,
          ← Real.inv_rpow hα_pos.le, ← Real.mul_rpow (by positivity) (by positivity),
          ← div_eq_mul_inv]

private lemma setLIntegral_compl_subcritRieszLogMax_zeroInterval_le
    {m : ℕ → ℕ} {B N : ℕ} (hm : ∀ k, 2 ≤ m k) (hB : ∀ k, m k ≤ B)
    {p : ℝ} (hp₀ : 0 < p) (hp₂ : p < 1 / 2)
    {a' : VilenkinGroup m → ℂ} (ha'_int : Integrable a' (vilenkinMeasure m))
    (hsupp' : ∀ u ∉ vilenkinZeroInterval m N, a' u = 0)
    (hmean' : ∫ u in vilenkinZeroInterval m N, a' u ∂(vilenkinMeasure m) = 0)
    (hbdd' : ∀ u, ‖a' u‖ ≤ (vilenkinModulus m N : ℝ) ^ (1 / p)) :
    let c₁ : ℝ := 4 * (11 / 8 * (B : ℝ) ^ 2 + (B : ℝ))
    let r : ℝ := 1 / p - 2
    let α : ℝ := (1 - 2 * p) / p * Real.log 2
    ∫⁻ y in (vilenkinZeroInterval m N)ᶜ,
        (⨆ (n : ℕ) (_ : 1 ≤ n),
          ENNReal.ofReal (Real.log ((n : ℝ) + 1)) * ‖vilenkinRieszLogMean m n a' y‖ₑ /
            ENNReal.ofReal (((n : ℝ) + 1) ^ (1 / p - 2))) ^ p ∂(vilenkinMeasure m) ≤
      ENNReal.ofReal ((B : ℝ) ^ 2 * c₁ ^ p *
        (1 - (1 / 2 : ℝ) ^ (1 - p))⁻¹ * (1 - (1 / 2 : ℝ) ^ (1 - 2 * p))⁻¹ +
        (B : ℝ) * c₁ ^ p * ((r⁻¹ + Real.log (B : ℝ)) / α) ^ p * (1 - (1 / 2 : ℝ) ^ p)⁻¹) := by
  intro c₁ r α
  have : ∀ j, NeZero (m j) := fun j ↦ ⟨by have := hm j; omega⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogB_nn : 0 ≤ Real.log (B : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.le_trans (by norm_num : 1 ≤ 2) ((hm 0).trans (hB 0)))
  have hc₁_nn : 0 ≤ c₁ := by dsimp only [c₁]; positivity
  have hr : 0 < r := by dsimp only [r]; rw [sub_pos, lt_div_iff₀ hp₀]; linarith
  have h1p : 0 < 1 - p := by linarith
  have h12p : 0 < 1 - 2 * p := by linarith
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  set θ₁ : ℝ := (1 / 2 : ℝ) ^ (1 - p); set θ₂ : ℝ := (1 / 2 : ℝ) ^ (1 - 2 * p)
  set θ₃ : ℝ := (1 / 2 : ℝ) ^ p
  have hθ₁_lt : θ₁ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) h1p
  have hθ₂_lt : θ₂ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) h12p
  have hθ₃_lt : θ₃ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hp₀
  have hsub₁ : 0 < 1 - θ₁ := sub_pos.mpr hθ₁_lt
  rcases eq_or_ne N 0 with rfl | hN0
  · rw [vilenkinZeroInterval_zero, Set.compl_univ, Measure.restrict_empty, lintegral_zero_measure]
    exact zero_le
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
  have hvanish : ∀ n ≤ vilenkinModulus m N, ∀ y, vilenkinRieszLogMean m n a' y = 0 :=
    fun n hn y ↦ vilenkinRieszLogMean_eq_zero_of_le_of_support_vilenkinInterval hn
      (by rwa [← vilenkinZeroInterval_def]) (by rwa [← vilenkinZeroInterval_def]) y
  let U₂ : ℕ → ℕ → ℝ := fun k l ↦ c₁ * (vilenkinModulus m k : ℝ) * (vilenkinModulus m l : ℝ)
  let U₁ : ℕ → ℝ := fun k ↦ (c₁ * (r⁻¹ + (N : ℝ) * Real.log (B : ℝ))) *
    (vilenkinModulus m N : ℝ) * (vilenkinModulus m k : ℝ)
  refine (setLIntegral_compl_zeroInterval_rpow_le_sum hm hB hp₀ (U₂ := U₂) (U₁ := U₁)
    (fun _ _ ↦ by dsimp only [U₂]; positivity) (fun _ ↦ by dsimp only [U₁]; positivity)
    (fun k _ l hl xk hxk xl hxl y hy ↦ iSup₂_le fun n _ ↦ ?_)
    (fun k hk xk hxk y hy ↦ iSup₂_le fun n _ ↦ ?_)).trans (ENNReal.ofReal_le_ofReal ?_)
  · rcases le_or_gt n (vilenkinModulus m N) with hn | hn
    · rw [hvanish n hn y]; simp
    · rw [← ofReal_norm,
        ← ENNReal.ofReal_mul (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])),
        ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
      exact ENNReal.ofReal_le_ofReal
        (log_mul_norm_vilenkinRieszLogMean_div_rpow_le_of_mem_twoJump hm hB hp₀ hp₂
          (Nat.lt_of_succ_le (Finset.mem_Ico.mp hl).1) (Finset.mem_Ico.mp hl).2
          (Finset.mem_Ico.mp hxk).1 (Finset.mem_Ico.mp hxk).2
          (Finset.mem_Ico.mp hxl).1 (Finset.mem_Ico.mp hxl).2
          hy ha'_int hsupp' hmean' hbdd' hn)
  · rcases le_or_gt n (vilenkinModulus m N) with hn | hn
    · rw [hvanish n hn y]; simp
    · rw [← ofReal_norm,
        ← ENNReal.ofReal_mul (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])),
        ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
      exact ENNReal.ofReal_le_ofReal
        (log_mul_norm_vilenkinRieszLogMean_div_rpow_le_of_mem_singleJump hm hB hp₀ hp₂
          (Finset.mem_range.mp hk) (Finset.mem_Ico.mp hxk).1 (Finset.mem_Ico.mp hxk).2
          hy ha'_int hsupp' hmean' hbdd' hn)
  · have hsum₂ : ∑ k ∈ Finset.range N, ∑ l ∈ Finset.Ico (k + 1) N,
        U₂ k l ^ p * (vilenkinModulus m l : ℝ)⁻¹ ≤ c₁ ^ p * (1 - θ₁)⁻¹ * (1 - θ₂)⁻¹ := by
      have hinner : ∀ k ∈ Finset.range N, ∑ l ∈ Finset.Ico (k + 1) N,
          U₂ k l ^ p * (vilenkinModulus m l : ℝ)⁻¹ ≤ c₁ ^ p * (1 - θ₁)⁻¹ * θ₂ ^ k := fun k _ ↦ by
        have hMk_decay : (((vilenkinModulus m k : ℝ)⁻¹) ^ (1 - 2 * p)) ≤ θ₂ ^ k := by
          simpa [vilenkinModulus_zero, one_div, θ₂] using
            modulus_div_rpow_le hm (Nat.zero_le k) h12p.le
        exact (sum_Ico_const_mul_rpow_sub_le (C := c₁ ^ p * θ₂ ^ k) (by positivity) (by positivity)
          hθ₁_lt k N fun l hl ↦ by
            rw [mul_mul_rpow_mul_inv_right hc₁_nn (Nat.cast_pos.mpr (vilenkinModulus_pos m k))
              (Nat.cast_pos.mpr (vilenkinModulus_pos m l)) p]
            have hkl_decay := modulus_div_rpow_le hm
              (Nat.lt_of_succ_le (Finset.mem_Ico.mp hl).1).le h1p.le
            exact (mul_le_mul (mul_le_mul_of_nonneg_left hkl_decay (by positivity)) hMk_decay
              (by positivity) (by positivity)).trans_eq (by ring)).trans_eq (by ring)
      refine (Finset.sum_le_sum hinner).trans ?_; rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_range_pow_le_inv_one_sub (by positivity) hθ₂_lt N)
        (by positivity)
    have hsum₁ : ∑ k ∈ Finset.range N, U₁ k ^ p * (vilenkinModulus m N : ℝ)⁻¹ ≤
        c₁ ^ p * (((r⁻¹ + Real.log (B : ℝ)) / α) ^ p) * (1 - θ₃)⁻¹ :=
      sum_range_const_mul_rpow_sub_le (by positivity) (by positivity) hθ₃_lt N fun k hk ↦ by
        rw [mul_mul_rpow_mul_inv_mid (by positivity) (Nat.cast_pos.mpr (vilenkinModulus_pos m k))
            (Nat.cast_pos.mpr (vilenkinModulus_pos m N)) p,
          Real.mul_rpow hc₁_nn (by positivity), mul_assoc (c₁ ^ p)]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (n_rpow_mul_modulus_decay_le hm hB hp₀ hp₂ hN1)
            (by positivity))
          (modulus_div_rpow_le hm (Finset.mem_range.mp hk).le hp₀.le)
          (by positivity) (by positivity)
    calc (B : ℝ) ^ 2 * ∑ k ∈ Finset.range N, _ + (B : ℝ) * ∑ k ∈ Finset.range N, _
        ≤ (B : ℝ) ^ 2 * (c₁ ^ p * (1 - θ₁)⁻¹ * (1 - θ₂)⁻¹) +
            (B : ℝ) * (c₁ ^ p * (((r⁻¹ + Real.log (B : ℝ)) / α) ^ p) * (1 - θ₃)⁻¹) :=
          add_le_add (mul_le_mul_of_nonneg_left hsum₂ (sq_nonneg _))
            (mul_le_mul_of_nonneg_left hsum₁ (Nat.cast_nonneg _))
      _ = _ := by ring

section Subcritical

variable {m : ℕ → ℕ} {B : ℕ} (hm : ∀ k, 2 ≤ m k) (hB : ∀ k, m k ≤ B)
variable {p : ℝ} (hp₀ : 0 < p) (hp₂ : p < 1 / 2)
include hm hB hp₀ hp₂

/-- **Subcritical $(H_p, L_p)$ quasi-norm bound for $\widetilde{R}_p^*$ ($0 < p < 1 / 2$)**:
for every martingale `f ∈ H_p(G_m)` on a bounded Vilenkin group (`2 ≤ m k ≤ B`),
`eLpNorm (R̃_p^* f) p μ ≤ vilenkinSubcritRieszLogConst p B * eVilenkinHardyNorm m p f`. -/
theorem eLpNorm_vilenkinSubcritRieszLogMax_le
    {f : ℕ → VilenkinGroup m → ℂ} (hf : MemVilenkinHardy m p f) :
    eLpNorm (vilenkinSubcritRieszLogMax m p f) (ENNReal.ofReal p) (vilenkinMeasure m) ≤
      ENNReal.ofReal (vilenkinSubcritRieszLogConst p B) * eVilenkinHardyNorm m p f := by
  have hp₁ : p ≤ 1 := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogB_nn : 0 ≤ Real.log (B : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.le_trans (by norm_num : 1 ≤ 2) ((hm 0).trans (hB 0)))
  have hr : 0 < 1 / p - 2 := by rw [sub_pos, lt_div_iff₀ hp₀]; linarith
  have h12p : 0 < 1 - 2 * p := by linarith
  have hsub₁ : 0 < 1 - (1 / 2 : ℝ) ^ (1 - p) :=
    sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith))
  have hsub₂ : 0 < 1 - (1 / 2 : ℝ) ^ (1 - 2 * p) :=
    sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) h12p)
  have hsub₃ : 0 < 1 - (1 / 2 : ℝ) ^ p :=
    sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hp₀)
  refine (eLpNorm_rieszRatioMax_le_of_zeroInterval_bound hm hB hp₀ hp₁
    (T := vilenkinSubcritRieszLogMax m p)
    (fun n ↦ Real.log ((n : ℝ) + 1)) (fun n ↦ ((n : ℝ) + 1) ^ (1 / p - 2))
    (fun n _ ↦ Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    (fun n _ ↦ Real.rpow_pos_of_pos (by positivity) _)
    (inv_nonneg.mpr hr.le) (fun n _ ↦ log_div_rpow_le_inv_sub_two hp₀ hp₂ n)
    (measurable_vilenkinSubcritRieszLogMax m p)
    (fun ha_int x ↦ by
      rw [vilenkinSubcritRieszLogMax_apply]; refine iSup_congr fun n ↦ iSup_congr fun _ ↦ ?_
      rw [vilenkinMartingaleRieszLogMean_vilenkinIntervalAvg hm n ha_int x])
    (fun hmf a μseq ha hμ hrep x ↦
      vilenkinSubcritRieszLogMax_le_tsum_of_isSimpleVilenkinAtom
        hm hp₀ hp₁ hμ ha hmf hrep p x)
    (inv_nonneg.mpr hr.le) (by positivity)
    (fun x ↦ by simpa using vilenkinSubcritRieszLogMax_const_le hm hp₀ hp₂ 1 x)
    (fun _ _ ha' hs' hm' hb' ↦
      setLIntegral_compl_subcritRieszLogMax_zeroInterval_le hm hB hp₀ hp₂ ha' hs' hm' hb')
    hf).trans_eq ?_
  rw [vilenkinSubcritRieszLogConst_def]

/-- **$L_p(G_m)$ membership of $\widetilde{R}_p^* f$ ($0 < p < 1 / 2$)**:
for `f ∈ H_p(G_m)` (`2 ≤ m k ≤ B`), `MemLp (R̃_p^* f) (ENNReal.ofReal p) μ`. -/
theorem memLp_vilenkinSubcritRieszLogMax {f : ℕ → VilenkinGroup m → ℂ}
    (hf : MemVilenkinHardy m p f) :
    MemLp (vilenkinSubcritRieszLogMax m p f) (ENNReal.ofReal p) (vilenkinMeasure m) :=
  (eLpNorm_vilenkinSubcritRieszLogMax_le hm hB hp₀ hp₂ hf).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2)
/-- Uniform $(H_p(G_m), L_p(G_m))$ boundedness of `vilenkinSubcritRieszLogMax` (`0 < p < 1 / 2`). -/
theorem exists_eLpNorm_vilenkinSubcritRieszLogMax_le :
    ∃ C > (0 : ℝ), ∀ f : ℕ → VilenkinGroup m → ℂ, MemVilenkinHardy m p f →
      MemLp (vilenkinSubcritRieszLogMax m p f) (ENNReal.ofReal p) (vilenkinMeasure m) ∧
      eLpNorm (vilenkinSubcritRieszLogMax m p f) (ENNReal.ofReal p) (vilenkinMeasure m) ≤
        ENNReal.ofReal C * eVilenkinHardyNorm m p f :=
  ⟨vilenkinSubcritRieszLogConst p B, vilenkinSubcritRieszLogConst_pos hp₀ hp₂ B, fun _ hf ↦
    ⟨memLp_vilenkinSubcritRieszLogMax hm hB hp₀ hp₂ hf,
      eLpNorm_vilenkinSubcritRieszLogMax_le hm hB hp₀ hp₂ hf⟩⟩
end Subcritical
end Papers.arxiv_1410_7975
