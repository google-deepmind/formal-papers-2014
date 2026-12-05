module

public import Papers.arxiv_1410_6416.FejerEstimates

/-!
# Weighted Fej\'er Maximal Unboundedness on $H_{1/2}(G_m)$ (`arXiv:1410.6416v1`)

This module formalizes the weighted Vilenkin--Fej\'er maximal operators, the Dirichlet difference
building blocks $g_A = D_{M_{2A+1}} - D_{M_{2A}}$ and $\tilde{g}_A = M_{2A} g_A$, the
$H_{1/2}(G_m) \to L_{1/2}(G_m)$ divergence martingale construction (Theorem 2), and the consequent
unboundedness of $\sup_{n \ge 1} |\sigma_n f| / \varphi(n)$ from $H_{1/2}(G_m)$ to $L_{1/2}(G_m)$
(Corollary 1) for every bounded Vilenkin group $G_m$ in George Tephnadze, *On The maximal
operators of Vilenkin-Fej\'er means*, `arXiv:1410.6416v1`, *Turk. J. Math.* **37** (2013),
308--318.

## Main declarations

* `Papers.«arxiv-1410.6416».phiFejerMax`, `Papers.«arxiv-1410.6416».phiFejerMaxMg`: the weighted
  maximal Vilenkin--Fej\'er operators $\sup_{n \ge 1} |\sigma_n g| / \varphi(n)$ on functions and
  martingales, with unfolding and pointwise domination lemmas.
* `Papers.«arxiv-1410.6416».diffBlock`, `Papers.«arxiv-1410.6416».scaledDiffBlock`: the Dirichlet
  difference building blocks $D_{M_{2A+1}} - D_{M_{2A}}$ and $M_{2A}(D_{M_{2A+1}} - D_{M_{2A}})$,
  their Fourier coefficients, partial sums, conditional expectations, uniform $L^{1/2}$ upper bound
  $\le 2$, exact Fej\'er identity at $q_A$, and $L^{1/2}$ lower bound $\ge (A - 1) / (2 M^3)$.
* `Papers.«arxiv-1410.6416».theorem_2_lintegral`, `Papers.«arxiv-1410.6416».theorem_2`: for any
  nondecreasing $\varphi : \mathbb{N}_+ \to [1, \infty)$ satisfying
  $\limsup_{n \to \infty} \log^2(n + 1) / \varphi(n) = \infty$, there exists a martingale
  $f \in H_{1/2}(G_m)$ such that $\sup_{n \ge 1} \|\sigma_n f / \varphi(n)\|_{L_{1/2}} = \infty$.
* `Papers.«arxiv-1410.6416».corollary_1_lintegral`, `Papers.«arxiv-1410.6416».corollary_1`:
  unboundedness of the weighted martingale maximal operator from $H_{1/2}(G_m)$ to $L_{1/2}(G_m)$
  under the same growth condition.
* `Papers.«arxiv-1410.6416».isBounded_altTwoThree`,
  `Papers.«arxiv-1410.6416».theorem_2_corollary_1_joint_nonvacuous`: intended-domain non-vacuity
  checks on the alternating radix $(2, 3, 2, 3, \dots)$ with $\varphi(n) = \log(n + 1) + 1$.

## Source correspondence

* George Tephnadze, *On The maximal operators of Vilenkin-Fej\'er means*, `arXiv:1410.6416v1`,
  *Turk. J. Math.* **37** (2013), 308--318:
  * Section 1 (Eq. (1)) and Section 3, Theorem 2:
    `Papers.«arxiv-1410.6416».theorem_2_lintegral`, `Papers.«arxiv-1410.6416».theorem_2`.
  * Section 3, Corollary 1: `Papers.«arxiv-1410.6416».corollary_1_lintegral`,
    `Papers.«arxiv-1410.6416».corollary_1`.
  * Section 5, Proof of Theorem 2 (Eqs. (14), (15), (16)):
    `Papers.«arxiv-1410.6416».diffBlock`, `Papers.«arxiv-1410.6416».scaledDiffBlock`, and their
    Fourier, partial-sum, $H_{1/2}$, and Fej\'er lower-bound lemmas.

## Formalization Notes

Two minor presentation aspects in Section 3 and the proof of Theorem 2 in `arXiv:1410.6416v1` are
handled cleanly in formalization without affecting any stated result:

* **Supremum index domain**: `main.tex` defines $\varphi : P_+ \to [1, \infty)$ on positive
  integers while writing $\sup_{n \in P}$ in the statements of Theorem 2 and Corollary 1 (and
  likewise in the weighted maximal operator). Because $\sigma_0 f = 0$, taking the supremum over
  `n : ℕ+` avoids an unspecified value $\varphi(0)$ while preserving the exact supremum.
* **Single-martingale gluing and proof typography**: the proof in `main.tex` establishes
  unboundedness of the ratio $\|\sigma_{q_{n_k}}(f_{n_k}) / \varphi(q_{n_k})\|_{L_{1/2}} /
  \|f_{n_k}\|_{H_{1/2}} \to \infty$ along the unglued block sequence
  $f_{n_k} = D_{M_{2n_k+1}} - D_{M_{2n_k}}$ (printing $\varphi(n_k)$ in place of $\varphi(q_{n_k})$
  on line 692, writing the inner sum upper bound as $m_{2l+1}$ rather than $m_{2l+1} - 1$ on lines
  676--677, and applying Lemma 2 at $l = s + 1$). Combining a rapidly sparse positive weighted
  series of the normalized blocks $\tilde{g}_{A_k} = M_{2A_k}(D_{M_{2A_k+1}} - D_{M_{2A_k}})$
  produces the single martingale $f \in H_{1/2}(G_m)$ asserted by Theorem 2, and applying
  `Papers.«arxiv-1410.6416».lemma_2` on a single disjoint cylinder
  $C_s \subseteq I_{2A}^{2s, 2(s+1)}$ for each $0 \le s < A - 1$ directly gives the linear lower
  bound in $A$.
-/

@[expose] public section

open Complex Filter Finset MeasureTheory Set Vilenkin PaperLib.Vilenkin
open scoped BigOperators ENNReal Real

namespace Papers.arxiv_1410_6416

private lemma hm_pos {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (k : ℕ) : 0 < m k :=
  lt_of_lt_of_le (by omega) (hm k)

private lemma hm_neZero {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (k : ℕ) : NeZero (m k) :=
  ⟨(hm_pos hm k).ne'⟩

/-! ### 1. Weighted Maximal Fej\'er Operators -/

/-- The weighted Vilenkin--Fej\'er maximal operator `sup_{n ≥ 1} ‖σ_n g(x)‖ / φ(n)` for a
positive-integer weight `φ : ℕ+ → ℝ`. -/
noncomputable def phiFejerMax (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (φ : ℕ+ → ℝ)
    (g : Vilenkin.Group m → ℂ) (x : Vilenkin.Group m) : ℝ≥0∞ :=
  ⨆ n : ℕ+, (‖fejerMean m hm n g x‖₊ : ℝ≥0∞) / ENNReal.ofReal (φ n)

/-- Unfolding lemma for `phiFejerMax`. -/
theorem phiFejerMax_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (φ : ℕ+ → ℝ)
    (g : Vilenkin.Group m → ℂ) (x : Vilenkin.Group m) :
    phiFejerMax m hm φ g x =
      ⨆ n : ℕ+, (‖fejerMean m hm n g x‖₊ : ℝ≥0∞) / ENNReal.ofReal (φ n) := rfl

/-- Pointwise domination of each weighted mean `‖σ_n g(x)‖ / φ(n)` by
`phiFejerMax m hm φ g x`. -/
theorem le_phiFejerMax (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (φ : ℕ+ → ℝ) (n : ℕ+)
    (g : Vilenkin.Group m → ℂ) (x : Vilenkin.Group m) :
    (‖fejerMean m hm n g x‖₊ : ℝ≥0∞) / ENNReal.ofReal (φ n) ≤
      phiFejerMax m hm φ g x :=
  le_iSup (fun k : ℕ+ ↦ (‖fejerMean m hm k g x‖₊ : ℝ≥0∞) / ENNReal.ofReal (φ k)) n

/-- The weighted martingale Vilenkin--Fej\'er maximal operator `sup_{n ≥ 1} ‖σ_n f(x)‖ / φ(n)`
for a positive-integer weight `φ : ℕ+ → ℝ`. -/
noncomputable def phiFejerMaxMg (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (φ : ℕ+ → ℝ)
    (f : ℕ → Vilenkin.Group m → ℂ) (x : Vilenkin.Group m) : ℝ≥0∞ :=
  ⨆ n : ℕ+, (‖fejerMeanMg m hm n f x‖₊ : ℝ≥0∞) / ENNReal.ofReal (φ n)

/-- Unfolding lemma for `phiFejerMaxMg`. -/
theorem phiFejerMaxMg_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (φ : ℕ+ → ℝ)
    (f : ℕ → Vilenkin.Group m → ℂ) (x : Vilenkin.Group m) :
    phiFejerMaxMg m hm φ f x =
      ⨆ n : ℕ+, (‖fejerMeanMg m hm n f x‖₊ : ℝ≥0∞) / ENNReal.ofReal (φ n) := rfl

/-- Pointwise domination of each weighted martingale mean `‖σ_n f(x)‖ / φ(n)` by
`phiFejerMaxMg m hm φ f x`. -/
theorem le_phiFejerMaxMg (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (φ : ℕ+ → ℝ) (n : ℕ+)
    (f : ℕ → Vilenkin.Group m → ℂ) (x : Vilenkin.Group m) :
    (‖fejerMeanMg m hm n f x‖₊ : ℝ≥0∞) / ENNReal.ofReal (φ n) ≤
      phiFejerMaxMg m hm φ f x :=
  le_iSup (fun k : ℕ+ ↦ (‖fejerMeanMg m hm k f x‖₊ : ℝ≥0∞) / ENNReal.ofReal (φ k)) n

/-! ### 2. Dirichlet Difference Building-Block Kernels -/

/-- The Dirichlet difference block `g_A(x) = D_{M_{2A+1}}(x) - D_{M_{2A}}(x)`. -/
noncomputable def diffBlock (m : ℕ → ℕ) (A : ℕ) (x : Vilenkin.Group m) : ℂ :=
  dirichletKernel m (radix m (2 * A + 1)) x - dirichletKernel m (radix m (2 * A)) x

/-- Unfolding lemma for `diffBlock`. -/
theorem diffBlock_def (m : ℕ → ℕ) (A : ℕ) (x : Vilenkin.Group m) :
    diffBlock m A x =
      dirichletKernel m (radix m (2 * A + 1)) x - dirichletKernel m (radix m (2 * A)) x := rfl

/-- The `H_{1/2}`-scaled Dirichlet difference block
`g̃_A(x) = M_{2A} * (D_{M_{2A+1}}(x) - D_{M_{2A}}(x))`. -/
noncomputable def scaledDiffBlock (m : ℕ → ℕ) (A : ℕ) (x : Vilenkin.Group m) : ℂ :=
  (radix m (2 * A) : ℂ) * diffBlock m A x

/-- Unfolding lemma for `scaledDiffBlock`. -/
theorem scaledDiffBlock_def (m : ℕ → ℕ) (A : ℕ) (x : Vilenkin.Group m) :
    scaledDiffBlock m A x = (radix m (2 * A) : ℂ) * diffBlock m A x := rfl

/-- Expansion of `diffBlock m A` as a sum of Vilenkin characters over `[M_{2A}, M_{2A+1})`. -/
theorem diffBlock_eq_sum_Ico {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (A : ℕ)
    (x : Vilenkin.Group m) :
    diffBlock m A x =
      ∑ i ∈ Finset.Ico (radix m (2 * A)) (radix m (2 * A + 1)), vilenkinFun m i x := by
  rw [diffBlock_def, dirichletKernel_def, dirichletKernel_def,
    ← Finset.sum_Ico_eq_sub _ (radix_le_radix (hm_pos hm) (Nat.le_succ (2 * A)))]

/-- Piecewise formula for `diffBlock m A` on `I_{2A+1}`, `I_{2A} \ I_{2A+1}`, and `(I_{2A})ᶜ`. -/
theorem diffBlock_eq_ite {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (A : ℕ) (x : Vilenkin.Group m) :
    diffBlock m A x =
      if ∀ k < 2 * A + 1, x k = 0 then
        (radix m (2 * A + 1) : ℂ) - (radix m (2 * A) : ℂ)
      else if ∀ k < 2 * A, x k = 0 then -(radix m (2 * A) : ℂ)
      else 0 := by
  rw [diffBlock_def, eq_3_ite hm (2 * A + 1) x, eq_3_ite hm (2 * A) x]
  split_ifs with h1 h0 h0'
  · rfl
  · exact absurd (fun k hk ↦ h1 k (Nat.lt_succ_of_lt hk)) h0
  · rw [zero_sub]
  · rw [sub_zero]

private lemma norm_diffBlock_cases {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (A : ℕ)
    (x : Vilenkin.Group m) :
    (x ∈ zeroCylinder m (2 * A + 1) ∧ diffBlock m A x =
      (radix m (2 * A + 1) : ℂ) - (radix m (2 * A) : ℂ)) ∨
    (x ∈ zeroCylinder m (2 * A) ∧ x ∉ zeroCylinder m (2 * A + 1) ∧
      diffBlock m A x = -(radix m (2 * A) : ℂ)) ∨
    (x ∉ zeroCylinder m (2 * A) ∧ diffBlock m A x = 0) := by
  rw [diffBlock_def]
  by_cases h1 : x ∈ zeroCylinder m (2 * A + 1)
  · exact Or.inl ⟨h1, by rw [dirichletKernel_radix_of_mem hm h1,
      dirichletKernel_radix_of_mem hm (zeroCylinder_anti (Nat.le_succ (2 * A)) h1)]⟩
  · by_cases h0 : x ∈ zeroCylinder m (2 * A)
    · exact Or.inr (Or.inl ⟨h0, h1, by rw [dirichletKernel_radix_of_notMem hm h1,
        dirichletKernel_radix_of_mem hm h0, zero_sub]⟩)
    · exact Or.inr (Or.inr ⟨h0, by rw [dirichletKernel_radix_of_notMem hm h1,
        dirichletKernel_radix_of_notMem hm h0, sub_zero]⟩)

/-- `diffBlock m A` depends only on coordinates `k < 2 * A + 1`. -/
theorem diffBlock_dependsOn {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (A : ℕ) :
    DependsOn (diffBlock m A) (Finset.range (2 * A + 1)) := fun x y hxy ↦ by
  rw [diffBlock_def, diffBlock_def,
    dependsOn_dirichletKernel hm le_rfl hxy,
    dependsOn_dirichletKernel hm (radix_le_radix (hm_pos hm) (Nat.le_succ (2 * A))) hxy]

/-- `scaledDiffBlock m A` depends only on coordinates `k < 2 * A + 1`. -/
theorem scaledDiffBlock_dependsOn {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (A : ℕ) :
    DependsOn (scaledDiffBlock m A) (Finset.range (2 * A + 1)) := fun x y hxy ↦ by
  rw [scaledDiffBlock_def, scaledDiffBlock_def, diffBlock_dependsOn hm A hxy]

/-- `scaledDiffBlock m A` is strongly measurable with respect to `ℱ_{2A+1}`. -/
theorem stronglyMeasurable_scaledDiffBlock {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (A : ℕ) :
    StronglyMeasurable[filtration m (2 * A + 1)] (scaledDiffBlock m A) :=
  stronglyMeasurable_filtration_iff.mpr (scaledDiffBlock_dependsOn hm A)

/-- `scaledDiffBlock m A` is measurable. -/
@[fun_prop]
theorem measurable_scaledDiffBlock {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (A : ℕ) :
    Measurable (scaledDiffBlock m A) :=
  measurable_of_dependsOn_range (scaledDiffBlock_dependsOn hm A)

/-- `diffBlock m A` is `haarMeasure m hm`-integrable. -/
theorem integrable_diffBlock {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (A : ℕ) :
    Integrable (diffBlock m A) (haarMeasure m hm) :=
  integrable_of_dependsOn_range hm (diffBlock_dependsOn hm A)

/-- `scaledDiffBlock m A` is `haarMeasure m hm`-integrable. -/
theorem integrable_scaledDiffBlock {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (A : ℕ) :
    Integrable (scaledDiffBlock m A) (haarMeasure m hm) :=
  integrable_of_dependsOn_range hm (scaledDiffBlock_dependsOn hm A)

/-- Uniform pointwise norm bound `‖diffBlock m A x‖ ≤ M_{2A+1}`. -/
theorem norm_diffBlock_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (A : ℕ) (x : Vilenkin.Group m) :
    ‖diffBlock m A x‖ ≤ (radix m (2 * A + 1) : ℝ) := by
  have hle : (radix m (2 * A) : ℝ) ≤ (radix m (2 * A + 1) : ℝ) :=
    Nat.cast_le.mpr (radix_le_radix (hm_pos hm) (Nat.le_succ (2 * A)))
  rcases norm_diffBlock_cases hm A x with ⟨_, heq⟩ | ⟨_, _, heq⟩ | ⟨_, heq⟩
  · rw [heq, ← Nat.cast_sub (radix_le_radix (hm_pos hm) (Nat.le_succ (2 * A))),
      Complex.norm_natCast]
    exact Nat.cast_le.mpr (Nat.sub_le _ _)
  · rw [heq, norm_neg, Complex.norm_natCast]; exact hle
  · rw [heq, norm_zero]; exact Nat.cast_nonneg _

/-- Uniform pointwise norm bound `‖scaledDiffBlock m A x‖ ≤ M_{2A} * M_{2A+1}`. -/
theorem norm_scaledDiffBlock_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (A : ℕ)
    (x : Vilenkin.Group m) :
    ‖scaledDiffBlock m A x‖ ≤ (radix m (2 * A) : ℝ) * (radix m (2 * A + 1) : ℝ) := by
  rw [scaledDiffBlock_def, norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_diffBlock_le hm A x) (Nat.cast_nonneg _)

/-- Fourier coefficients of `diffBlock m A`: `1` for `M_{2A} ≤ i < M_{2A+1}` and `0` otherwise. -/
theorem fourierCoeff_diffBlock {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (A i : ℕ) :
    fourierCoeff m hm (diffBlock m A) i =
      if radix m (2 * A) ≤ i ∧ i < radix m (2 * A + 1) then 1 else 0 := by
  rw [fourierCoeff_def]
  simp_rw [diffBlock_eq_sum_Ico hm A, Finset.sum_mul]
  rw [integral_finsetSum (Finset.Ico (radix m (2 * A)) (radix m (2 * A + 1)))
    (f := fun k x ↦ vilenkinFun m k x * star (vilenkinFun m i x)) fun k _ ↦
      ((memLp_vilenkinFun hm k 1).integrable le_rfl).mul_bdd (c := 1)
        ((continuous_star (R := ℂ)).measurable.comp
          (measurable_vilenkinFun m i)).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by simp [norm_vilenkinFun])]
  simp_rw [integral_vilenkinFun_mul_conj hm _ i, Finset.sum_ite_eq']
  simp only [Finset.mem_Ico]

/-- Partial sums `S_i (diffBlock m A)` vanish for `i ≤ M_{2A}`. -/
theorem partialSum_diffBlock_of_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {A i : ℕ}
    (hi : i ≤ radix m (2 * A)) (x : Vilenkin.Group m) :
    partialSum m hm i (diffBlock m A) x = 0 := by
  rw [partialSum_def]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hki : k < radix m (2 * A) := (Finset.mem_range.mp hk).trans_le hi
  rw [fourierCoeff_diffBlock hm A k, ite_eq_right_iff.mpr (fun h ↦ absurd h.1 (not_le_of_gt hki)),
    zero_mul]

/-- Partial sums `S_i (diffBlock m A)` equal `D_i - D_{M_{2A}}` for `M_{2A} ≤ i ≤ M_{2A+1}`. -/
theorem partialSum_diffBlock_of_mem_Ico {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {A i : ℕ}
    (hlo : radix m (2 * A) ≤ i) (hhi : i ≤ radix m (2 * A + 1)) (x : Vilenkin.Group m) :
    partialSum m hm i (diffBlock m A) x =
      dirichletKernel m i x - dirichletKernel m (radix m (2 * A)) x := by
  rw [partialSum_def, dirichletKernel_def, dirichletKernel_def,
    ← Finset.sum_Ico_eq_sub _ hlo, ← Nat.Ico_zero_eq_range,
    ← Finset.sum_Ico_consecutive _ (Nat.zero_le (radix m (2 * A))) hlo]
  have hzero : ∑ k ∈ Finset.Ico 0 (radix m (2 * A)),
      fourierCoeff m hm (diffBlock m A) k * vilenkinFun m k x = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [fourierCoeff_diffBlock hm A k,
        ite_eq_right_iff.mpr (fun h ↦ absurd h.1 (not_le_of_gt (Finset.mem_Ico.mp hk).2)),
        zero_mul]
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
  have hmem : radix m (2 * A) ≤ k ∧ k < radix m (2 * A + 1) := ⟨hk1, hk2.trans_le hhi⟩
  rw [fourierCoeff_diffBlock hm A k, ite_eq_left_iff.mpr (fun h ↦ absurd hmem h), one_mul]

/-- Partial sums `S_i (diffBlock m A)` equal `diffBlock m A` for `M_{2A+1} ≤ i`. -/
theorem partialSum_diffBlock_of_ge {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {A i : ℕ}
    (hi : radix m (2 * A + 1) ≤ i) (x : Vilenkin.Group m) :
    partialSum m hm i (diffBlock m A) x = diffBlock m A x := by
  have hle : radix m (2 * A) ≤ radix m (2 * A + 1) :=
    radix_le_radix (hm_pos hm) (Nat.le_succ (2 * A))
  rw [partialSum_def, ← Nat.Ico_zero_eq_range,
    ← Finset.sum_Ico_consecutive _ (Nat.zero_le (radix m (2 * A + 1))) hi]
  have hhi0 : ∑ k ∈ Finset.Ico (radix m (2 * A + 1)) i,
      fourierCoeff m hm (diffBlock m A) k * vilenkinFun m k x = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [fourierCoeff_diffBlock hm A k,
        ite_eq_right_iff.mpr (fun h ↦ absurd h.2 (not_lt_of_ge (Finset.mem_Ico.mp hk).1)),
        zero_mul]
  rw [hhi0, add_zero, Nat.Ico_zero_eq_range, ← partialSum_def,
    partialSum_diffBlock_of_mem_Ico hm hle le_rfl x, diffBlock_def]

/-- Conditional expectation of `scaledDiffBlock m A` with respect to `ℱ_N` vanishes for
`N ≤ 2 * A`. -/
theorem condExp_filtration_scaledDiffBlock_of_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {A N : ℕ} (hNA : N ≤ 2 * A) :
    (haarMeasure m hm)[scaledDiffBlock m A | filtration m N] =ᵐ[haarMeasure m hm] 0 := by
  have := isProbabilityMeasure_haarMeasure m hm
  refine (condExp_filtration_ae_eq hm N (integrable_scaledDiffBlock hm A)).trans ?_
  refine ae_of_all _ fun x ↦ ?_
  rw [partialSum_def]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hkN : k < radix m (2 * A) :=
    (Finset.mem_range.mp hk).trans_le (radix_le_radix (hm_pos hm) hNA)
  have hcoeff : fourierCoeff m hm (scaledDiffBlock m A) k = 0 := by
    rw [fourierCoeff_def]
    simp_rw [scaledDiffBlock_def, mul_assoc]
    rw [integral_const_mul, ← fourierCoeff_def, fourierCoeff_diffBlock hm A k,
      ite_eq_right_iff.mpr (fun h ↦ absurd h.1 (not_le_of_gt hkN)), mul_zero]
  rw [hcoeff, zero_mul]

/-- Conditional expectation of `scaledDiffBlock m A` with respect to `ℱ_N` equals itself
when `2 * A + 1 ≤ N`. -/
theorem condExp_filtration_scaledDiffBlock_of_ge {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {A N : ℕ} (hAN : 2 * A + 1 ≤ N) :
    (haarMeasure m hm)[scaledDiffBlock m A | filtration m N] =ᵐ[haarMeasure m hm]
      scaledDiffBlock m A := by
  have := isProbabilityMeasure_haarMeasure m hm
  have hsm : StronglyMeasurable[filtration m N] (scaledDiffBlock m A) :=
    (stronglyMeasurable_scaledDiffBlock hm A).mono ((filtration m).mono hAN)
  exact (condExp_of_stronglyMeasurable ((filtration m).le N) hsm
    (integrable_scaledDiffBlock hm A)).eventuallyEq

/-- Uniform `L^{1/2}` integral bound `∫⁻ x, ‖g̃_A x‖₊ ^ (1/2) dμ ≤ 2` for every Vilenkin radix
`m` and `A : ℕ`. -/
theorem lintegral_rpow_half_scaledDiffBlock_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (A : ℕ) :
    ∫⁻ x, (‖scaledDiffBlock m A x‖₊ : ℝ≥0∞) ^ (1 / 2 : ℝ) ∂(haarMeasure m hm) ≤ 2 := by
  classical
  have hle : radix m (2 * A) ≤ radix m (2 * A + 1) :=
    radix_le_radix (hm_pos hm) (Nat.le_succ (2 * A))
  have hM0_ne : (radix m (2 * A) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (radix_ne_zero (hm_pos hm) (2 * A))
  have hM1_ne : (radix m (2 * A + 1) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (radix_ne_zero (hm_pos hm) (2 * A + 1))
  rw [← lintegral_add_compl _ (measurableSet_zeroCylinder m (2 * A))]
  have hout : ∫⁻ x in (zeroCylinder m (2 * A))ᶜ,
      (‖scaledDiffBlock m A x‖₊ : ℝ≥0∞) ^ (1 / 2 : ℝ) ∂(haarMeasure m hm) = 0 := by
    have hzero : Set.EqOn
        (fun x ↦ (‖scaledDiffBlock m A x‖₊ : ℝ≥0∞) ^ (1 / 2 : ℝ))
        (fun _ ↦ 0) (zeroCylinder m (2 * A))ᶜ := fun x hx ↦ by
      dsimp only
      rcases norm_diffBlock_cases hm A x with ⟨h1, _⟩ | ⟨h0, _⟩ | ⟨_, heq⟩
      · exact absurd (zeroCylinder_anti (Nat.le_succ (2 * A)) h1) hx
      · exact absurd h0 hx
      · rw [scaledDiffBlock_def, heq, mul_zero, nnNorm_zero, ENNReal.coe_zero,
          ENNReal.zero_rpow_of_pos (by norm_num)]
    rw [setLIntegral_congr_fun (measurableSet_zeroCylinder m (2 * A)).compl hzero,
      lintegral_zero]
  rw [hout, add_zero]
  have hpart : zeroCylinder m (2 * A) =
      zeroCylinder m (2 * A + 1) ∪ (zeroCylinder m (2 * A) \ zeroCylinder m (2 * A + 1)) := by
    ext x; simp only [Set.mem_union, Set.mem_sdiff]
    exact ⟨fun hx ↦ if h : x ∈ zeroCylinder m (2 * A + 1) then Or.inl h else Or.inr ⟨hx, h⟩,
      fun h ↦ h.elim (fun h1 ↦ zeroCylinder_anti (Nat.le_succ (2 * A)) h1) And.left⟩
  have hdisj : Disjoint (zeroCylinder m (2 * A + 1))
      (zeroCylinder m (2 * A) \ zeroCylinder m (2 * A + 1)) :=
    Set.disjoint_iff.mpr fun _ ⟨h1, _, h2⟩ ↦ h2 h1
  rw [hpart, lintegral_union ((measurableSet_zeroCylinder m (2 * A)).diff
    (measurableSet_zeroCylinder m (2 * A + 1))) hdisj]
  have hp1 : ∫⁻ x in zeroCylinder m (2 * A + 1),
      (‖scaledDiffBlock m A x‖₊ : ℝ≥0∞) ^ (1 / 2 : ℝ) ∂(haarMeasure m hm) ≤ 1 := by
    have hpt : ∀ x ∈ zeroCylinder m (2 * A + 1),
        (‖scaledDiffBlock m A x‖₊ : ℝ≥0∞) ^ (1 / 2 : ℝ) ≤ (radix m (2 * A + 1) : ℝ≥0∞) :=
      fun x _ ↦ by
        have hnb : (‖scaledDiffBlock m A x‖₊ : ℝ≥0∞) ≤
            (radix m (2 * A + 1) : ℝ≥0∞) ^ (2 : ℝ) := by
          rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
          refine (ENNReal.ofReal_le_ofReal (norm_scaledDiffBlock_le hm A x)).trans ?_
          have hM1R : (radix m (2 * A) : ℝ) * (radix m (2 * A + 1) : ℝ) ≤
              (radix m (2 * A + 1) : ℝ) ^ (2 : ℕ) := by
            rw [sq]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (Nat.cast_nonneg _)
          exact (ENNReal.ofReal_le_ofReal hM1R).trans_eq (by
            rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.rpow_two])
        calc (‖scaledDiffBlock m A x‖₊ : ℝ≥0∞) ^ (1 / 2 : ℝ)
            ≤ ((radix m (2 * A + 1) : ℝ≥0∞) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
              ENNReal.rpow_le_rpow hnb (by norm_num)
          _ = (radix m (2 * A + 1) : ℝ≥0∞) := by rw [← ENNReal.rpow_mul]; norm_num
    refine (setLIntegral_mono' (measurableSet_zeroCylinder m (2 * A + 1)) hpt).trans ?_
    rw [setLIntegral_const, haarMeasure_zeroCylinder hm,
      ENNReal.mul_inv_cancel hM1_ne (ENNReal.natCast_ne_top _)]
  have hp2 : ∫⁻ x in zeroCylinder m (2 * A) \ zeroCylinder m (2 * A + 1),
      (‖scaledDiffBlock m A x‖₊ : ℝ≥0∞) ^ (1 / 2 : ℝ) ∂(haarMeasure m hm) ≤ 1 := by
    have hpt : ∀ x ∈ zeroCylinder m (2 * A) \ zeroCylinder m (2 * A + 1),
        (‖scaledDiffBlock m A x‖₊ : ℝ≥0∞) ^ (1 / 2 : ℝ) ≤ (radix m (2 * A) : ℝ≥0∞) :=
      fun x hx ↦ by
        have hdiff : diffBlock m A x = -(radix m (2 * A) : ℂ) := by
          rcases norm_diffBlock_cases hm A x with ⟨h1, _⟩ | ⟨_, _, heq⟩ | ⟨h0, _⟩
          · exact absurd h1 hx.2
          · exact heq
          · exact absurd hx.1 h0
        have hnb : (‖scaledDiffBlock m A x‖₊ : ℝ≥0∞) = (radix m (2 * A) : ℝ≥0∞) ^ (2 : ℝ) := by
          rw [scaledDiffBlock_def, hdiff, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, norm_mul,
            norm_neg, Complex.norm_natCast, ← sq, ENNReal.ofReal_pow (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast, ENNReal.rpow_two]
        rw [hnb, ← ENNReal.rpow_mul]; norm_num
    refine (setLIntegral_mono' ((measurableSet_zeroCylinder m (2 * A)).diff
      (measurableSet_zeroCylinder m (2 * A + 1))) hpt).trans ?_
    rw [setLIntegral_const]
    calc (radix m (2 * A) : ℝ≥0∞) *
          haarMeasure m hm (zeroCylinder m (2 * A) \ zeroCylinder m (2 * A + 1))
        ≤ (radix m (2 * A) : ℝ≥0∞) * haarMeasure m hm (zeroCylinder m (2 * A)) :=
          mul_le_mul_of_nonneg_left (measure_mono Set.sdiff_subset) bot_le
      _ = 1 := by
          rw [haarMeasure_zeroCylinder hm, ENNReal.mul_inv_cancel hM0_ne (ENNReal.natCast_ne_top _)]
  exact (add_le_add hp1 hp2).trans_eq (by norm_num)

/-- Exact Fej\'er mean identity for `scaledDiffBlock m A` at `n = altEvenSum m A` for `1 ≤ A`:
`σ_{q_A}(g̃_A)(x) = (M_{2A} / q_A) * ψ_{M_{2A}}(x) * (q_{A-1} * K_{q_{A-1}}(x))`. -/
theorem fejerMean_altEvenSum_scaledDiffBlock {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {A : ℕ} (hA : 1 ≤ A) (x : Vilenkin.Group m) :
    fejerMean m hm (altEvenSum m A) (scaledDiffBlock m A) x =
      ((radix m (2 * A) : ℂ) / (altEvenSum m A : ℂ)) *
        vilenkinFun m (radix m (2 * A)) x *
        ((altEvenSum m (A - 1) : ℂ) * fejerMeanKernel m (altEvenSum m (A - 1)) x) := by
  have hsmul : scaledDiffBlock m A = (radix m (2 * A) : ℂ) • diffBlock m A :=
    funext fun t ↦ scaledDiffBlock_def m A t
  rw [hsmul, fejerMean_smul]
  set qA := altEvenSum m A
  set qP := altEvenSum m (A - 1)
  have hqA_eq : qA = qP + radix m (2 * A) := by
    dsimp [qA, qP]
    conv_lhs => rw [show A = (A - 1) + 1 by omega, altEvenSum_succ,
      show 2 * (A - 1 + 1) = 2 * A by omega]
  have hqP_lt : qP < radix m (2 * A) := by
    have h3 := three_mul_sum_even_radix_lt hm A
    have hqP_def : qP = ∑ j ∈ Finset.range A, radix m (2 * j) := by
      dsimp [qP]; rw [altEvenSum_def, show A - 1 + 1 = A by omega]
    omega
  have hqA_lt : qA < radix m (2 * A + 1) := altEvenSum_lt_radix_succ hm A
  have hM2A_le : radix m (2 * A) ≤ qA := radix_le_altEvenSum m A
  have hsum_part : ∑ j ∈ Finset.range qA, partialSum m hm j (diffBlock m A) x =
      vilenkinFun m (radix m (2 * A)) x * ∑ k ∈ Finset.range qP, dirichletKernel m k x := by
    rw [← Nat.Ico_zero_eq_range,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le (radix m (2 * A))) hM2A_le]
    have hpre : ∑ j ∈ Finset.Ico 0 (radix m (2 * A)),
        partialSum m hm j (diffBlock m A) x = 0 :=
      Finset.sum_eq_zero fun j hj ↦
        partialSum_diffBlock_of_le hm (Finset.mem_Ico.mp hj).2.le x
    rw [hpre, zero_add, show qA = radix m (2 * A) + qP by rw [hqA_eq, add_comm],
      Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    have hterm : ∀ k ∈ Finset.range qP,
        partialSum m hm (radix m (2 * A) + k) (diffBlock m A) x =
          vilenkinFun m (radix m (2 * A)) x * dirichletKernel m k x := fun k hk ↦ by
      have hk_lt : k < qP := Finset.mem_range.mp hk
      have hhi : radix m (2 * A) + k ≤ radix m (2 * A + 1) := by
        have hlt : radix m (2 * A) + k < qA := by rw [hqA_eq]; omega
        exact (hlt.trans hqA_lt).le
      rw [partialSum_diffBlock_of_mem_Ico hm (by omega) hhi x,
        add_comm (radix m (2 * A)) k, dirichletKernel_add_radix hm (hk_lt.le.trans hqP_lt.le) x,
        add_sub_cancel_left]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hqP_ne : (qP : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (altEvenSum_pos m (A - 1)).ne'
  have hK : ∑ k ∈ Finset.range qP, dirichletKernel m k x =
      (qP : ℂ) * fejerMeanKernel m qP x := by
    rw [fejerMeanKernel_def, ← mul_assoc, mul_inv_cancel₀ hqP_ne, one_mul]
  rw [fejerMean_def, hsum_part, hK]; ring

/-- Norm identity for `σ_{q_A}(g̃_A)(x)` when `1 ≤ A`. -/
theorem norm_fejerMean_altEvenSum_scaledDiffBlock {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {A : ℕ} (hA : 1 ≤ A) (x : Vilenkin.Group m) :
    ‖fejerMean m hm (altEvenSum m A) (scaledDiffBlock m A) x‖ =
      ((radix m (2 * A) : ℝ) / (altEvenSum m A : ℝ)) *
        ((altEvenSum m (A - 1) : ℝ) * ‖fejerMeanKernel m (altEvenSum m (A - 1)) x‖) := by
  rw [fejerMean_altEvenSum_scaledDiffBlock hm hA x, norm_mul, norm_mul,
    norm_vilenkinFun, mul_one, norm_div, Complex.norm_natCast, Complex.norm_natCast, norm_mul,
    Complex.norm_natCast]

/-- Lower bound `((A - 1 : ℕ) : ℝ) / (2 * M^3) ≤ ∫⁻ x, ‖σ_{q_A}(g̃_A)(x)‖₊ ^ (1/2) dμ`
for every `A ≥ 2` on a bounded Vilenkin group with `∀ k, m k ≤ M`. -/
theorem lintegral_rpow_half_fejerMean_scaledDiffBlock_ge {m : ℕ → ℕ}
    (hm : ∀ k, 2 ≤ m k) {M : ℕ} (hM : ∀ k, m k ≤ M) {A : ℕ} (hA : 2 ≤ A) :
    ENNReal.ofReal (((A - 1 : ℕ) : ℝ) / (2 * (M : ℝ) ^ 3)) ≤
      ∫⁻ x, (‖fejerMean m hm (altEvenSum m A) (scaledDiffBlock m A) x‖₊ : ℝ≥0∞) ^ (1 / 2 : ℝ)
        ∂(haarMeasure m hm) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (hm_pos hm 0) (hM 0))
  have h1ne : ∀ t, (1 : ZMod (m t)) ≠ 0 := fun t h0 ↦ by
    have hv := congrArg ZMod.val h0
    rw [show (1 : ZMod (m t)) = ((1 : ℕ) : ZMod (m t)) from Nat.cast_one.symm] at hv
    have : NeZero (m t) := hm_neZero hm t
    rw [ZMod.val_natCast_of_lt (hm t), ZMod.val_zero] at hv; omega
  let C : ℕ → Set (Vilenkin.Group m) := fun s ↦
    cylinder m (2 * s + 3) (basisElem m (2 * s) + basisElem m (2 * s + 2))
  have hC_meas : ∀ s ∈ Finset.range (A - 1), MeasurableSet (C s) :=
    fun s _ ↦ measurableSet_cylinder m _ _
  have hC_disj : (Finset.range (A - 1) : Set ℕ).PairwiseDisjoint C := by
    have hdisj_lt : ∀ a b : ℕ, a < b → Disjoint (C a) (C b) := fun a b hab ↦ by
      rw [Set.disjoint_left]; intro x hxa hxb
      have ha := mem_cylinder_iff.mp hxa (2 * a) (by omega)
      have hb := mem_cylinder_iff.mp hxb (2 * a) (by omega)
      simp only [Pi.add_apply, basisElem_apply_self,
        basisElem_apply_of_ne m (by omega : 2 * a ≠ 2 * a + 2),
        basisElem_apply_of_ne m (by omega : 2 * a ≠ 2 * b),
        basisElem_apply_of_ne m (by omega : 2 * a ≠ 2 * b + 2), add_zero] at ha hb
      exact h1ne (2 * a) (ha.symm.trans hb)
    intro s₁ _ s₂ _ hne
    rcases lt_or_gt_of_ne hne with h12 | h21
    · exact hdisj_lt s₁ s₂ h12
    · exact (hdisj_lt s₂ s₁ h21).symm
  have hq_ratio : (1 / 4 : ℝ) ≤ (radix m (2 * A) : ℝ) / (altEvenSum m A : ℝ) := by
    have hqA_eq : altEvenSum m A = altEvenSum m (A - 1) + radix m (2 * A) := by
      conv_lhs => rw [show A = (A - 1) + 1 by omega, altEvenSum_succ,
        show 2 * (A - 1 + 1) = 2 * A by omega]
    have hqP_lt : 3 * altEvenSum m (A - 1) < radix m (2 * A) := by
      simpa [altEvenSum_def, show A - 1 + 1 = A by omega] using three_mul_sum_even_radix_lt hm A
    have hqA_le : (altEvenSum m A : ℝ) ≤ 4 * (radix m (2 * A) : ℝ) := by
      exact_mod_cast (by omega : altEvenSum m A ≤ 4 * radix m (2 * A))
    have hqA_pos : (0 : ℝ) < (altEvenSum m A : ℝ) :=
      Nat.cast_pos.mpr (altEvenSum_pos m A)
    rw [div_le_div_iff₀ (by norm_num) hqA_pos]; linarith
  have hC_int : ∀ s ∈ Finset.range (A - 1),
      ENNReal.ofReal (1 / (2 * (M : ℝ) ^ 3)) ≤
        ∫⁻ x in C s, (‖fejerMean m hm (altEvenSum m A) (scaledDiffBlock m A) x‖₊ : ℝ≥0∞) ^
          (1 / 2 : ℝ) ∂(haarMeasure m hm) := by
    intro s hs
    have hsA : s < A - 1 := Finset.mem_range.mp hs
    have hpt : ∀ x ∈ C s, ENNReal.ofReal ((radix m (2 * s) : ℝ) / 2) ≤
        (‖fejerMean m hm (altEvenSum m A) (scaledDiffBlock m A) x‖₊ : ℝ≥0∞) ^
          (1 / 2 : ℝ) := by
      intro x hx
      rw [mem_cylinder_iff] at hx
      have hx_block : x ∈ offZeroBlock m (2 * A) (2 * s) (2 * (s + 1)) := by
        rw [mem_offZeroBlock_iff]
        refine ⟨fun j hj ↦ ?_, ?_, fun j hj1 hj2 ↦ ?_, fun _ ↦ ?_⟩
        · simpa [basisElem_apply_of_ne m (by omega : j ≠ 2 * s),
            basisElem_apply_of_ne m (by omega : j ≠ 2 * s + 2)] using hx j (by omega)
        · have h2s := hx (2 * s) (by omega)
          simp only [Pi.add_apply, basisElem_apply_self,
            basisElem_apply_of_ne m (by omega : 2 * s ≠ 2 * s + 2), add_zero] at h2s
          rw [h2s]; exact h1ne (2 * s)
        · simpa [basisElem_apply_of_ne m (by omega : j ≠ 2 * s),
            basisElem_apply_of_ne m (by omega : j ≠ 2 * s + 2)] using hx j (by omega)
        · have h2s2 := hx (2 * (s + 1)) (by omega)
          rw [show 2 * (s + 1) = 2 * s + 2 by omega] at h2s2 ⊢
          simp only [Pi.add_apply, basisElem_apply_of_ne m (by omega : 2 * s + 2 ≠ 2 * s),
            basisElem_apply_self, zero_add] at h2s2
          rw [h2s2]; exact h1ne (2 * s + 2)
      have hlem2 := lemma_2 hm (Nat.lt_succ_self s) (by omega : s + 1 < A) hx_block
      have hM_step : 4 * (radix m (2 * s) : ℝ) ≤ (radix m (2 * (s + 1)) : ℝ) := by
        have h1 : 4 * radix m (2 * s) ≤ radix m (2 * (s + 1)) := by
          rw [show 2 * (s + 1) = (2 * s + 1) + 1 by omega, radix_succ, radix_succ, ← mul_assoc]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (hm _) (hm _))
        exact_mod_cast h1
      have hsq : ((radix m (2 * s) : ℝ) / 2) ^ 2 ≤
          ‖fejerMean m hm (altEvenSum m A) (scaledDiffBlock m A) x‖ := by
        rw [norm_fejerMean_altEvenSum_scaledDiffBlock hm (by omega) x]
        have hM2s_nn : (0 : ℝ) ≤ (radix m (2 * s) : ℝ) := Nat.cast_nonneg _
        have hprod_le : (radix m (2 * s) : ℝ) ^ 2 ≤
            (altEvenSum m (A - 1) : ℝ) * ‖fejerMeanKernel m (altEvenSum m (A - 1)) x‖ := by
          nlinarith
        calc ((radix m (2 * s) : ℝ) / 2) ^ 2
            = (1 / 4 : ℝ) * (radix m (2 * s) : ℝ) ^ 2 := by ring
          _ ≤ ((radix m (2 * A) : ℝ) / (altEvenSum m A : ℝ)) *
                ((altEvenSum m (A - 1) : ℝ) * ‖fejerMeanKernel m (altEvenSum m (A - 1)) x‖) :=
              mul_le_mul hq_ratio hprod_le (sq_nonneg _) (by positivity)
      have hrpow_le : (ENNReal.ofReal (((radix m (2 * s) : ℝ) / 2) ^ (2 : ℕ))) ^ (1 / 2 : ℝ) ≤
          (‖fejerMean m hm (altEvenSum m A) (scaledDiffBlock m A) x‖₊ : ℝ≥0∞) ^
            (1 / 2 : ℝ) := by
        refine ENNReal.rpow_le_rpow ?_ (by norm_num)
        rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
        exact ENNReal.ofReal_le_ofReal hsq
      rwa [ENNReal.ofReal_pow (by positivity), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one] at hrpow_le
    have hM3_le : (radix m (2 * s + 3) : ℝ) ≤ (M : ℝ) ^ 3 * (radix m (2 * s) : ℝ) := by
      have hnat : radix m (2 * s + 3) ≤ M ^ 3 * radix m (2 * s) := by
        calc radix m (2 * s + 3)
            = m (2 * s + 2) * (m (2 * s + 1) * (m (2 * s) * radix m (2 * s))) := by
              rw [show 2 * s + 3 = (2 * s + 2) + 1 by omega, radix_succ,
                show 2 * s + 2 = (2 * s + 1) + 1 by omega, radix_succ, radix_succ]
          _ ≤ M * (M * (M * radix m (2 * s))) := by
              have h0 := hM (2 * s); have h1 := hM (2 * s + 1); have h2 := hM (2 * s + 2)
              gcongr
          _ = M ^ 3 * radix m (2 * s) := by ring
      exact_mod_cast hnat
    have hM2s3_pos : (0 : ℝ) < (radix m (2 * s + 3) : ℝ) :=
      Nat.cast_pos.mpr (radix_pos (hm_pos hm) (2 * s + 3))
    have hmono := setLIntegral_mono' (μ := haarMeasure m hm) (hC_meas s hs) hpt
    rw [setLIntegral_const, haarMeasure_cylinder hm] at hmono
    refine le_trans ?_ hmono
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hM2s3_pos,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (1 : ℝ) / (2 * (M : ℝ) ^ 3)
        = ((radix m (2 * s) : ℝ) / 2) / ((M : ℝ) ^ 3 * (radix m (2 * s) : ℝ)) := by
          have hM2s_ne : (radix m (2 * s) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (radix_ne_zero (hm_pos hm) (2 * s))
          field_simp
      _ ≤ ((radix m (2 * s) : ℝ) / 2) / (radix m (2 * s + 3) : ℝ) := by gcongr
      _ = ((radix m (2 * s) : ℝ) / 2) * (radix m (2 * s + 3) : ℝ)⁻¹ := div_eq_mul_inv _ _
  have hmono_all := setLIntegral_le_lintegral (μ := haarMeasure m hm)
    (⋃ s ∈ Finset.range (A - 1), C s) (fun x ↦
      (‖fejerMean m hm (altEvenSum m A) (scaledDiffBlock m A) x‖₊ : ℝ≥0∞) ^ (1 / 2 : ℝ))
  rw [lintegral_biUnion_finset hC_disj hC_meas] at hmono_all
  refine le_trans ?_ hmono_all
  calc ENNReal.ofReal (((A - 1 : ℕ) : ℝ) / (2 * (M : ℝ) ^ 3))
      = ((A - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / (2 * (M : ℝ) ^ 3)) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_one_div]
    _ = ∑ _ ∈ Finset.range (A - 1), ENNReal.ofReal (1 / (2 * (M : ℝ) ^ 3)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ s ∈ Finset.range (A - 1), ∫⁻ x in C s,
          (‖fejerMean m hm (altEvenSum m A) (scaledDiffBlock m A) x‖₊ : ℝ≥0∞) ^ (1 / 2 : ℝ)
            ∂(haarMeasure m hm) := Finset.sum_le_sum hC_int

/-! ### 3. Unboundedness Witness Martingale (Theorem 2) -/

private lemma inv_four_pow_rpow_half (k : ℕ) :
    ((4 : ℝ)⁻¹ ^ (k + 1)) ^ (1 / 2 : ℝ) = (2 : ℝ)⁻¹ ^ (k + 1) := by
  rw [show (4 : ℝ)⁻¹ ^ (k + 1) = ((2 : ℝ)⁻¹ ^ (k + 1)) ^ 2 by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num,
    ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]

private lemma rpow_half_finset_sum_le (s : Finset ℕ) (u : ℕ → ℝ≥0∞) :
    (∑ j ∈ s, u j) ^ (1 / 2 : ℝ) ≤ ∑ j ∈ s, (u j) ^ (1 / 2 : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)).trans
      (add_le_add le_rfl ih)

private lemma radix_le_pow {m : ℕ → ℕ} {M : ℕ} (hM : ∀ k, m k ≤ M) (k : ℕ) :
    radix m k ≤ M ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [radix_succ, pow_succ']; exact Nat.mul_le_mul (hM k) ih

private lemma altEvenSum_strictMono {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) :
    StrictMono (altEvenSum m) :=
  strictMono_nat_of_lt_succ fun A ↦ by
    rw [altEvenSum_succ]
    exact lt_add_of_pos_right _ (radix_pos (hm_pos hm) (2 * (A + 1)))

private lemma lt_altEvenSum {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (A : ℕ) : A < altEvenSum m A := by
  rw [altEvenSum_def]
  calc A < A + 1 := Nat.lt_succ_self A
    _ = ∑ _ ∈ Finset.range (A + 1), 1 := by simp
    _ ≤ ∑ j ∈ Finset.range (A + 1), radix m (2 * j) :=
        Finset.sum_le_sum fun j _ ↦ radix_pos (hm_pos hm) (2 * j)

private lemma altEvenSum_le_two_mul_radix {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (A : ℕ) :
    altEvenSum m A ≤ 2 * radix m (2 * A) := by
  cases A with
  | zero => simp
  | succ A =>
    rw [altEvenSum_succ]
    have h3 := three_mul_sum_even_radix_lt hm (A + 1)
    rw [show altEvenSum m A = ∑ j ∈ Finset.range (A + 1), radix m (2 * j) from altEvenSum_def m A]
    omega

private lemma exists_altEvenSum_bracket {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (n : ℕ+) :
    ∃ A : ℕ, altEvenSum m A ≤ (n : ℕ) ∧ (n : ℕ) < altEvenSum m (A + 1) := by
  classical
  let S : Finset ℕ := (Finset.range ((n : ℕ) + 1)).filter fun A ↦ altEvenSum m A ≤ (n : ℕ)
  have h0 : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), n.pos⟩
  let A := S.max' ⟨0, h0⟩
  have hA := Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0⟩)
  refine ⟨A, hA.2, ?_⟩
  by_contra hle; push Not at hle
  have hA1_mem : A + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    ((lt_altEvenSum hm (A + 1)).trans_le hle |>.trans_le (Nat.le_succ _)), hle⟩
  exact (Finset.le_max' S (A + 1) hA1_mem).not_gt (Nat.lt_succ_self A)

private lemma exists_altEvenSum_ratio_ge {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {M : ℕ} (hM2 : 2 ≤ M) (hM : ∀ k, m k ≤ M) (φ : ℕ+ → ℝ)
    (hφ_mono : Monotone φ) (hφ_ge : ∀ n : ℕ+, 1 ≤ φ n)
    (hφ_lim : Filter.limsup (fun n : ℕ+ ↦
      ((Real.log ((n : ℝ) + 1)) ^ 2 / φ n : EReal)) Filter.atTop = ⊤)
    (C : ℝ) (K : ℕ) :
    ∃ A : ℕ, K ≤ A ∧ C ≤ ((A - 1 : ℕ) : ℝ) /
      Real.sqrt (φ ⟨altEvenSum m A, altEvenSum_pos m A⟩) := by
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  let K' := max K 4
  let N₀ : ℕ+ := ⟨altEvenSum m K', altEvenSum_pos m K'⟩
  let D : ℝ := max C 0 + 1
  let B : ℝ := D ^ 2 * (16 * (Real.log (M : ℝ)) ^ 2)
  have hex_n : ∃ n : ℕ+, N₀ ≤ n ∧ B < (Real.log ((n : ℝ) + 1)) ^ 2 / φ n := by
    by_contra hno; push Not at hno
    have htop : (⊤ : EReal) ≤ (B : EReal) :=
      hφ_lim ▸ Filter.limsup_le_of_le (by isBoundedDefault) (Filter.eventually_atTop.mpr
        ⟨N₀, fun n hn ↦ EReal.coe_le_coe_iff.mpr (hno n hn)⟩)
    exact (EReal.coe_lt_top B).not_ge htop
  obtain ⟨n, hNn, hn_gt⟩ := hex_n
  obtain ⟨A, hAq, hqA1⟩ := exists_altEvenSum_bracket hm n
  have hK'A : K' ≤ A := by
    have hlt : altEvenSum m K' < altEvenSum m (A + 1) :=
      (show (N₀ : ℕ) ≤ (n : ℕ) from hNn).trans_lt hqA1
    exact Nat.lt_succ_iff.mp ((altEvenSum_strictMono hm).lt_iff_lt.mp hlt)
  have h4A : 4 ≤ A := (le_max_right K 4).trans hK'A
  let qPlus : ℕ+ := ⟨altEvenSum m A, altEvenSum_pos m A⟩
  have hφ_le : φ qPlus ≤ φ n := hφ_mono hAq
  have hφ_pos : 0 < φ qPlus := lt_of_lt_of_le zero_lt_one (hφ_ge qPlus)
  have hφn_pos : 0 < φ n := lt_of_lt_of_le zero_lt_one (hφ_ge n)
  have hn1_le : (n : ℝ) + 1 ≤ (M : ℝ) ^ (2 * (A + 2)) := by
    have hnat : (n : ℕ) + 1 ≤ M ^ (2 * (A + 2)) := by
      calc (n : ℕ) + 1 ≤ altEvenSum m (A + 1) := hqA1
        _ ≤ 2 * radix m (2 * (A + 1)) := altEvenSum_le_two_mul_radix hm _
        _ ≤ M * radix m (2 * (A + 1)) := Nat.mul_le_mul_right _ hM2
        _ ≤ M * M ^ (2 * (A + 1)) := Nat.mul_le_mul_left _ (radix_le_pow hM _)
        _ = M ^ (2 * A + 3) := by rw [← pow_succ', show 2 * (A + 1) + 1 = 2 * A + 3 by omega]
        _ ≤ M ^ (2 * (A + 2)) := Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast hnat
  have hlog_le : Real.log ((n : ℝ) + 1) ≤ (2 * ((A : ℝ) + 2)) * Real.log (M : ℝ) := by
    calc Real.log ((n : ℝ) + 1) ≤ Real.log ((M : ℝ) ^ (2 * (A + 2))) :=
          Real.log_le_log (by positivity) hn1_le
      _ = ((2 * (A + 2) : ℕ) : ℝ) * Real.log (M : ℝ) := Real.log_pow (M : ℝ) (2 * (A + 2))
      _ = (2 * ((A : ℝ) + 2)) * Real.log (M : ℝ) := by push_cast; ring
  have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ (n : ℕ) + 1))
  have hlog_sq : (Real.log ((n : ℝ) + 1)) ^ 2 ≤
      (4 * (Real.log (M : ℝ)) ^ 2) * ((A : ℝ) + 2) ^ 2 := by
    calc (Real.log ((n : ℝ) + 1)) ^ 2
        ≤ ((2 * ((A : ℝ) + 2)) * Real.log (M : ℝ)) ^ 2 := pow_le_pow_left₀ hlog_nn hlog_le 2
      _ = (4 * (Real.log (M : ℝ)) ^ 2) * ((A : ℝ) + 2) ^ 2 := by ring
  have hA1_ge : ((A : ℝ) + 2) / 2 ≤ ((A - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hAR : (4 : ℝ) ≤ (A : ℝ) := by exact_mod_cast h4A
    linarith
  have hA1_sq : ((A : ℝ) + 2) ^ 2 / 4 ≤ ((A - 1 : ℕ) : ℝ) ^ 2 := by
    calc ((A : ℝ) + 2) ^ 2 / 4 = (((A : ℝ) + 2) / 2) ^ 2 := by ring
      _ ≤ ((A - 1 : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hA1_ge 2
  have hD_sq_lt : D ^ 2 < ((A - 1 : ℕ) : ℝ) ^ 2 / φ qPlus := by
    have hlogM_sq_pos : 0 < 16 * (Real.log (M : ℝ)) ^ 2 := by positivity
    calc D ^ 2 = B / (16 * (Real.log (M : ℝ)) ^ 2) := by dsimp [B]; field_simp
      _ < ((Real.log ((n : ℝ) + 1)) ^ 2 / φ n) / (16 * (Real.log (M : ℝ)) ^ 2) :=
          div_lt_div_of_pos_right hn_gt hlogM_sq_pos
      _ ≤ (((4 * (Real.log (M : ℝ)) ^ 2) * ((A : ℝ) + 2) ^ 2) / φ n) /
            (16 * (Real.log (M : ℝ)) ^ 2) := by gcongr
      _ = (((A : ℝ) + 2) ^ 2 / 4) / φ n := by field_simp; ring
      _ ≤ ((A - 1 : ℕ) : ℝ) ^ 2 / φ n := div_le_div_of_nonneg_right hA1_sq hφn_pos.le
      _ ≤ ((A - 1 : ℕ) : ℝ) ^ 2 / φ qPlus := div_le_div_of_nonneg_left (sq_nonneg _) hφ_pos hφ_le
  have hratio : D ≤ ((A - 1 : ℕ) : ℝ) / Real.sqrt (φ qPlus) := by
    have hD_pos : 0 < D := by dsimp [D]; positivity
    rw [← Real.sqrt_sq hD_pos.le,
      show ((A - 1 : ℕ) : ℝ) / Real.sqrt (φ qPlus) = Real.sqrt (((A - 1 : ℕ) : ℝ) ^ 2 / φ qPlus)
        by rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]]
    exact Real.sqrt_le_sqrt hD_sq_lt.le
  refine ⟨A, (le_max_left K 4).trans hK'A, ?_⟩
  exact (by dsimp [D]; linarith [le_max_left C 0] : C ≤ D).trans hratio

private noncomputable def counterexErrTerm (m : ℕ → ℕ) (M k a : ℕ) : ℝ :=
  (2 : ℝ)⁻¹ ^ (k + 1) * Real.sqrt (fejerL1Const M *
    ((radix m (2 * a) : ℝ) * (radix m (2 * a + 1) : ℝ)))

private noncomputable def counterexStep (m : ℕ → ℕ) (M : ℕ) (φ : ℕ+ → ℝ)
    (k prevA : ℕ) (prevErr : ℝ) : ℕ := by
  classical
  exact if hex : ∃ A : ℕ, prevA + 1 ≤ A ∧
      (k : ℝ) + 1 + prevErr ≤ (2 : ℝ)⁻¹ ^ (k + 1) *
        ((((A - 1 : ℕ) : ℝ) / (2 * (M : ℝ) ^ 3)) /
          Real.sqrt (φ ⟨altEvenSum m A, altEvenSum_pos m A⟩))
    then Classical.choose hex else prevA + 1

private noncomputable def counterexState (m : ℕ → ℕ) (M : ℕ) (φ : ℕ+ → ℝ) : ℕ → ℕ × ℝ
  | 0 => let a0 := counterexStep m M φ 0 3 0; (a0, counterexErrTerm m M 0 a0)
  | k + 1 =>
      let prev := counterexState m M φ k
      let ak := counterexStep m M φ (k + 1) prev.1 prev.2
      (ak, prev.2 + counterexErrTerm m M (k + 1) ak)

private noncomputable def counterexSeq (m : ℕ → ℕ) (M : ℕ) (φ : ℕ+ → ℝ) (k : ℕ) : ℕ :=
  (counterexState m M φ k).1

private lemma counterexStep_spec {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {M : ℕ} (hM2 : 2 ≤ M) (hM : ∀ k, m k ≤ M) (φ : ℕ+ → ℝ)
    (hφ_mono : Monotone φ) (hφ_ge : ∀ n : ℕ+, 1 ≤ φ n)
    (hφ_lim : Filter.limsup (fun n : ℕ+ ↦
      ((Real.log ((n : ℝ) + 1)) ^ 2 / φ n : EReal)) Filter.atTop = ⊤)
    (k prevA : ℕ) (prevErr : ℝ) :
    let A := counterexStep m M φ k prevA prevErr
    prevA + 1 ≤ A ∧ (k : ℝ) + 1 + prevErr ≤ (2 : ℝ)⁻¹ ^ (k + 1) *
      ((((A - 1 : ℕ) : ℝ) / (2 * (M : ℝ) ^ 3)) /
        Real.sqrt (φ ⟨altEvenSum m A, altEvenSum_pos m A⟩)) := by
  classical
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hcoef_pos : 0 < (2 : ℝ)⁻¹ ^ (k + 1) / (2 * (M : ℝ) ^ 3) := by positivity
  obtain ⟨A, hKA, hratio⟩ := exists_altEvenSum_ratio_ge hm hM2 hM φ hφ_mono hφ_ge hφ_lim
    (((k : ℝ) + 1 + prevErr) / ((2 : ℝ)⁻¹ ^ (k + 1) / (2 * (M : ℝ) ^ 3))) (prevA + 1)
  have hex : ∃ A : ℕ, prevA + 1 ≤ A ∧
      (k : ℝ) + 1 + prevErr ≤ (2 : ℝ)⁻¹ ^ (k + 1) *
        ((((A - 1 : ℕ) : ℝ) / (2 * (M : ℝ) ^ 3)) /
          Real.sqrt (φ ⟨altEvenSum m A, altEvenSum_pos m A⟩)) :=
    ⟨A, hKA, ((div_le_iff₀ hcoef_pos).mp hratio).trans_eq (by ring)⟩
  dsimp only [counterexStep]
  simp only [hex, ↓reduceDIte]
  exact Classical.choose_spec hex

private lemma counterexSeq_four_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {M : ℕ} (hM2 : 2 ≤ M) (hM : ∀ k, m k ≤ M) (φ : ℕ+ → ℝ)
    (hφ_mono : Monotone φ) (hφ_ge : ∀ n : ℕ+, 1 ≤ φ n)
    (hφ_lim : Filter.limsup (fun n : ℕ+ ↦
      ((Real.log ((n : ℝ) + 1)) ^ 2 / φ n : EReal)) Filter.atTop = ⊤) :
    4 ≤ counterexSeq m M φ 0 :=
  (counterexStep_spec hm hM2 hM φ hφ_mono hφ_ge hφ_lim 0 3 0).1

private lemma counterexSeq_strictMono {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {M : ℕ} (hM2 : 2 ≤ M) (hM : ∀ k, m k ≤ M) (φ : ℕ+ → ℝ)
    (hφ_mono : Monotone φ) (hφ_ge : ∀ n : ℕ+, 1 ≤ φ n)
    (hφ_lim : Filter.limsup (fun n : ℕ+ ↦
      ((Real.log ((n : ℝ) + 1)) ^ 2 / φ n : EReal)) Filter.atTop = ⊤) :
    StrictMono (counterexSeq m M φ) :=
  strictMono_nat_of_lt_succ fun k ↦
    (counterexStep_spec hm hM2 hM φ hφ_mono hφ_ge hφ_lim (k + 1)
      (counterexState m M φ k).1 (counterexState m M φ k).2).1

private lemma counterexState_snd_eq (m : ℕ → ℕ) (M : ℕ) (φ : ℕ+ → ℝ) (k : ℕ) :
    (counterexState m M φ k).2 =
      ∑ j ∈ Finset.range (k + 1), counterexErrTerm m M j (counterexSeq m M φ j) := by
  induction k with
  | zero => simp [counterexState, counterexSeq]
  | succ k ih => rw [Finset.sum_range_succ, ← ih]; rfl

private lemma counterexSeq_bound {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {M : ℕ} (hM2 : 2 ≤ M) (hM : ∀ k, m k ≤ M) (φ : ℕ+ → ℝ)
    (hφ_mono : Monotone φ) (hφ_ge : ∀ n : ℕ+, 1 ≤ φ n)
    (hφ_lim : Filter.limsup (fun n : ℕ+ ↦
      ((Real.log ((n : ℝ) + 1)) ^ 2 / φ n : EReal)) Filter.atTop = ⊤) (k : ℕ) :
    (k : ℝ) + 1 + ∑ j ∈ Finset.range k, counterexErrTerm m M j (counterexSeq m M φ j) ≤
      (2 : ℝ)⁻¹ ^ (k + 1) *
        ((((counterexSeq m M φ k - 1 : ℕ) : ℝ) / (2 * (M : ℝ) ^ 3)) /
          Real.sqrt (φ ⟨altEvenSum m (counterexSeq m M φ k), altEvenSum_pos m _⟩)) := by
  cases k with
  | zero =>
    simpa [counterexSeq, counterexState] using
      (counterexStep_spec hm hM2 hM φ hφ_mono hφ_ge hφ_lim 0 3 0).2
  | succ k =>
    have hsp := (counterexStep_spec hm hM2 hM φ hφ_mono hφ_ge hφ_lim (k + 1)
      (counterexState m M φ k).1 (counterexState m M φ k).2).2
    refine le_trans ?_ hsp
    rw [counterexState_snd_eq]

private lemma condExp_finset_sum_local {α : Type*} {m0 : MeasurableSpace α} {μ : Measure α}
    (m1 : MeasurableSpace α)
    {ι : Type*} (s : Finset ι) (g : ι → α → ℂ) (hg : ∀ i ∈ s, Integrable (g i) μ) :
    μ[∑ i ∈ s, g i | m1] =ᵐ[μ] ∑ i ∈ s, μ[g i | m1] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [condExp_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have h1 : Integrable (g i) μ := hg i (Finset.mem_insert_self i s)
    have h2 : Integrable (∑ j ∈ s, g j) μ := by
      rw [show (∑ j ∈ s, g j) = fun a ↦ ∑ j ∈ s, g j a from by ext a; simp]
      exact integrable_finsetSum s fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
    refine (condExp_add h1 h2 m1).trans ?_
    filter_upwards [ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)] with x hx
    simp [hx]

private noncomputable def counterexMartingale (m : ℕ → ℕ) (A : ℕ → ℕ) (N : ℕ)
    (x : Vilenkin.Group m) : ℂ :=
  ∑ k ∈ Finset.range N, if 2 * A k + 1 ≤ N then
    (((4 : ℝ)⁻¹ ^ (k + 1) : ℝ) : ℂ) * scaledDiffBlock m (A k) x else 0

private lemma martingale_counterexMartingale {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {A : ℕ → ℕ} (hA_mono : StrictMono A) :
    Martingale (counterexMartingale m A) (filtration m) (haarMeasure m hm) := by
  have := isProbabilityMeasure_haarMeasure m hm
  have hAk_ge : ∀ k, k ≤ A k := hA_mono.id_le
  refine ⟨fun N ↦ stronglyMeasurable_filtration_iff.mpr fun x y hxy ↦ ?_, fun N K hNK ↦ ?_⟩
  · dsimp only [counterexMartingale]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hle
    · rw [scaledDiffBlock_dependsOn hm (A k) fun j hj ↦
        hxy j (Finset.mem_coe.mpr (Finset.mem_range.mpr
          ((Finset.mem_range.mp (Finset.mem_coe.mp hj)).trans_le hle)))]
    · rfl
  · let term : ℕ → ℕ → Vilenkin.Group m → ℂ := fun M' k x ↦
      if 2 * A k + 1 ≤ M' then
        (((4 : ℝ)⁻¹ ^ (k + 1) : ℝ) : ℂ) * scaledDiffBlock m (A k) x else 0
    have hint_term : ∀ M' k, Integrable (term M' k) (haarMeasure m hm) := fun M' k ↦ by
      dsimp only [term]; split_ifs
      · exact (integrable_scaledDiffBlock hm (A k)).const_mul _
      · exact integrable_zero _ _ _
    have hsum_eq : counterexMartingale m A K = ∑ k ∈ Finset.range K, term K k := by
      ext x; simp [counterexMartingale, term]
    have hsum_N : counterexMartingale m A N = ∑ k ∈ Finset.range N, term N k := by
      ext x; simp [counterexMartingale, term]
    rw [hsum_eq]
    refine (condExp_finset_sum_local (filtration m N)
      (Finset.range K) (term K) (fun k _ ↦ hint_term K k)).trans ?_
    have hpart : ∀ k ∈ Finset.range K,
        (haarMeasure m hm)[term K k | filtration m N] =ᵐ[haarMeasure m hm]
          if k < N then term N k else 0 := fun k _ ↦ by
      have hcond_le : ∀ k' : ℕ, N ≤ 2 * A k' →
          (haarMeasure m hm)[term K k' | filtration m N] =ᵐ[haarMeasure m hm] 0 := by
        intro k' hk'
        by_cases h2K : 2 * A k' + 1 ≤ K
        · have heq : term K k' =
              (((4 : ℝ)⁻¹ ^ (k' + 1) : ℝ) : ℂ) • scaledDiffBlock m (A k') := by
            ext x; simp only [term, h2K, ↓reduceIte]; rfl
          rw [heq]
          refine (condExp_smul (((4 : ℝ)⁻¹ ^ (k' + 1) : ℝ) : ℂ)
            (scaledDiffBlock m (A k')) (filtration m N)).trans ?_
          filter_upwards [condExp_filtration_scaledDiffBlock_of_le hm hk'] with x hx
          simp [hx]
        · rw [show term K k' = 0 from by ext x; simp only [term, h2K, ↓reduceIte]; rfl]
          exact condExp_zero.eventuallyEq
      by_cases hkN : k < N
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hkN h)]
        by_cases h2N : 2 * A k + 1 ≤ N
        · have h2K : 2 * A k + 1 ≤ K := h2N.trans hNK
          have heq : term K k = term N k := by ext x; simp only [term, h2K, h2N, ↓reduceIte]
          have hsm : StronglyMeasurable[filtration m N] (term N k) :=
            stronglyMeasurable_filtration_iff.mpr fun x y hxy ↦ by
              simp only [term, h2N, ↓reduceIte]
              rw [scaledDiffBlock_dependsOn hm (A k) fun j hj ↦
                hxy j (Finset.mem_coe.mpr (Finset.mem_range.mpr
                  ((Finset.mem_range.mp (Finset.mem_coe.mp hj)).trans_le h2N)))]
          rw [heq]
          exact (condExp_of_stronglyMeasurable ((filtration m).le N) hsm
            (hint_term N k)).eventuallyEq
        · rw [show term N k = 0 from by ext x; simp only [term, h2N, ↓reduceIte]; rfl]
          exact hcond_le k (by omega)
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkN)]
        have hkA : k ≤ A k := hAk_ge k
        exact hcond_le k (by omega)
    have hbig : ∀ᵐ x ∂(haarMeasure m hm), ∀ k ∈ Finset.range K,
        (haarMeasure m hm)[term K k | filtration m N] x = (if k < N then term N k else 0) x :=
      ae_all_iff.mpr fun k ↦ if hk : k ∈ Finset.range K then (hpart k hk).mono fun x hx _ ↦ hx
        else ae_of_all _ fun x h ↦ absurd h hk
    filter_upwards [hbig] with x hx
    simp only [Finset.sum_apply]
    rw [Finset.sum_congr rfl hx, hsum_N, Finset.sum_apply, ← Nat.Ico_zero_eq_range,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le N) hNK, Nat.Ico_zero_eq_range]
    have hhi : ∑ k ∈ Finset.Ico N K, (if k < N then term N k else 0) x = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt_of_ge (Finset.mem_Ico.mp hk).1))]; rfl
    rw [hhi, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ by
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_range.mp hk) h)]

private lemma isMartingaleHardy_counterexMartingale {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {A : ℕ → ℕ} (hA_mono : StrictMono A) :
    IsMartingaleHardy m hm (1 / 2) (counterexMartingale m A) := by
  refine ⟨martingale_counterexMartingale hm hA_mono, ?_⟩
  rw [martingaleHardyNorm_def]
  refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
  have htsum_le : ∀ x : Vilenkin.Group m,
      (martingaleMax (counterexMartingale m A) x) ^ (1 / 2 : ℝ) ≤
        ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + 1)) *
          (‖scaledDiffBlock m (A k) x‖₊ : ℝ≥0∞) ^ (1 / 2 : ℝ) := by
    intro x
    let b : ℕ → ℝ≥0∞ := fun k ↦
      ENNReal.ofReal ((4 : ℝ)⁻¹ ^ (k + 1)) * (‖scaledDiffBlock m (A k) x‖₊ : ℝ≥0∞)
    have hmax_le : martingaleMax (counterexMartingale m A) x ≤ ∑' k : ℕ, b k := by
      refine iSup_le fun N ↦ ?_
      have hnorm : ‖counterexMartingale m A N x‖ ≤
          ∑ k ∈ Finset.range N, ((4 : ℝ)⁻¹ ^ (k + 1)) * ‖scaledDiffBlock m (A k) x‖ := by
        dsimp only [counterexMartingale]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        split_ifs
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        · rw [norm_zero]; positivity
      have hcoe : (‖counterexMartingale m A N x‖₊ : ℝ≥0∞) ≤ ∑ k ∈ Finset.range N, b k := by
        rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
        refine (ENNReal.ofReal_le_ofReal hnorm).trans_eq ?_
        rw [ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ by positivity)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [ENNReal.ofReal_mul (by positivity), ← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
      exact hcoe.trans (sum_le_tsum (Finset.range N))
    have hrpow_tsum : (∑' k : ℕ, b k) ^ (1 / 2 : ℝ) ≤ ∑' k : ℕ, (b k) ^ (1 / 2 : ℝ) := by
      rw [ENNReal.tsum_eq_iSup_nat, ENNReal.iSup_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact iSup_le fun n ↦ (rpow_half_finset_sum_le (Finset.range n) b).trans
        (sum_le_tsum (Finset.range n))
    have hb_rpow : ∀ k : ℕ, (b k) ^ (1 / 2 : ℝ) =
        ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + 1)) *
          (‖scaledDiffBlock m (A k) x‖₊ : ℝ≥0∞) ^ (1 / 2 : ℝ) := fun k ↦ by
      dsimp only [b]
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_pos (by positivity),
        inv_four_pow_rpow_half k]
    simp_rw [hb_rpow] at hrpow_tsum
    exact (ENNReal.rpow_le_rpow hmax_le (by norm_num)).trans hrpow_tsum
  have hmeas : ∀ k : ℕ, Measurable fun x : Vilenkin.Group m ↦
      ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + 1)) *
        (‖scaledDiffBlock m (A k) x‖₊ : ℝ≥0∞) ^ (1 / 2 : ℝ) :=
    fun k ↦ measurable_const.mul ((measurable_scaledDiffBlock hm (A k)).eNorm.pow_const _)
  have hint_le : martingaleHardyLinteg m hm (1 / 2) (counterexMartingale m A) ≤ 2 := by
    rw [martingaleHardyLinteg_def]
    calc ∫⁻ x, (martingaleMax (counterexMartingale m A) x) ^ (1 / 2 : ℝ)
            ∂(haarMeasure m hm)
        ≤ ∫⁻ x, ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + 1)) *
            (‖scaledDiffBlock m (A k) x‖₊ : ℝ≥0∞) ^ (1 / 2 : ℝ) ∂(haarMeasure m hm) :=
          lintegral_mono htsum_le
      _ = ∑' k : ℕ, ∫⁻ x, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + 1)) *
            (‖scaledDiffBlock m (A k) x‖₊ : ℝ≥0∞) ^ (1 / 2 : ℝ) ∂(haarMeasure m hm) :=
          lintegral_tsum fun k ↦ (hmeas k).aemeasurable
      _ = ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + 1)) *
            ∫⁻ x, (‖scaledDiffBlock m (A k) x‖₊ : ℝ≥0∞) ^ (1 / 2 : ℝ)
              ∂(haarMeasure m hm) :=
          tsum_congr fun k ↦ lintegral_const_mul _ ((measurable_scaledDiffBlock hm
            (A k)).eNorm.pow_const _)
      _ ≤ ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + 1)) * 2 :=
          tsum_le_tsum fun k ↦
            mul_le_mul_of_nonneg_left (lintegral_rpow_half_scaledDiffBlock_le hm (A k)) bot_le
      _ = (∑' k : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + 1))) * 2 := ENNReal.tsum_mul_right
      _ = 2 := by
          have hgeom : ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + 1)) = 1 := by
            have hsum : HasSum (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1)) 1 := by
              have h1 := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
                (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_left ((2 : ℝ)⁻¹)
              have heq : (fun k : ℕ ↦ (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ k) =
                  fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1) := funext fun k ↦ (pow_succ' _ k).symm
              rw [heq, show (2 : ℝ)⁻¹ * (1 - (2 : ℝ)⁻¹)⁻¹ = 1 by norm_num] at h1
              exact h1
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum.summable,
              hsum.tsum_eq, ENNReal.ofReal_one]
          rw [hgeom, one_mul]
  exact (lt_of_le_of_lt hint_le (by norm_num : (2 : ℝ≥0∞) < ⊤)).ne

private lemma fejerMean_finsetSum {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (q : ℕ)
    (s : Finset ℕ) (g : ℕ → Vilenkin.Group m → ℂ)
    (hg : ∀ j ∈ s, Integrable (g j) (haarMeasure m hm)) (x : Vilenkin.Group m) :
    fejerMean m hm q (fun t ↦ ∑ j ∈ s, g j t) x =
      ∑ j ∈ s, fejerMean m hm q (g j) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fejerMean_def, partialSum_def, fourierCoeff_def]
  | @insert j s hj ih =>
    have heq : (fun t ↦ ∑ i ∈ insert j s, g i t) = g j + fun t ↦ ∑ i ∈ s, g i t := by
      ext t; simp [Finset.sum_insert hj]
    have hint_s : Integrable (fun t ↦ ∑ i ∈ s, g i t) (haarMeasure m hm) :=
      integrable_finsetSum s fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    rw [heq, fejerMean_add hm q (hg j (Finset.mem_insert_self j s)) hint_s,
      Finset.sum_insert hj, ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

private lemma lintegral_fejerMean_counterexMartingale_ge {m : ℕ → ℕ}
    (hm : ∀ k, 2 ≤ m k) {M : ℕ} (hM2 : 2 ≤ M) (hM : ∀ k, m k ≤ M)
    (φ : ℕ+ → ℝ) (hφ_mono : Monotone φ) (hφ_ge : ∀ n : ℕ+, 1 ≤ φ n)
    (hφ_lim : Filter.limsup (fun n : ℕ+ ↦
      ((Real.log ((n : ℝ) + 1)) ^ 2 / φ n : EReal)) Filter.atTop = ⊤) (r : ℕ) :
    let A := counterexSeq m M φ
    let q : ℕ+ := ⟨altEvenSum m (A r), altEvenSum_pos m (A r)⟩
    ENNReal.ofReal ((r : ℝ) + 1) ≤
      ∫⁻ x, (‖fejerMeanMg m hm q (counterexMartingale m A) x / (φ q : ℂ)‖₊ : ℝ≥0∞) ^
        (1 / 2 : ℝ) ∂(haarMeasure m hm) := by
  have := isProbabilityMeasure_haarMeasure m hm
  let A := counterexSeq m M φ
  have hA_mono : StrictMono A := counterexSeq_strictMono hm hM2 hM φ hφ_mono hφ_ge hφ_lim
  have hA4 : 4 ≤ A 0 := counterexSeq_four_le hm hM2 hM φ hφ_mono hφ_ge hφ_lim
  have hAr2 : 2 ≤ A r := by have := hA_mono.monotone (Nat.zero_le r); omega
  let q : ℕ+ := ⟨altEvenSum m (A r), altEvenSum_pos m (A r)⟩
  let f := counterexMartingale m A
  have hf_mg : Martingale f (filtration m) (haarMeasure m hm) :=
    martingale_counterexMartingale hm hA_mono
  have hq_le : (q : ℕ) ≤ radix m (2 * A r + 1) := (altEvenSum_lt_radix_succ hm (A r)).le
  have hmean_eq : ∀ x : Vilenkin.Group m, fejerMeanMg m hm q f x =
      (∑ j ∈ Finset.range r, (((4 : ℝ)⁻¹ ^ (j + 1) : ℝ) : ℂ) *
        fejerMean m hm q (scaledDiffBlock m (A j)) x) +
      (((4 : ℝ)⁻¹ ^ (r + 1) : ℝ) : ℂ) *
        fejerMean m hm q (scaledDiffBlock m (A r)) x := by
    intro x
    rw [← fejerMean_martingale_eq hm hf_mg hq_le x]
    have hf_split : f (2 * A r + 1) =
        (fun t ↦ ∑ j ∈ Finset.range r,
          (((4 : ℝ)⁻¹ ^ (j + 1) : ℝ) : ℂ) * scaledDiffBlock m (A j) t) +
        (fun t ↦ (((4 : ℝ)⁻¹ ^ (r + 1) : ℝ) : ℂ) * scaledDiffBlock m (A r) t) := by
      ext t; dsimp only [f, counterexMartingale]; rw [Pi.add_apply]
      have hrA : r ≤ A r := hA_mono.id_le r
      rw [← Nat.Ico_zero_eq_range,
        ← Finset.sum_Ico_consecutive _ (Nat.zero_le (r + 1)) (by omega : r + 1 ≤ 2 * A r + 1),
        ← Finset.sum_Ico_consecutive _ (Nat.zero_le r) (Nat.le_succ r), Nat.Ico_zero_eq_range]
      have hpref : ∑ j ∈ Finset.range r, (if 2 * A j + 1 ≤ 2 * A r + 1 then
            (((4 : ℝ)⁻¹ ^ (j + 1) : ℝ) : ℂ) * scaledDiffBlock m (A j) t else 0) =
          ∑ j ∈ Finset.range r,
            (((4 : ℝ)⁻¹ ^ (j + 1) : ℝ) : ℂ) * scaledDiffBlock m (A j) t :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hle : 2 * A j + 1 ≤ 2 * A r + 1 := by
            have := (hA_mono (Finset.mem_range.mp hj)).le; omega
          simp only [hle, ↓reduceIte]
      have hsuf : ∑ j ∈ Finset.Ico (r + 1) (2 * A r + 1), (if 2 * A j + 1 ≤ 2 * A r + 1 then
            (((4 : ℝ)⁻¹ ^ (j + 1) : ℝ) : ℂ) * scaledDiffBlock m (A j) t else 0) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hnot : ¬ (2 * A j + 1 ≤ 2 * A r + 1) := by
            have := hA_mono (Finset.mem_Ico.mp hj).1; omega
          simp only [hnot, ↓reduceIte]
      simp only [Finset.sum_Ico_succ_top (le_refl r), Finset.Ico_self, Finset.sum_empty,
        zero_add, le_refl, ↓reduceIte] at *
      rw [hpref, hsuf, add_zero]
    have hint_pre : Integrable (fun t ↦ ∑ j ∈ Finset.range r,
        (((4 : ℝ)⁻¹ ^ (j + 1) : ℝ) : ℂ) * scaledDiffBlock m (A j) t)
        (haarMeasure m hm) :=
      integrable_finsetSum _ fun j _ ↦ (integrable_scaledDiffBlock hm (A j)).const_mul _
    rw [hf_split, fejerMean_add hm q hint_pre ((integrable_scaledDiffBlock hm (A r)).const_mul _),
      fejerMean_finsetSum hm q _ _ (fun j _ ↦ (integrable_scaledDiffBlock hm (A j)).const_mul _)]
    have hsmul_r : (fun t ↦ (((4 : ℝ)⁻¹ ^ (r + 1) : ℝ) : ℂ) * scaledDiffBlock m (A r) t) =
        (((4 : ℝ)⁻¹ ^ (r + 1) : ℝ) : ℂ) • scaledDiffBlock m (A r) := rfl
    rw [hsmul_r, fejerMean_smul]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by
      have hsmul_j : (fun t ↦ (((4 : ℝ)⁻¹ ^ (j + 1) : ℝ) : ℂ) * scaledDiffBlock m (A j) t) =
          (((4 : ℝ)⁻¹ ^ (j + 1) : ℝ) : ℂ) • scaledDiffBlock m (A j) := rfl
      rw [hsmul_j, fejerMean_smul]
  let U : Vilenkin.Group m → ℂ := fun x ↦
    ∑ j ∈ Finset.range r, (((4 : ℝ)⁻¹ ^ (j + 1) : ℝ) : ℂ) *
      fejerMean m hm q (scaledDiffBlock m (A j)) x / (φ q : ℂ)
  let V : Vilenkin.Group m → ℂ := fun x ↦
    (((4 : ℝ)⁻¹ ^ (r + 1) : ℝ) : ℂ) *
      fejerMean m hm q (scaledDiffBlock m (A r)) x / (φ q : ℂ)
  have hφ_ge1 : 1 ≤ φ q := hφ_ge q
  have hφ_pos : 0 < φ q := lt_of_lt_of_le zero_lt_one hφ_ge1
  have hU_pt : ∀ x : Vilenkin.Group m, (‖U x‖₊ : ℝ≥0∞) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (∑ j ∈ Finset.range r, counterexErrTerm m M j (A j)) := by
    intro x
    have hnorm_U : ‖U x‖ ≤ ∑ j ∈ Finset.range r, ((4 : ℝ)⁻¹ ^ (j + 1)) * (fejerL1Const M *
        ((radix m (2 * A j) : ℝ) * (radix m (2 * A j + 1) : ℝ))) := by
      dsimp only [U]
      rw [← Finset.sum_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hφ_pos.le]
      refine (div_le_self (norm_nonneg _) hφ_ge1).trans ((norm_sum_le _ _).trans ?_)
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (norm_fejerMean_le_of_bound hm hM q (integrable_scaledDiffBlock hm _)
          (norm_scaledDiffBlock_le hm _) x) (by positivity)
    have hU_enn : (‖U x‖₊ : ℝ≥0∞) ≤ ∑ j ∈ Finset.range r,
        ENNReal.ofReal (((4 : ℝ)⁻¹ ^ (j + 1)) * (fejerL1Const M *
          ((radix m (2 * A j) : ℝ) * (radix m (2 * A j + 1) : ℝ)))) := by
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
      refine (ENNReal.ofReal_le_ofReal hnorm_U).trans_eq ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ by have := fejerL1Const_nonneg M; positivity)]
    refine ((ENNReal.rpow_le_rpow hU_enn (by norm_num)).trans
      (rpow_half_finset_sum_le (Finset.range r) _)).trans_eq ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ by dsimp [counterexErrTerm]; positivity)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfej_nn : 0 ≤ fejerL1Const M := fejerL1Const_nonneg M
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      Real.mul_rpow (by positivity) (by positivity), inv_four_pow_rpow_half j,
      ← Real.sqrt_eq_rpow]
    rfl
  have hU_int : ∫⁻ x, (‖U x‖₊ : ℝ≥0∞) ^ (1 / 2 : ℝ) ∂(haarMeasure m hm) ≤
      ENNReal.ofReal (∑ j ∈ Finset.range r, counterexErrTerm m M j (A j)) :=
    (lintegral_mono hU_pt).trans (by rw [lintegral_const, measure_univ, mul_one])
  have hV_int : ENNReal.ofReal ((r : ℝ) + 1 +
        ∑ j ∈ Finset.range r, counterexErrTerm m M j (A j)) ≤
      ∫⁻ x, (‖V x‖₊ : ℝ≥0∞) ^ (1 / 2 : ℝ) ∂(haarMeasure m hm) := by
    let cV : ℝ := (2 : ℝ)⁻¹ ^ (r + 1) / Real.sqrt (φ q)
    have hcV_eq : ∀ x : Vilenkin.Group m, (‖V x‖₊ : ℝ≥0∞) ^ (1 / 2 : ℝ) =
        ENNReal.ofReal cV *
          (‖fejerMean m hm q (scaledDiffBlock m (A r)) x‖₊ : ℝ≥0∞) ^ (1 / 2 : ℝ) := by
      intro x
      have hnorm : (‖V x‖₊ : ℝ≥0∞) = ENNReal.ofReal ((4 : ℝ)⁻¹ ^ (r + 1) / φ q) *
          (‖fejerMean m hm q (scaledDiffBlock m (A r)) x‖₊ : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; dsimp only [V]
        rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          Complex.norm_real, Real.norm_of_nonneg hφ_pos.le, mul_div_right_comm]
      rw [hnorm, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ENNReal.ofReal_rpow_of_pos (by positivity), Real.div_rpow (by positivity) hφ_pos.le,
        inv_four_pow_rpow_half r, ← Real.sqrt_eq_rpow]
    simp_rw [hcV_eq]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ENNReal.ofReal ((r : ℝ) + 1 + ∑ j ∈ Finset.range r, counterexErrTerm m M j (A j))
        ≤ ENNReal.ofReal (cV * (((A r - 1 : ℕ) : ℝ) / (2 * (M : ℝ) ^ 3))) :=
          ENNReal.ofReal_le_ofReal ((counterexSeq_bound hm hM2 hM φ hφ_mono hφ_ge hφ_lim r).trans_eq
            (by dsimp [cV]; ring))
      _ = ENNReal.ofReal cV * ENNReal.ofReal (((A r - 1 : ℕ) : ℝ) / (2 * (M : ℝ) ^ 3)) :=
          ENNReal.ofReal_mul (by dsimp [cV]; positivity)
      _ ≤ ENNReal.ofReal cV *
            ∫⁻ x, (‖fejerMean m hm q (scaledDiffBlock m (A r)) x‖₊ : ℝ≥0∞) ^
              (1 / 2 : ℝ) ∂(haarMeasure m hm) :=
          mul_le_mul_of_nonneg_left
            (lintegral_rpow_half_fejerMean_scaledDiffBlock_ge hm hM hAr2) bot_le
  have htri : ∀ x : Vilenkin.Group m, (‖V x‖₊ : ℝ≥0∞) ^ (1 / 2 : ℝ) ≤
      (‖fejerMeanMg m hm q f x / (φ q : ℂ)‖₊ : ℝ≥0∞) ^ (1 / 2 : ℝ) +
        (‖U x‖₊ : ℝ≥0∞) ^ (1 / 2 : ℝ) := fun x ↦ by
    have hV_eq : V x = fejerMeanMg m hm q f x / (φ q : ℂ) - U x := by
      dsimp only [U, V]; rw [hmean_eq x, add_div, Finset.sum_div, add_sub_cancel_left]
    exact (ENNReal.rpow_le_rpow (hV_eq ▸ eNorm_sub_le) (by norm_num)).trans
      (ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num))
  have hcomb : ENNReal.ofReal ((r : ℝ) + 1) +
        ENNReal.ofReal (∑ j ∈ Finset.range r, counterexErrTerm m M j (A j)) ≤
      (∫⁻ x, (‖fejerMeanMg m hm q f x / (φ q : ℂ)‖₊ : ℝ≥0∞) ^ (1 / 2 : ℝ)
          ∂(haarMeasure m hm)) +
        ENNReal.ofReal (∑ j ∈ Finset.range r, counterexErrTerm m M j (A j)) := by
    rw [← ENNReal.ofReal_add (by positivity)
      (Finset.sum_nonneg fun j _ ↦ by dsimp [counterexErrTerm]; positivity)]
    refine hV_int.trans ((lintegral_mono htri).trans ?_)
    have hmeas_sum : Measurable fun x ↦
        (‖fejerMeanMg m hm q f x / (φ q : ℂ)‖₊ : ℝ≥0∞) ^ (1 / 2 : ℝ) := by
      have hdep : DependsOn (fun x ↦ fejerMeanMg m hm q f x) (Finset.range (2 * A r + 1)) := by
        intro x y hxy
        dsimp only
        rw [← fejerMean_martingale_eq hm hf_mg hq_le x,
          ← fejerMean_martingale_eq hm hf_mg hq_le y, fejerMean_def, fejerMean_def]
        congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [partialSum_eq_integral_dirichletKernel hm _ (hf_mg.integrable _),
          partialSum_eq_integral_dirichletKernel hm _ (hf_mg.integrable _)]
        refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
        have hkt : k ≤ radix m (2 * A r + 1) := (Finset.mem_range.mp hk).le.trans hq_le
        dsimp only
        congr 1
        exact dependsOn_dirichletKernel hm hkt fun j hj ↦ by simp [hxy j hj]
      exact ((measurable_of_dependsOn_range hdep).div_const _).eNorm.pow_const _
    rw [lintegral_add_left hmeas_sum]
    exact add_le_add le_rfl hU_int
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hcomb

/-- **Divergence of weighted Fej\'er means on `H_{1/2}(G_m)`** (`lintegral` form): for every
bounded Vilenkin radix `m` and nondecreasing weight `φ : ℕ+ → [1, ∞)` with
`limsup_{n → ∞} (log (n + 1)) ^ 2 / φ n = ⊤`, there exists a martingale `f ∈ H_{1/2}(G_m)`
satisfying `⨆ n : ℕ+, ∫⁻ x, ‖σ_n f(x) / φ(n)‖₊ ^ (1 / 2) dμ(x) = ⊤`. -/
theorem theorem_2_lintegral {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m) (φ : ℕ+ → ℝ)
    (hφ_mono : Monotone φ) (hφ_ge : ∀ n : ℕ+, 1 ≤ φ n)
    (hφ_lim : Filter.limsup (fun n : ℕ+ ↦
      ((Real.log ((n : ℝ) + 1)) ^ 2 / φ n : EReal)) Filter.atTop = ⊤) :
    ∃ f : ℕ → Vilenkin.Group m → ℂ, IsMartingaleHardy m hm (1 / 2) f ∧
      ⨆ n : ℕ+, ∫⁻ x, (‖fejerMeanMg m hm n f x / (φ n : ℂ)‖₊ : ℝ≥0∞) ^ (1 / 2 : ℝ)
        ∂(haarMeasure m hm) = ⊤ := by
  obtain ⟨M, hM⟩ := (isBounded_iff m).1 hbdd
  have hM2 : 2 ≤ M := (hm 0).trans (hM 0)
  let A := counterexSeq m M φ
  have hA_mono : StrictMono A := counterexSeq_strictMono hm hM2 hM φ hφ_mono hφ_ge hφ_lim
  refine ⟨counterexMartingale m A, isMartingaleHardy_counterexMartingale hm hA_mono,
    eq_top_iff.mpr ?_⟩
  have hbound : ∀ r : ℕ, ENNReal.ofReal ((r : ℝ) + 1) ≤
      ⨆ n : ℕ+, ∫⁻ x, (‖fejerMeanMg m hm n (counterexMartingale m A) x /
        (φ n : ℂ)‖₊ : ℝ≥0∞) ^ (1 / 2 : ℝ) ∂(haarMeasure m hm) := fun r ↦
    (lintegral_fejerMean_counterexMartingale_ge hm hM2 hM φ hφ_mono hφ_ge hφ_lim r).trans
      (le_iSup (fun n : ℕ+ ↦ ∫⁻ x, (‖fejerMeanMg m hm n
        (counterexMartingale m A) x / (φ n : ℂ)‖₊ : ℝ≥0∞) ^ (1 / 2 : ℝ)
          ∂(haarMeasure m hm)) _)
  by_contra hlt; push Not at hlt
  have hne : (⨆ n : ℕ+, ∫⁻ x, (‖fejerMeanMg m hm n (counterexMartingale m A) x /
      (φ n : ℂ)‖₊ : ℝ≥0∞) ^ (1 / 2 : ℝ) ∂(haarMeasure m hm)) ≠ ⊤ := lt_top_iff_ne_top.mp hlt
  obtain ⟨r, hr⟩ := exists_nat_gt (⨆ n : ℕ+, ∫⁻ x, (‖fejerMeanMg m hm n
    (counterexMartingale m A) x / (φ n : ℂ)‖₊ : ℝ≥0∞) ^ (1 / 2 : ℝ) ∂(haarMeasure m hm)).toReal
  have hcontr := hbound r
  rw [← ENNReal.ofReal_toReal hne] at hcontr
  have hle := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcontr
  linarith

/-- **Divergence of weighted Fej\'er means on `H_{1/2}(G_m)`**: for every bounded Vilenkin radix
`m` and nondecreasing weight `φ : ℕ+ → [1, ∞)` with `limsup_{n → ∞} (log (n + 1)) ^ 2 / φ n = ⊤`,
there exists a martingale `f ∈ H_{1/2}(G_m)` such that
`⨆ n : ℕ+, (∫⁻ x, ‖σ_n f(x) / φ(n)‖₊ ^ (1 / 2) dμ(x)) ^ 2 = ⊤`. -/
theorem theorem_2 {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m) (φ : ℕ+ → ℝ)
    (hφ_mono : Monotone φ) (hφ_ge : ∀ n : ℕ+, 1 ≤ φ n)
    (hφ_lim : Filter.limsup (fun n : ℕ+ ↦
      ((Real.log ((n : ℝ) + 1)) ^ 2 / φ n : EReal)) Filter.atTop = ⊤) :
    ∃ f : ℕ → Vilenkin.Group m → ℂ, IsMartingaleHardy m hm (1 / 2) f ∧
      ⨆ n : ℕ+, (∫⁻ x, (‖fejerMeanMg m hm n f x / (φ n : ℂ)‖₊ : ℝ≥0∞) ^ (1 / 2 : ℝ)
        ∂(haarMeasure m hm)) ^ (2 : ℝ) = ⊤ := by
  obtain ⟨f, hf, hsup⟩ := theorem_2_lintegral hm hbdd φ hφ_mono hφ_ge hφ_lim
  refine ⟨f, hf, ?_⟩
  rw [← ENNReal.iSup_rpow_of_pos (by norm_num : (0 : ℝ) < 2), hsup,
    ENNReal.top_rpow_of_pos (by norm_num)]

/-! ### 4. Unboundedness of Weighted Maximal Operators (Corollary 1) -/

private lemma exists_isMartingaleHardy_phiMax_lintegral_top {m : ℕ → ℕ}
    (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m) (φ : ℕ+ → ℝ) (hφ_mono : Monotone φ)
    (hφ_ge : ∀ n : ℕ+, 1 ≤ φ n) (hφ_lim : Filter.limsup (fun n : ℕ+ ↦
      ((Real.log ((n : ℝ) + 1)) ^ 2 / φ n : EReal)) Filter.atTop = ⊤) :
    ∃ f : ℕ → Vilenkin.Group m → ℂ, IsMartingaleHardy m hm (1 / 2) f ∧
      ∫⁻ x, (phiFejerMaxMg m hm φ f x) ^ (1 / 2 : ℝ) ∂(haarMeasure m hm) = ⊤ := by
  obtain ⟨f, hf, hsup⟩ := theorem_2_lintegral hm hbdd φ hφ_mono hφ_ge hφ_lim
  refine ⟨f, hf, eq_top_iff.mpr (hsup ▸ iSup_le fun n ↦ lintegral_mono fun x ↦
    ENNReal.rpow_le_rpow ?_ (by norm_num))⟩
  have hr : 0 < φ n := lt_of_lt_of_le zero_lt_one (hφ_ge n)
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hr.le, ENNReal.ofReal_div_of_pos hr, ← coe_nnNorm,
    ENNReal.ofReal_coe_nnreal]
  exact le_phiFejerMaxMg m hm φ n f x

/-- **Unboundedness of weighted Fej\'er maximal operators on `H_{1/2}(G_m)`** (`lintegral` form):
under `limsup_{n → ∞} (log (n + 1)) ^ 2 / φ n = ⊤`, there is no constant `C : ℝ` bounding
`∫⁻ x, (phiFejerMaxMg m hm φ f x) ^ (1 / 2) dμ(x)` by `C * martingaleHardyLinteg m hm (1 / 2) f`
across all `f ∈ H_{1/2}(G_m)`. -/
theorem corollary_1_lintegral {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m) (φ : ℕ+ → ℝ)
    (hφ_mono : Monotone φ) (hφ_ge : ∀ n : ℕ+, 1 ≤ φ n)
    (hφ_lim : Filter.limsup (fun n : ℕ+ ↦
      ((Real.log ((n : ℝ) + 1)) ^ 2 / φ n : EReal)) Filter.atTop = ⊤) :
    ¬ ∃ C : ℝ, ∀ f : ℕ → Vilenkin.Group m → ℂ, IsMartingaleHardy m hm (1 / 2) f →
      ∫⁻ x, (phiFejerMaxMg m hm φ f x) ^ (1 / 2 : ℝ) ∂(haarMeasure m hm) ≤
        ENNReal.ofReal C * martingaleHardyLinteg m hm (1 / 2) f := by
  rintro ⟨C, hC⟩
  obtain ⟨f, hf, hmax_top⟩ :=
    exists_isMartingaleHardy_phiMax_lintegral_top hm hbdd φ hφ_mono hφ_ge hφ_lim
  have hhardy_lt : martingaleHardyLinteg m hm (1 / 2) f < ⊤ := by
    by_contra htop; push Not at htop
    exact hf.2.ne (by rw [martingaleHardyNorm_def, top_le_iff.mp htop,
      ENNReal.top_rpow_of_pos (by norm_num)])
  exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hhardy_lt).not_ge (hmax_top ▸ hC f hf)

/-- **Unboundedness of weighted Fej\'er maximal operators on `H_{1/2}(G_m)`**: under
`limsup_{n → ∞} (log (n + 1)) ^ 2 / φ n = ⊤`, the maximal operator `phiFejerMaxMg m hm φ`
is not bounded from `H_{1/2}(G_m)` to `L_{1/2}(G_m)`. -/
theorem corollary_1 {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m) (φ : ℕ+ → ℝ)
    (hφ_mono : Monotone φ) (hφ_ge : ∀ n : ℕ+, 1 ≤ φ n)
    (hφ_lim : Filter.limsup (fun n : ℕ+ ↦
      ((Real.log ((n : ℝ) + 1)) ^ 2 / φ n : EReal)) Filter.atTop = ⊤) :
    ¬ ∃ C : ℝ, ∀ f : ℕ → Vilenkin.Group m → ℂ, IsMartingaleHardy m hm (1 / 2) f →
      (∫⁻ x, (phiFejerMaxMg m hm φ f x) ^ (1 / 2 : ℝ) ∂(haarMeasure m hm)) ^ (2 : ℝ) ≤
        ENNReal.ofReal C * martingaleHardyNorm m hm (1 / 2) f := by
  rintro ⟨C, hC⟩
  obtain ⟨f, hf, hmax_top⟩ :=
    exists_isMartingaleHardy_phiMax_lintegral_top hm hbdd φ hφ_mono hφ_ge hφ_lim
  have hlhs_top : (∫⁻ x, (phiFejerMaxMg m hm φ f x) ^ (1 / 2 : ℝ)
      ∂(haarMeasure m hm)) ^ (2 : ℝ) = ⊤ := by
    rw [hmax_top, ENNReal.top_rpow_of_pos (by norm_num)]
  exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2).not_ge (hlhs_top ▸ hC f hf)

/-! ### 5. Intended-Domain Non-Vacuity Witnesses -/

/-- The non-constant alternating radix sequence `m = (2, 3, 2, 3, ...)` is a bounded Vilenkin
radix (`∀ k, 2 ≤ m k` and `IsBounded m`). -/
theorem isBounded_altTwoThree :
    let m : ℕ → ℕ := fun k ↦ if k % 2 = 0 then 2 else 3
    (∀ k, 2 ≤ m k) ∧ IsBounded m := by
  refine ⟨fun k ↦ by dsimp only; split_ifs <;> decide, ?_⟩
  exact (isBounded_iff _).mpr ⟨3, fun k ↦ by split_ifs <;> decide⟩

/-- Joint non-vacuity check on the non-constant bounded Vilenkin group with alternating radix
`m = (2, 3, 2, 3, ...)` and weight `φ(n) = log(n + 1) + 1`, showing all hypotheses of the
unboundedness results are simultaneously satisfied. -/
theorem theorem_2_corollary_1_joint_nonvacuous :
    let m : ℕ → ℕ := fun k ↦ if k % 2 = 0 then 2 else 3
    let φ : ℕ+ → ℝ := fun n ↦ Real.log ((n : ℝ) + 1) + 1
    (∀ k, 2 ≤ m k) ∧ IsBounded m ∧ m 0 ≠ m 1 ∧ Monotone φ ∧ (∀ n : ℕ+, 1 ≤ φ n) ∧
      Filter.limsup (fun n : ℕ+ ↦
        ((Real.log ((n : ℝ) + 1)) ^ 2 / φ n : EReal)) Filter.atTop = ⊤ := by
  let m : ℕ → ℕ := fun k ↦ if k % 2 = 0 then 2 else 3
  let φ : ℕ+ → ℝ := fun n ↦ Real.log ((n : ℝ) + 1) + 1
  obtain ⟨hm, hbdd⟩ := isBounded_altTwoThree
  refine ⟨hm, hbdd, by decide, fun a b hab ↦ ?_, fun n ↦ ?_, ?_⟩
  · have ha_pos : (0 : ℝ) < (a : ℝ) + 1 := by positivity
    have habR : (a : ℝ) + 1 ≤ (b : ℝ) + 1 :=
      by exact_mod_cast Nat.succ_le_succ (Subtype.coe_le_coe.mpr hab)
    have hlog := Real.log_le_log ha_pos habR
    change Real.log ((a : ℝ) + 1) + 1 ≤ Real.log ((b : ℝ) + 1) + 1
    linarith
  · have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : 1 ≤ (n : ℕ) + 1)
    linarith [Real.log_nonneg h1]
  · have hfreq : ∀ B : ℝ, ∃ᶠ n : ℕ+ in Filter.atTop,
        (B : EReal) ≤ ((Real.log ((n : ℝ) + 1)) ^ 2 / φ n : EReal) := by
      intro B; rw [Filter.frequently_atTop]; intro N₀
      obtain ⟨K, hK⟩ := exists_nat_gt (Real.exp (B + 1))
      let n : ℕ+ := ⟨max (N₀ : ℕ) (max K 1), lt_of_lt_of_le (by omega) (le_max_right _ _)⟩
      refine ⟨n, Subtype.coe_le_coe.mp (le_max_left _ _), EReal.coe_le_coe_iff.mpr ?_⟩
      have hn_gt : Real.exp (B + 1) < (n : ℝ) + 1 := by
        have hKn : (K : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_left K 1).trans (le_max_right _ _)
        linarith
      have hlog_ge : B + 1 ≤ Real.log ((n : ℝ) + 1) :=
        (Real.log_exp _).symm.le.trans (Real.log_le_log (Real.exp_pos _) hn_gt.le)
      have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 1) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ (n : ℕ) + 1))
      have hdiv : Real.log ((n : ℝ) + 1) - 1 ≤ (Real.log ((n : ℝ) + 1)) ^ 2 / φ n := by
        rw [le_div_iff₀ (by dsimp [φ]; linarith)]; dsimp [φ]; nlinarith
      exact (by linarith : B ≤ Real.log ((n : ℝ) + 1) - 1).trans hdiv
    have hge : ∀ B : ℝ, (B : EReal) ≤ Filter.limsup (fun n : ℕ+ ↦
        ((Real.log ((n : ℝ) + 1)) ^ 2 / φ n : EReal)) Filter.atTop :=
      fun B ↦ Filter.le_limsup_of_frequently_le (hfreq B) (by isBoundedDefault)
    set L := Filter.limsup (fun n : ℕ+ ↦
      ((Real.log ((n : ℝ) + 1)) ^ 2 / φ n : EReal)) Filter.atTop
    by_contra hne
    have hbot : L ≠ ⊥ := fun hb ↦ by
      have h0 := hge 0; rw [hb] at h0; exact absurd h0 (by simp)
    have hcoe : (L.toReal : EReal) = L := EReal.coe_toReal hne hbot
    have hcontr : (L.toReal + 1 : EReal) ≤ (L.toReal : EReal) :=
      (hge (L.toReal + 1)).trans_eq hcoe.symm
    rw [← EReal.coe_one, ← EReal.coe_add, EReal.coe_le_coe_iff] at hcontr
    linarith

end Papers.arxiv_1410_6416
