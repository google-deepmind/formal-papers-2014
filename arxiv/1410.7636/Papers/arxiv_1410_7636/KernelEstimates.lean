module

public import PaperLib.Analysis.WalshSeries.Kernels

/-!
# Walsh–Fejér Kernel Estimates, Binary Run Lower Bounds, and the Index Set $\mathbb{A}_{0,2}$

Pointwise and cylinder-integral estimates for Walsh–Fejér kernels on the Cantor dyadic group
$G = (\mathbb{Z}/2\mathbb{Z})^{\mathbb{N}}$, together with the index set $\mathbb{A}_{0,2}$ and
statement-sharpness counterexamples for `arXiv:1410.7636v1`:

1. **Goginava's shifted Fejér kernel cylinder bounds**: explicit upper bounds for
   $\int_{I_M} |K_n(x + t)| \, d\mu(t)$ on $I_{l+1}(e_k + e_l)$ ($k < l < M < \log_2 n$) and
   $I_M(e_k)$ ($k < M < \log_2 n$), plus counterexamples for $k = l$ and $k > l$.
2. **Tephnadze's run-block Fejér kernel lower bound and global $L^{1/2}$ estimate**: pointwise
   lower bound $n |K_n(x)| \ge 2^{2 l_i} / 16$ on $I_{l_i + 1}(e_{l_i - 1} + e_{l_i})$
   ($l_i \ge 1$), counterexamples at $l_1 = 0$ ($n = 3, 7$), and the unconditional global bound
   $V(n) / 32 \le \int_G (n |K_n(x)|)^{1/2} \, d\mu(x)$ for all $n \in \mathbb{N}$.
3. **Index set $\mathbb{A}_{0,2}$ and Fine's constant**: binary-digit definition and
   strictly-increasing-exponent characterization of `Papers.«arxiv-1410.7636».walshSetA02`,
   dyadic block closure and cardinality $2^{k-3}$ in $(2^k, 2^{k+1})$, exact identity
   $q |K_q(x)| = 1$ on $I_2(e_0 + e_1)$, and disproof of the misquoted limit $(4 \log 2)^{-1}$
   for $(n \log n)^{-1} \sum_{k=1}^n V(k)$.

## Main declarations

* `Papers.«arxiv-1410.7636».integral_originDyadicCylinder_abs_walshFejerKernel_le_of_bitPair`,
  `Papers.«arxiv-1410.7636».exists_const_lemma_goginava_bitPair`,
  `Papers.«arxiv-1410.7636».not_exists_const_lemma_goginava_unrestricted_eq`,
  `Papers.«arxiv-1410.7636».not_exists_const_lemma_goginava_unrestricted_ne`,
  `Papers.«arxiv-1410.7636».integral_originDyadicCylinder_abs_walshFejerKernel_le_of_bitVec`,
  `Papers.«arxiv-1410.7636».exists_const_lemma_goginava_bitVec`.
* `Papers.«arxiv-1410.7636».IsBinRunDecomp.le_mul_abs_walshFejerKernel`,
  `Papers.«arxiv-1410.7636».mul_abs_walshFejerKernel_three_bitVec_zero_add_one`,
  `Papers.«arxiv-1410.7636».exists_mem_dyadicCylinder_one_walshFejerKernel_seven_eq_zero`,
  `Papers.«arxiv-1410.7636».not_exists_one_cylinder_lemma_tephnadze_seven`,
  `Papers.«arxiv-1410.7636».natBinVariation_div_le_integral_rpow_half_mul_walshFejerKernel`.
* `Papers.«arxiv-1410.7636».walshSetA02`, `Papers.«arxiv-1410.7636».walshSetA02_def`,
  `Papers.«arxiv-1410.7636».mem_walshSetA02`,
  `Papers.«arxiv-1410.7636».mem_walshSetA02_iff_exists_strictMono`,
  `Papers.«arxiv-1410.7636».instDecidableMemWalshSetA02`,
  `Papers.«arxiv-1410.7636».sub_two_pow_mem_walshSetA02`,
  `Papers.«arxiv-1410.7636».card_Ioo_two_pow_filter_walshSetA02`,
  `Papers.«arxiv-1410.7636».mul_abs_walshFejerKernel_eq_one_of_mem_walshSetA02`,
  `Papers.«arxiv-1410.7636».not_tendsto_sum_natBinVariation_quarter_log2`.

## Source correspondence

* `arXiv:1410.7636v1` (`main.tex`):
  - Lemma 2 (Goginava, lines 452–469):
    `integral_originDyadicCylinder_abs_walshFejerKernel_le_of_bitPair`,
    `exists_const_lemma_goginava_bitPair`,
    `integral_originDyadicCylinder_abs_walshFejerKernel_le_of_bitVec`,
    `exists_const_lemma_goginava_bitVec`.
  - Lemma 3 (Tephnadze, lines 474–545): `IsBinRunDecomp.le_mul_abs_walshFejerKernel`,
    `natBinVariation_div_le_integral_rpow_half_mul_walshFejerKernel`.
  - Lines 182–184 and 845–870: `walshSetA02`, `mem_walshSetA02_iff_exists_strictMono`,
    `sub_two_pow_mem_walshSetA02`, `card_Ioo_two_pow_filter_walshSetA02`,
    `mul_abs_walshFejerKernel_eq_one_of_mem_walshSetA02`.
  - Lines 978–982: `not_tendsto_sum_natBinVariation_quarter_log2`.

## Formalization notes

* In `arXiv:1410.7636v1` (`main.tex`, lines 453–458, Lemma 2), the condition
  $k < l$ is omitted (later supplied at line 617); without $k < l$, the inequality fails for both
  $k = l$ (`not_exists_const_lemma_goginava_unrestricted_eq`) and $k > l$
  (`not_exists_const_lemma_goginava_unrestricted_ne`). At line 463, $m$ is misprinted for $k$.
* In `arXiv:1410.7636v1` (`main.tex`, lines 474–482 and 539–543, Lemma 3),
  $l_1 = 0$ is included although $e_{l_i - 1}$ is undefined at $l_i = 0$; moreover,
  $3 |K_3(e_0 + e_1)| = 0$ (`mul_abs_walshFejerKernel_three_bitVec_zero_add_one`) and every
  $1$-cylinder $I_1(y)$ contains a zero of $K_7$
  (`exists_mem_dyadicCylinder_one_walshFejerKernel_seven_eq_zero`,
  `not_exists_one_cylinder_lemma_tephnadze_seven`). The bound holds for all $l_i \ge 1$, and the
  global $L^{1/2}$ lower bound holds unconditionally for all $n \in \mathbb{N}$
  (`natBinVariation_div_le_integral_rpow_half_mul_walshFejerKernel`).
* In `arXiv:1410.7636v1` (`main.tex`, lines 978–982), Fine's limit for
  $(n \log n)^{-1} \sum_{k=1}^n V(k)$ is quoted as $(4 \log 2)^{-1}$ instead of $(2 \log 2)^{-1}$
  (`not_tendsto_sum_natBinVariation_quarter_log2`).
-/

public section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_1410_7636

/-! ### Private Combinatorial and Kernel Helpers -/

private lemma zmod2_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

private lemma sum_range_two_pow_real (K : ℕ) :
    ∑ q ∈ Finset.range K, (2 : ℝ) ^ q = (2 : ℝ) ^ K - 1 := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

private lemma sum_range_four_pow_real (K : ℕ) :
    ∑ q ∈ Finset.range K, (4 : ℝ) ^ q = ((4 : ℝ) ^ K - 1) / 3 := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

private lemma sum_range_two_pow_nat_add_one (K : ℕ) :
    (∑ q ∈ Finset.range K, 2 ^ q) + 1 = 2 ^ K := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ, pow_succ]; omega

private lemma sum_strictMono_filter_lt_le {s : ℕ} {b : Fin s → ℕ} (hb : StrictMono b)
    (M : ℕ) (f : ℕ → ℝ) (hf : ∀ q, 0 ≤ f q) :
    ∑ r ∈ Finset.univ.filter (fun r : Fin s ↦ b r < M), f (b r) ≤ ∑ q ∈ Finset.range M, f q := by
  rw [← Finset.sum_image (f := f) fun _ _ _ _ h ↦ hb.injective h]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq ↦ ?_) (fun q _ _ ↦ hf q)
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
  exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2

private lemma sum_strictMono_lt_two_pow {s : ℕ} {b : Fin s → ℕ} (hb : StrictMono b) (t : Fin s) :
    ∑ i ∈ Finset.univ.filter (· < t), 2 ^ b i < 2 ^ b t := by
  rw [← Finset.sum_image (f := (2 ^ ·)) fun _ _ _ _ h ↦ hb.injective h]
  have hle := Finset.sum_le_sum_of_subset (f := (2 ^ ·))
    (show (Finset.univ.filter (· < t)).image b ⊆ Finset.range (b t) from fun q hq ↦ by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
      exact Finset.mem_range.mpr (hb (Finset.mem_filter.mp hi).2))
  have hpow := sum_range_two_pow_nat_add_one (b t); omega

private lemma mul_abs_walshFejerKernel_le_sum_bits {s : ℕ} (b : Fin s → ℕ) (hb : StrictMono b)
    (x : CantorGroup) :
    ((∑ i : Fin s, 2 ^ b i : ℕ) : ℝ) * |walshFejerKernel (∑ i : Fin s, 2 ^ b i) x| ≤
      (∑ r : Fin s, (2 : ℝ) ^ b r * |walshFejerKernel (2 ^ b r) x|) +
      ∑ t : Fin s, ((∑ i ∈ Finset.univ.filter (· < t), 2 ^ b i : ℕ) : ℝ) *
        |walshDirichletKernel (2 ^ b t) x| := by
  have heq := congrArg abs (mul_walshFejerKernel_eq_sum_bits b hb x)
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at heq; rw [heq]
  refine (abs_add_le _ _).trans (add_le_add
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ ?_))
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ ?_)))
  · rw [abs_mul, abs_mul, Finset.abs_prod, Finset.prod_eq_one (fun _ _ ↦ abs_walshPaley _ x),
      one_mul, abs_of_nonneg (by positivity)]
  · rw [abs_mul, abs_mul, Finset.abs_prod, Finset.prod_eq_one (fun _ _ ↦ abs_walshPaley _ x),
      one_mul, abs_of_nonneg (Nat.cast_nonneg _)]

private lemma mem_dyadicCylinder_add_origin {m M : ℕ} (hmM : m ≤ M) {z x t : CantorGroup}
    (hx : x ∈ dyadicCylinder m z) (ht : t ∈ originDyadicCylinder M) :
    x + t ∈ dyadicCylinder m z :=
  mem_dyadicCylinder.mpr fun j hj ↦ by
    rw [Pi.add_apply, mem_dyadicCylinder.mp hx j hj,
      mem_originDyadicCylinder.mp ht j (lt_of_lt_of_le hj hmM), add_zero]

private lemma mem_origin_of_bitPair_of_le {k l m : ℕ} (hkl : k < l) (hmk : m ≤ k)
    {y : CantorGroup} (hy : y ∈ dyadicCylinder (l + 1) (cantorBitVec k + cantorBitVec l)) :
    y ∈ originDyadicCylinder m :=
  mem_originDyadicCylinder.mpr fun j hj ↦ by
    have hjy := mem_dyadicCylinder.mp hy j (by omega)
    rwa [Pi.add_apply, cantorBitVec_apply_of_ne (by omega), cantorBitVec_apply_of_ne (by omega),
      add_zero] at hjy

private lemma not_mem_origin_of_bitPair_of_gt {k l m : ℕ} (hkl : k < l) (hkm : k < m)
    {y : CantorGroup} (hy : y ∈ dyadicCylinder (l + 1) (cantorBitVec k + cantorBitVec l)) :
    y ∉ originDyadicCylinder m := fun h0 ↦ by
  have h1 := mem_dyadicCylinder.mp hy k (by omega)
  rw [Pi.add_apply, cantorBitVec_apply_self, cantorBitVec_apply_of_ne hkl.ne, add_zero] at h1
  exact one_ne_zero (h1.symm.trans (mem_originDyadicCylinder.mp h0 k hkm))

private lemma mem_bitVec_of_bitPair {k l m : ℕ} (hml : m ≤ l)
    {y : CantorGroup} (hy : y ∈ dyadicCylinder (l + 1) (cantorBitVec k + cantorBitVec l)) :
    y ∈ dyadicCylinder m (cantorBitVec k) :=
  mem_dyadicCylinder.mpr fun j hj ↦ by
    have hjy := mem_dyadicCylinder.mp hy j (by omega)
    rwa [Pi.add_apply, cantorBitVec_apply_of_ne (show j ≠ l by omega), add_zero] at hjy

private lemma integrableOn_abs_walshFejerKernel_add_left (n M : ℕ) (x : CantorGroup) :
    IntegrableOn (fun t ↦ |walshFejerKernel n (x + t)|) (originDyadicCylinder M) cantorMeasure :=
  ((measurePreserving_add_left_cantorMeasure x).integrable_comp_of_integrable
    (integrable_walshFejerKernel n).abs).integrableOn

private lemma exists_strictMono_natBitSupport (n : ℕ) :
    ∃ (s : ℕ) (b : Fin s → ℕ), StrictMono b ∧ (∀ i, b i ∈ natBitSupport n) ∧
      (∀ q ∈ natBitSupport n, ∃ i, b i = q) ∧ ∑ i : Fin s, 2 ^ b i = n := by
  let s := (natBitSupport n).card
  let emb := (natBitSupport n).orderEmbOfFin rfl
  refine ⟨s, fun i ↦ emb i, emb.strictMono,
    fun i ↦ Finset.orderEmbOfFin_mem (natBitSupport n) rfl i, fun q hq ↦ ?_, ?_⟩
  · have himg : q ∈ (Finset.univ : Finset (Fin s)).map emb.toEmbedding := by
      rwa [Finset.map_orderEmbOfFin_univ]
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp himg
    exact ⟨i, hi⟩
  · rw [show (∑ i : Fin s, 2 ^ (emb i)) =
      ∑ q ∈ (Finset.univ : Finset (Fin s)).map emb.toEmbedding, 2 ^ q from
        (Finset.sum_map _ _ _).symm, Finset.map_orderEmbOfFin_univ, sum_two_pow_natBitSupport]

private lemma sum_fejer_lt_succ_le {s k : ℕ} {b : Fin s → ℕ} (hb : StrictMono b) {y : CantorGroup}
    (horig : ∀ m ≤ k, y ∈ originDyadicCylinder m) :
    (∑ r ∈ Finset.univ.filter (fun r : Fin s ↦ b r < k + 1),
      (2 : ℝ) ^ b r * |walshFejerKernel (2 ^ b r) y|) ≤ 2 * (4 : ℝ) ^ k := by
  have hpt : ∀ r ∈ Finset.univ.filter (fun r : Fin s ↦ b r < k + 1),
      (2 : ℝ) ^ b r * |walshFejerKernel (2 ^ b r) y| ≤ (4 : ℝ) ^ b r := fun r hr ↦ by
    have hbr : b r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_filter.mp hr).2
    rw [walshFejerKernel_two_pow_of_mem_origin (horig (b r) hbr),
      abs_of_nonneg (by positivity), show (4 : ℝ) ^ b r = (2 : ℝ) ^ b r * (2 : ℝ) ^ b r by
        rw [← mul_pow]; norm_num]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ b r := one_le_pow₀ (by norm_num)
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (b r)]
  refine (Finset.sum_le_sum hpt).trans
    ((sum_strictMono_filter_lt_le hb (k + 1) (fun q ↦ (4 : ℝ) ^ q) fun _ ↦ by positivity).trans ?_)
  rw [sum_range_four_pow_real, pow_succ]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) k]

private lemma sum_dirichlet_le_two_mul_four_pow {s k : ℕ} {b : Fin s → ℕ} (hb : StrictMono b)
    {y : CantorGroup} (horig : ∀ m ≤ k, y ∈ originDyadicCylinder m)
    (hnot : ∀ m > k, y ∉ originDyadicCylinder m) :
    (∑ t : Fin s, ((∑ i ∈ Finset.univ.filter (· < t), 2 ^ b i : ℕ) : ℝ) *
      |walshDirichletKernel (2 ^ b t) y|) ≤ 2 * (4 : ℝ) ^ k := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin s)) (fun t ↦ b t < k + 1)]
  have hhi : (∑ t ∈ Finset.univ.filter (fun t : Fin s ↦ ¬b t < k + 1),
      ((∑ i ∈ Finset.univ.filter (· < t), 2 ^ b i : ℕ) : ℝ) *
        |walshDirichletKernel (2 ^ b t) y|) = 0 :=
    Finset.sum_eq_zero fun t ht ↦ by
      have hgt : k < b t := by have := (Finset.mem_filter.mp ht).2; omega
      rw [walshDirichletKernel_two_pow, ite_eq_right (hnot (b t) hgt), abs_zero, mul_zero]
  rw [hhi, add_zero]
  have hpt : ∀ t ∈ Finset.univ.filter (fun t : Fin s ↦ b t < k + 1),
      ((∑ i ∈ Finset.univ.filter (· < t), 2 ^ b i : ℕ) : ℝ) *
        |walshDirichletKernel (2 ^ b t) y| ≤ (4 : ℝ) ^ b t := fun t ht ↦ by
    have hbt : b t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_filter.mp ht).2
    rw [walshDirichletKernel_two_pow, ite_eq_left (horig (b t) hbt),
      abs_of_nonneg (by positivity), show (4 : ℝ) ^ b t = (2 : ℝ) ^ b t * (2 : ℝ) ^ b t by
        rw [← mul_pow]; norm_num]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (sum_strictMono_lt_two_pow hb t).le) (by positivity)
  refine (Finset.sum_le_sum hpt).trans
    ((sum_strictMono_filter_lt_le hb (k + 1) (fun q ↦ (4 : ℝ) ^ q) fun _ ↦ by positivity).trans ?_)
  rw [sum_range_four_pow_real, pow_succ]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) k]

private lemma mul_abs_walshFejerKernel_le_of_bitPair {k l n : ℕ} (hkl : k < l)
    {y : CantorGroup} (hy : y ∈ dyadicCylinder (l + 1) (cantorBitVec k + cantorBitVec l)) :
    (n : ℝ) * |walshFejerKernel n y| ≤ 5 * (2 : ℝ) ^ (l + k) := by
  obtain ⟨s, b, hb, -, -, hsum_b⟩ := exists_strictMono_natBitSupport n
  have hmain := mul_abs_walshFejerKernel_le_sum_bits b hb y
  rw [hsum_b] at hmain
  have hF_split : (∑ r : Fin s, (2 : ℝ) ^ b r * |walshFejerKernel (2 ^ b r) y|) =
      (∑ r ∈ Finset.univ.filter (fun r : Fin s ↦ b r < k + 1),
        (2 : ℝ) ^ b r * |walshFejerKernel (2 ^ b r) y|) +
      (∑ r ∈ Finset.univ.filter (fun r : Fin s ↦ k < b r ∧ b r < l + 1),
        (2 : ℝ) ^ b r * |walshFejerKernel (2 ^ b r) y|) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin s)) (fun r ↦ b r < k + 1)]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun r ↦ b r < l + 1)]
    have hhi : (∑ r ∈ (Finset.univ.filter (fun r : Fin s ↦ ¬b r < k + 1)).filter
        (fun r ↦ ¬b r < l + 1), (2 : ℝ) ^ b r * |walshFejerKernel (2 ^ b r) y|) = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hr
        rw [walshFejerKernel_two_pow_eq_zero_of_mem_bitPair hkl (by omega) hy, abs_zero, mul_zero]
    rw [hhi, add_zero]
    refine Finset.sum_congr
      (by ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      fun _ _ ↦ rfl
  have hF_lo := sum_fejer_lt_succ_le hb fun _ hm ↦ mem_origin_of_bitPair_of_le hkl hm hy
  have hF_mid : (∑ r ∈ Finset.univ.filter (fun r : Fin s ↦ k < b r ∧ b r < l + 1),
      (2 : ℝ) ^ b r * |walshFejerKernel (2 ^ b r) y|) ≤ (2 : ℝ) ^ (l + k) := by
    have hpt : ∀ r ∈ Finset.univ.filter (fun r : Fin s ↦ k < b r ∧ b r < l + 1),
        (2 : ℝ) ^ b r * |walshFejerKernel (2 ^ b r) y| ≤
          (2 : ℝ) ^ b r * ((2 : ℝ) ^ k / 2) := fun r hr ↦ by
      obtain ⟨hk_lt, hl_lt⟩ := (Finset.mem_filter.mp hr).2
      have hmem := mem_bitVec_of_bitPair (Nat.lt_succ_iff.mp hl_lt) hy
      rw [walshFejerKernel_two_pow_of_mem_bitVec hk_lt hmem,
        abs_of_nonneg (by positivity), zpow_sub_one₀ two_ne_zero, zpow_natCast, div_eq_mul_inv]
    have hsub : (Finset.univ.filter (fun r : Fin s ↦ k < b r ∧ b r < l + 1)) ⊆
        Finset.univ.filter (fun r : Fin s ↦ b r < l + 1) := fun r hr ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ r, (Finset.mem_filter.mp hr).2.2⟩
    refine (Finset.sum_le_sum hpt).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans ?_)
    refine (sum_strictMono_filter_lt_le hb (l + 1)
      (fun q ↦ (2 : ℝ) ^ q * ((2 : ℝ) ^ k / 2)) fun _ ↦ by positivity).trans ?_
    rw [← Finset.sum_mul, sum_range_two_pow_real, pow_succ, pow_add]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) l]
  have hD := sum_dirichlet_le_two_mul_four_pow hb
    (fun _ hm ↦ mem_origin_of_bitPair_of_le hkl hm hy)
    (fun _ hm ↦ not_mem_origin_of_bitPair_of_gt hkl hm hy)
  have h4k : (4 : ℝ) ^ k ≤ (2 : ℝ) ^ (l + k) := by
    rw [show (4 : ℝ) ^ k = (2 : ℝ) ^ (k + k) by rw [pow_add, ← mul_pow]; norm_num]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

private lemma abs_walshFejerKernel_le_of_bitVec {M k n : ℕ} (hkM : k < M) (hn : 2 ^ M < n)
    {y : CantorGroup} (hy : y ∈ dyadicCylinder M (cantorBitVec k)) :
    |walshFejerKernel n y| ≤ 6 * (2 : ℝ) ^ k := by
  obtain ⟨s, b, hb, -, -, hsum_b⟩ := exists_strictMono_natBitSupport n
  have hmain := mul_abs_walshFejerKernel_le_sum_bits b hb y
  rw [hsum_b] at hmain
  have hy_orig : ∀ m ≤ k, y ∈ originDyadicCylinder m := fun m hm ↦
    mem_originDyadicCylinder.mpr fun j hj ↦ by
      have hjy := mem_dyadicCylinder.mp hy j (by omega)
      rwa [cantorBitVec_apply_of_ne (by omega)] at hjy
  have hy_not_orig : ∀ m > k, y ∉ originDyadicCylinder m := fun m hm h0 ↦ by
    have h1 := mem_dyadicCylinder.mp hy k hkM
    rw [cantorBitVec_apply_self] at h1
    exact one_ne_zero (h1.symm.trans (mem_originDyadicCylinder.mp h0 k hm))
  have hK_hi : ∀ m > k, |walshFejerKernel (2 ^ m) y| ≤ (2 : ℝ) ^ k / 2 := fun m hm ↦ by
    by_cases hmem : y ∈ dyadicCylinder m (cantorBitVec k)
    · rw [walshFejerKernel_two_pow_of_mem_bitVec hm hmem, abs_of_nonneg (by positivity),
        zpow_sub_one₀ two_ne_zero, zpow_natCast, div_eq_mul_inv]
    · have hnot_other : ∀ t < m, y ∉ dyadicCylinder m (cantorBitVec t) := fun t _ hyt ↦ by
        by_cases htk : t = k
        · exact hmem (htk ▸ hyt)
        · have h1 := mem_dyadicCylinder.mp hy k hkM
          have h0 := mem_dyadicCylinder.mp hyt k hm
          rw [cantorBitVec_apply_self] at h1
          rw [cantorBitVec_apply_of_ne (Ne.symm htk)] at h0
          exact one_ne_zero (h1.symm.trans h0)
      rw [walshFejerKernel_two_pow_eq_zero_of_not_mem (hy_not_orig m hm) hnot_other, abs_zero]
      positivity
  have hF_lo := sum_fejer_lt_succ_le hb hy_orig
  have hF_hi : (∑ r ∈ Finset.univ.filter (fun r : Fin s ↦ ¬b r < k + 1),
      (2 : ℝ) ^ b r * |walshFejerKernel (2 ^ b r) y|) ≤ (n : ℝ) * ((2 : ℝ) ^ k / 2) := by
    have hpt : ∀ r ∈ Finset.univ.filter (fun r : Fin s ↦ ¬b r < k + 1),
        (2 : ℝ) ^ b r * |walshFejerKernel (2 ^ b r) y| ≤
          (2 : ℝ) ^ b r * ((2 : ℝ) ^ k / 2) := fun r hr ↦ by
      have hgt : k < b r := by have := (Finset.mem_filter.mp hr).2; omega
      exact mul_le_mul_of_nonneg_left (hK_hi (b r) hgt) (by positivity)
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ ↦ by positivity).trans (by exact_mod_cast hsum_b.le)
  have hD := sum_dirichlet_le_two_mul_four_pow hb hy_orig hy_not_orig
  have hF_all : (∑ r : Fin s, (2 : ℝ) ^ b r * |walshFejerKernel (2 ^ b r) y|) ≤
      2 * (4 : ℝ) ^ k + (n : ℝ) * ((2 : ℝ) ^ k / 2) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin s)) (fun r ↦ b r < k + 1)]
    exact add_le_add hF_lo hF_hi
  have h2k_le_n : (2 : ℝ) ^ k ≤ (n : ℝ) := by
    exact_mod_cast (lt_trans (Nat.pow_lt_pow_right one_lt_two hkM) hn).le
  have h4k_le : (4 : ℝ) ^ k ≤ (n : ℝ) * (2 : ℝ) ^ k := by
    rw [show (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k by rw [← mul_pow]; norm_num]
    exact mul_le_mul_of_nonneg_right h2k_le_n (by positivity)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast lt_trans (Nat.two_pow_pos M) hn
  have h2k_nn : 0 ≤ (2 : ℝ) ^ k := by positivity
  exact le_of_mul_le_mul_left (by nlinarith) hn_pos

/-! ### 1. Goginava's Shifted Fejér Kernel Bounds and Sharpness Counterexamples -/

/-- Shifted Fejér kernel cylinder bound on double-bit complement cylinders
$I_{l+1}(e_k + e_l)$ for $k < l < M$ and $2^M < n$:
$$\int_{I_M} |K_n(x + t)| \, d\mu(t) \le \frac{5 \cdot 2^{l + k}}{n \cdot 2^M}.$$ -/
theorem integral_originDyadicCylinder_abs_walshFejerKernel_le_of_bitPair
    {M k l n : ℕ} (hkl : k < l) (hlM : l < M) (hn : 2 ^ M < n) {x : CantorGroup}
    (hx : x ∈ dyadicCylinder (l + 1) (cantorBitVec k + cantorBitVec l)) :
    ∫ t in originDyadicCylinder M, |walshFejerKernel n (x + t)| ∂cantorMeasure ≤
      (5 * (2 : ℝ) ^ (l + k)) / ((n : ℝ) * (2 : ℝ) ^ M) := by
  have hn_pos : (0 : ℝ) < n := by
    have : 0 < n := lt_trans (Nat.two_pow_pos M) hn
    exact_mod_cast this
  have hint := integrableOn_abs_walshFejerKernel_add_left n M x
  have hmono := setIntegral_mono_on hint
    (integrableOn_const (C := 5 * (2 : ℝ) ^ (l + k) / (n : ℝ)) (hs := measure_ne_top _ _))
    (measurableSet_originDyadicCylinder M) fun t ht ↦ by
      rw [le_div_iff₀ hn_pos, mul_comm]
      exact mul_abs_walshFejerKernel_le_of_bitPair hkl
        (mem_dyadicCylinder_add_origin (by omega) hx ht)
  rw [setIntegral_const, smul_eq_mul, cantorMeasure_real_originDyadicCylinder, inv_pow] at hmono
  exact hmono.trans_eq (by ring)

/-- Existential form of the shifted Fejér kernel cylinder bound on double-bit cylinders
$I_{l+1}(e_k + e_l)$ for $k < l < M$ and $2^M < n$. -/
theorem exists_const_lemma_goginava_bitPair :
    ∃ c : ℝ, 0 < c ∧ ∀ {M k l n : ℕ}, k < l → l < M → 2 ^ M < n →
      ∀ {x : CantorGroup}, x ∈ dyadicCylinder (l + 1) (cantorBitVec k + cantorBitVec l) →
        ∫ t in originDyadicCylinder M, |walshFejerKernel n (x + t)| ∂cantorMeasure ≤
          (c * (2 : ℝ) ^ (l + k)) / ((n : ℝ) * (2 : ℝ) ^ M) :=
  ⟨5, by norm_num, fun {_ _ _ _} hkl hlM hn {_} hx ↦
    integral_originDyadicCylinder_abs_walshFejerKernel_le_of_bitPair hkl hlM hn hx⟩

/-- Failure of the double-bit shifted Fejér kernel bound when $k = l = 0$ and $M = 2$:
no constant $c \in \mathbb{R}$ bounds $\int_{I_2} |K_n(x + t)| \, d\mu(t)$ by $c / (4 n)$
for all $n > 4$ and $x \in I_1(e_0 + e_0) = I_1$. -/
theorem not_exists_const_lemma_goginava_unrestricted_eq :
    ¬ ∃ c : ℝ, ∀ n : ℕ, 2 ^ 2 < n →
      ∀ x ∈ dyadicCylinder (0 + 1) (cantorBitVec 0 + cantorBitVec 0),
        ∫ t in originDyadicCylinder 2, |walshFejerKernel n (x + t)| ∂cantorMeasure ≤
          (c * (2 : ℝ) ^ (0 + 0)) / ((n : ℝ) * (2 : ℝ) ^ 2) := by
  rintro ⟨c, hc⟩
  obtain ⟨N, hN⟩ := exists_nat_gt c
  let m : ℕ := max 3 N
  have hm3 : 3 ≤ m := le_max_left 3 N
  have h0_mem : (0 : CantorGroup) ∈ dyadicCylinder (0 + 1) (cantorBitVec 0 + cantorBitVec 0) := by
    rw [CantorGroup.add_self_eq_zero]; exact self_mem_dyadicCylinder 1 0
  have hbound := hc (2 ^ m) (Nat.pow_lt_pow_right one_lt_two (by omega)) 0 h0_mem
  have hint := integrableOn_abs_walshFejerKernel_add_left (2 ^ m) 2 0
  have hsub : originDyadicCylinder m ⊆ originDyadicCylinder 2 :=
    originDyadicCylinder_anti (by omega)
  have hset_le := setIntegral_mono_set hint (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
    (Filter.Eventually.of_forall fun _ ht ↦ hsub ht)
  have hconst_le : (1 / 2 : ℝ) ≤
      ∫ t in originDyadicCylinder m, |walshFejerKernel (2 ^ m) (0 + t)| ∂cantorMeasure := by
    have hmono := setIntegral_mono_on
      (integrableOn_const (C := (2 : ℝ) ^ m / 2) (hs := measure_ne_top _ _))
      (hint.mono_set hsub) (measurableSet_originDyadicCylinder m) fun t ht ↦ by
        rw [zero_add, walshFejerKernel_two_pow_of_mem_origin ht, abs_of_nonneg (by positivity)]
        linarith
    rw [setIntegral_const, smul_eq_mul, cantorMeasure_real_originDyadicCylinder, inv_pow] at hmono
    have hp : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
    have hcancel : ((2 : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m / 2) = 1 / 2 := by field_simp [hp]
    linarith
  have hle_rhs : (1 / 2 : ℝ) ≤ c / ((2 : ℝ) ^ m * 4) := by
    have hle := hconst_le.trans (hset_le.trans hbound)
    push_cast at hle; norm_num at hle; simpa [one_div] using hle
  rw [le_div_iff₀ (by positivity)] at hle_rhs
  have hm_lt : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self
  have hN_le : (N : ℝ) ≤ m := by exact_mod_cast le_max_right 3 N
  linarith

/-- Failure of the double-bit shifted Fejér kernel bound when $k = 1 > l = 0$:
no constant $c \in \mathbb{R}$ bounds $\int_{I_M} |K_n(x + t)| \, d\mu(t)$ by
$2 c / (n \cdot 2^M)$ for all $M \ge 3$, $n > 2^M$, and $x \in I_1(e_1 + e_0)$. -/
theorem not_exists_const_lemma_goginava_unrestricted_ne :
    ¬ ∃ c : ℝ, ∀ M : ℕ, 3 ≤ M → ∀ n : ℕ, 2 ^ M < n →
      ∀ x ∈ dyadicCylinder (0 + 1) (cantorBitVec 1 + cantorBitVec 0),
        ∫ t in originDyadicCylinder M, |walshFejerKernel n (x + t)| ∂cantorMeasure ≤
          (c * (2 : ℝ) ^ (0 + 1)) / ((n : ℝ) * (2 : ℝ) ^ M) := by
  rintro ⟨c, hc⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (8 * c)
  let M : ℕ := max 3 N
  have hM3 : 3 ≤ M := le_max_left 3 N
  let n : ℕ := 2 ^ M + 2 ^ (M + 1)
  have hn_gt : 2 ^ M < n := by dsimp only [n]; rw [pow_succ]; have := Nat.two_pow_pos M; omega
  have hx_mem : cantorBitVec 0 ∈ dyadicCylinder (0 + 1) (cantorBitVec 1 + cantorBitVec 0) := by
    rw [mem_dyadicCylinder]; intro j hj; obtain rfl : j = 0 := by omega
    rw [Pi.add_apply, cantorBitVec_apply_of_ne (show (0 : ℕ) ≠ 1 by omega), zero_add]
  have hbound := hc M hM3 n hn_gt (cantorBitVec 0) hx_mem
  let A : Set CantorGroup := dyadicCylinder (M + 1) (cantorBitVec M)
  have hA_sub : A ⊆ originDyadicCylinder M := fun t ht ↦
    mem_originDyadicCylinder.mpr fun j hj ↦ by
      have htj := mem_dyadicCylinder.mp ht j (Nat.lt_succ_of_lt hj)
      rwa [cantorBitVec_apply_of_ne hj.ne] at htj
  have hn_cast : (n : ℝ) = 3 * (2 : ℝ) ^ M := by dsimp only [n]; push_cast; rw [pow_succ]; ring
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have hval : ∀ t ∈ A, |walshFejerKernel n (cantorBitVec 0 + t)| = 1 / 6 := fun t ht ↦ by
    let y := cantorBitVec 0 + t
    have hy_pair : y ∈ dyadicCylinder (M + 1) (cantorBitVec 0 + cantorBitVec M) := by
      rw [mem_dyadicCylinder]; intro j hj; dsimp only [y]
      rw [Pi.add_apply, Pi.add_apply, mem_dyadicCylinder.mp ht j hj]
    have hrec := mul_walshFejerKernel_add_two_pow
      (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self M)) y
    have hK_hi := walshFejerKernel_two_pow_eq_zero_of_mem_bitPair (by omega)
      (Nat.lt_succ_self M) hy_pair
    have hD_hi : walshDirichletKernel (2 ^ (M + 1)) y = 0 := by
      rw [walshDirichletKernel_two_pow,
        ite_eq_right (not_mem_origin_of_bitPair_of_gt (by omega) (by omega) hy_pair)]
    have hK_lo : walshFejerKernel (2 ^ M) y = 1 / 2 := by
      rw [walshFejerKernel_two_pow_of_mem_bitVec (by omega) (mem_bitVec_of_bitPair le_rfl hy_pair)]
      norm_num
    rw [hK_hi, hD_hi, hK_lo, mul_zero, mul_zero, add_zero, zero_add] at hrec
    have habs := congrArg abs hrec
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_mul, abs_walshPaley, one_mul,
      abs_of_nonneg (by positivity : 0 ≤ ((2 ^ M : ℕ) : ℝ) * (1 / 2))] at habs
    have h3 : (3 * (2 : ℝ) ^ M) * |walshFejerKernel n y| = (2 : ℝ) ^ M * (1 / 2) := by
      rw [← hn_cast]; simpa [n] using habs
    exact mul_left_cancel₀ (by positivity : (3 * (2 : ℝ) ^ M) ≠ 0) (by linarith)
  have hint := integrableOn_abs_walshFejerKernel_add_left n M (cantorBitVec 0)
  have hset_le := setIntegral_mono_set hint (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
    (Filter.Eventually.of_forall fun _ ht ↦ hA_sub ht)
  have hA_eq : ∫ t in A, |walshFejerKernel n (cantorBitVec 0 + t)| ∂cantorMeasure =
      1 / (12 * (2 : ℝ) ^ M) := by
    rw [setIntegral_congr_fun (measurableSet_dyadicCylinder _ _) hval, setIntegral_const,
      smul_eq_mul, cantorMeasure_real_dyadicCylinder, inv_pow, pow_succ]
    field_simp [h2pos.ne']; ring
  have hle : 1 / (12 * (2 : ℝ) ^ M) ≤ (2 * c) / (3 * (2 : ℝ) ^ M * (2 : ℝ) ^ M) := by
    have h1 := hA_eq ▸ hset_le.trans hbound
    rwa [hn_cast, pow_one, mul_comm c 2] at h1
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hle
  have h2M_le : (2 : ℝ) ^ M ≤ 8 * c := by nlinarith
  have hM_lt : (M : ℝ) < (2 : ℝ) ^ M := by exact_mod_cast Nat.lt_two_pow_self
  have hN_le : (N : ℝ) ≤ M := by exact_mod_cast le_max_right 3 N
  linarith

/-- Shifted Fejér kernel cylinder bound on single-bit cylinders $I_M(e_k)$ for $k < M$ and
$2^M < n$:
$$\int_{I_M} |K_n(x + t)| \, d\mu(t) \le \frac{6 \cdot 2^k}{2^M}.$$ -/
theorem integral_originDyadicCylinder_abs_walshFejerKernel_le_of_bitVec
    {M k n : ℕ} (hkM : k < M) (hn : 2 ^ M < n) {x : CantorGroup}
    (hx : x ∈ dyadicCylinder M (cantorBitVec k)) :
    ∫ t in originDyadicCylinder M, |walshFejerKernel n (x + t)| ∂cantorMeasure ≤
      (6 * (2 : ℝ) ^ k) / (2 : ℝ) ^ M := by
  have hint := integrableOn_abs_walshFejerKernel_add_left n M x
  have hmono := setIntegral_mono_on hint
    (integrableOn_const (C := 6 * (2 : ℝ) ^ k) (hs := measure_ne_top _ _))
    (measurableSet_originDyadicCylinder M) fun t ht ↦
      abs_walshFejerKernel_le_of_bitVec hkM hn (mem_dyadicCylinder_add_origin le_rfl hx ht)
  rw [setIntegral_const, smul_eq_mul, cantorMeasure_real_originDyadicCylinder, inv_pow] at hmono
  exact hmono.trans_eq (by ring)

/-- Existential form of the shifted Fejér kernel cylinder bound on single-bit cylinders
$I_M(e_k)$ for $k < M$ and $2^M < n$. -/
theorem exists_const_lemma_goginava_bitVec :
    ∃ c : ℝ, 0 < c ∧ ∀ {M k n : ℕ}, k < M → 2 ^ M < n →
      ∀ {x : CantorGroup}, x ∈ dyadicCylinder M (cantorBitVec k) →
        ∫ t in originDyadicCylinder M, |walshFejerKernel n (x + t)| ∂cantorMeasure ≤
          (c * (2 : ℝ) ^ k) / (2 : ℝ) ^ M :=
  ⟨6, by norm_num, fun {_ _ _} hkM hn {_} hx ↦
    integral_originDyadicCylinder_abs_walshFejerKernel_le_of_bitVec hkM hn hx⟩

/-! ### 2. Tephnadze's Run-Block Fejér Kernel Lower Bound and Global $L^{1/2}$ Estimate -/

private lemma sum_two_pow_inj {S T : Finset ℕ} (h : ∑ q ∈ S, 2 ^ q = ∑ q ∈ T, 2 ^ q) : S = T := by
  by_contra hne
  have hsd : (symmDiff S T).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (symmDiff_eq_bot.not.mpr hne)
  let m := (symmDiff S T).max' hsd
  have hhi : S.filter (m < ·) = T.filter (m < ·) := by
    ext q; simp only [Finset.mem_filter]
    refine ⟨fun ⟨hqS, hqm⟩ ↦ ⟨by_contra fun hqT ↦ not_le_of_gt hqm
      (Finset.le_max' _ _ (Finset.mem_symmDiff.mpr (Or.inl ⟨hqS, hqT⟩))), hqm⟩,
      fun ⟨hqT, hqm⟩ ↦ ⟨by_contra fun hqS ↦ not_le_of_gt hqm
        (Finset.le_max' _ _ (Finset.mem_symmDiff.mpr (Or.inr ⟨hqT, hqS⟩))), hqm⟩⟩
  have hlo : ∑ q ∈ S.filter (· ≤ m), 2 ^ q = ∑ q ∈ T.filter (· ≤ m), 2 ^ q := by
    have h1 := Finset.sum_filter_add_sum_filter_not S (· ≤ m) (f := (2 ^ ·))
    have h2 := Finset.sum_filter_add_sum_filter_not T (· ≤ m) (f := (2 ^ ·))
    simp only [not_le] at h1 h2; rw [hhi] at h1; omega
  have hlt : ∀ U : Finset ℕ, m ∉ U → ∑ q ∈ U.filter (· ≤ m), 2 ^ q < 2 ^ m := fun U hmU ↦ by
    have hle := Finset.sum_le_sum_of_subset (f := (2 ^ ·))
      (show U.filter (· ≤ m) ⊆ Finset.range m from fun q hq ↦ by
        simp only [Finset.mem_filter, Finset.mem_range] at hq ⊢
        have : q ≠ m := fun heq ↦ hmU (heq ▸ hq.1); omega)
    have := sum_range_two_pow_nat_add_one m; omega
  rcases Finset.mem_symmDiff.mp (Finset.max'_mem _ hsd) with ⟨hmS, hmT⟩ | ⟨hmT, hmS⟩
  · have := Finset.single_le_sum (f := (2 ^ ·)) (fun _ _ ↦ Nat.zero_le _)
      (show m ∈ S.filter (· ≤ m) from Finset.mem_filter.mpr ⟨hmS, le_rfl⟩)
    have := hlt T hmT; omega
  · have := Finset.single_le_sum (f := (2 ^ ·)) (fun _ _ ↦ Nat.zero_le _)
      (show m ∈ T.filter (· ≤ m) from Finset.mem_filter.mpr ⟨hmT, le_rfl⟩)
    have := hlt S hmS; omega

private lemma IsBinRunDecomp.mem_natBitSupport_iff {n s : ℕ} {l m : Fin s → ℕ}
    (h : IsBinRunDecomp n s l m) (q : ℕ) :
    q ∈ natBitSupport n ↔ ∃ j : Fin s, l j ≤ q ∧ q ≤ m j := by
  obtain ⟨_, hsep, hn_eq⟩ := (isBinRunDecomp_def n s l m).mp h
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin s)) : Set (Fin s))
      (fun j ↦ Finset.Icc (l j) (m j)) :=
    fun a _ b _ hab ↦ Finset.disjoint_left.mpr fun r ha hb ↦ by
      rw [Finset.mem_Icc] at ha hb
      exact (lt_or_gt_of_ne hab).elim (fun hlt ↦ by have := hsep a b hlt; omega)
        (fun hgt ↦ by have := hsep b a hgt; omega)
  have hS : natBitSupport n = Finset.univ.biUnion fun j ↦ Finset.Icc (l j) (m j) :=
    sum_two_pow_inj (by rw [sum_two_pow_natBitSupport, Finset.sum_biUnion hdisj, ← hn_eq])
  rw [hS]; simp

private lemma sum_range_tephnadze_bounds {L : ℕ} (hL : 1 ≤ L) :
    (∑ q ∈ Finset.range (L - 1), (2 : ℝ) ^ q * (((2 : ℝ) ^ q + 1) / 2)) =
        (2 : ℝ) ^ (2 * L) / 24 + (2 : ℝ) ^ L / 4 - 2 / 3 ∧
      (∑ q ∈ Finset.range (L - 1), (4 : ℝ) ^ q) = (2 : ℝ) ^ (2 * L) / 12 - 1 / 3 := by
  have h2K : (2 : ℝ) ^ (L - 1) = (2 : ℝ) ^ L / 2 := by
    have hsub : (2 : ℝ) ^ L = (2 : ℝ) ^ (L - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel hL]
    linarith
  have h4K : (4 : ℝ) ^ (L - 1) = (2 : ℝ) ^ (2 * L) / 4 := by
    rw [show (4 : ℝ) ^ (L - 1) = (2 : ℝ) ^ (L - 1) * (2 : ℝ) ^ (L - 1) by
      rw [← mul_pow]; norm_num, h2K, two_mul, pow_add]; ring
  refine ⟨?_, by rw [sum_range_four_pow_real, h4K]; ring⟩
  have hexp : ∑ q ∈ Finset.range (L - 1), (2 : ℝ) ^ q * (((2 : ℝ) ^ q + 1) / 2) =
      (1 / 2) * (∑ q ∈ Finset.range (L - 1), (4 : ℝ) ^ q) +
        (1 / 2) * (∑ q ∈ Finset.range (L - 1), (2 : ℝ) ^ q) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [show (4 : ℝ) ^ q = (2 : ℝ) ^ q * (2 : ℝ) ^ q by rw [← mul_pow]; norm_num]; ring
  rw [hexp, sum_range_four_pow_real, sum_range_two_pow_real, h2K, h4K]; ring

/-- Pointwise lower bound for $n |K_n(x)|$ on the double-bit cylinder
$I_{l_i + 1}(e_{l_i - 1} + e_{l_i})$ associated with a binary run starting at $l_i \ge 1$:
$$\frac{2^{2 l_i}}{16} \le n |K_n(x)|.$$ -/
theorem IsBinRunDecomp.le_mul_abs_walshFejerKernel {n s : ℕ} {l m : Fin s → ℕ}
    (h : IsBinRunDecomp n s l m) (i : Fin s) (hli : 1 ≤ l i) {x : CantorGroup}
    (hx : x ∈ dyadicCylinder (l i + 1) (cantorBitVec (l i - 1) + cantorBitVec (l i))) :
    (2 : ℝ) ^ (2 * l i) / 16 ≤ (n : ℝ) * |walshFejerKernel n x| := by
  obtain ⟨hle, hsep, _⟩ := (isBinRunDecomp_def n s l m).mp h
  obtain ⟨d, b, hb, hmem_b, hsurj_b, hsum_b⟩ := exists_strictMono_natBitSupport n
  obtain ⟨r₀, hbr₀⟩ := hsurj_b (l i)
    ((IsBinRunDecomp.mem_natBitSupport_iff h (l i)).mpr ⟨i, le_rfl, hle i⟩)
  have hgap : ∀ r : Fin d, b r < l i → b r + 2 ≤ l i := fun r hr ↦ by
    obtain ⟨j, hjl, hjm⟩ := (IsBinRunDecomp.mem_natBitSupport_iff h (b r)).mp (hmem_b r)
    rcases lt_trichotomy j i with hji | rfl | hij_lt
    · have := hsep j i hji; omega
    · omega
    · have := hsep i j hij_lt; have := hle i; omega
  have hkl : l i - 1 < l i := by omega
  have hF_expr := mul_walshFejerKernel_eq_sum_bits b hb x
  rw [hsum_b] at hF_expr
  let F : Fin d → ℝ := fun r ↦
    (∏ j ∈ Finset.univ.filter (r < ·), walshPaley (2 ^ b j) x) *
      (2 : ℝ) ^ b r * walshFejerKernel (2 ^ b r) x
  let G : Fin d → ℝ := fun t ↦
    (∏ j ∈ Finset.univ.filter (t < ·), walshPaley (2 ^ b j) x) *
      ((∑ u ∈ Finset.univ.filter (· < t), 2 ^ b u : ℕ) : ℝ) *
      walshDirichletKernel (2 ^ b t) x
  have hFr₀_abs : |F r₀| = (2 : ℝ) ^ (2 * l i) / 4 := by
    dsimp only [F]
    rw [hbr₀, abs_mul, abs_mul, Finset.abs_prod,
      Finset.prod_eq_one (fun _ _ ↦ abs_walshPaley _ x), one_mul,
      walshFejerKernel_two_pow_of_mem_bitVec hkl (mem_bitVec_of_bitPair le_rfl hx),
      abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), zpow_sub_one₀ two_ne_zero,
      zpow_natCast]
    have h2 : (2 : ℝ) ^ (l i - 1) = (2 : ℝ) ^ (l i) / 2 := by
      have hsub : (2 : ℝ) ^ (l i) = (2 : ℝ) ^ (l i - 1) * 2 := by
        rw [← pow_succ, Nat.sub_add_cancel hli]
      linarith
    rw [h2, two_mul, pow_add]; ring
  have hF_split : ∑ r : Fin d, F r =
      F r₀ + ∑ r ∈ Finset.univ.filter (fun r : Fin d ↦ b r < l i), F r := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀)]
    congr 1; symm
    refine Finset.sum_subset (fun r hr ↦ Finset.mem_erase.mpr
      ⟨fun hreq ↦ by have hlt := (Finset.mem_filter.mp hr).2; rw [hreq, hbr₀] at hlt; omega,
        Finset.mem_univ r⟩) fun r hr hnot ↦ ?_
    have hne : r ≠ r₀ := (Finset.mem_erase.mp hr).1
    have hge : l i ≤ b r := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot; exact hnot
    have hgt : l i < b r := lt_of_le_of_ne hge fun heq ↦ hne (hb.injective (hbr₀ ▸ heq.symm))
    dsimp only [F]; rw [walshFejerKernel_two_pow_eq_zero_of_mem_bitPair hkl hgt hx, mul_zero]
  have hG_split : ∑ t : Fin d, G t =
      ∑ t ∈ Finset.univ.filter (fun t : Fin d ↦ b t < l i), G t := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun t _ hnot ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
    dsimp only [G]
    rw [walshDirichletKernel_two_pow,
      ite_eq_right (not_mem_origin_of_bitPair_of_gt hkl (by omega) hx), mul_zero]
  let S_lt := Finset.univ.filter (fun r : Fin d ↦ b r < l i)
  have hrev : |F r₀| - (∑ r ∈ S_lt, |F r|) - (∑ t ∈ S_lt, |G t|) ≤
      (n : ℝ) * |walshFejerKernel n x| := by
    have habs_n : |(n : ℝ) * walshFejerKernel n x| = (n : ℝ) * |walshFejerKernel n x| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    rw [← habs_n, hF_expr]
    change _ ≤ |(∑ r : Fin d, F r) + ∑ t : Fin d, G t|
    rw [hF_split, hG_split, add_assoc]
    have htri := abs_add_le (F r₀ + ((∑ r ∈ S_lt, F r) + ∑ t ∈ S_lt, G t))
      (-((∑ r ∈ S_lt, F r) + ∑ t ∈ S_lt, G t))
    rw [add_neg_cancel_right, abs_neg] at htri
    have hF_abs : |∑ r ∈ S_lt, F r| ≤ ∑ r ∈ S_lt, |F r| := Finset.abs_sum_le_sum_abs F S_lt
    have hG_abs : |∑ t ∈ S_lt, G t| ≤ ∑ t ∈ S_lt, |G t| := Finset.abs_sum_le_sum_abs G S_lt
    have habs_add := abs_add_le (∑ r ∈ S_lt, F r) (∑ t ∈ S_lt, G t)
    linarith
  have hfilt_eq : S_lt = Finset.univ.filter (fun r : Fin d ↦ b r < l i - 1) := by
    ext r; simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hr ↦ by have := hgap r hr; omega, fun hr ↦ by omega⟩
  obtain ⟨hII_eq, hIII_eq⟩ := sum_range_tephnadze_bounds hli
  have hII : ∑ r ∈ S_lt, |F r| ≤ (2 : ℝ) ^ (2 * l i) / 24 + (2 : ℝ) ^ (l i) / 4 - 2 / 3 := by
    rw [hfilt_eq]
    have hpt : ∀ r ∈ Finset.univ.filter (fun r : Fin d ↦ b r < l i - 1),
        |F r| ≤ (2 : ℝ) ^ b r * (((2 : ℝ) ^ b r + 1) / 2) := fun r hr ↦ by
      have hbr : b r ≤ l i - 1 := (Finset.mem_filter.mp hr).2.le
      dsimp only [F]
      rw [abs_mul, abs_mul, Finset.abs_prod, Finset.prod_eq_one (fun _ _ ↦ abs_walshPaley _ x),
        one_mul, walshFejerKernel_two_pow_of_mem_origin (mem_origin_of_bitPair_of_le hkl hbr hx),
        abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    exact (Finset.sum_le_sum hpt).trans
      ((sum_strictMono_filter_lt_le hb (l i - 1)
        (fun q ↦ (2 : ℝ) ^ q * (((2 : ℝ) ^ q + 1) / 2)) fun _ ↦ by positivity).trans hII_eq.le)
  have hIII : ∑ t ∈ S_lt, |G t| ≤ (2 : ℝ) ^ (2 * l i) / 12 - 1 / 3 := by
    rw [hfilt_eq]
    have hpt : ∀ t ∈ Finset.univ.filter (fun t : Fin d ↦ b t < l i - 1),
        |G t| ≤ (4 : ℝ) ^ b t := fun t ht ↦ by
      have hbt : b t ≤ l i - 1 := (Finset.mem_filter.mp ht).2.le
      dsimp only [G]
      rw [abs_mul, abs_mul, Finset.abs_prod, Finset.prod_eq_one (fun _ _ ↦ abs_walshPaley _ x),
        one_mul, walshDirichletKernel_two_pow,
        ite_eq_left (mem_origin_of_bitPair_of_le hkl hbt hx), abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_nonneg (by positivity),
        show (4 : ℝ) ^ b t = (2 : ℝ) ^ b t * (2 : ℝ) ^ b t by rw [← mul_pow]; norm_num]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (sum_strictMono_lt_two_pow hb t).le) (by positivity)
    exact (Finset.sum_le_sum hpt).trans
      ((sum_strictMono_filter_lt_le hb (l i - 1) (fun q ↦ (4 : ℝ) ^ q)
        fun _ ↦ by positivity).trans hIII_eq.le)
  have hsq : (2 : ℝ) ^ (2 * l i) = (2 : ℝ) ^ (l i) * (2 : ℝ) ^ (l i) := by rw [two_mul, pow_add]
  nlinarith [sq_nonneg ((2 : ℝ) ^ (l i) / 4 - 1 / 2)]

private lemma eval_walshPaley_small (x : CantorGroup) :
    walshPaley 0 x = 1 ∧
    walshPaley 1 x = walshRademacher 0 x ∧
    walshPaley 2 x = walshRademacher 1 x ∧
    walshPaley 3 x = walshRademacher 0 x * walshRademacher 1 x ∧
    walshPaley 4 x = walshRademacher 2 x ∧
    walshPaley 5 x = walshRademacher 0 x * walshRademacher 2 x ∧
    walshPaley 6 x = walshRademacher 1 x * walshRademacher 2 x := by
  have h1 : walshPaley 1 x = walshRademacher 0 x := by simpa using walshPaley_two_pow 0 x
  have h2 : walshPaley 2 x = walshRademacher 1 x := by simpa using walshPaley_two_pow 1 x
  have h4 : walshPaley 4 x = walshRademacher 2 x := by simpa using walshPaley_two_pow 2 x
  have h3 : walshPaley 3 x = walshRademacher 0 x * walshRademacher 1 x := by
    rw [show (3 : ℕ) = 1 ^^^ 2 by decide, ← walshPaley_mul, h1, h2]
  have h5 : walshPaley 5 x = walshRademacher 0 x * walshRademacher 2 x := by
    rw [show (5 : ℕ) = 1 ^^^ 4 by decide, ← walshPaley_mul, h1, h4]
  have h6 : walshPaley 6 x = walshRademacher 1 x * walshRademacher 2 x := by
    rw [show (6 : ℕ) = 2 ^^^ 4 by decide, ← walshPaley_mul, h2, h4]
  exact ⟨walshPaley_zero x, h1, h2, h3, h4, h5, h6⟩

private lemma mul_walshFejerKernel_three_formula (x : CantorGroup) :
    (3 : ℝ) * walshFejerKernel 3 x =
      3 + 2 * walshRademacher 0 x + walshRademacher 1 x := by
  have hw := eval_walshPaley_small x
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, mul_walshFejerKernel]
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hIcc]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton,
    walshDirichletKernel_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, hw.1, hw.2.1, hw.2.2.1]
  ring

private lemma mul_walshFejerKernel_seven_formula (x : CantorGroup) :
    (7 : ℝ) * walshFejerKernel 7 x =
      7 + 6 * walshRademacher 0 x + 5 * walshRademacher 1 x +
        4 * (walshRademacher 0 x * walshRademacher 1 x) + 3 * walshRademacher 2 x +
        2 * (walshRademacher 0 x * walshRademacher 2 x) +
        walshRademacher 1 x * walshRademacher 2 x := by
  have hw := eval_walshPaley_small x
  rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, mul_walshFejerKernel]
  have hIcc : Finset.Icc 1 7 = {1, 2, 3, 4, 5, 6, 7} := by decide
  rw [hIcc]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton,
    walshDirichletKernel_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1, hw.2.2.2.2.2.2]
  ring

private lemma walshRademacher_bitPair {k a b : ℕ} (hab : a ≠ b) :
    walshRademacher k (cantorBitVec a + cantorBitVec b) = if k = a ∨ k = b then -1 else 1 := by
  rw [walshRademacher_add]
  by_cases hka : k = a
  · subst hka
    rw [walshRademacher_cantorBitVec_self, walshRademacher_cantorBitVec_of_ne hab]; simp
  · by_cases hkb : k = b
    · subst hkb
      rw [walshRademacher_cantorBitVec_of_ne hab.symm, walshRademacher_cantorBitVec_self]; simp
    · rw [walshRademacher_cantorBitVec_of_ne hka, walshRademacher_cantorBitVec_of_ne hkb]
      simp [hka, hkb]

/-- Counterexample at $n = 3$ (whose single binary run starts at $l_1 = 0$):
$3 |K_3(e_0 + e_1)| = 0$. -/
theorem mul_abs_walshFejerKernel_three_bitVec_zero_add_one :
    (3 : ℝ) * |walshFejerKernel 3 (cantorBitVec 0 + cantorBitVec 1)| = 0 := by
  have h3 := mul_walshFejerKernel_three_formula (cantorBitVec 0 + cantorBitVec 1)
  simp only [walshRademacher_bitPair (by omega : (0 : ℕ) ≠ 1)] at h3; norm_num at h3
  have hK : walshFejerKernel 3 (cantorBitVec 0 + cantorBitVec 1) = 0 := by linarith
  simp [hK]

/-- For every $y \in G$, the order-$1$ dyadic cylinder $I_1(y)$ contains a point $x$ where
$K_7(x) = 0$ (here $7 = 2^0 + 2^1 + 2^2$ has a single binary run $l_1 = 0, m_1 = 2$). -/
theorem exists_mem_dyadicCylinder_one_walshFejerKernel_seven_eq_zero (y : CantorGroup) :
    ∃ x ∈ dyadicCylinder 1 y, walshFejerKernel 7 x = 0 := by
  rcases zmod2_cases (y 0) with hy0 | hy1
  · refine ⟨cantorBitVec 1 + cantorBitVec 2, mem_dyadicCylinder.mpr fun j hj ↦ ?_, ?_⟩
    · obtain rfl : j = 0 := by omega
      rw [hy0, Pi.add_apply, cantorBitVec_apply_of_ne (by omega),
        cantorBitVec_apply_of_ne (by omega), add_zero]
    · have h7 := mul_walshFejerKernel_seven_formula (cantorBitVec 1 + cantorBitVec 2)
      simp only [walshRademacher_bitPair (by omega : (1 : ℕ) ≠ 2)] at h7; norm_num at h7; linarith
  · refine ⟨cantorBitVec 0 + cantorBitVec 1, mem_dyadicCylinder.mpr fun j hj ↦ ?_, ?_⟩
    · obtain rfl : j = 0 := by omega
      rw [hy1, Pi.add_apply, cantorBitVec_apply_self, cantorBitVec_apply_of_ne (by omega), add_zero]
    · have h7 := mul_walshFejerKernel_seven_formula (cantorBitVec 0 + cantorBitVec 1)
      simp only [walshRademacher_bitPair (by omega : (0 : ℕ) ≠ 1)] at h7; norm_num at h7; linarith

/-- No order-$1$ dyadic cylinder $I_1(y)$ supports a positive uniform lower bound on
$7 |K_7(x)|$. -/
theorem not_exists_one_cylinder_lemma_tephnadze_seven :
    ¬ ∃ (y : CantorGroup) (c : ℝ), 0 < c ∧
      ∀ x ∈ dyadicCylinder 1 y, c ≤ (7 : ℝ) * |walshFejerKernel 7 x| := by
  rintro ⟨y, c, hc_pos, hy⟩
  obtain ⟨x, hx_mem, hx_zero⟩ := exists_mem_dyadicCylinder_one_walshFejerKernel_seven_eq_zero y
  have hle := hy x hx_mem; rw [hx_zero, abs_zero, mul_zero] at hle; linarith

private lemma integrable_rpow_half_mul_abs_walshFejerKernel (n : ℕ) :
    Integrable (fun x ↦ ((n : ℝ) * |walshFejerKernel n x|) ^ (1 / 2 : ℝ)) cantorMeasure := by
  have hmeas : Measurable (fun x ↦ ((n : ℝ) * |walshFejerKernel n x|) ^ (1 / 2 : ℝ)) :=
    ((continuous_abs.measurable.comp (measurable_walshFejerKernel n)).const_mul
      (n : ℝ)).pow_const (1 / 2 : ℝ)
  refine Integrable.of_bound hmeas.aestronglyMeasurable (n : ℝ) (Filter.Eventually.of_forall
    fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  have hK_le : (n : ℝ) * |walshFejerKernel n x| ≤ (n : ℝ) ^ 2 := by
    have habs_eq : |(n : ℝ) * walshFejerKernel n x| = (n : ℝ) * |walshFejerKernel n x| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    rw [← habs_eq, mul_walshFejerKernel]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ (n : ℝ)) fun k hk ↦ ?_).trans (by simp [Nat.card_Icc, sq]))
    rw [walshDirichletKernel_def]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp_rw [abs_walshPaley, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact_mod_cast (Finset.mem_Icc.mp hk).2
  calc ((n : ℝ) * |walshFejerKernel n x|) ^ (1 / 2 : ℝ)
      ≤ ((n : ℝ) ^ 2) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hK_le (by norm_num)
    _ = (n : ℝ) := by
        rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num

private lemma two_mul_sum_Icc_eq (m : ℕ) : 2 * ∑ k ∈ Finset.Icc 1 m, k = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hins : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp)]; linarith

private lemma quarter_le_integral_rpow_half_mul_walshFejerKernel {n : ℕ} (hn : 0 < n) :
    (1 / 4 : ℝ) ≤ ∫ x, ((n : ℝ) * |walshFejerKernel n x|) ^ (1 / 2 : ℝ) ∂cantorMeasure := by
  let M := natHighBit n + 1
  have h2_le : 2 ^ natHighBit n ≤ n := two_pow_natHighBit_le hn
  have hn_lt : n < 2 ^ M := lt_two_pow_natHighBit_succ n
  have hint := integrable_rpow_half_mul_abs_walshFejerKernel n
  have hpt : ∀ x ∈ originDyadicCylinder M,
      (2 : ℝ) ^ natHighBit n / 2 ≤ ((n : ℝ) * |walshFejerKernel n x|) ^ (1 / 2 : ℝ) :=
    fun x hx ↦ by
      have hx0 : x ∈ dyadicCylinder M 0 := by rwa [← originDyadicCylinder_def]
      have hD_eq : ∀ k ∈ Finset.Icc 1 n, walshDirichletKernel k x = (k : ℝ) := fun k hk ↦ by
        rw [walshDirichletKernel_def, Finset.sum_congr rfl fun j (hj : j ∈ Finset.range k) ↦
          (walshPaley_const_on_dyadicCylinder (lt_trans (lt_of_lt_of_le (Finset.mem_range.mp hj)
            (Finset.mem_Icc.mp hk).2) hn_lt) hx0).trans (walshPaley_at_zero j)]
        simp
      have hKn_eq : (n : ℝ) * walshFejerKernel n x = ∑ k ∈ Finset.Icc 1 n, (k : ℝ) := by
        rw [mul_walshFejerKernel]; exact Finset.sum_congr rfl hD_eq
      have hsum_ge : (n : ℝ) ^ 2 / 2 ≤ ∑ k ∈ Finset.Icc 1 n, (k : ℝ) := by
        have hcast : ((2 * ∑ k ∈ Finset.Icc 1 n, k : ℕ) : ℝ) = ((n * (n + 1) : ℕ) : ℝ) := by
          exact_mod_cast two_mul_sum_Icc_eq n
        push_cast at hcast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hge_sq : ((2 : ℝ) ^ natHighBit n / 2) ^ 2 ≤ (n : ℝ) * |walshFejerKernel n x| := by
        have hK_nn : 0 ≤ (n : ℝ) * walshFejerKernel n x :=
          hKn_eq ▸ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
        have h1 : |(n : ℝ) * walshFejerKernel n x| = (n : ℝ) * |walshFejerKernel n x| := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
        have h2r : (2 : ℝ) ^ natHighBit n ≤ (n : ℝ) := by exact_mod_cast h2_le
        rw [← h1, abs_of_nonneg hK_nn, hKn_eq]
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (natHighBit n)]
      calc (2 : ℝ) ^ natHighBit n / 2
          = (((2 : ℝ) ^ natHighBit n / 2) ^ 2) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ ((n : ℝ) * |walshFejerKernel n x|) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hge_sq (by norm_num)
  have hmono := setIntegral_mono_on
    (integrableOn_const (C := (2 : ℝ) ^ natHighBit n / 2) (hs := measure_ne_top _ _))
    hint.integrableOn (measurableSet_originDyadicCylinder M) hpt
  rw [setIntegral_const, smul_eq_mul, cantorMeasure_real_originDyadicCylinder, inv_pow] at hmono
  have hval : ((2 : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ natHighBit n / 2) = 1 / 4 := by
    dsimp only [M]; rw [pow_succ]
    have hp : (2 : ℝ) ^ natHighBit n ≠ 0 := pow_ne_zero _ two_ne_zero
    field_simp [hp]; ring
  have huniv : ∫ x in originDyadicCylinder M,
      ((n : ℝ) * |walshFejerKernel n x|) ^ (1 / 2 : ℝ) ∂cantorMeasure ≤
      ∫ x, ((n : ℝ) * |walshFejerKernel n x|) ^ (1 / 2 : ℝ) ∂cantorMeasure := by
    conv_rhs => rw [← setIntegral_univ]
    exact setIntegral_mono_set hint.integrableOn
      (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (by positivity) _)
      (Filter.Eventually.of_forall fun _ _ ↦ Set.mem_univ _)
  linarith

/-- Unconditional global $L^{1/2}(G, \mu)$ lower bound for the rescaled Walsh–Fejér kernel:
$$\frac{V(n)}{32} \le \int_G \bigl(n |K_n(x)|\bigr)^{1/2} \, d\mu(x)$$
for every $n \in \mathbb{N}$. -/
theorem natBinVariation_div_le_integral_rpow_half_mul_walshFejerKernel (n : ℕ) :
    (natBinVariation n : ℝ) / 32 ≤
      ∫ x, ((n : ℝ) * |walshFejerKernel n x|) ^ (1 / 2 : ℝ) ∂cantorMeasure := by
  have hrun := isBinRunDecomp_canonical n
  let s := binRunCount n; let l := binRunLower n; let m := binRunUpper n
  have hvar : (natBinVariation n : ℝ) = 2 * (s : ℝ) := by
    exact_mod_cast hrun.natBinVariation_eq_two_mul
  obtain ⟨hle, hsep, hn_eq⟩ := (isBinRunDecomp_def n s l m).mp hrun
  by_cases hs0 : s = 0
  · rw [hvar, hs0]; simp only [Nat.cast_zero, mul_zero, zero_div]
    exact integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
  · by_cases hs1 : s = 1
    · have hn_pos : 0 < n := by
        have h1 : 0 < ∑ k ∈ Finset.Icc (l ⟨0, by omega⟩) (m ⟨0, by omega⟩), 2 ^ k :=
          Finset.sum_pos (fun _ _ ↦ Nat.two_pow_pos _)
            ⟨l ⟨0, by omega⟩, Finset.mem_Icc.mpr ⟨le_rfl, hle _⟩⟩
        rw [hn_eq]; exact lt_of_lt_of_le h1 (Finset.single_le_sum (f := fun i : Fin s ↦
          ∑ k ∈ Finset.Icc (l i) (m i), 2 ^ k) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _))
      have hq := quarter_le_integral_rpow_half_mul_walshFejerKernel hn_pos
      rw [hvar, hs1]; norm_num at hq ⊢; linarith
    · have hs2 : 2 ≤ s := by omega
      let J : Finset (Fin s) := Finset.univ.filter fun i : Fin s ↦ 1 ≤ (i : ℕ)
      have hJ_card : J.card = s - 1 := by
        have hcompl : Finset.univ = insert (⟨0, by omega⟩ : Fin s) J := by
          ext i; simp only [J, Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
            true_iff, Fin.ext_iff]; omega
        have htot := congrArg Finset.card hcompl
        rw [Finset.card_univ, Fintype.card_fin, Finset.card_insert_of_notMem (by simp [J])] at htot
        omega
      have hl_ge : ∀ i ∈ J, 1 ≤ l i := fun i hi ↦ by
        simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have := hsep ⟨0, by omega⟩ i (Fin.mk_lt_mk.mpr (by omega)); omega
      let E : Fin s → Set CantorGroup :=
        fun i ↦ dyadicCylinder (l i + 1) (cantorBitVec (l i - 1) + cantorBitVec (l i))
      have hE_disj : Set.PairwiseDisjoint (J : Set (Fin s)) E := fun i hi j hj hij ↦ by
        have hli := hl_ge i hi; have hlj := hl_ge j hj
        have hl_ne : l i ≠ l j := fun heq ↦
          (lt_or_gt_of_ne hij).elim (fun hlt ↦ by have := hsep i j hlt; have := hle i; omega)
            (fun hgt ↦ by have := hsep j i hgt; have := hle j; omega)
        exact disjoint_dyadicCylinder_bitPair_of_ne (by omega) (by omega)
          fun hp ↦ hl_ne (congrArg Prod.snd hp)
      have hint := integrable_rpow_half_mul_abs_walshFejerKernel n
      have hcell : ∀ i ∈ J, (1 / 8 : ℝ) ≤
          ∫ x in E i, ((n : ℝ) * |walshFejerKernel n x|) ^ (1 / 2 : ℝ) ∂cantorMeasure :=
        fun i hi ↦ by
          have hli := hl_ge i hi
          have hpt : ∀ x ∈ E i,
              (2 : ℝ) ^ (l i) / 4 ≤ ((n : ℝ) * |walshFejerKernel n x|) ^ (1 / 2 : ℝ) :=
            fun x hx ↦ by
              have hbase := IsBinRunDecomp.le_mul_abs_walshFejerKernel hrun i hli hx
              have hsq : ((2 : ℝ) ^ (l i) / 4) ^ 2 = (2 : ℝ) ^ (2 * l i) / 16 := by
                rw [two_mul, pow_add]; ring
              calc (2 : ℝ) ^ (l i) / 4
                  = (((2 : ℝ) ^ (l i) / 4) ^ 2) ^ (1 / 2 : ℝ) := by
                      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num
                _ ≤ ((n : ℝ) * |walshFejerKernel n x|) ^ (1 / 2 : ℝ) :=
                      Real.rpow_le_rpow (by positivity) (hsq ▸ hbase) (by norm_num)
          have hmono := setIntegral_mono_on
            (integrableOn_const (C := (2 : ℝ) ^ (l i) / 4) (hs := measure_ne_top _ _))
            hint.integrableOn (measurableSet_dyadicCylinder _ _) hpt
          rw [setIntegral_const, smul_eq_mul, cantorMeasure_real_dyadicCylinder, inv_pow,
            pow_succ] at hmono
          have hp : (2 : ℝ) ^ (l i) ≠ 0 := pow_ne_zero _ two_ne_zero
          have hval : ((2 : ℝ) ^ (l i) * 2)⁻¹ * ((2 : ℝ) ^ (l i) / 4) = 1 / 8 := by
            field_simp [hp]; ring
          linarith
      have hunion_le : ∫ x in ⋃ i ∈ J, E i,
          ((n : ℝ) * |walshFejerKernel n x|) ^ (1 / 2 : ℝ) ∂cantorMeasure ≤
          ∫ x, ((n : ℝ) * |walshFejerKernel n x|) ^ (1 / 2 : ℝ) ∂cantorMeasure := by
        conv_rhs => rw [← setIntegral_univ]
        exact setIntegral_mono_set hint.integrableOn
          (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (by positivity) _)
          (Filter.Eventually.of_forall fun _ _ ↦ Set.mem_univ _)
      rw [integral_biUnion_finset J (fun _ _ ↦ measurableSet_dyadicCylinder _ _) hE_disj
        (fun _ _ ↦ hint.integrableOn)] at hunion_le
      have hsum_lo : ((s - 1 : ℕ) : ℝ) * (1 / 8 : ℝ) ≤
          ∑ i ∈ J, ∫ x in E i, ((n : ℝ) * |walshFejerKernel n x|) ^ (1 / 2 : ℝ) ∂cantorMeasure := by
        simpa [Finset.sum_const, hJ_card, nsmul_eq_mul] using Finset.sum_le_sum hcell
      have hs_real : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
      have hsub_cast : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; norm_num
      rw [hsub_cast] at hsum_lo
      rw [hvar]; linarith

/-! ### 3. The Index Set $\mathbb{A}_{0,2}$ and Fine's Asymptotic Constant -/

/-- The binary index set $\mathbb{A}_{0,2} = \{n \in \mathbb{N} \mid \varepsilon_0(n) = 1,\;
\varepsilon_1(n) = 0,\; \varepsilon_2(n) = 1\}$. -/
def walshSetA02 : Set ℕ :=
  {n : ℕ | natBinDigit n 0 = 1 ∧ natBinDigit n 1 = 0 ∧ natBinDigit n 2 = 1}

/-- Definitional formula for `walshSetA02`. -/
theorem walshSetA02_def :
    walshSetA02 = {n : ℕ | natBinDigit n 0 = 1 ∧ natBinDigit n 1 = 0 ∧ natBinDigit n 2 = 1} := by
  rfl

/-- Characterization of membership in `walshSetA02` via the lowest three binary digits. -/
@[simp, grind =] theorem mem_walshSetA02 {n : ℕ} :
    n ∈ walshSetA02 ↔ natBinDigit n 0 = 1 ∧ natBinDigit n 1 = 0 ∧ natBinDigit n 2 = 1 := by rfl

/-- Membership in `walshSetA02` is computably decidable. -/
instance instDecidableMemWalshSetA02 (n : ℕ) : Decidable (n ∈ walshSetA02) :=
  decidable_of_iff (natBinDigit n 0 = 1 ∧ natBinDigit n 1 = 0 ∧ natBinDigit n 2 = 1)
    mem_walshSetA02.symm

private lemma mem_walshSetA02_iff_mod_eight {n : ℕ} : n ∈ walshSetA02 ↔ n % 8 = 5 := by
  rw [mem_walshSetA02, natBinDigit_def, natBinDigit_def, natBinDigit_def]
  norm_num; omega

/-- Binary-expansion characterization of `walshSetA02`: $n \in \mathbb{A}_{0,2}$ iff
$n = 1 + 4 + \sum_{i : \mathrm{Fin}\, s} 2^{b_i}$ for a strictly increasing family
$b : \mathrm{Fin}\, s \to \mathbb{N}$ with $3 \le b_i$ for all $i$. -/
theorem mem_walshSetA02_iff_exists_strictMono {n : ℕ} :
    n ∈ walshSetA02 ↔
      ∃ (s : ℕ) (b : Fin s → ℕ), StrictMono b ∧ (∀ i, 3 ≤ b i) ∧
        n = 1 + 4 + ∑ i : Fin s, 2 ^ b i := by
  constructor
  · intro hn
    obtain ⟨h0, h1, h2⟩ := mem_walshSetA02.mp hn
    let S : Finset ℕ := (natBitSupport n).filter (3 ≤ ·)
    let s : ℕ := S.card
    let emb := S.orderEmbOfFin rfl
    let b : Fin s → ℕ := fun i ↦ emb i
    have hsupp : natBitSupport n = insert 0 (insert 2 S) := by
      ext k; simp only [Finset.mem_insert, Finset.mem_filter, S, mem_natBitSupport]
      refine ⟨fun hk ↦ ?_, ?_⟩
      · rcases lt_or_ge k 3 with hlt | hge
        · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
          · exact Or.inl rfl
          · omega
          · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨hk, hge⟩)
      · rintro (rfl | rfl | ⟨hk, _⟩)
        · exact h0
        · exact h2
        · exact hk
    have h0_not : 0 ∉ insert 2 S := by simp only [Finset.mem_insert, Finset.mem_filter, S]; omega
    have h2_not : 2 ∉ S := by simp only [Finset.mem_filter, S]; omega
    have hsum_S : ∑ i : Fin s, 2 ^ b i = ∑ k ∈ S, 2 ^ k := by
      rw [show (∑ i : Fin s, 2 ^ b i) =
        ∑ k ∈ (Finset.univ : Finset (Fin s)).map emb.toEmbedding, 2 ^ k from
          (Finset.sum_map _ _ _).symm, Finset.map_orderEmbOfFin_univ]
    refine ⟨s, b, emb.strictMono,
      fun i ↦ (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S rfl i)).2, ?_⟩
    rw [← sum_two_pow_natBitSupport n, hsupp, Finset.sum_insert h0_not, Finset.sum_insert h2_not,
      hsum_S]; norm_num; ring
  · rintro ⟨s, b, _, hb3, rfl⟩
    rw [mem_walshSetA02_iff_mod_eight]
    obtain ⟨q, hq⟩ : 8 ∣ ∑ i : Fin s, 2 ^ b i := Finset.dvd_sum fun i _ ↦
      ⟨2 ^ (b i - 3), by
        rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add, Nat.add_sub_cancel' (hb3 i)]⟩
    rw [hq]; omega

/-- Subtracting $2^k$ ($k \ge 3$) from an element $n \in \mathbb{A}_{0,2} \cap (2^k, 2^{k+1})$
stays in $\mathbb{A}_{0,2}$. -/
theorem sub_two_pow_mem_walshSetA02 {k n : ℕ} (hk : 3 ≤ k) (hn1 : 2 ^ k < n)
    (hn2 : n < 2 ^ (k + 1)) (hA : n ∈ walshSetA02) : n - 2 ^ k ∈ walshSetA02 := by
  have hsub_lt : n - 2 ^ k < 2 ^ k := by rw [pow_succ] at hn2; omega
  rw [mem_walshSetA02_iff_mod_eight] at hA ⊢
  have h8 : 2 ^ k = 8 * 2 ^ (k - 3) := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add, Nat.add_sub_cancel' hk]
  omega

/-- Exact count of $\mathbb{A}_{0,2}$ inside the open dyadic block $(2^k, 2^{k+1})$ for $k \ge 3$:
$|\{n \in (2^k, 2^{k+1}) \mid n \in \mathbb{A}_{0,2}\}| = 2^{k - 3}$. -/
theorem card_Ioo_two_pow_filter_walshSetA02 {k : ℕ} (hk : 3 ≤ k) :
    ((Finset.Ioo (2 ^ k) (2 ^ (k + 1))).filter (· ∈ walshSetA02)).card = 2 ^ (k - 3) := by
  have h8 : 2 ^ k = 8 * 2 ^ (k - 3) := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add, Nat.add_sub_cancel' hk]
  have h2k1 : 2 ^ (k + 1) = 2 ^ k + 8 * 2 ^ (k - 3) := by rw [pow_succ, ← h8]; ring
  let emb : ℕ ↪ ℕ := ⟨fun j ↦ 2 ^ k + 8 * j + 5, fun a b h ↦ by dsimp only at h; omega⟩
  have hset : (Finset.Ioo (2 ^ k) (2 ^ (k + 1))).filter (· ∈ walshSetA02) =
      (Finset.range (2 ^ (k - 3))).map emb := by
    ext n; simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_map, Finset.mem_range,
      mem_walshSetA02_iff_mod_eight]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨hlo, hhi⟩, hmod⟩
      refine ⟨(n - 2 ^ k) / 8, by omega, ?_⟩
      change 2 ^ k + 8 * ((n - 2 ^ k) / 8) + 5 = n; omega
    · rintro ⟨j, hj, rfl⟩
      change (2 ^ k < 2 ^ k + 8 * j + 5 ∧ 2 ^ k + 8 * j + 5 < 2 ^ (k + 1)) ∧
        (2 ^ k + 8 * j + 5) % 8 = 5
      exact ⟨⟨by omega, by omega⟩, by omega⟩
  rw [hset, Finset.card_map, Finset.card_range]

/-- Exact kernel evaluation on $I_2(e_0 + e_1)$ for every index $q \in \mathbb{A}_{0,2}$:
$q |K_q(x)| = 1$. -/
theorem mul_abs_walshFejerKernel_eq_one_of_mem_walshSetA02 {q : ℕ} (hq : q ∈ walshSetA02)
    {x : CantorGroup} (hx : x ∈ dyadicCylinder 2 (cantorBitVec 0 + cantorBitVec 1)) :
    (q : ℝ) * |walshFejerKernel q x| = 1 := by
  obtain ⟨h0, h1, _⟩ := mem_walshSetA02.mp hq
  obtain ⟨s, b, hb, hmem_b, hsurj_b, hsum_b⟩ := exists_strictMono_natBitSupport q
  obtain ⟨r₀, hbr₀⟩ := hsurj_b 0 (mem_natBitSupport.mpr h0)
  have hge2 : ∀ r : Fin s, r ≠ r₀ → 2 ≤ b r := fun r hr ↦ by
    have hne0 : b r ≠ 0 := fun h0' ↦ hr (hb.injective (h0'.trans hbr₀.symm))
    have hne1 : b r ≠ 1 := fun h1' ↦ by
      have hd := mem_natBitSupport.mp (hmem_b r); rw [h1'] at hd; omega
    omega
  have hexpr := mul_walshFejerKernel_eq_sum_bits b hb x
  rw [hsum_b] at hexpr
  have hF_sum : (∑ r : Fin s, (∏ j ∈ Finset.univ.filter (r < ·), walshPaley (2 ^ b j) x) *
      (2 : ℝ) ^ b r * walshFejerKernel (2 ^ b r) x) =
      ∏ j ∈ Finset.univ.filter (r₀ < ·), walshPaley (2 ^ b j) x := by
    rw [Finset.sum_eq_single r₀]
    · rw [hbr₀, pow_zero, pow_zero, mul_one, walshFejerKernel_one, mul_one]
    · intro r _ hr
      rw [walshFejerKernel_two_pow_eq_zero_of_mem_bitPair (by omega) (hge2 r hr) hx, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ r₀) hnot
  have hD_sum : (∑ t : Fin s, (∏ j ∈ Finset.univ.filter (t < ·), walshPaley (2 ^ b j) x) *
      ((∑ i ∈ Finset.univ.filter (· < t), 2 ^ b i : ℕ) : ℝ) *
      walshDirichletKernel (2 ^ b t) x) = 0 :=
    Finset.sum_eq_zero fun t _ ↦ by
      by_cases ht : t = r₀
      · rw [ht]
        have hempty : Finset.univ.filter (· < r₀) = ∅ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]; intro hi; have := hb hi; omega
        rw [hempty, Finset.sum_empty, Nat.cast_zero, mul_zero, zero_mul]
      · have hgt : 0 < b t := lt_of_lt_of_le (by omega) (hge2 t ht)
        rw [walshDirichletKernel_two_pow,
          ite_eq_right (not_mem_origin_of_bitPair_of_gt (by omega) hgt hx), mul_zero]
  rw [hF_sum, hD_sum, add_zero] at hexpr
  have habs := congrArg abs hexpr
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg q), Finset.abs_prod,
    Finset.prod_eq_one (fun _ _ ↦ abs_walshPaley _ x)] at habs
  exact habs

/-- Disproof of the misquoted constant $(4 \log 2)^{-1}$ for Fine's cumulative binary variation
asymptotic (the true limit is $(2 \log 2)^{-1}$). -/
theorem not_tendsto_sum_natBinVariation_quarter_log2 :
    ¬ Filter.Tendsto
      (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, (natBinVariation k : ℝ)) / ((n : ℝ) * Real.log n))
      Filter.atTop (nhds (1 / (4 * Real.log 2))) := by
  intro h
  have heq : (1 : ℝ) / (2 * Real.log 2) = 1 / (4 * Real.log 2) :=
    tendsto_nhds_unique tendsto_sum_natBinVariation_div_mul_log h
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hmul := congrArg (· * (4 * Real.log 2)) heq
  field_simp [hlog2.ne'] at hmul; linarith

end Papers.arxiv_1410_7636
