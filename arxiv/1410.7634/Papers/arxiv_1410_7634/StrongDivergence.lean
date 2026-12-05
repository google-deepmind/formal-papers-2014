module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Tephnadze, "A note on the strong
   convergence of two-dimensional Walsh-Fourier series", arXiv:1410.7634 (v1),
   https://arxiv.org/abs/1410.7634v1. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1410_7634.Defs
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Strong Divergence of Two-Dimensional Walsh-Fourier Series (`Theorem 1`)

Formalizes the main strong-divergence theorem (Theorem 1) and the Fine binary-variation constant
discrepancy counterexample from George Tephnadze, *A note on the strong convergence of
two-dimensional Walsh-Fourier series* (`arXiv:1410.7634v1`), stated on the canonical
`PaperLib.Analysis.Vilenkin` and `Papers.arxiv_1410_7634` carriers under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

Corresponds to `main.tex` (L234--316):
- L246--251: `testPoly`, `testPoly_def`, `integrable_testPoly`.
- L252--262 (Eq. (7)): `walshCoeff2D_testPoly`.
- L264--269 (Eq. (8)): `integral_norm_testPoly`, `partialSum2D_two_pow_testPoly`,
  `memHardy2D_testPoly`, `hardyNorm2D_testPoly`.
- L271--281: `partialSum2D_testPoly_eq`.
- L283--289 (Eq. (9)): `integral_norm_partialSum2D_testPoly_ge`.
- L234--243, L291--315 (Theorem 1): `strongDivergence_partialSum_unbounded`,
  `strongDivergence_ennreal_iSup_eq_top`.
- L295--296 (Fine's binary-variation Cesàro asymptotic constant note):
  `cesaro_binaryVariation_sharp`, `cesaro_binaryVariation_erratum_counterexample`.
-/

public section

open Filter MeasureTheory Set Topology PaperLib
open scoped BigOperators ENNReal

namespace Papers.arxiv_1410_7634

/-! ### Section 1: Test polynomials `f_{n,n}`, Fourier support, and Hardy norm -/

/-- The two-dimensional Walsh--Dirichlet test polynomial
`f_{n,n}(x, y) = (D_{2^{n+1}}(x) - D_{2^n}(x)) (D_{2^{n+1}}(y) - D_{2^n}(y))`. -/
noncomputable def testPoly (n : ℕ) (p : WalshGroup × WalshGroup) : ℂ :=
  (walshDirichlet (2 ^ (n + 1)) p.1 - walshDirichlet (2 ^ n) p.1) *
    (walshDirichlet (2 ^ (n + 1)) p.2 - walshDirichlet (2 ^ n) p.2)

/-- Definitional unfolding of `testPoly`. -/
theorem testPoly_def (n : ℕ) (p : WalshGroup × WalshGroup) :
    testPoly n p =
      (walshDirichlet (2 ^ (n + 1)) p.1 - walshDirichlet (2 ^ n) p.1) *
        (walshDirichlet (2 ^ (n + 1)) p.2 - walshDirichlet (2 ^ n) p.2) := by rfl

/-- Every test polynomial `testPoly n` is integrable with respect to `walshHaar2`. -/
theorem integrable_testPoly (n : ℕ) : Integrable (testPoly n) walshHaar2 := by
  have hd : ∀ k, Continuous (walshDirichlet k) := fun k ↦ by
    have hfun : walshDirichlet k = Vilenkin.dirichletKernel walshBase k :=
      funext (walshDirichlet_def k)
    rw [hfun]
    exact Vilenkin.continuous_dirichletKernel walshBase k
  have hc : Continuous (testPoly n) := by
    have hfn : testPoly n = fun p : WalshGroup × WalshGroup ↦
        (walshDirichlet (2 ^ (n + 1)) p.1 - walshDirichlet (2 ^ n) p.1) *
          (walshDirichlet (2 ^ (n + 1)) p.2 - walshDirichlet (2 ^ n) p.2) :=
      funext (testPoly_def n)
    rw [hfn]
    exact ((hd _).comp continuous_fst |>.sub ((hd _).comp continuous_fst)).mul
      ((hd _).comp continuous_snd |>.sub ((hd _).comp continuous_snd))
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem fourierCoeff_dirichletDiff (n k : ℕ) :
    Vilenkin.fourierCoeff walshBase walshBase_ge_two
        (fun x ↦ walshDirichlet (2 ^ (n + 1)) x - walshDirichlet (2 ^ n) x) k =
      if 2 ^ n ≤ k ∧ k < 2 ^ (n + 1) then 1 else 0 := by
  have h1 : ∀ m, (walshDirichlet m : WalshGroup → ℂ) =
      Vilenkin.dirichletKernel walshBase m := fun m ↦ funext (walshDirichlet_def m)
  have hsub : (fun x ↦ walshDirichlet (2 ^ (n + 1)) x - walshDirichlet (2 ^ n) x) =
      Vilenkin.dirichletKernel walshBase (2 ^ (n + 1)) -
        Vilenkin.dirichletKernel walshBase (2 ^ n) := by
    ext x; simp [h1]
  rw [hsub, Vilenkin.fourierCoeff_sub walshBase_ge_two
      (Vilenkin.integrable_dirichletKernel _ _ _)
      (Vilenkin.integrable_dirichletKernel _ _ _),
    Vilenkin.fourierCoeff_dirichletKernel, Vilenkin.fourierCoeff_dirichletKernel]
  have hlt : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self n)
  split_ifs <;> first | omega | norm_num

/-- Walsh--Fourier coefficients of `testPoly n`: `1` on
`[2^n, 2^{n+1}) × [2^n, 2^{n+1})` and `0` elsewhere. -/
theorem walshCoeff2D_testPoly (n i j : ℕ) :
    walshCoeff2D (testPoly n) i j =
      if 2 ^ n ≤ i ∧ i < 2 ^ (n + 1) ∧ 2 ^ n ≤ j ∧ j < 2 ^ (n + 1) then 1 else 0 := by
  let g : WalshGroup → ℂ := fun x ↦ walshDirichlet (2 ^ (n + 1)) x - walshDirichlet (2 ^ n) x
  have hfn : testPoly n = fun p : WalshGroup × WalshGroup ↦ g p.1 * g p.2 :=
    funext (testPoly_def n)
  rw [walshCoeff2D_def, hfn, Vilenkin.fourierCoeff2D_prod_mul walshBase walshBase_ge_two g g i j,
    fourierCoeff_dirichletDiff, fourierCoeff_dirichletDiff]
  split_ifs <;> simp_all

private theorem norm_walshDirichlet_two_pow_sub (n : ℕ) (x : WalshGroup) :
    ‖walshDirichlet (2 ^ (n + 1)) x - walshDirichlet (2 ^ n) x‖ =
      (dyadicOriginInterval n).indicator (fun _ ↦ (2 ^ n : ℝ)) x := by
  have hsub : dyadicOriginInterval (n + 1) ⊆ dyadicOriginInterval n := by
    rw [dyadicOriginInterval_def, dyadicOriginInterval_def]
    exact Vilenkin.zeroCylinder_anti (Nat.le_succ n)
  by_cases hx1 : x ∈ dyadicOriginInterval (n + 1)
  · have hx0 : x ∈ dyadicOriginInterval n := hsub hx1
    rw [walshDirichlet_two_pow_of_mem hx1, walshDirichlet_two_pow_of_mem hx0,
      Set.indicator_of_mem hx0]
    have hpow : (2 ^ (n + 1) : ℂ) - (2 ^ n : ℂ) = ((2 ^ n : ℝ) : ℂ) := by
      push_cast; ring
    rw [hpow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  · by_cases hx0 : x ∈ dyadicOriginInterval n
    · rw [walshDirichlet_two_pow_of_notMem hx1, walshDirichlet_two_pow_of_mem hx0,
        Set.indicator_of_mem hx0, zero_sub, norm_neg]
      have hpow : (2 ^ n : ℂ) = ((2 ^ n : ℝ) : ℂ) := by push_cast; rfl
      rw [hpow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    · rw [walshDirichlet_two_pow_of_notMem hx1, walshDirichlet_two_pow_of_notMem hx0,
        Set.indicator_of_notMem hx0, sub_zero, norm_zero]

/-- The `L¹(G²)` norm of `testPoly n` equals `1`. -/
theorem integral_norm_testPoly (n : ℕ) : ∫ p, ‖testPoly n p‖ ∂walshHaar2 = 1 := by
  let g : WalshGroup → ℝ :=
    fun x ↦ ‖walshDirichlet (2 ^ (n + 1)) x - walshDirichlet (2 ^ n) x‖
  have hnorm : (fun p : WalshGroup × WalshGroup ↦ ‖testPoly n p‖) = fun p ↦ g p.1 * g p.2 := by
    ext p
    rw [testPoly_def, norm_mul]
  have hint1 : ∫ x : WalshGroup, g x ∂walshHaar = 1 := by
    simp_rw [g, norm_walshDirichlet_two_pow_sub]
    rw [MeasureTheory.integral_indicator (measurableSet_dyadicOriginInterval n),
      MeasureTheory.setIntegral_const, smul_eq_mul, walshHaar_real_dyadicOriginInterval]
    exact inv_mul_cancel₀ (by positivity)
  rw [hnorm, walshHaar2_eq_prod, MeasureTheory.integral_prod_mul (μ := walshHaar)
    (ν := walshHaar) (L := ℝ) g g, hint1, one_mul]

private theorem partialSum2D_testPoly_eq_prod_Ico (M N n : ℕ) (p : WalshGroup × WalshGroup) :
    partialSum2D M N (testPoly n) p =
      (∑ i ∈ Finset.Ico (2 ^ n) (min M (2 ^ (n + 1))), walsh i p.1) *
        (∑ j ∈ Finset.Ico (2 ^ n) (min N (2 ^ (n + 1))), walsh j p.2) := by
  rw [partialSum2D_eq_sum]
  simp_rw [walshCoeff2D_testPoly]
  have hterm : ∀ i j : ℕ,
      (if 2 ^ n ≤ i ∧ i < 2 ^ (n + 1) ∧ 2 ^ n ≤ j ∧ j < 2 ^ (n + 1) then (1 : ℂ) else 0) *
          (walsh i p.1 * walsh j p.2) =
        (if 2 ^ n ≤ i ∧ i < 2 ^ (n + 1) then walsh i p.1 else 0) *
          (if 2 ^ n ≤ j ∧ j < 2 ^ (n + 1) then walsh j p.2 else 0) := by
    intro i j; split_ifs <;> simp_all
  simp_rw [hterm, ← Finset.sum_mul_sum]
  have hfilt : ∀ (K : ℕ) (x : WalshGroup),
      (∑ i ∈ Finset.range K, if 2 ^ n ≤ i ∧ i < 2 ^ (n + 1) then walsh i x else 0) =
        ∑ i ∈ Finset.Ico (2 ^ n) (min K (2 ^ (n + 1))), walsh i x := by
    intro K x
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hfilt M p.1, hfilt N p.2]

private theorem sum_Ico_walsh_eq_sub {n K : ℕ} (hnK : 2 ^ n ≤ K) (x : WalshGroup) :
    ∑ i ∈ Finset.Ico (2 ^ n) K, walsh i x = walshDirichlet K x - walshDirichlet (2 ^ n) x := by
  rw [walshDirichlet_eq_sum, walshDirichlet_eq_sum]
  exact eq_sub_of_add_eq' (Finset.sum_range_add_sum_Ico (fun i ↦ walsh i x) hnK)

/-- Dyadic-order partial sums `S_{2^k, 2^k} f_{n,n}` vanish for `k ≤ n` and equal `f_{n,n}` for
`n < k`. -/
theorem partialSum2D_two_pow_testPoly (n k : ℕ) (p : WalshGroup × WalshGroup) :
    partialSum2D (2 ^ k) (2 ^ k) (testPoly n) p = if k ≤ n then 0 else testPoly n p := by
  rw [partialSum2D_testPoly_eq_prod_Ico]
  split_ifs with hkn
  · have hle : min (2 ^ k) (2 ^ (n + 1)) ≤ 2 ^ n :=
      min_le_of_left_le (Nat.pow_le_pow_right (by norm_num) hkn)
    rw [Finset.Ico_eq_empty_of_le hle, Finset.sum_empty, zero_mul]
  · have hnk : n + 1 ≤ k := Nat.lt_of_not_ge hkn
    have hpow : 2 ^ (n + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hnk
    have hpow0 : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)
    rw [min_eq_right hpow, sum_Ico_walsh_eq_sub hpow0, sum_Ico_walsh_eq_sub hpow0, testPoly_def]

private theorem iSup_enorm_partialSum2D_testPoly (n : ℕ) (q : WalshGroup × WalshGroup) :
    (⨆ k : ℕ, ‖partialSum2D (2 ^ k) (2 ^ k) (testPoly n) q‖ₑ) = ‖testPoly n q‖ₑ := by
  refine le_antisymm (iSup_le fun k ↦ ?_) ?_
  · rw [partialSum2D_two_pow_testPoly]
    split_ifs <;> simp
  · refine le_iSup_of_le (n + 1) ?_
    rw [partialSum2D_two_pow_testPoly, ite_eq_right_iff.mpr (by omega)]

/-- Every test polynomial `testPoly n` belongs to the 2D dyadic Hardy space `H_1(G²)`. -/
theorem memHardy2D_testPoly (n : ℕ) : MemHardy2D 1 (testPoly n) := by
  rw [memHardy2D_iff]
  refine ⟨one_pos, integrable_testPoly n, ?_⟩
  rw [eHardyNorm2D_one_eq_lintegral_sup_partialSum2D (integrable_testPoly n)]
  simp_rw [iSup_enorm_partialSum2D_testPoly]
  rw [← MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm (integrable_testPoly n),
    integral_norm_testPoly, ENNReal.ofReal_one]
  exact ENNReal.one_lt_top

/-- The `H_1(G²)` Hardy norm of `testPoly n` equals `1`. -/
theorem hardyNorm2D_testPoly (n : ℕ) : hardyNorm2D 1 (testPoly n) = 1 := by
  rw [hardyNorm2D_one_eq_integral_sup_partialSum2D (memHardy2D_testPoly n)]
  have hsup : ∀ q : WalshGroup × WalshGroup,
      (⨆ k : ℕ, ‖partialSum2D (2 ^ k) (2 ^ k) (testPoly n) q‖) = ‖testPoly n q‖ := by
    intro q
    refine le_antisymm (ciSup_le fun k ↦ ?_) ?_
    · rw [partialSum2D_two_pow_testPoly]
      split_ifs <;> simp [norm_nonneg]
    · have hbdd : BddAbove (Set.range fun k : ℕ ↦
          ‖partialSum2D (2 ^ k) (2 ^ k) (testPoly n) q‖) := by
        refine ⟨‖testPoly n q‖, ?_⟩
        rintro _ ⟨k, rfl⟩
        dsimp only
        rw [partialSum2D_two_pow_testPoly]
        split_ifs <;> simp [norm_nonneg]
      refine le_trans ?_ (le_ciSup hbdd (n + 1))
      rw [partialSum2D_two_pow_testPoly, ite_eq_right_iff.mpr (by omega)]
  simp_rw [hsup]
  exact integral_norm_testPoly n

/-! ### Section 2: Intermediate quadratic partial sums and `L¹` lower bound (Eq. (9)) -/

/-- For `2^n < k ≤ 2^{n+1}`, the quadratic partial sum `S_{k,k} f_{n,n}` shifts to
`w_{2^n}(x) w_{2^n}(y) D_{k - 2^n}(x) D_{k - 2^n}(y)`. -/
theorem partialSum2D_testPoly_eq {n k : ℕ} (hnk : 2 ^ n < k) (hk : k ≤ 2 ^ (n + 1))
    (p : WalshGroup × WalshGroup) :
    partialSum2D k k (testPoly n) p =
      (walsh (2 ^ n) p.1 * walsh (2 ^ n) p.2) *
        (walshDirichlet (k - 2 ^ n) p.1 * walshDirichlet (k - 2 ^ n) p.2) := by
  rw [partialSum2D_testPoly_eq_prod_Ico, min_eq_left hk,
    sum_Ico_walsh_eq_sub hnk.le, sum_Ico_walsh_eq_sub hnk.le]
  have hm : k - 2 ^ n ≤ 2 ^ n := by
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    omega
  have hadd : k - 2 ^ n + 2 ^ n = k := Nat.sub_add_cancel hnk.le
  have hd : ∀ x : WalshGroup, walshDirichlet k x - walshDirichlet (2 ^ n) x =
      walsh (2 ^ n) x * walshDirichlet (k - 2 ^ n) x := fun x ↦ by
    conv_lhs => rw [← hadd]
    rw [walshDirichlet_add_two_pow hm x]
    ring
  rw [hd p.1, hd p.2]
  ring

/-- Lower bound on the `L¹(G²)` norm of intermediate quadratic partial sums:
`V(k - 2^n)^2 / 64 ≤ ‖S_{k,k} f_{n,n}‖_1` for `2^n < k ≤ 2^{n+1}`. -/
theorem integral_norm_partialSum2D_testPoly_ge {n k : ℕ} (hnk : 2 ^ n < k)
    (hk : k ≤ 2 ^ (n + 1)) :
    (binaryVariation (k - 2 ^ n) : ℝ) ^ 2 / 64 ≤
      ∫ p, ‖partialSum2D k k (testPoly n) p‖ ∂walshHaar2 := by
  let g : WalshGroup → ℝ := fun x ↦ ‖walshDirichlet (k - 2 ^ n) x‖
  have hnorm : (fun p : WalshGroup × WalshGroup ↦ ‖partialSum2D k k (testPoly n) p‖) =
      fun p ↦ g p.1 * g p.2 := by
    ext p
    rw [partialSum2D_testPoly_eq hnk hk p, norm_mul, norm_mul, norm_mul,
      norm_walsh, norm_walsh, mul_one, one_mul]
  rw [hnorm, walshHaar2_eq_prod, MeasureTheory.integral_prod_mul (μ := walshHaar)
    (ν := walshHaar) (L := ℝ) g g, ← lebesgueConst_eq_integral, ← sq]
  have hle : (binaryVariation (k - 2 ^ n) : ℝ) / 8 ≤ lebesgueConst (k - 2 ^ n) :=
    (lebesgueConst_two_sided (k - 2 ^ n)).1
  have hsq : ((binaryVariation (k - 2 ^ n) : ℝ) / 8) ^ 2 ≤ lebesgueConst (k - 2 ^ n) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hle 2
  linarith

/-! ### Section 3: Theorem 1 (strong divergence in `H_1(G²)`) -/

private theorem log_add_one_le_three_mul_log_two {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k)
    (hk : k ≤ 2 ^ (n + 1)) :
    Real.log ((k : ℝ) + 1) ≤ 3 * (n : ℝ) * Real.log 2 := by
  have h1 : (k : ℝ) + 1 ≤ (2 : ℝ) ^ (3 * n) := by
    have hk_real : (k : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by exact_mod_cast hk
    have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by norm_cast; exact Nat.one_le_two_pow
    have hexp : n + 2 ≤ 3 * n := by omega
    calc (k : ℝ) + 1 ≤ (2 : ℝ) ^ (n + 1) + (2 : ℝ) ^ (n + 1) := by linarith
      _ = (2 : ℝ) ^ (n + 2) := by ring
      _ ≤ (2 : ℝ) ^ (3 * n) := by exact pow_le_pow_right₀ (by norm_num) hexp
  have hpos : 0 < (k : ℝ) + 1 := by positivity
  calc Real.log ((k : ℝ) + 1) ≤ Real.log ((2 : ℝ) ^ (3 * n)) := Real.log_le_log hpos h1
    _ = ((3 * n : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
    _ = 3 * (n : ℝ) * Real.log 2 := by push_cast; ring

private theorem sum_Icc_binaryVariation_sq_ge {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ 2 * (2 ^ n : ℝ) / 4 ≤
      ∑ m ∈ Finset.Icc 1 (2 ^ n), (binaryVariation m : ℝ) ^ 2 := by
  have hsum_nat : ∑ m ∈ Finset.Icc 1 (2 ^ n), binaryVariation m =
      (n + 1) * 2 ^ (n - 1) + 2 := by
    simp_rw [binaryVariation_def]
    exact Vilenkin.sum_Icc_two_pow_binaryVariation hn
  have hsum_ge : (n : ℝ) * (2 ^ n : ℝ) / 2 ≤
      ∑ m ∈ Finset.Icc 1 (2 ^ n), (binaryVariation m : ℝ) := by
    have hcast : (∑ m ∈ Finset.Icc 1 (2 ^ n), (binaryVariation m : ℝ)) =
        (((n + 1) * 2 ^ (n - 1) + 2 : ℕ) : ℝ) := by exact_mod_cast hsum_nat
    rw [hcast]
    have h2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
      have : n = (n - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have hnat : n * 2 ^ n ≤ 2 * ((n + 1) * 2 ^ (n - 1) + 2) := by
      calc n * 2 ^ n = 2 * (n * 2 ^ (n - 1)) := by rw [h2]; ring
        _ ≤ 2 * ((n + 1) * 2 ^ (n - 1)) := by gcongr; exact Nat.le_succ n
        _ ≤ 2 * ((n + 1) * 2 ^ (n - 1) + 2) := by gcongr; exact Nat.le_add_right _ 2
    have hreal : (n : ℝ) * (2 ^ n : ℝ) ≤ 2 * (((n + 1) * 2 ^ (n - 1) + 2 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.Icc 1 (2 ^ n))
    (f := fun m ↦ (binaryVariation m : ℝ))
  have hcard : ((Finset.Icc 1 (2 ^ n)).card : ℝ) = (2 ^ n : ℝ) := by
    rw [Nat.card_Icc]; norm_cast
  rw [hcard] at hcs
  have hsq : ((n : ℝ) * (2 ^ n : ℝ) / 2) ^ 2 ≤
      (∑ m ∈ Finset.Icc 1 (2 ^ n), (binaryVariation m : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsum_ge 2
  have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have hmul : (n : ℝ) ^ 2 * (2 ^ n : ℝ) ^ 2 / 4 ≤
      (2 ^ n : ℝ) * ∑ m ∈ Finset.Icc 1 (2 ^ n), (binaryVariation m : ℝ) ^ 2 := by
    linarith
  nlinarith

private theorem strongDivergence_testPoly_lower {Φ : ℕ → ℝ} (hΦ_nonneg : ∀ n, 0 ≤ Φ n)
    (hΦ_mono : Monotone Φ) {n : ℕ} (hn : 1 ≤ n) :
    (1 / (4608 * Real.log 2 ^ 2)) * Φ (2 ^ n) ≤
      ∑ k ∈ Finset.Icc 1 (2 ^ (n + 1)),
        (∫ p, ‖partialSum2D k k (testPoly n) p‖ ∂walshHaar2) * Φ k /
          ((k : ℝ) * Real.log ((k : ℝ) + 1) ^ 2) := by
  let term : ℕ → ℝ := fun k ↦
    (∫ p, ‖partialSum2D k k (testPoly n) p‖ ∂walshHaar2) * Φ k /
      ((k : ℝ) * Real.log ((k : ℝ) + 1) ^ 2)
  change (1 / (4608 * Real.log 2 ^ 2)) * Φ (2 ^ n) ≤ ∑ k ∈ Finset.Icc 1 (2 ^ (n + 1)), term k
  have hterm_nonneg : ∀ k ∈ Finset.Icc 1 (2 ^ (n + 1)), 0 ≤ term k := fun k _ ↦ by
    refine div_nonneg (mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) (hΦ_nonneg k)) ?_
    positivity
  have hsub : Finset.Icc (2 ^ n + 1) (2 ^ (n + 1)) ⊆ Finset.Icc 1 (2 ^ (n + 1)) := by
    intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    exact ⟨le_trans (Nat.one_le_two_pow.trans (Nat.le_add_right _ _)) hk.1, hk.2⟩
  have hres : ∑ k ∈ Finset.Icc (2 ^ n + 1) (2 ^ (n + 1)), term k ≤
      ∑ k ∈ Finset.Icc 1 (2 ^ (n + 1)), term k :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ ↦ hterm_nonneg k hk
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let D : ℝ := 18 * Real.log 2 ^ 2 * ((n : ℝ) ^ 2 * (2 ^ n : ℝ))
  have hDpos : 0 < D := by positivity
  have hterm_ge : ∀ k ∈ Finset.Icc (2 ^ n + 1) (2 ^ (n + 1)),
      ((binaryVariation (k - 2 ^ n) : ℝ) ^ 2 / 64) * Φ (2 ^ n) / D ≤ term k := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    have hnk : 2 ^ n < k := Nat.lt_of_succ_le hk.1
    have hk1 : 1 ≤ k := Nat.one_le_two_pow.trans hnk.le
    have hI : (binaryVariation (k - 2 ^ n) : ℝ) ^ 2 / 64 ≤
        ∫ p, ‖partialSum2D k k (testPoly n) p‖ ∂walshHaar2 :=
      integral_norm_partialSum2D_testPoly_ge hnk hk.2
    have hΦk : Φ (2 ^ n) ≤ Φ k := hΦ_mono hnk.le
    have hnum : ((binaryVariation (k - 2 ^ n) : ℝ) ^ 2 / 64) * Φ (2 ^ n) ≤
        (∫ p, ‖partialSum2D k k (testPoly n) p‖ ∂walshHaar2) * Φ k :=
      mul_le_mul hI hΦk (hΦ_nonneg (2 ^ n)) (integral_nonneg fun _ ↦ norm_nonneg _)
    have hden_pos : 0 < (k : ℝ) * Real.log ((k : ℝ) + 1) ^ 2 := by
      have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
      have hlogpos : 0 < Real.log ((k : ℝ) + 1) := by
        refine Real.log_pos ?_
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        linarith
      positivity
    have hden_le : (k : ℝ) * Real.log ((k : ℝ) + 1) ^ 2 ≤ D := by
      have hk_le : (k : ℝ) ≤ 2 * (2 ^ n : ℝ) := by
        have : (k : ℝ) ≤ (2 ^ (n + 1) : ℝ) := by exact_mod_cast hk.2
        linarith [show (2 ^ (n + 1) : ℝ) = 2 * (2 ^ n : ℝ) by ring]
      have hlog_nonneg : 0 ≤ Real.log ((k : ℝ) + 1) := by
        refine Real.log_nonneg ?_
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        linarith
      have hlog_sq : Real.log ((k : ℝ) + 1) ^ 2 ≤ (3 * (n : ℝ) * Real.log 2) ^ 2 :=
        pow_le_pow_left₀ hlog_nonneg (log_add_one_le_three_mul_log_two hn hk1 hk.2) 2
      have hmul : (k : ℝ) * Real.log ((k : ℝ) + 1) ^ 2 ≤
          (2 * (2 ^ n : ℝ)) * (3 * (n : ℝ) * Real.log 2) ^ 2 :=
        mul_le_mul hk_le hlog_sq (sq_nonneg _) (by positivity)
      calc (k : ℝ) * Real.log ((k : ℝ) + 1) ^ 2
          ≤ (2 * (2 ^ n : ℝ)) * (3 * (n : ℝ) * Real.log 2) ^ 2 := hmul
        _ = D := by dsimp [D]; ring
    exact div_le_div₀ (mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) (hΦ_nonneg k))
      hnum hden_pos hden_le
  have hsum_ge :
      ∑ k ∈ Finset.Icc (2 ^ n + 1) (2 ^ (n + 1)),
        ((binaryVariation (k - 2 ^ n) : ℝ) ^ 2 / 64) * Φ (2 ^ n) / D ≤
      ∑ k ∈ Finset.Icc (2 ^ n + 1) (2 ^ (n + 1)), term k :=
    Finset.sum_le_sum hterm_ge
  have hreindex :
      ∑ k ∈ Finset.Icc (2 ^ n + 1) (2 ^ (n + 1)),
        ((binaryVariation (k - 2 ^ n) : ℝ) ^ 2 / 64) * Φ (2 ^ n) / D =
      (Φ (2 ^ n) / (64 * D)) * ∑ m ∈ Finset.Icc 1 (2 ^ n), (binaryVariation m : ℝ) ^ 2 := by
    have hbij : ∑ k ∈ Finset.Icc (2 ^ n + 1) (2 ^ (n + 1)),
          (binaryVariation (k - 2 ^ n) : ℝ) ^ 2 =
        ∑ m ∈ Finset.Icc 1 (2 ^ n), (binaryVariation m : ℝ) ^ 2 := by
      refine Finset.sum_bij (fun k _ ↦ k - 2 ^ n) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_Icc] at hk ⊢
        have : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
        omega
      · intro k₁ hk₁ k₂ hk₂ h
        simp only [Finset.mem_Icc] at hk₁ hk₂
        omega
      · intro m hm
        simp only [Finset.mem_Icc] at hm
        refine ⟨m + 2 ^ n, Finset.mem_Icc.2 ⟨by omega, by
          have : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
          omega⟩, by omega⟩
      · intro k _; rfl
    calc ∑ k ∈ Finset.Icc (2 ^ n + 1) (2 ^ (n + 1)),
          ((binaryVariation (k - 2 ^ n) : ℝ) ^ 2 / 64) * Φ (2 ^ n) / D
        = ∑ k ∈ Finset.Icc (2 ^ n + 1) (2 ^ (n + 1)),
            (Φ (2 ^ n) / (64 * D)) * (binaryVariation (k - 2 ^ n) : ℝ) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
      _ = (Φ (2 ^ n) / (64 * D)) *
            ∑ k ∈ Finset.Icc (2 ^ n + 1) (2 ^ (n + 1)), (binaryVariation (k - 2 ^ n) : ℝ) ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ = (Φ (2 ^ n) / (64 * D)) * ∑ m ∈ Finset.Icc 1 (2 ^ n), (binaryVariation m : ℝ) ^ 2 := by
          rw [hbij]
  have hvar := sum_Icc_binaryVariation_sq_ge hn
  have hscale : (Φ (2 ^ n) / (64 * D)) * ((n : ℝ) ^ 2 * (2 ^ n : ℝ) / 4) ≤
      (Φ (2 ^ n) / (64 * D)) * ∑ m ∈ Finset.Icc 1 (2 ^ n), (binaryVariation m : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left hvar
      (div_nonneg (hΦ_nonneg (2 ^ n)) (mul_nonneg (by norm_num) hDpos.le))
  have hsimp : (Φ (2 ^ n) / (64 * D)) * ((n : ℝ) ^ 2 * (2 ^ n : ℝ) / 4) =
      (1 / (4608 * Real.log 2 ^ 2)) * Φ (2 ^ n) := by
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have h2_ne : (2 ^ n : ℝ) ≠ 0 := by positivity
    have hl_ne : Real.log 2 ≠ 0 := hlog2.ne'
    dsimp [D]
    field_simp
    ring
  linarith

/-- Finitary unboundedness of weighted quadratic strong sums: for any nonnegative,
nondecreasing weight `Φ : ℕ → ℝ` with `Φ(n) → +∞`, the weighted quadratic strong sums
`∑_{k=1}^N ‖S_{k,k} f‖_1 Φ(k) / (k log²(k + 1))` are unbounded on the unit ball of `H_1(G²)`. -/
theorem strongDivergence_partialSum_unbounded {Φ : ℕ → ℝ} (hΦ_nonneg : ∀ n, 0 ≤ Φ n)
    (hΦ_mono : Monotone Φ) (hΦ_top : Filter.Tendsto Φ Filter.atTop Filter.atTop) :
    ∀ M : ℝ, ∃ f : WalshGroup × WalshGroup → ℂ, MemHardy2D 1 f ∧ hardyNorm2D 1 f ≤ 1 ∧
      ∃ N : ℕ, M < ∑ k ∈ Finset.Icc 1 N,
        (∫ p, ‖partialSum2D k k f p‖ ∂walshHaar2) * Φ k /
          ((k : ℝ) * Real.log ((k : ℝ) + 1) ^ 2) := by
  intro M
  have hcpos : 0 < 1 / (4608 * Real.log 2 ^ 2) := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have htend : Filter.Tendsto (fun n : ℕ ↦ (1 / (4608 * Real.log 2 ^ 2)) * Φ n)
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hcpos hΦ_top
  have hev : ∀ᶠ n in Filter.atTop,
      1 ≤ n ∧ M < (1 / (4608 * Real.log 2 ^ 2)) * Φ n :=
    (Filter.eventually_ge_atTop 1).and (htend.eventually_gt_atTop M)
  rcases hev.exists with ⟨n, hn1, hnM⟩
  have hmono2 : (1 / (4608 * Real.log 2 ^ 2)) * Φ n ≤
      (1 / (4608 * Real.log 2 ^ 2)) * Φ (2 ^ n) :=
    mul_le_mul_of_nonneg_left (hΦ_mono Nat.lt_two_pow_self.le) hcpos.le
  refine ⟨testPoly n, memHardy2D_testPoly n, (hardyNorm2D_testPoly n).le, 2 ^ (n + 1), ?_⟩
  exact lt_of_lt_of_le (lt_of_lt_of_le hnM hmono2)
    (strongDivergence_testPoly_lower hΦ_nonneg hΦ_mono hn1)

/-- Extended-real (`ℝ≥0∞`) supremum-series form of quadratic strong divergence:
`sup_{‖f‖_{H_1} ≤ 1} ∑_{k=1}^∞ ‖S_{k,k} f‖_1 Φ(k) / (k log²(k + 1)) = ∞`. -/
theorem strongDivergence_ennreal_iSup_eq_top {Φ : ℕ → ℝ} (hΦ_nonneg : ∀ n, 0 ≤ Φ n)
    (hΦ_mono : Monotone Φ) (hΦ_top : Filter.Tendsto Φ Filter.atTop Filter.atTop) :
    (⨆ f ∈ {f : WalshGroup × WalshGroup → ℂ | MemHardy2D 1 f ∧ hardyNorm2D 1 f ≤ 1},
      ∑' k : ℕ, ENNReal.ofReal
        ((∫ p, ‖partialSum2D (k + 1) (k + 1) f p‖ ∂walshHaar2) * Φ (k + 1) /
          (((k + 1 : ℕ) : ℝ) * Real.log (((k + 1 : ℕ) : ℝ) + 1) ^ 2))) = ⊤ := by
  by_contra hne
  set S : ℝ≥0∞ :=
    ⨆ f ∈ {f : WalshGroup × WalshGroup → ℂ | MemHardy2D 1 f ∧ hardyNorm2D 1 f ≤ 1},
      ∑' k : ℕ, ENNReal.ofReal
        ((∫ p, ‖partialSum2D (k + 1) (k + 1) f p‖ ∂walshHaar2) * Φ (k + 1) /
          (((k + 1 : ℕ) : ℝ) * Real.log (((k + 1 : ℕ) : ℝ) + 1) ^ 2))
  rcases strongDivergence_partialSum_unbounded hΦ_nonneg hΦ_mono hΦ_top (S.toReal + 1) with
    ⟨f, hf_mem, hf_norm, N, hlt⟩
  let a : ℕ → ℝ := fun k ↦
    (∫ p, ‖partialSum2D k k f p‖ ∂walshHaar2) * Φ k /
      ((k : ℝ) * Real.log ((k : ℝ) + 1) ^ 2)
  have ha_nonneg : ∀ k : ℕ, 0 ≤ a k := fun k ↦ by
    refine div_nonneg (mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) (hΦ_nonneg k)) ?_
    positivity
  have hsum_eq : ∀ M : ℕ, ∑ k ∈ Finset.Icc 1 M, a k = ∑ k ∈ Finset.range M, a (k + 1) := by
    intro M
    induction M with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih, Finset.sum_Icc_succ_top (by omega)]
  have h_le_S : ENNReal.ofReal (S.toReal + 1) ≤ S := by
    calc ENNReal.ofReal (S.toReal + 1)
        ≤ ENNReal.ofReal (∑ k ∈ Finset.Icc 1 N, a k) := ENNReal.ofReal_le_ofReal hlt.le
      _ = ENNReal.ofReal (∑ k ∈ Finset.range N, a (k + 1)) := by rw [hsum_eq N]
      _ = ∑ k ∈ Finset.range N, ENNReal.ofReal (a (k + 1)) :=
          ENNReal.ofReal_sum_of_nonneg fun k _ ↦ ha_nonneg (k + 1)
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (a (k + 1)) := sum_le_tsum _
      _ ≤ S := le_biSup (fun g ↦ ∑' k : ℕ, ENNReal.ofReal
            ((∫ p, ‖partialSum2D (k + 1) (k + 1) g p‖ ∂walshHaar2) * Φ (k + 1) /
              (((k + 1 : ℕ) : ℝ) * Real.log (((k + 1 : ℕ) : ℝ) + 1) ^ 2)))
          ⟨hf_mem, hf_norm⟩
  have hle_real : S.toReal + 1 ≤ S.toReal := (ENNReal.ofReal_le_iff_le_toReal hne).1 h_le_S
  linarith

/-! ### Section 4: Fine's binary-variation Cesàro asymptotic note (`main.tex` L295--296) -/

/-- Sharp Cesàro asymptotic for binary variation:
`(∑_{k=1}^n V(k)) / (n log n) → 1 / (2 log 2)` as `n → ∞`. -/
theorem cesaro_binaryVariation_sharp :
    Filter.Tendsto
      (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, (binaryVariation k : ℝ)) / ((n : ℝ) * Real.log n))
      Filter.atTop (nhds (1 / (2 * Real.log 2))) := by
  simp_rw [binaryVariation_def]
  exact Vilenkin.tendsto_cesaro_binaryVariation

/-- Counterexample disproving the constant `1 / (4 log 2)` in Fine's binary-variation
Cesàro asymptotic (the true limit is `1 / (2 log 2)`). -/
theorem cesaro_binaryVariation_erratum_counterexample :
    ¬ Filter.Tendsto
      (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, (binaryVariation k : ℝ)) / ((n : ℝ) * Real.log n))
      Filter.atTop (nhds (1 / (4 * Real.log 2))) := by
  intro hbad
  have heq : (1 / (2 * Real.log 2) : ℝ) = 1 / (4 * Real.log 2) :=
    tendsto_nhds_unique cesaro_binaryVariation_sharp hbad
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp at heq
  norm_num at heq

end Papers.arxiv_1410_7634
