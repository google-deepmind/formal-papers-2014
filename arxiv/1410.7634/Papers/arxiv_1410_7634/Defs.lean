module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Tephnadze, "A note on the strong
   convergence of two-dimensional Walsh-Fourier series", arXiv:1410.7634 (v1),
   https://arxiv.org/abs/1410.7634v1. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Vilenkin.ProductHardy
public import PaperLib.Analysis.Vilenkin.WalshVariation

/-!
# Definitions and Cited Walsh-Fourier Identities for `arXiv:1410.7634v1`

Formalizes the paper-specific definitions, notation bridges, and cited preliminary identities from
George Tephnadze, *A note on the strong convergence of two-dimensional Walsh-Fourier series*
(`arXiv:1410.7634v1`), stated directly on the canonical `PaperLib.Analysis.Vilenkin` carriers:
- the Walsh group `WalshGroup = Vilenkin.Group (fun _ ↦ 2)`, Haar measure `walshHaar`, product Haar
  measure `walshHaar2`, and dyadic neighborhoods `dyadicInterval` / `dyadicOriginInterval`;
- binary length `binaryLength`, binary variation `binaryVariation`, Rademacher functions
  `rademacher`, real-valued Walsh--Paley functions `walsh`, and Walsh--Dirichlet kernels
  `walshDirichlet`;
- cited Walsh--Dirichlet kernel identities `walshDirichlet_two_pow`,
  `walshDirichlet_add_two_pow`, and two-sided Schipp--Wade--Simon--Pál Lebesgue-constant bounds
  `lebesgueConst_two_sided`;
- two-dimensional Walsh--Fourier coefficients `walshCoeff2D`, rectangular partial sums
  `partialSum2D`, dyadic maximal function `dyadicMaximal2D`, Hardy spaces `MemHardy2D` /
  `hardyNorm2D`, and Weisz's maximal characterization
  `hardyNorm2D_one_eq_integral_sup_partialSum2D`.

## Source correspondence

Corresponds to `main.tex` (L83--198):
- L83--102: `walshBase`, `WalshGroup`, `walshHaar`, `walshHaar2`, `dyadicInterval`,
  `dyadicOriginInterval`.
- L104--131: `binaryLength`, `binaryVariation`, `binaryVariation_eq_tsum`, `rademacher`,
  `rademacher_eq_neg_one_pow`, `walsh`, `walsh_eq_rademacher_mul_neg_one_pow`.
- L133--164: `walshDirichlet`, `walshDirichlet_two_pow` (Eq. (1)),
  `walshDirichlet_add_two_pow` (Eq. (2)), `lebesgueConst`, `lebesgueConst_two_sided` (Eq. (3)).
- L166--198: `walshCoeff2D`, `partialSum2D`, `dyadicMaximal2D`, `eHardyNorm2D`, `hardyNorm2D`,
  `MemHardy2D`, `hardyNorm2D_one_eq_integral_sup_partialSum2D` (Eq. (4)).
-/

public section

open Filter MeasureTheory Set Topology PaperLib
open scoped BigOperators ENNReal

namespace Papers.arxiv_1410_7634

/-! ### Section 1: The Walsh group, Haar measures, and dyadic neighborhoods -/

/-- The constant base sequence `k ↦ 2` defining the Walsh group. -/
abbrev walshBase : ℕ → ℕ := fun _ ↦ 2

/-- Every coordinate modulus of the Walsh group equals `2 ≥ 2`. -/
theorem walshBase_ge_two : ∀ k : ℕ, 2 ≤ walshBase k := fun _ ↦ le_rfl

/-- The constant base sequence `walshBase` is bounded. -/
theorem walshBase_isBounded : Vilenkin.IsBounded walshBase := Vilenkin.isBounded_const_two

/-- The generalized radix sequence for `walshBase` is `2 ^ n`. -/
theorem walshBase_radix (n : ℕ) : Vilenkin.radix walshBase n = 2 ^ n :=
  Vilenkin.radix_const_two n

/-- The Walsh group `G = ∏_{k=0}^∞ Z₂` realized via `Vilenkin.Group (fun _ ↦ 2)`. -/
abbrev WalshGroup : Type := Vilenkin.Group walshBase

/-- The normalized Haar probability measure `μ` on `WalshGroup`. -/
noncomputable def walshHaar : Measure WalshGroup :=
  Vilenkin.haarMeasure walshBase walshBase_ge_two

/-- Definitional unfolding of `walshHaar`. -/
theorem walshHaar_def : walshHaar = Vilenkin.haarMeasure walshBase walshBase_ge_two := by rfl

/-- `walshHaar` is a probability measure on `WalshGroup`. -/
instance instIsProbabilityMeasureWalshHaar : IsProbabilityMeasure walshHaar := by
  rw [walshHaar_def]; infer_instance

/-- The normalized product Haar probability measure `μ × μ` on `WalshGroup × WalshGroup`. -/
noncomputable def walshHaar2 : Measure (WalshGroup × WalshGroup) :=
  Vilenkin.haarProd walshBase walshBase_ge_two

/-- Definitional unfolding of `walshHaar2`. -/
theorem walshHaar2_def : walshHaar2 = Vilenkin.haarProd walshBase walshBase_ge_two := by rfl

/-- `walshHaar2` coincides with `walshHaar.prod walshHaar`. -/
theorem walshHaar2_eq_prod : walshHaar2 = walshHaar.prod walshHaar := by
  rw [walshHaar2_def, walshHaar_def]
  exact Vilenkin.haarProd_def walshBase walshBase_ge_two

/-- `walshHaar2` is a probability measure on `WalshGroup × WalshGroup`. -/
instance instIsProbabilityMeasureWalshHaar2 : IsProbabilityMeasure walshHaar2 := by
  rw [walshHaar2_def]; infer_instance

/-- The `n`-th dyadic neighborhood `I_n(x)` around `x` in `WalshGroup`. -/
def dyadicInterval (n : ℕ) (x : WalshGroup) : Set WalshGroup :=
  Vilenkin.cylinder walshBase n x

/-- Definitional unfolding of `dyadicInterval`. -/
theorem dyadicInterval_def (n : ℕ) (x : WalshGroup) :
    dyadicInterval n x = Vilenkin.cylinder walshBase n x := by rfl

/-- At level `0`, `I_0(x) = G`. -/
@[simp]
theorem dyadicInterval_zero (x : WalshGroup) : dyadicInterval 0 x = Set.univ := by
  rw [dyadicInterval_def, Vilenkin.cylinder_zero]

/-- The zero-centered `n`-th dyadic interval `I_n := I_n(0)` in `WalshGroup`. -/
def dyadicOriginInterval (n : ℕ) : Set WalshGroup :=
  Vilenkin.zeroCylinder walshBase n

/-- Definitional unfolding of `dyadicOriginInterval`. -/
theorem dyadicOriginInterval_def (n : ℕ) :
    dyadicOriginInterval n = Vilenkin.zeroCylinder walshBase n := by rfl

/-- `dyadicOriginInterval n` equals `dyadicInterval n 0`. -/
theorem dyadicOriginInterval_eq (n : ℕ) : dyadicOriginInterval n = dyadicInterval n 0 := by
  rw [dyadicOriginInterval_def, dyadicInterval_def, Vilenkin.zeroCylinder_def]

/-- Every dyadic neighborhood `dyadicInterval n x` is measurable. -/
@[measurability]
theorem measurableSet_dyadicInterval (n : ℕ) (x : WalshGroup) :
    MeasurableSet (dyadicInterval n x) := by
  rw [dyadicInterval_def]; exact Vilenkin.measurableSet_cylinder walshBase n x

/-- Every zero-centered dyadic interval `dyadicOriginInterval n` is measurable. -/
@[measurability]
theorem measurableSet_dyadicOriginInterval (n : ℕ) :
    MeasurableSet (dyadicOriginInterval n) := by
  rw [dyadicOriginInterval_def]; exact Vilenkin.measurableSet_zeroCylinder walshBase n

/-- Haar measure of `dyadicInterval n x` equals `(2 ^ n : ℝ≥0∞)⁻¹`. -/
theorem walshHaar_dyadicInterval (n : ℕ) (x : WalshGroup) :
    walshHaar (dyadicInterval n x) = ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [walshHaar_def, dyadicInterval_def, Vilenkin.haarMeasure_cylinder walshBase_ge_two n x,
    walshBase_radix]

/-- Real Haar measure of `dyadicOriginInterval n` equals `(2 ^ n : ℝ)⁻¹`. -/
theorem walshHaar_real_dyadicOriginInterval (n : ℕ) :
    walshHaar.real (dyadicOriginInterval n) = (2 ^ n : ℝ)⁻¹ := by
  rw [walshHaar_def, dyadicOriginInterval_def,
    Vilenkin.haarMeasure_real_zeroCylinder walshBase_ge_two n, walshBase_radix]
  push_cast; rfl

/-- Product Haar measure of `I_n(p.1) ×ˢ I_n(p.2)` equals `((2 ^ n : ℝ≥0∞)⁻¹) ^ 2`. -/
theorem walshHaar2_prod_dyadicInterval (n : ℕ) (p : WalshGroup × WalshGroup) :
    walshHaar2 (dyadicInterval n p.1 ×ˢ dyadicInterval n p.2) =
      (((2 ^ n : ℕ) : ℝ≥0∞)⁻¹) ^ 2 := by
  rw [walshHaar2_eq_prod, Measure.prod_prod, walshHaar_dyadicInterval, walshHaar_dyadicInterval,
    sq]

/-! ### Section 2: Binary length, binary variation, Rademacher, and Walsh-Paley systems -/

/-- The binary length `|n| = max {j : n_j ≠ 0}` for `n ≥ 1` (implemented as `Nat.log 2 n`). -/
def binaryLength (n : ℕ) : ℕ := Nat.log 2 n

/-- Definitional unfolding of `binaryLength`. -/
theorem binaryLength_def (n : ℕ) : binaryLength n = Nat.log 2 n := by rfl

/-- Lower bound `2 ^ |n| ≤ n` for `n ≥ 1`. -/
theorem two_pow_binaryLength_le {n : ℕ} (hn : 1 ≤ n) : 2 ^ binaryLength n ≤ n := by
  rw [binaryLength_def]; exact Nat.pow_log_le_self 2 (by omega)

/-- Strict upper bound `n < 2 ^ (|n| + 1)` for every `n : ℕ`. -/
theorem lt_two_pow_binaryLength_succ (n : ℕ) : n < 2 ^ (binaryLength n + 1) := by
  rw [binaryLength_def]; exact Nat.lt_pow_succ_log_self one_lt_two n

/-- The binary variation `V(n) = n₀ + ∑_{k=1}^∞ |n_k - n_{k-1}|` of `n : ℕ`. -/
def binaryVariation (n : ℕ) : ℕ := Vilenkin.binaryVariation n

/-- Definitional unfolding of `binaryVariation`. -/
theorem binaryVariation_def (n : ℕ) : binaryVariation n = Vilenkin.binaryVariation n := by rfl

/-- Series formula `V(n) = n₀ + ∑' k, |n_{k+1} - n_k|` matching the paper's infinite sum. -/
theorem binaryVariation_eq_tsum (n : ℕ) :
    (binaryVariation n : ℝ) = ((n % 2 : ℕ) : ℝ) + ∑' k : ℕ,
      |(((n / 2 ^ (k + 1)) % 2 : ℕ) : ℝ) - (((n / 2 ^ k) % 2 : ℕ) : ℝ)| := by
  let d : ℕ → ℝ := fun k ↦
    |(((n / 2 ^ (k + 1)) % 2 : ℕ) : ℝ) - (((n / 2 ^ k) % 2 : ℕ) : ℝ)|
  have hterm : ∀ k : ℕ, d k =
      ((Int.natAbs ((((n / 2 ^ (k + 1)) % 2 : ℕ) : ℤ) -
        (((n / 2 ^ k) % 2 : ℕ) : ℤ)) : ℕ) : ℝ) := fun k ↦ by
    dsimp only [d]
    rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ (k + 1)) with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ k) with h0 | h0 <;>
      simp [h1, h0]
  have hzero : ∀ k ∉ Finset.range (Nat.log 2 n + 1), d k = 0 := fun k hk ↦ by
    have hk_ge : Nat.log 2 n + 1 ≤ k := by simpa [Finset.mem_range] using hk
    have hlt0 : n < 2 ^ k := lt_of_lt_of_le (Nat.lt_pow_succ_log_self one_lt_two n)
      (Nat.pow_le_pow_right (by norm_num) hk_ge)
    have hlt1 : n < 2 ^ (k + 1) := lt_of_lt_of_le hlt0 (Nat.pow_le_pow_right (by norm_num)
      (Nat.le_succ k))
    simp [d, Nat.div_eq_of_lt hlt0, Nat.div_eq_of_lt hlt1]
  rw [binaryVariation_def, Vilenkin.binaryVariation_def, Nat.cast_add, Nat.cast_sum,
    tsum_eq_sum hzero]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ (hterm k).symm

/-- The `k`-th Rademacher function `r_k(x) = (-1)^{x_k}` on `WalshGroup`. -/
noncomputable def rademacher (k : ℕ) (x : WalshGroup) : ℂ :=
  Vilenkin.rademacher walshBase k x

/-- Definitional unfolding of `rademacher`. -/
theorem rademacher_def (k : ℕ) (x : WalshGroup) :
    rademacher k x = Vilenkin.rademacher walshBase k x := by rfl

/-- Exact sign formula `r_k(x) = (-1)^{x_k}` for every `k : ℕ` and `x : WalshGroup`. -/
theorem rademacher_eq_neg_one_pow (k : ℕ) (x : WalshGroup) :
    rademacher k x = (-1 : ℂ) ^ (x k).val := by
  rw [rademacher_def, Vilenkin.rademacher_def]
  have hlt : (x k).val < 2 := ZMod.val_lt (x k)
  have hx01 : (x k).val = 0 ∨ (x k).val = 1 := by omega
  rcases hx01 with hx0 | hx1
  · simp [hx0]
  · simp only [hx1, pow_one, Nat.cast_one]
    have hexp : 2 * (Real.pi : ℂ) * Complex.I * 1 / (walshBase k : ℂ) =
        Real.pi * Complex.I := by
      change 2 * (Real.pi : ℂ) * Complex.I * 1 / (2 : ℂ) = Real.pi * Complex.I
      ring
    rw [hexp, Complex.exp_pi_mul_I]

/-- Every Rademacher function has norm `1`. -/
theorem norm_rademacher (k : ℕ) (x : WalshGroup) : ‖rademacher k x‖ = 1 := by
  rw [rademacher_def]; exact Vilenkin.norm_rademacher walshBase k x

/-- Every Rademacher function is real-valued (`star (r_k(x)) = r_k(x)`). -/
theorem star_rademacher_eq_self (k : ℕ) (x : WalshGroup) :
    star (rademacher k x) = rademacher k x := by
  rw [rademacher_eq_neg_one_pow, star_pow, star_neg, star_one]

/-- The `n`-th Walsh--Paley function `w_n(x)` on `WalshGroup`. -/
noncomputable def walsh (n : ℕ) (x : WalshGroup) : ℂ :=
  Vilenkin.vilenkinFun walshBase n x

/-- Definitional unfolding of `walsh`. -/
theorem walsh_def (n : ℕ) (x : WalshGroup) :
    walsh n x = Vilenkin.vilenkinFun walshBase n x := by rfl

/-- The `0`-th Walsh--Paley function is identically `1`. -/
@[simp]
theorem walsh_zero (x : WalshGroup) : walsh 0 x = 1 := by
  rw [walsh_def, Vilenkin.vilenkinFun_zero]

/-- Product representation `w_n(x) = ∏_{k=0}^{|n|} r_k(x)^{n_k}` over binary digits. -/
theorem walsh_eq_prod (n : ℕ) (x : WalshGroup) :
    walsh n x = ∏ k ∈ Finset.range (binaryLength n + 1),
      rademacher k x ^ ((n / 2 ^ k) % 2) := by
  rw [walsh_def, Vilenkin.vilenkinFun_def, binaryLength_def]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [rademacher_def, Vilenkin.digit_def, walshBase_radix]

/-- Paper formula `w_n(x) = r_{|n|}(x) (-1)^{\sum_{k=0}^{|n|-1} n_k x_k}` for `n ≥ 1`. -/
theorem walsh_eq_rademacher_mul_neg_one_pow {n : ℕ} (hn : 0 < n) (x : WalshGroup) :
    walsh n x = rademacher (binaryLength n) x *
      (-1 : ℂ) ^ (∑ k ∈ Finset.range (binaryLength n), ((n / 2 ^ k) % 2) * (x k).val) := by
  rw [walsh_eq_prod, Finset.prod_range_succ, mul_comm]
  have htop : (n / 2 ^ binaryLength n) % 2 = 1 := by
    have h1 : 1 ≤ n / 2 ^ binaryLength n :=
      Nat.div_pos (two_pow_binaryLength_le hn) (by positivity)
    have h2 : n / 2 ^ binaryLength n < 2 := (Nat.div_lt_iff_lt_mul (by positivity)).2
      (by simpa [pow_succ', mul_comm] using lt_two_pow_binaryLength_succ n)
    omega
  rw [htop, pow_one]
  congr 1
  have hpow : ∀ k : ℕ, rademacher k x ^ ((n / 2 ^ k) % 2) =
      (-1 : ℂ) ^ (((n / 2 ^ k) % 2) * (x k).val) := fun k ↦ by
    rw [rademacher_eq_neg_one_pow, mul_comm (((n / 2 ^ k) % 2)), pow_mul]
  simp_rw [hpow, Finset.prod_pow_eq_pow_sum]

/-- Every Walsh--Paley function has complex norm `1`. -/
theorem norm_walsh (n : ℕ) (x : WalshGroup) : ‖walsh n x‖ = 1 := by
  rw [walsh_def]; exact Vilenkin.norm_vilenkinFun walshBase n x

/-- Every Walsh--Paley function is real-valued (`star (w_n(x)) = w_n(x)`). -/
theorem star_walsh_eq_self (n : ℕ) (x : WalshGroup) : star (walsh n x) = walsh n x := by
  rw [walsh_eq_prod, star_prod]
  exact Finset.prod_congr rfl fun k _ ↦ by rw [star_pow, star_rademacher_eq_self]

/-- Every Walsh--Paley function has zero imaginary part. -/
theorem walsh_im_zero (n : ℕ) (x : WalshGroup) : (walsh n x).im = 0 := by
  have h := congrArg Complex.im (star_walsh_eq_self n x)
  rw [Complex.star_def, Complex.conj_im] at h
  linarith

/-! ### Section 3: Walsh-Dirichlet kernels, Lebesgue constants, and cited identities -/

/-- The `n`-th Walsh--Dirichlet kernel `D_n(x) = ∑_{k < n} w_k(x)`. -/
noncomputable def walshDirichlet (n : ℕ) (x : WalshGroup) : ℂ :=
  Vilenkin.dirichletKernel walshBase n x

/-- Definitional unfolding of `walshDirichlet`. -/
theorem walshDirichlet_def (n : ℕ) (x : WalshGroup) :
    walshDirichlet n x = Vilenkin.dirichletKernel walshBase n x := by rfl

/-- Sum representation `D_n(x) = ∑_{k < n} w_k(x)`. -/
theorem walshDirichlet_eq_sum (n : ℕ) (x : WalshGroup) :
    walshDirichlet n x = ∑ k ∈ Finset.range n, walsh k x := by
  rw [walshDirichlet_def, Vilenkin.dirichletKernel_def]
  exact Finset.sum_congr rfl fun k _ ↦ (walsh_def k x).symm

/-- Dyadic Walsh--Dirichlet kernel formula: `D_{2^n} = 2^n 1_{I_n}`. -/
theorem walshDirichlet_two_pow (n : ℕ) (x : WalshGroup) :
    walshDirichlet (2 ^ n) x =
      (dyadicOriginInterval n).indicator (fun _ ↦ (2 ^ n : ℂ)) x := by
  have h := Vilenkin.dirichletKernel_radix walshBase_ge_two n x
  rw [walshBase_radix] at h
  rw [walshDirichlet_def, dyadicOriginInterval_def, h]
  push_cast
  rfl

/-- Value of `walshDirichlet (2 ^ n)` inside `dyadicOriginInterval n`. -/
theorem walshDirichlet_two_pow_of_mem {n : ℕ} {x : WalshGroup}
    (hx : x ∈ dyadicOriginInterval n) : walshDirichlet (2 ^ n) x = (2 ^ n : ℂ) := by
  rw [walshDirichlet_two_pow, Set.indicator_of_mem hx]

/-- Value of `walshDirichlet (2 ^ n)` outside `dyadicOriginInterval n`. -/
theorem walshDirichlet_two_pow_of_notMem {n : ℕ} {x : WalshGroup}
    (hx : x ∉ dyadicOriginInterval n) : walshDirichlet (2 ^ n) x = 0 := by
  rw [walshDirichlet_two_pow, Set.indicator_of_notMem hx]

/-- Shifted Walsh--Dirichlet kernel identity: for `m ≤ 2^l`,
`D_{m + 2^l}(x) = D_{2^l}(x) + w_{2^l}(x) D_m(x)`. -/
theorem walshDirichlet_add_two_pow {m l : ℕ} (hm : m ≤ 2 ^ l) (x : WalshGroup) :
    walshDirichlet (m + 2 ^ l) x =
      walshDirichlet (2 ^ l) x + walsh (2 ^ l) x * walshDirichlet m x := by
  have hm' : m ≤ Vilenkin.radix walshBase l := by
    rw [walshBase_radix]
    exact hm
  have h := Vilenkin.dirichletKernel_add_radix walshBase_ge_two hm' x
  rw [walshBase_radix] at h
  rw [walshDirichlet_def, walshDirichlet_def, walshDirichlet_def, walsh_def]
  exact h

/-- The `n`-th Walsh Lebesgue constant `‖D_n‖_1 = ∫_G |D_n(x)| dμ(x)`. -/
noncomputable def lebesgueConst (n : ℕ) : ℝ :=
  Vilenkin.lebesgueConst walshBase walshBase_ge_two n

/-- Definitional unfolding of `lebesgueConst`. -/
theorem lebesgueConst_def (n : ℕ) :
    lebesgueConst n = Vilenkin.lebesgueConst walshBase walshBase_ge_two n := by rfl

/-- Integral formula `lebesgueConst n = ∫ x, ‖D_n(x)‖ ∂walshHaar`. -/
theorem lebesgueConst_eq_integral (n : ℕ) :
    lebesgueConst n = ∫ x, ‖walshDirichlet n x‖ ∂walshHaar := by
  rw [lebesgueConst_def, Vilenkin.lebesgueConst_def, walshHaar_def]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [walshDirichlet_def])

/-- Two-sided Schipp--Wade--Simon--Pál equivalence:
`V(n) / 8 ≤ ‖D_n‖_1 ≤ V(n)` for every `n : ℕ`. -/
theorem lebesgueConst_two_sided (n : ℕ) :
    (binaryVariation n : ℝ) / 8 ≤ lebesgueConst n ∧
      lebesgueConst n ≤ (binaryVariation n : ℝ) := by
  rw [lebesgueConst_def, binaryVariation_def]
  exact ⟨Vilenkin.binaryVariation_div_eight_le_lebesgueConst_two walshBase_ge_two n,
    Vilenkin.lebesgueConst_two_le_binaryVariation walshBase_ge_two n⟩

/-! ### Section 4: 2D Walsh-Fourier series, maximal function, and dyadic Hardy space -/

/-- The `(i, j)`-th 2D Walsh--Fourier coefficient of `f : WalshGroup × WalshGroup → ℂ`. -/
noncomputable def walshCoeff2D (f : WalshGroup × WalshGroup → ℂ) (i j : ℕ) : ℂ :=
  Vilenkin.fourierCoeff2D walshBase walshBase_ge_two f i j

/-- Definitional unfolding of `walshCoeff2D`. -/
theorem walshCoeff2D_def (f : WalshGroup × WalshGroup → ℂ) (i j : ℕ) :
    walshCoeff2D f i j = Vilenkin.fourierCoeff2D walshBase walshBase_ge_two f i j := by rfl

/-- Paper integral formula `\hat{f}(i, j) = ∫_{G^2} f(x, y) w_i(x) w_j(y) dμ(x, y)` (without
conjugation, since `w_i` and `w_j` are real-valued). -/
theorem walshCoeff2D_eq_integral (f : WalshGroup × WalshGroup → ℂ) (i j : ℕ) :
    walshCoeff2D f i j =
      ∫ p, f p * (walsh i p.1 * walsh j p.2) ∂walshHaar2 := by
  rw [walshCoeff2D_def, Vilenkin.fourierCoeff2D_def, walshHaar2_def]
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  dsimp only
  have h1 : star (Vilenkin.vilenkinFun walshBase i p.1) = Vilenkin.vilenkinFun walshBase i p.1 :=
    star_walsh_eq_self i p.1
  have h2 : star (Vilenkin.vilenkinFun walshBase j p.2) = Vilenkin.vilenkinFun walshBase j p.2 :=
    star_walsh_eq_self j p.2
  rw [h1, h2, walsh_def, walsh_def]

/-- The `(M, N)`-th rectangular partial sum `S_{M, N} f` of the 2D Walsh--Fourier series of `f`. -/
noncomputable def partialSum2D (M N : ℕ) (f : WalshGroup × WalshGroup → ℂ)
    (p : WalshGroup × WalshGroup) : ℂ :=
  Vilenkin.partialSum2D walshBase walshBase_ge_two M N f p

/-- Definitional unfolding of `partialSum2D`. -/
theorem partialSum2D_def (M N : ℕ) (f : WalshGroup × WalshGroup → ℂ)
    (p : WalshGroup × WalshGroup) :
    partialSum2D M N f p = Vilenkin.partialSum2D walshBase walshBase_ge_two M N f p := by rfl

/-- Exact sum `S_{M, N} f(x, y) = ∑_{i < M} ∑_{j < N} \hat{f}(i, j) w_i(x) w_j(y)`. -/
theorem partialSum2D_eq_sum (M N : ℕ) (f : WalshGroup × WalshGroup → ℂ)
    (p : WalshGroup × WalshGroup) :
    partialSum2D M N f p = ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range N,
      walshCoeff2D f i j * (walsh i p.1 * walsh j p.2) := by
  rw [partialSum2D_def, Vilenkin.partialSum2D_def]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [walshCoeff2D_def, walsh_def, walsh_def]

/-- The 2D dyadic maximal function `f^*(x, y)` in `ℝ≥0∞`. -/
noncomputable def dyadicMaximal2D (f : WalshGroup × WalshGroup → ℂ)
    (p : WalshGroup × WalshGroup) : ℝ≥0∞ :=
  Vilenkin.dyadicMaximal2D walshBase walshBase_ge_two f p

/-- Definitional unfolding of `dyadicMaximal2D`. -/
theorem dyadicMaximal2D_def (f : WalshGroup × WalshGroup → ℂ) (p : WalshGroup × WalshGroup) :
    dyadicMaximal2D f p = Vilenkin.dyadicMaximal2D walshBase walshBase_ge_two f p := by rfl

/-- Paper supremum formula
`f^*(x, y) = \sup_{n ∈ ℕ} (μ(I_n(x) × I_n(y)))⁻¹ ‖∫_{I_n(x) × I_n(y)} f dμ‖` in `ℝ≥0∞`. -/
theorem dyadicMaximal2D_eq_iSup (f : WalshGroup × WalshGroup → ℂ) (p : WalshGroup × WalshGroup) :
    dyadicMaximal2D f p = ⨆ n : ℕ,
      (walshHaar2 (dyadicInterval n p.1 ×ˢ dyadicInterval n p.2))⁻¹ *
        ‖∫ q in dyadicInterval n p.1 ×ˢ dyadicInterval n p.2, f q ∂walshHaar2‖ₑ := by
  rw [dyadicMaximal2D_def, Vilenkin.dyadicMaximal2D_eq_iSup_inv_measure, walshHaar2_def]
  refine iSup_congr fun n ↦ ?_
  rw [Vilenkin.squareCylinder_def, dyadicInterval_def, dyadicInterval_def]

/-- Extended-real dyadic Hardy quasinorm `(∫ (f^*)^p dμ)^{1/p}` on `WalshGroup × WalshGroup`. -/
noncomputable def eHardyNorm2D (p : ℝ) (f : WalshGroup × WalshGroup → ℂ) : ℝ≥0∞ :=
  Vilenkin.eHardyNorm2D walshBase walshBase_ge_two p f

/-- Definitional unfolding of `eHardyNorm2D`. -/
theorem eHardyNorm2D_def (p : ℝ) (f : WalshGroup × WalshGroup → ℂ) :
    eHardyNorm2D p f = Vilenkin.eHardyNorm2D walshBase walshBase_ge_two p f := by rfl

/-- Real-valued dyadic Hardy norm/quasinorm `‖f‖_{H_p}` on `WalshGroup × WalshGroup`. -/
noncomputable def hardyNorm2D (p : ℝ) (f : WalshGroup × WalshGroup → ℂ) : ℝ :=
  Vilenkin.hardyNorm2D walshBase walshBase_ge_two p f

/-- Definitional unfolding of `hardyNorm2D`. -/
theorem hardyNorm2D_def (p : ℝ) (f : WalshGroup × WalshGroup → ℂ) :
    hardyNorm2D p f = Vilenkin.hardyNorm2D walshBase walshBase_ge_two p f := by rfl

/-- Nonnegativity of `hardyNorm2D p f`. -/
theorem hardyNorm2D_nonneg (p : ℝ) (f : WalshGroup × WalshGroup → ℂ) :
    0 ≤ hardyNorm2D p f := by
  rw [hardyNorm2D_def]; exact Vilenkin.hardyNorm2D_nonneg walshBase walshBase_ge_two p f

/-- Membership in the 2D dyadic Hardy space `H_p(G^2)`: `0 < p`, `f ∈ L¹(G^2)`, and
`‖f^*‖_p < ∞`. -/
def MemHardy2D (p : ℝ) (f : WalshGroup × WalshGroup → ℂ) : Prop :=
  Vilenkin.MemHardy2D walshBase walshBase_ge_two p f

/-- Definitional unfolding of `MemHardy2D`. -/
theorem memHardy2D_def (p : ℝ) (f : WalshGroup × WalshGroup → ℂ) :
    MemHardy2D p f = Vilenkin.MemHardy2D walshBase walshBase_ge_two p f := by rfl

/-- Characterization of `MemHardy2D p f`. -/
theorem memHardy2D_iff {p : ℝ} {f : WalshGroup × WalshGroup → ℂ} :
    MemHardy2D p f ↔ 0 < p ∧ Integrable f walshHaar2 ∧ eHardyNorm2D p f < ⊤ := by
  rw [memHardy2D_def, eHardyNorm2D_def, walshHaar2_def]
  exact Vilenkin.memHardy2D_iff

/-- Extended-real maximal-sum identity for `f ∈ L¹(G^2)`:
`‖f‖_{H_1} = ∫⁻ q, sup_k ‖S_{2^k, 2^k} f(q)‖ₑ dμ₂(q)`. -/
theorem eHardyNorm2D_one_eq_lintegral_sup_partialSum2D
    {f : WalshGroup × WalshGroup → ℂ} (hf : Integrable f walshHaar2) :
    eHardyNorm2D 1 f =
      ∫⁻ q, ⨆ k : ℕ, ‖partialSum2D (2 ^ k) (2 ^ k) f q‖ₑ ∂walshHaar2 := by
  rw [eHardyNorm2D_def, walshHaar2_def,
    Vilenkin.eHardyNorm2D_one_eq_lintegral_sup_partialSum2D walshBase_ge_two hf]
  refine lintegral_congr fun q ↦ iSup_congr fun k ↦ ?_
  rw [partialSum2D_def, walshBase_radix]

/-- Weisz's maximal-sum identity: for `f ∈ H_1(G^2)`,
`‖f‖_{H_1} = ∫_{G^2} sup_{k ∈ ℕ} |S_{2^k, 2^k} f(x, y)| dμ(x, y)`. -/
theorem hardyNorm2D_one_eq_integral_sup_partialSum2D
    {f : WalshGroup × WalshGroup → ℂ} (hf : MemHardy2D 1 f) :
    hardyNorm2D 1 f =
      ∫ q, (⨆ k : ℕ, ‖partialSum2D (2 ^ k) (2 ^ k) f q‖) ∂walshHaar2 := by
  rw [hardyNorm2D_def, walshHaar2_def,
    Vilenkin.hardyNorm2D_one_eq_integral_sup_partialSum2D walshBase_ge_two hf]
  refine integral_congr_ae (Eventually.of_forall fun q ↦ iSup_congr fun k ↦ ?_)
  rw [partialSum2D_def, walshBase_radix]

end Papers.arxiv_1410_7634
