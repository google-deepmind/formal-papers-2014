module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilias Diakonikolas, Rocco A. Servedio,
   Li-Yang Tan, and Andrew Wan, "A Regularity Lemma and Low-Weight Approximators for Low-Degree
   Polynomial Threshold Functions", toc-v010a002, DOI: https://doi.org/10.4086/toc.2014.v010a002.
   Original paper copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied.
   See README.md.
-/

public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Foundations.BooleanAnalysis.Degree
public import CslibFrontier.Foundations.BooleanAnalysis.Influence
public import CslibFrontier.Foundations.BooleanAnalysis.PolynomialThreshold
public import CslibFrontier.Foundations.BooleanAnalysis.SignApproximation
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ENat.Basic
import CslibFrontier.Foundations.BooleanAnalysis.FourierRestriction
import CslibFrontier.Foundations.BooleanAnalysis.Variance
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definitions for the Regularity Lemma and Low-Weight Approximators for Low-Degree PTFs

Core definitions and semantic APIs for the formalization of Diakonikolas, Servedio, Tan, and Wan,
"A Regularity Lemma and Low-Weight Approximators for Low-Degree Polynomial Threshold Functions"
(*Theory of Computing* 10 (2014), Article 2; `doi:10.4086/toc.2014.v010a002`).

We reuse the canonical Boolean-cube Fourier analysis and decision-tree carriers from
`CslibFrontier`: `Cslib.BitString.signVal`, `chi`, `fourierCoeff`, `influence`, `totalInfluence`,
`lowDegree`, `totalDegree`, `IsPTF`, `signRound`, and `Cslib.DecisionTree`.

## Main definitions

* `Papers.toc_v010a002.ptfDist`: uniform distance `Pr_x[f x ≠ g x]` between Boolean functions.
* `Papers.toc_v010a002.IsCloseToConst`: `ε`-closeness to a constant Boolean function.
* `Papers.toc_v010a002.variance`: variance `Var[p] = 𝔼_x[(p x - 𝔼 p)^2]` on the Boolean cube.
* `Papers.toc_v010a002.IsRegular`: `τ`-regularity in `ℓ_∞` (Definition 3.1).
* `Papers.toc_v010a002.IsL2Regular`: `ε`-regularity in `ℓ_2` (Section 1.2).
* `Papers.toc_v010a002.criticalIndex`: the `τ`-critical index with respect to a coordinate
  ordering (Definition 3.1).
* `Papers.toc_v010a002.restrictPoly`, `Papers.toc_v010a002.restrictBool`: fixing a subset `H`
  of coordinates to an assignment `ρ`.
* `Papers.toc_v010a002.HasIntCoeffs`, `Papers.toc_v010a002.polyWeight`: integer-coefficient
  polynomials and their squared-coefficient weight `∑_S p̂(S)^2`.
* `Papers.toc_v010a002.NoDupPath`, `Papers.toc_v010a002.leafProb`,
  `Papers.toc_v010a002.leafAssignment`: decision-tree path probabilities and leaf restrictions.
-/

public section

namespace Papers.toc_v010a002

open Cslib Cslib.BitString Finset
open scoped BigOperators

section BasicDefs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Uniform probability over the Boolean cube `ι → Bool` that a predicate `P` holds. -/
@[expose] noncomputable def cubeProb (P : (ι → Bool) → Prop) : ℝ := by
  classical
  exact (dens (Finset.univ.filter P) : ℝ)

/-- Uniform probability distance `Pr_x[f x ≠ g x]` between two Boolean functions on the cube. -/
@[expose] noncomputable def ptfDist (f g : (ι → Bool) → Bool) : ℝ :=
  (hammingDist f g : ℝ) / 2 ^ Fintype.card ι

/-- A Boolean function `f` is `ε`-close to a constant function if it agrees with some constant
Boolean function on at least a `1 - ε` fraction of inputs. -/
@[expose] def IsCloseToConst (ε : ℝ) (f : (ι → Bool) → Bool) : Prop :=
  ∃ b : Bool, ptfDist f (fun _ ↦ b) ≤ ε

/-- The variance `Var[p] = 𝔼_x[(p x - 𝔼 p)^2]` of a real function on the uniform Boolean cube. -/
@[expose] noncomputable def variance (p : (ι → Bool) → ℝ) : ℝ :=
  𝔼 x, (p x - 𝔼 y, p y) ^ 2

/-- A polynomial `p` on the Boolean cube is `τ`-regular (in `ℓ_∞`, Definition 3.1) if every
coordinate influence is at most `τ` times the total influence of `p`. -/
@[expose] def IsRegular (τ : ℝ) (p : (ι → Bool) → ℝ) : Prop :=
  ∀ i : ι, influence i p ≤ τ * totalInfluence p

/-- A polynomial `p` on the Boolean cube is `ε`-regular in `ℓ_2` (Section 1.2) if the `ℓ_2`-norm
of its influence vector is at most `ε` times its total influence. -/
@[expose] def IsL2Regular (ε : ℝ) (p : (ι → Bool) → ℝ) : Prop :=
  √(∑ i : ι, influence i p ^ 2) ≤ ε * totalInfluence p

/-- Restricting a real function `p` by fixing the coordinates in `H` to `ρ` and leaving `Hᶜ`
unrestricted (using `Hᶜ.piecewise x ρ` to align with `Cslib.BitString.FourierRestriction`). -/
@[expose] def restrictPoly (p : (ι → Bool) → ℝ) (H : Finset ι) (ρ : ι → Bool) : (ι → Bool) → ℝ :=
  fun x ↦ p (Hᶜ.piecewise x ρ)

/-- Restricting a Boolean function `f` by fixing the coordinates in `H` to `ρ`. -/
@[expose] def restrictBool (f : (ι → Bool) → Bool) (H : Finset ι) (ρ : ι → Bool) :
    (ι → Bool) → Bool :=
  fun x ↦ f (Hᶜ.piecewise x ρ)

/-- A real function `q` on the Boolean cube has integer Fourier coefficients. -/
@[expose] def HasIntCoeffs (q : (ι → Bool) → ℝ) : Prop :=
  ∀ S : Finset ι, ∃ z : ℤ, fourierCoeff q S = z

/-- The weight of a polynomial `q` on the Boolean cube: the sum of squares of its Fourier
coefficients `∑_S q̂(S)^2`. -/
@[expose] noncomputable def polyWeight (q : (ι → Bool) → ℝ) : ℝ :=
  ∑ S : Finset ι, fourierCoeff q S ^ 2

/-- A real function `p` represents a Boolean function `f` as a PTF via `signRound` (where
`signRound p x = decide (p x < 0)`, i.e. `sign(0) = +1`). -/
@[expose] def RepresentsPTF (p : (ι → Bool) → ℝ) (f : (ι → Bool) → Bool) : Prop :=
  ∀ x, signRound p x = f x

/-- Strict PTF representation: `p` never vanishes and `signVal (f x) * p x > 0` everywhere. -/
@[expose] def StrictlyRepresentsPTF (p : (ι → Bool) → ℝ) (f : (ι → Bool) → Bool) : Prop :=
  ∀ x, 0 < signVal (f x) * p x

/-- The `τ`-critical index of `p` with respect to a coordinate ordering `e : Fin n ≃ ι`
(Definition 3.1): the least `i < n` such that
`Inf_{e i}(p) ≤ τ * ∑_{j ≥ i} Inf_{e j}(p)`, or `⊤` if no such `i` exists. -/
@[expose] noncomputable def criticalIndex {n : ℕ} (e : Fin n ≃ ι) (τ : ℝ) (p : (ι → Bool) → ℝ) :
    ℕ∞ := by
  classical
  exact if h : ∃ i : Fin n,
      influence (e i) p ≤ τ * ∑ j : Fin n with i ≤ j, influence (e j) p then
    ((Finset.univ.filter fun i : Fin n ↦
        influence (e i) p ≤ τ * ∑ j : Fin n with i ≤ j, influence (e j) p).min'
      (by
        obtain ⟨i, hi⟩ := h
        exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩) : ℕ)
  else
    ⊤

/-- The canonical universal constant `C₀ = 120 > 1` for the weak anti-concentration bound
(Theorem 2.3), chosen so that `16 * e^2 < 120`. -/
@[expose] def constC0 : ℝ := 120

/-- The universal constant `C = C₀^2` used throughout Sections 2–4. -/
@[expose] def constC : ℝ := constC0 ^ 2

end BasicDefs

section BasicAPI

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Semantic API for `cubeProb`, `ptfDist`, `IsCloseToConst`, `variance`, and `polyWeight` -/

/-- `cubeProb P` equals the uniform density of `Finset.univ.filter P` for any `DecidablePred P`. -/
theorem cubeProb_eq_dens (P : (ι → Bool) → Prop) [DecidablePred P] :
    cubeProb P = (dens (Finset.univ.filter P) : ℝ) := by
  classical
  unfold cubeProb
  congr 2
  ext x
  simp

/-- `cubeProb P` equals the uniform expectation of the indicator of `P`. -/
theorem cubeProb_eq_expect (P : (ι → Bool) → Prop) [DecidablePred P] :
    cubeProb P = 𝔼 x : ι → Bool, (if P x then (1 : ℝ) else 0) := by
  rw [cubeProb_eq_dens, Fintype.expect_boole]

/-- `cubeProb` is `1` when the predicate holds everywhere. -/
theorem cubeProb_of_forall {P : (ι → Bool) → Prop} (h : ∀ x, P x) :
    cubeProb P = 1 := by
  classical
  rw [cubeProb_eq_dens]
  have hall : Finset.univ.filter P = Finset.univ := by ext x; simp [h x]
  rw [hall, dens_univ, NNRat.cast_one]

/-- `ptfDist f g` equals the uniform density of `{x | f x ≠ g x}`. -/
theorem ptfDist_eq_dens (f g : (ι → Bool) → Bool) :
    ptfDist f g = (dens ({x : ι → Bool | f x ≠ g x} : Finset (ι → Bool)) : ℝ) := by
  classical
  simp only [ptfDist, dens, hammingDist, Fintype.card_fun, Fintype.card_bool, NNRat.cast_div,
    NNRat.cast_natCast]
  push_cast
  rfl

/-- `ptfDist f g` equals the expectation of the mismatch indicator. -/
theorem ptfDist_eq_expect (f g : (ι → Bool) → Bool) :
    ptfDist f g = 𝔼 x : ι → Bool, (if f x ≠ g x then (1 : ℝ) else 0) := by
  rw [ptfDist_eq_dens, Fintype.expect_boole]

/-- `ptfDist` is nonnegative. -/
theorem ptfDist_nonneg (f g : (ι → Bool) → Bool) : 0 ≤ ptfDist f g := by
  unfold ptfDist; positivity

/-- `ptfDist` is at most `1`. -/
theorem ptfDist_le_one (f g : (ι → Bool) → Bool) : ptfDist f g ≤ 1 := by
  rw [ptfDist_eq_dens]
  exact_mod_cast dens_le_one

/-- `ptfDist` is zero for identical functions. -/
@[simp]
theorem ptfDist_self (f : (ι → Bool) → Bool) : ptfDist f f = 0 := by
  simp [ptfDist]

/-- `ptfDist` is symmetric. -/
theorem ptfDist_comm (f g : (ι → Bool) → Bool) : ptfDist f g = ptfDist g f := by
  simp [ptfDist, hammingDist_comm]

/-- `ptfDist` satisfies the triangle inequality. -/
theorem ptfDist_triangle (f g h : (ι → Bool) → Bool) :
    ptfDist f h ≤ ptfDist f g + ptfDist g h := by
  unfold ptfDist
  rw [← add_div]
  gcongr
  exact_mod_cast hammingDist_triangle f g h

/-- Monotonicity of `IsCloseToConst` in `ε`. -/
theorem IsCloseToConst.mono {ε₁ ε₂ : ℝ} {f : (ι → Bool) → Bool}
    (h : IsCloseToConst ε₁ f) (hle : ε₁ ≤ ε₂) : IsCloseToConst ε₂ f :=
  let ⟨b, hb⟩ := h; ⟨b, hb.trans hle⟩

/-- Every constant Boolean function is `ε`-close to constant for any `ε ≥ 0`. -/
theorem isCloseToConst_const {ε : ℝ} (hε : 0 ≤ ε) (b : Bool) :
    IsCloseToConst ε (fun _ : ι → Bool ↦ b) :=
  ⟨b, by simpa using hε⟩

/-- Every Boolean function is `1/2`-close to some constant function. -/
theorem isCloseToConst_half (f : (ι → Bool) → Bool) : IsCloseToConst (1 / 2) f := by
  have hsum := hammingDist_false_div_add_hammingDist_true_div f
  change ptfDist f (fun _ ↦ false) + ptfDist f (fun _ ↦ true) = 1 at hsum
  by_cases h : ptfDist f (fun _ ↦ false) ≤ 1 / 2
  · exact ⟨false, h⟩
  · exact ⟨true, by linarith⟩

/-- `variance p` equals the expected squared deviation from the mean. -/
theorem variance_eq_expect_sq_sub (p : (ι → Bool) → ℝ) :
    variance p = 𝔼 x, (p x - 𝔼 y, p y) ^ 2 := rfl

/-- `variance` of the zero function is `0`. -/
theorem variance_zero : variance (0 : (ι → Bool) → ℝ) = 0 := by
  rw [variance_eq_expect_sq_sub]; simp

/-- `variance p` equals the sum of squared non-constant Fourier coefficients. -/
theorem variance_eq_sum_fourierCoeff_sq (p : (ι → Bool) → ℝ) :
    variance p = ∑ S with S ≠ ∅, fourierCoeff p S ^ 2 :=
  expect_sub_expect_sq_eq_sum_fourierCoeff_sq p

/-- `variance` is nonnegative. -/
theorem variance_nonneg (p : (ι → Bool) → ℝ) : 0 ≤ variance p := by
  rw [variance_eq_sum_fourierCoeff_sq]
  exact sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `variance (c • p) = c^2 * variance p`. -/
theorem variance_const_mul (c : ℝ) (p : (ι → Bool) → ℝ) :
    variance (fun x ↦ c * p x) = c ^ 2 * variance p := by
  simp only [variance_eq_sum_fourierCoeff_sq, fourierCoeff_const_mul, mul_pow, mul_sum]

/-- Adding a constant does not change the variance. -/
theorem variance_add_const (p : (ι → Bool) → ℝ) (c : ℝ) :
    variance (fun x ↦ p x + c) = variance p := by
  simp only [variance, expect_add_distrib, Fintype.expect_const]
  refine expect_congr rfl fun x _ ↦ ?_
  ring

/-- `variance p = 0` iff `p` is constant. -/
theorem variance_eq_zero_iff (p : (ι → Bool) → ℝ) :
    variance p = 0 ↔ ∀ x, p x = 𝔼 y, p y := by
  simp only [variance]
  constructor
  · intro h x
    have h0 := (Fintype.expect_eq_zero_iff_of_nonneg fun z ↦ sq_nonneg _).1 h
    have hx := congrFun h0 x
    simp only [Pi.zero_apply, sq_eq_zero_iff, sub_eq_zero] at hx
    exact hx
  · intro h
    rw [expect_congr rfl fun x _ ↦ by rw [h x, sub_self, zero_pow two_ne_zero]]
    exact Fintype.expect_const 0

/-- For a degree-`d` polynomial, `totalInfluence p ≤ d * variance p`. -/
theorem totalInfluence_le_deg_mul_variance {d : ℕ} {p : (ι → Bool) → ℝ}
    (hp : p ∈ lowDegree ℝ ι d) :
    totalInfluence p ≤ (d : ℝ) * variance p := by
  rw [totalInfluence_eq_sum_card_mul_fourierCoeff_sq, variance_eq_sum_fourierCoeff_sq, mul_sum]
  calc ∑ S : Finset ι, (#S : ℝ) * fourierCoeff p S ^ 2
      = ∑ S with S ≠ ∅, (#S : ℝ) * fourierCoeff p S ^ 2 := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun S _ hS ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hS
        simp [hS]
    _ ≤ ∑ S with S ≠ ∅, (d : ℝ) * fourierCoeff p S ^ 2 := by
        refine Finset.sum_le_sum fun S _ ↦ ?_
        by_cases hcard : #S ≤ d
        · gcongr
        · have h0 : fourierCoeff p S = 0 :=
            fourierCoeff_eq_zero_of_mem_lowDegree hp (Nat.lt_of_not_le hcard)
          simp [h0]

/-- `variance p ≤ totalInfluence p`. -/
theorem variance_le_totalInfluence (p : (ι → Bool) → ℝ) :
    variance p ≤ totalInfluence p :=
  expect_sub_expect_sq_le_totalInfluence p

/-- `polyWeight q` equals the sum of squared Fourier coefficients. -/
theorem polyWeight_eq_sum_fourierCoeff_sq (q : (ι → Bool) → ℝ) :
    polyWeight q = ∑ S : Finset ι, fourierCoeff q S ^ 2 := rfl

/-- `polyWeight` of a constant function `c` equals `c ^ 2`. -/
theorem polyWeight_const (c : ℝ) : polyWeight (fun _ : ι → Bool ↦ c) = c ^ 2 := by
  rw [polyWeight_eq_sum_fourierCoeff_sq, Finset.sum_eq_single ∅]
  · simp
  · intro S _ hS; simp [fourierCoeff_const, hS]
  · intro h; exact absurd (Finset.mem_univ ∅) h

/-- A polynomial with integer Fourier coefficients has integer `polyWeight`. -/
theorem HasIntCoeffs.exists_int_polyWeight {q : (ι → Bool) → ℝ} (hq : HasIntCoeffs q) :
    ∃ z : ℤ, polyWeight q = z := by
  classical
  choose zc hzc using hq
  refine ⟨∑ S : Finset ι, (zc S) ^ 2, ?_⟩
  rw [polyWeight_eq_sum_fourierCoeff_sq]
  push_cast
  exact Finset.sum_congr rfl fun S _ ↦ by rw [hzc S]

/-- `polyWeight q` equals `𝔼 x, q x ^ 2` (Parseval's identity). -/
theorem polyWeight_eq_expect_sq (q : (ι → Bool) → ℝ) :
    polyWeight q = 𝔼 x, q x ^ 2 := by
  unfold polyWeight
  exact (expect_sq_eq_sum_fourierCoeff_sq q).symm

/-- `polyWeight` is nonnegative. -/
theorem polyWeight_nonneg (q : (ι → Bool) → ℝ) : 0 ≤ polyWeight q := by
  unfold polyWeight
  exact sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Monotonicity of `IsRegular` in `τ`. -/
theorem IsRegular.mono {τ₁ τ₂ : ℝ} {p : (ι → Bool) → ℝ}
    (h : IsRegular τ₁ p) (hle : τ₁ ≤ τ₂) : IsRegular τ₂ p := fun i ↦
  (h i).trans (mul_le_mul_of_nonneg_right hle (totalInfluence_nonneg p))

/-- Positive rescaling preserves `IsRegular`. -/
theorem isRegular_const_mul {τ c : ℝ} (hc : c ≠ 0) {p : (ι → Bool) → ℝ} :
    IsRegular τ (fun x ↦ c * p x) ↔ IsRegular τ p := by
  have hinf : ∀ i, influence i (fun x ↦ c * p x) = c ^ 2 * influence i p := by
    intro i
    simp only [influence_eq_sum_fourierCoeff_sq, fourierCoeff_const_mul, mul_pow, mul_sum]
  have htot : totalInfluence (fun x ↦ c * p x) = c ^ 2 * totalInfluence p := by
    simp only [totalInfluence, hinf, mul_sum]
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  constructor <;> intro h i
  · have hi := h i
    rw [hinf, htot, mul_left_comm] at hi
    exact le_of_mul_le_mul_left hi hc2
  · rw [hinf, htot, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h i) hc2.le

/-- Any constant polynomial is `τ`-regular for every `τ`. -/
theorem isRegular_const (τ c : ℝ) : IsRegular τ (fun _ : ι → Bool ↦ c) := by
  intro i
  have h0 : ∀ j : ι, influence j (fun _ : ι → Bool ↦ c) = 0 := by
    intro j
    rw [influence_eq_sum_fourierCoeff_sq]
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hne : S ≠ ∅ := Finset.ne_empty_of_mem (Finset.mem_filter.1 hS).2
    have hc : fourierCoeff (fun _ : ι → Bool ↦ c) S = 0 := by
      simp [fourierCoeff_const, hne]
    simp [hc]
  simp [totalInfluence, h0]

/-- Section 1.2 remark: `ε`-regularity in `ℓ_2` implies `ε`-regularity in `ℓ_∞`. -/
theorem IsL2Regular.isRegular {ε : ℝ} {p : (ι → Bool) → ℝ} (h : IsL2Regular ε p) :
    IsRegular ε p := by
  unfold IsL2Regular at h
  intro i
  have hle : influence i p ≤ √(∑ j : ι, influence j p ^ 2) := by
    rw [← Real.sqrt_sq (influence_nonneg i p)]
    exact Real.sqrt_le_sqrt
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (influence j p)) (Finset.mem_univ i))
  exact hle.trans h

/-- Section 1.2 remark: `ε`-regularity in `ℓ_∞` implies `√ε`-regularity in `ℓ_2` (for `ε ≥ 0`). -/
theorem IsRegular.isL2Regular {ε : ℝ} (hε : 0 ≤ ε) {p : (ι → Bool) → ℝ} (h : IsRegular ε p) :
    IsL2Regular (√ε) p := by
  unfold IsL2Regular
  have htot := totalInfluence_nonneg p
  have hsum : ∑ i : ι, influence i p ^ 2 ≤ ε * totalInfluence p ^ 2 := by
    calc ∑ i : ι, influence i p ^ 2
        = ∑ i : ι, influence i p * influence i p := by
          refine Finset.sum_congr rfl fun i _ ↦ sq _
      _ ≤ ∑ i : ι, (ε * totalInfluence p) * influence i p := by
          refine Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (h i) (influence_nonneg i p)
      _ = (ε * totalInfluence p) * ∑ i : ι, influence i p := (Finset.mul_sum _ _ _).symm
      _ = ε * totalInfluence p ^ 2 := by rw [← totalInfluence]; ring
  calc √(∑ i : ι, influence i p ^ 2)
      ≤ √(ε * totalInfluence p ^ 2) := Real.sqrt_le_sqrt hsum
    _ = √ε * totalInfluence p := by
        rw [Real.sqrt_mul hε, Real.sqrt_sq htot]

omit [Fintype ι] [DecidableEq ι] in
/-- Strict PTF representation implies `RepresentsPTF`. -/
theorem StrictlyRepresentsPTF.representsPTF {p : (ι → Bool) → ℝ} {f : (ι → Bool) → Bool}
    (h : StrictlyRepresentsPTF p f) : RepresentsPTF p f := by
  intro x
  have hx := h x
  rw [signRound_apply]
  cases hf : f x
  · rw [hf, signVal_false, one_mul] at hx
    simp [not_lt.2 hx.le]
  · rw [hf, signVal_true, neg_one_mul, neg_pos] at hx
    simp [hx]

/-- Every `IsPTF d f` admits a strictly representing polynomial of degree `≤ d`. -/
theorem isPTF_iff_exists_strict {d : ℕ} {f : (ι → Bool) → Bool} :
    IsPTF d f ↔ ∃ p : (ι → Bool) → ℝ, p ∈ lowDegree ℝ ι d ∧ StrictlyRepresentsPTF p f := by
  rw [isPTF_iff]
  constructor
  · rintro ⟨p, hdeg, hpos⟩
    exact ⟨p, mem_lowDegree_iff_fourierCoeff_eq_zero.2 hdeg, hpos⟩
  · rintro ⟨p, hdeg, hpos⟩
    exact ⟨p, mem_lowDegree_iff_fourierCoeff_eq_zero.1 hdeg, hpos⟩

/-- Every real polynomial `p` of degree `≤ d` can be shifted by a tiny positive constant so that
it strictly represents `signRound p`, proving `IsPTF d (signRound p)`. -/
theorem isPTF_signRound {d : ℕ} {p : (ι → Bool) → ℝ} (hp : p ∈ lowDegree ℝ ι d) :
    IsPTF d (signRound p) := by
  classical
  rw [isPTF_iff_exists_strict]
  by_cases hneg : ∃ x : ι → Bool, p x < 0
  · let S : Finset (ι → Bool) := Finset.univ.filter fun x ↦ p x < 0
    have hS : S.Nonempty := by
      obtain ⟨x, hx⟩ := hneg
      exact ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ x, hx⟩⟩
    let m : ℝ := (S.image fun x ↦ -p x).min' (hS.image _)
    have hm : 0 < m := by
      obtain ⟨x, hx, hmx⟩ :=
        Finset.mem_image.1 (Finset.min'_mem (S.image fun x ↦ -p x) (hS.image _))
      have hxlt : p x < 0 := (Finset.mem_filter.1 hx).2
      linarith
    refine ⟨fun x ↦ p x + m / 2, Submodule.add_mem _ hp (const_mem_lowDegree d (m / 2)),
      fun x ↦ ?_⟩
    rw [signRound_apply]
    by_cases hx : p x < 0
    · have hle : m ≤ -p x :=
        Finset.min'_le _ _ (Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ x, hx⟩,
          rfl⟩)
      simp only [decide_eq_true hx, signVal_true, neg_one_mul, neg_pos]
      linarith
    · simp only [decide_eq_false hx, signVal_false, one_mul]
      linarith [not_lt.1 hx]
  · push Not at hneg
    refine ⟨fun x ↦ p x + 1, Submodule.add_mem _ hp (const_mem_lowDegree d 1), fun x ↦ ?_⟩
    rw [signRound_apply]
    have hx : ¬ p x < 0 := not_lt.2 (hneg x)
    simp only [decide_eq_false hx, signVal_false, one_mul]
    linarith [hneg x]

/-- Any `IsPTF d f` has a degree-`d` polynomial representation with `variance p = 1` whenever
`f` is non-constant, or a constant polynomial when `f` is constant. -/
theorem exists_unit_variance_of_strict {d : ℕ} {p : (ι → Bool) → ℝ} {f : (ι → Bool) → Bool}
    (hp : p ∈ lowDegree ℝ ι d) (hrep : StrictlyRepresentsPTF p f) (hvar : 0 < variance p) :
    ∃ q : (ι → Bool) → ℝ, q ∈ lowDegree ℝ ι d ∧ variance q = 1 ∧ StrictlyRepresentsPTF q f := by
  let s : ℝ := √(variance p)
  have hs : 0 < s := Real.sqrt_pos.2 hvar
  refine ⟨fun x ↦ s⁻¹ * p x, Submodule.smul_mem _ s⁻¹ hp, ?_, fun x ↦ ?_⟩
  · rw [variance_const_mul, inv_pow, Real.sq_sqrt hvar.le, inv_mul_cancel₀ hvar.ne']
  · have := hrep x
    rw [show signVal (f x) * (s⁻¹ * p x) = s⁻¹ * (signVal (f x) * p x) by ring]
    exact mul_pos (inv_pos.2 hs) this

/-! ### Restriction API -/

/-- Pointwise evaluation of `restrictPoly`. -/
theorem restrictPoly_apply (p : (ι → Bool) → ℝ) (H : Finset ι) (ρ x : ι → Bool) :
    restrictPoly p H ρ x = p (Hᶜ.piecewise x ρ) := rfl

/-- Restricting on the empty set leaves a polynomial unchanged. -/
theorem restrictPoly_empty (p : (ι → Bool) → ℝ) (ρ : ι → Bool) :
    restrictPoly p ∅ ρ = p := by
  funext x
  rw [restrictPoly_apply]
  congr 1
  funext j
  simp [Finset.piecewise]

/-- Pointwise evaluation of `restrictBool`. -/
theorem restrictBool_apply (f : (ι → Bool) → Bool) (H : Finset ι) (ρ x : ι → Bool) :
    restrictBool f H ρ x = f (Hᶜ.piecewise x ρ) := rfl

/-- Restricting a Boolean function on the empty set leaves it unchanged. -/
theorem restrictBool_empty (f : (ι → Bool) → Bool) (ρ : ι → Bool) :
    restrictBool f ∅ ρ = f := by
  funext x
  rw [restrictBool_apply]
  congr 1
  funext j
  simp [Finset.piecewise]

/-- `restrictPoly` preserves `lowDegree`. -/
theorem restrictPoly_mem_lowDegree {d : ℕ} {p : (ι → Bool) → ℝ} (hp : p ∈ lowDegree ℝ ι d)
    (H : Finset ι) (ρ : ι → Bool) :
    restrictPoly p H ρ ∈ lowDegree ℝ ι d := by
  rw [mem_lowDegree_iff_fourierCoeff_eq_zero] at hp ⊢
  intro S hS
  unfold restrictPoly
  rw [fourierCoeff_piecewise]
  refine Finset.sum_eq_zero fun U hU ↦ ?_
  have hUS : S ⊆ U := by
    rw [← (Finset.mem_filter.1 hU).2]
    exact Finset.inter_subset_left
  have hUd : d < #U := lt_of_lt_of_le hS (Finset.card_le_card hUS)
  rw [hp U hUd, zero_mul]

/-- Restriction commutes with `signRound`. -/
theorem signRound_restrictPoly (p : (ι → Bool) → ℝ) (H : Finset ι) (ρ : ι → Bool) :
    signRound (restrictPoly p H ρ) = restrictBool (signRound p) H ρ := by
  funext x
  simp only [signRound_apply, restrictPoly, restrictBool]
  exact decide_eq_decide.2 Iff.rfl

/-- Restriction preserves `StrictlyRepresentsPTF`. -/
theorem StrictlyRepresentsPTF.restrict {p : (ι → Bool) → ℝ} {f : (ι → Bool) → Bool}
    (h : StrictlyRepresentsPTF p f) (H : Finset ι) (ρ : ι → Bool) :
    StrictlyRepresentsPTF (restrictPoly p H ρ) (restrictBool f H ρ) := fun x ↦
  h (Hᶜ.piecewise x ρ)

/-- A variable fixed by `H` has zero influence in `restrictPoly p H ρ`. -/
theorem influence_restrictPoly_of_mem {p : (ι → Bool) → ℝ} {H : Finset ι} {i : ι} (hi : i ∈ H)
    (ρ : ι → Bool) : influence i (restrictPoly p H ρ) = 0 := by
  rw [influence_eq_sum_fourierCoeff_sq]
  refine Finset.sum_eq_zero fun S hS ↦ ?_
  have hiS : i ∈ S := (Finset.mem_filter.1 hS).2
  unfold restrictPoly
  rw [fourierCoeff_piecewise]
  have hempty : ∀ U ∈ (Finset.univ.filter fun U : Finset ι ↦ U ∩ Hᶜ = S),
      fourierCoeff p U * chi ℝ (U \ Hᶜ) ρ = 0 := by
    intro U hU
    have hEq : U ∩ Hᶜ = S := (Finset.mem_filter.1 hU).2
    have : i ∈ U ∩ Hᶜ := hEq.symm ▸ hiS
    exact absurd hi (Finset.mem_compl.1 (Finset.mem_inter.1 this).2)
  rw [Finset.sum_eq_zero hempty, zero_pow two_ne_zero]

/-- The Fourier coefficients of `restrictPoly p H ρ` vanish unless `S ⊆ Hᶜ`. -/
theorem fourierCoeff_restrictPoly_of_not_subset {p : (ι → Bool) → ℝ} {H S : Finset ι}
    (hS : ¬ S ⊆ Hᶜ) (ρ : ι → Bool) : fourierCoeff (restrictPoly p H ρ) S = 0 := by
  unfold restrictPoly
  rw [fourierCoeff_piecewise]
  refine Finset.sum_eq_zero fun U hU ↦ ?_
  have hEq : U ∩ Hᶜ = S := (Finset.mem_filter.1 hU).2
  exact absurd (hEq ▸ Finset.inter_subset_right) hS

/-- A coordinate ordering sorting coordinates in non-increasing order of influence. -/
theorem exists_antitone_influence_equiv (p : (ι → Bool) → ℝ) :
    ∃ e : Fin (Fintype.card ι) ≃ ι, Antitone (fun i ↦ influence (e i) p) := by
  classical
  let e0 : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let g : Fin (Fintype.card ι) → ℝᵒᵈ := fun i ↦ OrderDual.toDual (influence (e0 i) p)
  let σ : Equiv.Perm (Fin (Fintype.card ι)) := Tuple.sort g
  refine ⟨σ.trans e0, fun i j hij ↦ ?_⟩
  exact Tuple.monotone_sort g hij

/-! ### Decision tree path probabilities and no-duplicate paths -/

/-- A decision tree has no repeated variable along any root-to-leaf path, given an already-queried
set `S`. -/
@[expose] def NoDupPathFrom {β : Type*} (S : Finset ι) : DecisionTree ι β → Prop
  | .leaf _ => True
  | .node i t₀ t₁ => i ∉ S ∧ NoDupPathFrom (insert i S) t₀ ∧ NoDupPathFrom (insert i S) t₁

/-- A decision tree has no repeated variable along any root-to-leaf path from the root. -/
@[expose] def NoDupPath {β : Type*} (t : DecisionTree ι β) : Prop :=
  NoDupPathFrom ∅ t

/-- Probability that a uniform random root-to-leaf walk in `t` reaches a leaf satisfying `P`. -/
@[expose] noncomputable def leafProb {β : Type*} (P : β → Prop) : DecisionTree ι β → ℝ
  | .leaf b => by classical exact if P b then 1 else 0
  | .node _ t₀ t₁ => (leafProb P t₀ + leafProb P t₁) / 2

omit [Fintype ι] [DecidableEq ι] in
/-- Leaf evaluation of `leafProb` when `P b` holds. -/
theorem leafProb_leaf_of_pos {β : Type*} {P : β → Prop} {b : β} (h : P b) :
    leafProb P (.leaf b : DecisionTree ι β) = 1 := by
  classical
  unfold leafProb
  simp [h]

omit [Fintype ι] [DecidableEq ι] in
/-- Leaf evaluation of `leafProb` when `¬ P b`. -/
theorem leafProb_leaf_of_neg {β : Type*} {P : β → Prop} {b : β} (h : ¬ P b) :
    leafProb P (.leaf b : DecisionTree ι β) = 0 := by
  classical
  unfold leafProb
  simp [h]

omit [Fintype ι] [DecidableEq ι] in
/-- Internal-node recursion for `leafProb`. -/
theorem leafProb_node {β : Type*} (P : β → Prop) (i : ι) (t₀ t₁ : DecisionTree ι β) :
    leafProb P (.node i t₀ t₁) = (leafProb P t₀ + leafProb P t₁) / 2 := rfl

omit [Fintype ι] [DecidableEq ι] in
/-- `leafProb` is nonnegative. -/
theorem leafProb_nonneg {β : Type*} (P : β → Prop) (t : DecisionTree ι β) :
    0 ≤ leafProb P t := by
  induction t with
  | leaf b =>
    classical
    unfold leafProb
    split_ifs <;> norm_num
  | node _ _ _ ih₀ ih₁ =>
    unfold leafProb
    linarith

omit [Fintype ι] [DecidableEq ι] in
/-- `leafProb` is at most `1`. -/
theorem leafProb_le_one {β : Type*} (P : β → Prop) (t : DecisionTree ι β) :
    leafProb P t ≤ 1 := by
  induction t with
  | leaf b =>
    classical
    unfold leafProb
    split_ifs <;> norm_num
  | node _ _ _ ih₀ ih₁ =>
    unfold leafProb
    linarith

omit [Fintype ι] [DecidableEq ι] in
/-- Complement rule for `leafProb`. -/
theorem leafProb_add_leafProb_not {β : Type*} (P : β → Prop) (t : DecisionTree ι β) :
    leafProb P t + leafProb (fun b ↦ ¬ P b) t = 1 := by
  induction t with
  | leaf b =>
    classical
    unfold leafProb
    split_ifs <;> norm_num
  | node _ _ _ ih₀ ih₁ =>
    unfold leafProb
    linarith

omit [Fintype ι] [DecidableEq ι] in
/-- Monotonicity of `leafProb` in the leaf predicate. -/
theorem leafProb_mono {β : Type*} {P Q : β → Prop} (h : ∀ b, P b → Q b)
    (t : DecisionTree ι β) : leafProb P t ≤ leafProb Q t := by
  induction t with
  | leaf b =>
    classical
    unfold leafProb
    by_cases hb : P b
    · simp [hb, h b hb]
    · simp only [hb, ↓reduceIte]
      split_ifs <;> norm_num
  | node _ _ _ ih₀ ih₁ =>
    unfold leafProb
    linarith

/-- For a decision tree with no duplicate queries along any root-to-leaf path, the uniform
root-to-leaf walk probability `leafProb P t` equals the uniform cube expectation of `P (t.eval x)`.
-/
theorem leafProb_eq_expect_of_noDupPathFrom {β : Type*} (P : β → Prop)
    [DecidablePred P] (S : Finset ι) (ρ : ι → Bool) (t : DecisionTree ι β)
    (hnd : NoDupPathFrom S t) :
    leafProb P t = 𝔼 x : ι → Bool, (if P (t.eval (Sᶜ.piecewise x ρ)) then (1 : ℝ) else 0) := by
  induction t generalizing S ρ with
  | leaf b =>
    by_cases hb : P b <;> simp [leafProb, hb]
  | node i t₀ t₁ ih₀ ih₁ =>
    obtain ⟨hi, hnd₀, hnd₁⟩ := hnd
    have hiSc : i ∈ Sᶜ := Finset.mem_compl.2 hi
    simp only [leafProb]
    have hsplit : 𝔼 x : ι → Bool,
        (if P ((DecisionTree.node i t₀ t₁).eval (Sᶜ.piecewise x ρ)) then (1 : ℝ) else 0) =
      ((𝔼 x : ι → Bool,
          if P (t₀.eval ((insert i S)ᶜ.piecewise x (Function.update ρ i false))) then (1 : ℝ)
          else 0) +
        (𝔼 x : ι → Bool,
          if P (t₁.eval ((insert i S)ᶜ.piecewise x (Function.update ρ i true))) then (1 : ℝ)
          else 0)) / 2 := by
      have hupd := Fintype.expect_expect_update (α := Bool) (ι := ι)
        (fun x ↦ if P ((DecisionTree.node i t₀ t₁).eval (Sᶜ.piecewise x ρ)) then (1 : ℝ) else 0) i
      rw [← hupd]
      simp_rw [Fintype.expect_bool]
      rw [← expect_div, expect_add_distrib]
      congr 1
      congr 1
      · refine expect_congr rfl fun x _ ↦ ?_
        have hpw : Sᶜ.piecewise (Function.update x i false) ρ =
            (insert i S)ᶜ.piecewise x (Function.update ρ i false) := by
          funext j
          by_cases hji : j = i
          · subst hji
            simp [Finset.piecewise, hiSc]
          · by_cases hjS : j ∈ S <;> simp [Finset.piecewise, hjS, hji]
        have hval : (Sᶜ.piecewise (Function.update x i false) ρ) i = false := by
          simp [Finset.piecewise, hiSc]
        have heval : (DecisionTree.node i t₀ t₁).eval (Sᶜ.piecewise (Function.update x i false) ρ) =
            t₀.eval ((insert i S)ᶜ.piecewise x (Function.update ρ i false)) := by
          rw [DecisionTree.eval_node, hval, Bool.cond_false, hpw]
        simp only [heval]
      · refine expect_congr rfl fun x _ ↦ ?_
        have hpw : Sᶜ.piecewise (Function.update x i true) ρ =
            (insert i S)ᶜ.piecewise x (Function.update ρ i true) := by
          funext j
          by_cases hji : j = i
          · subst hji
            simp [Finset.piecewise, hiSc]
          · by_cases hjS : j ∈ S <;> simp [Finset.piecewise, hjS, hji]
        have hval : (Sᶜ.piecewise (Function.update x i true) ρ) i = true := by
          simp [Finset.piecewise, hiSc]
        have heval : (DecisionTree.node i t₀ t₁).eval (Sᶜ.piecewise (Function.update x i true) ρ) =
            t₁.eval ((insert i S)ᶜ.piecewise x (Function.update ρ i true)) := by
          rw [DecisionTree.eval_node, hval, Bool.cond_true, hpw]
        simp only [heval]
    rw [hsplit, ← ih₀ (insert i S) (Function.update ρ i false) hnd₀,
      ← ih₁ (insert i S) (Function.update ρ i true) hnd₁]

/-- For a decision tree without repeated path queries, `leafProb P t` equals the uniform cube
density of inputs reaching a leaf satisfying `P`. -/
theorem leafProb_eq_dens_of_noDupPath {β : Type*} (P : β → Prop) [DecidablePred P]
    {t : DecisionTree ι β} (hnd : NoDupPath t) :
    leafProb P t = (dens ({x : ι → Bool | P (t.eval x)} : Finset (ι → Bool)) : ℝ) := by
  have h := leafProb_eq_expect_of_noDupPathFrom P ∅ (fun _ ↦ false) t hnd
  have hpw : ∀ x : ι → Bool, (∅ : Finset ι)ᶜ.piecewise x (fun _ ↦ false) = x := by
    intro x; funext j; simp [Finset.piecewise]
  simp only [hpw] at h
  rw [h, Fintype.expect_boole]

/-- Explicit value `constC0 = 120`. -/
theorem constC0_eq : constC0 = 120 := rfl

/-- Explicit relation `constC = constC0 ^ 2`. -/
theorem constC_eq_sq : constC = constC0 ^ 2 := rfl

/-- Explicit value `constC = 14400`. -/
theorem constC_eq : constC = 14400 := by
  unfold constC constC0; norm_num

/-- Constant `C₀ > 1`. -/
theorem one_lt_constC0 : 1 < constC0 := by
  unfold constC0; norm_num

/-- Constant `C > 1`. -/
theorem one_lt_constC : 1 < constC := by
  unfold constC constC0; norm_num

/-- `constC0 < constC`. -/
theorem constC0_lt_constC : constC0 < constC := by
  unfold constC constC0; norm_num

/-- If `(j : ℕ∞) < criticalIndex e τ p` and `j < n`, then the `j`-th coordinate exceeds `τ` times
the tail influence from `j` onward. -/
theorem lt_criticalIndex_imp {n : ℕ} (e : Fin n ≃ ι) {τ : ℝ} {p : (ι → Bool) → ℝ}
    {j : ℕ} (hj : j < n) (hlt : (j : ℕ∞) < criticalIndex e τ p) :
    τ * (∑ k : Fin n with (⟨j, hj⟩ : Fin n) ≤ k, influence (e k) p) < influence (e ⟨j, hj⟩) p := by
  classical
  unfold criticalIndex at hlt
  by_cases h : ∃ i : Fin n,
      influence (e i) p ≤ τ * ∑ k : Fin n with i ≤ k, influence (e k) p
  · simp only [h, ↓reduceDIte] at hlt
    have hne : (Finset.univ.filter fun i : Fin n ↦
        influence (e i) p ≤ τ * ∑ k : Fin n with i ≤ k, influence (e k) p).Nonempty :=
      let ⟨i, hi⟩ := h; ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
    have hlt' : j < ((Finset.univ.filter fun i : Fin n ↦
        influence (e i) p ≤ τ * ∑ k : Fin n with i ≤ k, influence (e k) p).min' hne).val := by
      exact_mod_cast hlt
    by_contra hle
    push Not at hle
    have hmem : (⟨j, hj⟩ : Fin n) ∈ Finset.univ.filter fun i : Fin n ↦
        influence (e i) p ≤ τ * ∑ k : Fin n with i ≤ k, influence (e k) p :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hle⟩
    exact (not_le_of_gt hlt') (Finset.min'_le _ _ hmem)
  · push Not at h
    exact h ⟨j, hj⟩

/-- If `criticalIndex e τ p = (k : ℕ∞)`, then `k < n` and the `k`-th coordinate satisfies the
regularity tail inequality. -/
theorem criticalIndex_eq_coe_imp {n : ℕ} (e : Fin n ≃ ι) {τ : ℝ} {p : (ι → Bool) → ℝ}
    {k : ℕ} (heq : criticalIndex e τ p = (k : ℕ∞)) :
    ∃ hk : k < n,
      influence (e ⟨k, hk⟩) p ≤ τ * ∑ j : Fin n with (⟨k, hk⟩ : Fin n) ≤ j, influence (e j) p := by
  classical
  unfold criticalIndex at heq
  split_ifs at heq with h
  · have hne : (Finset.univ.filter fun i : Fin n ↦
        influence (e i) p ≤ τ * ∑ j : Fin n with i ≤ j, influence (e j) p).Nonempty :=
      let ⟨i, hi⟩ := h; ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
    set m : Fin n := (Finset.univ.filter fun i : Fin n ↦
      influence (e i) p ≤ τ * ∑ j : Fin n with i ≤ j, influence (e j) p).min' hne
    have hm_val : m.val = k := by exact_mod_cast heq
    have hm_cond := (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2
    refine ⟨hm_val ▸ m.isLt, ?_⟩
    have hm_eq : (⟨k, hm_val ▸ m.isLt⟩ : Fin n) = m := Fin.ext hm_val.symm
    rwa [hm_eq]
  · simp at heq

/-- If the first coordinate satisfies the `τ`-regularity condition, then `criticalIndex e τ p = 0`.
-/
theorem criticalIndex_eq_zero_of_le {n : ℕ} (hn : 0 < n) (e : Fin n ≃ ι) {τ : ℝ}
    {p : (ι → Bool) → ℝ}
    (h0 : influence (e ⟨0, hn⟩) p ≤
      τ * ∑ j : Fin n with (⟨0, hn⟩ : Fin n) ≤ j, influence (e j) p) :
    criticalIndex e τ p = 0 := by
  classical
  unfold criticalIndex
  have hmem : ∃ i : Fin n,
      influence (e i) p ≤ τ * ∑ j : Fin n with i ≤ j, influence (e j) p :=
    ⟨⟨0, hn⟩, h0⟩
  simp only [hmem, ↓reduceDIte]
  have hmin : (Finset.univ.filter fun i : Fin n ↦
      influence (e i) p ≤ τ * ∑ j : Fin n with i ≤ j, influence (e j) p).min'
      ⟨⟨0, hn⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩⟩ = ⟨0, hn⟩ :=
    le_antisymm
      (Finset.min'_le _ (⟨0, hn⟩ : Fin n) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩))
      (Nat.zero_le _)
  exact congrArg (fun k : Fin n ↦ ((k.val : ℕ) : ℕ∞)) hmin

end BasicAPI

end Papers.toc_v010a002
