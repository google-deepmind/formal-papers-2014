module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Fakhri, B. Mojaveri, "Generalized
   Coherent States for the Spherical Harmonics $Y_{m}^{m}(\theta,\phi)$", arXiv:1404.5110v1,
   https://arxiv.org/abs/1404.5110, DOI: https://doi.org/10.1142/S0217751X10048226. Original
   paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Orthogonality
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Core Definitions for Associated Legendre Generating Functions and Spherical Coherent States

Shared definitions and foundational evaluation lemmas for `arXiv:1404.5110v1`, covering the
Rodrigues normalization coefficients $a_l^{(m)}$ (both the unified Condon–Shortley coefficient
and the literal piecewise coefficient printed in Equation (2)), the even, odd, and fixed-order
generating functions $G_k^{\mathrm{even}}$, $G_k^{\mathrm{odd}}$, and $G_m$, the spherical
harmonic ket wavefunctions $|l, m\rangle = Y_l^m(\theta, \phi)$ and their $L^2$ realization on the
solid-angle measure $\sin\theta\,d\theta\,d\phi$, the closed infinite-dimensional sector Hilbert
spaces $\mathcal{H}_k$, the generalized coherent states $|z\rangle_k$ and their explicit compact
wavefunctions, and the radial weight $K(r) = \frac{\sinh r}{2\pi r} e^{-r}$ with induced measure
$d\mu(|z|)$ on $\mathbb{C}$.

## Main declarations

* `Papers.«arxiv-1404.5110».rodriguesNormCoeff`,
  `Papers.«arxiv-1404.5110».printedRodriguesNormCoeff`,
  `Papers.«arxiv-1404.5110».printedAssocLegendre`.
* `Papers.«arxiv-1404.5110».evenGenTerm`, `Papers.«arxiv-1404.5110».evenGenFun`,
  `Papers.«arxiv-1404.5110».oddGenTerm`, `Papers.«arxiv-1404.5110».oddGenFun`,
  `Papers.«arxiv-1404.5110».fixedOrderGenTerm`, `Papers.«arxiv-1404.5110».fixedOrderGenFun`.
* `Papers.«arxiv-1404.5110».sphericalKetWavefun`, `Papers.«arxiv-1404.5110».solidAngleMeasure`,
  `Papers.«arxiv-1404.5110».sphericalKetLp`, `Papers.«arxiv-1404.5110».coherentSubspace`,
  `Papers.«arxiv-1404.5110».sectorBasis`.
* `Papers.«arxiv-1404.5110».coherentSeriesCoeff`, `Papers.«arxiv-1404.5110».coherentStateKet`,
  `Papers.«arxiv-1404.5110».coherentStateWavefun`,
  `Papers.«arxiv-1404.5110».coherentStateCompactWavefun`,
  `Papers.«arxiv-1404.5110».normCoeffZero`, `Papers.«arxiv-1404.5110».coherentStateZero`,
  `Papers.«arxiv-1404.5110».coherentStateZeroWavefun`, `Papers.«arxiv-1404.5110».weightKernel`,
  `Papers.«arxiv-1404.5110».radialComplexMeasure`, `Papers.«arxiv-1404.5110».coherentMeasure`.

## Source correspondence

* `main.tex` (`arXiv:1404.5110v1`):
  - Section 2, Eqs. (1)–(2) (lines 86–98): `rodriguesNormCoeff`, `printedRodriguesNormCoeff`,
    `printedAssocLegendre`.
  - Section 2, Eqs. (4)–(6) (lines 120–168): `evenGenTerm`, `evenGenFun`, `oddGenTerm`,
    `oddGenFun`, `fixedOrderGenTerm`, `fixedOrderGenFun`.
  - Section 3, Eqs. (7)–(11) (lines 178–234): `sphericalKetWavefun`, `solidAngleMeasure`,
    `sphericalKetLp`, `coherentSubspace`, `sectorBasis`, `coherentSeriesCoeff`,
    `coherentStateKet`, `coherentStateWavefun`, `coherentStateCompactWavefun`, `normCoeffZero`,
    `coherentStateZero`, `coherentStateZeroWavefun`, `weightKernel`, `radialComplexMeasure`,
    `coherentMeasure`.

## Formalization notes

In `arXiv:1404.5110v1`, Section 2, Equation (2) (line 96), the printed normalization branch
$a_l^{(m)} = \frac{(-1)^{l - m}}{2^l l!}$ for $-l \le m \le 0$ omits the factorial ratio and phase
needed for the $(d/dx)^{l - m}$ Rodrigues representation of Equation (1) to satisfy Equation (3),
Equation (8), and Equation (9) when $m < 0$. The unified coefficient
`rodriguesNormCoeff` ($a_l^{(m)} = \frac{(-1)^l}{2^l l!} \frac{(l + m)!}{(l - m)!}$ for all
$-l \le m \le l$) agrees with Equation (2) for $0 \le m \le l$ and repairs $-l \le m < 0$; the
literal printed branch is preserved as `printedRodriguesNormCoeff` / `printedAssocLegendre` for
the counterexample in `RodriguesAndErrata.lean` and `README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Real Topology

namespace Papers.arxiv_1404_5110

/-! ## Section 2: Rodrigues Coefficients and Generating Functions -/

/-- Unified Condon–Shortley Rodrigues normalization coefficient
$a_l^{(m)} = \frac{(-1)^l}{2^l l!} \frac{(l + m)!}{(l - m)!}$ for $|m| \le l$, and $0$ for
$|m| > l$. -/
def rodriguesNormCoeff (l : ℕ) (m : ℤ) : ℝ :=
  if |m| ≤ (l : ℤ) then
    (-1 : ℝ) ^ l / ((2 : ℝ) ^ l * (l.factorial : ℝ)) *
      (((l + m).toNat.factorial : ℝ) / ((l - m).toNat.factorial : ℝ))
  else 0

lemma rodriguesNormCoeff_def (l : ℕ) (m : ℤ) :
    rodriguesNormCoeff l m =
      if |m| ≤ (l : ℤ) then
        (-1 : ℝ) ^ l / ((2 : ℝ) ^ l * (l.factorial : ℝ)) *
          (((l + m).toNat.factorial : ℝ) / ((l - m).toNat.factorial : ℝ))
      else 0 := by rfl

/-- Explicit formula for `rodriguesNormCoeff l m` when `|m| ≤ l`. -/
theorem rodriguesNormCoeff_of_abs_le {l : ℕ} {m : ℤ} (hm : |m| ≤ (l : ℤ)) :
    rodriguesNormCoeff l m =
      (-1 : ℝ) ^ l / ((2 : ℝ) ^ l * (l.factorial : ℝ)) *
        (((l + m).toNat.factorial : ℝ) / ((l - m).toNat.factorial : ℝ)) := by
  simp [rodriguesNormCoeff_def, hm]

@[simp, grind =]
theorem rodriguesNormCoeff_eq_zero_of_lt {l : ℕ} {m : ℤ} (hm : m < -(l : ℤ)) :
    rodriguesNormCoeff l m = 0 := by
  simp [rodriguesNormCoeff_def, show ¬|m| ≤ (l : ℤ) by rw [abs_le]; omega]

@[simp, grind =]
theorem rodriguesNormCoeff_eq_zero_of_gt {l : ℕ} {m : ℤ} (hm : (l : ℤ) < m) :
    rodriguesNormCoeff l m = 0 := by
  simp [rodriguesNormCoeff_def, show ¬|m| ≤ (l : ℤ) by rw [abs_le]; omega]

@[simp, grind =]
theorem rodriguesNormCoeff_zero_right (l : ℕ) :
    rodriguesNormCoeff l 0 = (-1 : ℝ) ^ l / ((2 : ℝ) ^ l * (l.factorial : ℝ)) := by
  rw [rodriguesNormCoeff_of_abs_le (by simp)]
  have hfac : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  simp [div_self hfac]

/-- Nonvanishing of `rodriguesNormCoeff l m` for `|m| ≤ l`. -/
theorem rodriguesNormCoeff_ne_zero {l : ℕ} {m : ℤ} (hm : |m| ≤ (l : ℤ)) :
    rodriguesNormCoeff l m ≠ 0 := by
  rw [rodriguesNormCoeff_of_abs_le hm]
  refine mul_ne_zero (div_ne_zero (pow_ne_zero l (by norm_num))
    (mul_ne_zero (pow_ne_zero l (by norm_num))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l))))
    (div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))

/-- Literal piecewise normalization coefficient printed in Section 2, Equation (2) of
`arXiv:1404.5110v1`, equal to $\frac{(-1)^l}{2^l l!}\frac{(l+m)!}{(l-m)!}$ for $0 \le m \le l$
and $\frac{(-1)^{l-m}}{2^l l!}$ for $-l \le m \le 0$. -/
def printedRodriguesNormCoeff (l : ℕ) (m : ℤ) : ℝ :=
  if 0 ≤ m ∧ m ≤ (l : ℤ) then
    (-1 : ℝ) ^ l / ((2 : ℝ) ^ l * (l.factorial : ℝ)) *
      (((l + m).toNat.factorial : ℝ) / ((l - m).toNat.factorial : ℝ))
  else if -(l : ℤ) ≤ m ∧ m ≤ 0 then
    (-1 : ℝ) ^ (l - m).toNat / ((2 : ℝ) ^ l * (l.factorial : ℝ))
  else 0

lemma printedRodriguesNormCoeff_def (l : ℕ) (m : ℤ) :
    printedRodriguesNormCoeff l m =
      if 0 ≤ m ∧ m ≤ (l : ℤ) then
        (-1 : ℝ) ^ l / ((2 : ℝ) ^ l * (l.factorial : ℝ)) *
          (((l + m).toNat.factorial : ℝ) / ((l - m).toNat.factorial : ℝ))
      else if -(l : ℤ) ≤ m ∧ m ≤ 0 then
        (-1 : ℝ) ^ (l - m).toNat / ((2 : ℝ) ^ l * (l.factorial : ℝ))
      else 0 := by rfl

/-- Agreement of `printedRodriguesNormCoeff` and `rodriguesNormCoeff` for `0 ≤ m`. -/
theorem printedRodriguesNormCoeff_eq_of_nonneg (l : ℕ) {m : ℤ} (hm : 0 ≤ m) :
    printedRodriguesNormCoeff l m = rodriguesNormCoeff l m := by
  rw [printedRodriguesNormCoeff_def, rodriguesNormCoeff_def]
  by_cases hle : m ≤ (l : ℤ)
  · have habs : |m| ≤ (l : ℤ) := abs_le.mpr ⟨by omega, hle⟩
    simp [hm, hle, habs]
  · have habs : ¬|m| ≤ (l : ℤ) := by rw [abs_le]; omega
    have hneg : ¬(-(l : ℤ) ≤ m ∧ m ≤ 0) := by omega
    simp [hm, hle, habs, hneg]

/-- Evaluation of `printedRodriguesNormCoeff` on the nonpositive branch `-l ≤ m ≤ 0`. -/
theorem printedRodriguesNormCoeff_of_nonpos {l : ℕ} {m : ℤ} (hm1 : -(l : ℤ) ≤ m) (hm2 : m ≤ 0) :
    printedRodriguesNormCoeff l m =
      (-1 : ℝ) ^ (l - m).toNat / ((2 : ℝ) ^ l * (l.factorial : ℝ)) := by
  rw [printedRodriguesNormCoeff_def]
  split_ifs with hpos hneg
  · obtain rfl : m = 0 := le_antisymm hm2 hpos.1
    have hfac : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    simp [div_self hfac]
  · rfl
  · exfalso; exact hneg ⟨hm1, hm2⟩

/-- Literal Rodrigues function produced by substituting `printedRodriguesNormCoeff` into
Equation (1). -/
def printedAssocLegendre (l : ℕ) (m : ℤ) (x : ℝ) : ℝ :=
  printedRodriguesNormCoeff l m * (1 - x ^ 2) ^ (-(m : ℝ) / 2) *
    iteratedDeriv (l - m).toNat (fun u : ℝ ↦ (1 - u ^ 2) ^ l) x

lemma printedAssocLegendre_def (l : ℕ) (m : ℤ) (x : ℝ) :
    printedAssocLegendre l m x =
      printedRodriguesNormCoeff l m * (1 - x ^ 2) ^ (-(m : ℝ) / 2) *
        iteratedDeriv (l - m).toNat (fun u : ℝ ↦ (1 - u ^ 2) ^ l) x := by rfl

/-- Index shift equivalence $n \mapsto n - k$ identifying $\mathbb{N}$ with
$\{m \in \mathbb{Z} : -k \le m\}$. -/
def sectorIndexEquiv (k : ℕ) : ℕ ≃ {m : ℤ // -(k : ℤ) ≤ m} where
  toFun n := ⟨(n : ℤ) - k, by omega⟩
  invFun m := (k + m.1).toNat
  left_inv n := by dsimp; omega
  right_inv m := by ext; dsimp; have := m.2; omega

@[simp, grind =]
theorem sectorIndexEquiv_apply_coe (k n : ℕ) : (sectorIndexEquiv k n : ℤ) = (n : ℤ) - k := by rfl

@[simp, grind =]
theorem sectorIndexEquiv_symm_apply (k : ℕ) (m : {m : ℤ // -(k : ℤ) ≤ m}) :
    (sectorIndexEquiv k).symm m = (k + m.1).toNat := by rfl

/-- Index shift equivalence $n \mapsto n + m$ identifying $\mathbb{N}$ with
$\{l \in \mathbb{N} : m \le l\}$. -/
def orderIndexEquiv (m : ℕ) : ℕ ≃ {l : ℕ // m ≤ l} where
  toFun n := ⟨n + m, by omega⟩
  invFun l := l.1 - m
  left_inv n := by dsimp; omega
  right_inv l := by ext; dsimp; have := l.2; omega

@[simp, grind =]
theorem orderIndexEquiv_apply_coe (m n : ℕ) : (orderIndexEquiv m n : ℕ) = n + m := by rfl

@[simp, grind =]
theorem orderIndexEquiv_symm_apply (m : ℕ) (l : {l : ℕ // m ≤ l}) :
    (orderIndexEquiv m).symm l = l.1 - m := by rfl

/-- Individual summand $\frac{t^{k+m}}{(k+m)!} \frac{P_{2k+m}^{(m)}(x)}{a_{2k+m}^{(m)}}$ of the
even-parity exponential generating function $G_k^{\mathrm{even}}(x, t)$ in Equation (4). -/
def evenGenTerm (k : ℕ) (x : ℝ) (t : ℂ) (m : {m : ℤ // -(k : ℤ) ≤ m}) : ℂ :=
  t ^ (k + m.1).toNat / ((k + m.1).toNat.factorial : ℂ) *
    (((Real.assocLegendre (2 * k + m.1).toNat m.1 x /
      rodriguesNormCoeff (2 * k + m.1).toNat m.1 : ℝ)) : ℂ)

lemma evenGenTerm_def (k : ℕ) (x : ℝ) (t : ℂ) (m : {m : ℤ // -(k : ℤ) ≤ m}) :
    evenGenTerm k x t m =
      t ^ (k + m.1).toNat / ((k + m.1).toNat.factorial : ℂ) *
        (((Real.assocLegendre (2 * k + m.1).toNat m.1 x /
          rodriguesNormCoeff (2 * k + m.1).toNat m.1 : ℝ)) : ℂ) := by rfl

/-- Even-parity exponential generating function
$G_k^{\mathrm{even}}(x, t) = \sum_{m = -k}^{\infty} \frac{t^{k+m}}{(k+m)!}
\frac{P_{2k+m}^{(m)}(x)}{a_{2k+m}^{(m)}}$ for $l - m = 2k$. -/
def evenGenFun (k : ℕ) (x : ℝ) (t : ℂ) : ℂ :=
  ∑' m : {m : ℤ // -(k : ℤ) ≤ m}, evenGenTerm k x t m

lemma evenGenFun_def (k : ℕ) (x : ℝ) (t : ℂ) :
    evenGenFun k x t = ∑' m : {m : ℤ // -(k : ℤ) ≤ m}, evenGenTerm k x t m := by rfl

/-- Reindexing of `evenGenFun` over `n : ℕ` via $m = n - k$. -/
theorem evenGenFun_eq_tsum_nat (k : ℕ) (x : ℝ) (t : ℂ) :
    evenGenFun k x t = ∑' n : ℕ, evenGenTerm k x t (sectorIndexEquiv k n) := by
  rw [evenGenFun_def, ← (sectorIndexEquiv k).tsum_eq]

/-- Individual summand $\frac{t^{k+m}}{(k+m)!} \frac{P_{2k+m+1}^{(m)}(x)}{a_{2k+m+1}^{(m)}}$ of
the odd-parity exponential generating function $G_k^{\mathrm{odd}}(x, t)$ in Equation (5). -/
def oddGenTerm (k : ℕ) (x : ℝ) (t : ℂ) (m : {m : ℤ // -(k : ℤ) ≤ m}) : ℂ :=
  t ^ (k + m.1).toNat / ((k + m.1).toNat.factorial : ℂ) *
    (((Real.assocLegendre (2 * k + m.1 + 1).toNat m.1 x /
      rodriguesNormCoeff (2 * k + m.1 + 1).toNat m.1 : ℝ)) : ℂ)

lemma oddGenTerm_def (k : ℕ) (x : ℝ) (t : ℂ) (m : {m : ℤ // -(k : ℤ) ≤ m}) :
    oddGenTerm k x t m =
      t ^ (k + m.1).toNat / ((k + m.1).toNat.factorial : ℂ) *
        (((Real.assocLegendre (2 * k + m.1 + 1).toNat m.1 x /
          rodriguesNormCoeff (2 * k + m.1 + 1).toNat m.1 : ℝ)) : ℂ) := by rfl

/-- Odd-parity exponential generating function
$G_k^{\mathrm{odd}}(x, t) = \sum_{m = -k}^{\infty} \frac{t^{k+m}}{(k+m)!}
\frac{P_{2k+m+1}^{(m)}(x)}{a_{2k+m+1}^{(m)}}$ for $l - m = 2k + 1$. -/
def oddGenFun (k : ℕ) (x : ℝ) (t : ℂ) : ℂ :=
  ∑' m : {m : ℤ // -(k : ℤ) ≤ m}, oddGenTerm k x t m

lemma oddGenFun_def (k : ℕ) (x : ℝ) (t : ℂ) :
    oddGenFun k x t = ∑' m : {m : ℤ // -(k : ℤ) ≤ m}, oddGenTerm k x t m := by rfl

/-- Reindexing of `oddGenFun` over `n : ℕ` via $m = n - k$. -/
theorem oddGenFun_eq_tsum_nat (k : ℕ) (x : ℝ) (t : ℂ) :
    oddGenFun k x t = ∑' n : ℕ, oddGenTerm k x t (sectorIndexEquiv k n) := by
  rw [oddGenFun_def, ← (sectorIndexEquiv k).tsum_eq]

/-- Individual summand $\frac{t^{l-m}}{(l-m)!} \frac{P_l^{(m)}(x)}{2^l a_l^{(m)}}$ of the
fixed-order generating function $G_m(x, t)$ in Equation (6). -/
def fixedOrderGenTerm (m : ℕ) (x t : ℝ) (l : {l : ℕ // m ≤ l}) : ℝ :=
  t ^ (l.1 - m) / ((l.1 - m).factorial : ℝ) *
    (Real.assocLegendre l.1 (m : ℤ) x / ((2 : ℝ) ^ l.1 * rodriguesNormCoeff l.1 (m : ℤ)))

lemma fixedOrderGenTerm_def (m : ℕ) (x t : ℝ) (l : {l : ℕ // m ≤ l}) :
    fixedOrderGenTerm m x t l =
      t ^ (l.1 - m) / ((l.1 - m).factorial : ℝ) *
        (Real.assocLegendre l.1 (m : ℤ) x / ((2 : ℝ) ^ l.1 * rodriguesNormCoeff l.1 (m : ℤ))) := by
  rfl

/-- Fixed-order non-exponential generating function
$G_m(x, t) = \sum_{l = m}^{\infty} \frac{t^{l-m}}{(l-m)!} \frac{P_l^{(m)}(x)}{2^l a_l^{(m)}}$
in Equation (6). -/
def fixedOrderGenFun (m : ℕ) (x t : ℝ) : ℝ :=
  ∑' l : {l : ℕ // m ≤ l}, fixedOrderGenTerm m x t l

lemma fixedOrderGenFun_def (m : ℕ) (x t : ℝ) :
    fixedOrderGenFun m x t = ∑' l : {l : ℕ // m ≤ l}, fixedOrderGenTerm m x t l := by rfl

/-- Reindexing of `fixedOrderGenFun` over `n : ℕ` via $l = n + m$. -/
theorem fixedOrderGenFun_eq_tsum_nat (m : ℕ) (x t : ℝ) :
    fixedOrderGenFun m x t = ∑' n : ℕ, fixedOrderGenTerm m x t (orderIndexEquiv m n) := by
  rw [fixedOrderGenFun_def, ← (orderIndexEquiv m).tsum_eq]

/-! ## Section 3: Spherical Harmonic Kets, Sector Hilbert Spaces, and Coherent States -/

/-- Spherical harmonic angular wavefunction $|l, m\rangle := Y_l^m(\theta, \phi)$ in polar
colatitude $\theta \in [0, \pi]$ and azimuthal angle $\phi \in [0, 2\pi)$ (Equation (7)). -/
def sphericalKetWavefun (l : ℕ) (m : ℤ) (θ φ : ℝ) : ℂ :=
  SphericalHarmonic.sphericalHarmonic l m φ θ

lemma sphericalKetWavefun_def (l : ℕ) (m : ℤ) (θ φ : ℝ) :
    sphericalKetWavefun l m θ φ = SphericalHarmonic.sphericalHarmonic l m φ θ := by rfl

/-- Explicit expansion of `sphericalKetWavefun l m θ φ` matching Equation (7) for `|m| ≤ l`. -/
theorem sphericalKetWavefun_of_abs_le {l : ℕ} {m : ℤ} (hm : |m| ≤ (l : ℤ)) (θ φ : ℝ) :
    sphericalKetWavefun l m θ φ =
      (Real.sqrt (((2 * (l : ℝ) + 1) / (4 * π)) *
        (((l - m).toNat.factorial : ℝ) / ((l + m).toNat.factorial : ℝ))) : ℂ) *
        Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) *
        (Real.assocLegendre l m (Real.cos θ) : ℂ) := by
  rw [sphericalKetWavefun_def, SphericalHarmonic.sphericalHarmonic_def,
    SphericalHarmonic.normFactor_of_abs_le hm]
  have h1 : (((2 * (l : ℝ) + 1) * ((l - m).toNat.factorial : ℝ)) /
      (4 * π * ((l + m).toNat.factorial : ℝ))) =
      ((2 * (l : ℝ) + 1) / (4 * π)) *
        (((l - m).toNat.factorial : ℝ) / ((l + m).toNat.factorial : ℝ)) := by ring
  rw [h1]; push_cast; ring

/-- Solid-angle measure $d\Omega(\theta, \phi) = \sin\theta\,d\theta\,d\phi$ on
$(0, \pi) \times (0, 2\pi) \subset \mathbb{R} \times \mathbb{R}$. -/
def solidAngleMeasure : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioo 0 π ×ˢ Ioo 0 (2 * π))).withDensity
    (fun p ↦ ENNReal.ofReal (Real.sin p.1))

lemma solidAngleMeasure_def :
    solidAngleMeasure =
      (volume.restrict (Ioo 0 π ×ˢ Ioo 0 (2 * π))).withDensity
        (fun p ↦ ENNReal.ofReal (Real.sin p.1)) := by rfl

/-- Finiteness of `solidAngleMeasure`. -/
instance instIsFiniteMeasureSolidAngle : IsFiniteMeasure solidAngleMeasure := by
  rw [solidAngleMeasure_def]
  refine isFiniteMeasure_withDensity (ne_of_lt ?_)
  have hle : (∫⁻ p in Ioo 0 π ×ˢ Ioo 0 (2 * π), ENNReal.ofReal (Real.sin p.1)) ≤
      ∫⁻ _ in Ioo 0 π ×ˢ Ioo 0 (2 * π), (1 : ℝ≥0∞) := by
    refine lintegral_mono fun p ↦ ?_
    simpa using ENNReal.ofReal_le_ofReal (Real.sin_le_one p.1)
  refine lt_of_le_of_lt hle ?_
  rw [setLIntegral_one, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
    Real.volume_Ioo]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private lemma continuous_assocLegendre_cos (l : ℕ) (m : ℤ) :
    Continuous (fun θ : ℝ ↦ Real.assocLegendre l m (Real.cos θ)) := by
  have hcont : Continuous (fun θ : ℝ ↦ SphericalHarmonic.sphericalHarmonic l m 0 θ) :=
    SphericalHarmonic.continuous_sphericalHarmonic_phi l m 0
  by_cases hm : |m| ≤ (l : ℤ)
  · have hnf : SphericalHarmonic.normFactor l m ≠ 0 :=
      (SphericalHarmonic.normFactor_pos hm).ne'
    have heq : (fun θ : ℝ ↦ Real.assocLegendre l m (Real.cos θ)) =
        fun θ ↦ (SphericalHarmonic.normFactor l m)⁻¹ *
          (SphericalHarmonic.sphericalHarmonic l m 0 θ).re := by
      ext θ
      rw [SphericalHarmonic.sphericalHarmonic_def]
      simp [mul_zero, Complex.exp_zero, inv_mul_cancel_left₀ hnf]
    rw [heq]
    exact continuous_const.mul (Complex.continuous_re.comp hcont)
  · have h0 : ∀ θ : ℝ, Real.assocLegendre l m (Real.cos θ) = 0 := by
      intro θ
      rcases lt_or_ge m (-(l : ℤ)) with hlt | hge
      · exact Real.assocLegendre_eq_zero_of_lt hlt _
      · exact Real.assocLegendre_eq_zero_of_gt (by rw [abs_le] at hm; omega) _
    simpa [funext h0] using continuous_const

/-- Joint continuity of `p ↦ sphericalKetWavefun l m p.1 p.2` on `ℝ × ℝ`. -/
theorem continuous_uncurry_sphericalKetWavefun (l : ℕ) (m : ℤ) :
    Continuous (fun p : ℝ × ℝ ↦ sphericalKetWavefun l m p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ sphericalKetWavefun l m p.1 p.2) =
      fun p ↦ ((SphericalHarmonic.normFactor l m *
        Real.assocLegendre l m (Real.cos p.1) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (m : ℂ) * (p.2 : ℂ)) := by
    ext p; rw [sphericalKetWavefun_def, SphericalHarmonic.sphericalHarmonic_def]
  rw [heq]
  exact (Complex.continuous_ofReal.comp
    (continuous_const.mul ((continuous_assocLegendre_cos l m).comp continuous_fst))).mul
    (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))

/-- Almost-everywhere membership in `(0, π) × (0, 2π)` under `solidAngleMeasure`. -/
theorem ae_mem_box_solidAngleMeasure :
    ∀ᵐ p ∂solidAngleMeasure, p ∈ Ioo 0 π ×ˢ Ioo 0 (2 * π) := by
  have hm : MeasurableSet (Ioo (0 : ℝ) π ×ˢ Ioo (0 : ℝ) (2 * π)) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  rw [ae_iff, show {p : ℝ × ℝ | p ∉ Ioo 0 π ×ˢ Ioo 0 (2 * π)} =
      (Ioo 0 π ×ˢ Ioo 0 (2 * π))ᶜ from rfl,
    solidAngleMeasure_def, withDensity_apply _ hm.compl,
    Measure.restrict_restrict hm.compl, compl_inter_self, Measure.restrict_empty,
    lintegral_zero_measure]

/-- Square-integrability of `sphericalKetWavefun l m` with respect to `solidAngleMeasure`. -/
theorem memLp_sphericalKetWavefun (l : ℕ) (m : ℤ) :
    MemLp (fun p : ℝ × ℝ ↦ sphericalKetWavefun l m p.1 p.2) 2 solidAngleMeasure := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := π)).exists_bound_of_continuousOn
    (continuous_assocLegendre_cos l m).continuousOn
  refine MemLp.of_bound (continuous_uncurry_sphericalKetWavefun l m).aestronglyMeasurable
    (|SphericalHarmonic.normFactor l m| * C) ?_
  filter_upwards [ae_mem_box_solidAngleMeasure] with p hp
  rw [sphericalKetWavefun_def, SphericalHarmonic.sphericalHarmonic_def, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_mul,
    show Complex.I * (m : ℂ) * (p.2 : ℂ) = (((m : ℝ) * p.2 : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  exact mul_le_mul_of_nonneg_left (hC p.1 ⟨hp.1.1.le, hp.1.2.le⟩) (abs_nonneg _)

/-- Canonical $L^2(\Omega)$ spherical harmonic ket $|l, m\rangle$. -/
def sphericalKetLp (l : ℕ) (m : ℤ) : Lp ℂ 2 solidAngleMeasure :=
  (memLp_sphericalKetWavefun l m).toLp (fun p ↦ sphericalKetWavefun l m p.1 p.2)

lemma sphericalKetLp_def (l : ℕ) (m : ℤ) :
    sphericalKetLp l m =
      (memLp_sphericalKetWavefun l m).toLp (fun p ↦ sphericalKetWavefun l m p.1 p.2) := by rfl

/-- Almost-everywhere evaluation of `sphericalKetLp l m`. -/
theorem coeFn_sphericalKetLp (l : ℕ) (m : ℤ) :
    (sphericalKetLp l m : ℝ × ℝ → ℂ) =ᵐ[solidAngleMeasure]
      fun p ↦ sphericalKetWavefun l m p.1 p.2 :=
  MemLp.coeFn_toLp (memLp_sphericalKetWavefun l m)

/-- Ambient $L^2(\Omega)$ basis vector $|2k + m, m\rangle$ for $m \ge -k$. -/
def sectorBasisLp (k : ℕ) (m : {m : ℤ // -(k : ℤ) ≤ m}) : Lp ℂ 2 solidAngleMeasure :=
  sphericalKetLp (2 * k + m.1).toNat m.1

lemma sectorBasisLp_def (k : ℕ) (m : {m : ℤ // -(k : ℤ) ≤ m}) :
    sectorBasisLp k m = sphericalKetLp (2 * k + m.1).toNat m.1 := by rfl

/-- Closed infinite-dimensional Hilbert subspace
$\mathcal{H}_k := \overline{\mathrm{span}}_{\mathbb{C}}\{|2k + m, m\rangle : m \ge -k\}
\subseteq L^2(\Omega)$. -/
def coherentSubspace (k : ℕ) : Submodule ℂ (Lp ℂ 2 solidAngleMeasure) :=
  (Submodule.span ℂ (range (sectorBasisLp k))).topologicalClosure

lemma coherentSubspace_def (k : ℕ) :
    coherentSubspace k = (Submodule.span ℂ (range (sectorBasisLp k))).topologicalClosure := by rfl

/-- Closedness of `coherentSubspace k` in `Lp ℂ 2 solidAngleMeasure`, equipping it with a
complete Hilbert-space structure. -/
instance instIsClosedCoherentSubspace (k : ℕ) :
    IsClosed (coherentSubspace k : Set (Lp ℂ 2 solidAngleMeasure)) :=
  Submodule.isClosed_topologicalClosure _

/-- Basis vector $|2k + m, m\rangle$ viewed as an element of `coherentSubspace k`. -/
def sectorBasis (k : ℕ) (m : {m : ℤ // -(k : ℤ) ≤ m}) : coherentSubspace k :=
  ⟨sectorBasisLp k m, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨m, rfl⟩)⟩

@[simp, grind =]
theorem coe_sectorBasis (k : ℕ) (m : {m : ℤ // -(k : ℤ) ≤ m}) :
    (sectorBasis k m : Lp ℂ 2 solidAngleMeasure) = sectorBasisLp k m := by rfl

/-- Expansion coefficient
$\frac{(2k + m)!}{(k + m)!} \frac{z^m}{\sqrt{(4k + 2m + 1)(2k + 2m)!}}$ of the generalized
coherent state $|z\rangle_k$ in Equation (9). -/
def coherentSeriesCoeff (k : ℕ) (z : ℂ) (m : {m : ℤ // -(k : ℤ) ≤ m}) : ℂ :=
  (((2 * k + m.1).toNat.factorial : ℂ) / ((k + m.1).toNat.factorial : ℂ)) *
    (z ^ m.1 / (Real.sqrt (((4 * (k : ℝ) + 2 * (m.1 : ℝ) + 1) *
      ((2 * k + 2 * m.1).toNat.factorial : ℝ))) : ℂ))

lemma coherentSeriesCoeff_def (k : ℕ) (z : ℂ) (m : {m : ℤ // -(k : ℤ) ≤ m}) :
    coherentSeriesCoeff k z m =
      (((2 * k + m.1).toNat.factorial : ℂ) / ((k + m.1).toNat.factorial : ℂ)) *
        (z ^ m.1 / (Real.sqrt (((4 * (k : ℝ) + 2 * (m.1 : ℝ) + 1) *
          ((2 * k + 2 * m.1).toNat.factorial : ℝ))) : ℂ)) := by rfl

/-- Generalized coherent state vector $|z\rangle_k \in \mathcal{H}_k$ with normalization scalar
`N` (Equation (9)). -/
def coherentStateKet (k : ℕ) (N : ℝ) (z : ℂ) : coherentSubspace k :=
  (N : ℂ) • ∑' m : {m : ℤ // -(k : ℤ) ≤ m}, coherentSeriesCoeff k z m • sectorBasis k m

lemma coherentStateKet_def (k : ℕ) (N : ℝ) (z : ℂ) :
    coherentStateKet k N z =
      (N : ℂ) • ∑' m : {m : ℤ // -(k : ℤ) ≤ m}, coherentSeriesCoeff k z m • sectorBasis k m := by
  rfl

/-- Pointwise angular series expansion of $|z\rangle_k$ in Equation (9). -/
def coherentStateWavefun (k : ℕ) (N : ℝ) (z : ℂ) (θ φ : ℝ) : ℂ :=
  (N : ℂ) * ∑' m : {m : ℤ // -(k : ℤ) ≤ m},
    coherentSeriesCoeff k z m * sphericalKetWavefun (2 * k + m.1).toNat m.1 θ φ

lemma coherentStateWavefun_def (k : ℕ) (N : ℝ) (z : ℂ) (θ φ : ℝ) :
    coherentStateWavefun k N z θ φ =
      (N : ℂ) * ∑' m : {m : ℤ // -(k : ℤ) ≤ m},
        coherentSeriesCoeff k z m * sphericalKetWavefun (2 * k + m.1).toNat m.1 θ φ := by rfl

/-- Explicit compact differential form
$N_k(|z|) \frac{(-\sin\theta / (2 e^{i\phi} z))^k}{\sqrt{4\pi (2k)!}}
\left[\frac{d^{2k}}{du^{2k}}\left((1 - u^2)^k e^{-\frac{z(1 - u^2)}{2\sin\theta} e^{i\phi}}\right)
\right]_{u = \cos\theta}$ on the right-hand side of Equation (9). -/
def coherentStateCompactWavefun (k : ℕ) (N : ℝ) (z : ℂ) (θ φ : ℝ) : ℂ :=
  (N : ℂ) *
    (((-(Real.sin θ : ℂ)) / (2 * Complex.exp (Complex.I * (φ : ℂ)) * z)) ^ k /
      (Real.sqrt (4 * π * ((2 * k).factorial : ℝ)) : ℂ)) *
    iteratedDeriv (2 * k)
      (fun u : ℝ ↦ ((1 - u ^ 2 : ℝ) : ℂ) ^ k *
        Complex.exp (-(z * ((1 - u ^ 2 : ℝ) : ℂ) / (2 * (Real.sin θ : ℂ))) *
          Complex.exp (Complex.I * (φ : ℂ))))
      (Real.cos θ)

lemma coherentStateCompactWavefun_def (k : ℕ) (N : ℝ) (z : ℂ) (θ φ : ℝ) :
    coherentStateCompactWavefun k N z θ φ =
      (N : ℂ) *
        (((-(Real.sin θ : ℂ)) / (2 * Complex.exp (Complex.I * (φ : ℂ)) * z)) ^ k /
          (Real.sqrt (4 * π * ((2 * k).factorial : ℝ)) : ℂ)) *
        iteratedDeriv (2 * k)
          (fun u : ℝ ↦ ((1 - u ^ 2 : ℝ) : ℂ) ^ k *
            Complex.exp (-(z * ((1 - u ^ 2 : ℝ) : ℂ) / (2 * (Real.sin θ : ℂ))) *
              Complex.exp (Complex.I * (φ : ℂ))))
          (Real.cos θ) := by rfl

/-- Real normalization coefficient $N(r) = \sqrt{r / \sinh r}$ for $k = 0$ (continuously extended
by $N(0) = 1$). -/
def normCoeffZero (r : ℝ) : ℝ :=
  if r = 0 then 1 else Real.sqrt (r / Real.sinh r)

lemma normCoeffZero_def (r : ℝ) :
    normCoeffZero r = if r = 0 then 1 else Real.sqrt (r / Real.sinh r) := by rfl

@[simp, grind =]
theorem normCoeffZero_zero : normCoeffZero 0 = 1 := by simp [normCoeffZero_def]

/-- Explicit formula $N(r) = \sqrt{r / \sinh r}$ for $r \ne 0$. -/
theorem normCoeffZero_of_ne_zero {r : ℝ} (hr : r ≠ 0) :
    normCoeffZero r = Real.sqrt (r / Real.sinh r) := by simp [normCoeffZero_def, hr]

/-- Normalized $k = 0$ coherent state $|z\rangle \in \mathcal{H}_0$ for $Y_m^m(\theta, \phi)$. -/
def coherentStateZero (z : ℂ) : coherentSubspace 0 :=
  coherentStateKet 0 (normCoeffZero ‖z‖) z

lemma coherentStateZero_def (z : ℂ) :
    coherentStateZero z = coherentStateKet 0 (normCoeffZero ‖z‖) z := by rfl

/-- Pointwise angular wavefunction of the normalized $k = 0$ coherent state $|z\rangle$. -/
def coherentStateZeroWavefun (z : ℂ) (θ φ : ℝ) : ℂ :=
  coherentStateWavefun 0 (normCoeffZero ‖z‖) z θ φ

lemma coherentStateZeroWavefun_def (z : ℂ) (θ φ : ℝ) :
    coherentStateZeroWavefun z θ φ = coherentStateWavefun 0 (normCoeffZero ‖z‖) z θ φ := by rfl

/-- Positive definite radial weight function $K(r) = \frac{\sinh r}{2\pi r} e^{-r}$ on $[0, \infty)$
(continuously extended by $K(0) = \frac{1}{2\pi}$). -/
def weightKernel (r : ℝ) : ℝ :=
  if r = 0 then 1 / (2 * π) else Real.sinh r / (2 * π * r) * Real.exp (-r)

lemma weightKernel_def (r : ℝ) :
    weightKernel r = if r = 0 then 1 / (2 * π) else Real.sinh r / (2 * π * r) * Real.exp (-r) := by
  rfl

@[simp, grind =]
theorem weightKernel_zero : weightKernel 0 = 1 / (2 * π) := by simp [weightKernel_def]

/-- Explicit formula $K(r) = \frac{\sinh r}{2\pi r} e^{-r}$ for $r \ne 0$. -/
theorem weightKernel_of_ne_zero {r : ℝ} (hr : r ≠ 0) :
    weightKernel r = Real.sinh r / (2 * π * r) * Real.exp (-r) := by simp [weightKernel_def, hr]

/-- Measure $d\mu_K(z) = K(|z|)\,d\mathrm{vol}_{\mathbb{C}}(z) = r K(r)\,dr\,d\varphi$ on
$\mathbb{C}$ associated to a radial weight function $K : \mathbb{R} \to \mathbb{R}$. -/
def radialComplexMeasure (K : ℝ → ℝ) : Measure ℂ :=
  (volume : Measure ℂ).withDensity (fun z ↦ ENNReal.ofReal (K ‖z‖))

lemma radialComplexMeasure_def (K : ℝ → ℝ) :
    radialComplexMeasure K =
      (volume : Measure ℂ).withDensity (fun z ↦ ENNReal.ofReal (K ‖z‖)) := by rfl

/-- Positive definite resolution-of-the-identity measure $d\mu(|z|) = r K(r)\,dr\,d\varphi$ on
$\mathbb{C}$ with $K(r) = \frac{\sinh r}{2\pi r} e^{-r}$ (Section 3, lines 219 and 233). -/
def coherentMeasure : Measure ℂ :=
  radialComplexMeasure weightKernel

lemma coherentMeasure_def : coherentMeasure = radialComplexMeasure weightKernel := by rfl

end Papers.arxiv_1404_5110
