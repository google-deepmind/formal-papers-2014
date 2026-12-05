module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alp Arslan Kirac, "On the Riesz Basisness
   of Systems Composed of Root Functions of Periodic Boundary Value Problems", arXiv:1407.0216,
   https://arxiv.org/abs/1407.0216. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1407_0216.Resolvent

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_1407_0216.Oscillatory
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Nonself-Adjoint Periodic and Antiperiodic Sturm–Liouville Operators: Fourier Mode Expansions

High-frequency eigenvalue separation, absolute Fourier summability on the Sturm–Liouville operator
domain, the Veliev–Duman Fourier convolution expansion and uniform $3M$ bound, Parseval
resonant-mode decomposition, and shifted Fourier convolution sum definitions and diagonal
symmetries for Alp Arslan Kıraç, *On the Riesz Basisness of Systems Composed of Root Functions of
Periodic Boundary Value Problems* (`arXiv:1407.0216v1`, https://arxiv.org/abs/1407.0216).

## Main declarations

* `SturmLiouville.eigenvalueShift`, `SturmLiouville.eigenvalueShift_neg_sub`,
  `SturmLiouville.exists_eigenvalueShift_separation`: shifted spectral denominators
  $\Lambda_{l,\nu}(\lambda) = \lambda - ((2l + \nu)\pi)^2$, reflection symmetry, and high-frequency
  mode separation.
* `SturmLiouville.potentialModeInner`, `SturmLiouville.eigenvalueShift_mul_inner_hillMode`,
  `SturmLiouville.summable_norm_inner_hillMode_domain`,
  `SturmLiouville.hasSum_inner_hillMode_mul_hillModeFun`,
  `SturmLiouville.hasSum_potentialModeInner`, `SturmLiouville.potentialModeInner_eq_tsum`,
  `SturmLiouville.exists_norm_potentialModeInner_le`,
  `SturmLiouville.exists_norm_potentialModeInner_lt`,
  `SturmLiouville.exists_eigenfunction_mode_decomposition`: Fourier eigenvalue equation, absolute
  Fourier series of domain elements, Veliev–Duman identity and $3M$ bound, and resonant-pair
  orthogonal decomposition.
* `SturmLiouville.a1Sum`, `SturmLiouville.a2Sum`, `SturmLiouville.b1Sum`, `SturmLiouville.b2Sum`,
  `SturmLiouville.r1Rem`, `SturmLiouville.r2Rem`, `SturmLiouville.a1PrimeSum`,
  `SturmLiouville.a2PrimeSum`, `SturmLiouville.b1PrimeSum`, `SturmLiouville.b2PrimeSum`,
  `SturmLiouville.r1PrimeRem`, `SturmLiouville.r2PrimeRem`,
  `SturmLiouville.a1Sum_eq_a1PrimeSum`, `SturmLiouville.a2Sum_eq_a2PrimeSum`: second- and
  third-order Fourier sums, remainder series, diagonal symmetries, and shifted summability lemmas.

## Source correspondence

* High-frequency denominator separation Eq. (10) (lines 196–200):
  `SturmLiouville.eigenvalueShift`, `SturmLiouville.exists_eigenvalueShift_separation`.
* Fourier Sturm–Liouville identity Eq. (12), Veliev–Duman expansion Eqs. (13)–(14),
  and Parseval decomposition Eqs. (28)–(29) (lines 225–241, 317–331):
  `SturmLiouville.potentialModeInner`, `SturmLiouville.eigenvalueShift_mul_inner_hillMode`,
  `SturmLiouville.hasSum_potentialModeInner`, `SturmLiouville.exists_norm_potentialModeInner_le`,
  `SturmLiouville.exists_norm_potentialModeInner_lt`,
  `SturmLiouville.exists_eigenfunction_mode_decomposition`.
* Diagonal Fourier sum symmetries Eq. (38) and line 506 (lines 268–315, 388–390, 506):
  `SturmLiouville.a1Sum_eq_a1PrimeSum`, `SturmLiouville.a2Sum_eq_a2PrimeSum`.

## Formalization notes

* In the definitions of $R'_1(m)$ and $R'_2(m)$ (lines 308 and 311, Eq. (27) of
  `arXiv:1407.0216v1`), the exponential mode in the inner product is printed with positive sign
  $e^{i 2 (m + m_1 + \cdots) \pi x}$ rather than $e^{-i 2 (m + m_1 + \cdots) \pi x}$;
  `SturmLiouville.r1PrimeRem` and `SturmLiouville.r2PrimeRem` use mode indices
  `-(m : ℤ) - (ν : ℤ) - ...`.
-/

public section

noncomputable section

namespace Papers.arxiv_1407_0216.SturmLiouville

open Complex Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Real Topology

/-! ### Eigenvalue shift and high-frequency mode separation -/

/-- Shifted spectral denominator $\Lambda_{l,\nu}(z) = z - ((2l + \nu)\pi)^2$. -/
def eigenvalueShift (ν : ℕ) (z : ℂ) (l : ℤ) : ℂ :=
  z - unperturbedEigenvalue ν l

theorem eigenvalueShift_def (ν : ℕ) (z : ℂ) (l : ℤ) :
    eigenvalueShift ν z l = z - unperturbedEigenvalue ν l := by rfl

/-- Reflection symmetry $\Lambda_{-l-\nu,\nu}(z) = \Lambda_{l,\nu}(z)$. -/
@[simp, grind =]
theorem eigenvalueShift_neg_sub (ν : ℕ) (z : ℂ) (l : ℤ) :
    eigenvalueShift ν z (-l - (ν : ℤ)) = eigenvalueShift ν z l := by
  rw [eigenvalueShift_def, eigenvalueShift_def, unperturbedEigenvalue_neg_sub]

/-- Exact algebraic factorization of the unperturbed eigenvalue gap
$\mu_{m,\nu} - \mu_{m-k,\nu} = 4 \pi^2 k ((2m + \nu) - k)$. -/
theorem unperturbedEigenvalue_sub_unperturbedEigenvalue_sub (ν : ℕ) (m k : ℤ) :
    unperturbedEigenvalue ν m - unperturbedEigenvalue ν (m - k) =
      4 * (Real.pi : ℂ) ^ 2 * (k : ℂ) * ((2 * m + (ν : ℤ)) - k : ℂ) := by
  rw [unperturbedEigenvalue_def, unperturbedEigenvalue_def]
  push_cast
  ring

private lemma eigenvalueShift_sub_eq_add (ν : ℕ) (z : ℂ) (m k : ℤ) :
    eigenvalueShift ν z (m - k) =
      eigenvalueShift ν z m +
        4 * (Real.pi : ℂ) ^ 2 * (k : ℂ) * ((2 * m + (ν : ℤ)) - k : ℂ) := by
  rw [eigenvalueShift_def, eigenvalueShift_def,
    ← unperturbedEigenvalue_sub_unperturbedEigenvalue_sub]
  ring

private lemma eigenvalueShift_neg_sub_sub (ν : ℕ) (z : ℂ) (m k : ℤ) :
    eigenvalueShift ν z (-m - (ν : ℤ) - k) = eigenvalueShift ν z (m + k) := by
  have hidx : -m - (ν : ℤ) - k = -(m + k) - (ν : ℤ) := by omega
  rw [hidx, eigenvalueShift_neg_sub]

private lemma prod_abs_gt_of_ne_zero_ne {ν m : ℕ} (hm : 2 ≤ m) {k : ℤ} (hk0 : k ≠ 0)
    (hkK : k ≠ 2 * (m : ℤ) + (ν : ℤ)) :
    (m : ℝ) < (|k| : ℝ) * |(2 * (m : ℤ) + (ν : ℤ)) - k| := by
  set K : ℤ := 2 * (m : ℤ) + (ν : ℤ)
  have ha1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
  have hb1 : (1 : ℤ) ≤ |K - k| := Int.one_le_abs (sub_ne_zero.mpr hkK.symm)
  have hsum : K ≤ |k| + |K - k| := by
    have h1 : |K| ≤ |k| + |K - k| := by
      simpa only [add_sub_cancel] using abs_add_le k (K - k)
    rwa [abs_of_nonneg (show 0 ≤ K by omega)] at h1
  have hprod_int : (m : ℤ) < |k| * |K - k| := by
    have hnonneg : 0 ≤ (|k| - 1) * (|K - k| - 1) := mul_nonneg (by omega) (by omega)
    nlinarith [show 2 * (m : ℤ) ≤ K by omega]
  have hcast : ((m : ℤ) : ℝ) < ((|k| * |K - k| : ℤ) : ℝ) := Int.cast_lt.mpr hprod_int
  simpa only [Int.cast_natCast, Int.cast_mul, Int.cast_abs, Int.cast_sub, Int.cast_add,
    Int.cast_ofNat] using hcast

/-- High-frequency separation of `eigenvalueShift` away from the resonant pair $\{0, 2m + \nu\}$:
for $\nu \in \mathbb{N}$ and $R \in \mathbb{R}$, every $z \in \mathbb{C}$ within distance $R$ of
$\mu_{m,\nu}$ for sufficiently large $m$ satisfies
$m < |k| |(2m + \nu) - k| < 2\pi^2 |k| |(2m + \nu) - k| \le |\Lambda_{m-k,\nu}(z)|$. -/
theorem exists_eigenvalueShift_separation (ν : ℕ) (R : ℝ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ m : ℕ, N ≤ m → ∀ z : ℂ,
      ‖z - unperturbedEigenvalue ν (m : ℤ)‖ ≤ R →
      (∀ k : ℤ, k ≠ 0 → k ≠ 2 * (m : ℤ) + (ν : ℤ) →
        (m : ℝ) < (|k| : ℝ) * |(2 * (m : ℤ) + (ν : ℤ)) - k| ∧
        (|k| : ℝ) * |(2 * (m : ℤ) + (ν : ℤ)) - k| <
          ‖eigenvalueShift ν z ((m : ℤ) - k)‖ ∧
        2 * Real.pi ^ 2 * ((|k| : ℝ) * |(2 * (m : ℤ) + (ν : ℤ)) - k|) ≤
          ‖eigenvalueShift ν z ((m : ℤ) - k)‖ ∧
        eigenvalueShift ν z ((m : ℤ) - k) ≠ 0) ∧
      (∀ k : ℤ, k ≠ 0 → k ≠ -(2 * (m : ℤ) + (ν : ℤ)) →
        2 * Real.pi ^ 2 * ((|k| : ℝ) * |(2 * (m : ℤ) + (ν : ℤ)) + k|) ≤
          ‖eigenvalueShift ν z ((m : ℤ) + k)‖ ∧
        eigenvalueShift ν z ((m : ℤ) + k) ≠ 0) := by
  refine ⟨Nat.ceil R + 2, by omega, fun m hm z hz ↦ ?_⟩
  have hR_nn : 0 ≤ R := (norm_nonneg _).trans hz
  have hm2 : 2 ≤ m := by omega
  have hR_le_m : R ≤ (m : ℝ) :=
    (Nat.le_ceil R).trans (by exact_mod_cast (show Nat.ceil R ≤ m by omega))
  have hmain : ∀ k : ℤ, k ≠ 0 → k ≠ 2 * (m : ℤ) + (ν : ℤ) →
      (m : ℝ) < (|k| : ℝ) * |(2 * (m : ℤ) + (ν : ℤ)) - k| ∧
      (|k| : ℝ) * |(2 * (m : ℤ) + (ν : ℤ)) - k| <
        ‖eigenvalueShift ν z ((m : ℤ) - k)‖ ∧
      2 * Real.pi ^ 2 * ((|k| : ℝ) * |(2 * (m : ℤ) + (ν : ℤ)) - k|) ≤
        ‖eigenvalueShift ν z ((m : ℤ) - k)‖ ∧
      eigenvalueShift ν z ((m : ℤ) - k) ≠ 0 := fun k hk0 hkK ↦ by
    set P : ℝ := (|k| : ℝ) * |(2 * (m : ℤ) + (ν : ℤ)) - k|
    have hP_gt : (m : ℝ) < P := prod_abs_gt_of_ne_zero_ne hm2 hk0 hkK
    have hP_pos : 0 < P := lt_of_le_of_lt (Nat.cast_nonneg m) hP_gt
    have hgap_norm :
        ‖4 * (Real.pi : ℂ) ^ 2 * (k : ℂ) * ((2 * (m : ℤ) + (ν : ℤ)) - k : ℂ)‖ =
          4 * Real.pi ^ 2 * P := by
      have hsub : ‖((2 * (m : ℤ) + (ν : ℤ)) - k : ℂ)‖ =
          ((|(2 * (m : ℤ) + (ν : ℤ)) - k| : ℤ) : ℝ) := by
        have h1 : ((2 * (m : ℤ) + (ν : ℤ)) - k : ℂ) =
            ((((2 * (m : ℤ) + (ν : ℤ)) - k : ℤ)) : ℂ) := by push_cast; rfl
        rw [h1, Complex.norm_intCast, Int.cast_abs]
      simp only [P, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_intCast, hsub]
      ring
    have htri : 4 * Real.pi ^ 2 * P - ‖eigenvalueShift ν z (m : ℤ)‖ ≤
        ‖eigenvalueShift ν z ((m : ℤ) - k)‖ := by
      rw [eigenvalueShift_sub_eq_add, add_comm, ← hgap_norm]
      simpa only [sub_neg_eq_add, norm_neg] using
        norm_sub_norm_le
          (4 * (Real.pi : ℂ) ^ 2 * (k : ℂ) * ((2 * (m : ℤ) + (ν : ℤ)) - k : ℂ))
          (-eigenvalueShift ν z (m : ℤ))
    have hpi2 : (4 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
    have hshift_le : ‖eigenvalueShift ν z (m : ℤ)‖ ≤ R := by rwa [eigenvalueShift_def]
    have hquant : 2 * Real.pi ^ 2 * P ≤ ‖eigenvalueShift ν z ((m : ℤ) - k)‖ := by
      have hRP : R ≤ 2 * Real.pi ^ 2 * P := by
        calc R ≤ (m : ℝ) := hR_le_m
          _ ≤ P := hP_gt.le
          _ ≤ 2 * Real.pi ^ 2 * P := by nlinarith [hR_nn]
      linarith
    have hlt : P < ‖eigenvalueShift ν z ((m : ℤ) - k)‖ := by nlinarith
    exact ⟨hP_gt, hlt, hquant, norm_pos_iff.mp (hP_pos.trans hlt)⟩
  refine ⟨hmain, fun k hk0 hknegK ↦ ?_⟩
  have hm_neg := hmain (-k) (neg_ne_zero.mpr hk0) (by omega)
  have hidx : (m : ℤ) - -k = (m : ℤ) + k := by omega
  have habs : (|((-k : ℤ) : ℝ)|) * ((|(2 * (m : ℤ) + (ν : ℤ)) - -k| : ℤ) : ℝ) =
      (|(k : ℝ)|) * ((|(2 * (m : ℤ) + (ν : ℤ)) + k| : ℤ) : ℝ) := by
    rw [Int.cast_neg, abs_neg, sub_neg_eq_add]
  rw [← hidx]
  exact ⟨habs ▸ hm_neg.2.2.1, hm_neg.2.2.2⟩

/-! ### Domain Fourier summability, Veliev–Duman identity, and resonant decomposition -/

/-- Fourier pairing $\int_0^1 q(x) y(x) e^{-i (2l + \nu) \pi x}\,dx$ of the potential-multiplied
representative $q \cdot y$ of $f \in \mathrm{dom}(L_{q,\varepsilon})$ against mode $l$. -/
def potentialModeInner (ν : ℕ) {q : ℝ → ℂ} {ε : ℂ}
    (f : (hillOperator q ε).domain) (l : ℤ) : ℂ :=
  ∫ x in Set.Icc (0 : ℝ) 1,
    q x * hillRep f x * Complex.exp (-Complex.I * ((2 * l + (ν : ℤ) : ℤ) : ℂ) * Real.pi * x)

theorem potentialModeInner_def (ν : ℕ) {q : ℝ → ℂ} {ε : ℂ}
    (f : (hillOperator q ε).domain) (l : ℤ) :
    potentialModeInner ν f l =
      ∫ x in Set.Icc (0 : ℝ) 1,
        q x * hillRep f x *
          Complex.exp (-Complex.I * ((2 * l + (ν : ℤ) : ℤ) : ℂ) * Real.pi * x) := by rfl

/-- Fourier Sturm–Liouville eigenvalue equation
$\Lambda_{l,\nu}(z) \langle e_{l,\nu}, \Psi \rangle =
\int_0^1 q(x) \Psi(x) e^{-i (2l + \nu) \pi x}\,dx$. -/
theorem eigenvalueShift_mul_inner_hillMode {ν : ℕ} {q : ℝ → ℂ} {z : ℂ}
    {Ψ : (hillOperator q ((-1 : ℂ) ^ ν)).domain}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume)
    (hΨ : hillOperator q ((-1 : ℂ) ^ ν) Ψ = z • (Ψ : HillSpace)) (l : ℤ) :
    eigenvalueShift ν z l * ⟪hillMode ν l, (Ψ : HillSpace)⟫_ℂ = potentialModeInner ν Ψ l := by
  have hibp := inner_hillMode_hillOperator_apply ν hq Ψ l
  rw [hΨ, inner_smul_right, ← unperturbedEigenvalue_def, ← potentialModeInner_def] at hibp
  rw [eigenvalueShift_def]
  linear_combination hibp

private lemma hasDerivAt_cexp_const (c : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) (c * Complex.exp (c * (x : ℂ))) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
  rw [mul_comm c (Complex.exp (c * (x : ℂ)))]
  exact hlin.cexp

private lemma summable_inv_two_mul_add_sq (ν : ℕ) :
    Summable (fun l : ℤ ↦
      if 2 * l + (ν : ℤ) = 0 then (0 : ℝ) else 1 / ((2 * l + (ν : ℤ) : ℝ) ^ 2)) := by
  let S : Finset ℤ := Finset.Icc (-(ν : ℤ)) (ν : ℤ)
  have hfin : Summable (fun l : ℤ ↦
      if l ∈ S then
        if 2 * l + (ν : ℤ) = 0 then (0 : ℝ) else 1 / ((2 * l + (ν : ℤ) : ℝ) ^ 2)
      else 0) :=
    summable_of_ne_finset_zero (s := S) fun l hl ↦ ite_eq_right_iff.mpr fun hc ↦ (hl hc).elim
  have hsq : Summable (fun l : ℤ ↦ 1 / (l : ℝ) ^ 2) :=
    (Real.summable_one_div_int_pow (p := 2)).mpr one_lt_two
  refine Summable.of_nonneg_of_le (fun l ↦ by split_ifs <;> positivity) (fun l ↦ ?_)
    (hfin.add hsq)
  by_cases hlS : l ∈ S
  · simp only [hlS, ↓reduceIte]
    linarith [show (0 : ℝ) ≤ 1 / (l : ℝ) ^ 2 by positivity]
  · simp only [hlS, ↓reduceIte, zero_add]
    split_ifs with h0
    · positivity
    · rw [Finset.mem_Icc, not_and_or] at hlS
      have habs : |l| ≤ |2 * l + (ν : ℤ)| := by
        rcases hlS with hlt | hgt
        · rw [abs_of_neg (by omega), abs_of_neg (by omega)]; omega
        · rw [abs_of_pos (by omega), abs_of_pos (by omega)]; omega
      have habs_r : |(l : ℝ)| ≤ |2 * (l : ℝ) + (ν : ℝ)| := by
        have hcast : ((|l| : ℤ) : ℝ) ≤ ((|2 * l + (ν : ℤ)| : ℤ) : ℝ) := Int.cast_le.mpr habs
        simpa only [Int.cast_abs, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
          Int.cast_natCast] using hcast
      have hl_ne : l ≠ 0 := by rcases hlS with hlt | hgt <;> omega
      have hsq_le : (l : ℝ) ^ 2 ≤ (2 * (l : ℝ) + (ν : ℝ)) ^ 2 := by
        rw [← sq_abs (l : ℝ), ← sq_abs (2 * (l : ℝ) + (ν : ℝ))]
        exact pow_le_pow_left₀ (abs_nonneg _) habs_r 2
      exact one_div_le_one_div_of_le (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hl_ne)) hsq_le

/-- Absolute summability $\sum_{l \in \mathbb{Z}} |\langle e_{l,\nu}, f \rangle| < \infty$ of the
Fourier coefficients of every element $f$ in the domain of `hillOperator q ((-1) ^ ν)`. -/
theorem summable_norm_inner_hillMode_domain {ν : ℕ} {q : ℝ → ℂ}
    (f : (hillOperator q ((-1 : ℂ) ^ ν)).domain) :
    Summable (fun l : ℤ ↦ ‖⟪hillMode ν l, (f : HillSpace)⟫_ℂ‖) := by
  have hcont_d : ContinuousOn (hillDerivRep f) (Icc (0 : ℝ) 1) := continuousOn_hillDerivRep f
  obtain ⟨Cd, hCd⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_d
  have hmemLp : MemLp (hillDerivRep f) 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
    MemLp.of_bound (hcont_d.aestronglyMeasurable measurableSet_Icc) Cd
      ((ae_restrict_mem measurableSet_Icc).mono hCd)
  set F' : HillSpace := hmemLp.toLp (hillDerivRep f)
  have hibp_coeff : ∀ l : ℤ, 2 * l + (ν : ℤ) ≠ 0 →
      ‖⟪hillMode ν l, (f : HillSpace)⟫_ℂ‖ =
        ‖⟪hillMode ν l, F'⟫_ℂ‖ / (|(2 * (l : ℝ) + (ν : ℝ))| * Real.pi) := fun l hl ↦ by
    set ω : ℂ := -Complex.I * ((2 * l + (ν : ℤ) : ℤ) : ℂ) * Real.pi
    have hω_ne : ω ≠ 0 :=
      mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Int.cast_ne_zero.mpr hl))
        (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
    let E : ℝ → ℂ := fun x ↦ Complex.exp (ω * (x : ℂ)) / ω
    have hE_ac : AbsolutelyContinuousOnInterval E 0 1 := by
      have hcoe : ContDiff ℝ 1 (fun x : ℝ ↦ (x : ℂ)) := Complex.ofRealCLM.contDiff
      have hcd : ContDiff ℝ 1 E := by fun_prop
      exact hcd.contDiffOn.absolutelyContinuousOnInterval
    have hE_deriv : ∀ᵐ x, x ∈ uIoc (0 : ℝ) 1 → HasDerivAt E (Complex.exp (ω * (x : ℂ))) x :=
      Eventually.of_forall fun x _ ↦ by
        convert (hasDerivAt_cexp_const ω x).div_const ω using 1
        exact (mul_div_cancel_left₀ _ hω_ne).symm
    have hy_deriv : ∀ᵐ x, x ∈ uIoc (0 : ℝ) 1 → HasDerivAt (hillRep f) (hillDerivRep f x) x := by
      simpa only [uIoc_of_le zero_le_one] using ae_hasDerivAt_hillRep f
    have hibp :=
      (absolutelyContinuousOnInterval_hillRep f).integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
        hE_ac hy_deriv hE_deriv
    have hE1 : E 1 = (-1 : ℂ) ^ ν / ω := by
      dsimp only [E, ω]
      have hexp1 : Complex.exp ((-Complex.I * ((2 * l + (ν : ℤ) : ℤ) : ℂ) * Real.pi) *
          ((1 : ℝ) : ℂ)) = starRingEnd ℂ (hillModeFun ν l 1) := by
        rw [hillModeFun_def, ← Complex.exp_conj]
        congr 1
        rw [map_mul, map_mul, map_mul, Complex.conj_I, map_intCast, Complex.conj_ofReal,
          Complex.conj_ofReal]
      rw [hexp1, hillModeFun_one_eval, map_pow, map_neg, map_one]
    have hE0 : E 0 = 1 / ω := by simp [E]
    have hsign : ((-1 : ℂ) ^ ν) * ((-1 : ℂ) ^ ν) = 1 := by rw [← mul_pow]; norm_num
    have hbnd : hillRep f 1 * E 1 - hillRep f 0 * E 0 = 0 := by
      rw [hillRep_one f, hE1, hE0]
      field_simp [hω_ne]
      linear_combination hillRep f 0 * hsign
    rw [hbnd, zero_sub] at hibp
    have hlhs : ⟪hillMode ν l, (f : HillSpace)⟫_ℂ =
        ∫ x in (0 : ℝ)..1, hillRep f x * Complex.exp (ω * (x : ℂ)) := by
      rw [inner_hillMode_left, intervalIntegral.integral_of_le zero_le_one,
        restrict_Ioc_eq_restrict_Icc]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_eq_hillRep f] with x hx
      rw [hx]
    have hrhs : (∫ x in (0 : ℝ)..1, hillDerivRep f x * E x) =
        (1 / ω) * ⟪hillMode ν l, F'⟫_ℂ := by
      rw [inner_hillMode_left, intervalIntegral.integral_of_le zero_le_one,
        restrict_Ioc_eq_restrict_Icc, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hmemLp.coeFn_toLp] with x hx
      rw [hx]; dsimp only [E, ω]; ring
    have heq : ⟪hillMode ν l, (f : HillSpace)⟫_ℂ = -(1 / ω) * ⟪hillMode ν l, F'⟫_ℂ := by
      rw [hlhs, hibp, hrhs, neg_mul]
    have hω_norm : ‖ω‖ = |(2 * (l : ℝ) + (ν : ℝ))| * Real.pi := by
      dsimp only [ω]
      have hcast : ((2 * l + (ν : ℤ) : ℤ) : ℂ) = (((2 * (l : ℝ) + (ν : ℝ)) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast]
      simp only [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    rw [heq, norm_mul, norm_neg, norm_div, norm_one, hω_norm, one_div_mul_eq_div]
  let g0 : ℤ → ℝ := fun l ↦
    if 2 * l + (ν : ℤ) = 0 then ‖⟪hillMode ν l, (f : HillSpace)⟫_ℂ‖ else 0
  have hg0 : Summable g0 :=
    summable_of_ne_finset_zero (s := {-((ν : ℤ) / 2)}) fun l hl ↦
      ite_eq_right_iff.mpr fun h0 ↦ (hl (Finset.mem_singleton.mpr (by omega))).elim
  have hmaj : Summable (fun l : ℤ ↦
      g0 l + ((1 / (2 * Real.pi ^ 2)) *
          (if 2 * l + (ν : ℤ) = 0 then (0 : ℝ) else 1 / ((2 * l + (ν : ℤ) : ℝ) ^ 2)) +
        (1 / 2) * ‖⟪hillMode ν l, F'⟫_ℂ‖ ^ 2)) :=
    hg0.add (((summable_inv_two_mul_add_sq ν).mul_left _).add
      ((hasSum_sq_inner_hillMode ν F').summable.mul_left _))
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun l ↦ ?_) hmaj
  by_cases hl : 2 * l + (ν : ℤ) = 0
  · dsimp only [g0]
    simp only [hl, ↓reduceIte, mul_zero, zero_add]
    linarith [sq_nonneg ‖⟪hillMode ν l, F'⟫_ℂ‖]
  · dsimp only [g0]
    simp only [hl, ↓reduceIte, zero_add, Int.cast_natCast]
    rw [hibp_coeff l hl]
    set a : ℝ := 1 / (|(2 * (l : ℝ) + (ν : ℝ))| * Real.pi)
    set b : ℝ := ‖⟪hillMode ν l, F'⟫_ℂ‖
    have ha2 : a ^ 2 =
        2 * ((1 / (2 * Real.pi ^ 2)) * (1 / ((2 * (l : ℝ) + (ν : ℝ)) ^ 2))) := by
      have hpi0 : Real.pi ≠ 0 := Real.pi_pos.ne'
      have h2l0 : 2 * (l : ℝ) + (ν : ℝ) ≠ 0 := by exact_mod_cast hl
      dsimp only [a]
      rw [one_div_pow, mul_pow, sq_abs]
      field_simp
    have hab : b / (|(2 * (l : ℝ) + (ν : ℝ))| * Real.pi) = a * b := by
      dsimp only [a]; ring
    rw [hab]
    nlinarith [sq_nonneg (a - b), ha2]

/-- Pointwise absolutely convergent Fourier series of the continuous representative `hillRep f` on
$[0, 1]$ for $f \in \mathrm{dom}(L_{q, (-1)^\nu})$. -/
theorem hasSum_inner_hillMode_mul_hillModeFun {ν : ℕ} {q : ℝ → ℂ}
    (f : (hillOperator q ((-1 : ℂ) ^ ν)).domain) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun n : ℤ ↦ ⟪hillMode ν n, (f : HillSpace)⟫_ℂ * hillModeFun ν n x) (hillRep f x) := by
  have hc_norm := summable_norm_inner_hillMode_domain f
  have hc_cont : Summable (fun n : ℤ ↦
      ⟪hillMode ν n, (f : HillSpace)⟫_ℂ • hillModeContinuous ν n) :=
    Summable.of_norm_bounded hc_norm fun n ↦ by
      rw [norm_smul, norm_hillModeContinuous, mul_one]
  set S_c : C(Set.Icc (0 : ℝ) 1, ℂ) :=
    ∑' n : ℤ, ⟪hillMode ν n, (f : HillSpace)⟫_ℂ • hillModeContinuous ν n
  have hS_L2 : HasSum (fun n : ℤ ↦ ⟪hillMode ν n, (f : HillSpace)⟫_ℂ • hillMode ν n)
      (continuousToHillSpace S_c) := by
    simpa only [map_smul, continuousToHillSpace_hillModeContinuous] using
      hc_cont.hasSum.mapL continuousToHillSpace
  have hf_L2 : HasSum (fun n : ℤ ↦ ⟪hillMode ν n, (f : HillSpace)⟫_ℂ • hillMode ν n)
      (f : HillSpace) := by
    simpa only [hillModeBasis_repr_apply, hillModeBasis_apply] using
      (hillModeBasis ν).hasSum_repr (f : HillSpace)
  have heq_L2 : continuousToHillSpace S_c = (f : HillSpace) := hS_L2.unique hf_L2
  have hae : (fun t : ℝ ↦ S_c (Set.projIcc 0 1 zero_le_one t)) =ᵐ[
      volume.restrict (Icc (0 : ℝ) 1)] hillRep f := by
    filter_upwards [coeFn_continuousToHillSpace S_c, coeFn_eq_hillRep f] with t ht₁ ht₂
    rw [← ht₁, heq_L2, ht₂]
  have heqOn := Measure.eqOn_Icc_of_ae_eq volume zero_ne_one hae
    (S_c.continuous.comp continuous_projIcc).continuousOn (continuousOn_hillRep f)
  have hx_eq : S_c ⟨x, hx⟩ = hillRep f x := by
    simpa only [Set.projIcc_of_mem zero_le_one hx] using heqOn hx
  rw [← hx_eq]
  simpa only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, hillModeContinuous_apply,
    smul_eq_mul] using hc_cont.hasSum.mapL (ContinuousMap.evalCLM ℂ ⟨x, hx⟩)

/-- Pointwise series formula for `hillRep f x` on $[0, 1]$ for
$f \in \mathrm{dom}(L_{q, (-1)^\nu})$. -/
theorem hillRep_eq_tsum_inner_hillMode {ν : ℕ} {q : ℝ → ℂ}
    (f : (hillOperator q ((-1 : ℂ) ^ ν)).domain) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    hillRep f x = ∑' n : ℤ, ⟪hillMode ν n, (f : HillSpace)⟫_ℂ * hillModeFun ν n x :=
  (hasSum_inner_hillMode_mul_hillModeFun f hx).tsum_eq.symm

/-- **Veliev–Duman Fourier convolution expansion** (Eq. (13)): for $q \in L^1([0, 1])$ and
$f \in \mathrm{dom}(L_{q, (-1)^\nu})$,
$\int_0^1 q(x) y(x) e^{-i (2l + \nu) \pi x}\,dx =
\sum_{m_1 \in \mathbb{Z}} q_{m_1} \langle e_{l - m_1, \nu}, f \rangle$. -/
theorem hasSum_potentialModeInner {ν : ℕ} {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume)
    (f : (hillOperator q ((-1 : ℂ) ^ ν)).domain) (l : ℤ) :
    HasSum (fun m₁ : ℤ ↦ potentialFourierCoeff q m₁ * ⟪hillMode ν (l - m₁), (f : HillSpace)⟫_ℂ)
      (potentialModeInner ν f l) := by
  let c : ℤ → ℂ := fun n ↦ ⟪hillMode ν n, (f : HillSpace)⟫_ℂ
  let e_conj : ℝ → ℂ :=
    fun x ↦ Complex.exp (-Complex.I * ((2 * l + (ν : ℤ) : ℤ) : ℂ) * Real.pi * x)
  let F : ℤ → ℝ → ℂ := fun m₁ x ↦ q x * (c (l - m₁) * hillModeFun ν (l - m₁) x) * e_conj x
  let bound : ℤ → ℝ → ℝ := fun m₁ x ↦ ‖q x‖ * ‖c (l - m₁)‖
  have hc_shift : Summable (fun m₁ : ℤ ↦ ‖c (l - m₁)‖) :=
    (Equiv.subLeft l).summable_iff.mpr (summable_norm_inner_hillMode_domain f)
  have hcoe : Continuous (fun x : ℝ ↦ (x : ℂ)) := Complex.continuous_ofReal
  have he_cont : Continuous e_conj := by dsimp only [e_conj]; fun_prop
  have hF_meas : ∀ m₁ : ℤ, AEStronglyMeasurable (F m₁) (volume.restrict (Icc (0 : ℝ) 1)) :=
    fun m₁ ↦ ((hq.aestronglyMeasurable.mul
      (continuous_const.mul (continuous_hillModeFun ν (l - m₁))).aestronglyMeasurable).mul
      he_cont.aestronglyMeasurable)
  have he_norm : ∀ x : ℝ, ‖e_conj x‖ = 1 := fun x ↦ by
    dsimp only [e_conj]
    have h : -Complex.I * ((2 * l + (ν : ℤ) : ℤ) : ℂ) * Real.pi * x =
        ((-(2 * (l : ℝ) + (ν : ℝ)) * Real.pi * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h]
    exact Complex.norm_exp_ofReal_mul_I _
  have hF_le : ∀ m₁ : ℤ, ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), ‖F m₁ x‖ ≤ bound m₁ x :=
    fun m₁ ↦ Eventually.of_forall fun x ↦ by
      dsimp only [F, bound]
      rw [norm_mul, norm_mul, norm_mul, norm_hillModeFun, he_norm, mul_one, mul_one]
  have hbound_sum : ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), Summable (fun m₁ ↦ bound m₁ x) :=
    Eventually.of_forall fun x ↦ hc_shift.mul_left ‖q x‖
  have hbound_int :
      Integrable (fun x ↦ ∑' m₁ : ℤ, bound m₁ x) (volume.restrict (Icc (0 : ℝ) 1)) := by
    have heq : (fun x ↦ ∑' m₁ : ℤ, bound m₁ x) =
        fun x ↦ ‖q x‖ * ∑' m₁ : ℤ, ‖c (l - m₁)‖ := by
      ext x; exact tsum_mul_left
    rw [heq]
    exact hq.norm.mul_const _
  have hF_hasSum : ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)),
      HasSum (fun m₁ : ℤ ↦ F m₁ x) (q x * hillRep f x * e_conj x) := by
    refine (ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ ?_
    have hs1 := (Equiv.subLeft l).hasSum_iff.mpr (hasSum_inner_hillMode_mul_hillModeFun f hx)
    exact (hs1.mul_left (q x)).mul_right (e_conj x)
  have hdct := hasSum_integral_of_dominated_convergence bound hF_meas hF_le hbound_sum
    hbound_int hF_hasSum
  rw [← potentialModeInner_def] at hdct
  refine hdct.congr_fun fun m₁ ↦ ?_
  have hterm : ∀ x : ℝ,
      F m₁ x = c (l - m₁) * (q x * Complex.exp (-Complex.I * 2 * (m₁ : ℂ) * Real.pi * x)) :=
    fun x ↦ by
      dsimp only [F, e_conj]
      have hexp : hillModeFun ν (l - m₁) x *
          Complex.exp (-Complex.I * ((2 * l + (ν : ℤ) : ℤ) : ℂ) * Real.pi * x) =
          Complex.exp (-Complex.I * 2 * (m₁ : ℂ) * Real.pi * x) := by
        rw [hillModeFun_def, ← Complex.exp_add]
        congr 1; push_cast; ring
      calc
        q x * (c (l - m₁) * hillModeFun ν (l - m₁) x) *
            Complex.exp (-Complex.I * ((2 * l + (ν : ℤ) : ℤ) : ℂ) * Real.pi * x) =
            c (l - m₁) * q x * (hillModeFun ν (l - m₁) x *
              Complex.exp (-Complex.I * ((2 * l + (ν : ℤ) : ℤ) : ℂ) * Real.pi * x)) := by ring
        _ = c (l - m₁) * (q x * Complex.exp (-Complex.I * 2 * (m₁ : ℂ) * Real.pi * x)) := by
            rw [hexp, mul_assoc]
  simp_rw [hterm]
  rw [integral_const_mul, ← potentialFourierCoeff_eq_setIntegral, mul_comm]

/-- Series identity for `potentialModeInner ν f l`. -/
theorem potentialModeInner_eq_tsum {ν : ℕ} {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume)
    (f : (hillOperator q ((-1 : ℂ) ^ ν)).domain) (l : ℤ) :
    potentialModeInner ν f l =
      ∑' m₁ : ℤ, potentialFourierCoeff q m₁ * ⟪hillMode ν (l - m₁), (f : HillSpace)⟫_ℂ :=
  (hasSum_potentialModeInner hq f l).tsum_eq.symm

/-- Uniform convolution upper bound
$\|\mathrm{potentialModeInner}\,\nu\,f\,l\| \le M \sum_n |\langle e_{n,\nu}, f\rangle|$. -/
theorem norm_potentialModeInner_le_sup_mul_tsum {ν : ℕ} {q : ℝ → ℂ}
    (hq : IntegrableOn q (Icc (0 : ℝ) 1) volume)
    (f : (hillOperator q ((-1 : ℂ) ^ ν)).domain) (l : ℤ) :
    ‖potentialModeInner ν f l‖ ≤
      potentialFourierSup q * ∑' n : ℤ, ‖⟪hillMode ν n, (f : HillSpace)⟫_ℂ‖ := by
  rw [potentialModeInner_eq_tsum hq f l]
  have hc_shift : Summable (fun m₁ : ℤ ↦ ‖⟪hillMode ν (l - m₁), (f : HillSpace)⟫_ℂ‖) :=
    (Equiv.subLeft l).summable_iff.mpr (summable_norm_inner_hillMode_domain f)
  have hterm_norm : Summable (fun m₁ : ℤ ↦
      ‖potentialFourierCoeff q m₁ * ⟪hillMode ν (l - m₁), (f : HillSpace)⟫_ℂ‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun m₁ ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (norm_potentialFourierCoeff_le_sup hq m₁) (norm_nonneg _))
      (hc_shift.mul_left (potentialFourierSup q))
  calc
    ‖∑' m₁ : ℤ, potentialFourierCoeff q m₁ * ⟪hillMode ν (l - m₁), (f : HillSpace)⟫_ℂ‖ ≤
        ∑' m₁ : ℤ, potentialFourierSup q * ‖⟪hillMode ν (l - m₁), (f : HillSpace)⟫_ℂ‖ :=
      (norm_tsum_le_tsum_norm hterm_norm).trans
        (hterm_norm.tsum_le_tsum (fun m₁ ↦ by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (norm_potentialFourierCoeff_le_sup hq m₁)
            (norm_nonneg _)) (hc_shift.mul_left _))
    _ = potentialFourierSup q * ∑' n : ℤ, ‖⟪hillMode ν n, (f : HillSpace)⟫_ℂ‖ := by
      rw [tsum_mul_left]
      exact congrArg (potentialFourierSup q * ·)
        ((Equiv.subLeft l).tsum_eq (fun n : ℤ ↦ ‖⟪hillMode ν n, (f : HillSpace)⟫_ℂ‖))

private lemma log_le_eight_eighth_root {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 8 * Real.sqrt (Real.sqrt (Real.sqrt x)) ∧
      1 ≤ Real.sqrt (Real.sqrt (Real.sqrt x)) ∧
      Real.sqrt (Real.sqrt (Real.sqrt x)) ^ 8 = x := by
  set r₁ := Real.sqrt x
  set r₂ := Real.sqrt r₁
  set s := Real.sqrt r₂
  have hr₁_ge : 1 ≤ r₁ := Real.one_le_sqrt.mpr hx
  have hr₂_ge : 1 ≤ r₂ := Real.one_le_sqrt.mpr hr₁_ge
  have hs_ge : 1 ≤ s := Real.one_le_sqrt.mpr hr₂_ge
  have hs8 : s ^ 8 = x := by
    calc s ^ 8 = ((s ^ 2) ^ 2) ^ 2 := by ring
      _ = x := by
        rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
  have hlog : Real.log x ≤ 8 * s := by
    rw [← hs8, Real.log_pow]
    have h1 := Real.log_le_sub_one_of_pos (show 0 < s by linarith)
    push_cast; linarith
  exact ⟨hlog, hs_ge, hs8⟩

private lemma log_div_le_eight_div_sqrt {x : ℝ} (hx : 1 ≤ x) :
    Real.log x / x ≤ 8 / Real.sqrt x := by
  obtain ⟨hlog, hs1, hs8⟩ := log_le_eight_eighth_root hx
  set s := Real.sqrt (Real.sqrt (Real.sqrt x))
  have hs_pos : 0 < s := by linarith
  have hs4 : s ^ 4 = Real.sqrt x := by
    calc s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ = Real.sqrt x := by
        rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (Real.sqrt_nonneg _)]
  calc
    Real.log x / x ≤ (8 * s) / s ^ 8 := by
      rw [hs8]; exact div_le_div_of_nonneg_right hlog (by linarith)
    _ = 8 / s ^ 7 := by have hs0 : s ≠ 0 := hs_pos.ne'; field_simp
    _ ≤ 8 / s ^ 4 :=
      div_le_div_of_nonneg_left (by norm_num) (pow_pos hs_pos 4) (pow_le_pow_right₀ hs1 (by omega))
    _ = 8 / Real.sqrt x := by rw [hs4]

private lemma log_cube_div_le_const {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ^ 3 / x ≤ 512 := by
  obtain ⟨hlog, hs1, hs8⟩ := log_le_eight_eighth_root hx
  set s := Real.sqrt (Real.sqrt (Real.sqrt x))
  have hcube : Real.log x ^ 3 ≤ (8 * s) ^ 3 := pow_le_pow_left₀ (Real.log_nonneg hx) hlog 3
  have hs38 : s ^ 3 ≤ s ^ 8 := pow_le_pow_right₀ hs1 (by omega)
  rw [div_le_iff₀ (by linarith)]
  calc
    Real.log x ^ 3 ≤ 512 * s ^ 3 := by linarith [show (8 * s) ^ 3 = 512 * s ^ 3 by ring]
    _ ≤ 512 * s ^ 8 := by gcongr
    _ = 512 * x := by rw [hs8]

/-- **Uniform Veliev–Duman bound** (Eq. (14)): for $\nu \in \mathbb{N}$, $q \in L^1([0, 1])$,
and $R \in \mathbb{R}$, every normalized high-frequency eigenpair $(z, \Psi)$ with
$|z - \mu_{m,\nu}| \le R$ satisfies
$|\int_0^1 q(x) \Psi(x) e^{-i (2l + \nu) \pi x}\,dx| \le \frac{29}{10} M \le 3 M$ uniformly in
$l \in \mathbb{Z}$. -/
theorem exists_norm_potentialModeInner_le (ν : ℕ) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) (R : ℝ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ m : ℕ, N ≤ m → ∀ z : ℂ,
      ‖z - unperturbedEigenvalue ν (m : ℤ)‖ ≤ R →
      ∀ Ψ : (hillOperator q ((-1 : ℂ) ^ ν)).domain,
        hillOperator q ((-1 : ℂ) ^ ν) Ψ = z • (Ψ : HillSpace) →
        ‖(Ψ : HillSpace)‖ = 1 →
        ∀ l : ℤ,
          ‖potentialModeInner ν Ψ l‖ ≤ (29 / 10 : ℝ) * potentialFourierSup q ∧
            ‖potentialModeInner ν Ψ l‖ ≤ 3 * potentialFourierSup q := by
  obtain ⟨N₀, hN₀, hsep⟩ := exists_eigenvalueShift_separation ν R
  obtain ⟨C₀, hC₀, hharm⟩ := exists_tsum_inv_natAbs_mul_sub_le
  set M : ℝ := potentialFourierSup q
  have hM_nn : 0 ≤ M := potentialFourierSup_nonneg q
  set B : ℝ := 16 * M * C₀ / (2 * Real.pi ^ 2)
  have hB_nn : 0 ≤ B := by positivity
  refine ⟨max N₀ (Nat.ceil ((4 * B) ^ 2) + 1), by omega, fun m hm z hz Ψ hΨ hnorm l ↦ ?_⟩
  have hmN₀ : N₀ ≤ m := (le_max_left _ _).trans hm
  have hm_B : Nat.ceil ((4 * B) ^ 2) + 1 ≤ m := (le_max_right _ _).trans hm
  have hm1 : 1 ≤ m := hN₀.trans hmN₀
  let c : ℤ → ℂ := fun n ↦ ⟪hillMode ν n, (Ψ : HillSpace)⟫_ℂ
  have hc_sum : Summable (fun n : ℤ ↦ ‖c n‖) := summable_norm_inner_hillMode_domain Ψ
  set S : ℝ := ∑' n : ℤ, ‖c n‖
  have hS_nn : 0 ≤ S := tsum_nonneg fun _ ↦ norm_nonneg _
  set K : ℕ := 2 * m + ν
  have hK1 : 1 ≤ K := by omega
  have hK_int : (K : ℤ) = 2 * (m : ℤ) + (ν : ℤ) := by omega
  have hm_ne_neg : (m : ℤ) ≠ -(m : ℤ) - (ν : ℤ) := by omega
  have hres_le : ‖c (m : ℤ)‖ + ‖c (-(m : ℤ) - (ν : ℤ))‖ ≤ 3 / 2 := by
    classical
    let A : Finset ℤ := {(m : ℤ), -(m : ℤ) - (ν : ℤ)}
    have hsq_le := sum_le_hasSum A (fun _ _ ↦ sq_nonneg _)
      (hasSum_sq_inner_hillMode ν (Ψ : HillSpace))
    rw [Finset.sum_pair hm_ne_neg, hnorm, one_pow] at hsq_le
    change ‖c (m : ℤ)‖ ^ 2 + ‖c (-(m : ℤ) - (ν : ℤ))‖ ^ 2 ≤ 1 at hsq_le
    nlinarith [sq_nonneg (‖c (m : ℤ)‖ - ‖c (-(m : ℤ) - (ν : ℤ))‖),
      norm_nonneg (c (m : ℤ)), norm_nonneg (c (-(m : ℤ) - (ν : ℤ)))]
  let g₁ : ℤ → ℝ := fun n ↦ if n = (m : ℤ) then ‖c (m : ℤ)‖ else 0
  let g₂ : ℤ → ℝ := fun n ↦
    if n = -(m : ℤ) - (ν : ℤ) then ‖c (-(m : ℤ) - (ν : ℤ))‖ else 0
  let r : ℤ → ℝ := fun n ↦ if n = (m : ℤ) ∨ n = -(m : ℤ) - (ν : ℤ) then 0 else ‖c n‖
  have hg₁ : Summable g₁ := summable_of_ne_finset_zero (s := {(m : ℤ)}) fun n hn ↦
    ite_eq_right_iff.mpr fun hc ↦ (Finset.notMem_singleton.mp hn hc).elim
  have hg₂ : Summable g₂ := summable_of_ne_finset_zero (s := {-(m : ℤ) - (ν : ℤ)}) fun n hn ↦
    ite_eq_right_iff.mpr fun hc ↦ (Finset.notMem_singleton.mp hn hc).elim
  have hdecomp : ∀ n : ℤ, ‖c n‖ = g₁ n + g₂ n + r n := fun n ↦ by
    dsimp only [g₁, g₂, r]
    by_cases h1 : n = (m : ℤ)
    · subst h1; simp [hm_ne_neg]
    · by_cases h2 : n = -(m : ℤ) - (ν : ℤ)
      · subst h2; simp [hm_ne_neg.symm]
      · simp [h1, h2]
  have hr_sum : Summable r := by
    have heq : r = fun n ↦ ‖c n‖ - g₁ n - g₂ n := by ext n; linarith [hdecomp n]
    rw [heq]; exact (hc_sum.sub hg₁).sub hg₂
  have hS_split : S = ‖c (m : ℤ)‖ + ‖c (-(m : ℤ) - (ν : ℤ))‖ + ∑' n : ℤ, r n := by
    change (∑' n : ℤ, ‖c n‖) = _
    rw [tsum_congr hdecomp, (hg₁.add hg₂).tsum_add hr_sum, hg₁.tsum_add hg₂,
      tsum_ite_eq, tsum_ite_eq]
  have hr_le : (∑' n : ℤ, r n) ≤ (1 / 4) * S := by
    rw [← (Equiv.subLeft (m : ℤ)).tsum_eq]
    have hr_shift : Summable (fun k : ℤ ↦ r ((m : ℤ) - k)) :=
      (Equiv.subLeft (m : ℤ)).summable_iff.mpr hr_sum
    have hdom := (summable_inv_natAbs_mul_sub (K : ℤ)).mul_left (M * S / (2 * Real.pi ^ 2))
    have hpt : ∀ k : ℤ, r ((m : ℤ) - k) ≤
        (M * S / (2 * Real.pi ^ 2)) *
          (if k = 0 ∨ k = (K : ℤ) then (0 : ℝ) else 1 / ((|k| : ℝ) * |(K : ℤ) - k|)) :=
      fun k ↦ by
        dsimp only [r]
        have hiff : ((m : ℤ) - k = (m : ℤ) ∨ (m : ℤ) - k = -(m : ℤ) - (ν : ℤ)) ↔
            (k = 0 ∨ k = (K : ℤ)) := by omega
        rw [if_congr hiff rfl rfl]
        split_ifs with hk
        · simp
        · push Not at hk
          have hsep_k := (hsep m hmN₀ z hz).1 k hk.1 (by rw [← hK_int]; exact hk.2)
          have hm1_eq := eigenvalueShift_mul_inner_hillMode hq hΨ ((m : ℤ) - k)
          have hck_eq : ‖c ((m : ℤ) - k)‖ =
              ‖potentialModeInner ν Ψ ((m : ℤ) - k)‖ /
                ‖eigenvalueShift ν z ((m : ℤ) - k)‖ := by
            have hnorm_eq := congrArg Norm.norm hm1_eq
            rw [norm_mul] at hnorm_eq
            exact eq_div_of_mul_eq (norm_ne_zero_iff.mpr hsep_k.2.2.2)
              (by rw [mul_comm]; exact hnorm_eq)
          rw [hck_eq]
          have hnum := norm_potentialModeInner_le_sup_mul_tsum hq Ψ ((m : ℤ) - k)
          have hden_pos : 0 < 2 * Real.pi ^ 2 * ((|k| : ℝ) * |(K : ℤ) - k|) := by
            have hk_abs : 0 < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk.1)
            have hKk_abs : 0 < ((|(K : ℤ) - k| : ℤ) : ℝ) :=
              Int.cast_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr hk.2.symm))
            positivity
          have hden_le : 2 * Real.pi ^ 2 * ((|k| : ℝ) * |(K : ℤ) - k|) ≤
              ‖eigenvalueShift ν z ((m : ℤ) - k)‖ := by
            simpa only [hK_int] using hsep_k.2.2.1
          exact (div_le_div₀ (mul_nonneg hM_nn hS_nn) hnum hden_pos hden_le).trans_eq (by ring)
    have htsum_le := hr_shift.tsum_le_tsum hpt hdom
    rw [tsum_mul_left] at htsum_le
    have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) K]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hsqrt_m_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hlog_bound : Real.log ((K : ℝ) + 2) / (K : ℝ) ≤ 16 / Real.sqrt (m : ℝ) := by
      have hK_ge2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 2 ≤ K by omega)
      have h1 : Real.log ((K : ℝ) + 2) / (K : ℝ) ≤
          2 * (Real.log ((K : ℝ) + 2) / ((K : ℝ) + 2)) := by
        rw [mul_div_assoc', le_div_iff₀ (by positivity), div_mul_eq_mul_div,
          div_le_iff₀ (by positivity)]
        nlinarith [Real.log_nonneg hK_ge1]
      have h2 := log_div_le_eight_div_sqrt hK_ge1
      have h3 : Real.sqrt (m : ℝ) ≤ Real.sqrt ((K : ℝ) + 2) :=
        Real.sqrt_le_sqrt (by exact_mod_cast (show m ≤ K + 2 by omega))
      calc
        Real.log ((K : ℝ) + 2) / (K : ℝ) ≤ 2 * (8 / Real.sqrt ((K : ℝ) + 2)) := by linarith
        _ = 16 / Real.sqrt ((K : ℝ) + 2) := by ring
        _ ≤ 16 / Real.sqrt (m : ℝ) := div_le_div_of_nonneg_left (by norm_num) hsqrt_m_pos h3
    have hB_div : B / Real.sqrt (m : ℝ) ≤ 1 / 4 := by
      have hm_gt : (4 * B) ^ 2 < (m : ℝ) :=
        lt_of_le_of_lt (Nat.le_ceil _)
          (by exact_mod_cast (show Nat.ceil ((4 * B) ^ 2) < m by omega))
      have h4B : 4 * B ≤ Real.sqrt (m : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * B)]
        exact Real.sqrt_le_sqrt hm_gt.le
      rw [div_le_iff₀ hsqrt_m_pos]; linarith
    calc
      (∑' k : ℤ, r ((m : ℤ) - k))
          ≤ (M * S / (2 * Real.pi ^ 2)) * (C₀ * Real.log ((K : ℝ) + 2) / (K : ℝ)) :=
        htsum_le.trans (mul_le_mul_of_nonneg_left (hharm K hK1) (by positivity))
      _ = (M * C₀ / (2 * Real.pi ^ 2)) * (Real.log ((K : ℝ) + 2) / (K : ℝ)) * S := by ring
      _ ≤ (M * C₀ / (2 * Real.pi ^ 2)) * (16 / Real.sqrt (m : ℝ)) * S :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlog_bound (by positivity)) hS_nn
      _ = (B / Real.sqrt (m : ℝ)) * S := by dsimp only [B]; ring
      _ ≤ (1 / 4) * S := mul_le_mul_of_nonneg_right hB_div hS_nn
  have hS_le : S ≤ 2 := by linarith
  have hpot_le : ‖potentialModeInner ν Ψ l‖ ≤ 2 * M := by
    calc
      ‖potentialModeInner ν Ψ l‖ ≤ M * S := norm_potentialModeInner_le_sup_mul_tsum hq Ψ l
      _ ≤ M * 2 := mul_le_mul_of_nonneg_left hS_le hM_nn
      _ = 2 * M := mul_comm M 2
  exact ⟨by linarith, by linarith⟩

/-- Strict Veliev–Duman bound $|\int_0^1 q(x) \Psi(x) e^{-i (2l + \nu) \pi x}\,dx| < 3 M$
(`main.tex` Eq. (14)) whenever $M = \sup_{k \in \mathbb{Z}} |q_k| > 0$. -/
theorem exists_norm_potentialModeInner_lt (ν : ℕ) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) (hM : 0 < potentialFourierSup q) (R : ℝ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ m : ℕ, N ≤ m → ∀ z : ℂ,
      ‖z - unperturbedEigenvalue ν (m : ℤ)‖ ≤ R →
      ∀ Ψ : (hillOperator q ((-1 : ℂ) ^ ν)).domain,
        hillOperator q ((-1 : ℂ) ^ ν) Ψ = z • (Ψ : HillSpace) →
        ‖(Ψ : HillSpace)‖ = 1 →
        ∀ l : ℤ, ‖potentialModeInner ν Ψ l‖ < 3 * potentialFourierSup q := by
  obtain ⟨N, hN1, hbnd⟩ := exists_norm_potentialModeInner_le ν hq R
  exact ⟨N, hN1, fun m hm z hz Ψ hΨ hnorm l ↦
    by linarith [(hbnd m hm z hz Ψ hΨ hnorm l).1]⟩

private lemma inner_hillMode_ite (ν : ℕ) (a b : ℤ) :
    ⟪hillMode ν a, hillMode ν b⟫_ℂ = if a = b then 1 else 0 := by
  rw [← hillModeBasis_apply ν a, ← hillModeBasis_apply ν b]
  exact orthonormal_iff_ite.mp (hillModeBasis ν).orthonormal a b

/-- **Resonant-pair Parseval decomposition** (Eqs. (28)–(29)): for normalized
eigenpairs $(z, \Psi)$ with $|z - \mu_{m,\nu}| \le R$, the projection remainder
$h = \Psi - u e_{m,\nu} - v e_{-m-\nu,\nu}$ is orthogonal to both resonant modes and satisfies
$\|h\|_{L^2} \le C / m$ and $||u|^2 + |v|^2 - 1| \le C / m^2$. -/
theorem exists_eigenfunction_mode_decomposition (ν : ℕ) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) (R : ℝ) :
    ∃ N : ℕ, ∃ C > 0, 1 ≤ N ∧ ∀ m : ℕ, N ≤ m → ∀ z : ℂ,
      ‖z - unperturbedEigenvalue ν (m : ℤ)‖ ≤ R →
      ∀ Ψ : (hillOperator q ((-1 : ℂ) ^ ν)).domain,
        hillOperator q ((-1 : ℂ) ^ ν) Ψ = z • (Ψ : HillSpace) →
        ‖(Ψ : HillSpace)‖ = 1 →
        let u : ℂ := ⟪hillMode ν (m : ℤ), (Ψ : HillSpace)⟫_ℂ
        let v : ℂ := ⟪hillMode ν (-(m : ℤ) - (ν : ℤ)), (Ψ : HillSpace)⟫_ℂ
        let h : HillSpace :=
          (Ψ : HillSpace) - u • hillMode ν (m : ℤ) - v • hillMode ν (-(m : ℤ) - (ν : ℤ))
        ⟪hillMode ν (m : ℤ), h⟫_ℂ = 0 ∧
          ⟪hillMode ν (-(m : ℤ) - (ν : ℤ)), h⟫_ℂ = 0 ∧
          ‖h‖ ≤ C / (m : ℝ) ∧
          |‖u‖ ^ 2 + ‖v‖ ^ 2 - 1| ≤ C / (m : ℝ) ^ 2 := by
  obtain ⟨N₁, hN₁, hsep⟩ := exists_eigenvalueShift_separation ν R
  obtain ⟨N₂, _, hpot⟩ := exists_norm_potentialModeInner_le ν hq R
  obtain ⟨C₂, hC₂, hsq_conv⟩ := exists_tsum_inv_sq_mul_sub_sq_le
  set M : ℝ := potentialFourierSup q
  set A : ℝ := (3 * M / (2 * Real.pi ^ 2)) ^ 2 * C₂ + 1
  have hA_pos : 0 < A := by positivity
  set C : ℝ := max (Real.sqrt A) A
  refine ⟨max N₁ N₂, C, lt_of_lt_of_le (Real.sqrt_pos.mpr hA_pos) (le_max_left _ _),
    hN₁.trans (le_max_left _ _), fun m hm z hz Ψ hΨ hnorm ↦ ?_⟩
  have hmN₁ : N₁ ≤ m := (le_max_left _ _).trans hm
  have hmN₂ : N₂ ≤ m := (le_max_right _ _).trans hm
  have hm1 : 1 ≤ m := hN₁.trans hmN₁
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  set K : ℕ := 2 * m + ν
  have hK1 : 1 ≤ K := by omega
  have hK_int : (K : ℤ) = 2 * (m : ℤ) + (ν : ℤ) := by omega
  have hm_ne_neg : (m : ℤ) ≠ -(m : ℤ) - (ν : ℤ) := by omega
  intro u v h
  have hh_inner : ∀ l : ℤ,
      ⟪hillMode ν l, h⟫_ℂ =
        if l = (m : ℤ) ∨ l = -(m : ℤ) - (ν : ℤ) then 0
        else ⟪hillMode ν l, (Ψ : HillSpace)⟫_ℂ := fun l ↦ by
    dsimp only [h, u, v]
    rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
      inner_hillMode_ite, inner_hillMode_ite]
    by_cases h1 : l = (m : ℤ)
    · subst h1; simp [hm_ne_neg]
    · by_cases h2 : l = -(m : ℤ) - (ν : ℤ)
      · subst h2; simp [hm_ne_neg.symm]
      · simp [h1, h2]
  have horth_m : ⟪hillMode ν (m : ℤ), h⟫_ℂ = 0 := by rw [hh_inner]; simp
  have horth_neg : ⟪hillMode ν (-(m : ℤ) - (ν : ℤ)), h⟫_ℂ = 0 := by rw [hh_inner]; simp
  have hh_sq : ‖h‖ ^ 2 ≤ A / (m : ℝ) ^ 2 := by
    rw [← (hasSum_sq_inner_hillMode ν h).tsum_eq, ← (Equiv.subLeft (m : ℤ)).tsum_eq]
    have hsum_h : Summable (fun k : ℤ ↦ ‖⟪hillMode ν ((m : ℤ) - k), h⟫_ℂ‖ ^ 2) :=
      (Equiv.subLeft (m : ℤ)).summable_iff.mpr (hasSum_sq_inner_hillMode ν h).summable
    have hdom := (summable_inv_sq_mul_sub_sq (K : ℤ)).mul_left ((3 * M / (2 * Real.pi ^ 2)) ^ 2)
    have hpt : ∀ k : ℤ, ‖⟪hillMode ν ((m : ℤ) - k), h⟫_ℂ‖ ^ 2 ≤
        ((3 * M / (2 * Real.pi ^ 2)) ^ 2) *
          (if k = 0 ∨ k = (K : ℤ) then (0 : ℝ)
            else 1 / (((k : ℝ) ^ 2) * (((K : ℤ) - k : ℝ) ^ 2))) := fun k ↦ by
      rw [hh_inner]
      have hiff : ((m : ℤ) - k = (m : ℤ) ∨ (m : ℤ) - k = -(m : ℤ) - (ν : ℤ)) ↔
          (k = 0 ∨ k = (K : ℤ)) := by omega
      rw [if_congr hiff rfl rfl]
      split_ifs with hk
      · simp
      · push Not at hk
        have hsep_k := (hsep m hmN₁ z hz).1 k hk.1 (by rw [← hK_int]; exact hk.2)
        have hm1_eq := eigenvalueShift_mul_inner_hillMode hq hΨ ((m : ℤ) - k)
        have hck_eq : ‖⟪hillMode ν ((m : ℤ) - k), (Ψ : HillSpace)⟫_ℂ‖ =
            ‖potentialModeInner ν Ψ ((m : ℤ) - k)‖ /
              ‖eigenvalueShift ν z ((m : ℤ) - k)‖ := by
          have hnorm_eq := congrArg Norm.norm hm1_eq
          rw [norm_mul] at hnorm_eq
          exact eq_div_of_mul_eq (norm_ne_zero_iff.mpr hsep_k.2.2.2)
            (by rw [mul_comm]; exact hnorm_eq)
        have hnum := (hpot m hmN₂ z hz Ψ hΨ hnorm ((m : ℤ) - k)).2
        have hden_pos : 0 < 2 * Real.pi ^ 2 * ((|k| : ℝ) * |(K : ℤ) - k|) := by
          have hk_abs : 0 < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk.1)
          have hKk_abs : 0 < ((|(K : ℤ) - k| : ℤ) : ℝ) :=
            Int.cast_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr hk.2.symm))
          positivity
        have hden_le : 2 * Real.pi ^ 2 * ((|k| : ℝ) * |(K : ℤ) - k|) ≤
            ‖eigenvalueShift ν z ((m : ℤ) - k)‖ := by
          simpa only [hK_int] using hsep_k.2.2.1
        have hdiv_le : ‖⟪hillMode ν ((m : ℤ) - k), (Ψ : HillSpace)⟫_ℂ‖ ≤
            (3 * M / (2 * Real.pi ^ 2)) * (1 / ((|k| : ℝ) * |(K : ℤ) - k|)) := by
          rw [hck_eq]
          exact (div_le_div₀ (mul_nonneg (by norm_num) (potentialFourierSup_nonneg q))
            hnum hden_pos hden_le).trans_eq (by ring)
        have hsq_abs : ((|k| : ℝ) * |(K : ℤ) - k|) ^ 2 =
            ((k : ℝ) ^ 2) * (((K : ℤ) - k : ℝ) ^ 2) := by
          rw [Int.cast_abs, mul_pow, sq_abs, Int.cast_sub, sq_abs]
        exact (pow_le_pow_left₀ (norm_nonneg _) hdiv_le 2).trans_eq
          (by rw [mul_pow, one_div_pow, hsq_abs])
    have htsum_le := hsum_h.tsum_le_tsum hpt hdom
    rw [tsum_mul_left] at htsum_le
    have hm_le_K : (m : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 :=
      pow_le_pow_left₀ hm_pos.le (by exact_mod_cast (show m ≤ K by omega)) 2
    calc
      (∑' k : ℤ, ‖⟪hillMode ν ((m : ℤ) - k), h⟫_ℂ‖ ^ 2)
          ≤ ((3 * M / (2 * Real.pi ^ 2)) ^ 2) * (C₂ / (K : ℝ) ^ 2) :=
        htsum_le.trans (mul_le_mul_of_nonneg_left (hsq_conv K hK1) (sq_nonneg _))
      _ = ((3 * M / (2 * Real.pi ^ 2)) ^ 2 * C₂) / (K : ℝ) ^ 2 := by ring
      _ ≤ A / (K : ℝ) ^ 2 := by gcongr; dsimp only [A]; linarith
      _ ≤ A / (m : ℝ) ^ 2 := div_le_div_of_nonneg_left hA_pos.le (sq_pos_of_pos hm_pos) hm_le_K
  have hh_norm : ‖h‖ ≤ C / (m : ℝ) := by
    have hsqrt := Real.sqrt_le_sqrt hh_sq
    rw [Real.sqrt_sq (norm_nonneg h), Real.sqrt_div hA_pos.le, Real.sqrt_sq hm_pos.le] at hsqrt
    exact hsqrt.trans (div_le_div_of_nonneg_right (le_max_left _ _) hm_pos.le)
  have huv_pyth : ‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖h‖ ^ 2 = 1 := by
    set w : HillSpace := u • hillMode ν (m : ℤ) + v • hillMode ν (-(m : ℤ) - (ν : ℤ))
    have hΨ_eq : (Ψ : HillSpace) = w + h := by dsimp only [w, h]; abel
    have hwh_orth : ⟪w, h⟫_ℂ = 0 := by
      dsimp only [w]
      rw [inner_add_left, inner_smul_left, inner_smul_left, horth_m, horth_neg, mul_zero,
        mul_zero, add_zero]
    have hw_sq : ‖w‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
      have hm_orth : ⟪u • hillMode ν (m : ℤ), v • hillMode ν (-(m : ℤ) - (ν : ℤ))⟫_ℂ = 0 := by
        rw [inner_smul_left, inner_smul_right, inner_hillMode_ite,
          ite_eq_right_iff.mpr fun hc ↦ (hm_ne_neg hc).elim, mul_zero, mul_zero]
      have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hm_orth
      simpa only [sq, norm_smul, norm_hillMode, mul_one] using h1
    have htot := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero w h hwh_orth
    rw [← hΨ_eq, hnorm, ← sq, ← sq, ← sq, one_pow, hw_sq] at htot
    exact htot.symm
  have habs_uv : |‖u‖ ^ 2 + ‖v‖ ^ 2 - 1| ≤ C / (m : ℝ) ^ 2 := by
    have heq : ‖u‖ ^ 2 + ‖v‖ ^ 2 - 1 = -(‖h‖ ^ 2) := by linarith
    rw [heq, abs_neg, abs_of_nonneg (sq_nonneg ‖h‖)]
    exact hh_sq.trans (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  exact ⟨horth_m, horth_neg, hh_norm, habs_uv⟩

/-! ### Second- and third-order Fourier iterations, symmetries, and remainder bounds -/

/-- Second-order diagonal Fourier sum at $+m$:
$a_1(\nu, q, z, m) =
\sum_{m_1 \neq 0, 2m+\nu} \frac{q_{m_1} q_{-m_1}}{\Lambda_{m - m_1, \nu}(z)}$. -/
def a1Sum (ν : ℕ) (q : ℝ → ℂ) (z : ℂ) (m : ℕ) : ℂ :=
  ∑' m₁ : ℤ, if m₁ = 0 ∨ m₁ = 2 * (m : ℤ) + (ν : ℤ) then 0 else
    potentialFourierCoeff q m₁ * potentialFourierCoeff q (-m₁) /
      eigenvalueShift ν z ((m : ℤ) - m₁)

theorem a1Sum_def (ν : ℕ) (q : ℝ → ℂ) (z : ℂ) (m : ℕ) :
    a1Sum ν q z m =
      ∑' m₁ : ℤ, if m₁ = 0 ∨ m₁ = 2 * (m : ℤ) + (ν : ℤ) then 0 else
        potentialFourierCoeff q m₁ * potentialFourierCoeff q (-m₁) /
          eigenvalueShift ν z ((m : ℤ) - m₁) := by rfl

/-- Second-order diagonal Fourier sum at $-m-\nu$:
$a'_1(\nu, q, z, m) =
\sum_{m_1 \neq 0, -(2m+\nu)} \frac{q_{m_1} q_{-m_1}}{\Lambda_{m + m_1, \nu}(z)}$. -/
def a1PrimeSum (ν : ℕ) (q : ℝ → ℂ) (z : ℂ) (m : ℕ) : ℂ :=
  ∑' m₁ : ℤ, if m₁ = 0 ∨ m₁ = -(2 * (m : ℤ) + (ν : ℤ)) then 0 else
    potentialFourierCoeff q m₁ * potentialFourierCoeff q (-m₁) /
      eigenvalueShift ν z ((m : ℤ) + m₁)

theorem a1PrimeSum_def (ν : ℕ) (q : ℝ → ℂ) (z : ℂ) (m : ℕ) :
    a1PrimeSum ν q z m =
      ∑' m₁ : ℤ, if m₁ = 0 ∨ m₁ = -(2 * (m : ℤ) + (ν : ℤ)) then 0 else
        potentialFourierCoeff q m₁ * potentialFourierCoeff q (-m₁) /
          eigenvalueShift ν z ((m : ℤ) + m₁) := by rfl

/-- Second-order off-diagonal Fourier sum at $+m$:
$b_1(\nu, q, z, m) =
\sum_{m_1 \neq 0, 2m+\nu} \frac{q_{m_1} q_{2m+\nu - m_1}}{\Lambda_{m - m_1, \nu}(z)}$. -/
def b1Sum (ν : ℕ) (q : ℝ → ℂ) (z : ℂ) (m : ℕ) : ℂ :=
  ∑' m₁ : ℤ, if m₁ = 0 ∨ m₁ = 2 * (m : ℤ) + (ν : ℤ) then 0 else
    potentialFourierCoeff q m₁ * potentialFourierCoeff q (2 * (m : ℤ) + (ν : ℤ) - m₁) /
      eigenvalueShift ν z ((m : ℤ) - m₁)

theorem b1Sum_def (ν : ℕ) (q : ℝ → ℂ) (z : ℂ) (m : ℕ) :
    b1Sum ν q z m =
      ∑' m₁ : ℤ, if m₁ = 0 ∨ m₁ = 2 * (m : ℤ) + (ν : ℤ) then 0 else
        potentialFourierCoeff q m₁ * potentialFourierCoeff q (2 * (m : ℤ) + (ν : ℤ) - m₁) /
          eigenvalueShift ν z ((m : ℤ) - m₁) := by rfl

/-- Second-order off-diagonal Fourier sum at $-m-\nu$:
$b'_1(\nu, q, z, m) =
\sum_{m_1 \neq 0, -(2m+\nu)} \frac{q_{m_1} q_{-(2m+\nu) - m_1}}{\Lambda_{m + m_1, \nu}(z)}$. -/
def b1PrimeSum (ν : ℕ) (q : ℝ → ℂ) (z : ℂ) (m : ℕ) : ℂ :=
  ∑' m₁ : ℤ, if m₁ = 0 ∨ m₁ = -(2 * (m : ℤ) + (ν : ℤ)) then 0 else
    potentialFourierCoeff q m₁ * potentialFourierCoeff q (-(2 * (m : ℤ) + (ν : ℤ)) - m₁) /
      eigenvalueShift ν z ((m : ℤ) + m₁)

theorem b1PrimeSum_def (ν : ℕ) (q : ℝ → ℂ) (z : ℂ) (m : ℕ) :
    b1PrimeSum ν q z m =
      ∑' m₁ : ℤ, if m₁ = 0 ∨ m₁ = -(2 * (m : ℤ) + (ν : ℤ)) then 0 else
        potentialFourierCoeff q m₁ * potentialFourierCoeff q (-(2 * (m : ℤ) + (ν : ℤ)) - m₁) /
          eigenvalueShift ν z ((m : ℤ) + m₁) := by rfl

/-- Third-order diagonal Fourier sum at $+m$. -/
def a2Sum (ν : ℕ) (q : ℝ → ℂ) (z : ℂ) (m : ℕ) : ℂ :=
  ∑' p : ℤ × ℤ,
    if p.1 = 0 ∨ p.2 = 0 ∨ p.1 = 2 * (m : ℤ) + (ν : ℤ) ∨
        p.1 + p.2 = 0 ∨ p.1 + p.2 = 2 * (m : ℤ) + (ν : ℤ) then 0 else
      potentialFourierCoeff q p.1 * potentialFourierCoeff q p.2 *
          potentialFourierCoeff q (-p.1 - p.2) /
        (eigenvalueShift ν z ((m : ℤ) - p.1) * eigenvalueShift ν z ((m : ℤ) - p.1 - p.2))

theorem a2Sum_def (ν : ℕ) (q : ℝ → ℂ) (z : ℂ) (m : ℕ) :
    a2Sum ν q z m =
      ∑' p : ℤ × ℤ,
        if p.1 = 0 ∨ p.2 = 0 ∨ p.1 = 2 * (m : ℤ) + (ν : ℤ) ∨
            p.1 + p.2 = 0 ∨ p.1 + p.2 = 2 * (m : ℤ) + (ν : ℤ) then 0 else
          potentialFourierCoeff q p.1 * potentialFourierCoeff q p.2 *
              potentialFourierCoeff q (-p.1 - p.2) /
            (eigenvalueShift ν z ((m : ℤ) - p.1) * eigenvalueShift ν z ((m : ℤ) - p.1 - p.2)) :=
  by rfl

/-- Third-order diagonal Fourier sum at $-m-\nu$. -/
def a2PrimeSum (ν : ℕ) (q : ℝ → ℂ) (z : ℂ) (m : ℕ) : ℂ :=
  ∑' p : ℤ × ℤ,
    if p.1 = 0 ∨ p.2 = 0 ∨ p.1 = -(2 * (m : ℤ) + (ν : ℤ)) ∨
        p.1 + p.2 = 0 ∨ p.1 + p.2 = -(2 * (m : ℤ) + (ν : ℤ)) then 0 else
      potentialFourierCoeff q p.1 * potentialFourierCoeff q p.2 *
          potentialFourierCoeff q (-p.1 - p.2) /
        (eigenvalueShift ν z ((m : ℤ) + p.1) * eigenvalueShift ν z ((m : ℤ) + p.1 + p.2))

theorem a2PrimeSum_def (ν : ℕ) (q : ℝ → ℂ) (z : ℂ) (m : ℕ) :
    a2PrimeSum ν q z m =
      ∑' p : ℤ × ℤ,
        if p.1 = 0 ∨ p.2 = 0 ∨ p.1 = -(2 * (m : ℤ) + (ν : ℤ)) ∨
            p.1 + p.2 = 0 ∨ p.1 + p.2 = -(2 * (m : ℤ) + (ν : ℤ)) then 0 else
          potentialFourierCoeff q p.1 * potentialFourierCoeff q p.2 *
              potentialFourierCoeff q (-p.1 - p.2) /
            (eigenvalueShift ν z ((m : ℤ) + p.1) * eigenvalueShift ν z ((m : ℤ) + p.1 + p.2)) :=
  by rfl

/-- Third-order off-diagonal Fourier sum at $+m$. -/
def b2Sum (ν : ℕ) (q : ℝ → ℂ) (z : ℂ) (m : ℕ) : ℂ :=
  ∑' p : ℤ × ℤ,
    if p.1 = 0 ∨ p.2 = 0 ∨ p.1 = 2 * (m : ℤ) + (ν : ℤ) ∨
        p.1 + p.2 = 0 ∨ p.1 + p.2 = 2 * (m : ℤ) + (ν : ℤ) then 0 else
      potentialFourierCoeff q p.1 * potentialFourierCoeff q p.2 *
          potentialFourierCoeff q (2 * (m : ℤ) + (ν : ℤ) - p.1 - p.2) /
        (eigenvalueShift ν z ((m : ℤ) - p.1) * eigenvalueShift ν z ((m : ℤ) - p.1 - p.2))

theorem b2Sum_def (ν : ℕ) (q : ℝ → ℂ) (z : ℂ) (m : ℕ) :
    b2Sum ν q z m =
      ∑' p : ℤ × ℤ,
        if p.1 = 0 ∨ p.2 = 0 ∨ p.1 = 2 * (m : ℤ) + (ν : ℤ) ∨
            p.1 + p.2 = 0 ∨ p.1 + p.2 = 2 * (m : ℤ) + (ν : ℤ) then 0 else
          potentialFourierCoeff q p.1 * potentialFourierCoeff q p.2 *
              potentialFourierCoeff q (2 * (m : ℤ) + (ν : ℤ) - p.1 - p.2) /
            (eigenvalueShift ν z ((m : ℤ) - p.1) * eigenvalueShift ν z ((m : ℤ) - p.1 - p.2)) :=
  by rfl

/-- Third-order off-diagonal Fourier sum at $-m-\nu$. -/
def b2PrimeSum (ν : ℕ) (q : ℝ → ℂ) (z : ℂ) (m : ℕ) : ℂ :=
  ∑' p : ℤ × ℤ,
    if p.1 = 0 ∨ p.2 = 0 ∨ p.1 = -(2 * (m : ℤ) + (ν : ℤ)) ∨
        p.1 + p.2 = 0 ∨ p.1 + p.2 = -(2 * (m : ℤ) + (ν : ℤ)) then 0 else
      potentialFourierCoeff q p.1 * potentialFourierCoeff q p.2 *
          potentialFourierCoeff q (-(2 * (m : ℤ) + (ν : ℤ)) - p.1 - p.2) /
        (eigenvalueShift ν z ((m : ℤ) + p.1) * eigenvalueShift ν z ((m : ℤ) + p.1 + p.2))

theorem b2PrimeSum_def (ν : ℕ) (q : ℝ → ℂ) (z : ℂ) (m : ℕ) :
    b2PrimeSum ν q z m =
      ∑' p : ℤ × ℤ,
        if p.1 = 0 ∨ p.2 = 0 ∨ p.1 = -(2 * (m : ℤ) + (ν : ℤ)) ∨
            p.1 + p.2 = 0 ∨ p.1 + p.2 = -(2 * (m : ℤ) + (ν : ℤ)) then 0 else
          potentialFourierCoeff q p.1 * potentialFourierCoeff q p.2 *
              potentialFourierCoeff q (-(2 * (m : ℤ) + (ν : ℤ)) - p.1 - p.2) /
            (eigenvalueShift ν z ((m : ℤ) + p.1) * eigenvalueShift ν z ((m : ℤ) + p.1 + p.2)) :=
  by rfl

/-- First-order Fourier iteration remainder $R_1$ at $+m$ (`main.tex` Eq. (20)). -/
def r1Rem (ν : ℕ) {q : ℝ → ℂ} {ε : ℂ} (z : ℂ) (Ψ : (hillOperator q ε).domain) (m : ℕ) : ℂ :=
  ∑' p : ℤ × ℤ,
    if p.1 = 0 ∨ p.2 = 0 ∨ p.1 = 2 * (m : ℤ) + (ν : ℤ) ∨
        p.1 + p.2 = 0 ∨ p.1 + p.2 = 2 * (m : ℤ) + (ν : ℤ) then 0 else
      potentialFourierCoeff q p.1 * potentialFourierCoeff q p.2 *
          potentialModeInner ν Ψ ((m : ℤ) - p.1 - p.2) /
        (eigenvalueShift ν z ((m : ℤ) - p.1) * eigenvalueShift ν z ((m : ℤ) - p.1 - p.2))

theorem r1Rem_def (ν : ℕ) {q : ℝ → ℂ} {ε : ℂ} (z : ℂ)
    (Ψ : (hillOperator q ε).domain) (m : ℕ) :
    r1Rem ν z Ψ m =
      ∑' p : ℤ × ℤ,
        if p.1 = 0 ∨ p.2 = 0 ∨ p.1 = 2 * (m : ℤ) + (ν : ℤ) ∨
            p.1 + p.2 = 0 ∨ p.1 + p.2 = 2 * (m : ℤ) + (ν : ℤ) then 0 else
          potentialFourierCoeff q p.1 * potentialFourierCoeff q p.2 *
              potentialModeInner ν Ψ ((m : ℤ) - p.1 - p.2) /
            (eigenvalueShift ν z ((m : ℤ) - p.1) * eigenvalueShift ν z ((m : ℤ) - p.1 - p.2)) :=
  by rfl

/-- First-order Fourier iteration remainder $R'_1$ at $-m-\nu$. -/
def r1PrimeRem (ν : ℕ) {q : ℝ → ℂ} {ε : ℂ} (z : ℂ) (Ψ : (hillOperator q ε).domain) (m : ℕ) : ℂ :=
  ∑' p : ℤ × ℤ,
    if p.1 = 0 ∨ p.2 = 0 ∨ p.1 = -(2 * (m : ℤ) + (ν : ℤ)) ∨
        p.1 + p.2 = 0 ∨ p.1 + p.2 = -(2 * (m : ℤ) + (ν : ℤ)) then 0 else
      potentialFourierCoeff q p.1 * potentialFourierCoeff q p.2 *
          potentialModeInner ν Ψ (-(m : ℤ) - (ν : ℤ) - p.1 - p.2) /
        (eigenvalueShift ν z ((m : ℤ) + p.1) * eigenvalueShift ν z ((m : ℤ) + p.1 + p.2))

theorem r1PrimeRem_def (ν : ℕ) {q : ℝ → ℂ} {ε : ℂ} (z : ℂ)
    (Ψ : (hillOperator q ε).domain) (m : ℕ) :
    r1PrimeRem ν z Ψ m =
      ∑' p : ℤ × ℤ,
        if p.1 = 0 ∨ p.2 = 0 ∨ p.1 = -(2 * (m : ℤ) + (ν : ℤ)) ∨
            p.1 + p.2 = 0 ∨ p.1 + p.2 = -(2 * (m : ℤ) + (ν : ℤ)) then 0 else
          potentialFourierCoeff q p.1 * potentialFourierCoeff q p.2 *
              potentialModeInner ν Ψ (-(m : ℤ) - (ν : ℤ) - p.1 - p.2) /
            (eigenvalueShift ν z ((m : ℤ) + p.1) * eigenvalueShift ν z ((m : ℤ) + p.1 + p.2)) :=
  by rfl

/-- Second-order Fourier iteration remainder $R_2$ at $+m$ (`main.tex` Eq. (21)). -/
def r2Rem (ν : ℕ) {q : ℝ → ℂ} {ε : ℂ} (z : ℂ) (Ψ : (hillOperator q ε).domain) (m : ℕ) : ℂ :=
  ∑' t : ℤ × ℤ × ℤ,
    if t.1 = 0 ∨ t.2.1 = 0 ∨ t.2.2 = 0 ∨
        t.1 = 2 * (m : ℤ) + (ν : ℤ) ∨
        t.1 + t.2.1 = 0 ∨ t.1 + t.2.1 = 2 * (m : ℤ) + (ν : ℤ) ∨
        t.1 + t.2.1 + t.2.2 = 0 ∨ t.1 + t.2.1 + t.2.2 = 2 * (m : ℤ) + (ν : ℤ) then 0 else
      potentialFourierCoeff q t.1 * potentialFourierCoeff q t.2.1 * potentialFourierCoeff q t.2.2 *
          potentialModeInner ν Ψ ((m : ℤ) - t.1 - t.2.1 - t.2.2) /
        (eigenvalueShift ν z ((m : ℤ) - t.1) * eigenvalueShift ν z ((m : ℤ) - t.1 - t.2.1) *
          eigenvalueShift ν z ((m : ℤ) - t.1 - t.2.1 - t.2.2))

theorem r2Rem_def (ν : ℕ) {q : ℝ → ℂ} {ε : ℂ} (z : ℂ)
    (Ψ : (hillOperator q ε).domain) (m : ℕ) :
    r2Rem ν z Ψ m =
      ∑' t : ℤ × ℤ × ℤ,
        if t.1 = 0 ∨ t.2.1 = 0 ∨ t.2.2 = 0 ∨
            t.1 = 2 * (m : ℤ) + (ν : ℤ) ∨
            t.1 + t.2.1 = 0 ∨ t.1 + t.2.1 = 2 * (m : ℤ) + (ν : ℤ) ∨
            t.1 + t.2.1 + t.2.2 = 0 ∨ t.1 + t.2.1 + t.2.2 = 2 * (m : ℤ) + (ν : ℤ) then 0 else
          potentialFourierCoeff q t.1 * potentialFourierCoeff q t.2.1 *
              potentialFourierCoeff q t.2.2 *
              potentialModeInner ν Ψ ((m : ℤ) - t.1 - t.2.1 - t.2.2) /
            (eigenvalueShift ν z ((m : ℤ) - t.1) * eigenvalueShift ν z ((m : ℤ) - t.1 - t.2.1) *
              eigenvalueShift ν z ((m : ℤ) - t.1 - t.2.1 - t.2.2)) := by rfl

/-- Second-order Fourier iteration remainder $R'_2$ at $-m-\nu$ (`main.tex` Eq. (27)). -/
def r2PrimeRem (ν : ℕ) {q : ℝ → ℂ} {ε : ℂ} (z : ℂ) (Ψ : (hillOperator q ε).domain) (m : ℕ) : ℂ :=
  ∑' t : ℤ × ℤ × ℤ,
    if t.1 = 0 ∨ t.2.1 = 0 ∨ t.2.2 = 0 ∨
        t.1 = -(2 * (m : ℤ) + (ν : ℤ)) ∨
        t.1 + t.2.1 = 0 ∨ t.1 + t.2.1 = -(2 * (m : ℤ) + (ν : ℤ)) ∨
        t.1 + t.2.1 + t.2.2 = 0 ∨ t.1 + t.2.1 + t.2.2 = -(2 * (m : ℤ) + (ν : ℤ)) then 0 else
      potentialFourierCoeff q t.1 * potentialFourierCoeff q t.2.1 * potentialFourierCoeff q t.2.2 *
          potentialModeInner ν Ψ (-(m : ℤ) - (ν : ℤ) - t.1 - t.2.1 - t.2.2) /
        (eigenvalueShift ν z ((m : ℤ) + t.1) * eigenvalueShift ν z ((m : ℤ) + t.1 + t.2.1) *
          eigenvalueShift ν z ((m : ℤ) + t.1 + t.2.1 + t.2.2))

theorem r2PrimeRem_def (ν : ℕ) {q : ℝ → ℂ} {ε : ℂ} (z : ℂ)
    (Ψ : (hillOperator q ε).domain) (m : ℕ) :
    r2PrimeRem ν z Ψ m =
      ∑' t : ℤ × ℤ × ℤ,
        if t.1 = 0 ∨ t.2.1 = 0 ∨ t.2.2 = 0 ∨
            t.1 = -(2 * (m : ℤ) + (ν : ℤ)) ∨
            t.1 + t.2.1 = 0 ∨ t.1 + t.2.1 = -(2 * (m : ℤ) + (ν : ℤ)) ∨
            t.1 + t.2.1 + t.2.2 = 0 ∨ t.1 + t.2.1 + t.2.2 = -(2 * (m : ℤ) + (ν : ℤ)) then 0 else
          potentialFourierCoeff q t.1 * potentialFourierCoeff q t.2.1 *
              potentialFourierCoeff q t.2.2 *
              potentialModeInner ν Ψ (-(m : ℤ) - (ν : ℤ) - t.1 - t.2.1 - t.2.2) /
            (eigenvalueShift ν z ((m : ℤ) + t.1) * eigenvalueShift ν z ((m : ℤ) + t.1 + t.2.1) *
              eigenvalueShift ν z ((m : ℤ) + t.1 + t.2.1 + t.2.2)) := by rfl

/-- Diagonal symmetry $a_1(\nu, q, z, m) = a'_1(\nu, q, z, m)$ (`main.tex` Eq. (38)). -/
theorem a1Sum_eq_a1PrimeSum (ν : ℕ) (q : ℝ → ℂ) (z : ℂ) (m : ℕ) :
    a1Sum ν q z m = a1PrimeSum ν q z m := by
  rw [a1Sum_def, a1PrimeSum_def, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  simp only [Equiv.neg_apply]
  have hiff : (-k = 0 ∨ -k = 2 * (m : ℤ) + (ν : ℤ)) ↔ (k = 0 ∨ k = -(2 * (m : ℤ) + (ν : ℤ))) := by
    omega
  rw [if_congr hiff rfl rfl]
  split_ifs with h
  · rfl
  · rw [neg_neg, mul_comm (potentialFourierCoeff q k) (potentialFourierCoeff q (-k)),
      sub_neg_eq_add]

/-- Third-order diagonal symmetry $a_2(\nu, q, z, m) = a'_2(\nu, q, z, m)$ (`main.tex` line 506). -/
theorem a2Sum_eq_a2PrimeSum (ν : ℕ) (q : ℝ → ℂ) (z : ℂ) (m : ℕ) :
    a2Sum ν q z m = a2PrimeSum ν q z m := by
  let σ : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p ↦ (-p.1 - p.2, p.2)
      invFun := fun p ↦ (-p.1 - p.2, p.2)
      left_inv := fun ⟨a, b⟩ ↦ Prod.ext (by dsimp; omega) rfl
      right_inv := fun ⟨a, b⟩ ↦ Prod.ext (by dsimp; omega) rfl }
  rw [a2Sum_def, a2PrimeSum_def, ← σ.tsum_eq]
  refine tsum_congr fun ⟨k₁, k₂⟩ ↦ ?_
  simp only [σ, Equiv.coe_fn_mk]
  have hiff : ((-k₁ - k₂) = 0 ∨ k₂ = 0 ∨ (-k₁ - k₂) = 2 * (m : ℤ) + (ν : ℤ) ∨
      (-k₁ - k₂) + k₂ = 0 ∨ (-k₁ - k₂) + k₂ = 2 * (m : ℤ) + (ν : ℤ)) ↔
      (k₁ = 0 ∨ k₂ = 0 ∨ k₁ = -(2 * (m : ℤ) + (ν : ℤ)) ∨
        k₁ + k₂ = 0 ∨ k₁ + k₂ = -(2 * (m : ℤ) + (ν : ℤ))) := by omega
  rw [if_congr hiff rfl rfl]
  split_ifs with h
  · rfl
  · have hidx1 : -(-k₁ - k₂) - k₂ = k₁ := by omega
    have hidx2 : (m : ℤ) - (-k₁ - k₂) = (m : ℤ) + k₁ + k₂ := by omega
    rw [hidx1, hidx2, show (m : ℤ) + k₁ + k₂ - k₂ = (m : ℤ) + k₁ by omega]
    ring

/-- Summability of one-dimensional shifted Fourier convolution sums under denominator separation. -/
theorem summable_oneDim_shift {ν m : ℕ} {q : ℝ → ℂ} {z : ℂ} {s : ℤ}
    (hq : IntegrableOn q (Icc (0 : ℝ) 1) volume)
    (hsep : ∀ k : ℤ, k ≠ 0 → k ≠ s * (2 * (m : ℤ) + (ν : ℤ)) →
      2 * Real.pi ^ 2 * ((|k| : ℝ) * |(s * (2 * (m : ℤ) + (ν : ℤ))) - k|) ≤
        ‖eigenvalueShift ν z ((m : ℤ) - s * k)‖)
    (b : ℤ → ℂ) (hb : ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℤ, ‖b k‖ ≤ B) :
    Summable (fun k : ℤ ↦
      if k = 0 ∨ k = s * (2 * (m : ℤ) + (ν : ℤ)) then (0 : ℂ) else
        potentialFourierCoeff q k * b k / eigenvalueShift ν z ((m : ℤ) - s * k)) := by
  obtain ⟨B, hB, hb_le⟩ := hb
  set L : ℤ := s * (2 * (m : ℤ) + (ν : ℤ))
  refine Summable.of_norm_bounded
    ((summable_inv_natAbs_mul_sub L).mul_left (potentialFourierSup q * B / (2 * Real.pi ^ 2)))
    fun k ↦ ?_
  split_ifs with hk
  · rw [norm_zero]
    exact mul_nonneg (div_nonneg (mul_nonneg (potentialFourierSup_nonneg q) hB) (by positivity))
      (by simp)
  · push Not at hk
    have hden_pos : 0 < 2 * Real.pi ^ 2 * ((|k| : ℝ) * |L - k|) := by
      have hk_abs : 0 < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk.1)
      have hLk_abs : 0 < ((|L - k| : ℤ) : ℝ) :=
        Int.cast_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr hk.2.symm))
      positivity
    have hden_le : 2 * Real.pi ^ 2 * ((|k| : ℝ) * |L - k|) ≤
        ‖eigenvalueShift ν z ((m : ℤ) - s * k)‖ := hsep k hk.1 hk.2
    have hnum : ‖potentialFourierCoeff q k * b k‖ ≤ potentialFourierSup q * B := by
      rw [norm_mul]
      exact mul_le_mul (norm_potentialFourierCoeff_le_sup hq k) (hb_le k) (norm_nonneg _)
        (potentialFourierSup_nonneg q)
    rw [norm_div]
    exact (div_le_div₀ (mul_nonneg (potentialFourierSup_nonneg q) hB) hnum hden_pos
      hden_le).trans_eq
      (by ring)

/-- Summability of two-dimensional shifted Fourier convolution sums under denominator separation. -/
theorem summable_twoDim_shift {ν m : ℕ} {q : ℝ → ℂ} {z : ℂ} {s : ℤ}
    (hq : IntegrableOn q (Icc (0 : ℝ) 1) volume)
    (hsep : ∀ k : ℤ, k ≠ 0 → k ≠ s * (2 * (m : ℤ) + (ν : ℤ)) →
      2 * Real.pi ^ 2 * ((|k| : ℝ) * |(s * (2 * (m : ℤ) + (ν : ℤ))) - k|) ≤
        ‖eigenvalueShift ν z ((m : ℤ) - s * k)‖)
    (b : ℤ × ℤ → ℂ) (hb : ∃ B : ℝ, 0 ≤ B ∧ ∀ p : ℤ × ℤ, ‖b p‖ ≤ B) :
    Summable (fun p : ℤ × ℤ ↦
      if p.1 = 0 ∨ p.2 = 0 ∨ p.1 = s * (2 * (m : ℤ) + (ν : ℤ)) ∨
          p.1 + p.2 = 0 ∨ p.1 + p.2 = s * (2 * (m : ℤ) + (ν : ℤ)) then (0 : ℂ) else
        potentialFourierCoeff q p.1 * potentialFourierCoeff q p.2 * b p /
          (eigenvalueShift ν z ((m : ℤ) - s * p.1) *
            eigenvalueShift ν z ((m : ℤ) - s * (p.1 + p.2)))) := by
  obtain ⟨B, hB, hb_le⟩ := hb
  set L : ℤ := s * (2 * (m : ℤ) + (ν : ℤ))
  let shear : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p ↦ (p.1, p.2 - p.1), invFun := fun p ↦ (p.1, p.1 + p.2)
      left_inv := fun ⟨a, c⟩ ↦ by simp, right_inv := fun ⟨a, c⟩ ↦ by simp }
  rw [← shear.summable_iff]
  let g : ℤ → ℝ := fun k ↦ if k = 0 ∨ k = L then (0 : ℝ) else 1 / ((|k| : ℝ) * |L - k|)
  have hg_nn : ∀ k : ℤ, 0 ≤ g k := fun k ↦ by dsimp only [g]; split_ifs <;> positivity
  have hprod : Summable (fun p : ℤ × ℤ ↦
      (potentialFourierSup q ^ 2 * B / (4 * Real.pi ^ 4)) * (g p.1 * g p.2)) :=
    ((summable_inv_natAbs_mul_sub L).mul_of_nonneg (summable_inv_natAbs_mul_sub L)
      hg_nn hg_nn).mul_left _
  refine Summable.of_norm_bounded hprod fun ⟨a, w⟩ ↦ ?_
  dsimp only [Function.comp_def, shear, Equiv.coe_fn_mk]
  have hadd_eq : a + (w - a) = w := by omega
  rw [hadd_eq]
  split_ifs with hc
  · rw [norm_zero]
    exact mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) hB) (by positivity))
      (mul_nonneg (hg_nn a) (hg_nn w))
  · push Not at hc
    rcases hc with ⟨ha0, _, haL, hw0, hwL⟩
    have hga : g a = 1 / ((|a| : ℝ) * |L - a|) := by
      dsimp only [g]; exact ite_eq_right_iff.mpr fun h ↦ (h.elim ha0 haL).elim
    have hgw : g w = 1 / ((|w| : ℝ) * |L - w|) := by
      dsimp only [g]; exact ite_eq_right_iff.mpr fun h ↦ (h.elim hw0 hwL).elim
    rw [hga, hgw]
    have ha_pos : 0 < ((|a| : ℝ) * |L - a|) := by
      have h1 : 0 < |(a : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr ha0)
      have h2 : 0 < ((|L - a| : ℤ) : ℝ) :=
        Int.cast_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr haL.symm))
      positivity
    have hw_pos : 0 < ((|w| : ℝ) * |L - w|) := by
      have h1 : 0 < |(w : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hw0)
      have h2 : 0 < ((|L - w| : ℤ) : ℝ) :=
        Int.cast_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr hwL.symm))
      positivity
    have hden_le :
        4 * Real.pi ^ 4 * (((|a| : ℝ) * |L - a|) * ((|w| : ℝ) * |L - w|)) ≤
          ‖eigenvalueShift ν z ((m : ℤ) - s * a) * eigenvalueShift ν z ((m : ℤ) - s * w)‖ := by
      rw [norm_mul]
      have h1 := hsep a ha0 haL
      have h2 := hsep w hw0 hwL
      exact (mul_le_mul h1 h2 (by positivity) (norm_nonneg _)).trans_eq' (by ring)
    have hnum : ‖potentialFourierCoeff q a * potentialFourierCoeff q (w - a) * b (a, w - a)‖ ≤
        potentialFourierSup q ^ 2 * B := by
      rw [norm_mul, norm_mul, sq]
      exact mul_le_mul (mul_le_mul (norm_potentialFourierCoeff_le_sup hq a)
        (norm_potentialFourierCoeff_le_sup hq (w - a)) (norm_nonneg _)
        (potentialFourierSup_nonneg q)) (hb_le (a, w - a)) (norm_nonneg _)
        (mul_nonneg (potentialFourierSup_nonneg q) (potentialFourierSup_nonneg q))
    rw [norm_div]
    exact (div_le_div₀ (mul_nonneg (sq_nonneg _) hB) hnum (by positivity) hden_le).trans_eq
      (by ring)

/-- Summability of three-dimensional shifted Fourier convolution sums under denominator
separation. -/
theorem summable_threeDim_shift {ν m : ℕ} {q : ℝ → ℂ} {z : ℂ} {s : ℤ}
    (hq : IntegrableOn q (Icc (0 : ℝ) 1) volume)
    (hsep : ∀ k : ℤ, k ≠ 0 → k ≠ s * (2 * (m : ℤ) + (ν : ℤ)) →
      2 * Real.pi ^ 2 * ((|k| : ℝ) * |(s * (2 * (m : ℤ) + (ν : ℤ))) - k|) ≤
        ‖eigenvalueShift ν z ((m : ℤ) - s * k)‖)
    (b : ℤ × ℤ × ℤ → ℂ) (hb : ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℤ × ℤ × ℤ, ‖b t‖ ≤ B) :
    Summable (fun t : ℤ × ℤ × ℤ ↦
      if t.1 = 0 ∨ t.2.1 = 0 ∨ t.2.2 = 0 ∨
          t.1 = s * (2 * (m : ℤ) + (ν : ℤ)) ∨
          t.1 + t.2.1 = 0 ∨ t.1 + t.2.1 = s * (2 * (m : ℤ) + (ν : ℤ)) ∨
          t.1 + t.2.1 + t.2.2 = 0 ∨
          t.1 + t.2.1 + t.2.2 = s * (2 * (m : ℤ) + (ν : ℤ)) then (0 : ℂ) else
        potentialFourierCoeff q t.1 * potentialFourierCoeff q t.2.1 *
            potentialFourierCoeff q t.2.2 * b t /
          (eigenvalueShift ν z ((m : ℤ) - s * t.1) *
            eigenvalueShift ν z ((m : ℤ) - s * (t.1 + t.2.1)) *
            eigenvalueShift ν z ((m : ℤ) - s * (t.1 + t.2.1 + t.2.2)))) := by
  obtain ⟨B, hB, hb_le⟩ := hb
  set L : ℤ := s * (2 * (m : ℤ) + (ν : ℤ))
  let shear : ℤ × (ℤ × ℤ) ≃ ℤ × ℤ × ℤ :=
    { toFun := fun u ↦ (u.1, u.2.1 - u.1, u.2.2 - u.2.1)
      invFun := fun t ↦ (t.1, (t.1 + t.2.1, t.1 + t.2.1 + t.2.2))
      left_inv := fun ⟨w₁, w₂, w₃⟩ ↦ by dsimp; ext <;> dsimp <;> omega
      right_inv := fun ⟨a, b, c⟩ ↦ by dsimp; ext <;> dsimp <;> omega }
  rw [← shear.summable_iff]
  let g : ℤ → ℝ := fun k ↦ if k = 0 ∨ k = L then (0 : ℝ) else 1 / ((|k| : ℝ) * |L - k|)
  have hg_nn : ∀ k : ℤ, 0 ≤ g k := fun k ↦ by dsimp only [g]; split_ifs <;> positivity
  have hsum_g := summable_inv_natAbs_mul_sub L
  have hg_prod2 : Summable (fun q : ℤ × ℤ ↦ g q.1 * g q.2) :=
    hsum_g.mul_of_nonneg hsum_g hg_nn hg_nn
  have hprod3 : Summable (fun u : ℤ × (ℤ × ℤ) ↦
      (potentialFourierSup q ^ 3 * B / (8 * Real.pi ^ 6)) * (g u.1 * (g u.2.1 * g u.2.2))) :=
    (hsum_g.mul_of_nonneg hg_prod2 hg_nn (fun p ↦ mul_nonneg (hg_nn p.1) (hg_nn p.2))).mul_left _
  refine Summable.of_norm_bounded hprod3 fun ⟨w₁, w₂, w₃⟩ ↦ ?_
  dsimp only [Function.comp_def, shear, Equiv.coe_fn_mk]
  have h12 : w₁ + (w₂ - w₁) = w₂ := by omega
  have h123 : w₁ + (w₂ - w₁) + (w₃ - w₂) = w₃ := by omega
  simp_rw [h12, show w₂ + (w₃ - w₂) = w₃ by omega]
  split_ifs with hc
  · rw [norm_zero]
    exact mul_nonneg (div_nonneg (mul_nonneg (pow_nonneg (potentialFourierSup_nonneg q) 3) hB)
      (by positivity)) (mul_nonneg (hg_nn w₁) (mul_nonneg (hg_nn w₂) (hg_nn w₃)))
  · push Not at hc
    rcases hc with ⟨hw₁0, _, _, hw₁L, hw₂0, hw₂L, hw₃0, hw₃L⟩
    have hg1 : g w₁ = 1 / ((|w₁| : ℝ) * |L - w₁|) :=
      by dsimp only [g]; exact ite_eq_right_iff.mpr fun h ↦ (h.elim hw₁0 hw₁L).elim
    have hg2 : g w₂ = 1 / ((|w₂| : ℝ) * |L - w₂|) :=
      by dsimp only [g]; exact ite_eq_right_iff.mpr fun h ↦ (h.elim hw₂0 hw₂L).elim
    have hg3 : g w₃ = 1 / ((|w₃| : ℝ) * |L - w₃|) :=
      by dsimp only [g]; exact ite_eq_right_iff.mpr fun h ↦ (h.elim hw₃0 hw₃L).elim
    rw [hg1, hg2, hg3]
    have hpos : ∀ k : ℤ, k ≠ 0 → k ≠ L → 0 < ((|k| : ℝ) * |L - k|) := fun k hk0 hkL ↦ by
      have h1 : 0 < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk0)
      have h2 : 0 < ((|L - k| : ℤ) : ℝ) :=
        Int.cast_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr hkL.symm))
      positivity
    have hp1 := hpos w₁ hw₁0 hw₁L
    have hp2 := hpos w₂ hw₂0 hw₂L
    have hp3 := hpos w₃ hw₃0 hw₃L
    have hden_le : 8 * Real.pi ^ 6 * (((|w₁| : ℝ) * |L - w₁|) *
        (((|w₂| : ℝ) * |L - w₂|) * ((|w₃| : ℝ) * |L - w₃|))) ≤
        ‖eigenvalueShift ν z ((m : ℤ) - s * w₁) * eigenvalueShift ν z ((m : ℤ) - s * w₂) *
          eigenvalueShift ν z ((m : ℤ) - s * w₃)‖ := by
      rw [norm_mul, norm_mul]
      have h1 := hsep w₁ hw₁0 hw₁L
      have h2 := hsep w₂ hw₂0 hw₂L
      have h3 := hsep w₃ hw₃0 hw₃L
      have h23 := mul_le_mul h2 h3 (by positivity) (norm_nonneg _)
      calc
        8 * Real.pi ^ 6 * (((|w₁| : ℝ) * |L - w₁|) *
            (((|w₂| : ℝ) * |L - w₂|) * ((|w₃| : ℝ) * |L - w₃|)))
            = (2 * Real.pi ^ 2 * ((|w₁| : ℝ) * |L - w₁|)) *
                ((2 * Real.pi ^ 2 * ((|w₂| : ℝ) * |L - w₂|)) *
                  (2 * Real.pi ^ 2 * ((|w₃| : ℝ) * |L - w₃|))) := by ring
        _ ≤ ‖eigenvalueShift ν z ((m : ℤ) - s * w₁)‖ *
              (‖eigenvalueShift ν z ((m : ℤ) - s * w₂)‖ *
                ‖eigenvalueShift ν z ((m : ℤ) - s * w₃)‖) :=
          mul_le_mul h1 h23 (by positivity) (norm_nonneg _)
        _ = (‖eigenvalueShift ν z ((m : ℤ) - s * w₁)‖ *
              ‖eigenvalueShift ν z ((m : ℤ) - s * w₂)‖) *
              ‖eigenvalueShift ν z ((m : ℤ) - s * w₃)‖ := by ring
    have hnum : ‖potentialFourierCoeff q w₁ * potentialFourierCoeff q (w₂ - w₁) *
        potentialFourierCoeff q (w₃ - w₂) * b (w₁, w₂ - w₁, w₃ - w₂)‖ ≤
        potentialFourierSup q ^ 3 * B := by
      rw [norm_mul, norm_mul, norm_mul, show potentialFourierSup q ^ 3 =
        potentialFourierSup q * potentialFourierSup q * potentialFourierSup q by ring]
      refine mul_le_mul (mul_le_mul (mul_le_mul (norm_potentialFourierCoeff_le_sup hq w₁)
        (norm_potentialFourierCoeff_le_sup hq (w₂ - w₁)) (norm_nonneg _)
        (potentialFourierSup_nonneg q))
        (norm_potentialFourierCoeff_le_sup hq (w₃ - w₂)) (norm_nonneg _)
        (mul_nonneg (potentialFourierSup_nonneg q) (potentialFourierSup_nonneg q)))
        (hb_le (w₁, w₂ - w₁, w₃ - w₂)) (norm_nonneg _)
        (mul_nonneg (mul_nonneg (potentialFourierSup_nonneg q) (potentialFourierSup_nonneg q))
          (potentialFourierSup_nonneg q))
    rw [norm_div]
    exact (div_le_div₀ (mul_nonneg (pow_nonneg (potentialFourierSup_nonneg q) 3) hB) hnum
      (by positivity) hden_le).trans_eq (by ring)

/-- Division form
$\langle e_{l,\nu}, \Psi\rangle = \mathrm{potentialModeInner}\,\nu\,\Psi\,l / \Lambda_{l,\nu}(z)$
when $\Lambda_{l,\nu}(z) \ne 0$. -/
theorem inner_mode_eq_potentialModeInner_div {ν : ℕ} {q : ℝ → ℂ} {z : ℂ}
    {Ψ : (hillOperator q ((-1 : ℂ) ^ ν)).domain}
    (hq : IntegrableOn q (Icc (0 : ℝ) 1) volume)
    (hΨ : hillOperator q ((-1 : ℂ) ^ ν) Ψ = z • (Ψ : HillSpace))
    {l : ℤ} (hl : eigenvalueShift ν z l ≠ 0) :
    ⟪hillMode ν l, (Ψ : HillSpace)⟫_ℂ = potentialModeInner ν Ψ l / eigenvalueShift ν z l :=
  eq_div_of_mul_eq hl (by rw [mul_comm]; exact eigenvalueShift_mul_inner_hillMode hq hΨ l)

end Papers.arxiv_1407_0216.SturmLiouville

end
