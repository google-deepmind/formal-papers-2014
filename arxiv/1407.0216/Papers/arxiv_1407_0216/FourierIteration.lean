module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alp Arslan Kirac, "On the Riesz Basisness
   of Systems Composed of Root Functions of Periodic Boundary Value Problems", arXiv:1407.0216,
   https://arxiv.org/abs/1407.0216. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1407_0216.FourierModes

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_1407_0216.Oscillatory

/-!
# Nonself-Adjoint Periodic and Antiperiodic Sturm–Liouville Operators: Iterated Fourier Equations

Zeroth-, first-, and second-order iterated Fourier eigenvalue equations at modes $+m$ and
$-m - \nu$, together with uniform $O((\log(m + 2) / m)^2)$ and $O((\log(m + 2) / m)^3)$ bounds for
the iterated remainders $R_1, R'_1, R_2, R'_2$ for Alp Arslan Kıraç, *On the Riesz Basisness of
Systems Composed of Root Functions of Periodic Boundary Value Problems* (`arXiv:1407.0216v1`,
https://arxiv.org/abs/1407.0216).

## Main declarations

* `SturmLiouville.eigenvalueShift_mul_mode_pos_eq`,
  `SturmLiouville.eigenvalueShift_mul_mode_neg_eq`: zeroth-order Fourier iteration at $+m$ and
  $-m - \nu$.
* `SturmLiouville.fourier_iteration_first_pos`, `SturmLiouville.fourier_iteration_second_pos`,
  `SturmLiouville.fourier_iteration_first_neg`, `SturmLiouville.fourier_iteration_second_neg`:
  exact first- and second-order iterated Fourier eigenvalue equations at $+m$ and $-m - \nu$.
* `SturmLiouville.exists_norm_iteration_remainder_le`: uniform $O((\log(m + 2) / m)^2)$ and
  $O((\log(m + 2) / m)^3)$ bounds on `r1Rem`, `r1PrimeRem`, `r2Rem`, and `r2PrimeRem`.

## Source correspondence

* Iterated Fourier equations Eqs. (15)–(27) and remainder estimates Eq. (23)
  (lines 243–315): `SturmLiouville.eigenvalueShift_mul_mode_pos_eq`,
  `SturmLiouville.eigenvalueShift_mul_mode_neg_eq`,
  `SturmLiouville.fourier_iteration_first_pos`, `SturmLiouville.fourier_iteration_second_pos`,
  `SturmLiouville.fourier_iteration_first_neg`, `SturmLiouville.fourier_iteration_second_neg`,
  `SturmLiouville.exists_norm_iteration_remainder_le`.

## Formalization notes

* In Eq. (25) (line 296 of `arXiv:1407.0216v1`), the leading Fourier coefficient multiplying
  $u_{m,j}$ is printed as $q_{2m}$ rather than $q_{-2m}$ (compare Eq. (24) on line 293 and
  Eq. (50) on line 502); `SturmLiouville.fourier_iteration_second_neg` states the identity
  with `potentialFourierCoeff q (-(2 * (m : ℤ) + (ν : ℤ)))`.
-/

public section

noncomputable section

namespace Papers.arxiv_1407_0216.SturmLiouville

open Complex Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Real Topology

/-! ### Iterated Fourier eigenvalue equations and remainder bounds -/

/-- Zeroth-order Fourier iteration at $+m$ (`main.tex` Eq. (15)): for $q \in L^1([0, 1])$
with $q_0 = 0$ and eigenpair $(z, \Psi)$ of $L_{q, (-1)^\nu}$,
$\Lambda_{m,\nu}(z) u = q_{2m+\nu} v + \sum_{m_1 \neq 0, 2m+\nu} q_{m_1}
\langle e_{m - m_1, \nu}, \Psi \rangle$. -/
theorem eigenvalueShift_mul_mode_pos_eq {ν : ℕ} {q : ℝ → ℂ} {z : ℂ}
    {Ψ : (hillOperator q ((-1 : ℂ) ^ ν)).domain}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume)
    (hq₀ : potentialFourierCoeff q 0 = 0)
    (hΨ : hillOperator q ((-1 : ℂ) ^ ν) Ψ = z • (Ψ : HillSpace)) (m : ℕ) (hm : 1 ≤ m) :
    eigenvalueShift ν z (m : ℤ) * ⟪hillMode ν (m : ℤ), (Ψ : HillSpace)⟫_ℂ =
      potentialFourierCoeff q (2 * (m : ℤ) + (ν : ℤ)) *
          ⟪hillMode ν (-(m : ℤ) - (ν : ℤ)), (Ψ : HillSpace)⟫_ℂ +
        ∑' m₁ : ℤ, if m₁ = 0 ∨ m₁ = 2 * (m : ℤ) + (ν : ℤ) then 0 else
          potentialFourierCoeff q m₁ * ⟪hillMode ν ((m : ℤ) - m₁), (Ψ : HillSpace)⟫_ℂ := by
  rw [eigenvalueShift_mul_inner_hillMode hq hΨ (m : ℤ), potentialModeInner_eq_tsum hq Ψ (m : ℤ)]
  set K : ℤ := 2 * (m : ℤ) + (ν : ℤ)
  have hK_ne : (0 : ℤ) ≠ K := by omega
  let f : ℤ → ℂ := fun m₁ ↦
    potentialFourierCoeff q m₁ * ⟪hillMode ν ((m : ℤ) - m₁), (Ψ : HillSpace)⟫_ℂ
  have hf_sum : Summable f := (hasSum_potentialModeInner hq Ψ (m : ℤ)).summable
  let g₀ : ℤ → ℂ := fun m₁ ↦ if m₁ = 0 then f 0 else 0
  let gK : ℤ → ℂ := fun m₁ ↦ if m₁ = K then f K else 0
  let r : ℤ → ℂ := fun m₁ ↦ if m₁ = 0 ∨ m₁ = K then 0 else f m₁
  have hg₀ : Summable g₀ := summable_of_ne_finset_zero (s := {0}) fun k hk ↦
    ite_eq_right_iff.mpr fun h ↦ (Finset.notMem_singleton.mp hk h).elim
  have hgK : Summable gK := summable_of_ne_finset_zero (s := {K}) fun k hk ↦
    ite_eq_right_iff.mpr fun h ↦ (Finset.notMem_singleton.mp hk h).elim
  have hsplit : ∀ k : ℤ, f k = g₀ k + gK k + r k := fun k ↦ by
    dsimp only [g₀, gK, r]
    by_cases h1 : k = 0
    · subst h1; simp [hK_ne]
    · by_cases h2 : k = K
      · subst h2; simp [hK_ne.symm]
      · simp [h1, h2]
  have hr_sum : Summable r := by
    have heq : r = fun k ↦ f k - g₀ k - gK k := by ext k; rw [hsplit k]; ring
    rw [heq]; exact (hf_sum.sub hg₀).sub hgK
  rw [tsum_congr hsplit, (hg₀.add hgK).tsum_add hr_sum, hg₀.tsum_add hgK, tsum_ite_eq, tsum_ite_eq]
  have hf0 : f 0 = 0 := by simp [f, hq₀]
  have hfK :
      f K = potentialFourierCoeff q K * ⟪hillMode ν (-(m : ℤ) - (ν : ℤ)), (Ψ : HillSpace)⟫_ℂ := by
    dsimp only [f, K]
    rw [show (m : ℤ) - (2 * (m : ℤ) + (ν : ℤ)) = -(m : ℤ) - (ν : ℤ) by omega]
  rw [hf0, zero_add, hfK]

/-- Zeroth-order Fourier iteration at $-m-\nu$: for $q \in L^1([0, 1])$ with $q_0 = 0$ and
eigenpair $(z, \Psi)$ of $L_{q, (-1)^\nu}$,
$\Lambda_{m,\nu}(z) v = q_{-(2m+\nu)} u + \sum_{m_1 \neq 0, -(2m+\nu)} q_{m_1}
\langle e_{-m-\nu - m_1, \nu}, \Psi \rangle$. -/
theorem eigenvalueShift_mul_mode_neg_eq {ν : ℕ} {q : ℝ → ℂ} {z : ℂ}
    {Ψ : (hillOperator q ((-1 : ℂ) ^ ν)).domain}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume)
    (hq₀ : potentialFourierCoeff q 0 = 0)
    (hΨ : hillOperator q ((-1 : ℂ) ^ ν) Ψ = z • (Ψ : HillSpace)) (m : ℕ) (hm : 1 ≤ m) :
    eigenvalueShift ν z (m : ℤ) * ⟪hillMode ν (-(m : ℤ) - (ν : ℤ)), (Ψ : HillSpace)⟫_ℂ =
      potentialFourierCoeff q (-(2 * (m : ℤ) + (ν : ℤ))) * ⟪hillMode ν (m : ℤ), (Ψ : HillSpace)⟫_ℂ +
        ∑' m₁ : ℤ, if m₁ = 0 ∨ m₁ = -(2 * (m : ℤ) + (ν : ℤ)) then 0 else
          potentialFourierCoeff q m₁ *
            ⟪hillMode ν (-(m : ℤ) - (ν : ℤ) - m₁), (Ψ : HillSpace)⟫_ℂ := by
  rw [← eigenvalueShift_neg_sub ν z (m : ℤ),
    eigenvalueShift_mul_inner_hillMode hq hΨ (-(m : ℤ) - (ν : ℤ)),
    potentialModeInner_eq_tsum hq Ψ (-(m : ℤ) - (ν : ℤ))]
  set K : ℤ := -(2 * (m : ℤ) + (ν : ℤ))
  have hK_ne : (0 : ℤ) ≠ K := by omega
  let f : ℤ → ℂ := fun m₁ ↦
    potentialFourierCoeff q m₁ * ⟪hillMode ν (-(m : ℤ) - (ν : ℤ) - m₁), (Ψ : HillSpace)⟫_ℂ
  have hf_sum : Summable f := (hasSum_potentialModeInner hq Ψ (-(m : ℤ) - (ν : ℤ))).summable
  let g₀ : ℤ → ℂ := fun m₁ ↦ if m₁ = 0 then f 0 else 0
  let gK : ℤ → ℂ := fun m₁ ↦ if m₁ = K then f K else 0
  let r : ℤ → ℂ := fun m₁ ↦ if m₁ = 0 ∨ m₁ = K then 0 else f m₁
  have hg₀ : Summable g₀ := summable_of_ne_finset_zero (s := {0}) fun k hk ↦
    ite_eq_right_iff.mpr fun h ↦ (Finset.notMem_singleton.mp hk h).elim
  have hgK : Summable gK := summable_of_ne_finset_zero (s := {K}) fun k hk ↦
    ite_eq_right_iff.mpr fun h ↦ (Finset.notMem_singleton.mp hk h).elim
  have hsplit : ∀ k : ℤ, f k = g₀ k + gK k + r k := fun k ↦ by
    dsimp only [g₀, gK, r]
    by_cases h1 : k = 0
    · subst h1; simp [hK_ne]
    · by_cases h2 : k = K
      · subst h2; simp [hK_ne.symm]
      · simp [h1, h2]
  have hr_sum : Summable r := by
    have heq : r = fun k ↦ f k - g₀ k - gK k := by ext k; rw [hsplit k]; ring
    rw [heq]; exact (hf_sum.sub hg₀).sub hgK
  rw [tsum_congr hsplit, (hg₀.add hgK).tsum_add hr_sum, hg₀.tsum_add hgK, tsum_ite_eq, tsum_ite_eq]
  have hf0 : f 0 = 0 := by simp [f, hq₀]
  have hfK : f K = potentialFourierCoeff q K * ⟪hillMode ν (m : ℤ), (Ψ : HillSpace)⟫_ℂ := by
    dsimp only [f, K]
    rw [show -(m : ℤ) - (ν : ℤ) - -(2 * (m : ℤ) + (ν : ℤ)) = (m : ℤ) by omega]
  rw [hf0, zero_add, hfK]

private lemma potentialModeInner_step_eq {ν m : ℕ} {q : ℝ → ℂ} {z : ℂ}
    {Ψ : (hillOperator q ((-1 : ℂ) ^ ν)).domain}
    (hq : IntegrableOn q (Icc (0 : ℝ) 1) volume) (hq₀ : potentialFourierCoeff q 0 = 0)
    (hΨ : hillOperator q ((-1 : ℂ) ^ ν) Ψ = z • (Ψ : HillSpace))
    (hm : 1 ≤ m) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (hsep : ∀ k : ℤ, k ≠ 0 → k ≠ s * (2 * (m : ℤ) + (ν : ℤ)) →
      eigenvalueShift ν z ((m : ℤ) + (if s = 1 then -k else k)) ≠ 0)
    {k : ℤ} (hk0 : k ≠ 0) (hkL : k ≠ s * (2 * (m : ℤ) + (ν : ℤ))) :
    let m_res : ℤ := if s = 1 then (m : ℤ) else -(m : ℤ) - (ν : ℤ)
    let m_opp : ℤ := if s = 1 then -(m : ℤ) - (ν : ℤ) else (m : ℤ)
    let L : ℤ := s * (2 * (m : ℤ) + (ν : ℤ))
    potentialModeInner ν Ψ (m_res - k) =
      potentialFourierCoeff q (-k) * ⟪hillMode ν m_res, (Ψ : HillSpace)⟫_ℂ +
        potentialFourierCoeff q (L - k) * ⟪hillMode ν m_opp, (Ψ : HillSpace)⟫_ℂ +
        ∑' m₂ : ℤ, if m₂ = 0 ∨ k + m₂ = 0 ∨ k + m₂ = L then 0 else
          potentialFourierCoeff q m₂ *
            (potentialModeInner ν Ψ (m_res - (k + m₂)) /
              eigenvalueShift ν z ((m : ℤ) + (if s = 1 then -(k + m₂) else k + m₂))) := by
  intro m_res m_opp L
  have hev_eq : ∀ n : ℤ,
      eigenvalueShift ν z (m_res - n) =
        eigenvalueShift ν z ((m : ℤ) + (if s = 1 then -n else n)) := fun n ↦ by
    rcases hs with rfl | rfl
    · simp [m_res, sub_eq_add_neg]
    · simp only [m_res, show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte]
      rw [show -(m : ℤ) - (ν : ℤ) - n = -((m : ℤ) + n) - (ν : ℤ) by omega,
        eigenvalueShift_neg_sub]
  rw [potentialModeInner_eq_tsum hq Ψ (m_res - k)]
  have h12_ne : -k ≠ L - k := by
    intro h
    have hL0 : L = 0 := by omega
    rcases hs with rfl | rfl <;> dsimp only [L] at hL0 <;> omega
  let f : ℤ → ℂ := fun m₂ ↦
    potentialFourierCoeff q m₂ * ⟪hillMode ν (m_res - k - m₂), (Ψ : HillSpace)⟫_ℂ
  have hf_sum : Summable f := (hasSum_potentialModeInner hq Ψ (m_res - k)).summable
  let g₁ : ℤ → ℂ := fun m₂ ↦ if m₂ = -k then f (-k) else 0
  let g₂ : ℤ → ℂ := fun m₂ ↦ if m₂ = L - k then f (L - k) else 0
  let r : ℤ → ℂ := fun m₂ ↦ if m₂ = 0 ∨ k + m₂ = 0 ∨ k + m₂ = L then 0 else f m₂
  have hg₁ : Summable g₁ := summable_of_ne_finset_zero (s := {-k}) fun m₂ hm₂ ↦
    ite_eq_right_iff.mpr fun h ↦ (Finset.notMem_singleton.mp hm₂ h).elim
  have hg₂ : Summable g₂ := summable_of_ne_finset_zero (s := {L - k}) fun m₂ hm₂ ↦
    ite_eq_right_iff.mpr fun h ↦ (Finset.notMem_singleton.mp hm₂ h).elim
  have hsplit : ∀ m₂ : ℤ, f m₂ = g₁ m₂ + g₂ m₂ + r m₂ := fun m₂ ↦ by
    dsimp only [g₁, g₂, r]
    by_cases h1 : m₂ = -k
    · subst h1; simp [h12_ne]
    · by_cases h2 : m₂ = L - k
      · subst h2; simp [h12_ne.symm, show k + (L - k) = L by omega]
      · by_cases h0 : m₂ = 0
        · subst h0; simp [f, hq₀, show k ≠ 0 from hk0, show (0 : ℤ) ≠ L - k from h2]
        · have hk1 : k + m₂ ≠ 0 := by omega
          have hk2 : k + m₂ ≠ L := by omega
          simp [h1, h2, h0, hk1, hk2]
  have hr_sum : Summable r := by
    have heq : r = fun m₂ ↦ f m₂ - g₁ m₂ - g₂ m₂ := by ext m₂; rw [hsplit m₂]; ring
    rw [heq]; exact (hf_sum.sub hg₁).sub hg₂
  rw [tsum_congr hsplit, (hg₁.add hg₂).tsum_add hr_sum, hg₁.tsum_add hg₂, tsum_ite_eq, tsum_ite_eq]
  have hf1 : f (-k) = potentialFourierCoeff q (-k) * ⟪hillMode ν m_res, (Ψ : HillSpace)⟫_ℂ := by
    dsimp only [f]; rw [show m_res - k - -k = m_res by omega]
  have hf2 :
      f (L - k) = potentialFourierCoeff q (L - k) * ⟪hillMode ν m_opp, (Ψ : HillSpace)⟫_ℂ := by
    dsimp only [f]
    have hidx : m_res - k - (L - k) = m_opp := by
      rcases hs with rfl | rfl <;> dsimp only [m_res, m_opp, L] <;> simp <;> omega
    rw [hidx]
  rw [hf1, hf2]
  congr 1
  refine tsum_congr fun m₂ ↦ ?_
  dsimp only [r, f]
  by_cases hcond : m₂ = 0 ∨ k + m₂ = 0 ∨ k + m₂ = L
  · simp [hcond]
  · simp only [hcond, ↓reduceIte]
    push Not at hcond
    rcases hcond with ⟨_, hkm0, hkmL⟩
    have hidx : m_res - k - m₂ = m_res - (k + m₂) := by omega
    rw [hidx, inner_mode_eq_potentialModeInner_div hq hΨ
      (by rw [hev_eq]; exact hsep (k + m₂) hkm0 hkmL), hev_eq]

private lemma tsum_prod_factor_summable {f : ℤ × ℤ → ℂ} (hf : Summable f) :
    Summable (fun m₁ : ℤ ↦ ∑' m₂ : ℤ, f (m₁, m₂)) := by
  have hnorm : Summable (fun m₁ : ℤ ↦ ∑' m₂ : ℤ, ‖f (m₁, m₂)‖) := by
    have hf_sig : Summable (fun u : (_ : ℤ) × ℤ ↦ ‖f (u.1, u.2)‖) :=
      (Equiv.sigmaEquivProd ℤ ℤ).summable_iff.mpr hf.norm
    exact hf_sig.sigma
  exact Summable.of_norm_bounded hnorm fun m₁ ↦ norm_tsum_le_tsum_norm (hf.prod_factor m₁).norm

private lemma sep_shift_of_ite {ν m : ℕ} {z : ℂ} {s : ℤ} (hs : s = 1 ∨ s = -1)
    (hsep : ∀ k : ℤ, k ≠ 0 → k ≠ s * (2 * (m : ℤ) + (ν : ℤ)) →
      2 * Real.pi ^ 2 * ((|k| : ℝ) * |(s * (2 * (m : ℤ) + (ν : ℤ))) - k|) ≤
        ‖eigenvalueShift ν z ((m : ℤ) + (if s = 1 then -k else k))‖)
    {k : ℤ} (hk0 : k ≠ 0) (hkL : k ≠ s * (2 * (m : ℤ) + (ν : ℤ))) :
    2 * Real.pi ^ 2 * ((|k| : ℝ) * |(s * (2 * (m : ℤ) + (ν : ℤ))) - k|) ≤
      ‖eigenvalueShift ν z ((m : ℤ) - s * k)‖ := by
  rcases hs with rfl | rfl
  · simpa only [one_mul, ← sub_eq_add_neg, ↓reduceIte] using hsep k hk0 hkL
  · simpa only [show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte, neg_mul, sub_neg_eq_add, one_mul] using
      hsep k hk0 hkL

private lemma add_ite_neg_eq_sub_mul {m : ℕ} {s : ℤ} (hs : s = 1 ∨ s = -1) (k : ℤ) :
    (m : ℤ) + (if s = 1 then -k else k) = (m : ℤ) - s * k := by
  rcases hs with rfl | rfl <;> simp [sub_eq_add_neg]

private lemma summable_oneDim_shift' {ν m : ℕ} {q : ℝ → ℂ} {z : ℂ} {s : ℤ}
    (hq : IntegrableOn q (Icc (0 : ℝ) 1) volume) (hs : s = 1 ∨ s = -1)
    (hsep : ∀ k : ℤ, k ≠ 0 → k ≠ s * (2 * (m : ℤ) + (ν : ℤ)) →
      2 * Real.pi ^ 2 * ((|k| : ℝ) * |(s * (2 * (m : ℤ) + (ν : ℤ))) - k|) ≤
        ‖eigenvalueShift ν z ((m : ℤ) + (if s = 1 then -k else k))‖)
    (b : ℤ → ℂ) (hb : ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℤ, ‖b k‖ ≤ B) :
    Summable (fun k : ℤ ↦
      if k = 0 ∨ k = s * (2 * (m : ℤ) + (ν : ℤ)) then (0 : ℂ) else
        potentialFourierCoeff q k * b k /
          eigenvalueShift ν z ((m : ℤ) + (if s = 1 then -k else k))) := by
  simp_rw [add_ite_neg_eq_sub_mul hs]
  exact summable_oneDim_shift hq (fun _ hk0 hkL ↦ sep_shift_of_ite hs hsep hk0 hkL) b hb

private lemma summable_twoDim_shift' {ν m : ℕ} {q : ℝ → ℂ} {z : ℂ} {s : ℤ}
    (hq : IntegrableOn q (Icc (0 : ℝ) 1) volume) (hs : s = 1 ∨ s = -1)
    (hsep : ∀ k : ℤ, k ≠ 0 → k ≠ s * (2 * (m : ℤ) + (ν : ℤ)) →
      2 * Real.pi ^ 2 * ((|k| : ℝ) * |(s * (2 * (m : ℤ) + (ν : ℤ))) - k|) ≤
        ‖eigenvalueShift ν z ((m : ℤ) + (if s = 1 then -k else k))‖)
    (b : ℤ × ℤ → ℂ) (hb : ∃ B : ℝ, 0 ≤ B ∧ ∀ p : ℤ × ℤ, ‖b p‖ ≤ B) :
    Summable (fun p : ℤ × ℤ ↦
      if p.1 = 0 ∨ p.2 = 0 ∨ p.1 = s * (2 * (m : ℤ) + (ν : ℤ)) ∨
          p.1 + p.2 = 0 ∨ p.1 + p.2 = s * (2 * (m : ℤ) + (ν : ℤ)) then (0 : ℂ) else
        potentialFourierCoeff q p.1 * potentialFourierCoeff q p.2 * b p /
          (eigenvalueShift ν z ((m : ℤ) + (if s = 1 then -p.1 else p.1)) *
            eigenvalueShift ν z ((m : ℤ) + (if s = 1 then -(p.1 + p.2) else p.1 + p.2)))) := by
  simp_rw [add_ite_neg_eq_sub_mul hs]
  exact summable_twoDim_shift hq (fun _ hk0 hkL ↦ sep_shift_of_ite hs hsep hk0 hkL) b hb

private lemma summable_threeDim_shift' {ν m : ℕ} {q : ℝ → ℂ} {z : ℂ} {s : ℤ}
    (hq : IntegrableOn q (Icc (0 : ℝ) 1) volume) (hs : s = 1 ∨ s = -1)
    (hsep : ∀ k : ℤ, k ≠ 0 → k ≠ s * (2 * (m : ℤ) + (ν : ℤ)) →
      2 * Real.pi ^ 2 * ((|k| : ℝ) * |(s * (2 * (m : ℤ) + (ν : ℤ))) - k|) ≤
        ‖eigenvalueShift ν z ((m : ℤ) + (if s = 1 then -k else k))‖)
    (b : ℤ × ℤ × ℤ → ℂ) (hb : ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℤ × ℤ × ℤ, ‖b t‖ ≤ B) :
    Summable (fun t : ℤ × ℤ × ℤ ↦
      if t.1 = 0 ∨ t.2.1 = 0 ∨ t.2.2 = 0 ∨
          t.1 = s * (2 * (m : ℤ) + (ν : ℤ)) ∨
          t.1 + t.2.1 = 0 ∨ t.1 + t.2.1 = s * (2 * (m : ℤ) + (ν : ℤ)) ∨
          t.1 + t.2.1 + t.2.2 = 0 ∨
          t.1 + t.2.1 + t.2.2 = s * (2 * (m : ℤ) + (ν : ℤ)) then (0 : ℂ) else
        potentialFourierCoeff q t.1 * potentialFourierCoeff q t.2.1 *
            potentialFourierCoeff q t.2.2 * b t /
          (eigenvalueShift ν z ((m : ℤ) + (if s = 1 then -t.1 else t.1)) *
            eigenvalueShift ν z ((m : ℤ) + (if s = 1 then -(t.1 + t.2.1) else t.1 + t.2.1)) *
            eigenvalueShift ν z
              ((m : ℤ) + (if s = 1 then -(t.1 + t.2.1 + t.2.2) else t.1 + t.2.1 + t.2.2)))) := by
  simp_rw [add_ite_neg_eq_sub_mul hs]
  exact summable_threeDim_shift hq (fun _ hk0 hkL ↦ sep_shift_of_ite hs hsep hk0 hkL) b hb

private lemma fourier_iteration_first_general {ν m : ℕ} {q : ℝ → ℂ} {z : ℂ}
    {Ψ : (hillOperator q ((-1 : ℂ) ^ ν)).domain}
    (hq : IntegrableOn q (Icc (0 : ℝ) 1) volume) (hq₀ : potentialFourierCoeff q 0 = 0)
    (hΨ : hillOperator q ((-1 : ℂ) ^ ν) Ψ = z • (Ψ : HillSpace))
    (hm : 1 ≤ m) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (hsep : ∀ k : ℤ, k ≠ 0 → k ≠ s * (2 * (m : ℤ) + (ν : ℤ)) →
      2 * Real.pi ^ 2 * ((|k| : ℝ) * |(s * (2 * (m : ℤ) + (ν : ℤ))) - k|) ≤
        ‖eigenvalueShift ν z ((m : ℤ) + (if s = 1 then -k else k))‖ ∧
      eigenvalueShift ν z ((m : ℤ) + (if s = 1 then -k else k)) ≠ 0) :
    let m_res : ℤ := if s = 1 then (m : ℤ) else -(m : ℤ) - (ν : ℤ)
    let m_opp : ℤ := if s = 1 then -(m : ℤ) - (ν : ℤ) else (m : ℤ)
    let L : ℤ := s * (2 * (m : ℤ) + (ν : ℤ))
    let u₀ : ℂ := ⟪hillMode ν m_res, (Ψ : HillSpace)⟫_ℂ
    let v₀ : ℂ := ⟪hillMode ν m_opp, (Ψ : HillSpace)⟫_ℂ
    let sh : ℤ → ℤ := fun k ↦ (m : ℤ) + (if s = 1 then -k else k)
    (eigenvalueShift ν z (m : ℤ) -
        ∑' m₁ : ℤ, if m₁ = 0 ∨ m₁ = L then 0 else
          potentialFourierCoeff q m₁ * potentialFourierCoeff q (-m₁) /
            eigenvalueShift ν z (sh m₁)) * u₀ =
      (potentialFourierCoeff q L +
        ∑' m₁ : ℤ, if m₁ = 0 ∨ m₁ = L then 0 else
          potentialFourierCoeff q m₁ * potentialFourierCoeff q (L - m₁) /
            eigenvalueShift ν z (sh m₁)) * v₀ +
        ∑' p : ℤ × ℤ,
          if p.1 = 0 ∨ p.2 = 0 ∨ p.1 = L ∨ p.1 + p.2 = 0 ∨ p.1 + p.2 = L then 0 else
            potentialFourierCoeff q p.1 * potentialFourierCoeff q p.2 *
                potentialModeInner ν Ψ (m_res - (p.1 + p.2)) /
              (eigenvalueShift ν z (sh p.1) * eigenvalueShift ν z (sh (p.1 + p.2))) := by
  intro m_res m_opp L u₀ v₀ sh
  obtain ⟨B, hB, hpot_le⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ l : ℤ, ‖potentialModeInner ν Ψ l‖ ≤ B :=
    ⟨potentialFourierSup q * ∑' n : ℤ, ‖⟪hillMode ν n, (Ψ : HillSpace)⟫_ℂ‖,
      mul_nonneg (potentialFourierSup_nonneg q) (tsum_nonneg fun _ ↦ norm_nonneg _),
      fun l ↦ norm_potentialModeInner_le_sup_mul_tsum hq Ψ l⟩
  have hsep_q : ∀ k : ℤ, k ≠ 0 → k ≠ L →
      2 * Real.pi ^ 2 * ((|k| : ℝ) * |L - k|) ≤ ‖eigenvalueShift ν z (sh k)‖ :=
    fun k hk0 hkL ↦ (hsep k hk0 hkL).1
  have hsep_ne : ∀ k : ℤ, k ≠ 0 → k ≠ L → eigenvalueShift ν z (sh k) ≠ 0 :=
    fun k hk0 hkL ↦ (hsep k hk0 hkL).2
  let A_t : ℤ → ℂ := fun m₁ ↦ if m₁ = 0 ∨ m₁ = L then 0 else
    potentialFourierCoeff q m₁ * potentialFourierCoeff q (-m₁) / eigenvalueShift ν z (sh m₁)
  let B_t : ℤ → ℂ := fun m₁ ↦ if m₁ = 0 ∨ m₁ = L then 0 else
    potentialFourierCoeff q m₁ * potentialFourierCoeff q (L - m₁) / eigenvalueShift ν z (sh m₁)
  let R_p : ℤ × ℤ → ℂ := fun p ↦
    if p.1 = 0 ∨ p.2 = 0 ∨ p.1 = L ∨ p.1 + p.2 = 0 ∨ p.1 + p.2 = L then 0 else
      potentialFourierCoeff q p.1 * potentialFourierCoeff q p.2 *
          potentialModeInner ν Ψ (m_res - (p.1 + p.2)) /
        (eigenvalueShift ν z (sh p.1) * eigenvalueShift ν z (sh (p.1 + p.2)))
  have hA_sum : Summable A_t :=
    summable_oneDim_shift' hq hs hsep_q (fun k ↦ potentialFourierCoeff q (-k))
      ⟨potentialFourierSup q, potentialFourierSup_nonneg q,
        fun k ↦ norm_potentialFourierCoeff_le_sup hq (-k)⟩
  have hB_sum : Summable B_t :=
    summable_oneDim_shift' hq hs hsep_q (fun k ↦ potentialFourierCoeff q (L - k))
      ⟨potentialFourierSup q, potentialFourierSup_nonneg q,
        fun k ↦ norm_potentialFourierCoeff_le_sup hq (L - k)⟩
  have hR_sum : Summable R_p :=
    summable_twoDim_shift' hq hs hsep_q (fun p ↦ potentialModeInner ν Ψ (m_res - (p.1 + p.2)))
      ⟨B, hB, fun _ ↦ hpot_le _⟩
  have hR_outer : Summable (fun m₁ : ℤ ↦ ∑' m₂ : ℤ, R_p (m₁, m₂)) :=
    tsum_prod_factor_summable hR_sum
  have hstep_sum :
      (∑' m₁ : ℤ, if m₁ = 0 ∨ m₁ = L then 0 else
        potentialFourierCoeff q m₁ *
          (potentialModeInner ν Ψ (m_res - m₁) / eigenvalueShift ν z (sh m₁))) =
      (∑' m₁ : ℤ, A_t m₁) * u₀ + (∑' m₁ : ℤ, B_t m₁) * v₀ + ∑' p : ℤ × ℤ, R_p p := by
    have hmulA : (∑' m₁ : ℤ, A_t m₁) * u₀ = ∑' m₁ : ℤ, A_t m₁ * u₀ := tsum_mul_right.symm
    have hmulB : (∑' m₁ : ℤ, B_t m₁) * v₀ = ∑' m₁ : ℤ, B_t m₁ * v₀ := tsum_mul_right.symm
    rw [hmulA, hmulB, hR_sum.tsum_prod' (fun m₁ ↦ hR_sum.prod_factor m₁),
      ← (hA_sum.mul_right u₀).tsum_add (hB_sum.mul_right v₀),
      ← ((hA_sum.mul_right u₀).add (hB_sum.mul_right v₀)).tsum_add hR_outer]
    refine tsum_congr fun m₁ ↦ ?_
    by_cases hm₁ : m₁ = 0 ∨ m₁ = L
    · have hR_zero : (∑' m₂ : ℤ, R_p (m₁, m₂)) = 0 := by
        rw [show (fun m₂ : ℤ ↦ R_p (m₁, m₂)) = fun _ ↦ 0 from funext fun m₂ ↦ by
          dsimp only [R_p]
          rcases hm₁ with h0 | hL
          · simp [h0]
          · simp [hL]]
        exact tsum_zero
      dsimp only [A_t, B_t]
      simp [hm₁, hR_zero]
    · push Not at hm₁
      have hstep := potentialModeInner_step_eq hq hq₀ hΨ hm hs hsep_ne hm₁.1 hm₁.2
      dsimp only [A_t, B_t, R_p]
      simp only [hm₁.1, hm₁.2, or_self, ↓reduceIte]
      rw [hstep]
      have hprod_mul :
          (potentialFourierCoeff q m₁ / eigenvalueShift ν z (sh m₁)) *
            ∑' m₂ : ℤ,
              (if m₂ = 0 ∨ m₁ + m₂ = 0 ∨ m₁ + m₂ = L then 0 else
                potentialFourierCoeff q m₂ *
                  (potentialModeInner ν Ψ (m_res - (m₁ + m₂)) /
                    eigenvalueShift ν z (sh (m₁ + m₂)))) =
            ∑' m₂ : ℤ,
              if m₁ = 0 ∨ m₂ = 0 ∨ m₁ = L ∨ m₁ + m₂ = 0 ∨ m₁ + m₂ = L then 0 else
                potentialFourierCoeff q m₁ * potentialFourierCoeff q m₂ *
                    potentialModeInner ν Ψ (m_res - (m₁ + m₂)) /
                  (eigenvalueShift ν z (sh m₁) * eigenvalueShift ν z (sh (m₁ + m₂))) := by
        rw [← tsum_mul_left]
        refine tsum_congr fun m₂ ↦ ?_
        simp only [hm₁.1, hm₁.2, false_or]
        split_ifs <;> ring
      calc
        potentialFourierCoeff q m₁ *
            ((potentialFourierCoeff q (-m₁) * u₀ + potentialFourierCoeff q (L - m₁) * v₀ +
              ∑' m₂ : ℤ,
                if m₂ = 0 ∨ m₁ + m₂ = 0 ∨ m₁ + m₂ = L then 0 else
                  potentialFourierCoeff q m₂ *
                    (potentialModeInner ν Ψ (m_res - (m₁ + m₂)) /
                      eigenvalueShift ν z (sh (m₁ + m₂)))) / eigenvalueShift ν z (sh m₁))
            = (potentialFourierCoeff q m₁ * potentialFourierCoeff q (-m₁) /
                  eigenvalueShift ν z (sh m₁)) * u₀ +
                (potentialFourierCoeff q m₁ * potentialFourierCoeff q (L - m₁) /
                  eigenvalueShift ν z (sh m₁)) * v₀ +
                (potentialFourierCoeff q m₁ / eigenvalueShift ν z (sh m₁)) *
                  ∑' m₂ : ℤ,
                    if m₂ = 0 ∨ m₁ + m₂ = 0 ∨ m₁ + m₂ = L then 0 else
                      potentialFourierCoeff q m₂ *
                        (potentialModeInner ν Ψ (m_res - (m₁ + m₂)) /
                          eigenvalueShift ν z (sh (m₁ + m₂))) := by ring
        _ = (potentialFourierCoeff q m₁ * potentialFourierCoeff q (-m₁) /
                  eigenvalueShift ν z (sh m₁)) * u₀ +
                (potentialFourierCoeff q m₁ * potentialFourierCoeff q (L - m₁) /
                  eigenvalueShift ν z (sh m₁)) * v₀ +
                ∑' m₂ : ℤ,
                  if m₁ = 0 ∨ m₂ = 0 ∨ m₁ = L ∨ m₁ + m₂ = 0 ∨ m₁ + m₂ = L then 0 else
                    potentialFourierCoeff q m₁ * potentialFourierCoeff q m₂ *
                        potentialModeInner ν Ψ (m_res - (m₁ + m₂)) /
                      (eigenvalueShift ν z (sh m₁) * eigenvalueShift ν z (sh (m₁ + m₂))) := by
          rw [hprod_mul]
        _ = (potentialFourierCoeff q m₁ * potentialFourierCoeff q (-m₁) /
                  eigenvalueShift ν z (sh m₁)) * u₀ +
                (potentialFourierCoeff q m₁ * potentialFourierCoeff q (L - m₁) /
                  eigenvalueShift ν z (sh m₁)) * v₀ +
                ∑' m₂ : ℤ,
                  if False ∨ m₂ = 0 ∨ False ∨ m₁ + m₂ = 0 ∨ m₁ + m₂ = L then 0 else
                    potentialFourierCoeff q m₁ * potentialFourierCoeff q m₂ *
                        potentialModeInner ν Ψ (m_res - (m₁ + m₂)) /
                      (eigenvalueShift ν z (sh m₁) * eigenvalueShift ν z (sh (m₁ + m₂))) := by
          simp only [hm₁.1, hm₁.2, false_or]
  have hbase : eigenvalueShift ν z (m : ℤ) * u₀ =
      potentialFourierCoeff q L * v₀ +
        ∑' m₁ : ℤ, if m₁ = 0 ∨ m₁ = L then 0 else
          potentialFourierCoeff q m₁ *
            (potentialModeInner ν Ψ (m_res - m₁) / eigenvalueShift ν z (sh m₁)) := by
    have h0 : eigenvalueShift ν z (m : ℤ) * u₀ =
        potentialFourierCoeff q L * v₀ +
          ∑' m₁ : ℤ, if m₁ = 0 ∨ m₁ = L then 0 else
            potentialFourierCoeff q m₁ * ⟪hillMode ν (m_res - m₁), (Ψ : HillSpace)⟫_ℂ := by
      rcases hs with rfl | rfl
      · dsimp only [m_res, m_opp, L, u₀, v₀]
        simp only [one_mul, ↓reduceIte]
        exact eigenvalueShift_mul_mode_pos_eq hq hq₀ hΨ m hm
      · dsimp only [m_res, m_opp, L, u₀, v₀]
        simp only [show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte, neg_mul, one_mul]
        exact eigenvalueShift_mul_mode_neg_eq hq hq₀ hΨ m hm
    rw [h0]
    congr 1
    refine tsum_congr fun m₁ ↦ ?_
    split_ifs with hm₁
    · rfl
    · push Not at hm₁
      have hev : eigenvalueShift ν z (m_res - m₁) = eigenvalueShift ν z (sh m₁) := by
        rcases hs with rfl | rfl
        · simp [m_res, sh, sub_eq_add_neg]
        · simp only [m_res, sh, show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte]
          rw [show -(m : ℤ) - (ν : ℤ) - m₁ = -((m : ℤ) + m₁) - (ν : ℤ) by omega,
            eigenvalueShift_neg_sub]
      rw [inner_mode_eq_potentialModeInner_div hq hΨ (by rw [hev]; exact hsep_ne m₁ hm₁.1 hm₁.2),
        hev]
  have hfinal := hbase.trans (congrArg (potentialFourierCoeff q L * v₀ + ·) hstep_sum)
  dsimp only [A_t, B_t, R_p] at hfinal
  linear_combination hfinal

private lemma tsum_triple_prod_eq_pair {α : Type*} [NormedAddCommGroup α] [CompleteSpace α]
    {g : ℤ × ℤ × ℤ → α} (hg : Summable g) :
    (∑' t : ℤ × ℤ × ℤ, g t) = ∑' p : ℤ × ℤ, ∑' m₃ : ℤ, g (p.1, p.2, m₃) := by
  let e : (ℤ × ℤ) × ℤ ≃ ℤ × ℤ × ℤ :=
    { toFun := fun u ↦ (u.1.1, u.1.2, u.2)
      invFun := fun t ↦ ((t.1, t.2.1), t.2.2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [← e.tsum_eq]
  have hg' : Summable (fun u : (ℤ × ℤ) × ℤ ↦ g (u.1.1, u.1.2, u.2)) :=
    e.summable_iff.mpr hg
  exact hg'.tsum_prod' fun p ↦ hg'.prod_factor p

private lemma tsum_triple_outer_summable {g : ℤ × ℤ × ℤ → ℂ} (hg : Summable g) :
    Summable (fun p : ℤ × ℤ ↦ ∑' m₃ : ℤ, g (p.1, p.2, m₃)) := by
  let e : (ℤ × ℤ) × ℤ ≃ ℤ × ℤ × ℤ :=
    { toFun := fun u ↦ (u.1.1, u.1.2, u.2)
      invFun := fun t ↦ ((t.1, t.2.1), t.2.2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  have hg' : Summable (fun u : (ℤ × ℤ) × ℤ ↦ g (u.1.1, u.1.2, u.2)) := e.summable_iff.mpr hg
  have hg_sig : Summable (fun u : (_ : ℤ × ℤ) × ℤ ↦ ‖g (u.1.1, u.1.2, u.2)‖) :=
    (Equiv.sigmaEquivProd (ℤ × ℤ) ℤ).summable_iff.mpr hg'.norm
  have hnorm : Summable (fun p : ℤ × ℤ ↦ ∑' m₃ : ℤ, ‖g (p.1, p.2, m₃)‖) := hg_sig.sigma
  exact Summable.of_norm_bounded hnorm fun p ↦ norm_tsum_le_tsum_norm (hg'.prod_factor p).norm

private lemma mul_div_add_tsum_eq {c A B u v D : ℂ} {P : ℤ → Prop} [DecidablePred P]
    {Q : ℤ → Prop} [DecidablePred Q] {f : ℤ → ℂ} (hPQ : ∀ k : ℤ, Q k ↔ P k) :
    c * (A * u + B * v + ∑' k : ℤ, if P k then 0 else f k) / D =
      (c * A / D) * u + (c * B / D) * v + ∑' k : ℤ, if Q k then 0 else c * f k / D := by
  have hprod : (c / D) * (∑' k : ℤ, if P k then 0 else f k) =
      ∑' k : ℤ, if Q k then 0 else c * f k / D := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [if_congr (hPQ k) rfl rfl]
    split_ifs <;> ring
  calc
    c * (A * u + B * v + ∑' k : ℤ, if P k then 0 else f k) / D
        = (c * A / D) * u + (c * B / D) * v +
            (c / D) * ∑' k : ℤ, if P k then 0 else f k := by ring
    _ = (c * A / D) * u + (c * B / D) * v + ∑' k : ℤ, if Q k then 0 else c * f k / D := by
        rw [hprod]

private lemma fourier_iteration_second_general {ν m : ℕ} {q : ℝ → ℂ} {z : ℂ}
    {Ψ : (hillOperator q ((-1 : ℂ) ^ ν)).domain}
    (hq : IntegrableOn q (Icc (0 : ℝ) 1) volume) (hq₀ : potentialFourierCoeff q 0 = 0)
    (hΨ : hillOperator q ((-1 : ℂ) ^ ν) Ψ = z • (Ψ : HillSpace))
    (hm : 1 ≤ m) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (hsep : ∀ k : ℤ, k ≠ 0 → k ≠ s * (2 * (m : ℤ) + (ν : ℤ)) →
      2 * Real.pi ^ 2 * ((|k| : ℝ) * |(s * (2 * (m : ℤ) + (ν : ℤ))) - k|) ≤
        ‖eigenvalueShift ν z ((m : ℤ) + (if s = 1 then -k else k))‖ ∧
      eigenvalueShift ν z ((m : ℤ) + (if s = 1 then -k else k)) ≠ 0) :
    let m_res : ℤ := if s = 1 then (m : ℤ) else -(m : ℤ) - (ν : ℤ)
    let m_opp : ℤ := if s = 1 then -(m : ℤ) - (ν : ℤ) else (m : ℤ)
    let L : ℤ := s * (2 * (m : ℤ) + (ν : ℤ))
    let u₀ : ℂ := ⟪hillMode ν m_res, (Ψ : HillSpace)⟫_ℂ
    let v₀ : ℂ := ⟪hillMode ν m_opp, (Ψ : HillSpace)⟫_ℂ
    let sh : ℤ → ℤ := fun k ↦ (m : ℤ) + (if s = 1 then -k else k)
    (eigenvalueShift ν z (m : ℤ) -
        (∑' m₁ : ℤ, if m₁ = 0 ∨ m₁ = L then 0 else
          potentialFourierCoeff q m₁ * potentialFourierCoeff q (-m₁) /
            eigenvalueShift ν z (sh m₁)) -
        ∑' p : ℤ × ℤ,
          if p.1 = 0 ∨ p.2 = 0 ∨ p.1 = L ∨ p.1 + p.2 = 0 ∨ p.1 + p.2 = L then 0 else
            potentialFourierCoeff q p.1 * potentialFourierCoeff q p.2 *
                potentialFourierCoeff q (-p.1 - p.2) /
              (eigenvalueShift ν z (sh p.1) * eigenvalueShift ν z (sh (p.1 + p.2)))) * u₀ =
      (potentialFourierCoeff q L +
        (∑' m₁ : ℤ, if m₁ = 0 ∨ m₁ = L then 0 else
          potentialFourierCoeff q m₁ * potentialFourierCoeff q (L - m₁) /
            eigenvalueShift ν z (sh m₁)) +
        ∑' p : ℤ × ℤ,
          if p.1 = 0 ∨ p.2 = 0 ∨ p.1 = L ∨ p.1 + p.2 = 0 ∨ p.1 + p.2 = L then 0 else
            potentialFourierCoeff q p.1 * potentialFourierCoeff q p.2 *
                potentialFourierCoeff q (L - p.1 - p.2) /
              (eigenvalueShift ν z (sh p.1) * eigenvalueShift ν z (sh (p.1 + p.2)))) * v₀ +
        ∑' t : ℤ × ℤ × ℤ,
          if t.1 = 0 ∨ t.2.1 = 0 ∨ t.2.2 = 0 ∨ t.1 = L ∨
              t.1 + t.2.1 = 0 ∨ t.1 + t.2.1 = L ∨
              t.1 + t.2.1 + t.2.2 = 0 ∨ t.1 + t.2.1 + t.2.2 = L then 0 else
            potentialFourierCoeff q t.1 * potentialFourierCoeff q t.2.1 *
                potentialFourierCoeff q t.2.2 *
                potentialModeInner ν Ψ (m_res - (t.1 + t.2.1 + t.2.2)) /
              (eigenvalueShift ν z (sh t.1) * eigenvalueShift ν z (sh (t.1 + t.2.1)) *
                eigenvalueShift ν z (sh (t.1 + t.2.1 + t.2.2))) := by
  intro m_res m_opp L u₀ v₀ sh
  have hfirst := fourier_iteration_first_general hq hq₀ hΨ hm hs hsep
  dsimp only at hfirst
  obtain ⟨B, hB, hpot_le⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ l : ℤ, ‖potentialModeInner ν Ψ l‖ ≤ B :=
    ⟨potentialFourierSup q * ∑' n : ℤ, ‖⟪hillMode ν n, (Ψ : HillSpace)⟫_ℂ‖,
      mul_nonneg (potentialFourierSup_nonneg q) (tsum_nonneg fun _ ↦ norm_nonneg _),
      fun l ↦ norm_potentialModeInner_le_sup_mul_tsum hq Ψ l⟩
  have hsep_q : ∀ k : ℤ, k ≠ 0 → k ≠ L →
      2 * Real.pi ^ 2 * ((|k| : ℝ) * |L - k|) ≤ ‖eigenvalueShift ν z (sh k)‖ :=
    fun k hk0 hkL ↦ (hsep k hk0 hkL).1
  have hsep_ne : ∀ k : ℤ, k ≠ 0 → k ≠ L → eigenvalueShift ν z (sh k) ≠ 0 :=
    fun k hk0 hkL ↦ (hsep k hk0 hkL).2
  let A₂ : ℤ × ℤ → ℂ := fun p ↦
    if p.1 = 0 ∨ p.2 = 0 ∨ p.1 = L ∨ p.1 + p.2 = 0 ∨ p.1 + p.2 = L then 0 else
      potentialFourierCoeff q p.1 * potentialFourierCoeff q p.2 *
          potentialFourierCoeff q (-p.1 - p.2) /
        (eigenvalueShift ν z (sh p.1) * eigenvalueShift ν z (sh (p.1 + p.2)))
  let B₂ : ℤ × ℤ → ℂ := fun p ↦
    if p.1 = 0 ∨ p.2 = 0 ∨ p.1 = L ∨ p.1 + p.2 = 0 ∨ p.1 + p.2 = L then 0 else
      potentialFourierCoeff q p.1 * potentialFourierCoeff q p.2 *
          potentialFourierCoeff q (L - p.1 - p.2) /
        (eigenvalueShift ν z (sh p.1) * eigenvalueShift ν z (sh (p.1 + p.2)))
  let R₂ : ℤ × ℤ × ℤ → ℂ := fun t ↦
    if t.1 = 0 ∨ t.2.1 = 0 ∨ t.2.2 = 0 ∨ t.1 = L ∨
        t.1 + t.2.1 = 0 ∨ t.1 + t.2.1 = L ∨
        t.1 + t.2.1 + t.2.2 = 0 ∨ t.1 + t.2.1 + t.2.2 = L then 0 else
      potentialFourierCoeff q t.1 * potentialFourierCoeff q t.2.1 *
          potentialFourierCoeff q t.2.2 *
          potentialModeInner ν Ψ (m_res - (t.1 + t.2.1 + t.2.2)) /
        (eigenvalueShift ν z (sh t.1) * eigenvalueShift ν z (sh (t.1 + t.2.1)) *
          eigenvalueShift ν z (sh (t.1 + t.2.1 + t.2.2)))
  have hA₂_sum : Summable A₂ :=
    summable_twoDim_shift' hq hs hsep_q (fun p ↦ potentialFourierCoeff q (-p.1 - p.2))
      ⟨potentialFourierSup q, potentialFourierSup_nonneg q,
        fun p ↦ norm_potentialFourierCoeff_le_sup hq _⟩
  have hB₂_sum : Summable B₂ :=
    summable_twoDim_shift' hq hs hsep_q (fun p ↦ potentialFourierCoeff q (L - p.1 - p.2))
      ⟨potentialFourierSup q, potentialFourierSup_nonneg q,
        fun p ↦ norm_potentialFourierCoeff_le_sup hq _⟩
  have hR₂_sum : Summable R₂ :=
    summable_threeDim_shift' hq hs hsep_q
      (fun t ↦ potentialModeInner ν Ψ (m_res - (t.1 + t.2.1 + t.2.2))) ⟨B, hB, fun _ ↦ hpot_le _⟩
  have hR₂_outer : Summable (fun p : ℤ × ℤ ↦ ∑' m₃ : ℤ, R₂ (p.1, p.2, m₃)) :=
    tsum_triple_outer_summable hR₂_sum
  have hstep2 :
      (∑' p : ℤ × ℤ,
        if p.1 = 0 ∨ p.2 = 0 ∨ p.1 = L ∨ p.1 + p.2 = 0 ∨ p.1 + p.2 = L then 0 else
          potentialFourierCoeff q p.1 * potentialFourierCoeff q p.2 *
              potentialModeInner ν Ψ (m_res - (p.1 + p.2)) /
            (eigenvalueShift ν z (sh p.1) * eigenvalueShift ν z (sh (p.1 + p.2)))) =
      (∑' p : ℤ × ℤ, A₂ p) * u₀ + (∑' p : ℤ × ℤ, B₂ p) * v₀ + ∑' t : ℤ × ℤ × ℤ, R₂ t := by
    have hmulA : (∑' p : ℤ × ℤ, A₂ p) * u₀ = ∑' p : ℤ × ℤ, A₂ p * u₀ := tsum_mul_right.symm
    have hmulB : (∑' p : ℤ × ℤ, B₂ p) * v₀ = ∑' p : ℤ × ℤ, B₂ p * v₀ := tsum_mul_right.symm
    rw [hmulA, hmulB, tsum_triple_prod_eq_pair hR₂_sum,
      ← (hA₂_sum.mul_right u₀).tsum_add (hB₂_sum.mul_right v₀),
      ← ((hA₂_sum.mul_right u₀).add (hB₂_sum.mul_right v₀)).tsum_add hR₂_outer]
    refine tsum_congr fun p ↦ ?_
    by_cases hp : p.1 = 0 ∨ p.2 = 0 ∨ p.1 = L ∨ p.1 + p.2 = 0 ∨ p.1 + p.2 = L
    · have hRz : (∑' m₃ : ℤ, R₂ (p.1, p.2, m₃)) = 0 := by
        rw [show (fun m₃ : ℤ ↦ R₂ (p.1, p.2, m₃)) = fun _ ↦ 0 from funext fun m₃ ↦ by
          dsimp only [R₂]
          rcases hp with h | h | h | h | h <;> simp [h]]
        exact tsum_zero
      dsimp only [A₂, B₂]
      simp [hp, hRz]
    · push Not at hp
      rcases hp with ⟨hp1, hp2, hpL, hps0, hpsL⟩
      have hstep : potentialModeInner ν Ψ (m_res - (p.1 + p.2)) =
          potentialFourierCoeff q (-(p.1 + p.2)) * u₀ +
            potentialFourierCoeff q (L - (p.1 + p.2)) * v₀ +
            ∑' m₃ : ℤ,
              if m₃ = 0 ∨ p.1 + p.2 + m₃ = 0 ∨ p.1 + p.2 + m₃ = L then 0 else
                potentialFourierCoeff q m₃ *
                  (potentialModeInner ν Ψ (m_res - (p.1 + p.2 + m₃)) /
                    eigenvalueShift ν z (sh (p.1 + p.2 + m₃))) :=
        potentialModeInner_step_eq hq hq₀ hΨ hm hs hsep_ne hps0 hpsL
      dsimp only [A₂, B₂, R₂]
      simp only [hp1, hp2, hpL, hps0, hpsL, or_self, ↓reduceIte]
      rw [hstep, show -(p.1 + p.2) = -p.1 - p.2 by omega,
        show L - (p.1 + p.2) = L - p.1 - p.2 by omega]
      refine (mul_div_add_tsum_eq
        (Q := fun m₃ : ℤ ↦ False ∨ False ∨ m₃ = 0 ∨ False ∨ False ∨ False ∨
          p.1 + p.2 + m₃ = 0 ∨ p.1 + p.2 + m₃ = L)
        (fun m₃ ↦ by simp)).trans ?_
      congr 1
      refine tsum_congr fun m₃ ↦ ?_
      by_cases hc : False ∨ False ∨ m₃ = 0 ∨ False ∨ False ∨ False ∨
          p.1 + p.2 + m₃ = 0 ∨ p.1 + p.2 + m₃ = L
      · simp only [hc, ↓reduceIte]
      · simp only [hc, ↓reduceIte]; ring
  rw [hstep2] at hfirst
  dsimp only [A₂, B₂, R₂] at hfirst
  linear_combination hfirst

/-- First-order Fourier iteration at $+m$ (`main.tex` Eq. (16)):
$[\Lambda_{m,\nu}(z) - a_1(\nu, q, z, m)] u =
[q_{2m+\nu} + b_1(\nu, q, z, m)] v + R_1(\nu, q, z, \Psi, m)$. -/
theorem fourier_iteration_first_pos {ν m : ℕ} {q : ℝ → ℂ} {z : ℂ}
    {Ψ : (hillOperator q ((-1 : ℂ) ^ ν)).domain}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume)
    (hq₀ : potentialFourierCoeff q 0 = 0)
    (hΨ : hillOperator q ((-1 : ℂ) ^ ν) Ψ = z • (Ψ : HillSpace))
    (hm : 1 ≤ m)
    (hsep : ∀ k : ℤ, k ≠ 0 → k ≠ 2 * (m : ℤ) + (ν : ℤ) →
      2 * Real.pi ^ 2 * ((|k| : ℝ) * |(2 * (m : ℤ) + (ν : ℤ)) - k|) ≤
        ‖eigenvalueShift ν z ((m : ℤ) - k)‖ ∧
      eigenvalueShift ν z ((m : ℤ) - k) ≠ 0) :
    (eigenvalueShift ν z (m : ℤ) - a1Sum ν q z m) * ⟪hillMode ν (m : ℤ), (Ψ : HillSpace)⟫_ℂ =
      (potentialFourierCoeff q (2 * (m : ℤ) + (ν : ℤ)) + b1Sum ν q z m) *
          ⟪hillMode ν (-(m : ℤ) - (ν : ℤ)), (Ψ : HillSpace)⟫_ℂ +
        r1Rem ν z Ψ m := by
  have h := fourier_iteration_first_general hq hq₀ hΨ hm (Or.inl rfl) (fun k hk0 hkL ↦ by
    simpa only [one_mul, ↓reduceIte, ← sub_eq_add_neg] using hsep k hk0 (by simpa using hkL))
  simpa only [one_mul, ↓reduceIte, ← sub_eq_add_neg, sub_sub, a1Sum_def, b1Sum_def, r1Rem_def]
    using h

/-- Second-order Fourier iteration at $+m$ (`main.tex` Eq. (17)):
$[\Lambda_{m,\nu}(z) - a_1 - a_2] u = [q_{2m+\nu} + b_1 + b_2] v + R_2$. -/
theorem fourier_iteration_second_pos {ν m : ℕ} {q : ℝ → ℂ} {z : ℂ}
    {Ψ : (hillOperator q ((-1 : ℂ) ^ ν)).domain}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume)
    (hq₀ : potentialFourierCoeff q 0 = 0)
    (hΨ : hillOperator q ((-1 : ℂ) ^ ν) Ψ = z • (Ψ : HillSpace))
    (hm : 1 ≤ m)
    (hsep : ∀ k : ℤ, k ≠ 0 → k ≠ 2 * (m : ℤ) + (ν : ℤ) →
      2 * Real.pi ^ 2 * ((|k| : ℝ) * |(2 * (m : ℤ) + (ν : ℤ)) - k|) ≤
        ‖eigenvalueShift ν z ((m : ℤ) - k)‖ ∧
      eigenvalueShift ν z ((m : ℤ) - k) ≠ 0) :
    (eigenvalueShift ν z (m : ℤ) - a1Sum ν q z m - a2Sum ν q z m) *
        ⟪hillMode ν (m : ℤ), (Ψ : HillSpace)⟫_ℂ =
      (potentialFourierCoeff q (2 * (m : ℤ) + (ν : ℤ)) + b1Sum ν q z m + b2Sum ν q z m) *
          ⟪hillMode ν (-(m : ℤ) - (ν : ℤ)), (Ψ : HillSpace)⟫_ℂ +
        r2Rem ν z Ψ m := by
  have h := fourier_iteration_second_general hq hq₀ hΨ hm (Or.inl rfl) (fun k hk0 hkL ↦ by
    simpa only [one_mul, ↓reduceIte, ← sub_eq_add_neg] using hsep k hk0 (by simpa using hkL))
  simpa only [one_mul, ↓reduceIte, ← sub_eq_add_neg, sub_sub, a1Sum_def, a2Sum_def, b1Sum_def,
    b2Sum_def, r2Rem_def, add_assoc] using h

/-- First-order Fourier iteration at $-m-\nu$ (`main.tex` Eq. (24)):
$[\Lambda_{m,\nu}(z) - a'_1(\nu, q, z, m)] v =
[q_{-(2m+\nu)} + b'_1(\nu, q, z, m)] u + R'_1(\nu, q, z, \Psi, m)$. -/
theorem fourier_iteration_first_neg {ν m : ℕ} {q : ℝ → ℂ} {z : ℂ}
    {Ψ : (hillOperator q ((-1 : ℂ) ^ ν)).domain}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume)
    (hq₀ : potentialFourierCoeff q 0 = 0)
    (hΨ : hillOperator q ((-1 : ℂ) ^ ν) Ψ = z • (Ψ : HillSpace))
    (hm : 1 ≤ m)
    (hsep : ∀ k : ℤ, k ≠ 0 → k ≠ -(2 * (m : ℤ) + (ν : ℤ)) →
      2 * Real.pi ^ 2 * ((|k| : ℝ) * |(2 * (m : ℤ) + (ν : ℤ)) + k|) ≤
        ‖eigenvalueShift ν z ((m : ℤ) + k)‖ ∧
      eigenvalueShift ν z ((m : ℤ) + k) ≠ 0) :
    (eigenvalueShift ν z (m : ℤ) - a1PrimeSum ν q z m) *
        ⟪hillMode ν (-(m : ℤ) - (ν : ℤ)), (Ψ : HillSpace)⟫_ℂ =
      (potentialFourierCoeff q (-(2 * (m : ℤ) + (ν : ℤ))) + b1PrimeSum ν q z m) *
          ⟪hillMode ν (m : ℤ), (Ψ : HillSpace)⟫_ℂ +
        r1PrimeRem ν z Ψ m := by
  have h := fourier_iteration_first_general hq hq₀ hΨ hm (Or.inr rfl) (fun k hk0 hkL ↦ by
    simp only [show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte, neg_mul, one_mul] at hkL ⊢
    rw [show |-(2 * (m : ℤ) + (ν : ℤ)) - k| = |(2 * (m : ℤ) + (ν : ℤ)) + k| by
      rw [← abs_neg]; congr 1; omega]
    exact hsep k hk0 hkL)
  simp only [show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte, neg_mul, one_mul] at h
  rw [a1PrimeSum_def, b1PrimeSum_def, r1PrimeRem_def]
  have hcongr_r1 : (∑' p : ℤ × ℤ,
      if p.1 = 0 ∨ p.2 = 0 ∨ p.1 = -(2 * (m : ℤ) + (ν : ℤ)) ∨
          p.1 + p.2 = 0 ∨ p.1 + p.2 = -(2 * (m : ℤ) + (ν : ℤ)) then 0 else
        potentialFourierCoeff q p.1 * potentialFourierCoeff q p.2 *
            potentialModeInner ν Ψ (-(m : ℤ) - (ν : ℤ) - (p.1 + p.2)) /
          (eigenvalueShift ν z ((m : ℤ) + p.1) * eigenvalueShift ν z ((m : ℤ) + (p.1 + p.2)))) =
      ∑' p : ℤ × ℤ,
        if p.1 = 0 ∨ p.2 = 0 ∨ p.1 = -(2 * (m : ℤ) + (ν : ℤ)) ∨
            p.1 + p.2 = 0 ∨ p.1 + p.2 = -(2 * (m : ℤ) + (ν : ℤ)) then 0 else
          potentialFourierCoeff q p.1 * potentialFourierCoeff q p.2 *
              potentialModeInner ν Ψ (-(m : ℤ) - (ν : ℤ) - p.1 - p.2) /
            (eigenvalueShift ν z ((m : ℤ) + p.1) * eigenvalueShift ν z ((m : ℤ) + p.1 + p.2)) := by
    refine tsum_congr fun p ↦ ?_
    split_ifs
    · rfl
    · rw [show -(m : ℤ) - (ν : ℤ) - (p.1 + p.2) = -(m : ℤ) - (ν : ℤ) - p.1 - p.2 by omega,
        show (m : ℤ) + (p.1 + p.2) = (m : ℤ) + p.1 + p.2 by omega]
  rw [← hcongr_r1]
  exact h

/-- Second-order Fourier iteration at $-m-\nu$ (`main.tex` Eq. (25), with printed coefficient
$q_{2m} \mapsto q_{-(2m+\nu)}$ adjusted):
$[\Lambda_{m,\nu}(z) - a'_1 - a'_2] v = [q_{-(2m+\nu)} + b'_1 + b'_2] u + R'_2$. -/
theorem fourier_iteration_second_neg {ν m : ℕ} {q : ℝ → ℂ} {z : ℂ}
    {Ψ : (hillOperator q ((-1 : ℂ) ^ ν)).domain}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume)
    (hq₀ : potentialFourierCoeff q 0 = 0)
    (hΨ : hillOperator q ((-1 : ℂ) ^ ν) Ψ = z • (Ψ : HillSpace))
    (hm : 1 ≤ m)
    (hsep : ∀ k : ℤ, k ≠ 0 → k ≠ -(2 * (m : ℤ) + (ν : ℤ)) →
      2 * Real.pi ^ 2 * ((|k| : ℝ) * |(2 * (m : ℤ) + (ν : ℤ)) + k|) ≤
        ‖eigenvalueShift ν z ((m : ℤ) + k)‖ ∧
      eigenvalueShift ν z ((m : ℤ) + k) ≠ 0) :
    (eigenvalueShift ν z (m : ℤ) - a1PrimeSum ν q z m - a2PrimeSum ν q z m) *
        ⟪hillMode ν (-(m : ℤ) - (ν : ℤ)), (Ψ : HillSpace)⟫_ℂ =
      (potentialFourierCoeff q (-(2 * (m : ℤ) + (ν : ℤ))) + b1PrimeSum ν q z m +
          b2PrimeSum ν q z m) *
          ⟪hillMode ν (m : ℤ), (Ψ : HillSpace)⟫_ℂ +
        r2PrimeRem ν z Ψ m := by
  have h := fourier_iteration_second_general hq hq₀ hΨ hm (Or.inr rfl) (fun k hk0 hkL ↦ by
    simp only [show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte, neg_mul, one_mul] at hkL ⊢
    rw [show |-(2 * (m : ℤ) + (ν : ℤ)) - k| = |(2 * (m : ℤ) + (ν : ℤ)) + k| by
      rw [← abs_neg]; congr 1; omega]
    exact hsep k hk0 hkL)
  simp only [show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte, neg_mul, one_mul] at h
  rw [a1PrimeSum_def, a2PrimeSum_def, b1PrimeSum_def, b2PrimeSum_def, r2PrimeRem_def]
  have hcongr_b2 : (∑' p : ℤ × ℤ,
      if p.1 = 0 ∨ p.2 = 0 ∨ p.1 = -(2 * (m : ℤ) + (ν : ℤ)) ∨
          p.1 + p.2 = 0 ∨ p.1 + p.2 = -(2 * (m : ℤ) + (ν : ℤ)) then 0 else
        potentialFourierCoeff q p.1 * potentialFourierCoeff q p.2 *
            potentialFourierCoeff q (-p.1 - p.2) /
          (eigenvalueShift ν z ((m : ℤ) + p.1) * eigenvalueShift ν z ((m : ℤ) + (p.1 + p.2)))) =
      ∑' p : ℤ × ℤ,
        if p.1 = 0 ∨ p.2 = 0 ∨ p.1 = -(2 * (m : ℤ) + (ν : ℤ)) ∨
            p.1 + p.2 = 0 ∨ p.1 + p.2 = -(2 * (m : ℤ) + (ν : ℤ)) then 0 else
          potentialFourierCoeff q p.1 * potentialFourierCoeff q p.2 *
              potentialFourierCoeff q (-p.1 - p.2) /
            (eigenvalueShift ν z ((m : ℤ) + p.1) * eigenvalueShift ν z ((m : ℤ) + p.1 + p.2)) := by
    refine tsum_congr fun p ↦ ?_
    split_ifs
    · rfl
    · rw [show (m : ℤ) + (p.1 + p.2) = (m : ℤ) + p.1 + p.2 by omega]
  have hcongr_c2 : (∑' p : ℤ × ℤ,
      if p.1 = 0 ∨ p.2 = 0 ∨ p.1 = -(2 * (m : ℤ) + (ν : ℤ)) ∨
          p.1 + p.2 = 0 ∨ p.1 + p.2 = -(2 * (m : ℤ) + (ν : ℤ)) then 0 else
        potentialFourierCoeff q p.1 * potentialFourierCoeff q p.2 *
            potentialFourierCoeff q (-(2 * (m : ℤ) + (ν : ℤ)) - p.1 - p.2) /
          (eigenvalueShift ν z ((m : ℤ) + p.1) * eigenvalueShift ν z ((m : ℤ) + (p.1 + p.2)))) =
      ∑' p : ℤ × ℤ,
        if p.1 = 0 ∨ p.2 = 0 ∨ p.1 = -(2 * (m : ℤ) + (ν : ℤ)) ∨
            p.1 + p.2 = 0 ∨ p.1 + p.2 = -(2 * (m : ℤ) + (ν : ℤ)) then 0 else
          potentialFourierCoeff q p.1 * potentialFourierCoeff q p.2 *
              potentialFourierCoeff q (-(2 * (m : ℤ) + (ν : ℤ)) - p.1 - p.2) /
            (eigenvalueShift ν z ((m : ℤ) + p.1) * eigenvalueShift ν z ((m : ℤ) + p.1 + p.2)) := by
    refine tsum_congr fun p ↦ ?_
    split_ifs
    · rfl
    · rw [show (m : ℤ) + (p.1 + p.2) = (m : ℤ) + p.1 + p.2 by omega]
  have hcongr_r2 : (∑' t : ℤ × ℤ × ℤ,
      if t.1 = 0 ∨ t.2.1 = 0 ∨ t.2.2 = 0 ∨ t.1 = -(2 * (m : ℤ) + (ν : ℤ)) ∨
          t.1 + t.2.1 = 0 ∨ t.1 + t.2.1 = -(2 * (m : ℤ) + (ν : ℤ)) ∨
          t.1 + t.2.1 + t.2.2 = 0 ∨ t.1 + t.2.1 + t.2.2 = -(2 * (m : ℤ) + (ν : ℤ)) then 0 else
        potentialFourierCoeff q t.1 * potentialFourierCoeff q t.2.1 *
            potentialFourierCoeff q t.2.2 *
            potentialModeInner ν Ψ (-(m : ℤ) - (ν : ℤ) - (t.1 + t.2.1 + t.2.2)) /
          (eigenvalueShift ν z ((m : ℤ) + t.1) * eigenvalueShift ν z ((m : ℤ) + (t.1 + t.2.1)) *
            eigenvalueShift ν z ((m : ℤ) + (t.1 + t.2.1 + t.2.2)))) =
      ∑' t : ℤ × ℤ × ℤ,
        if t.1 = 0 ∨ t.2.1 = 0 ∨ t.2.2 = 0 ∨ t.1 = -(2 * (m : ℤ) + (ν : ℤ)) ∨
            t.1 + t.2.1 = 0 ∨ t.1 + t.2.1 = -(2 * (m : ℤ) + (ν : ℤ)) ∨
            t.1 + t.2.1 + t.2.2 = 0 ∨ t.1 + t.2.1 + t.2.2 = -(2 * (m : ℤ) + (ν : ℤ)) then 0 else
          potentialFourierCoeff q t.1 * potentialFourierCoeff q t.2.1 *
              potentialFourierCoeff q t.2.2 *
              potentialModeInner ν Ψ (-(m : ℤ) - (ν : ℤ) - t.1 - t.2.1 - t.2.2) /
            (eigenvalueShift ν z ((m : ℤ) + t.1) * eigenvalueShift ν z ((m : ℤ) + t.1 + t.2.1) *
              eigenvalueShift ν z ((m : ℤ) + t.1 + t.2.1 + t.2.2)) := by
    refine tsum_congr fun t ↦ ?_
    split_ifs
    · rfl
    · rw [show -(m : ℤ) - (ν : ℤ) - (t.1 + t.2.1 + t.2.2) =
            -(m : ℤ) - (ν : ℤ) - t.1 - t.2.1 - t.2.2 by omega,
        show (m : ℤ) + (t.1 + t.2.1) = (m : ℤ) + t.1 + t.2.1 by omega,
        show (m : ℤ) + (t.1 + t.2.1 + t.2.2) = (m : ℤ) + t.1 + t.2.1 + t.2.2 by omega]
  rw [← hcongr_b2, ← hcongr_c2, ← hcongr_r2]
  exact h

private lemma norm_twoDim_rem_le {ν m : ℕ} {q : ℝ → ℂ} {z : ℂ} {s : ℤ}
    (hq : IntegrableOn q (Icc (0 : ℝ) 1) volume) (hs : s = 1 ∨ s = -1)
    (hsep : ∀ k : ℤ, k ≠ 0 → k ≠ s * (2 * (m : ℤ) + (ν : ℤ)) →
      2 * Real.pi ^ 2 * ((|k| : ℝ) * |(s * (2 * (m : ℤ) + (ν : ℤ))) - k|) ≤
        ‖eigenvalueShift ν z ((m : ℤ) + (if s = 1 then -k else k))‖)
    {C₀ : ℝ}
    (hharm : (∑' k : ℤ, if k = 0 ∨ k = ((2 * m + ν : ℕ) : ℤ) then (0 : ℝ)
      else 1 / ((|k| : ℝ) * |((2 * m + ν : ℕ) : ℤ) - k|)) ≤
      C₀ * Real.log ((2 * m + ν : ℕ) : ℝ) / ((2 * m + ν : ℕ) : ℝ))
    (b : ℤ × ℤ → ℂ) (hb : ∀ p : ℤ × ℤ, ‖b p‖ ≤ 3 * potentialFourierSup q) :
    ‖∑' p : ℤ × ℤ,
      if p.1 = 0 ∨ p.2 = 0 ∨ p.1 = s * (2 * (m : ℤ) + (ν : ℤ)) ∨
          p.1 + p.2 = 0 ∨ p.1 + p.2 = s * (2 * (m : ℤ) + (ν : ℤ)) then 0 else
        potentialFourierCoeff q p.1 * potentialFourierCoeff q p.2 * b p /
          (eigenvalueShift ν z ((m : ℤ) + (if s = 1 then -p.1 else p.1)) *
            eigenvalueShift ν z ((m : ℤ) + (if s = 1 then -(p.1 + p.2) else p.1 + p.2)))‖ ≤
      (potentialFourierSup q ^ 2 * (3 * potentialFourierSup q) / (4 * Real.pi ^ 4)) *
        (C₀ * Real.log ((2 * m + ν : ℕ) : ℝ) / ((2 * m + ν : ℕ) : ℝ)) ^ 2 := by
  set M : ℝ := potentialFourierSup q
  have hM_nn : 0 ≤ M := potentialFourierSup_nonneg q
  set K : ℕ := 2 * m + ν
  set L : ℤ := s * (2 * (m : ℤ) + (ν : ℤ))
  have hK_eq : (K : ℤ) = 2 * (m : ℤ) + (ν : ℤ) := by omega
  have hsum_orig : Summable (fun p : ℤ × ℤ ↦
      if p.1 = 0 ∨ p.2 = 0 ∨ p.1 = L ∨ p.1 + p.2 = 0 ∨ p.1 + p.2 = L then (0 : ℂ) else
        potentialFourierCoeff q p.1 * potentialFourierCoeff q p.2 * b p /
          (eigenvalueShift ν z ((m : ℤ) + (if s = 1 then -p.1 else p.1)) *
            eigenvalueShift ν z ((m : ℤ) + (if s = 1 then -(p.1 + p.2) else p.1 + p.2)))) :=
    summable_twoDim_shift' hq hs hsep b ⟨3 * M, by positivity, hb⟩
  let g_s : ℤ → ℝ := fun k ↦ if k = 0 ∨ k = L then (0 : ℝ) else 1 / ((|k| : ℝ) * |L - k|)
  let g_K : ℤ → ℝ := fun k ↦
    if k = 0 ∨ k = (K : ℤ) then (0 : ℝ) else 1 / ((|k| : ℝ) * |(K : ℤ) - k|)
  have hg_K_sum : Summable g_K := summable_inv_natAbs_mul_sub (K : ℤ)
  have hg_s_sum : Summable g_s := summable_inv_natAbs_mul_sub L
  have htsum_g : (∑' k : ℤ, g_s k) = ∑' k : ℤ, g_K k := by
    rcases hs with rfl | rfl
    · simp [g_s, g_K, L, hK_eq]
    · rw [← (Equiv.neg ℤ).tsum_eq]
      refine tsum_congr fun k ↦ ?_
      simp only [Equiv.neg_apply, g_s, g_K, L, hK_eq]
      have hiff : (-k = 0 ∨ -k = (-1 : ℤ) * (2 * (m : ℤ) + (ν : ℤ))) ↔
          (k = 0 ∨ k = 2 * (m : ℤ) + (ν : ℤ)) := by omega
      rw [if_congr hiff rfl rfl]
      split_ifs with h
      · rfl
      · rw [Int.cast_neg, abs_neg,
          show (-1 : ℤ) * (2 * (m : ℤ) + (ν : ℤ)) - -k = -(2 * (m : ℤ) + (ν : ℤ) - k) by omega,
          abs_neg]
  have hnorm_sum : (∑' p : ℤ × ℤ, ‖if p.1 = 0 ∨ p.2 = 0 ∨ p.1 = L ∨ p.1 + p.2 = 0 ∨
        p.1 + p.2 = L then (0 : ℂ) else
        potentialFourierCoeff q p.1 * potentialFourierCoeff q p.2 * b p /
          (eigenvalueShift ν z ((m : ℤ) + (if s = 1 then -p.1 else p.1)) *
            eigenvalueShift ν z ((m : ℤ) + (if s = 1 then -(p.1 + p.2) else p.1 + p.2)))‖) ≤
      (M ^ 2 * (3 * M) / (4 * Real.pi ^ 4)) * (∑' k : ℤ, g_K k) ^ 2 := by
    let shear : ℤ × ℤ ≃ ℤ × ℤ :=
      { toFun := fun p ↦ (p.1, p.2 - p.1), invFun := fun p ↦ (p.1, p.1 + p.2)
        left_inv := fun ⟨a, c⟩ ↦ by simp, right_inv := fun ⟨a, c⟩ ↦ by simp }
    rw [← shear.tsum_eq]
    have hg_nn : ∀ k : ℤ, 0 ≤ g_s k := fun k ↦ by dsimp only [g_s]; split_ifs <;> positivity
    have hprod_sum : Summable (fun p : ℤ × ℤ ↦
        (M ^ 2 * (3 * M) / (4 * Real.pi ^ 4)) * (g_s p.1 * g_s p.2)) :=
      (hg_s_sum.mul_of_nonneg hg_s_sum hg_nn hg_nn).mul_left _
    have hpt : ∀ p : ℤ × ℤ,
        ‖if (shear p).1 = 0 ∨ (shear p).2 = 0 ∨ (shear p).1 = L ∨
            (shear p).1 + (shear p).2 = 0 ∨ (shear p).1 + (shear p).2 = L then (0 : ℂ) else
          potentialFourierCoeff q (shear p).1 * potentialFourierCoeff q (shear p).2 * b (shear p) /
            (eigenvalueShift ν z ((m : ℤ) + (if s = 1 then -(shear p).1 else (shear p).1)) *
              eigenvalueShift ν z ((m : ℤ) +
                (if s = 1 then -((shear p).1 + (shear p).2) else (shear p).1 + (shear p).2)))‖ ≤
          (M ^ 2 * (3 * M) / (4 * Real.pi ^ 4)) * (g_s p.1 * g_s p.2) := fun ⟨a, w⟩ ↦ by
      dsimp only [shear, Equiv.coe_fn_mk]
      have haw : a + (w - a) = w := by omega
      simp_rw [haw]
      by_cases hc : a = 0 ∨ w - a = 0 ∨ a = L ∨ w = 0 ∨ w = L
      · simp only [hc, ↓reduceIte, norm_zero]
        exact mul_nonneg (by positivity) (mul_nonneg (hg_nn a) (hg_nn w))
      · simp only [hc, ↓reduceIte]
        push Not at hc
        rcases hc with ⟨ha0, _, haL, hw0, hwL⟩
        have hga : g_s a = 1 / ((|a| : ℝ) * |L - a|) :=
          by dsimp only [g_s]; exact ite_eq_right_iff.mpr fun h ↦ (h.elim ha0 haL).elim
        have hgw : g_s w = 1 / ((|w| : ℝ) * |L - w|) :=
          by dsimp only [g_s]; exact ite_eq_right_iff.mpr fun h ↦ (h.elim hw0 hwL).elim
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
        have hden_le : 4 * Real.pi ^ 4 * (((|a| : ℝ) * |L - a|) * ((|w| : ℝ) * |L - w|)) ≤
            ‖eigenvalueShift ν z ((m : ℤ) + (if s = 1 then -a else a)) *
              eigenvalueShift ν z ((m : ℤ) + (if s = 1 then -w else w))‖ := by
          rw [norm_mul]
          calc
            4 * Real.pi ^ 4 * (((|a| : ℝ) * |L - a|) * ((|w| : ℝ) * |L - w|))
                = (2 * Real.pi ^ 2 * ((|a| : ℝ) * |L - a|)) *
                    (2 * Real.pi ^ 2 * ((|w| : ℝ) * |L - w|)) := by ring
            _ ≤ ‖eigenvalueShift ν z ((m : ℤ) + (if s = 1 then -a else a))‖ *
                  ‖eigenvalueShift ν z ((m : ℤ) + (if s = 1 then -w else w))‖ :=
              mul_le_mul (hsep a ha0 haL) (hsep w hw0 hwL) (by positivity) (norm_nonneg _)
        have hnum : ‖potentialFourierCoeff q a * potentialFourierCoeff q (w - a) *
              b (a, w - a)‖ ≤ M ^ 2 * (3 * M) := by
          rw [norm_mul, norm_mul, sq]
          exact mul_le_mul (mul_le_mul (norm_potentialFourierCoeff_le_sup hq a)
            (norm_potentialFourierCoeff_le_sup hq (w - a)) (norm_nonneg _)
            (potentialFourierSup_nonneg q)) (hb (a, w - a)) (norm_nonneg _)
            (mul_nonneg (potentialFourierSup_nonneg q) (potentialFourierSup_nonneg q))
        rw [norm_div]
        have hstep_div := div_le_div₀ (by positivity) hnum (by positivity) hden_le
        exact hstep_div.trans_eq (by ring :
          M ^ 2 * (3 * M) / (4 * Real.pi ^ 4 * ((|a| : ℝ) * |L - a| * ((|w| : ℝ) * |L - w|))) =
            (M ^ 2 * (3 * M) / (4 * Real.pi ^ 4)) *
              (1 / ((|a| : ℝ) * |L - a|) * (1 / ((|w| : ℝ) * |L - w|))))
    have hsum_shear : Summable (fun p : ℤ × ℤ ↦
        ‖if (shear p).1 = 0 ∨ (shear p).2 = 0 ∨ (shear p).1 = L ∨
            (shear p).1 + (shear p).2 = 0 ∨ (shear p).1 + (shear p).2 = L then (0 : ℂ) else
          potentialFourierCoeff q (shear p).1 * potentialFourierCoeff q (shear p).2 * b (shear p) /
            (eigenvalueShift ν z ((m : ℤ) + (if s = 1 then -(shear p).1 else (shear p).1)) *
              eigenvalueShift ν z ((m : ℤ) +
                (if s = 1 then -((shear p).1 + (shear p).2) else (shear p).1 + (shear p).2)))‖) :=
      (shear.summable_iff.mpr hsum_orig.norm)
    calc
      _ ≤ ∑' p : ℤ × ℤ, (M ^ 2 * (3 * M) / (4 * Real.pi ^ 4)) * (g_s p.1 * g_s p.2) :=
        hsum_shear.tsum_le_tsum hpt hprod_sum
      _ = (M ^ 2 * (3 * M) / (4 * Real.pi ^ 4)) * ∑' p : ℤ × ℤ, g_s p.1 * g_s p.2 := tsum_mul_left
      _ = (M ^ 2 * (3 * M) / (4 * Real.pi ^ 4)) * ((∑' k : ℤ, g_s k) * ∑' k : ℤ, g_s k) := by
        congr 1
        exact (tsum_mul_tsum_of_summable_norm (hg_s_sum.norm) (hg_s_sum.norm)).symm
      _ = (M ^ 2 * (3 * M) / (4 * Real.pi ^ 4)) * (∑' k : ℤ, g_K k) ^ 2 := by
        rw [htsum_g, sq]
        ring
  have hsum_K_nn : 0 ≤ ∑' k : ℤ, g_K k :=
    tsum_nonneg fun k ↦ by dsimp only [g_K]; split_ifs <;> positivity
  refine (norm_tsum_le_tsum_norm hsum_orig.norm).trans (hnorm_sum.trans ?_)
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsum_K_nn hharm 2) (by positivity)

private lemma norm_threeDim_rem_term_le {ν m : ℕ} {q : ℝ → ℂ} {z : ℂ} {s : ℤ}
    (hq : IntegrableOn q (Icc (0 : ℝ) 1) volume)
    (hsep : ∀ k : ℤ, k ≠ 0 → k ≠ s * (2 * (m : ℤ) + (ν : ℤ)) →
      2 * Real.pi ^ 2 * ((|k| : ℝ) * |(s * (2 * (m : ℤ) + (ν : ℤ))) - k|) ≤
        ‖eigenvalueShift ν z ((m : ℤ) + (if s = 1 then -k else k))‖)
    {b : ℤ × ℤ × ℤ → ℂ} (hb : ∀ t : ℤ × ℤ × ℤ, ‖b t‖ ≤ 3 * potentialFourierSup q)
    (w₁ w₂ w₃ : ℤ) :
    let L : ℤ := s * (2 * (m : ℤ) + (ν : ℤ))
    let g_s : ℤ → ℝ := fun k ↦ if k = 0 ∨ k = L then (0 : ℝ) else 1 / ((|k| : ℝ) * |L - k|)
    ‖if w₁ = 0 ∨ w₂ - w₁ = 0 ∨ w₃ - w₂ = 0 ∨ w₁ = L ∨
        w₂ = 0 ∨ w₂ = L ∨ w₃ = 0 ∨ w₃ = L then (0 : ℂ) else
      potentialFourierCoeff q w₁ * potentialFourierCoeff q (w₂ - w₁) *
          potentialFourierCoeff q (w₃ - w₂) * b (w₁, w₂ - w₁, w₃ - w₂) /
        (eigenvalueShift ν z ((m : ℤ) + (if s = 1 then -w₁ else w₁)) *
          eigenvalueShift ν z ((m : ℤ) + (if s = 1 then -w₂ else w₂)) *
          eigenvalueShift ν z ((m : ℤ) + (if s = 1 then -w₃ else w₃)))‖ ≤
      (potentialFourierSup q ^ 3 * (3 * potentialFourierSup q) / (8 * Real.pi ^ 6)) *
        (g_s w₁ * (g_s w₂ * g_s w₃)) := by
  intro L g_s
  set M : ℝ := potentialFourierSup q
  have hM_nn : 0 ≤ M := potentialFourierSup_nonneg q
  have hg_nn : ∀ k : ℤ, 0 ≤ g_s k := fun k ↦ by dsimp only [g_s]; split_ifs <;> positivity
  by_cases hc : w₁ = 0 ∨ w₂ - w₁ = 0 ∨ w₃ - w₂ = 0 ∨ w₁ = L ∨
      w₂ = 0 ∨ w₂ = L ∨ w₃ = 0 ∨ w₃ = L
  · simp only [hc, ↓reduceIte, norm_zero]
    exact mul_nonneg (by positivity)
      (mul_nonneg (hg_nn w₁) (mul_nonneg (hg_nn w₂) (hg_nn w₃)))
  · simp only [hc, ↓reduceIte]
    push Not at hc
    rcases hc with ⟨hw₁0, _, _, hw₁L, hw₂0, hw₂L, hw₃0, hw₃L⟩
    have hg1 : g_s w₁ = 1 / ((|w₁| : ℝ) * |L - w₁|) :=
      by dsimp only [g_s]; exact ite_eq_right_iff.mpr fun h ↦ (h.elim hw₁0 hw₁L).elim
    have hg2 : g_s w₂ = 1 / ((|w₂| : ℝ) * |L - w₂|) :=
      by dsimp only [g_s]; exact ite_eq_right_iff.mpr fun h ↦ (h.elim hw₂0 hw₂L).elim
    have hg3 : g_s w₃ = 1 / ((|w₃| : ℝ) * |L - w₃|) :=
      by dsimp only [g_s]; exact ite_eq_right_iff.mpr fun h ↦ (h.elim hw₃0 hw₃L).elim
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
        ‖eigenvalueShift ν z ((m : ℤ) + (if s = 1 then -w₁ else w₁)) *
          eigenvalueShift ν z ((m : ℤ) + (if s = 1 then -w₂ else w₂)) *
          eigenvalueShift ν z ((m : ℤ) + (if s = 1 then -w₃ else w₃))‖ := by
      rw [norm_mul, norm_mul]
      have h23' := mul_le_mul (hsep w₂ hw₂0 hw₂L) (hsep w₃ hw₃0 hw₃L)
        (by positivity) (norm_nonneg _)
      calc
        8 * Real.pi ^ 6 * (((|w₁| : ℝ) * |L - w₁|) *
            (((|w₂| : ℝ) * |L - w₂|) * ((|w₃| : ℝ) * |L - w₃|)))
            = (2 * Real.pi ^ 2 * ((|w₁| : ℝ) * |L - w₁|)) *
                ((2 * Real.pi ^ 2 * ((|w₂| : ℝ) * |L - w₂|)) *
                  (2 * Real.pi ^ 2 * ((|w₃| : ℝ) * |L - w₃|))) := by ring
        _ ≤ ‖eigenvalueShift ν z ((m : ℤ) + (if s = 1 then -w₁ else w₁))‖ *
              (‖eigenvalueShift ν z ((m : ℤ) + (if s = 1 then -w₂ else w₂))‖ *
                ‖eigenvalueShift ν z ((m : ℤ) + (if s = 1 then -w₃ else w₃))‖) :=
          mul_le_mul (hsep w₁ hw₁0 hw₁L) h23' (by positivity) (norm_nonneg _)
        _ = (‖eigenvalueShift ν z ((m : ℤ) + (if s = 1 then -w₁ else w₁))‖ *
              ‖eigenvalueShift ν z ((m : ℤ) + (if s = 1 then -w₂ else w₂))‖) *
              ‖eigenvalueShift ν z ((m : ℤ) + (if s = 1 then -w₃ else w₃))‖ := by ring
    have hnum : ‖potentialFourierCoeff q w₁ * potentialFourierCoeff q (w₂ - w₁) *
          potentialFourierCoeff q (w₃ - w₂) * b (w₁, w₂ - w₁, w₃ - w₂)‖ ≤
        M ^ 3 * (3 * M) := by
      rw [norm_mul, norm_mul, norm_mul, show M ^ 3 = M * M * M by ring]
      refine mul_le_mul (mul_le_mul (mul_le_mul (norm_potentialFourierCoeff_le_sup hq w₁)
        (norm_potentialFourierCoeff_le_sup hq (w₂ - w₁)) (norm_nonneg _)
        (potentialFourierSup_nonneg q))
        (norm_potentialFourierCoeff_le_sup hq (w₃ - w₂)) (norm_nonneg _)
        (mul_nonneg (potentialFourierSup_nonneg q) (potentialFourierSup_nonneg q)))
        (hb (w₁, w₂ - w₁, w₃ - w₂)) (norm_nonneg _)
        (mul_nonneg (mul_nonneg (potentialFourierSup_nonneg q) (potentialFourierSup_nonneg q))
          (potentialFourierSup_nonneg q))
    rw [norm_div]
    have hstep_div := div_le_div₀ (by positivity) hnum (by positivity) hden_le
    exact hstep_div.trans_eq (by ring :
      M ^ 3 * (3 * M) / (8 * Real.pi ^ 6 *
          ((|w₁| : ℝ) * |L - w₁| * ((|w₂| : ℝ) * |L - w₂| * ((|w₃| : ℝ) * |L - w₃|)))) =
        (M ^ 3 * (3 * M) / (8 * Real.pi ^ 6)) *
          (1 / ((|w₁| : ℝ) * |L - w₁|) *
            (1 / ((|w₂| : ℝ) * |L - w₂|) * (1 / ((|w₃| : ℝ) * |L - w₃|)))))

private lemma norm_threeDim_rem_le {ν m : ℕ} {q : ℝ → ℂ} {z : ℂ} {s : ℤ}
    (hq : IntegrableOn q (Icc (0 : ℝ) 1) volume) (hs : s = 1 ∨ s = -1)
    (hsep : ∀ k : ℤ, k ≠ 0 → k ≠ s * (2 * (m : ℤ) + (ν : ℤ)) →
      2 * Real.pi ^ 2 * ((|k| : ℝ) * |(s * (2 * (m : ℤ) + (ν : ℤ))) - k|) ≤
        ‖eigenvalueShift ν z ((m : ℤ) + (if s = 1 then -k else k))‖)
    {C₀ : ℝ}
    (hharm : (∑' k : ℤ, if k = 0 ∨ k = ((2 * m + ν : ℕ) : ℤ) then (0 : ℝ)
      else 1 / ((|k| : ℝ) * |((2 * m + ν : ℕ) : ℤ) - k|)) ≤
      C₀ * Real.log ((2 * m + ν : ℕ) : ℝ) / ((2 * m + ν : ℕ) : ℝ))
    (b : ℤ × ℤ × ℤ → ℂ) (hb : ∀ t : ℤ × ℤ × ℤ, ‖b t‖ ≤ 3 * potentialFourierSup q) :
    ‖∑' t : ℤ × ℤ × ℤ,
      if t.1 = 0 ∨ t.2.1 = 0 ∨ t.2.2 = 0 ∨ t.1 = s * (2 * (m : ℤ) + (ν : ℤ)) ∨
          t.1 + t.2.1 = 0 ∨ t.1 + t.2.1 = s * (2 * (m : ℤ) + (ν : ℤ)) ∨
          t.1 + t.2.1 + t.2.2 = 0 ∨ t.1 + t.2.1 + t.2.2 = s * (2 * (m : ℤ) + (ν : ℤ)) then 0 else
        potentialFourierCoeff q t.1 * potentialFourierCoeff q t.2.1 *
            potentialFourierCoeff q t.2.2 * b t /
          (eigenvalueShift ν z ((m : ℤ) + (if s = 1 then -t.1 else t.1)) *
            eigenvalueShift ν z ((m : ℤ) + (if s = 1 then -(t.1 + t.2.1) else t.1 + t.2.1)) *
            eigenvalueShift ν z
              ((m : ℤ) + (if s = 1 then -(t.1 + t.2.1 + t.2.2) else t.1 + t.2.1 + t.2.2)))‖ ≤
      (potentialFourierSup q ^ 3 * (3 * potentialFourierSup q) / (8 * Real.pi ^ 6)) *
        (C₀ * Real.log ((2 * m + ν : ℕ) : ℝ) / ((2 * m + ν : ℕ) : ℝ)) ^ 3 := by
  set M : ℝ := potentialFourierSup q
  have hM_nn : 0 ≤ M := potentialFourierSup_nonneg q
  set K : ℕ := 2 * m + ν
  set L : ℤ := s * (2 * (m : ℤ) + (ν : ℤ))
  have hK_eq : (K : ℤ) = 2 * (m : ℤ) + (ν : ℤ) := by omega
  have hsum_orig : Summable (fun t : ℤ × ℤ × ℤ ↦
      if t.1 = 0 ∨ t.2.1 = 0 ∨ t.2.2 = 0 ∨ t.1 = L ∨
          t.1 + t.2.1 = 0 ∨ t.1 + t.2.1 = L ∨
          t.1 + t.2.1 + t.2.2 = 0 ∨ t.1 + t.2.1 + t.2.2 = L then (0 : ℂ) else
        potentialFourierCoeff q t.1 * potentialFourierCoeff q t.2.1 *
            potentialFourierCoeff q t.2.2 * b t /
          (eigenvalueShift ν z ((m : ℤ) + (if s = 1 then -t.1 else t.1)) *
            eigenvalueShift ν z ((m : ℤ) + (if s = 1 then -(t.1 + t.2.1) else t.1 + t.2.1)) *
            eigenvalueShift ν z
              ((m : ℤ) + (if s = 1 then -(t.1 + t.2.1 + t.2.2) else t.1 + t.2.1 + t.2.2)))) :=
    summable_threeDim_shift' hq hs hsep b ⟨3 * M, by positivity, hb⟩
  let g_s : ℤ → ℝ := fun k ↦ if k = 0 ∨ k = L then (0 : ℝ) else 1 / ((|k| : ℝ) * |L - k|)
  let g_K : ℤ → ℝ := fun k ↦
    if k = 0 ∨ k = (K : ℤ) then (0 : ℝ) else 1 / ((|k| : ℝ) * |(K : ℤ) - k|)
  have hg_s_sum : Summable g_s := summable_inv_natAbs_mul_sub L
  have htsum_g : (∑' k : ℤ, g_s k) = ∑' k : ℤ, g_K k := by
    rcases hs with rfl | rfl
    · simp [g_s, g_K, L, hK_eq]
    · rw [← (Equiv.neg ℤ).tsum_eq]
      refine tsum_congr fun k ↦ ?_
      simp only [Equiv.neg_apply, g_s, g_K, L, hK_eq]
      have hiff : (-k = 0 ∨ -k = (-1 : ℤ) * (2 * (m : ℤ) + (ν : ℤ))) ↔
          (k = 0 ∨ k = 2 * (m : ℤ) + (ν : ℤ)) := by omega
      rw [if_congr hiff rfl rfl]
      split_ifs with h
      · rfl
      · rw [Int.cast_neg, abs_neg,
          show (-1 : ℤ) * (2 * (m : ℤ) + (ν : ℤ)) - -k = -(2 * (m : ℤ) + (ν : ℤ) - k) by omega,
          abs_neg]
  have hnorm_sum : (∑' t : ℤ × ℤ × ℤ, ‖if t.1 = 0 ∨ t.2.1 = 0 ∨ t.2.2 = 0 ∨ t.1 = L ∨
        t.1 + t.2.1 = 0 ∨ t.1 + t.2.1 = L ∨
        t.1 + t.2.1 + t.2.2 = 0 ∨ t.1 + t.2.1 + t.2.2 = L then (0 : ℂ) else
        potentialFourierCoeff q t.1 * potentialFourierCoeff q t.2.1 *
            potentialFourierCoeff q t.2.2 * b t /
          (eigenvalueShift ν z ((m : ℤ) + (if s = 1 then -t.1 else t.1)) *
            eigenvalueShift ν z ((m : ℤ) + (if s = 1 then -(t.1 + t.2.1) else t.1 + t.2.1)) *
            eigenvalueShift ν z
              ((m : ℤ) + (if s = 1 then -(t.1 + t.2.1 + t.2.2) else t.1 + t.2.1 + t.2.2)))‖) ≤
      (M ^ 3 * (3 * M) / (8 * Real.pi ^ 6)) * (∑' k : ℤ, g_K k) ^ 3 := by
    let shear : ℤ × (ℤ × ℤ) ≃ ℤ × ℤ × ℤ :=
      { toFun := fun u ↦ (u.1, u.2.1 - u.1, u.2.2 - u.2.1)
        invFun := fun t ↦ (t.1, (t.1 + t.2.1, t.1 + t.2.1 + t.2.2))
        left_inv := fun ⟨w₁, w₂, w₃⟩ ↦ by dsimp; ext <;> dsimp <;> omega
        right_inv := fun ⟨a, b, c⟩ ↦ by dsimp; ext <;> dsimp <;> omega }
    rw [← shear.tsum_eq]
    have hg_nn : ∀ k : ℤ, 0 ≤ g_s k := fun k ↦ by dsimp only [g_s]; split_ifs <;> positivity
    have hg_prod2 : Summable (fun p : ℤ × ℤ ↦ g_s p.1 * g_s p.2) :=
      hg_s_sum.mul_of_nonneg hg_s_sum hg_nn hg_nn
    have hprod_sum : Summable (fun u : ℤ × (ℤ × ℤ) ↦
        (M ^ 3 * (3 * M) / (8 * Real.pi ^ 6)) * (g_s u.1 * (g_s u.2.1 * g_s u.2.2))) :=
      (hg_s_sum.mul_of_nonneg hg_prod2 hg_nn
        (fun p ↦ mul_nonneg (hg_nn p.1) (hg_nn p.2))).mul_left _
    have hpt : ∀ u : ℤ × (ℤ × ℤ),
        ‖if (shear u).1 = 0 ∨ (shear u).2.1 = 0 ∨ (shear u).2.2 = 0 ∨ (shear u).1 = L ∨
            (shear u).1 + (shear u).2.1 = 0 ∨ (shear u).1 + (shear u).2.1 = L ∨
            (shear u).1 + (shear u).2.1 + (shear u).2.2 = 0 ∨
            (shear u).1 + (shear u).2.1 + (shear u).2.2 = L then (0 : ℂ) else
          potentialFourierCoeff q (shear u).1 * potentialFourierCoeff q (shear u).2.1 *
              potentialFourierCoeff q (shear u).2.2 * b (shear u) /
            (eigenvalueShift ν z ((m : ℤ) + (if s = 1 then -(shear u).1 else (shear u).1)) *
              eigenvalueShift ν z ((m : ℤ) +
                (if s = 1 then -((shear u).1 + (shear u).2.1) else (shear u).1 + (shear u).2.1)) *
              eigenvalueShift ν z ((m : ℤ) +
                (if s = 1 then -((shear u).1 + (shear u).2.1 + (shear u).2.2)
                  else (shear u).1 + (shear u).2.1 + (shear u).2.2)))‖ ≤
          (M ^ 3 * (3 * M) / (8 * Real.pi ^ 6)) * (g_s u.1 * (g_s u.2.1 * g_s u.2.2)) :=
      fun ⟨w₁, w₂, w₃⟩ ↦ by
        dsimp only [shear, Equiv.coe_fn_mk]
        simp_rw [show w₁ + (w₂ - w₁) = w₂ by omega, show w₂ + (w₃ - w₂) = w₃ by omega]
        exact norm_threeDim_rem_term_le hq hsep hb w₁ w₂ w₃
    have hsum_shear := shear.summable_iff.mpr hsum_orig.norm
    calc
      _ ≤ ∑' u : ℤ × (ℤ × ℤ),
            (M ^ 3 * (3 * M) / (8 * Real.pi ^ 6)) * (g_s u.1 * (g_s u.2.1 * g_s u.2.2)) :=
        hsum_shear.tsum_le_tsum hpt hprod_sum
      _ = (M ^ 3 * (3 * M) / (8 * Real.pi ^ 6)) *
            ∑' u : ℤ × (ℤ × ℤ), g_s u.1 * (g_s u.2.1 * g_s u.2.2) := tsum_mul_left
      _ = (M ^ 3 * (3 * M) / (8 * Real.pi ^ 6)) *
            ((∑' k : ℤ, g_s k) * ∑' p : ℤ × ℤ, g_s p.1 * g_s p.2) := by
        congr 1
        exact (tsum_mul_tsum_of_summable_norm hg_s_sum.norm hg_prod2.norm).symm
      _ = (M ^ 3 * (3 * M) / (8 * Real.pi ^ 6)) *
            ((∑' k : ℤ, g_s k) * ((∑' k : ℤ, g_s k) * ∑' k : ℤ, g_s k)) := by
        congr 2
        exact (tsum_mul_tsum_of_summable_norm hg_s_sum.norm hg_s_sum.norm).symm
      _ = (M ^ 3 * (3 * M) / (8 * Real.pi ^ 6)) * (∑' k : ℤ, g_K k) ^ 3 := by
        rw [htsum_g, show (∑' k : ℤ, g_K k) * ((∑' k : ℤ, g_K k) * ∑' k : ℤ, g_K k) =
          (∑' k : ℤ, g_K k) ^ 3 by ring]
  have hsum_K_nn : 0 ≤ ∑' k : ℤ, g_K k :=
    tsum_nonneg fun k ↦ by dsimp only [g_K]; split_ifs <;> positivity
  refine (norm_tsum_le_tsum_norm hsum_orig.norm).trans (hnorm_sum.trans ?_)
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsum_K_nn hharm 3) (by positivity)

/-- **Iterated remainder estimates** (`main.tex` Eq. (23) and line 315):
for $m \ge N$ and normalized eigenpairs $(z, \Psi)$ with $|z - \mu_{m,\nu}| \le R$,
$|R_1(m)|, |R'_1(m)| \le C (\log (m + 2) / m)^2$ and
$|R_2(m)|, |R'_2(m)| \le C (\log (m + 2) / m)^3$. -/
theorem exists_norm_iteration_remainder_le (ν : ℕ) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) (R : ℝ) :
    ∃ N : ℕ, ∃ C > 0, 2 ≤ N ∧ ∀ m : ℕ, N ≤ m → ∀ z : ℂ,
      ‖z - unperturbedEigenvalue ν (m : ℤ)‖ ≤ R →
      ∀ Ψ : (hillOperator q ((-1 : ℂ) ^ ν)).domain,
        hillOperator q ((-1 : ℂ) ^ ν) Ψ = z • (Ψ : HillSpace) →
        ‖(Ψ : HillSpace)‖ = 1 →
        ‖r1Rem ν z Ψ m‖ ≤ C * (Real.log ((m : ℝ) + 2) / (m : ℝ)) ^ 2 ∧
          ‖r1PrimeRem ν z Ψ m‖ ≤ C * (Real.log ((m : ℝ) + 2) / (m : ℝ)) ^ 2 ∧
          ‖r2Rem ν z Ψ m‖ ≤ C * (Real.log ((m : ℝ) + 2) / (m : ℝ)) ^ 3 ∧
          ‖r2PrimeRem ν z Ψ m‖ ≤ C * (Real.log ((m : ℝ) + 2) / (m : ℝ)) ^ 3 := by
  obtain ⟨N₁, hN₁, hsep⟩ := exists_eigenvalueShift_separation ν R
  obtain ⟨N₂, _, hpot⟩ := exists_norm_potentialModeInner_le ν hq R
  obtain ⟨C₀, hC₀, hharm⟩ := exists_tsum_inv_natAbs_mul_sub_le_of_two_le
  set M : ℝ := potentialFourierSup q
  have hM_nn : 0 ≤ M := potentialFourierSup_nonneg q
  set Lν : ℝ := 1 + max (Real.log ((ν : ℝ) + 2)) 0
  have hLν_nn : 0 ≤ Lν := by positivity
  set D₂ : ℝ := (M ^ 2 * (3 * M) / (4 * Real.pi ^ 4)) * (C₀ * Lν) ^ 2
  set D₃ : ℝ := (M ^ 3 * (3 * M) / (8 * Real.pi ^ 6)) * (C₀ * Lν) ^ 3
  set C : ℝ := max (max D₂ D₃) 1
  refine ⟨max (max N₁ N₂) 2, C, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    le_max_right _ _, fun m hm z hz Ψ hΨ hnorm ↦ ?_⟩
  have hmN₁ : N₁ ≤ m := ((le_max_left _ _).trans (le_max_left _ _)).trans hm
  have hmN₂ : N₂ ≤ m := ((le_max_right _ _).trans (le_max_left _ _)).trans hm
  have hm2 : 2 ≤ m := (le_max_right _ _).trans hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  set K : ℕ := 2 * m + ν
  have hK2 : 2 ≤ K := by omega
  have hm_le_K : (m : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show m ≤ K by omega)
  have hlog_m_ge1 : 1 ≤ Real.log ((m : ℝ) + 2) := by
    have hm4 : Real.exp 1 ≤ (m : ℝ) + 2 := by
      have hm_r : (4 : ℝ) ≤ (m : ℝ) + 2 := by exact_mod_cast (show 4 ≤ m + 2 by omega)
      linarith [Real.exp_one_lt_d9]
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hm4
  have hlogK_le : Real.log (K : ℝ) / (K : ℝ) ≤
      Lν * (Real.log ((m : ℝ) + 2) / (m : ℝ)) := by
    have hK_le_prod : (K : ℝ) ≤ ((m : ℝ) + 2) * ((ν : ℝ) + 2) := by
      have hm2_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      have hν_nn : (0 : ℝ) ≤ (ν : ℝ) := Nat.cast_nonneg ν
      have hK_eq : (K : ℝ) = 2 * (m : ℝ) + (ν : ℝ) := by push_cast [K]; ring
      nlinarith
    have hlog_prod : Real.log (K : ℝ) ≤
        Real.log ((m : ℝ) + 2) + Real.log ((ν : ℝ) + 2) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      exact Real.log_le_log (by exact_mod_cast (show 0 < K by omega)) hK_le_prod
    have hlog_le : Real.log (K : ℝ) ≤ Lν * Real.log ((m : ℝ) + 2) := by
      have h1 : Real.log ((ν : ℝ) + 2) ≤ max (Real.log ((ν : ℝ) + 2)) 0 * Real.log ((m : ℝ) + 2) :=
        (le_max_left _ _).trans (le_mul_of_one_le_right (le_max_right _ _) hlog_m_ge1)
      dsimp only [Lν]
      linarith
    calc
      Real.log (K : ℝ) / (K : ℝ)
          ≤ (Lν * Real.log ((m : ℝ) + 2)) / (K : ℝ) :=
        div_le_div_of_nonneg_right hlog_le (by positivity)
      _ ≤ (Lν * Real.log ((m : ℝ) + 2)) / (m : ℝ) :=
        div_le_div_of_nonneg_left (mul_nonneg hLν_nn (by linarith)) hm_pos hm_le_K
      _ = Lν * (Real.log ((m : ℝ) + 2) / (m : ℝ)) := by ring
  have hC₀_log_le : C₀ * Real.log (K : ℝ) / (K : ℝ) ≤
      (C₀ * Lν) * (Real.log ((m : ℝ) + 2) / (m : ℝ)) := by
    rw [mul_div_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left hlogK_le hC₀.le
  have hC₀_log_nn : 0 ≤ C₀ * Real.log (K : ℝ) / (K : ℝ) := by
    have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
    have : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg hK_ge1
    positivity
  have hsep_pos : ∀ k : ℤ, k ≠ 0 → k ≠ (1 : ℤ) * (2 * (m : ℤ) + (ν : ℤ)) →
      2 * Real.pi ^ 2 * ((|k| : ℝ) * |(1 : ℤ) * (2 * (m : ℤ) + (ν : ℤ)) - k|) ≤
        ‖eigenvalueShift ν z ((m : ℤ) + (if (1 : ℤ) = 1 then -k else k))‖ := fun k hk0 hkK ↦ by
    simpa only [one_mul, ↓reduceIte, ← sub_eq_add_neg] using
      ((hsep m hmN₁ z hz).1 k hk0 (by simpa using hkK)).2.2.1
  have hsep_neg : ∀ k : ℤ, k ≠ 0 → k ≠ (-1 : ℤ) * (2 * (m : ℤ) + (ν : ℤ)) →
      2 * Real.pi ^ 2 * ((|k| : ℝ) * |(-1 : ℤ) * (2 * (m : ℤ) + (ν : ℤ)) - k|) ≤
        ‖eigenvalueShift ν z ((m : ℤ) + (if (-1 : ℤ) = 1 then -k else k))‖ := fun k hk0 hkK ↦ by
    simp only [show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte, neg_mul, one_mul] at hkK ⊢
    rw [show |-(2 * (m : ℤ) + (ν : ℤ)) - k| = |(2 * (m : ℤ) + (ν : ℤ)) + k| by
      rw [← abs_neg]; congr 1; omega]
    exact ((hsep m hmN₁ z hz).2 k hk0 hkK).1
  have hharmK := hharm K hK2
  have hpot_bnd : ∀ l : ℤ, ‖potentialModeInner ν Ψ l‖ ≤ 3 * M :=
    fun l ↦ (hpot m hmN₂ z hz Ψ hΨ hnorm l).2
  have hr1 : ‖r1Rem ν z Ψ m‖ ≤ C * (Real.log ((m : ℝ) + 2) / (m : ℝ)) ^ 2 := by
    have h1 := norm_twoDim_rem_le hq (Or.inl rfl) hsep_pos hharmK
      (fun p ↦ potentialModeInner ν Ψ ((m : ℤ) - p.1 - p.2)) (fun _ ↦ hpot_bnd _)
    have h1' : ‖r1Rem ν z Ψ m‖ ≤
        (M ^ 2 * (3 * M) / (4 * Real.pi ^ 4)) * (C₀ * Real.log (K : ℝ) / (K : ℝ)) ^ 2 := by
      simpa only [r1Rem_def, one_mul, ↓reduceIte, ← sub_eq_add_neg, sub_sub] using h1
    calc
      ‖r1Rem ν z Ψ m‖
          ≤ (M ^ 2 * (3 * M) / (4 * Real.pi ^ 4)) *
              ((C₀ * Lν) * (Real.log ((m : ℝ) + 2) / (m : ℝ))) ^ 2 :=
        h1'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hC₀_log_nn hC₀_log_le 2)
          (by positivity))
      _ = D₂ * (Real.log ((m : ℝ) + 2) / (m : ℝ)) ^ 2 := by dsimp only [D₂]; ring
      _ ≤ C * (Real.log ((m : ℝ) + 2) / (m : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (sq_nonneg _)
  have hr1' : ‖r1PrimeRem ν z Ψ m‖ ≤ C * (Real.log ((m : ℝ) + 2) / (m : ℝ)) ^ 2 := by
    have h1 := norm_twoDim_rem_le hq (Or.inr rfl) hsep_neg hharmK
      (fun p ↦ potentialModeInner ν Ψ (-(m : ℤ) - (ν : ℤ) - p.1 - p.2)) (fun _ ↦ hpot_bnd _)
    simp only [show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte, neg_mul, one_mul] at h1
    have h1' : ‖r1PrimeRem ν z Ψ m‖ ≤
        (M ^ 2 * (3 * M) / (4 * Real.pi ^ 4)) * (C₀ * Real.log (K : ℝ) / (K : ℝ)) ^ 2 := by
      rw [r1PrimeRem_def]
      simpa only [sub_eq_add_neg, add_assoc] using h1
    calc
      ‖r1PrimeRem ν z Ψ m‖
          ≤ (M ^ 2 * (3 * M) / (4 * Real.pi ^ 4)) *
              ((C₀ * Lν) * (Real.log ((m : ℝ) + 2) / (m : ℝ))) ^ 2 :=
        h1'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hC₀_log_nn hC₀_log_le 2)
          (by positivity))
      _ = D₂ * (Real.log ((m : ℝ) + 2) / (m : ℝ)) ^ 2 := by dsimp only [D₂]; ring
      _ ≤ C * (Real.log ((m : ℝ) + 2) / (m : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (sq_nonneg _)
  have hr2 : ‖r2Rem ν z Ψ m‖ ≤ C * (Real.log ((m : ℝ) + 2) / (m : ℝ)) ^ 3 := by
    have h2 := norm_threeDim_rem_le hq (Or.inl rfl) hsep_pos hharmK
      (fun t ↦ potentialModeInner ν Ψ ((m : ℤ) - t.1 - t.2.1 - t.2.2)) (fun _ ↦ hpot_bnd _)
    have h2' : ‖r2Rem ν z Ψ m‖ ≤
        (M ^ 3 * (3 * M) / (8 * Real.pi ^ 6)) * (C₀ * Real.log (K : ℝ) / (K : ℝ)) ^ 3 := by
      simpa only [r2Rem_def, one_mul, ↓reduceIte, ← sub_eq_add_neg, sub_sub] using h2
    have hpow3 : (0 : ℝ) ≤ (Real.log ((m : ℝ) + 2) / (m : ℝ)) ^ 3 :=
      pow_nonneg (div_nonneg (by linarith) hm_pos.le) 3
    calc
      ‖r2Rem ν z Ψ m‖
          ≤ (M ^ 3 * (3 * M) / (8 * Real.pi ^ 6)) *
              ((C₀ * Lν) * (Real.log ((m : ℝ) + 2) / (m : ℝ))) ^ 3 :=
        h2'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hC₀_log_nn hC₀_log_le 3)
          (by positivity))
      _ = D₃ * (Real.log ((m : ℝ) + 2) / (m : ℝ)) ^ 3 := by dsimp only [D₃]; ring
      _ ≤ C * (Real.log ((m : ℝ) + 2) / (m : ℝ)) ^ 3 :=
        mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hpow3
  have hr2' : ‖r2PrimeRem ν z Ψ m‖ ≤ C * (Real.log ((m : ℝ) + 2) / (m : ℝ)) ^ 3 := by
    have h2 := norm_threeDim_rem_le hq (Or.inr rfl) hsep_neg hharmK
      (fun t ↦ potentialModeInner ν Ψ (-(m : ℤ) - (ν : ℤ) - t.1 - t.2.1 - t.2.2))
      (fun _ ↦ hpot_bnd _)
    simp only [show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte, neg_mul, one_mul] at h2
    have h2' : ‖r2PrimeRem ν z Ψ m‖ ≤
        (M ^ 3 * (3 * M) / (8 * Real.pi ^ 6)) * (C₀ * Real.log (K : ℝ) / (K : ℝ)) ^ 3 := by
      rw [r2PrimeRem_def]
      simpa only [sub_eq_add_neg, add_assoc] using h2
    have hpow3 : (0 : ℝ) ≤ (Real.log ((m : ℝ) + 2) / (m : ℝ)) ^ 3 :=
      pow_nonneg (div_nonneg (by linarith) hm_pos.le) 3
    calc
      ‖r2PrimeRem ν z Ψ m‖
          ≤ (M ^ 3 * (3 * M) / (8 * Real.pi ^ 6)) *
              ((C₀ * Lν) * (Real.log ((m : ℝ) + 2) / (m : ℝ))) ^ 3 :=
        h2'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hC₀_log_nn hC₀_log_le 3)
          (by positivity))
      _ = D₃ * (Real.log ((m : ℝ) + 2) / (m : ℝ)) ^ 3 := by dsimp only [D₃]; ring
      _ ≤ C * (Real.log ((m : ℝ) + 2) / (m : ℝ)) ^ 3 :=
        mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hpow3
  exact ⟨hr1, hr1', hr2, hr2'⟩

end Papers.arxiv_1407_0216.SturmLiouville

end
