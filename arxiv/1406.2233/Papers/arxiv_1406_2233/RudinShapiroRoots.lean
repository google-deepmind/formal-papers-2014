module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tamás Erdélyi, "The Mahler measure of the
Rudin-Shapiro polynomials", arXiv:1406.2233 (v1), https://arxiv.org/abs/1406.2233. Original paper
copyright (c) 2014 the author(s), licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5-6 of
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Papers.arxiv_1406_2233.Defs
public import Papers.arxiv_1406_2233.FullCircleSieve
public import Papers.arxiv_1406_2233.SubarcNodes

import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_1406_2233.TrigZeroCounting

/-!
# Rudin–Shapiro Roots-of-Unity Reduction, Lower Bound, and Sample Node Selection

This module formalizes Lemmas 3.1 and 3.5 and the high-modulus sample node selections (equations
(4.1)–(4.4)) from Sections 3–4 of Tamás Erdélyi, *The Mahler measure of the Rudin-Shapiro
polynomials* (`main.tex`, `arXiv:1406.2233v1`, lines 193–202,
256–293, 322–333, and 366–376):

- `rsAngle`, `rsAngle_def`, `rsRoot`, `rsRoot_def`: the $2^n$-th root-of-unity angles
  $t_j = 2\pi j / 2^n$ and points $z_j = e^{i t_j}$.
- `eval_rudinShapiroP_root_even`, `eval_rudinShapiroP_root_odd`: **Lemma 3.1** relating $P_n(z_j)$
  to $P_{n-2}(z_j)$ (for even $j$) and $Q_{n-2}(z_j)$ (for odd $j$) when $n \ge 2$.
- `max_norm_sq_rudinShapiroP_consecutive_roots`: **Lemma 3.5**, showing that for all $n \in
  \mathbb{N}$, $u \in \mathbb{Z}$, and $r \in \{-1, 1\}$,
  $\max \{|P_n(z_{2u})|^2, |P_n(z_{2u+r})|^2\} \ge \sin^2(\pi/8) 2^{n+1}$.
- `exists_fullCircle_rudinShapiro_nodes`, `exists_subarc_rudinShapiro_nodes`: extraction of dense
  sample partitions on $(0, 2\pi]$ (mesh $\le 4\pi / 2^n$) and on arbitrary subarcs
  $[\alpha, \beta]$ of length $\ge 8\pi / 2^n$ (mesh $\le 8\pi / 2^n$) where
  $|P_n(e^{it})|^2 \ge \sin^2(\pi/8) 2^{n+1}$.
-/

public section

namespace Papers.arxiv_1406_2233

open Polynomial Complex Real

/-- The $j$-th angle $t_j := 2\pi j / 2^n$ of the $2^n$-th roots of unity. -/
noncomputable def rsAngle (n : ℕ) (j : ℤ) : ℝ :=
  2 * Real.pi * (j : ℝ) / ((2 ^ n : ℕ) : ℝ)

/-- Unfolding equation for `rsAngle`. -/
theorem rsAngle_def (n : ℕ) (j : ℤ) :
    rsAngle n j = 2 * Real.pi * (j : ℝ) / ((2 ^ n : ℕ) : ℝ) := by rfl

/-- The $j$-th root-of-unity sample point $z_j := e^{i t_j}$. -/
noncomputable def rsRoot (n : ℕ) (j : ℤ) : ℂ :=
  Complex.exp (Complex.I * rsAngle n j)

/-- Unfolding equation for `rsRoot`. -/
theorem rsRoot_def (n : ℕ) (j : ℤ) :
    rsRoot n j = Complex.exp (Complex.I * rsAngle n j) := by rfl

/-- Every `rsRoot n j` lies on the unit circle. -/
@[simp]
theorem norm_rsRoot (n : ℕ) (j : ℤ) : ‖rsRoot n j‖ = 1 := by
  simp [rsRoot, mul_comm Complex.I]

/-- Periodicity `rsRoot n (j + 2^n) = rsRoot n j`. -/
theorem rsRoot_add_two_pow (n : ℕ) (j : ℤ) :
    rsRoot n (j + (2 ^ n : ℕ)) = rsRoot n j := by
  have hreal : ((2 ^ n : ℕ) : ℝ) ≠ 0 := by positivity
  have hexp : Complex.I * ((rsAngle n (j + (2 ^ n : ℕ)) : ℝ) : ℂ) =
      Complex.I * ((rsAngle n j : ℝ) : ℂ) + (1 : ℤ) * (2 * Real.pi * Complex.I) := by
    dsimp [rsAngle]; push_cast; field_simp [hreal]
  rw [rsRoot_def, rsRoot_def, hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma rudinShapiroP_add_two (m : ℕ) :
    rudinShapiroP (m + 2) =
      (1 + X ^ (2 ^ (m + 1))) * rudinShapiroP m +
        X ^ (2 ^ m) * (1 - X ^ (2 ^ (m + 1))) * rudinShapiroQ m := by
  simp only [rudinShapiroP_succ, rudinShapiroQ_succ]
  rw [show 2 ^ (m + 1) = 2 ^ m + 2 ^ m by ring, pow_add]
  ring

private lemma rsRoot_pow_half (m : ℕ) (j : ℤ) :
    rsRoot (m + 2) j ^ (2 ^ (m + 1)) = (-1 : ℂ) ^ j := by
  rw [rsRoot_def, rsAngle_def, ← Complex.exp_nat_mul]
  have h1 : (2 : ℂ) ^ (m + 2) = 2 * (2 : ℂ) ^ (m + 1) := by rw [pow_succ']
  have h2m : ((2 ^ (m + 1) : ℕ) : ℂ) ≠ 0 := by norm_cast; positivity
  have hexp : (2 ^ (m + 1) : ℕ) * (Complex.I * ((2 * Real.pi * (j : ℝ) /
      ((2 ^ (m + 2) : ℕ) : ℝ) : ℝ) : ℂ)) = (j : ℤ) * (Real.pi * Complex.I) := by
    push_cast; rw [h1]; field_simp [h2m]
  rw [hexp, Complex.exp_int_mul, Complex.exp_pi_mul_I]

private lemma rsRoot_odd_pow_quarter (m : ℕ) (u : ℤ) :
    rsRoot (m + 2) (2 * u + 1) ^ (2 ^ m) = (-1 : ℂ) ^ u * Complex.I := by
  rw [rsRoot_def, rsAngle_def, ← Complex.exp_nat_mul]
  have hexp : (2 ^ m : ℕ) * (Complex.I * ((2 * Real.pi * ((2 * u + 1 : ℤ) : ℝ) /
      ((2 ^ (m + 2) : ℕ) : ℝ) : ℝ) : ℂ)) =
      (u : ℤ) * (Real.pi * Complex.I) + (Real.pi : ℂ) / 2 * Complex.I := by
    push_cast
    rw [show (2 : ℂ) ^ (m + 2) = 4 * 2 ^ m by rw [pow_add]; ring]
    have h2m : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero _ two_ne_zero
    field_simp [h2m]; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I,
    Complex.exp_pi_div_two_mul_I]

/-- **Lemma 3.1 (even indices)** (`main.tex`, line 199): for `n ≥ 2` and `j = 2 * u`,
`P_n(z_{2u}) = 2 * P_{n-2}(z_{2u})`. -/
theorem eval_rudinShapiroP_root_even {n : ℕ} (hn : 2 ≤ n) (u : ℤ) :
    (rudinShapiroP n).eval (rsRoot n (2 * u)) =
      2 * (rudinShapiroP (n - 2)).eval (rsRoot n (2 * u)) := by
  set m : ℕ := n - 2
  have hn_eq : n = m + 2 := (Nat.sub_add_cancel hn).symm
  rw [hn_eq, rudinShapiroP_add_two]
  simp only [eval_add, eval_mul, eval_sub, eval_one, eval_pow, eval_X,
    rsRoot_pow_half m (2 * u)]
  have heven : (-1 : ℂ) ^ (2 * u) = 1 := by rw [zpow_mul]; simp
  rw [heven]; ring

/-- **Lemma 3.1 (odd indices)** (`main.tex`, line 200): for `n ≥ 2` and `j = 2 * u + 1`,
`P_n(z_{2u+1}) = (-1)^u * (2i) * Q_{n-2}(z_{2u+1})`. -/
theorem eval_rudinShapiroP_root_odd {n : ℕ} (hn : 2 ≤ n) (u : ℤ) :
    (rudinShapiroP n).eval (rsRoot n (2 * u + 1)) =
      (-1 : ℂ) ^ u * (2 * Complex.I) * (rudinShapiroQ (n - 2)).eval (rsRoot n (2 * u + 1)) := by
  set m : ℕ := n - 2
  have hn_eq : n = m + 2 := (Nat.sub_add_cancel hn).symm
  rw [hn_eq, rudinShapiroP_add_two]
  simp only [eval_add, eval_mul, eval_sub, eval_one, eval_pow, eval_X,
    rsRoot_pow_half m (2 * u + 1), rsRoot_odd_pow_quarter m u]
  have hodd : (-1 : ℂ) ^ (2 * u + 1) = -1 := by
    rw [zpow_add₀ (by norm_num), zpow_mul]; simp
  rw [hodd]; ring

private lemma sin_sq_pi_div_eight_lt_half : Real.sin (Real.pi / 8) ^ 2 < 1 / 2 := by
  have h1 : |Real.sin (Real.pi / 8)| ≤ |Real.pi / 8| := Real.abs_sin_le_abs
  have hpi : Real.pi / 8 < 1 / 2 := by linarith [Real.pi_lt_four]
  have hsin_lt : |Real.sin (Real.pi / 8)| < 1 / 2 := lt_of_le_of_lt
    (h1.trans_eq (abs_of_pos (by positivity))) hpi
  nlinarith [sq_abs (Real.sin (Real.pi / 8)), abs_nonneg (Real.sin (Real.pi / 8))]

/-- **Lemma 3.5** (`main.tex`, lines 258–293): for every `n : ℕ`, `u : ℤ`, and `r ∈ {-1, 1}`,
`max {|P_n(z_{2u})|^2, |P_n(z_{2u+r})|^2} ≥ sin^2(π/8) * 2^{n+1}`. -/
theorem max_norm_sq_rudinShapiroP_consecutive_roots (n : ℕ) (u : ℤ) {r : ℤ}
    (hr : r = -1 ∨ r = 1) :
    Real.sin (Real.pi / 8) ^ 2 * (2 : ℝ) ^ (n + 1) ≤
      max (‖(rudinShapiroP n).eval (rsRoot n (2 * u))‖ ^ 2)
        (‖(rudinShapiroP n).eval (rsRoot n (2 * u + r))‖ ^ 2) := by
  set γ : ℝ := Real.sin (Real.pi / 8) ^ 2
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · have hn01 : n = 0 ∨ n = 1 := by omega
    rcases hn01 with rfl | rfl
    · refine le_trans ?_ (le_max_left _ _)
      simp only [rudinShapiroP_zero, eval_one, norm_one, one_pow, zero_add, pow_one]
      linarith [sin_sq_pi_div_eight_lt_half]
    · refine le_trans ?_ (le_max_left _ _)
      have hz_arg : Complex.I * ((rsAngle 1 (2 * u) : ℝ) : ℂ) =
          (u : ℤ) * (2 * Real.pi * Complex.I) := by
        dsimp [rsAngle]; push_cast; ring
      have hz : rsRoot 1 (2 * u) = 1 := by
        rw [rsRoot_def, hz_arg, Complex.exp_int_mul_two_pi_mul_I]
      have hev1 : (rudinShapiroP 1).eval (1 : ℂ) = 2 := by
        simp [rudinShapiroP_succ]; norm_num
      rw [hz, hev1]; norm_num
      have hsin1 : γ ≤ 1 := by
        dsimp [γ]; nlinarith [Real.sin_sq_le_one (Real.pi / 8), sq_nonneg (Real.sin (Real.pi / 8))]
      linarith
  · by_cases hp_ge : γ * (2 : ℝ) ^ (n + 1) ≤ ‖(rudinShapiroP n).eval (rsRoot n (2 * u))‖ ^ 2
    · exact hp_ge.trans (le_max_left _ _)
    · push Not at hp_ge
      refine le_trans ?_ (le_max_right _ _)
      set m : ℕ := n - 2
      have hn_eq : n = m + 2 := (Nat.sub_add_cancel hn2).symm
      have hpar_m := norm_sq_rudinShapiroP_add_norm_sq_rudinShapiroQ (norm_rsRoot n (2 * u)) m
      have hev_even := eval_rudinShapiroP_root_even hn2 u
      change (rudinShapiroP n).eval (rsRoot n (2 * u)) =
        2 * (rudinShapiroP m).eval (rsRoot n (2 * u)) at hev_even
      have hP_sq_rel : ‖(rudinShapiroP n).eval (rsRoot n (2 * u))‖ ^ 2 =
          4 * ‖(rudinShapiroP m).eval (rsRoot n (2 * u))‖ ^ 2 := by
        rw [hev_even, norm_mul, mul_pow]; norm_num
      have hpow_rel : (2 : ℝ) ^ (n + 1) = 4 * (2 : ℝ) ^ (m + 1) := by
        rw [hn_eq]; ring
      have hQ_gt : (1 - γ) * (2 : ℝ) ^ (m + 1) <
          ‖(rudinShapiroQ m).eval (rsRoot n (2 * u))‖ ^ 2 := by
        rw [hpow_rel] at hp_ge
        have : γ * (4 * (2 : ℝ) ^ (m + 1)) = 4 * (γ * (2 : ℝ) ^ (m + 1)) := by ring
        have : (1 - γ) * (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ (m + 1) - γ * (2 : ℝ) ^ (m + 1) := by ring
        linarith
      let S : ℝ → ℝ := fun t ↦ ‖(rudinShapiroQ m).eval (Complex.exp (Complex.I * t))‖ ^ 2
      have hS_mem : S ∈ realTrigPolys (2 ^ m) :=
        norm_sq_eval_exp_mem_realTrigPolys (rudinShapiroQ m) (2 ^ m)
          ((natDegree_rudinShapiroQ m).le.trans (Nat.sub_le _ _))
      have hS_bounds : ∀ t : ℝ, 0 ≤ S t ∧ S t ≤ (2 : ℝ) ^ (m + 1) := fun t ↦ by
        have hnorm_t : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
          rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I t
        have hpar_t := norm_sq_rudinShapiroP_add_norm_sq_rudinShapiroQ hnorm_t m
        exact ⟨sq_nonneg _, by
          dsimp [S]
          linarith [sq_nonneg ‖(rudinShapiroP m).eval (Complex.exp (Complex.I * t))‖]⟩
      have hS_a : (1 - γ) * (2 : ℝ) ^ (m + 1) ≤ S (rsAngle n (2 * u)) := by
        simpa [S, rsRoot] using hQ_gt.le
      have h4 := ge_sin_sq_pi_div_eight_of_mem_realTrigPolys (k := 2 ^ m) Nat.one_le_two_pow
        (by positivity : (0 : ℝ) < (2 : ℝ) ^ (m + 1)) hS_mem hS_bounds hS_a
      have hdist : rsAngle n (2 * u + r) ∈
          Set.Icc (rsAngle n (2 * u) - Real.pi / (2 * ((2 ^ m : ℕ) : ℝ)))
            (rsAngle n (2 * u) + Real.pi / (2 * ((2 ^ m : ℕ) : ℝ))) := by
        have hdiff : rsAngle n (2 * u + r) - rsAngle n (2 * u) =
            (r : ℝ) * (Real.pi / (2 * ((2 ^ m : ℕ) : ℝ))) := by
          dsimp [rsAngle]; rw [hn_eq]
          have h2m : ((2 ^ m : ℕ) : ℝ) ≠ 0 := by positivity
          push_cast; rw [show (2 : ℝ) ^ (m + 2) = 4 * 2 ^ m by rw [pow_add]; ring]
          field_simp [h2m]; ring
        rcases hr with rfl | rfl <;> rw [Set.mem_Icc] <;>
          constructor <;> linarith [show (0 : ℝ) < Real.pi / (2 * ((2 ^ m : ℕ) : ℝ)) by positivity]
      have hQ_r := h4 (rsAngle n (2 * u + r)) hdist
      have hev_odd_sq : ‖(rudinShapiroP n).eval (rsRoot n (2 * u + r))‖ ^ 2 =
          4 * S (rsAngle n (2 * u + r)) := by
        have hev_odd : ‖(rudinShapiroP n).eval (rsRoot n (2 * u + r))‖ =
            2 * ‖(rudinShapiroQ m).eval (rsRoot n (2 * u + r))‖ := by
          rcases hr with rfl | rfl
          · have h2u : 2 * u + (-1 : ℤ) = 2 * (u - 1) + 1 := by ring
            have h1 := eval_rudinShapiroP_root_odd hn2 (u - 1)
            change (rudinShapiroP n).eval (rsRoot n (2 * (u - 1) + 1)) =
              (-1 : ℂ) ^ (u - 1) * (2 * Complex.I) *
                (rudinShapiroQ m).eval (rsRoot n (2 * (u - 1) + 1)) at h1
            rw [h2u, h1]
            simp [norm_zpow]
          · have h2u : 2 * u + (1 : ℤ) = 2 * u + 1 := rfl
            have h1 := eval_rudinShapiroP_root_odd hn2 u
            change (rudinShapiroP n).eval (rsRoot n (2 * u + 1)) =
              (-1 : ℂ) ^ u * (2 * Complex.I) * (rudinShapiroQ m).eval (rsRoot n (2 * u + 1)) at h1
            rw [h2u, h1]
            simp [norm_zpow]
        dsimp [S]; rw [← rsRoot_def, hev_odd, mul_pow]; norm_num
      rw [hev_odd_sq, hpow_rel]; nlinarith

private lemma lemma_3_5_pair (n : ℕ) (k : ℤ) :
    Real.sin (Real.pi / 8) ^ 2 * (2 : ℝ) ^ (n + 1) ≤
      ‖(rudinShapiroP n).eval (rsRoot n k)‖ ^ 2 ∨
    Real.sin (Real.pi / 8) ^ 2 * (2 : ℝ) ^ (n + 1) ≤
      ‖(rudinShapiroP n).eval (rsRoot n (k + 1))‖ ^ 2 := by
  rcases Int.even_or_odd k with ⟨u, hu⟩ | ⟨u, hu⟩
  · have hk : k = 2 * u := by omega
    have hk1 : k + 1 = 2 * u + 1 := by omega
    rw [hk1, hk]
    exact le_max_iff.mp (max_norm_sq_rudinShapiroP_consecutive_roots n u (Or.inr rfl))
  · have hk1 : k + 1 = 2 * (u + 1) := by omega
    have hk : k = 2 * (u + 1) + (-1) := by omega
    rw [hk1, hk, or_comm]
    exact le_max_iff.mp (max_norm_sq_rudinShapiroP_consecutive_roots n (u + 1) (Or.inl rfl))

/-- Full-circle sample node selection (`main.tex`, equations (4.1)–(4.3)): for every `n : ℕ`,
there exist `m ≥ 1` and nodes `0 < τ 1 < ⋯ < τ m ≤ 2π` with periodic mesh `≤ 4π / 2^n` on
which `‖P_n(e^{i τ_j})‖^2 ≥ sin^2(π/8) 2^{n+1}`. -/
theorem exists_fullCircle_rudinShapiro_nodes (n : ℕ) :
    ∃ (m : ℕ) (τ : ℕ → ℝ), 1 ≤ m ∧ StrictMonoOn τ (Set.Icc 1 m) ∧
      0 < τ 1 ∧ τ m ≤ 2 * Real.pi ∧
      meshFullCircle τ m ≤ 4 * Real.pi / ((2 ^ n : ℕ) : ℝ) ∧
      (∀ j ∈ Finset.Icc 1 m,
        Real.sin (Real.pi / 8) ^ 2 * (2 : ℝ) ^ (n + 1) ≤
          ‖(rudinShapiroP n).eval (Complex.exp (Complex.I * τ j))‖ ^ 2) := by
  set γ : ℝ := Real.sin (Real.pi / 8) ^ 2
  set N : ℕ := 2 ^ n
  have hN1 : 1 ≤ N := Nat.one_le_two_pow
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let good : ℤ → Prop := fun k ↦ γ * (2 : ℝ) ^ (n + 1) ≤ ‖(rudinShapiroP n).eval (rsRoot n k)‖ ^ 2
  classical
  let S : Finset ℕ := (Finset.Icc 1 N).filter fun k ↦ good (k : ℤ)
  have hgood_N_iff_0 : good (N : ℤ) ↔ good 0 := by
    dsimp [good]; have h := rsRoot_add_two_pow n 0; rw [zero_add] at h; rw [h]
  have hpair_S : ∀ k : ℕ, 1 ≤ k → k < N → k ∈ S ∨ k + 1 ∈ S := fun k hk hkN ↦ by
    rcases lemma_3_5_pair n k with h | h
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk, hkN.le⟩, h⟩)
    · have h' : good ((k + 1 : ℕ) : ℤ) := by push_cast; exact h
      exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hkN⟩, h'⟩)
  have hS_ne : S.Nonempty := by
    rcases eq_or_lt_of_le hN1 with hN_eq1 | hN2
    · have h0 : good 0 := by
        have hn0 : n = 0 := by
          cases n with
          | zero => rfl
          | succ m =>
            have : 2 ≤ 2 ^ (m + 1) := by
              calc 2 = 2 ^ 1 := by norm_num
                _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
            dsimp [N] at hN_eq1; omega
        subst hn0; dsimp [good, γ]
        simp only [rsRoot, rsAngle, Int.cast_zero, mul_zero, zero_div, Complex.ofReal_zero,
          Complex.exp_zero, rudinShapiroP_zero, eval_one, norm_one, one_pow, pow_one]
        linarith [sin_sq_pi_div_eight_lt_half]
      have h1 : good ((1 : ℕ) : ℤ) := by
        have hN_eq1' : (N : ℤ) = ((1 : ℕ) : ℤ) := by exact_mod_cast hN_eq1.symm
        rw [← hN_eq1']
        exact hgood_N_iff_0.mpr h0
      exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩, h1⟩⟩
    · rcases hpair_S 1 le_rfl hN2 with h1 | h2
      · exact ⟨1, h1⟩
      · exact ⟨2, h2⟩
  let m : ℕ := S.card
  have hm : 1 ≤ m := Finset.card_pos.mpr hS_ne
  let emb : Fin m ↪o ℕ := S.orderEmbOfFin rfl
  have hemb_surj : ∀ x ∈ S, ∃ idx : Fin m, emb idx = x := fun x hx ↦
    Set.mem_range.mp (by simpa [emb, Finset.range_orderEmbOfFin S rfl] using hx)
  let κ : ℕ → ℕ := fun j ↦ if hj : 1 ≤ j ∧ j ≤ m then emb ⟨j - 1, by omega⟩ else 0
  have hκ_apply : ∀ {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m), κ j = emb ⟨j - 1, by omega⟩ := by
    intro j hj1 hjm; dsimp [κ]; split_ifs with h
    · rfl
    · exact False.elim (h ⟨hj1, hjm⟩)
  let τ : ℕ → ℝ := fun j ↦ rsAngle n (κ j)
  have hκ_mem : ∀ j ∈ Finset.Icc 1 m, κ j ∈ S := fun j hj ↦ by
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjm⟩
    rw [hκ_apply hj1 hjm]
    exact Finset.orderEmbOfFin_mem S rfl _
  have hκ_strict : StrictMonoOn κ (Set.Icc 1 m) := fun a ha b hb hab ↦ by
    rcases Set.mem_Icc.mp ha with ⟨ha1, ham⟩
    rcases Set.mem_Icc.mp hb with ⟨hb1, hbm⟩
    rw [hκ_apply ha1 ham, hκ_apply hb1 hbm]
    exact emb.lt_iff_lt.mpr (by simp only [Fin.mk_lt_mk]; omega)
  have hτ_strict : StrictMonoOn τ (Set.Icc 1 m) := fun a ha b hb hab ↦ by
    dsimp [τ, rsAngle]
    exact div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr (hκ_strict ha hb hab)) Real.two_pi_pos) hN_pos
  have hτ1 : 0 < τ 1 := by
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp
      (hκ_mem 1 (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩))).1).1
    dsimp [τ, rsAngle]
    exact div_pos (mul_pos Real.two_pi_pos (Nat.cast_pos.mpr h1)) hN_pos
  have hτm : τ m ≤ 2 * Real.pi := by
    have hm_le := (Finset.mem_Icc.mp (Finset.mem_filter.mp
      (hκ_mem m (Finset.mem_Icc.mpr ⟨hm, le_rfl⟩))).1).2
    dsimp [τ, rsAngle]; rw [div_le_iff₀ hN_pos]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm_le) Real.two_pi_pos.le
  have hκ_adj : ∀ {k₁ k₂ : ℕ}, k₁ ∈ S → k₂ ∈ S → k₁ < k₂ →
      (∀ k ∈ S, k ≤ k₁ ∨ k₂ ≤ k) → k₂ - k₁ ≤ 2 := by
    intro k₁ k₂ hk₁ hk₂ h12 hnone
    by_contra hgt; push Not at hgt
    have hk1_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hk₁).1
    have hk2_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hk₂).1
    rcases hpair_S (k₁ + 1) (by omega) (by omega) with h | h
    · have := hnone (k₁ + 1) h; omega
    · have := hnone (k₁ + 2) h; omega
  have hstep_le : ∀ j ∈ Finset.Icc 1 m,
      τExt τ m j - τExt τ m (j - 1) ≤ 4 * Real.pi / (N : ℝ) := fun j hj ↦ by
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjm⟩
    by_cases hj_eq1 : j = 1
    · subst hj_eq1; rw [Nat.sub_self, τExt_zero, τExt_of_mem_Icc hj]
      have hκm_le_N : κ m ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp
        (hκ_mem m (Finset.mem_Icc.mpr ⟨hm, le_rfl⟩))).1).2
      have hdiff_eq : τ 1 - (τ m - 2 * Real.pi) =
          2 * Real.pi * ((κ 1 + N - κ m : ℕ) : ℝ) / (N : ℝ) := by
        dsimp [τ, rsAngle]
        have hN_eq : ((2 ^ n : ℕ) : ℝ) = (N : ℝ) := rfl
        rw [hN_eq, Nat.cast_sub (by omega : κ m ≤ κ 1 + N), Nat.cast_add]
        push_cast; field_simp [hN_pos.ne']; ring
      rw [hdiff_eq]
      have hwrap : κ 1 + N - κ m ≤ 2 := by
        by_cases hN_mem : N ∈ S
        · have hκm : κ m = N := by
            obtain ⟨idx, hidx⟩ := hemb_surj N hN_mem
            have hidx_le : idx.1 + 1 ≤ m := idx.isLt
            have he := hκ_strict.monotoneOn ⟨by omega, hidx_le⟩ ⟨hm, le_rfl⟩ hidx_le
            have hκ_idx : κ (idx.1 + 1) = N := (hκ_apply (by omega) hidx_le).trans hidx
            omega
          have hκ1 : κ 1 ≤ 2 := by
            by_cases hN1_eq : N = 1
            · have := (Finset.mem_Icc.mp (Finset.mem_filter.mp
                (hκ_mem 1 (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩))).1).2; omega
            · rcases hpair_S 1 le_rfl (by omega) with h1 | h2
              · obtain ⟨idx, hidx⟩ := hemb_surj 1 h1
                have hidx_le : idx.1 + 1 ≤ m := idx.isLt
                have h1_le := hκ_strict.monotoneOn ⟨le_rfl, hm⟩ ⟨by omega, hidx_le⟩
                  (by omega : 1 ≤ idx.1 + 1)
                have hκ_idx : κ (idx.1 + 1) = 1 := (hκ_apply (by omega) hidx_le).trans hidx
                omega
              · obtain ⟨idx, hidx⟩ := hemb_surj 2 h2
                have hidx_le : idx.1 + 1 ≤ m := idx.isLt
                have h1_le := hκ_strict.monotoneOn ⟨le_rfl, hm⟩ ⟨by omega, hidx_le⟩
                  (by omega : 1 ≤ idx.1 + 1)
                have hκ_idx : κ (idx.1 + 1) = 2 := (hκ_apply (by omega) hidx_le).trans hidx
                omega
          omega
        · have h1_mem : 1 ∈ S := by
            rcases lemma_3_5_pair n 0 with h0 | h1
            · exfalso; apply hN_mem
              exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hN1, le_rfl⟩, hgood_N_iff_0.mpr h0⟩
            · have h1' : good ((1 : ℕ) : ℤ) := by rw [Nat.cast_one]; exact h1
              exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩, h1'⟩
          have hκ1 : κ 1 = 1 := by
            have h1_ge := (Finset.mem_Icc.mp (Finset.mem_filter.mp
              (hκ_mem 1 (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩))).1).1
            obtain ⟨idx, hidx⟩ := hemb_surj 1 h1_mem
            have hidx_le : idx.1 + 1 ≤ m := idx.isLt
            have h1_le := hκ_strict.monotoneOn ⟨le_rfl, hm⟩ ⟨by omega, hidx_le⟩
              (by omega : 1 ≤ idx.1 + 1)
            have hκ_idx : κ (idx.1 + 1) = 1 := (hκ_apply (by omega) hidx_le).trans hidx
            omega
          by_cases hN2 : N = 1
          · omega
          · have hNm1_mem : N - 1 ∈ S := by
              rcases hpair_S (N - 1) (by omega) (by omega) with h | h
              · exact h
              · exfalso; apply hN_mem; rwa [Nat.sub_add_cancel hN1] at h
            have hκm : N - 1 ≤ κ m := by
              obtain ⟨idx, hidx⟩ := hemb_surj (N - 1) hNm1_mem
              have hidx_le : idx.1 + 1 ≤ m := idx.isLt
              have hle := hκ_strict.monotoneOn ⟨by omega, hidx_le⟩ ⟨hm, le_rfl⟩ hidx_le
              have hκ_idx : κ (idx.1 + 1) = N - 1 := (hκ_apply (by omega) hidx_le).trans hidx
              omega
            omega
      have hwrap_r : ((κ 1 + N - κ m : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hwrap
      refine div_le_div_of_nonneg_right ?_ hN_pos.le
      nlinarith [Real.two_pi_pos]
    · have hj_m1 : j - 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [τExt_of_mem_Icc hj, τExt_of_mem_Icc hj_m1]
      have hκ_lt : κ (j - 1) < κ j := hκ_strict (Finset.mem_Icc.mp hj_m1)
        (Finset.mem_Icc.mp hj) (by omega)
      have hnone : ∀ k ∈ S, k ≤ κ (j - 1) ∨ κ j ≤ k := fun k hk ↦ by
        obtain ⟨idx, hidx⟩ := hemb_surj k hk
        have hidx_le : idx.1 + 1 ≤ m := idx.isLt
        have hκ_idx : κ (idx.1 + 1) = k := (hκ_apply (by omega) hidx_le).trans hidx
        rcases le_or_gt (idx.1 + 1) (j - 1) with hle | hgt
        · exact Or.inl (hκ_idx ▸ hκ_strict.monotoneOn ⟨by omega, hidx_le⟩
            (Finset.mem_Icc.mp hj_m1) hle)
        · exact Or.inr (hκ_idx ▸ hκ_strict.monotoneOn (Finset.mem_Icc.mp hj)
            ⟨by omega, hidx_le⟩ (by omega))
      have hdiff_nat := hκ_adj (hκ_mem _ hj_m1) (hκ_mem _ hj) hκ_lt hnone
      have hdiff_r : (κ j : ℝ) - (κ (j - 1) : ℝ) ≤ 2 := by
        have : (κ j : ℝ) - (κ (j - 1) : ℝ) = ((κ j - κ (j - 1) : ℕ) : ℝ) := by
          rw [Nat.cast_sub hκ_lt.le]
        rw [this]; exact_mod_cast hdiff_nat
      dsimp [τ, rsAngle]; push_cast
      have hN_eq : (2 : ℝ) ^ n = (N : ℝ) := by dsimp [N]; push_cast; rfl
      rw [hN_eq, ← sub_div, ← mul_sub]
      refine div_le_div_of_nonneg_right ?_ hN_pos.le
      nlinarith [Real.two_pi_pos]
  have hmesh_le : meshFullCircle τ m ≤ 4 * Real.pi / (N : ℝ) := by
    rw [meshFullCircle_eq_sup' hm]
    exact Finset.sup'_le _ _ hstep_le
  have hgood_j : ∀ j ∈ Finset.Icc 1 m,
      γ * (2 : ℝ) ^ (n + 1) ≤ ‖(rudinShapiroP n).eval (Complex.exp (Complex.I * τ j))‖ ^ 2 :=
    fun j hj ↦ by
      have hmem := (Finset.mem_filter.mp (hκ_mem j hj)).2
      simpa [good, rsRoot, τ] using hmem
  exact ⟨m, τ, hm, hτ_strict, hτ1, hτm, hmesh_le, hgood_j⟩

/-- Subarc sample node selection (`main.tex`, equation (4.4)): on any interval `[α, β]` of length
`β - α ≥ 8π / 2^n`, there exist `μ ≥ 1` and `α ≤ θ 1 < ⋯ < θ μ ≤ β` with reflected subarc mesh
`meshSubarc α β θ μ ≤ 8π / 2^n` on which `‖P_n(e^{it})‖^2 ≥ sin^2(π/8) 2^{n+1}`. -/
theorem exists_subarc_rudinShapiro_nodes (n : ℕ) {α β : ℝ}
    (hlen : 8 * Real.pi / ((2 ^ n : ℕ) : ℝ) ≤ β - α) :
    ∃ (μ : ℕ) (θ : ℕ → ℝ), 1 ≤ μ ∧ StrictMonoOn θ (Set.Icc 1 μ) ∧ α ≤ θ 1 ∧ θ μ ≤ β ∧
      meshSubarc α β θ μ ≤ 8 * Real.pi / ((2 ^ n : ℕ) : ℝ) ∧
      (∀ j ∈ Finset.Icc 1 μ,
        Real.sin (Real.pi / 8) ^ 2 * (2 : ℝ) ^ (n + 1) ≤
          ‖(rudinShapiroP n).eval (Complex.exp (Complex.I * θ j))‖ ^ 2) := by
  set γ : ℝ := Real.sin (Real.pi / 8) ^ 2
  set N : ℕ := 2 ^ n
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let k_lo : ℤ := ⌈α * (N : ℝ) / (2 * Real.pi)⌉
  let k_hi : ℤ := ⌊β * (N : ℝ) / (2 * Real.pi)⌋
  have hk_mem_iff : ∀ k : ℤ, rsAngle n k ∈ Set.Icc α β ↔ k_lo ≤ k ∧ k ≤ k_hi := fun k ↦ by
    dsimp [rsAngle, k_lo, k_hi]
    rw [Set.mem_Icc, Int.ceil_le, Int.le_floor,
      div_le_iff₀ Real.two_pi_pos, le_div_iff₀ hN_pos,
      le_div_iff₀ Real.two_pi_pos, div_le_iff₀ hN_pos]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hlen_int : 4 ≤ β * (N : ℝ) / (2 * Real.pi) - α * (N : ℝ) / (2 * Real.pi) := by
    rw [← sub_div, ← sub_mul, le_div_iff₀ Real.two_pi_pos]
    rw [div_le_iff₀ hN_pos] at hlen
    nlinarith
  have hk_gap : k_lo + 2 ≤ k_hi := by
    have h1 : (k_lo : ℝ) < α * (N : ℝ) / (2 * Real.pi) + 1 := Int.ceil_lt_add_one _
    have h2 : β * (N : ℝ) / (2 * Real.pi) - 1 < (k_hi : ℝ) := by
      linarith [Int.lt_floor_add_one (β * (N : ℝ) / (2 * Real.pi))]
    have hlt_r : ((k_lo + 1 : ℤ) : ℝ) < (k_hi : ℝ) := by push_cast; linarith
    have hlt_z : k_lo + 1 < k_hi := by exact_mod_cast hlt_r
    omega
  classical
  let good : ℤ → Prop := fun k ↦ γ * (2 : ℝ) ^ (n + 1) ≤ ‖(rudinShapiroP n).eval (rsRoot n k)‖ ^ 2
  let S : Finset ℤ := (Finset.Icc k_lo k_hi).filter good
  have hS_ne : S.Nonempty := by
    rcases lemma_3_5_pair n k_lo with h0 | h1
    · exact ⟨k_lo, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, h0⟩⟩
    · exact ⟨k_lo + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h1⟩⟩
  let μ : ℕ := S.card
  have hμ : 1 ≤ μ := Finset.card_pos.mpr hS_ne
  let emb : Fin μ ↪o ℤ := S.orderEmbOfFin rfl
  have hemb_surj : ∀ x ∈ S, ∃ idx : Fin μ, emb idx = x := fun x hx ↦
    Set.mem_range.mp (by simpa [emb, Finset.range_orderEmbOfFin S rfl] using hx)
  let κ : ℕ → ℤ := fun j ↦ if hj : 1 ≤ j ∧ j ≤ μ then emb ⟨j - 1, by omega⟩ else 0
  have hκ_apply : ∀ {j : ℕ} (hj1 : 1 ≤ j) (hjμ : j ≤ μ), κ j = emb ⟨j - 1, by omega⟩ := by
    intro j hj1 hjμ; dsimp [κ]; split_ifs with h
    · rfl
    · exact False.elim (h ⟨hj1, hjμ⟩)
  let θ : ℕ → ℝ := fun j ↦ rsAngle n (κ j)
  have hκ_mem : ∀ j ∈ Finset.Icc 1 μ, κ j ∈ S := fun j hj ↦ by
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjμ⟩
    rw [hκ_apply hj1 hjμ]
    exact Finset.orderEmbOfFin_mem S rfl _
  have hκ_strict : StrictMonoOn κ (Set.Icc 1 μ) := fun a ha b hb hab ↦ by
    rcases Set.mem_Icc.mp ha with ⟨ha1, haμ⟩
    rcases Set.mem_Icc.mp hb with ⟨hb1, hbμ⟩
    rw [hκ_apply ha1 haμ, hκ_apply hb1 hbμ]
    exact emb.lt_iff_lt.mpr (by simp only [Fin.mk_lt_mk]; omega)
  have hθ_strict : StrictMonoOn θ (Set.Icc 1 μ) := fun a ha b hb hab ↦ by
    dsimp [θ, rsAngle]
    exact div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_left (Int.cast_lt.mpr (hκ_strict ha hb hab)) Real.two_pi_pos) hN_pos
  have hθ1 : α ≤ θ 1 :=
    ((hk_mem_iff _).mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp
      (hκ_mem 1 (Finset.mem_Icc.mpr ⟨le_rfl, hμ⟩))).1)).1
  have hθμ : θ μ ≤ β :=
    ((hk_mem_iff _).mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp
      (hκ_mem μ (Finset.mem_Icc.mpr ⟨hμ, le_rfl⟩))).1)).2
  have hκ1_le : κ 1 ≤ k_lo + 1 := by
    by_contra hgt; push Not at hgt
    have hk_miss : k_lo ∈ S ∨ k_lo + 1 ∈ S := by
      rcases lemma_3_5_pair n k_lo with h0 | h1
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, h0⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h1⟩)
    rcases hk_miss with hk0 | hk1
    · obtain ⟨idx, hidx⟩ := hemb_surj k_lo hk0
      have hidx_le : idx.1 + 1 ≤ μ := idx.isLt
      have hle := hκ_strict.monotoneOn ⟨le_rfl, hμ⟩ ⟨by omega, hidx_le⟩
        (by omega : 1 ≤ idx.1 + 1)
      have hκ_idx : κ (idx.1 + 1) = k_lo := (hκ_apply (by omega) hidx_le).trans hidx
      omega
    · obtain ⟨idx, hidx⟩ := hemb_surj (k_lo + 1) hk1
      have hidx_le : idx.1 + 1 ≤ μ := idx.isLt
      have hle := hκ_strict.monotoneOn ⟨le_rfl, hμ⟩ ⟨by omega, hidx_le⟩
        (by omega : 1 ≤ idx.1 + 1)
      have hκ_idx : κ (idx.1 + 1) = k_lo + 1 := (hκ_apply (by omega) hidx_le).trans hidx
      omega
  have hκμ_ge : k_hi - 1 ≤ κ μ := by
    by_contra hlt; push Not at hlt
    have hk_miss : k_hi - 1 ∈ S ∨ k_hi ∈ S := by
      rcases lemma_3_5_pair n (k_hi - 1) with h0 | h1
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h0⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩,
          by rwa [sub_add_cancel] at h1⟩)
    rcases hk_miss with hkm | hkh
    · obtain ⟨idx, hidx⟩ := hemb_surj (k_hi - 1) hkm
      have hidx_le : idx.1 + 1 ≤ μ := idx.isLt
      have hle := hκ_strict.monotoneOn ⟨by omega, hidx_le⟩ ⟨hμ, le_rfl⟩ hidx_le
      have hκ_idx : κ (idx.1 + 1) = k_hi - 1 := (hκ_apply (by omega) hidx_le).trans hidx
      omega
    · obtain ⟨idx, hidx⟩ := hemb_surj k_hi hkh
      have hidx_le : idx.1 + 1 ≤ μ := idx.isLt
      have hle := hκ_strict.monotoneOn ⟨by omega, hidx_le⟩ ⟨hμ, le_rfl⟩ hidx_le
      have hκ_idx : κ (idx.1 + 1) = k_hi := (hκ_apply (by omega) hidx_le).trans hidx
      omega
  have hθ1_sub_α : θ 1 - α < 4 * Real.pi / (N : ℝ) := by
    have hklo_lt : (k_lo : ℝ) < α * (N : ℝ) / (2 * Real.pi) + 1 := Int.ceil_lt_add_one _
    have hklo_mul := mul_lt_mul_of_pos_right hklo_lt Real.two_pi_pos
    have h2pi_k : α * (N : ℝ) / (2 * Real.pi) * (2 * Real.pi) = α * (N : ℝ) :=
      div_mul_cancel₀ _ Real.two_pi_pos.ne'
    have hκ1_r : (κ 1 : ℝ) ≤ (k_lo : ℝ) + 1 := by exact_mod_cast hκ1_le
    dsimp [θ, rsAngle]
    have hN_eq : ((2 ^ n : ℕ) : ℝ) = (N : ℝ) := rfl
    rw [hN_eq, sub_lt_iff_lt_add, div_lt_iff₀ hN_pos, add_mul, div_mul_cancel₀ _ hN_pos.ne']
    nlinarith [Real.two_pi_pos]
  have hβ_sub_θμ : β - θ μ < 4 * Real.pi / (N : ℝ) := by
    have hkhi_gt : β * (N : ℝ) / (2 * Real.pi) - 1 < (k_hi : ℝ) := by
      linarith [Int.lt_floor_add_one (β * (N : ℝ) / (2 * Real.pi))]
    have hkhi_mul := mul_lt_mul_of_pos_right hkhi_gt Real.two_pi_pos
    have h2pi_k : β * (N : ℝ) / (2 * Real.pi) * (2 * Real.pi) = β * (N : ℝ) :=
      div_mul_cancel₀ _ Real.two_pi_pos.ne'
    have hκμ_r : (k_hi : ℝ) - 1 ≤ (κ μ : ℝ) := by exact_mod_cast hκμ_ge
    dsimp [θ, rsAngle]
    have hN_eq : ((2 ^ n : ℕ) : ℝ) = (N : ℝ) := rfl
    rw [hN_eq, sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hN_pos]
    nlinarith [Real.two_pi_pos]
  have hmesh_le : meshSubarc α β θ μ ≤ 8 * Real.pi / (N : ℝ) := by
    rw [meshSubarc_eq_sup' hμ]
    refine Finset.sup'_le _ _ fun j hj ↦ ?_
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjμ1⟩
    rcases eq_or_ne j 1 with rfl | hj_ne1
    · rw [Nat.sub_self, θExt_zero, θExt_of_mem_Icc (Finset.mem_Icc.mpr ⟨le_rfl, hμ⟩)]
      linarith [show 2 * (4 * Real.pi / (N : ℝ)) = 8 * Real.pi / (N : ℝ) by ring]
    · rcases eq_or_ne j (μ + 1) with rfl | hj_ne_last
      · rw [Nat.add_sub_cancel, θExt_succ_self,
          θExt_of_mem_Icc (Finset.mem_Icc.mpr ⟨hμ, le_rfl⟩)]
        linarith [show 2 * (4 * Real.pi / (N : ℝ)) = 8 * Real.pi / (N : ℝ) by ring]
      · have hj_m : j ∈ Finset.Icc 1 μ := Finset.mem_Icc.mpr ⟨hj1, by omega⟩
        have hj1_m : j - 1 ∈ Finset.Icc 1 μ := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        rw [θExt_of_mem_Icc hj_m, θExt_of_mem_Icc hj1_m]
        have hκ_step : κ j - κ (j - 1) ≤ 2 := by
          by_contra hgt; push Not at hgt
          have hm1 := Finset.mem_Icc.mp (Finset.mem_filter.mp (hκ_mem (j - 1) hj1_m)).1
          have hm2 := Finset.mem_Icc.mp (Finset.mem_filter.mp (hκ_mem j hj_m)).1
          have hnone : ∀ k ∈ S, k ≤ κ (j - 1) ∨ κ j ≤ k := fun k hk ↦ by
            obtain ⟨idx, hidx⟩ := hemb_surj k hk
            have hidx_le : idx.1 + 1 ≤ μ := idx.isLt
            have hκ_idx : κ (idx.1 + 1) = k := (hκ_apply (by omega) hidx_le).trans hidx
            rcases le_or_gt (idx.1 + 1) (j - 1) with hle | hgt'
            · exact Or.inl (hκ_idx ▸ hκ_strict.monotoneOn ⟨by omega, hidx_le⟩
                (Finset.mem_Icc.mp hj1_m) hle)
            · exact Or.inr (hκ_idx ▸ hκ_strict.monotoneOn (Finset.mem_Icc.mp hj_m)
                ⟨by omega, hidx_le⟩ (by omega))
          rcases lemma_3_5_pair n (κ (j - 1) + 1) with ha | hb
          · have hmem : κ (j - 1) + 1 ∈ S := Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ha⟩
            have := hnone _ hmem; omega
          · rw [add_assoc] at hb
            have hmem : κ (j - 1) + 2 ∈ S := Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hb⟩
            have := hnone _ hmem; omega
        have hdiff_r : (κ j : ℝ) - (κ (j - 1) : ℝ) ≤ 2 := by exact_mod_cast hκ_step
        dsimp [θ, rsAngle]
        have hN_eq : ((2 ^ n : ℕ) : ℝ) = (N : ℝ) := rfl
        rw [hN_eq, ← sub_div, ← mul_sub]
        refine div_le_div_of_nonneg_right ?_ hN_pos.le
        nlinarith [Real.two_pi_pos]
  have hgood_j : ∀ j ∈ Finset.Icc 1 μ,
      γ * (2 : ℝ) ^ (n + 1) ≤ ‖(rudinShapiroP n).eval (Complex.exp (Complex.I * θ j))‖ ^ 2 :=
    fun j hj ↦ by
      have hmem := (Finset.mem_filter.mp (hκ_mem j hj)).2
      simpa [good, rsRoot, θ] using hmem
  exact ⟨μ, θ, hμ, hθ_strict, hθ1, hθμ, hmesh_le, hgood_j⟩

end Papers.arxiv_1406_2233
