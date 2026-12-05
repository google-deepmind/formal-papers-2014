module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ken Joffaniel M. Gonzales, Roberto B.
   Corcino, Richell O. Celeste, "Rook theoretic proofs of some identities related to Spivey's
   Bell number formula", arXiv:1410.0742, https://arxiv.org/abs/1410.0742. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1410_0742.Defs
public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import PaperLib.Combinatorics.Enumerative.Stirling
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Ring

/-!
# Hsu-Shiue, Remmel-Wachs Type II Generalized Stirling Numbers, and `jCDPrime`

Formalizes the Hsu-Shiue generalized Stirling numbers $S^1_{n,k}(\alpha,\beta,\rho)$ and
$S^2_{n,k}(\alpha,\beta,\rho)$, their polynomial basis expansions (using canonical
`degenerateDescPochhammer` from `PaperLib.Combinatorics.Enumerative.DegenerateStirling`) and
classical Stirling specializations, the Remmel-Wachs $(p,q)$-bracket, general $(p,q)$ and $(1,q)$
Type II generalized Stirling numbers, Bell polynomials, and the repaired $(VU)^n V$ board
`jCDPrime` and `genStirlingCDPrime`.

## Main declarations

- `hsuShiueS1`, `hsuShiueS2`, `hsuShiueS1_eq_hsuShiueS2_dual`,
  `degenerateDescPochhammer_eq_sum_hsuShiueS1`, `degenerateDescPochhammer_eq_sum_hsuShiueS2`,
  `hsuShiueS1_zero_one_zero`, `hsuShiueS2_zero_one_zero`
- `pqBracket`, `pqBracket_zero`, `pqBracket_one`, `pqBracket_one_left`,
  `rwPQStirling1`, `rwPQStirling2`, `rwPQStirling1_one_left`, `rwPQStirling2_one_left`,
  `rwPQStirling1_eq_rwPQStirling2_dual`, `rwPQStirling1_zero_one_zero_one`,
  `rwPQStirling2_zero_one_zero_one`
- `rwStirling1`, `rwStirling2`, `rwStirling1_eq_rwStirling2_dual`,
  `rwStirling1_zero_one_zero_one`, `rwStirling2_zero_one_zero_one`, `rwBellPoly`
- `jCDPrime`, `jCDPrime_height_mono`, `genStirlingCDPrime`

## Source correspondence

- `arXiv:1410.0742v1`, `main.tex` Section 4 (`L328-341`, `L344`) and Proposition 9 (`L358`),
  under standard Lean axioms.

## Formalization notes

- `main.tex:333` swaps the $(0,1,0)$ specializations of $S^1$ and $S^2$.
- `main.tex:337-338` leaves the parameter $t$ in $p^{t-k\beta}$ / $p^{t+\rho-k\alpha}$ unbound
  and omits the `_{p,q}` bracket subscripts.
- `main.tex:340` contradicts itself at $(n,k) = (0,0)$ by asserting both $S^{1,p,q}_{0,0} = 1$
  and $S_{n,k} = 0$ when $k = 0$; omits the boundary product $\prod_{i=0}^{n-1} [\rho - i\alpha]_q$
  at $k = 0, n \ge 1$; and asserts general duality $S^{1,p,q}_{n,k}(\alpha,\beta,\rho) =
  S^{2,p,q}_{n,k}(\beta,\alpha,-\rho)$, which fails when $p \neq 1$ and $\rho \neq 0$.
- Proposition 9 (`main.tex:358`) requires the $(VU)^n V$ board `jCDPrime n (β - α) ρ` rather than
  `jCD n (β - α) (-ρ)`.
-/

namespace Papers.arxiv_1410_0742

open Finset Real
open scoped Polynomial

public section

/-! ### Hsu-Shiue generalized Stirling numbers and degenerate Pochhammer expansions -/

/-- Hsu-Shiue generalized Stirling numbers of the first kind $S^1_{n,k}(\alpha,\beta,\rho)$. -/
noncomputable def hsuShiueS1 (α β ρ : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => (ρ - (n : ℝ) * α) * hsuShiueS1 α β ρ n 0
  | n + 1, k + 1 =>
      hsuShiueS1 α β ρ n k +
        ((k + 1 : ℝ) * β - (n : ℝ) * α + ρ) * hsuShiueS1 α β ρ n (k + 1)

/-- Pattern-matching characterization of `hsuShiueS1`. -/
theorem hsuShiueS1_def (α β ρ : ℝ) (n k : ℕ) :
    hsuShiueS1 α β ρ n k =
      match n, k with
      | 0, 0 => 1
      | 0, _ + 1 => 0
      | n + 1, 0 => (ρ - (n : ℝ) * α) * hsuShiueS1 α β ρ n 0
      | n + 1, k + 1 =>
          hsuShiueS1 α β ρ n k +
            ((k + 1 : ℝ) * β - (n : ℝ) * α + ρ) * hsuShiueS1 α β ρ n (k + 1) := by
  cases n <;> cases k <;> rfl

/-- Base value $S^1_{0,0}(\alpha,\beta,\rho) = 1$. -/
@[simp]
theorem hsuShiueS1_zero_zero (α β ρ : ℝ) : hsuShiueS1 α β ρ 0 0 = 1 := by rw [hsuShiueS1_def]

/-- Boundary vanishing $S^1_{0,k+1}(\alpha,\beta,\rho) = 0$. -/
@[simp]
theorem hsuShiueS1_zero_succ (α β ρ : ℝ) (k : ℕ) : hsuShiueS1 α β ρ 0 (k + 1) = 0 := by
  rw [hsuShiueS1_def]

/-- Zero-column recurrence for $S^1_{n+1,0}(\alpha,\beta,\rho)$. -/
@[simp]
theorem hsuShiueS1_succ_zero (α β ρ : ℝ) (n : ℕ) :
    hsuShiueS1 α β ρ (n + 1) 0 = (ρ - (n : ℝ) * α) * hsuShiueS1 α β ρ n 0 := by
  rw [hsuShiueS1_def]

/-- Triangular recurrence for $S^1_{n+1,k+1}(\alpha,\beta,\rho)$. -/
@[simp]
theorem hsuShiueS1_succ_succ (α β ρ : ℝ) (n k : ℕ) :
    hsuShiueS1 α β ρ (n + 1) (k + 1) =
      hsuShiueS1 α β ρ n k +
        ((k + 1 : ℝ) * β - (n : ℝ) * α + ρ) * hsuShiueS1 α β ρ n (k + 1) := by
  rw [hsuShiueS1_def]

/-- Upper-triangular vanishing $S^1_{n,k}(\alpha,\beta,\rho) = 0$ for $n < k$. -/
theorem hsuShiueS1_of_lt (α β ρ : ℝ) {n k : ℕ} (h : n < k) :
    hsuShiueS1 α β ρ n k = 0 := by
  induction n generalizing k with
  | zero =>
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
      simp
  | succ n ih =>
      cases k with
      | zero => omega
      | succ k =>
          rw [hsuShiueS1_succ_succ, ih (Nat.lt_of_succ_lt h), ih (Nat.lt_of_succ_lt_succ h)]
          simp

/-- Hsu-Shiue generalized Stirling numbers of the second kind $S^2_{n,k}(\alpha,\beta,\rho)$,
defined by parameter duality as $S^1_{n,k}(\beta,\alpha,-\rho)$. -/
noncomputable def hsuShiueS2 (α β ρ : ℝ) (n k : ℕ) : ℝ := hsuShiueS1 β α (-ρ) n k

/-- Unfolding identity for `hsuShiueS2`. -/
theorem hsuShiueS2_def (α β ρ : ℝ) (n k : ℕ) :
    hsuShiueS2 α β ρ n k = hsuShiueS1 β α (-ρ) n k := by rw [hsuShiueS2]

/-- Parameter duality $S^1_{n,k}(\alpha,\beta,\rho) = S^2_{n,k}(\beta,\alpha,-\rho)$. -/
theorem hsuShiueS1_eq_hsuShiueS2_dual (α β ρ : ℝ) (n k : ℕ) :
    hsuShiueS1 α β ρ n k = hsuShiueS2 β α (-ρ) n k := by simp [hsuShiueS2_def]

/-- Base value $S^2_{0,0}(\alpha,\beta,\rho) = 1$. -/
@[simp]
theorem hsuShiueS2_zero_zero (α β ρ : ℝ) : hsuShiueS2 α β ρ 0 0 = 1 := by simp [hsuShiueS2_def]

/-- Boundary vanishing $S^2_{0,k+1}(\alpha,\beta,\rho) = 0$. -/
@[simp]
theorem hsuShiueS2_zero_succ (α β ρ : ℝ) (k : ℕ) : hsuShiueS2 α β ρ 0 (k + 1) = 0 := by
  simp [hsuShiueS2_def]

/-- Zero-column recurrence for $S^2_{n+1,0}(\alpha,\beta,\rho)$. -/
@[simp]
theorem hsuShiueS2_succ_zero (α β ρ : ℝ) (n : ℕ) :
    hsuShiueS2 α β ρ (n + 1) 0 = (-ρ - (n : ℝ) * β) * hsuShiueS2 α β ρ n 0 := by
  simp [hsuShiueS2_def]

/-- Triangular recurrence for $S^2_{n+1,k+1}(\alpha,\beta,\rho)$. -/
@[simp]
theorem hsuShiueS2_succ_succ (α β ρ : ℝ) (n k : ℕ) :
    hsuShiueS2 α β ρ (n + 1) (k + 1) =
      hsuShiueS2 α β ρ n k +
        ((k + 1 : ℝ) * α - (n : ℝ) * β - ρ) * hsuShiueS2 α β ρ n (k + 1) := by
  rw [hsuShiueS2_def, hsuShiueS1_succ_succ, ← hsuShiueS2_def, ← hsuShiueS2_def]
  ring

/-- Upper-triangular vanishing $S^2_{n,k}(\alpha,\beta,\rho) = 0$ for $n < k$. -/
theorem hsuShiueS2_of_lt (α β ρ : ℝ) {n k : ℕ} (h : n < k) : hsuShiueS2 α β ρ n k = 0 := by
  rw [hsuShiueS2_def]
  exact hsuShiueS1_of_lt β α (-ρ) h

private lemma degenerateDescPochhammer_comp_sub_succ (β ρ : ℝ) (k : ℕ) :
    (degenerateDescPochhammer ℝ β (k + 1)).comp (Polynomial.X - Polynomial.C ρ) =
      (degenerateDescPochhammer ℝ β k).comp (Polynomial.X - Polynomial.C ρ) *
        (Polynomial.X - Polynomial.C ρ - Polynomial.C ((k : ℝ) * β)) := by
  rw [degenerateDescPochhammer_succ, Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp,
    Polynomial.C_comp]

/-- Hsu-Shiue change-of-basis expansion
$(X|\alpha)_n = \sum_{k=0}^n S^1_{n,k}(\alpha,\beta,\rho) (X-\rho|\beta)_k$. -/
theorem degenerateDescPochhammer_eq_sum_hsuShiueS1 (α β ρ : ℝ) (n : ℕ) :
    degenerateDescPochhammer ℝ α n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (hsuShiueS1 α β ρ n k) *
          (degenerateDescPochhammer ℝ β k).comp (Polynomial.X - Polynomial.C ρ) := by
  induction n with
  | zero => simp
  | succ n ih =>
      let P : ℕ → ℝ[X] := fun k ↦
        (degenerateDescPochhammer ℝ β k).comp (Polynomial.X - Polynomial.C ρ)
      have hstep : ∀ k : ℕ,
          P k * (Polynomial.X - Polynomial.C ((n : ℝ) * α)) =
            P (k + 1) + Polynomial.C ((k : ℝ) * β - (n : ℝ) * α + ρ) * P k := by
        intro k
        have hlin : (Polynomial.X - Polynomial.C ((n : ℝ) * α) : ℝ[X]) =
            (Polynomial.X - Polynomial.C ρ - Polynomial.C ((k : ℝ) * β)) +
              Polynomial.C ((k : ℝ) * β - (n : ℝ) * α + ρ) := by
          rw [map_add, map_sub]
          ring
        dsimp only [P]
        rw [hlin, mul_add, ← degenerateDescPochhammer_comp_sub_succ, mul_comm _ (Polynomial.C _)]
      have hshift :
          ∑ k ∈ Finset.range (n + 1),
              Polynomial.C (((k : ℝ) * β - (n : ℝ) * α + ρ) * hsuShiueS1 α β ρ n k) * P k =
            (∑ k ∈ Finset.range (n + 1),
              Polynomial.C (((k + 1 : ℝ) * β - (n : ℝ) * α + ρ) *
                hsuShiueS1 α β ρ n (k + 1)) * P (k + 1)) +
              Polynomial.C (hsuShiueS1 α β ρ (n + 1) 0) * P 0 := by
        have htop :
            Polynomial.C ((((n + 1 : ℕ) : ℝ) * β - (n : ℝ) * α + ρ) *
              hsuShiueS1 α β ρ n (n + 1)) * P (n + 1) = 0 := by
          simp [hsuShiueS1_of_lt α β ρ n.lt_succ_self]
        rw [← add_zero (∑ k ∈ Finset.range (n + 1), _), ← htop,
          ← Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_mul, zero_sub, hsuShiueS1_succ_zero]
        exact congrArg₂ (· + ·)
          (Finset.sum_congr rfl fun k _ ↦ by push_cast; rfl) (by rw [neg_add_eq_sub])
      rw [degenerateDescPochhammer_succ, ih, Finset.sum_mul]
      have hmul :
          ∑ k ∈ Finset.range (n + 1),
              Polynomial.C (hsuShiueS1 α β ρ n k) * P k *
                (Polynomial.X - Polynomial.C ((n : ℝ) * α)) =
            (∑ k ∈ Finset.range (n + 1), Polynomial.C (hsuShiueS1 α β ρ n k) * P (k + 1)) +
              ∑ k ∈ Finset.range (n + 1),
                Polynomial.C (((k : ℝ) * β - (n : ℝ) * α + ρ) *
                  hsuShiueS1 α β ρ n k) * P k := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_assoc, hstep k, mul_add, ← mul_assoc, ← Polynomial.C_mul,
          mul_comm (hsuShiueS1 _ _ _ _ _)]
      rw [hmul, hshift, Finset.sum_range_succ' _ (n + 1)]
      simp only [hsuShiueS1_succ_succ, map_add, map_mul, add_mul, Finset.sum_add_distrib]
      rw [← add_assoc, add_comm (∑ k ∈ Finset.range (n + 1), _)]

/-- Dual Hsu-Shiue change-of-basis expansion
$(X|\beta)_n = \sum_{k=0}^n S^2_{n,k}(\alpha,\beta,\rho) (X+\rho|\alpha)_k$. -/
theorem degenerateDescPochhammer_eq_sum_hsuShiueS2 (α β ρ : ℝ) (n : ℕ) :
    degenerateDescPochhammer ℝ β n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (hsuShiueS2 α β ρ n k) *
          (degenerateDescPochhammer ℝ α k).comp (Polynomial.X + Polynomial.C ρ) := by
  have h := degenerateDescPochhammer_eq_sum_hsuShiueS1 β α (-ρ) n
  simpa [hsuShiueS2_def, map_neg, sub_neg_eq_add] using h

/-- Specialization $(0, 1, 0)$ of `hsuShiueS1` gives Stirling numbers of the second kind. -/
theorem hsuShiueS1_zero_one_zero (n k : ℕ) :
    hsuShiueS1 0 1 0 n k = (Nat.stirlingSecond n k : ℝ) := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
      cases k with
      | zero => simp
      | succ k =>
          rw [hsuShiueS1_succ_succ, ih k, ih (k + 1), Nat.stirlingSecond_succ_succ]
          push_cast
          ring

/-- Specialization $(0, 1, 0)$ of `hsuShiueS2` gives signed Stirling numbers of the first
kind. -/
theorem hsuShiueS2_zero_one_zero (n k : ℕ) :
    hsuShiueS2 0 1 0 n k = (Nat.signedStirlingFirst n k : ℝ) := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
      cases k with
      | zero =>
          rw [hsuShiueS2_succ_zero, ih 0]
          cases n <;> simp
      | succ k =>
          rw [hsuShiueS2_succ_succ, ih k, ih (k + 1), Nat.signedStirlingFirst_succ_succ]
          push_cast
          ring

/-! ### Remmel-Wachs Type II `(p, q)`- and `(1, q)`-Stirling numbers -/

/-- The real $(p,q)$-bracket $[\gamma]_{p,q} = (p^\gamma - q^\gamma)/(p - q)$ for $p \neq q$,
extended by $p^{\gamma - 1} \gamma$ at $p = q$. -/
noncomputable def pqBracket (p q γ : ℝ) : ℝ :=
  if p = q then p ^ (γ - 1) * γ else (p ^ γ - q ^ γ) / (p - q)

/-- Unfolding identity for `pqBracket`. -/
theorem pqBracket_def (p q γ : ℝ) :
    pqBracket p q γ = if p = q then p ^ (γ - 1) * γ else (p ^ γ - q ^ γ) / (p - q) := by
  rw [pqBracket]

/-- Diagonal evaluation $[\gamma]_{p,p} = p^{\gamma - 1} \gamma$. -/
@[simp]
theorem pqBracket_self (p γ : ℝ) : pqBracket p p γ = p ^ (γ - 1) * γ := by simp [pqBracket_def]

/-- Off-diagonal formula $[\gamma]_{p,q} = (p^\gamma - q^\gamma)/(p - q)$ for $p \neq q$. -/
theorem pqBracket_ne {p q : ℝ} (hpq : p ≠ q) (γ : ℝ) :
    pqBracket p q γ = (p ^ γ - q ^ γ) / (p - q) := by simp [pqBracket_def, hpq]

/-- Base value $[0]_{p,q} = 0$. -/
@[simp]
theorem pqBracket_zero (p q : ℝ) : pqBracket p q 0 = 0 := by
  by_cases h : p = q <;> simp [pqBracket_def, h]

/-- Base value $[1]_{p,q} = 1$. -/
@[simp]
theorem pqBracket_one (p q : ℝ) : pqBracket p q 1 = 1 := by
  by_cases h : p = q
  · subst h
    simp
  · rw [pqBracket_ne h, Real.rpow_one, Real.rpow_one, div_self (sub_ne_zero.mpr h)]

/-- Reduction of the $(1,q)$-bracket to `Real.qBracket`. -/
theorem pqBracket_one_left (q γ : ℝ) : pqBracket 1 q γ = Real.qBracket q γ := by
  by_cases h1 : q = 1
  · subst h1
    simp
  · rw [pqBracket_ne (Ne.symm h1), real_qBracket_ne_one h1, Real.one_rpow]
    have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr h1
    have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    field_simp
    ring

/-- Remmel-Wachs Type II $(1,q)$-generalized Stirling numbers of the first kind
$S^{1,1,q}_{n,k}(\alpha,\beta,\rho)$. -/
noncomputable def rwStirling1 (α β ρ q : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => Real.qBracket q (ρ - (n : ℝ) * α) * rwStirling1 α β ρ q n 0
  | n + 1, k + 1 =>
      q ^ ((k : ℝ) * β - (n : ℝ) * α + ρ) * rwStirling1 α β ρ q n k +
        Real.qBracket q ((k + 1 : ℝ) * β - (n : ℝ) * α + ρ) * rwStirling1 α β ρ q n (k + 1)

/-- Pattern-matching characterization of `rwStirling1`. -/
theorem rwStirling1_def (α β ρ q : ℝ) (n k : ℕ) :
    rwStirling1 α β ρ q n k =
      match n, k with
      | 0, 0 => 1
      | 0, _ + 1 => 0
      | n + 1, 0 => Real.qBracket q (ρ - (n : ℝ) * α) * rwStirling1 α β ρ q n 0
      | n + 1, k + 1 =>
          q ^ ((k : ℝ) * β - (n : ℝ) * α + ρ) * rwStirling1 α β ρ q n k +
            Real.qBracket q ((k + 1 : ℝ) * β - (n : ℝ) * α + ρ) *
              rwStirling1 α β ρ q n (k + 1) := by
  cases n <;> cases k <;> rfl

/-- Base value $S^{1,1,q}_{0,0}(\alpha,\beta,\rho) = 1$. -/
@[simp]
theorem rwStirling1_zero_zero (α β ρ q : ℝ) : rwStirling1 α β ρ q 0 0 = 1 := by
  rw [rwStirling1_def]

/-- Boundary vanishing $S^{1,1,q}_{0,k+1}(\alpha,\beta,\rho) = 0$. -/
@[simp]
theorem rwStirling1_zero_succ (α β ρ q : ℝ) (k : ℕ) : rwStirling1 α β ρ q 0 (k + 1) = 0 := by
  rw [rwStirling1_def]

/-- Zero-column recurrence for $S^{1,1,q}_{n+1,0}(\alpha,\beta,\rho)$. -/
@[simp]
theorem rwStirling1_succ_zero (α β ρ q : ℝ) (n : ℕ) :
    rwStirling1 α β ρ q (n + 1) 0 =
      Real.qBracket q (ρ - (n : ℝ) * α) * rwStirling1 α β ρ q n 0 := by
  rw [rwStirling1_def]

/-- Triangular recurrence for $S^{1,1,q}_{n+1,k+1}(\alpha,\beta,\rho)$. -/
@[simp]
theorem rwStirling1_succ_succ (α β ρ q : ℝ) (n k : ℕ) :
    rwStirling1 α β ρ q (n + 1) (k + 1) =
      q ^ ((k : ℝ) * β - (n : ℝ) * α + ρ) * rwStirling1 α β ρ q n k +
        Real.qBracket q ((k + 1 : ℝ) * β - (n : ℝ) * α + ρ) *
          rwStirling1 α β ρ q n (k + 1) := by
  rw [rwStirling1_def]

/-- Upper-triangular vanishing $S^{1,1,q}_{n,k}(\alpha,\beta,\rho) = 0$ for $n < k$. -/
theorem rwStirling1_of_lt (α β ρ q : ℝ) {n k : ℕ} (h : n < k) :
    rwStirling1 α β ρ q n k = 0 := by
  induction n generalizing k with
  | zero =>
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
      simp
  | succ n ih =>
      cases k with
      | zero => omega
      | succ k =>
          rw [rwStirling1_succ_succ, ih (Nat.lt_of_succ_lt h), ih (Nat.lt_of_succ_lt_succ h)]
          simp

/-- Zero-column vanishing $S^{1,1,q}_{n+1,0}(\alpha,\beta,0) = 0$ when $\rho = 0$. -/
theorem rwStirling1_rho_zero_succ_zero (α β q : ℝ) (n : ℕ) :
    rwStirling1 α β 0 q (n + 1) 0 = 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

/-- Classical limit $q = 1$: `rwStirling1` reduces to `hsuShiueS1`. -/
theorem rwStirling1_one_eq_hsuShiueS1 (α β ρ : ℝ) (n k : ℕ) :
    rwStirling1 α β ρ 1 n k = hsuShiueS1 α β ρ n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
      cases k with
      | zero => simp [ih 0]
      | succ k => simp [ih k, ih (k + 1)]

/-- Specialization $(\alpha,\beta,\rho,q) = (0,1,0,1)$ gives Stirling numbers of the second
kind. -/
theorem rwStirling1_zero_one_zero_one (n k : ℕ) :
    rwStirling1 0 1 0 1 n k = (Nat.stirlingSecond n k : ℝ) := by
  rw [rwStirling1_one_eq_hsuShiueS1, hsuShiueS1_zero_one_zero]

/-- Remmel-Wachs Type II $(1,q)$-generalized Stirling numbers of the second kind
$S^{2,1,q}_{n,k}(\alpha,\beta,\rho)$, defined as $S^{1,1,q}_{n,k}(\beta,\alpha,-\rho)$. -/
noncomputable def rwStirling2 (α β ρ q : ℝ) (n k : ℕ) : ℝ := rwStirling1 β α (-ρ) q n k

/-- Unfolding identity for `rwStirling2`. -/
theorem rwStirling2_def (α β ρ q : ℝ) (n k : ℕ) :
    rwStirling2 α β ρ q n k = rwStirling1 β α (-ρ) q n k := by rw [rwStirling2]

/-- Parameter duality $S^{1,1,q}_{n,k}(\alpha,\beta,\rho) =
S^{2,1,q}_{n,k}(\beta,\alpha,-\rho)$. -/
theorem rwStirling1_eq_rwStirling2_dual (α β ρ q : ℝ) (n k : ℕ) :
    rwStirling1 α β ρ q n k = rwStirling2 β α (-ρ) q n k := by simp [rwStirling2_def]

/-- Classical limit $q = 1$: `rwStirling2` reduces to `hsuShiueS2`. -/
theorem rwStirling2_one_eq_hsuShiueS2 (α β ρ : ℝ) (n k : ℕ) :
    rwStirling2 α β ρ 1 n k = hsuShiueS2 α β ρ n k := by
  rw [rwStirling2_def, hsuShiueS2_def, rwStirling1_one_eq_hsuShiueS1]

/-- Specialization $(\alpha,\beta,\rho,q) = (0,1,0,1)$ of `rwStirling2` gives signed Stirling
numbers of the first kind. -/
theorem rwStirling2_zero_one_zero_one (n k : ℕ) :
    rwStirling2 0 1 0 1 n k = (Nat.signedStirlingFirst n k : ℝ) := by
  rw [rwStirling2_one_eq_hsuShiueS2, hsuShiueS2_zero_one_zero]

/-- General $(p,q)$ Remmel-Wachs Type II generalized Stirling numbers of the first kind
$S^{1,p,q}_{n,k}(\alpha,\beta,\rho)$ with explicit exponent shift `t` (`main.tex:337, 340`). -/
noncomputable def rwPQStirling1 (α β ρ p q t : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => p ^ t * pqBracket p q (ρ - (n : ℝ) * α) * rwPQStirling1 α β ρ p q t n 0
  | n + 1, k + 1 =>
      q ^ ((k : ℝ) * β - (n : ℝ) * α + ρ) * rwPQStirling1 α β ρ p q t n k +
        p ^ (t - (k + 1 : ℝ) * β) * pqBracket p q ((k + 1 : ℝ) * β - (n : ℝ) * α + ρ) *
          rwPQStirling1 α β ρ p q t n (k + 1)

/-- Pattern-matching characterization of `rwPQStirling1`. -/
theorem rwPQStirling1_def (α β ρ p q t : ℝ) (n k : ℕ) :
    rwPQStirling1 α β ρ p q t n k =
      match n, k with
      | 0, 0 => 1
      | 0, _ + 1 => 0
      | n + 1, 0 => p ^ t * pqBracket p q (ρ - (n : ℝ) * α) * rwPQStirling1 α β ρ p q t n 0
      | n + 1, k + 1 =>
          q ^ ((k : ℝ) * β - (n : ℝ) * α + ρ) * rwPQStirling1 α β ρ p q t n k +
            p ^ (t - (k + 1 : ℝ) * β) * pqBracket p q ((k + 1 : ℝ) * β - (n : ℝ) * α + ρ) *
              rwPQStirling1 α β ρ p q t n (k + 1) := by
  cases n <;> cases k <;> rfl

/-- Base value $S^{1,p,q}_{0,0}(\alpha,\beta,\rho) = 1$. -/
@[simp]
theorem rwPQStirling1_zero_zero (α β ρ p q t : ℝ) : rwPQStirling1 α β ρ p q t 0 0 = 1 := by
  rw [rwPQStirling1_def]

/-- Boundary vanishing $S^{1,p,q}_{0,k+1}(\alpha,\beta,\rho) = 0$. -/
@[simp]
theorem rwPQStirling1_zero_succ (α β ρ p q t : ℝ) (k : ℕ) :
    rwPQStirling1 α β ρ p q t 0 (k + 1) = 0 := by
  rw [rwPQStirling1_def]

/-- Zero-column recurrence for $S^{1,p,q}_{n+1,0}(\alpha,\beta,\rho)$. -/
@[simp]
theorem rwPQStirling1_succ_zero (α β ρ p q t : ℝ) (n : ℕ) :
    rwPQStirling1 α β ρ p q t (n + 1) 0 =
      p ^ t * pqBracket p q (ρ - (n : ℝ) * α) * rwPQStirling1 α β ρ p q t n 0 := by
  rw [rwPQStirling1_def]

/-- Triangular recurrence for $S^{1,p,q}_{n+1,k+1}(\alpha,\beta,\rho)$. -/
@[simp]
theorem rwPQStirling1_succ_succ (α β ρ p q t : ℝ) (n k : ℕ) :
    rwPQStirling1 α β ρ p q t (n + 1) (k + 1) =
      q ^ ((k : ℝ) * β - (n : ℝ) * α + ρ) * rwPQStirling1 α β ρ p q t n k +
        p ^ (t - (k + 1 : ℝ) * β) * pqBracket p q ((k + 1 : ℝ) * β - (n : ℝ) * α + ρ) *
          rwPQStirling1 α β ρ p q t n (k + 1) := by
  rw [rwPQStirling1_def]

/-- Upper-triangular vanishing $S^{1,p,q}_{n,k}(\alpha,\beta,\rho) = 0$ for $n < k$. -/
theorem rwPQStirling1_of_lt (α β ρ p q t : ℝ) {n k : ℕ} (h : n < k) :
    rwPQStirling1 α β ρ p q t n k = 0 := by
  induction n generalizing k with
  | zero =>
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
      simp
  | succ n ih =>
      cases k with
      | zero => omega
      | succ k =>
          rw [rwPQStirling1_succ_succ, ih (Nat.lt_of_succ_lt h), ih (Nat.lt_of_succ_lt_succ h)]
          simp

/-- Zero-column vanishing $S^{1,p,q}_{n+1,0}(\alpha,\beta,0) = 0$ when $\rho = 0$. -/
theorem rwPQStirling1_rho_zero_succ_zero (α β p q t : ℝ) (n : ℕ) :
    rwPQStirling1 α β 0 p q t (n + 1) 0 = 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

/-- Reduction of `rwPQStirling1` at $p = 1$ to `rwStirling1` via `pqBracket_one_left`. -/
theorem rwPQStirling1_one_left (α β ρ q t : ℝ) (n k : ℕ) :
    rwPQStirling1 α β ρ 1 q t n k = rwStirling1 α β ρ q n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
      cases k with
      | zero => simp [ih 0, pqBracket_one_left]
      | succ k => simp [ih k, ih (k + 1), pqBracket_one_left]

/-- Classical $(0,1,0)$ specialization at $p = q = 1$: `rwPQStirling1` equals Stirling numbers
of the second kind (`main.tex:340`). -/
theorem rwPQStirling1_zero_one_zero_one (t : ℝ) (n k : ℕ) :
    rwPQStirling1 0 1 0 1 1 t n k = (Nat.stirlingSecond n k : ℝ) := by
  rw [rwPQStirling1_one_left, rwStirling1_zero_one_zero_one]

/-- General $(p,q)$ Remmel-Wachs Type II generalized Stirling numbers of the second kind
$S^{2,p,q}_{n,k}(\alpha,\beta,\rho)$ with explicit exponent shift `t` (`main.tex:338, 340`). -/
noncomputable def rwPQStirling2 (α β ρ p q t : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 =>
      p ^ (t + ρ) * pqBracket p q (-ρ - (n : ℝ) * β) * rwPQStirling2 α β ρ p q t n 0
  | n + 1, k + 1 =>
      q ^ (-ρ + (k : ℝ) * α - (n : ℝ) * β) * rwPQStirling2 α β ρ p q t n k +
        p ^ (t + ρ - (k + 1 : ℝ) * α) * pqBracket p q ((k + 1 : ℝ) * α - ρ - (n : ℝ) * β) *
          rwPQStirling2 α β ρ p q t n (k + 1)

/-- Pattern-matching characterization of `rwPQStirling2`. -/
theorem rwPQStirling2_def (α β ρ p q t : ℝ) (n k : ℕ) :
    rwPQStirling2 α β ρ p q t n k =
      match n, k with
      | 0, 0 => 1
      | 0, _ + 1 => 0
      | n + 1, 0 =>
          p ^ (t + ρ) * pqBracket p q (-ρ - (n : ℝ) * β) * rwPQStirling2 α β ρ p q t n 0
      | n + 1, k + 1 =>
          q ^ (-ρ + (k : ℝ) * α - (n : ℝ) * β) * rwPQStirling2 α β ρ p q t n k +
            p ^ (t + ρ - (k + 1 : ℝ) * α) *
              pqBracket p q ((k + 1 : ℝ) * α - ρ - (n : ℝ) * β) *
              rwPQStirling2 α β ρ p q t n (k + 1) := by
  cases n <;> cases k <;> rfl

/-- Base value $S^{2,p,q}_{0,0}(\alpha,\beta,\rho) = 1$. -/
@[simp]
theorem rwPQStirling2_zero_zero (α β ρ p q t : ℝ) : rwPQStirling2 α β ρ p q t 0 0 = 1 := by
  rw [rwPQStirling2_def]

/-- Boundary vanishing $S^{2,p,q}_{0,k+1}(\alpha,\beta,\rho) = 0$. -/
@[simp]
theorem rwPQStirling2_zero_succ (α β ρ p q t : ℝ) (k : ℕ) :
    rwPQStirling2 α β ρ p q t 0 (k + 1) = 0 := by
  rw [rwPQStirling2_def]

/-- Zero-column recurrence for $S^{2,p,q}_{n+1,0}(\alpha,\beta,\rho)$. -/
@[simp]
theorem rwPQStirling2_succ_zero (α β ρ p q t : ℝ) (n : ℕ) :
    rwPQStirling2 α β ρ p q t (n + 1) 0 =
      p ^ (t + ρ) * pqBracket p q (-ρ - (n : ℝ) * β) * rwPQStirling2 α β ρ p q t n 0 := by
  rw [rwPQStirling2_def]

/-- Triangular recurrence for $S^{2,p,q}_{n+1,k+1}(\alpha,\beta,\rho)$. -/
@[simp]
theorem rwPQStirling2_succ_succ (α β ρ p q t : ℝ) (n k : ℕ) :
    rwPQStirling2 α β ρ p q t (n + 1) (k + 1) =
      q ^ (-ρ + (k : ℝ) * α - (n : ℝ) * β) * rwPQStirling2 α β ρ p q t n k +
        p ^ (t + ρ - (k + 1 : ℝ) * α) * pqBracket p q ((k + 1 : ℝ) * α - ρ - (n : ℝ) * β) *
          rwPQStirling2 α β ρ p q t n (k + 1) := by
  rw [rwPQStirling2_def]

/-- Upper-triangular vanishing $S^{2,p,q}_{n,k}(\alpha,\beta,\rho) = 0$ for $n < k$. -/
theorem rwPQStirling2_of_lt (α β ρ p q t : ℝ) {n k : ℕ} (h : n < k) :
    rwPQStirling2 α β ρ p q t n k = 0 := by
  induction n generalizing k with
  | zero =>
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
      simp
  | succ n ih =>
      cases k with
      | zero => omega
      | succ k =>
          rw [rwPQStirling2_succ_succ, ih (Nat.lt_of_succ_lt h), ih (Nat.lt_of_succ_lt_succ h)]
          simp

/-- Zero-column vanishing $S^{2,p,q}_{n+1,0}(\alpha,\beta,0) = 0$ when $\rho = 0$. -/
theorem rwPQStirling2_rho_zero_succ_zero (α β p q t : ℝ) (n : ℕ) :
    rwPQStirling2 α β 0 p q t (n + 1) 0 = 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

/-- Sharp parameter duality $S^{1,p,q}_{n,k}(\alpha,\beta,\rho) =
S^{2,p,q}_{n,k}(\beta,\alpha,-\rho)$, valid whenever $p = 1$ or $\rho = 0$. -/
theorem rwPQStirling1_eq_rwPQStirling2_dual {p : ℝ} (α β ρ q t : ℝ) (h : p = 1 ∨ ρ = 0)
    (n k : ℕ) :
    rwPQStirling1 α β ρ p q t n k = rwPQStirling2 β α (-ρ) p q t n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
      cases k with
      | zero =>
          rcases h with rfl | rfl <;> simp [ih 0]
      | succ k =>
          rcases h with rfl | rfl
          · simp only [rwPQStirling1_succ_succ, rwPQStirling2_succ_succ, ih k, ih (k + 1),
              Real.one_rpow, one_mul, neg_neg, sub_neg_eq_add]
            rw [show (k : ℝ) * β - (n : ℝ) * α + ρ = ρ + (k : ℝ) * β - (n : ℝ) * α by ring,
              show (k + 1 : ℝ) * β - (n : ℝ) * α + ρ =
                (k + 1 : ℝ) * β + ρ - (n : ℝ) * α by ring]
          · simp only [rwPQStirling1_succ_succ, rwPQStirling2_succ_succ, ih k, ih (k + 1),
              neg_zero, add_zero, zero_add, sub_zero]

/-- Reduction of `rwPQStirling2` at $p = 1$ to `rwStirling2`. -/
theorem rwPQStirling2_one_left (α β ρ q t : ℝ) (n k : ℕ) :
    rwPQStirling2 α β ρ 1 q t n k = rwStirling2 α β ρ q n k := by
  rw [rwStirling2_def, ← rwPQStirling1_one_left β α (-ρ) q t n k,
    rwPQStirling1_eq_rwPQStirling2_dual β α (-ρ) q t (Or.inl rfl), neg_neg]

/-- Classical $(0,1,0)$ specialization at $p = q = 1$: `rwPQStirling2` equals signed Stirling
numbers of the first kind. -/
theorem rwPQStirling2_zero_one_zero_one (t : ℝ) (n k : ℕ) :
    rwPQStirling2 0 1 0 1 1 t n k = (Nat.signedStirlingFirst n k : ℝ) := by
  rw [rwPQStirling2_one_left, rwStirling2_zero_one_zero_one]

/-- Remmel-Wachs $(1,q)$-generalized Bell polynomial
$B^{1,1,q}_{n;x}(\alpha,\beta,\rho) = \sum_{k=0}^n S^{1,1,q}_{n,k}(\alpha,\beta,\rho) x^k$. -/
noncomputable def rwBellPoly (α β ρ q : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), rwStirling1 α β ρ q n k * x ^ k

/-- Unfolding identity for `rwBellPoly`. -/
theorem rwBellPoly_def (α β ρ q : ℝ) (n : ℕ) (x : ℝ) :
    rwBellPoly α β ρ q n x = ∑ k ∈ Finset.range (n + 1), rwStirling1 α β ρ q n k * x ^ k := by
  rw [rwBellPoly]

/-! ### Repaired `(VU)^n V` two-parameter board `jCDPrime` -/

/-- Repaired two-parameter $(VU)^n V$ board $J'^{c,d}_n$: column heights `1, 2, ..., n`,
bottom cell pre-weight `d`, and non-bottom cell pre-weight `c`. -/
@[expose] noncomputable def jCDPrime (n : ℕ) (c d : ℝ) : WeightedBoard n where
  height j := j.1 + 1
  defaultPW j r := if r.1 = j.1 then d else c

/-- Column height of `jCDPrime n c d` at column `j`. -/
@[simp]
theorem jCDPrime_height (n : ℕ) (c d : ℝ) (j : Fin n) :
    (jCDPrime n c d).height j = j.1 + 1 := rfl

/-- Default pre-weight of `jCDPrime n c d` at column `j` and row `r`. -/
@[simp]
theorem jCDPrime_defaultPW (n : ℕ) (c d : ℝ) (j : Fin n)
    (r : Fin ((jCDPrime n c d).height j)) :
    (jCDPrime n c d).defaultPW j r = if r.1 = j.1 then d else c := rfl

/-- Monotonicity of column heights for `jCDPrime n c d`. -/
theorem jCDPrime_height_mono (n : ℕ) {c d : ℝ} : Monotone (jCDPrime n c d).height :=
  fun _ _ h ↦ Nat.add_le_add_right h 1

/-- Repaired two-parameter generalized Stirling number on `jCDPrime n c d` under `defaultRule`. -/
noncomputable def genStirlingCDPrime (c d s q : ℝ) (n k : ℕ) : ℝ :=
  if k ≤ n then
    rookWeightSum (jCDPrime n c d) (defaultRule (jCDPrime_height_mono n)) s q (n - k)
  else 0

/-- Unfolding identity for `genStirlingCDPrime`. -/
theorem genStirlingCDPrime_def (c d s q : ℝ) (n k : ℕ) :
    genStirlingCDPrime c d s q n k =
      if k ≤ n then
        rookWeightSum (jCDPrime n c d) (defaultRule (jCDPrime_height_mono n)) s q (n - k)
      else 0 := by
  rw [genStirlingCDPrime]

/-- Evaluation of `genStirlingCDPrime` for $k \le n$. -/
theorem genStirlingCDPrime_of_le (c d s q : ℝ) {n k : ℕ} (hkn : k ≤ n) :
    genStirlingCDPrime c d s q n k =
      rookWeightSum (jCDPrime n c d) (defaultRule (jCDPrime_height_mono n)) s q (n - k) := by
  simp [genStirlingCDPrime_def, hkn]

/-- Vanishing of `genStirlingCDPrime` for $n < k$. -/
@[simp]
theorem genStirlingCDPrime_of_lt (c d s q : ℝ) {n k : ℕ} (hnk : n < k) :
    genStirlingCDPrime c d s q n k = 0 := by
  have h : ¬ k ≤ n := not_le.mpr hnk
  simp [genStirlingCDPrime_def, h]

end

end Papers.arxiv_1410_0742
