module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Filmus, "Orthogonal basis for
   functions over a slice of the Boolean hypercube", arXiv:1406.0142 (v2),
   https://arxiv.org/abs/1406.0142, DOI: https://doi.org/10.37236/4567. Original paper copyright
   (c) 2014 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Influences (§5)

An exchangeable probability distribution on the variables `x_1, …, x_n` enters the paper only
through the expectation functional `P ↦ E[P]` on polynomials. We therefore model an
exchangeable measure by a linear functional `E` on `ℝ[x_1, …, x_n]` with `E[1] = 1`,
`E[P^π] = E[P]` for every permutation `π` of the variables, and `E[P²] ≥ 0`
(`IsExchangeable`).

* `influence E i j f = ½ E[(f^{(i j)} - f)²]` (Definition 5.1);
* `IsExchangeable.influence_eq`: `Inf_{ij}[f] = ‖f‖² - ⟨f, f^{(i j)}⟩`;
* `influence_le_six_three` and **Lemma 5.1** (`influence_triangle`):
  `Inf_{ij}[f] ≤ 9/2 (Inf_{ik}[f] + Inf_{jk}[f])`;
* `tau_eq`: the closing algebraic identity for `τ_m(B)` in Lemma 5.5;
* `johnson_eigenvalue_injective`: the eigenvalues `C(n,2) - d(n+1-d)`, `0 ≤ d ≤ n/2`, are
  distinct (proof of Lemma 4.3).
-/

public section

open MvPolynomial Equiv

namespace Papers.arxiv_1406_0142

variable {n : ℕ}

/-- An *exchangeable expectation* on polynomials in `x_1, …, x_n` (Definition 3.1):
a normalized, positive linear functional invariant under permutations of the variables. -/
structure IsExchangeable (E : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) : Prop where
  map_one : E 1 = 1
  map_rename : ∀ (π : Perm (Fin n)) (P : MvPolynomial (Fin n) ℝ), E (rename π P) = E P
  sq_nonneg : ∀ P : MvPolynomial (Fin n) ℝ, 0 ≤ E (P ^ 2)

/-- The influence `Inf_{ij}[f] = ½ ‖f^{(i j)} - f‖²` of the pair `(i, j)`, where `f^{(i j)}` is
obtained from `f` by switching `x_i` and `x_j` (Definition 5.1). -/
noncomputable def influence (E : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) (i j : Fin n)
    (f : MvPolynomial (Fin n) ℝ) : ℝ :=
  E ((rename (swap i j) f - f) ^ 2) / 2

theorem influence_def (E : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) (i j : Fin n)
    (f : MvPolynomial (Fin n) ℝ) :
    influence E i j f = E ((rename (swap i j) f - f) ^ 2) / 2 := by
  rw [influence]

theorem influence_comm (E : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) (i j : Fin n)
    (f : MvPolynomial (Fin n) ℝ) : influence E j i f = influence E i j f := by
  rw [influence_def, influence_def, swap_comm]

/-- `Inf_{ij}[f] = ‖f‖² - ⟨f, f^{(i j)}⟩` (proof of Lemma 5.5). -/
theorem IsExchangeable.influence_eq {E : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ}
    (hE : IsExchangeable E) (i j : Fin n) (f : MvPolynomial (Fin n) ℝ) :
    influence E i j f = E (f ^ 2) - E (f * rename (swap i j) f) := by
  have h : (rename (swap i j) f - f) ^ 2 =
      rename (swap i j) (f ^ 2) + f ^ 2 - 2 • (f * rename (swap i j) f) := by
    rw [map_pow, two_nsmul]
    ring
  rw [influence_def, h, map_sub, map_add, hE.map_rename, map_nsmul, two_nsmul]
  ring

/-- `E[(a + b + c)²] ≤ 3 (E[a²] + E[b²] + E[c²])`. -/
theorem IsExchangeable.sq_add_add_le {E : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ} (hE : IsExchangeable E)
    (a b c : MvPolynomial (Fin n) ℝ) :
    E ((a + b + c) ^ 2) ≤ 3 * (E (a ^ 2) + E (b ^ 2) + E (c ^ 2)) := by
  have hid : (a ^ 2 + b ^ 2 + c ^ 2) + (a ^ 2 + b ^ 2 + c ^ 2) + (a ^ 2 + b ^ 2 + c ^ 2) -
      (a + b + c) ^ 2 = (a - b) ^ 2 + (b - c) ^ 2 + (a - c) ^ 2 := by ring
  have h := congrArg E hid
  simp only [map_add, map_sub] at h
  have := hE.sq_nonneg (a - b)
  have := hE.sq_nonneg (b - c)
  have := hE.sq_nonneg (a - c)
  linarith

/-- `Inf_{ij}[f] ≤ 6 Inf_{ik}[f] + 3 Inf_{jk}[f]`, from `(i j) = (i k)(j k)(i k)`
(proof of Lemma 5.1). -/
theorem influence_le_six_three {E : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ} (hE : IsExchangeable E)
    (f : MvPolynomial (Fin n) ℝ) {i j k : Fin n} (hji : j ≠ i) (hjk : j ≠ k) :
    influence E i j f ≤ 6 * influence E i k f + 3 * influence E j k f := by
  have hsw : (swap i j : Fin n → Fin n) = swap k i ∘ swap j k ∘ swap k i := by
    rw [← swap_mul_swap_mul_swap hjk hji]
    rfl
  set a := f - rename (swap k i) f
  set b := rename (swap k i) (f - rename (swap j k) f)
  set c := rename (swap k i) (rename (swap j k) (f - rename (swap k i) f))
  have hsum : rename (swap i j) f - f = -(a + b + c) := by
    simp only [a, b, c, hsw, map_sub, rename_rename, Function.comp_assoc]
    ring
  have ha : E (a ^ 2) = 2 * influence E i k f := by
    rw [influence_def, swap_comm i k, show a ^ 2 = (rename (swap k i) f - f) ^ 2 by ring]
    ring
  have hb : E (b ^ 2) = 2 * influence E j k f := by
    rw [influence_def, ← map_pow, hE.map_rename,
      show (f - rename (swap j k) f) ^ 2 = (rename (swap j k) f - f) ^ 2 by ring]
    ring
  have hc : E (c ^ 2) = 2 * influence E i k f := by
    rw [influence_def, ← map_pow, hE.map_rename, ← map_pow, hE.map_rename, swap_comm i k,
      show (f - rename (swap k i) f) ^ 2 = (rename (swap k i) f - f) ^ 2 by ring]
    ring
  have h3 := hE.sq_add_add_le a b c
  rw [influence_def, hsum, neg_sq]
  linarith

/-- **Lemma 5.1.** For distinct `i, j, k`,
`Inf_{ij}[f] ≤ 9/2 (Inf_{ik}[f] + Inf_{jk}[f])`. -/
theorem influence_triangle {E : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ} (hE : IsExchangeable E)
    (f : MvPolynomial (Fin n) ℝ) {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    influence E i j f ≤ 9 / 2 * (influence E i k f + influence E j k f) := by
  have h1 := influence_le_six_three hE f hij.symm hjk
  have h2 := influence_le_six_three hE f hij hik
  rw [influence_comm] at h2
  linarith

/-! ### Algebraic identities -/

/-- The symmetrized transposition operator `T f = ∑_{i < j} f^{(i j)}` (Section 4). -/
noncomputable def transpositionOp (f : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j then rename (swap i j) f else 0

/-- Under an exchangeable expectation, `transpositionOp` is self-adjoint:
`E[f * T g] = E[T f * g]`. -/
theorem IsExchangeable.transpositionOp_selfAdjoint {E : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ}
    (hE : IsExchangeable E) (f g : MvPolynomial (Fin n) ℝ) :
    E (f * transpositionOp g) = E (transpositionOp f * g) := by
  simp only [transpositionOp, Finset.mul_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs
  · have h := hE.map_rename (swap i j) (f * rename (swap i j) g)
    rw [map_mul, rename_rename,
      show (swap i j : Fin n → Fin n) ∘ swap i j = id by funext k; simp,
      rename_id, AlgHom.id_apply] at h
    rw [← h, mul_comm]
  · simp

/-- The closing identity of the proof of Lemma 5.5: with `t = |B ∩ [m]|`,
`(t(t - 3) + (m - t)(m - t - 1))/2 = m(m - 1)/2 - t(m + 1 - t)`. -/
theorem tau_eq (m t : ℚ) :
    (t * (t - 3) + (m - t) * (m - t - 1)) / 2 = m * (m - 1) / 2 - t * (m + 1 - t) := by
  ring

/-- The eigenvalues `C(n, 2) - d(n + 1 - d)` of the operator `f ↦ ∑_{i<j} f^{(i j)}` on the
`d`-th level are distinct for `0 ≤ d ≤ n/2` (proof of Lemma 4.3). -/
theorem johnson_eigenvalue_injective {d₁ d₂ : ℕ} (h₁ : 2 * d₁ ≤ n) (h₂ : 2 * d₂ ≤ n)
    (h : ((n.choose 2 : ℤ) - d₁ * (n + 1 - d₁)) = (n.choose 2 : ℤ) - d₂ * (n + 1 - d₂)) :
    d₁ = d₂ := by
  have h' : ((d₁ : ℤ) - d₂) * ((n : ℤ) + 1 - d₁ - d₂) = 0 := by linear_combination -h
  rcases mul_eq_zero.mp h' with h0 | h0
  · omega
  · omega

end Papers.arxiv_1406_0142
