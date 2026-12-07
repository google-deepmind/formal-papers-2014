module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali S. Janfada and Sajad Salami,
"On $\theta$-congruent numbers on real quadratic number fields", arXiv:1412.3258 (v2),
https://arxiv.org/abs/1412.3258. Original paper copyright (c) 2014 the author(s), licensed
under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Papers.arxiv_1412_3258.Defs
import PaperLib.AlgebraicGeometry.AbelianVariety.MazurConsequences
import Mathlib.NumberTheory.PythagoreanTriples
import Papers.arxiv_1412_3258.TriangleClassification
import Papers.arxiv_1412_3258.TwoDivisibility
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ShortNagellLutz

/-!
# Rational Torsion Classification and Positive-Rank Criterion for $\theta$-Congruent Curves

This module formalizes Fujiwara's classification of the rational torsion subgroup
$T_{n,\theta}(\mathbb{Q}) = E_{n,\theta}(\mathbb{Q})_{\mathrm{tors}}$ for squarefree $n > 0$,
the positive-rank equivalence for $n \notin \{1, 2, 3, 6\}$, and sharp counterexamples to the
printed $8$-torsion exponent typo (`arXiv:1412.3258v2`).

## Main declarations

* `IsFujiwaraEightTorsionParam`, `_def`, `_iff`: corrected $2 \times 8$ torsion
  parameterization (with $r - s = (a^2 - b^2)^4$ for $n = 1$).
* `IsFujiwaraSixTorsionParam`, `_def`, `_iff`: $2 \times 6$ torsion
  parameterization for $n \in \{1, 2, 3, 6\}$.
* `IsFujiwaraFourTorsionParam`, `_def`, `_iff`: $2 \times 4$ torsion
  parameterization (excluding `IsFujiwaraEightTorsionParam`).
* `exists_addOrderOf_eq_eight_thetaCongruentCurve_iff`,
  `exists_addOrderOf_eq_three_thetaCongruentCurve_iff`,
  `exists_addOrderOf_eq_four_thetaCongruentCurve_iff`,
  `not_isAddCyclic_torsion_thetaCongruentCurve`: characterizations (proved in Lean
  with standard axioms) of points of additive order $8$, $3$, $4$ and non-cyclicity of
  $T_{n,\theta}(\mathbb{Q})$.
* `torsion_thetaCongruentCurve_addEquiv_zmod_two_prod_zmod_eight_iff`,
  `_six_iff`, `_four_iff`, `_two_iff`,
  `torsion_thetaCongruentCurve_classification`,
  `torsion_thetaCongruentCurve_addEquiv_zmod_two_prod_zmod_two_of_not_mem`,
  `two_nsmul_eq_zero_of_torsion_thetaCongruentCurve_of_not_mem`: Fujiwara's
  rational torsion classification via `mazur_torsion`.
* `isThetaCongruentOver_rat_iff_pos_finrank`: positive-rank criterion for
  squarefree $n \notin \{1, 2, 3, 6\}$.
* `exists_counterexample_fujiwara_eightTorsion_printed`,
  `exists_counterexample_fujiwara_eightTorsion_printed_missed`: witnesses
  refuting both directions of the printed $n = 1$ condition $r - s = (a - b)^4$.

## Source correspondence

`main.tex` (`arXiv:1412.3258v2`):
* Section 2, Theorem 2.4(2) (lines 235–236):
  `isThetaCongruentOver_rat_iff_pos_finrank` (`Squarefree n` restored).
* Section 2, Theorem 2.5 (lines 242–270):
  `IsFujiwaraEightTorsionParam`, `IsFujiwaraSixTorsionParam`,
  `IsFujiwaraFourTorsionParam`, `torsion_thetaCongruentCurve_addEquiv_zmod_two_prod_zmod_*`,
  and `torsion_thetaCongruentCurve_classification`.

## Formalization notes

1. **Printed `(a - b)^4` in Theorem 2.5(1)(i) (line 251)**: the printed text writes
   `r - s = (a - b)^4` instead of `r - s = (a^2 - b^2)^4`. At `(128, 127, 1, 2, 1)`,
   all printed hypotheses hold yet `T_{1,θ}(ℚ) ≇ ZMod 2 × ZMod 8`; conversely `(128, 47, 1)`
   satisfies `T_{1,θ}(ℚ) ≃+ ZMod 2 × ZMod 8` while failing the printed condition.
2. **Standing `Squarefree n` convention in Theorem 2.4(2) (lines 235–236)**:
   `isThetaCongruentOver_rat_iff_pos_finrank` incorporates the standing `Squarefree n` convention
   stated on line 106.
-/

public section

namespace Papers.arxiv_1412_3258

open PaperLib.WeierstrassCurve

open WeierstrassCurve

open WeierstrassCurve.Affine

/-! ### Fujiwara's torsion parameterization predicates -/

section TorsionParamDefs

/-- Fujiwara's corrected parameterization for `T_{n,θ}(ℚ) ≃+ ZMod 2 × ZMod 8`: there exist coprime
positive integers `a, b` of opposite parity such that either `n = 1`, `r = 8 a^4 b^4`,
`r - s = (a^2 - b^2)^4`, and `b < a < (1 + √2) b`, or `n = 2`, `r = (a^2 - b^2)^4`,
`r - s = 32 a^4 b^4`, and `(1 + √2) b < a`. -/
def IsFujiwaraEightTorsionParam (r s : ℤ) (n : ℕ) : Prop :=
  ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧ ¬ (a ≡ b [MOD 2]) ∧
    ((n = 1 ∧ r = 8 * (a : ℤ) ^ 4 * (b : ℤ) ^ 4 ∧
        r - s = ((a : ℤ) ^ 2 - (b : ℤ) ^ 2) ^ 4 ∧ (a : ℝ) < (1 + Real.sqrt 2) * (b : ℝ) ∧
        b < a) ∨
     (n = 2 ∧ r = ((a : ℤ) ^ 2 - (b : ℤ) ^ 2) ^ 4 ∧
        r - s = 32 * (a : ℤ) ^ 4 * (b : ℤ) ^ 4 ∧ (1 + Real.sqrt 2) * (b : ℝ) < (a : ℝ)))

/-- Definitional unfolding of `IsFujiwaraEightTorsionParam`. -/
theorem isFujiwaraEightTorsionParam_def (r s : ℤ) (n : ℕ) :
    IsFujiwaraEightTorsionParam r s n ↔ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧
      ¬ (a ≡ b [MOD 2]) ∧ ((n = 1 ∧ r = 8 * (a : ℤ) ^ 4 * (b : ℤ) ^ 4 ∧
        r - s = ((a : ℤ) ^ 2 - (b : ℤ) ^ 2) ^ 4 ∧ (a : ℝ) < (1 + Real.sqrt 2) * (b : ℝ) ∧
        b < a) ∨ (n = 2 ∧ r = ((a : ℤ) ^ 2 - (b : ℤ) ^ 2) ^ 4 ∧
          r - s = 32 * (a : ℤ) ^ 4 * (b : ℤ) ^ 4 ∧ (1 + Real.sqrt 2) * (b : ℝ) < (a : ℝ))) :=
  Iff.rfl

/-- Characterization of `IsFujiwaraEightTorsionParam`. -/
@[simp, grind =]
theorem isFujiwaraEightTorsionParam_iff {r s : ℤ} {n : ℕ} :
    IsFujiwaraEightTorsionParam r s n ↔ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧
      ¬ (a ≡ b [MOD 2]) ∧ ((n = 1 ∧ r = 8 * (a : ℤ) ^ 4 * (b : ℤ) ^ 4 ∧
        r - s = ((a : ℤ) ^ 2 - (b : ℤ) ^ 2) ^ 4 ∧ (a : ℝ) < (1 + Real.sqrt 2) * (b : ℝ) ∧
        b < a) ∨ (n = 2 ∧ r = ((a : ℤ) ^ 2 - (b : ℤ) ^ 2) ^ 4 ∧
          r - s = 32 * (a : ℤ) ^ 4 * (b : ℤ) ^ 4 ∧ (1 + Real.sqrt 2) * (b : ℝ) < (a : ℝ))) :=
  Iff.rfl

/-- Fujiwara's parameterization for `T_{n,θ}(ℚ) ≃+ ZMod 2 × ZMod 6`: there exist coprime positive
integers `u, v` with `2 v < u` such that `(n, 2rn, (r+s)n)` matches one of the four cleared-fraction
cases for `n ∈ {1, 2, 3, 6}`. -/
def IsFujiwaraSixTorsionParam (r s : ℤ) (n : ℕ) : Prop :=
  ∃ u v : ℕ, 0 < v ∧ 2 * v < u ∧ Nat.Coprime u v ∧
    ((n = 1 ∧ 2 * r = ((u : ℤ) - v) ^ 3 * (u + v) ∧ r + s = (u : ℤ) ^ 3 * (u - 2 * v)) ∨
     (n = 2 ∧ r = ((u : ℤ) - v) ^ 3 * (u + v) ∧ r + s = 2 * (u : ℤ) ^ 3 * (u - 2 * v)) ∨
     (n = 3 ∧ 6 * r = ((u : ℤ) - v) ^ 3 * (u + v) ∧ 3 * (r + s) = (u : ℤ) ^ 3 * (u - 2 * v)) ∨
     (n = 6 ∧ 3 * r = ((u : ℤ) - v) ^ 3 * (u + v) ∧ 3 * (r + s) = 2 * (u : ℤ) ^ 3 * (u - 2 * v)))

/-- Definitional unfolding of `IsFujiwaraSixTorsionParam`. -/
theorem isFujiwaraSixTorsionParam_def (r s : ℤ) (n : ℕ) :
    IsFujiwaraSixTorsionParam r s n ↔ ∃ u v : ℕ, 0 < v ∧ 2 * v < u ∧ Nat.Coprime u v ∧
      ((n = 1 ∧ 2 * r = ((u : ℤ) - v) ^ 3 * (u + v) ∧ r + s = (u : ℤ) ^ 3 * (u - 2 * v)) ∨
       (n = 2 ∧ r = ((u : ℤ) - v) ^ 3 * (u + v) ∧ r + s = 2 * (u : ℤ) ^ 3 * (u - 2 * v)) ∨
       (n = 3 ∧ 6 * r = ((u : ℤ) - v) ^ 3 * (u + v) ∧ 3 * (r + s) = (u : ℤ) ^ 3 * (u - 2 * v)) ∨
       (n = 6 ∧ 3 * r = ((u : ℤ) - v) ^ 3 * (u + v) ∧
          3 * (r + s) = 2 * (u : ℤ) ^ 3 * (u - 2 * v))) := Iff.rfl

/-- Characterization of `IsFujiwaraSixTorsionParam`. -/
@[simp, grind =]
theorem isFujiwaraSixTorsionParam_iff {r s : ℤ} {n : ℕ} :
    IsFujiwaraSixTorsionParam r s n ↔ ∃ u v : ℕ, 0 < v ∧ 2 * v < u ∧ Nat.Coprime u v ∧
      ((n = 1 ∧ 2 * r = ((u : ℤ) - v) ^ 3 * (u + v) ∧ r + s = (u : ℤ) ^ 3 * (u - 2 * v)) ∨
       (n = 2 ∧ r = ((u : ℤ) - v) ^ 3 * (u + v) ∧ r + s = 2 * (u : ℤ) ^ 3 * (u - 2 * v)) ∨
       (n = 3 ∧ 6 * r = ((u : ℤ) - v) ^ 3 * (u + v) ∧ 3 * (r + s) = (u : ℤ) ^ 3 * (u - 2 * v)) ∨
       (n = 6 ∧ 3 * r = ((u : ℤ) - v) ^ 3 * (u + v) ∧
          3 * (r + s) = 2 * (u : ℤ) ^ 3 * (u - 2 * v))) := Iff.rfl

/-- Fujiwara's parameterization for `T_{n,θ}(ℚ) ≃+ ZMod 2 × ZMod 4`: `IsFujiwaraEightTorsionParam`
fails and either `n = 1` with `2r` and `r - s` integer squares, or `n = 2` with `r` and
`2(r - s)` integer squares. -/
def IsFujiwaraFourTorsionParam (r s : ℤ) (n : ℕ) : Prop :=
  ¬ IsFujiwaraEightTorsionParam r s n ∧
    ((n = 1 ∧ IsSquare (2 * r) ∧ IsSquare (r - s)) ∨
     (n = 2 ∧ IsSquare r ∧ IsSquare (2 * (r - s))))

/-- Definitional unfolding of `IsFujiwaraFourTorsionParam`. -/
theorem isFujiwaraFourTorsionParam_def (r s : ℤ) (n : ℕ) :
    IsFujiwaraFourTorsionParam r s n ↔ ¬ IsFujiwaraEightTorsionParam r s n ∧
      ((n = 1 ∧ IsSquare (2 * r) ∧ IsSquare (r - s)) ∨
       (n = 2 ∧ IsSquare r ∧ IsSquare (2 * (r - s)))) := Iff.rfl

/-- Characterization of `IsFujiwaraFourTorsionParam`. -/
@[simp, grind =]
theorem isFujiwaraFourTorsionParam_iff {r s : ℤ} {n : ℕ} :
    IsFujiwaraFourTorsionParam r s n ↔ ¬ IsFujiwaraEightTorsionParam r s n ∧
      ((n = 1 ∧ IsSquare (2 * r) ∧ IsSquare (r - s)) ∨
       (n = 2 ∧ IsSquare r ∧ IsSquare (2 * (r - s)))) := Iff.rfl

end TorsionParamDefs

/-! ### Elementary arithmetic and Weierstrass curve helpers (in Lean with standard axioms) -/

section ArithmeticHelpers

private lemma real_lt_one_add_sqrt_two_mul_iff {a b : ℕ} (hba : b < a) :
    (a : ℝ) < (1 + Real.sqrt 2) * (b : ℝ) ↔
      (a : ℤ) ^ 2 - (b : ℤ) ^ 2 < 2 * (a : ℤ) * (b : ℤ) := by
  have hbaR : (b : ℝ) < a := Nat.cast_lt.mpr hba
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor
  · intro hlt
    have hsq := pow_lt_pow_left₀ (by linarith : (a : ℝ) - b < Real.sqrt 2 * b)
      (sub_nonneg.mpr hbaR.le) (by decide : 2 ≠ 0)
    rw [mul_pow, hsq2] at hsq; exact_mod_cast (by push_cast; linarith :
      ((a : ℤ) ^ 2 - (b : ℤ) ^ 2 : ℝ) < ((2 * (a : ℤ) * (b : ℤ) : ℤ) : ℝ))
  · intro hlt
    have hltR : ((a : ℤ) ^ 2 - (b : ℤ) ^ 2 : ℝ) < ((2 * (a : ℤ) * (b : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast hlt
    push_cast at hltR
    have hdiff : ((a : ℝ) - b - Real.sqrt 2 * b) * ((a : ℝ) - b + Real.sqrt 2 * b) < 0 := by
      rw [show ((a : ℝ) - b - Real.sqrt 2 * b) * ((a : ℝ) - b + Real.sqrt 2 * b) =
        ((a : ℝ) - b) ^ 2 - Real.sqrt 2 ^ 2 * (b : ℝ) ^ 2 by ring, hsq2]; linarith
    have hpos : 0 < (a : ℝ) - b + Real.sqrt 2 * b := by nlinarith [Real.sqrt_nonneg 2]
    linarith [(mul_neg_iff.mp hdiff).elim (fun ⟨_, h⟩ ↦ absurd h (not_lt.mpr hpos.le)) And.left]

private lemma one_add_sqrt_two_mul_lt_real_iff {a b : ℕ} (hb : 0 < b) :
    (1 + Real.sqrt 2) * (b : ℝ) < (a : ℝ) ↔
      2 * (a : ℤ) * (b : ℤ) < (a : ℤ) ^ 2 - (b : ℤ) ^ 2 := by
  have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor
  · intro hlt
    have hsq := pow_lt_pow_left₀ (by linarith : Real.sqrt 2 * b < (a : ℝ) - b)
      (mul_pos (Real.sqrt_pos.mpr (by norm_num)) hbR).le (by decide : 2 ≠ 0)
    rw [mul_pow, hsq2] at hsq; exact_mod_cast (by push_cast; linarith :
      ((2 * (a : ℤ) * (b : ℤ) : ℤ) : ℝ) < ((a : ℤ) ^ 2 - (b : ℤ) ^ 2 : ℝ))
  · intro hlt
    have ha_pos : 0 < a := Nat.pos_of_ne_zero fun h0 ↦ by
      subst h0; simp only [Nat.cast_zero, mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0),
        zero_sub] at hlt; linarith [pow_pos (Int.natCast_pos.mpr hb) 2]
    have habZ : (b : ℤ) < a := by nlinarith [Int.natCast_pos.mpr ha_pos, Int.natCast_pos.mpr hb]
    have hltR : ((2 * (a : ℤ) * (b : ℤ) : ℤ) : ℝ) < ((a : ℤ) ^ 2 - (b : ℤ) ^ 2 : ℝ) := by
      exact_mod_cast hlt
    push_cast at hltR
    have hdiff : 0 < ((a : ℝ) - b - Real.sqrt 2 * b) * ((a : ℝ) - b + Real.sqrt 2 * b) := by
      rw [show ((a : ℝ) - b - Real.sqrt 2 * b) * ((a : ℝ) - b + Real.sqrt 2 * b) =
        ((a : ℝ) - b) ^ 2 - Real.sqrt 2 ^ 2 * (b : ℝ) ^ 2 by ring, hsq2]; linarith
    have hbaR : (b : ℝ) < a := by exact_mod_cast habZ
    have hpos : 0 < (a : ℝ) - b + Real.sqrt 2 * b := by nlinarith [Real.sqrt_nonneg 2]
    linarith [(mul_pos_iff.mp hdiff).elim And.left (fun ⟨_, h⟩ ↦ absurd h (not_lt.mpr hpos.le))]

private lemma isSquare_and_isSquare_of_coprime_mul_eq_sq {a b c : ℕ} (hcop : Nat.Coprime a b)
    (hsq : a * b = c ^ 2) : IsSquare a ∧ IsSquare b := by
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [Nat.coprime_zero_left] at hcop; subst hcop; exact ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩
  rcases eq_or_ne b 0 with rfl | hb0
  · rw [Nat.coprime_zero_right] at hcop; subst hcop; exact ⟨⟨1, rfl⟩, ⟨0, rfl⟩⟩
  rw [Nat.isSquare_iff_even_factorization, Nat.isSquare_iff_even_factorization]
  have hfac : ∀ p : ℕ, p.Prime →
      a.factorization p + b.factorization p = 2 * c.factorization p := fun p _ ↦ by
    simpa [Nat.factorization_mul ha0 hb0, Nat.factorization_pow] using
      congrArg (fun x ↦ x.factorization p) hsq
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · by_cases hpb : p ∣ b
    · rw [Nat.factorization_eq_zero_of_not_dvd fun hpa ↦
        hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)]; exact ⟨0, rfl⟩
    · exact ⟨c.factorization p, by
        have h := hfac p hp; rw [Nat.factorization_eq_zero_of_not_dvd hpb, add_zero] at h; omega⟩
  · by_cases hpa : p ∣ a
    · rw [Nat.factorization_eq_zero_of_not_dvd fun hpb ↦
        hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)]; exact ⟨0, rfl⟩
    · exact ⟨c.factorization p, by
        have h := hfac p hp; rw [Nat.factorization_eq_zero_of_not_dvd hpa, zero_add] at h; omega⟩

private lemma isSquare_of_four_mul_isSquare {k : ℕ} (h : IsSquare (4 * k)) : IsSquare k := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨q, rfl⟩ := Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨2 * k, by rw [sq, ← hm]; ring⟩
  exact ⟨q, by linarith⟩

private lemma eq_one_or_two_of_sq_dvd_two_mul_squarefree {n t : ℕ} (hnsq : Squarefree n)
    (ht : t ^ 2 ∣ 2 * n) : t = 1 ∨ t = 2 := by
  rcases Nat.even_or_odd t with ⟨m, rfl⟩ | hodd
  · obtain ⟨k, hk⟩ := ht
    exact Or.inr (by have : m = 1 := Nat.isUnit_iff.mp (hnsq m ⟨2 * k, by linarith⟩); omega)
  · have hcop : Nat.Coprime (t ^ 2) 2 := ((Nat.coprime_two_left.mpr hodd).pow_right 2).symm
    exact Or.inl (Nat.isUnit_iff.mp (hnsq t (by rw [← sq]; exact hcop.dvd_of_dvd_mul_left ht)))

private lemma eq_one_or_two_of_squarefree_mul_isSquare {n g₀ : ℕ} (hnsq : Squarefree n)
    (hg₀ : g₀ = 1 ∨ g₀ = 2) (hsq : IsSquare (n * g₀)) : n = g₀ := by
  obtain ⟨k, hk⟩ := hsq
  rcases hg₀ with rfl | rfl
  · have hk1 : k = 1 := Nat.isUnit_iff.mp (hnsq k ⟨1, by linarith⟩); nlinarith
  · obtain ⟨m, hm⟩ := Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨n, by rw [sq]; linarith⟩
    have hm1 : m = 1 := Nat.isUnit_iff.mp (hnsq m ⟨2, by rw [hm] at hk; linarith⟩)
    rw [hm1] at hm; nlinarith

private lemma gcd_cube_sub_dvd_three {u v : ℕ} (h2v : 2 * v < u) (hcop : Nat.Coprime u v) :
    Nat.gcd (u ^ 3 * (u - 2 * v)) (v ^ 3 * (2 * u - v)) ∣ 3 := by
  set d := Nat.gcd (u ^ 3 * (u - 2 * v)) (v ^ 3 * (2 * u - v))
  have hsub2u : ((2 * u - v : ℕ) : ℤ) = 2 * (u : ℤ) - v := by
    rw [Int.ofNat_sub (by omega : v ≤ 2 * u), Nat.cast_mul, Nat.cast_ofNat]
  have hsubu2 : ((u - 2 * v : ℕ) : ℤ) = (u : ℤ) - 2 * v := by
    rw [Int.ofNat_sub h2v.le, Nat.cast_mul, Nat.cast_ofNat]
  have hd_u : Nat.Coprime d u := by
    set e := Nat.gcd d u; have he_u : e ∣ u := Nat.gcd_dvd_right d u
    have hsubZ : (e : ℤ) ∣ 2 * (u : ℤ) - v := by
      rw [← hsub2u]; exact_mod_cast ((hcop.coprime_dvd_left he_u).pow_right 3).dvd_of_dvd_mul_left
        ((Nat.gcd_dvd_left d u).trans (Nat.gcd_dvd_right _ _))
    have he_v : e ∣ v := by
      exact_mod_cast (show 2 * (u : ℤ) - (2 * (u : ℤ) - v) = v by ring) ▸
        dvd_sub (dvd_mul_of_dvd_right (by exact_mod_cast he_u : (e : ℤ) ∣ u) 2) hsubZ
    exact Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd he_u he_v)
  have hd_v : Nat.Coprime d v := by
    set e := Nat.gcd d v; have he_v : e ∣ v := Nat.gcd_dvd_right d v
    have hsubZ : (e : ℤ) ∣ (u : ℤ) - 2 * v := by
      rw [← hsubu2]; exact_mod_cast
        ((hcop.symm.coprime_dvd_left he_v).pow_right 3).dvd_of_dvd_mul_left
          ((Nat.gcd_dvd_left d v).trans (Nat.gcd_dvd_left _ _))
    have he_u : e ∣ u := by
      exact_mod_cast (show (u : ℤ) - 2 * v + 2 * v = u by ring) ▸
        dvd_add hsubZ (dvd_mul_of_dvd_right (by exact_mod_cast he_v : (e : ℤ) ∣ v) 2)
    exact Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd he_u he_v)
  have hd_u2v : (d : ℤ) ∣ (u : ℤ) - 2 * v := by
    rw [← hsubu2]; exact_mod_cast (hd_u.pow_right 3).dvd_of_dvd_mul_left (Nat.gcd_dvd_left _ _)
  have hd_2uv : (d : ℤ) ∣ 2 * (u : ℤ) - v := by
    rw [← hsub2u]; exact_mod_cast (hd_v.pow_right 3).dvd_of_dvd_mul_left (Nat.gcd_dvd_right _ _)
  have hd_3v : d ∣ 3 * v := by
    have hZ : (d : ℤ) ∣ ((3 * v : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat,
        show (3 : ℤ) * v = 2 * (u : ℤ) - v - 2 * ((u : ℤ) - 2 * v) by ring]
      exact dvd_sub hd_2uv (dvd_mul_of_dvd_right hd_u2v 2)
    exact_mod_cast hZ
  exact hd_v.dvd_of_dvd_mul_right hd_3v

private lemma not_both_even_of_isCoprime {r s : ℤ} (hcop : IsCoprime r s)
    (h2r : (2 : ℤ) ∣ r) (h2s : (2 : ℤ) ∣ s) : False := by
  obtain ⟨x, y, hxy⟩ := hcop
  have h21 : (2 : ℤ) ∣ 1 := (show (1 : ℤ) = x * r + y * s from hxy.symm) ▸
    dvd_add (dvd_mul_of_dvd_right h2r x) (dvd_mul_of_dvd_right h2s y)
  omega

private lemma int_gcd_sub_two_mul_dvd_two {r s : ℤ} (hcop : IsCoprime r s) :
    (Int.gcd (r - s) (2 * r) : ℕ) ∣ 2 := by
  obtain ⟨x, y, hxy⟩ := hcop
  have h2 : ((Int.gcd (r - s) (2 * r) : ℕ) : ℤ) ∣ 2 * r := Int.gcd_dvd_right _ _
  have h2s : ((Int.gcd (r - s) (2 * r) : ℕ) : ℤ) ∣ 2 * s :=
    (show 2 * r - 2 * (r - s) = 2 * s by ring) ▸
      dvd_sub h2 (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) 2)
  exact_mod_cast (show 2 * r * x + 2 * s * y = 2 by linear_combination 2 * hxy) ▸
    dvd_add (dvd_mul_of_dvd_left h2 x) (dvd_mul_of_dvd_left h2s y)

private lemma int_gcd_add_sub_dvd_two {r s : ℤ} (hcop : IsCoprime r s) :
    (Int.gcd (r + s) (r - s) : ℕ) ∣ 2 := by
  obtain ⟨x, y, hxy⟩ := hcop
  have h1 : ((Int.gcd (r + s) (r - s) : ℕ) : ℤ) ∣ r + s := Int.gcd_dvd_left _ _
  have h2 : ((Int.gcd (r + s) (r - s) : ℕ) : ℤ) ∣ r - s := Int.gcd_dvd_right _ _
  exact_mod_cast (show 2 * r * x + 2 * s * y = 2 by linear_combination 2 * hxy) ▸ dvd_add
    (dvd_mul_of_dvd_left ((show r + s + (r - s) = 2 * r by ring) ▸ dvd_add h1 h2) x)
    (dvd_mul_of_dvd_left ((show r + s - (r - s) = 2 * s by ring) ▸ dvd_sub h1 h2) y)

private lemma exists_nat_of_pythagoreanTriple_nat {x y z : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hcop : Nat.Coprime x y) (heq : x ^ 2 + y ^ 2 = z ^ 2) (hodd : x % 2 = 1) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ b < a ∧ Nat.Coprime a b ∧ ¬ (a ≡ b [MOD 2]) ∧
      (x : ℤ) = (a : ℤ) ^ 2 - (b : ℤ) ^ 2 ∧ (y : ℤ) = 2 * (a : ℤ) * (b : ℤ) := by
  have hpt : PythagoreanTriple (x : ℤ) (y : ℤ) (z : ℤ) := by
    change (x : ℤ) * x + y * y = z * z
    exact_mod_cast (by linear_combination heq : x * x + y * y = z * z)
  have hzpos : (0 : ℤ) < z := Int.natCast_pos.mpr <|
    Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at heq; nlinarith
  obtain ⟨m, n, hx_eq, hy_eq, _, hmn_cop, hmn_par, hm0⟩ :=
    PythagoreanTriple.coprime_classification' hpt (by simpa [Int.gcd] using hcop)
      (by exact_mod_cast hodd) hzpos
  have hyZ : (0 : ℤ) < y := Int.natCast_pos.mpr hy
  have hn_pos : 0 < n := by
    rw [hy_eq] at hyZ; by_contra hn0; push Not at hn0
    have : 2 * m * n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) hm0) hn0
    omega
  have hm_pos : 0 < m := by
    rw [hy_eq] at hyZ; rcases eq_or_lt_of_le hm0 with rfl | h <;> [simp at hyZ; exact h]
  have ha_eq : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hm_pos.le
  have hb_eq : (n.natAbs : ℤ) = n := Int.natAbs_of_nonneg hn_pos.le
  have hab_lt : n.natAbs < m.natAbs := by
    have hxZ : (0 : ℤ) < x := Int.natCast_pos.mpr hx
    rw [hx_eq] at hxZ; exact_mod_cast (by nlinarith : (n.natAbs : ℤ) < m.natAbs)
  have hmod : ¬ (m.natAbs ≡ n.natAbs [MOD 2]) := fun hmod ↦ by
    have hpar_eq : m % 2 = n % 2 := by
      rw [← ha_eq, ← hb_eq]; exact_mod_cast hmod
    rcases hmn_par with ⟨hm2, hn2⟩ | ⟨hm2, hn2⟩ <;> omega
  refine ⟨m.natAbs, n.natAbs, Int.natAbs_pos.mpr hm_pos.ne', Int.natAbs_pos.mpr hn_pos.ne',
    hab_lt, hmn_cop, hmod, ?_, ?_⟩ <;> rw [ha_eq, hb_eq] <;> assumption

end ArithmeticHelpers

/-! ### Integral Weierstrass model and split-cubic bridge (in Lean with standard axioms) -/

section CurveHelpers

private def thetaCongruentCurveZ (r s : ℤ) (n : ℕ) : WeierstrassCurve ℤ :=
  ⟨0, 2 * s * (n : ℤ), 0, -(r ^ 2 - s ^ 2) * (n : ℤ) ^ 2, 0⟩

private instance instIsCharNeTwoNFThetaCongruentCurveZ (r s : ℤ) (n : ℕ) :
    (thetaCongruentCurveZ r s n).IsCharNeTwoNF := ⟨rfl, rfl⟩

private lemma baseChange_thetaCongruentCurveZ (r s : ℤ) (n : ℕ) :
    (thetaCongruentCurveZ r s n).baseChange ℚ = thetaCongruentCurve r s n := by
  rw [thetaCongruentCurve_def]
  ext <;> simp [thetaCongruentCurveZ, WeierstrassCurve.baseChange, WeierstrassCurve.map]

private lemma isInteger_of_torsion_thetaCongruentCurve {r s : ℤ} {n : ℕ} {x y : ℚ}
    (hns : (thetaCongruentCurve r s n).toAffine.Nonsingular x y)
    (htor : IsOfFinAddOrder (Point.some x y hns)) :
    ∃ x₀ y₀ : ℤ, (x₀ : ℚ) = x ∧ (y₀ : ℚ) = y := by
  have hbc := baseChange_thetaCongruentCurveZ r s n
  let e := AddEquiv.cast (M := fun V : WeierstrassCurve ℚ ↦ V.toAffine.Point) hbc.symm
  have hnsZ : ((thetaCongruentCurveZ r s n).baseChange ℚ).toAffine.Nonsingular x y :=
    hbc.symm ▸ hns
  have heq : e (Point.some x y hns) = Point.some x y hnsZ := by
    refine Point.eq_of_coords (fun h0 ↦ Point.some_ne_zero hns
        (e.injective (h0.trans (map_zero e).symm))) (Point.some_ne_zero hnsZ) ?_ ?_ <;>
      simp [e, AddEquiv.cast_apply, Point.xCoord_cast hbc.symm, Point.yCoord_cast hbc.symm]
  obtain ⟨⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩⟩ :=
    isInteger_of_torsion hnsZ (heq ▸ e.toAddMonoidHom.isOfFinAddOrder htor)
  exact ⟨x₀, y₀, by simpa using hx₀, by simpa using hy₀⟩

private noncomputable def ratSplitAddEquiv (r s : ℤ) (n : ℕ) :
    (thetaCongruentCurve r s n).toAffine.Point ≃+
      (splitCubic (-((r : ℚ) + (s : ℚ)) * (n : ℚ)) 0
        (((r : ℚ) - (s : ℚ)) * (n : ℚ))).toAffine.Point :=
  AddEquiv.cast (M := fun V : WeierstrassCurve ℚ ↦ V.toAffine.Point)
    (thetaCongruentCurve_eq_splitCubicCurve r s n)

private lemma rat_roots_lt {r s : ℤ} {n : ℕ} (hrs : IsRationalCosinePair r s) (hn : 0 < n) :
    (-((r : ℚ) + (s : ℚ)) * (n : ℚ) < 0) ∧ ((0 : ℚ) < ((r : ℚ) - (s : ℚ)) * (n : ℚ)) := by
  have hnQ : (0 : ℚ) < n := Nat.cast_pos.mpr hn
  exact ⟨by nlinarith [(by exact_mod_cast hrs.r_add_s_pos : (0 : ℚ) < (r : ℚ) + s)],
    by nlinarith [(by exact_mod_cast hrs.r_sub_s_pos : (0 : ℚ) < (r : ℚ) - s)]⟩

private lemma two_nsmul_eq_rootPoint₃_of_addOrderOf_eq_four {r s : ℤ} {n : ℕ}
    (hrs : IsRationalCosinePair r s) (hn0 : 0 < n)
    {Q₁ : (splitCubic (-((r : ℚ) + s) * n) 0 (((r : ℚ) - s) * n)).toAffine.Point}
    (hQ₁ : addOrderOf Q₁ = 4) :
    2 • Q₁ = rootPoint₃ ((rat_roots_lt hrs hn0).1.trans (rat_roots_lt hrs hn0).2).ne
      (rat_roots_lt hrs hn0).2.ne := by
  obtain ⟨h12, h23⟩ := rat_roots_lt hrs hn0; have h13 := h12.trans h23
  have h2Q₁_ord : addOrderOf (2 • Q₁) = 2 := by
    rw [(addOrderOf_pos_iff.mp (hQ₁ ▸ by decide)).addOrderOf_nsmul, hQ₁]; decide
  have h2Q₁_ne : 2 • Q₁ ≠ 0 := fun h0 ↦ by rw [h0, addOrderOf_zero] at h2Q₁_ord; omega
  have h4Q₁ : 2 • (2 • Q₁) = 0 := by
    have h := addOrderOf_nsmul_eq_zero (2 • Q₁); rwa [h2Q₁_ord] at h
  rcases (two_nsmul_eq_zero_splitCubicCurve_iff two_ne_zero h12.ne h13.ne h23.ne
      (2 • Q₁)).mp h4Q₁ with h0 | h0 | h0 | h0 <;> first | exact absurd h0 h2Q₁_ne |
    exact absurd h0 (two_nsmul_ne_rootPoint₁ h12 h23 Q₁) |
    exact absurd h0 (two_nsmul_ne_rootPoint₂ h12 h23 Q₁) | exact h0

private lemma torsion_split_coords_int {r s : ℤ} {n : ℕ}
    {P₁ : (splitCubic (-((r : ℚ) + s) * n) 0 (((r : ℚ) - s) * n)).toAffine.Point}
    (hP₁_ne : P₁ ≠ 0) (hP₁_tors : IsOfFinAddOrder P₁) :
    ∃ (x y : ℚ) (hns : (splitCubic (-((r : ℚ) + s) * n) 0
        (((r : ℚ) - s) * n)).toAffine.Nonsingular x y) (X Y : ℤ),
      P₁ = Point.some x y hns ∧ (X : ℚ) = x ∧ (Y : ℚ) = y := by
  obtain ⟨x, y, hns, hP₁_eq⟩ := Point.exists_eq_some_of_ne_zero hP₁_ne
  have hnsE : (thetaCongruentCurve r s n).toAffine.Nonsingular x y :=
    (thetaCongruentCurve_eq_splitCubicCurve r s n) ▸ hns
  have heq : ratSplitAddEquiv r s n (Point.some x y hnsE) = P₁ := by
    rw [hP₁_eq]
    refine Point.eq_of_coords (fun h0 ↦ Point.some_ne_zero hnsE ((ratSplitAddEquiv r s n).injective
        (h0.trans (map_zero _).symm))) (Point.some_ne_zero hns) ?_ ?_ <;>
      simp [ratSplitAddEquiv, AddEquiv.cast_apply,
        Point.xCoord_cast (thetaCongruentCurve_eq_splitCubicCurve r s n),
        Point.yCoord_cast (thetaCongruentCurve_eq_splitCubicCurve r s n)]
  have htorE : IsOfFinAddOrder (Point.some x y hnsE) :=
    ((ratSplitAddEquiv r s n).symm_apply_eq.mpr heq.symm) ▸
      (ratSplitAddEquiv r s n).symm.toAddMonoidHom.isOfFinAddOrder hP₁_tors
  obtain ⟨X, Y, hX, hY⟩ := isInteger_of_torsion_thetaCongruentCurve hnsE htorE
  exact ⟨x, y, hns, X, Y, hP₁_eq, hX, hY⟩

/-- For any rational-cosine pair `(r, s)` and `0 < n`, the rational torsion subgroup
`AddCommGroup.torsion (thetaCongruentCurve r s n).toAffine.Point` is never cyclic. -/
theorem not_isAddCyclic_torsion_thetaCongruentCurve {r s : ℤ} {n : ℕ}
    (hrs : IsRationalCosinePair r s) (hn0 : 0 < n) :
    ¬ IsAddCyclic (AddCommGroup.torsion (thetaCongruentCurve r s n).toAffine.Point) := by
  intro hcyc
  obtain ⟨h12, h23⟩ := rat_roots_lt hrs hn0
  let eSplit := ratSplitAddEquiv r s n
  let e2 : ZMod 2 × ZMod 2 ≃+
      AddSubgroup.torsionBy (splitCubic (-((r : ℚ) + (s : ℚ)) * (n : ℚ)) 0
        (((r : ℚ) - (s : ℚ)) * (n : ℚ))).toAffine.Point 2 :=
    (twoTorsionSplitCubicCurveAddEquiv two_ne_zero h12.ne (h12.trans h23).ne h23.ne).symm
  let f : ZMod 2 × ZMod 2 →+ AddCommGroup.torsion (thetaCongruentCurve r s n).toAffine.Point :=
    { toFun := fun ab ↦ ⟨eSplit.symm (e2 ab).1,
        isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, zero_lt_two, by
          rw [← map_nsmul, (ofNat_zsmul _ 2).symm.trans (e2 ab).2, map_zero]⟩⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y ↦ Subtype.ext (by simp) }
  exact TauCeti.AlgebraicGeometry.AbelianVariety.not_isAddLCyclic_two_zmod_two_prod
    ((TauCeti.AlgebraicGeometry.AbelianVariety.IsAddCyclic.isAddLCyclic hcyc 2).of_injective f
      fun x y hxy ↦ e2.injective (Subtype.ext (eSplit.symm.injective (congrArg Subtype.val hxy))))

end CurveHelpers

/-! ### Element-order characterizations on `thetaCongruentCurve` (in Lean with standard axioms) -/

section OrderFourCharacterization

private lemma four_torsion_root_decomp {r s : ℤ} {n : ℕ} (hrs : IsRationalCosinePair r s)
    (hn0 : 0 < n) {X : ℤ} (hsq_Z : (X - (r - s) * n) ^ 2 = 2 * r * (r - s) * (n : ℤ) ^ 2) :
    ∃ g₀ u v c : ℕ, 0 < u ∧ 0 < v ∧ g₀ ∣ 2 ∧
      (r - s).natAbs = g₀ * (u * u) ∧ (2 * r).natAbs = g₀ * (v * v) ∧
      (c : ℤ) = (n : ℤ) * g₀ * u * v ∧ (X - (r - s) * n) ^ 2 = (c : ℤ) ^ 2 := by
  let U := ((r - s) * (n : ℤ)).toNat; let V := (2 * r * (n : ℤ)).toNat
  have hU_Z : (U : ℤ) = (r - s) * n :=
    Int.toNat_of_nonneg (mul_nonneg hrs.r_sub_s_pos.le (Int.natCast_nonneg n))
  have hV_Z : (V : ℤ) = 2 * r * n :=
    Int.toNat_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hrs.r_pos.le) (Int.natCast_nonneg n))
  let c := (X - (r - s) * n).natAbs
  have hc_sq : U * V = c ^ 2 := by exact_mod_cast (show (U : ℤ) * V = (c : ℤ) ^ 2 from by
    dsimp [c]; rw [sq, Int.natAbs_mul_self', hU_Z, hV_Z]; linear_combination -hsq_Z)
  let g := Nat.gcd U V
  have hg_pos : 0 < g :=
    Nat.gcd_pos_of_pos_left V (Int.lt_toNat.mpr (mul_pos hrs.r_sub_s_pos (Int.natCast_pos.mpr hn0)))
  have hUV : U * V = g ^ 2 * ((U / g) * (V / g)) := by
    calc U * V = (g * (U / g)) * (g * (V / g)) := by
          rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left U V),
            Nat.mul_div_cancel' (Nat.gcd_dvd_right U V)]
      _ = g ^ 2 * ((U / g) * (V / g)) := by ring
  obtain ⟨k, hc_fac⟩ :=
    (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp ⟨(U / g) * (V / g), hc_sq.symm.trans hUV⟩
  have h_mul_sq : (U / g) * (V / g) = k ^ 2 :=
    mul_left_cancel₀ (pow_pos hg_pos 2).ne' (by rw [← hUV, hc_sq, hc_fac]; ring)
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ :=
    isSquare_and_isSquare_of_coprime_mul_eq_sq (Nat.coprime_div_gcd_div_gcd hg_pos) h_mul_sq
  have hU_nat : U = (r - s).natAbs * n := Int.natCast_inj.mp <| by
    rw [Nat.cast_mul, hU_Z, Int.natAbs_of_nonneg hrs.r_sub_s_pos.le]
  have hV_nat : V = (2 * r).natAbs * n := Int.natCast_inj.mp <| by
    rw [Nat.cast_mul, hV_Z, Int.natAbs_of_nonneg (mul_nonneg (by norm_num) hrs.r_pos.le)]
  let g₀ := Nat.gcd (r - s).natAbs (2 * r).natAbs
  have hg_eq : g = g₀ * n := by dsimp [g, g₀]; rw [hU_nat, hV_nat, Nat.gcd_mul_right]
  have hrs_eq : (r - s).natAbs = g₀ * (u * u) := mul_right_cancel₀ hn0.ne' <| by
    rw [← hU_nat, show U = g * (u * u) from by
      rw [← hu, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)], hg_eq]; ring
  have h2r_eq : (2 * r).natAbs = g₀ * (v * v) := mul_right_cancel₀ hn0.ne' <| by
    rw [← hV_nat, show V = g * (v * v) from by
      rw [← hv, Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)], hg_eq]; ring
  have hk_eq : k = u * v :=
    (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp (by rw [← h_mul_sq, hu, hv]; ring)
  refine ⟨g₀, u, v, c, Nat.pos_of_ne_zero fun h0 ↦ hrs.r_sub_s_pos.ne' <| by
      rw [← Int.natAbs_of_nonneg hrs.r_sub_s_pos.le, hrs_eq, h0]; simp,
    Nat.pos_of_ne_zero fun h0 ↦ hrs.r_pos.ne' <| by
      have hZ : 2 * r = 0 := by
        rw [← Int.natAbs_of_nonneg (mul_nonneg (by norm_num) hrs.r_pos.le), h2r_eq, h0]; simp
      linarith,
    int_gcd_sub_two_mul_dvd_two (isRationalCosinePair_iff.mp hrs).2.2,
    hrs_eq, h2r_eq, by exact_mod_cast (by rw [hc_fac, hg_eq, hk_eq]; ring : c = n * g₀ * u * v),
    by dsimp [c]; rw [sq, sq, Int.natAbs_mul_self']⟩

private lemma four_torsion_isSquare_mul {r s : ℤ} {n g₀ u v c : ℕ} {X Y : ℤ}
    (hrs : IsRationalCosinePair r s) (hY : Y ≠ 0)
    (heq_Z : Y ^ 2 = X * (X + (r + s) * n) * (X - (r - s) * n))
    (hrs_eq : (r - s).natAbs = g₀ * (u * u)) (h2r_eq : (2 * r).natAbs = g₀ * (v * v))
    (hc_eq : (c : ℤ) = (n : ℤ) * g₀ * u * v) (hX_sq : (X - (r - s) * n) ^ 2 = (c : ℤ) ^ 2) :
    IsSquare (n * g₀) := by
  have hU_Z' : (r - s) * n = (n : ℤ) * g₀ * (u : ℤ) ^ 2 := by
    rw [← Int.natAbs_of_nonneg hrs.r_sub_s_pos.le,
      show ((r - s).natAbs : ℤ) = (g₀ : ℤ) * (u : ℤ) ^ 2 from by
        exact_mod_cast (by simpa [sq] using hrs_eq)]; ring
  have hV_Z' : 2 * r * n = (n : ℤ) * g₀ * (v : ℤ) ^ 2 := by
    rw [← Int.natAbs_of_nonneg (mul_nonneg (by norm_num) hrs.r_pos.le),
      show ((2 * r).natAbs : ℤ) = (g₀ : ℤ) * (v : ℤ) ^ 2 from by
        exact_mod_cast (by simpa [sq] using h2r_eq)]; ring
  obtain ⟨ε, hε, hX_eps⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ X - (r - s) * n = ε * (c : ℤ) :=
    (sq_eq_sq_iff_eq_or_eq_neg.mp hX_sq).elim (fun h ↦ ⟨1, Or.inl rfl, by simpa using h⟩)
      (fun h ↦ ⟨-1, Or.inr rfl, by simpa using h⟩)
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hX_e : X = (n : ℤ) * g₀ * u * (u + ε * v) := by linear_combination hX_eps + ε * hc_eq + hU_Z'
  have hXp_e : X + (r + s) * n = (n : ℤ) * g₀ * (ε * v) * (u + ε * v) := by
    linear_combination hX_eps + ε * hc_eq + hV_Z' - ((n : ℤ) * g₀ * (v : ℤ) ^ 2) * hε2
  have hY_fac : Y ^ 2 = ((n : ℤ) * g₀ * u * v * (u + ε * v)) ^ 2 * ((n : ℤ) * g₀) := by
    rw [heq_Z, hXp_e, hX_eps, hX_e, hc_eq]
    calc _ = ((n : ℤ) * g₀ * u * v * (u + ε * v)) ^ 2 * ((n : ℤ) * g₀) * ε ^ 2 := by ring
      _ = _ := by rw [hε2, mul_one]
  have hden : ((n : ℚ) * g₀ * u * v * (u + ε * v)) ≠ 0 := fun h0 ↦ hY <| by
    have hZ0 : (n : ℤ) * g₀ * u * v * (u + ε * v) = 0 := by exact_mod_cast h0
    rw [hZ0, zero_pow (by decide), zero_mul] at hY_fac; exact sq_eq_zero_iff.mp hY_fac
  rw [← Int.isSquare_natCast_iff, ← Rat.isSquare_intCast_iff]
  refine ⟨(Y : ℚ) / ((n : ℚ) * g₀ * u * v * (u + ε * v)), ?_⟩
  have hYQ : ((Y ^ 2 : ℤ) : ℚ) =
      (((n : ℤ) * g₀ * u * v * (u + ε * v)) ^ 2 * ((n : ℤ) * g₀) : ℤ) := by exact_mod_cast hY_fac
  push_cast at hYQ ⊢; rw [← sq, div_pow, eq_div_iff (pow_ne_zero 2 hden)]; linear_combination -hYQ

private lemma four_torsion_forward {r s : ℤ} {n : ℕ} (hrs : IsRationalCosinePair r s)
    (hn0 : 0 < n) (hnsq : Squarefree n)
    {P : (thetaCongruentCurve r s n).toAffine.Point} (hP : addOrderOf P = 4) :
    (n = 1 ∧ IsSquare (2 * r) ∧ IsSquare (r - s)) ∨
      (n = 2 ∧ IsSquare r ∧ IsSquare (2 * (r - s))) := by
  let P₁ := ratSplitAddEquiv r s n P
  have hP₁ : addOrderOf P₁ = 4 := ((ratSplitAddEquiv r s n).addOrderOf_eq P).trans hP
  have hP₁_ne : P₁ ≠ 0 := fun h0 ↦ by rw [h0, addOrderOf_zero] at hP₁; omega
  obtain ⟨x, y, hns, X, Y, hP₁_eq, hX, hY⟩ :=
    torsion_split_coords_int hP₁_ne (addOrderOf_pos_iff.mp (hP₁ ▸ by decide))
  obtain ⟨x', y', hns', hP₁_eq', hx'_sq, hy'_eq⟩ :=
    (two_nsmul_eq_rootPoint₃_iff two_ne_zero (rat_roots_lt hrs hn0).1.ne
      ((rat_roots_lt hrs hn0).1.trans (rat_roots_lt hrs hn0).2).ne
      (rat_roots_lt hrs hn0).2.ne P₁).mp
      (two_nsmul_eq_rootPoint₃_of_addOrderOf_eq_four hrs hn0 hP₁)
  rw [hP₁_eq, Point.some.injEq] at hP₁_eq'; obtain ⟨rfl, rfl⟩ := hP₁_eq'
  have hy_ne : y ≠ 0 := fun hy0 ↦ by
    have h2 : 2 • P₁ = 0 := by
      rw [hP₁_eq, two_nsmul, Point.add_self_of_Y_eq]
      simp [Affine.negY, a₁_of_isCharNeTwoNF, a₃_of_isCharNeTwoNF, hy0]
    have := Nat.le_of_dvd zero_lt_two (addOrderOf_dvd_of_nsmul_eq_zero h2); omega
  have hY_ne : Y ≠ 0 := fun h0 ↦ hy_ne (by rw [← hY, h0, Int.cast_zero])
  have hsq_Z : (X - (r - s) * n) ^ 2 = 2 * r * (r - s) * (n : ℤ) ^ 2 := by
    exact_mod_cast (by rw [hX]; linear_combination hx'_sq :
      ((X : ℚ) - ((r : ℚ) - s) * n) ^ 2 = 2 * (r : ℚ) * ((r : ℚ) - s) * (n : ℚ) ^ 2)
  have heq_Z : Y ^ 2 = X * (X + (r + s) * n) * (X - (r - s) * n) := by
    exact_mod_cast (by rw [hX, hY]; linear_combination hy'_eq : (Y : ℚ) ^ 2 =
      (X : ℚ) * ((X : ℚ) + ((r : ℚ) + s) * n) * ((X : ℚ) - ((r : ℚ) - s) * n))
  obtain ⟨g₀, u, v, c, _, _, hg₀_dvd_2, hrs_eq, h2r_eq, hc_eq, hX_sq⟩ :=
    four_torsion_root_decomp hrs hn0 hsq_Z
  have hsq_ng₀ := four_torsion_isSquare_mul hrs hY_ne heq_Z hrs_eq h2r_eq hc_eq hX_sq
  have h1_2r : ((2 * r).natAbs : ℤ) = 2 * r :=
    Int.natAbs_of_nonneg (mul_nonneg (by norm_num) hrs.r_pos.le)
  have h1_rs : ((r - s).natAbs : ℤ) = r - s := Int.natAbs_of_nonneg hrs.r_sub_s_pos.le
  rcases (Nat.dvd_prime Nat.prime_two).mp hg₀_dvd_2 with rfl | rfl
  · refine Or.inl ⟨eq_one_or_two_of_squarefree_mul_isSquare hnsq (Or.inl rfl) hsq_ng₀,
      ⟨v, by rw [one_mul] at h2r_eq; rw [← h1_2r]; exact_mod_cast h2r_eq⟩,
      ⟨u, by rw [one_mul] at hrs_eq; rw [← h1_rs]; exact_mod_cast hrs_eq⟩⟩
  · have hZ1 : 2 * r = 2 * ((v : ℤ) * v) := by rw [← h1_2r]; exact_mod_cast h2r_eq
    have hZ2 : r - s = 2 * ((u : ℤ) * u) := by rw [← h1_rs]; exact_mod_cast hrs_eq
    exact Or.inr ⟨eq_one_or_two_of_squarefree_mul_isSquare hnsq (Or.inr rfl) hsq_ng₀,
      ⟨v, by linarith⟩, ⟨2 * u, by linarith⟩⟩

private lemma four_torsion_backward {r s : ℤ} {n : ℕ} (hrs : IsRationalCosinePair r s)
    (h4 : (n = 1 ∧ IsSquare (2 * r) ∧ IsSquare (r - s)) ∨
      (n = 2 ∧ IsSquare r ∧ IsSquare (2 * (r - s)))) :
    ∃ P : (thetaCongruentCurve r s n).toAffine.Point, addOrderOf P = 4 := by
  have haux : ∀ (hn0 : 0 < n) (u v : ℚ)
      (hu : u ^ 2 = ((r : ℚ) - s) * n - (-((r : ℚ) + s) * n))
      (hv : v ^ 2 = ((r : ℚ) - s) * n - 0),
      ∃ P : (thetaCongruentCurve r s n).toAffine.Point, addOrderOf P = 4 := by
    intro hn0 u v hu hv
    obtain ⟨h12, h23⟩ := rat_roots_lt hrs hn0; have h13 := h12.trans h23
    let Q₁ := halveRootPoint₃Add (two_ne_zero (α := ℚ)) h12.ne h13.ne h23.ne hu hv
    have h2Q₁ : 2 • Q₁ = rootPoint₃ h13.ne h23.ne :=
      (two_nsmul_eq_rootPoint₃_iff_of_sq two_ne_zero h12.ne h13.ne h23.ne hu hv Q₁).mpr (Or.inl rfl)
    have h4Q₁ : 4 • Q₁ = 0 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, mul_nsmul', h2Q₁]; exact two_nsmul_rootPoint₃ h13.ne h23.ne
    have hordQ₁ : addOrderOf Q₁ = 4 :=
      addOrderOf_eq_of_nsmul_and_div_prime_nsmul h4Q₁ fun p hp hdvd ↦ by
        have hp_eq : p = 2 := ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow
          (by rw [show (4 : ℕ) = 2 ^ 2 by decide] at hdvd; exact hdvd))).resolve_left hp.ne_one
        subst hp_eq; change 2 • Q₁ ≠ 0; rw [h2Q₁]; exact rootPoint₃_ne_zero h13.ne h23.ne
    exact ⟨(ratSplitAddEquiv r s n).symm Q₁,
      ((ratSplitAddEquiv r s n).symm.addOrderOf_eq Q₁).trans hordQ₁⟩
  rcases h4 with ⟨rfl, ⟨a, ha⟩, ⟨b, hb⟩⟩ | ⟨rfl, ⟨a, ha⟩, ⟨b, hb⟩⟩
  · refine haux (by decide) a b
      (by have : (a : ℚ) ^ 2 = 2 * r := by exact_mod_cast (by rw [sq, ← ha] : (a : ℤ) ^ 2 = 2 * r)
          rw [Nat.cast_one, mul_one, mul_one]; linear_combination this)
      (by have : (b : ℚ) ^ 2 = r - s := by exact_mod_cast (by rw [sq, ← hb] : (b : ℤ) ^ 2 = r - s)
          rw [Nat.cast_one, mul_one, sub_zero]; exact this)
  · refine haux (by decide) (2 * a) b
      (by have : (a : ℚ) ^ 2 = r := by exact_mod_cast (by rw [sq, ← ha] : (a : ℤ) ^ 2 = r)
          rw [Nat.cast_ofNat]; linear_combination 4 * this)
      (by have : (b : ℚ) ^ 2 = 2 * (r - s) := by
            exact_mod_cast (by rw [sq, ← hb] : (b : ℤ) ^ 2 = 2 * (r - s))
          rw [Nat.cast_ofNat, sub_zero]; linear_combination this)

/-- Characterization (in Lean with standard axioms) of points of additive order `4` on
`thetaCongruentCurve r s n` for squarefree `n > 0`. -/
theorem exists_addOrderOf_eq_four_thetaCongruentCurve_iff {r s : ℤ} {n : ℕ}
    (hrs : IsRationalCosinePair r s) (hn0 : 0 < n) (hnsq : Squarefree n) :
    (∃ P : (thetaCongruentCurve r s n).toAffine.Point, addOrderOf P = 4) ↔
      ((n = 1 ∧ IsSquare (2 * r) ∧ IsSquare (r - s)) ∨
        (n = 2 ∧ IsSquare r ∧ IsSquare (2 * (r - s)))) :=
  ⟨fun ⟨_, hP⟩ ↦ four_torsion_forward hrs hn0 hnsq hP, four_torsion_backward hrs⟩

end OrderFourCharacterization

section OrderEightCharacterization

private lemma eight_torsion_pos_branch {u v : ℕ} (hu_pos : 0 < u) (hv_pos : 0 < v)
    (hcop : Nat.Coprime u v) (hsq_prod : IsSquare (u * v)) (hsq_x : IsSquare (u * (u + v))) :
    ∃ a₀ b₀ d : ℕ, 0 < a₀ ∧ 0 < b₀ ∧ Nat.Coprime a₀ b₀ ∧ u = a₀ ^ 2 ∧ v = b₀ ^ 2 ∧
      a₀ ^ 2 + b₀ ^ 2 = d ^ 2 := by
  obtain ⟨c₁, hc₁⟩ := hsq_prod
  obtain ⟨⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩⟩ :=
    isSquare_and_isSquare_of_coprime_mul_eq_sq hcop (by rw [hc₁, sq])
  have hcop_ab0 : Nat.Coprime a₀ b₀ := by
    rw [ha₀, hb₀, ← sq, ← sq] at hcop
    exact (Nat.coprime_pow_left_iff (by decide) _ _).mp
      ((Nat.coprime_pow_right_iff (by decide) _ _).mp hcop)
  obtain ⟨c₂, hc₂⟩ := hsq_x
  obtain ⟨_, ⟨d, hd⟩⟩ := isSquare_and_isSquare_of_coprime_mul_eq_sq
    (Nat.coprime_self_add_right.mpr hcop) (by rw [hc₂, sq])
  exact ⟨a₀, b₀, d, Nat.pos_of_ne_zero fun h0 ↦ hu_pos.ne' (by simp [ha₀, h0]),
    Nat.pos_of_ne_zero fun h0 ↦ hv_pos.ne' (by simp [hb₀, h0]), hcop_ab0,
    by simpa [sq] using ha₀, by simpa [sq] using hb₀, by simp only [sq]; linarith⟩

private lemma eight_torsion_halve_sign {r s : ℤ} {n : ℕ} (hrs : IsRationalCosinePair r s)
    (hn0 : 0 < n) {u v : ℕ} (hu_pos : 0 < u) (hv_pos : 0 < v)
    (hu_eq : (u : ℚ) ^ 2 = ((r : ℚ) - s) * n - (-((r : ℚ) + s) * n))
    (hv_eq : (v : ℚ) ^ 2 = ((r : ℚ) - s) * n - 0)
    {P₁ Q₁ : (splitCubic (-((r : ℚ) + s) * n) 0 (((r : ℚ) - s) * n)).toAffine.Point}
    (h2P₁ : 2 • P₁ = Q₁) (h2Q₁ : 2 • Q₁ = rootPoint₃
      ((rat_roots_lt hrs hn0).1.trans (rat_roots_lt hrs hn0).2).ne
      (rat_roots_lt hrs hn0).2.ne) (hQ₁_ord : addOrderOf Q₁ = 4) :
    IsSquare ((v : ℤ) * u) ∧ IsSquare ((v : ℤ) * (v + u)) := by
  obtain ⟨h12, h23⟩ := rat_roots_lt hrs hn0; have h13 := h12.trans h23
  have hQ₁_ne : Q₁ ≠ 0 := fun h0 ↦ by rw [h0, addOrderOf_zero] at hQ₁_ord; omega
  obtain ⟨x₀, y₀, hns₀, _, _, hQ₁_eq, _, _⟩ :=
    torsion_split_coords_int hQ₁_ne (addOrderOf_pos_iff.mp (hQ₁_ord ▸ by decide))
  have hsq3 := (exists_two_nsmul_eq_some_splitCubicCurve_iff two_ne_zero h12.ne h13.ne h23.ne
    hns₀).mp ⟨P₁, h2P₁.trans hQ₁_eq⟩
  have hQ_halve := (two_nsmul_eq_rootPoint₃_iff_of_sq two_ne_zero h12.ne h13.ne h23.ne
    hu_eq hv_eq Q₁).mp h2Q₁
  have hx_add_or_sub : x₀ = ((r : ℚ) - s) * n + u * v ∨ x₀ = ((r : ℚ) - s) * n - u * v := by
    have hx0_eq : Q₁.xCoord = x₀ := by rw [hQ₁_eq, Point.xCoord_some]
    rcases hQ_halve with h | h | h | h
    · exact Or.inl (by rw [← hx0_eq, h,
        xCoord_halveRootPoint₃Add two_ne_zero h12.ne h13.ne h23.ne hu_eq hv_eq])
    · exact Or.inl (by rw [← hx0_eq, h, Point.xCoord_neg,
        xCoord_halveRootPoint₃Add two_ne_zero h12.ne h13.ne h23.ne hu_eq hv_eq])
    · exact Or.inr (by rw [← hx0_eq, h,
        xCoord_halveRootPoint₃Sub two_ne_zero h12.ne h13.ne h23.ne hu_eq hv_eq])
    · exact Or.inr (by rw [← hx0_eq, h, Point.xCoord_neg,
        xCoord_halveRootPoint₃Sub two_ne_zero h12.ne h13.ne h23.ne hu_eq hv_eq])
  have h2rnQ : 2 * ((r : ℚ) * n) = u ^ 2 := by linear_combination -hu_eq
  have hrmnQ : ((r : ℚ) - s) * n = v ^ 2 := by linear_combination -hv_eq
  rcases hx_add_or_sub with hx_add | hx_sub
  · refine ⟨Rat.isSquare_intCast_iff.mp ((show (((v : ℤ) * u : ℤ) : ℚ) =
        x₀ - ((r : ℚ) - s) * n from by rw [hx_add]; push_cast; ring) ▸ hsq3.2.2),
      Rat.isSquare_intCast_iff.mp ((show (((v : ℤ) * (v + u) : ℤ) : ℚ) = x₀ - 0 from by
        rw [hx_add, sub_zero, hrmnQ]; push_cast; ring) ▸ hsq3.2.1)⟩
  · exfalso
    have hX_nn : 0 ≤ x₀ := by obtain ⟨a, ha⟩ := hsq3.2.1; rw [sub_zero] at ha; nlinarith
    have hXp_nn : 0 ≤ x₀ - (-((r : ℚ) + s) * n) := by obtain ⟨a, ha⟩ := hsq3.1; nlinarith
    have huQ : (0 : ℚ) < u := Nat.cast_pos.mpr hu_pos
    have hvQ : (0 : ℚ) < v := Nat.cast_pos.mpr hv_pos
    have hu_le_v : (u : ℚ) ≤ v := by
      have : 0 ≤ (v : ℚ) * (v - u) := by rw [hx_sub, hrmnQ] at hX_nn; linear_combination hX_nn
      nlinarith [hvQ]
    have hv_le_u : (v : ℚ) ≤ u := by
      have : 0 ≤ (u : ℚ) * (u - v) := by rw [hx_sub] at hXp_nn; linear_combination hXp_nn + h2rnQ
      nlinarith [huQ]
    have hx0_zero : x₀ = 0 := by rw [hx_sub, hrmnQ, le_antisymm hu_le_v hv_le_u]; ring
    have hy0 : y₀ = 0 := by
      have heq := (splitCubic_equation_iff _ _ _ _ _).mp hns₀.1
      rw [hx0_zero, sub_zero, mul_zero, zero_mul] at heq; exact sq_eq_zero_iff.mp heq
    have h2Q_0 : 2 • Q₁ = 0 := by
      rw [hQ₁_eq, two_nsmul, Point.add_self_of_Y_eq]
      simp [Affine.negY, a₁_of_isCharNeTwoNF, a₃_of_isCharNeTwoNF, hy0]
    exact (rootPoint₃_ne_zero h13.ne h23.ne) (h2Q₁.symm.trans h2Q_0)

private lemma eight_torsion_lt_of_pow_four {a₀ b₀ : ℕ} (h4 : (a₀ : ℤ) ^ 4 < (b₀ : ℤ) ^ 4) :
    (a₀ : ℤ) < b₀ := by
  by_contra hle; push Not at hle
  have : (b₀ : ℤ) ^ 4 ≤ (a₀ : ℤ) ^ 4 := pow_le_pow_left₀ (Int.natCast_nonneg b₀) hle 4
  linarith

private lemma eight_torsion_forward {r s : ℤ} {n : ℕ} (hrs : IsRationalCosinePair r s)
    (hn0 : 0 < n) (hnsq : Squarefree n)
    {P : (thetaCongruentCurve r s n).toAffine.Point} (hP : addOrderOf P = 8) :
    IsFujiwaraEightTorsionParam r s n := by
  let P₁ := ratSplitAddEquiv r s n P
  have hP₁ : addOrderOf P₁ = 8 := ((ratSplitAddEquiv r s n).addOrderOf_eq P).trans hP
  let Q₁ := 2 • P₁
  have hQ₁_ord : addOrderOf Q₁ = 4 := by
    dsimp [Q₁]; rw [(addOrderOf_pos_iff.mp (hP₁ ▸ by decide)).addOrderOf_nsmul, hP₁]; decide
  have hQ_ord : addOrderOf ((ratSplitAddEquiv r s n).symm Q₁) = 4 :=
    ((ratSplitAddEquiv r s n).symm.addOrderOf_eq Q₁).trans hQ₁_ord
  have hcop_pair := (isRationalCosinePair_iff.mp hrs).2.2
  rcases four_torsion_forward hrs hn0 hnsq hQ_ord with ⟨rfl, ⟨v₀, hv₀⟩, ⟨u₀, hu₀⟩⟩ |
      ⟨rfl, ⟨v₀, hv₀⟩, ⟨u₀, hu₀⟩⟩
  · let u := u₀.natAbs; let v := v₀.natAbs
    have hu2 : (u : ℤ) ^ 2 = r - s := by dsimp [u]; rw [sq, Int.natAbs_mul_self', ← hu₀]
    have hv2 : (v : ℤ) ^ 2 = 2 * r := by dsimp [v]; rw [sq, Int.natAbs_mul_self', ← hv₀]
    have hu_pos : 0 < u := Nat.pos_of_ne_zero fun h0 ↦ hrs.r_sub_s_pos.ne' (by simp [← hu2, h0])
    have hv_pos : 0 < v :=
      Nat.pos_of_ne_zero fun h0 ↦ hrs.r_pos.ne' (by rw [h0] at hv2; norm_num at hv2; linarith)
    have hv_even : 2 ∣ v := Nat.Prime.dvd_of_dvd_pow Nat.prime_two <| by
      have hZ : (2 : ℤ) ∣ ((v ^ 2 : ℕ) : ℤ) := ⟨r, by rw [Nat.cast_pow]; linarith [hv2]⟩
      exact_mod_cast hZ
    have hcop_uv : Nat.Coprime u v := by
      have h1 : (r - s).natAbs = u ^ 2 := Int.natCast_inj.mp <| by
        rw [Int.natAbs_of_nonneg hrs.r_sub_s_pos.le, Nat.cast_pow, hu2]
      have h2 : (2 * r).natAbs = v ^ 2 := Int.natCast_inj.mp <| by
        rw [Int.natAbs_of_nonneg (mul_nonneg (by norm_num) hrs.r_pos.le), Nat.cast_pow, hv2]
      have hdvd2 : Nat.gcd (u ^ 2) (v ^ 2) ∣ 2 := by
        rw [← h1, ← h2]; exact int_gcd_sub_two_mul_dvd_two hcop_pair
      have hcop_sq : Nat.Coprime (u ^ 2) (v ^ 2) := by
        rcases (Nat.dvd_prime Nat.prime_two).mp hdvd2 with h1' | h2'
        · exact h1'
        · exfalso; obtain ⟨m, hm⟩ := hv_even
          obtain ⟨k, hk⟩ := Nat.Prime.dvd_of_dvd_pow Nat.prime_two (h2' ▸ Nat.gcd_dvd_left _ _)
          have hv4 : (v : ℤ) ^ 2 = 4 * (m : ℤ) ^ 2 := by rw [hm]; push_cast; ring
          have hu4 : (u : ℤ) ^ 2 = 4 * (k : ℤ) ^ 2 := by rw [hk]; push_cast; ring
          exact not_both_even_of_isCoprime hcop_pair ⟨(m : ℤ) ^ 2, by linarith⟩
            ⟨(m : ℤ) ^ 2 - 2 * (k : ℤ) ^ 2, by linarith⟩
      exact (Nat.coprime_pow_left_iff (by decide) _ _).mp
        ((Nat.coprime_pow_right_iff (by decide) _ _).mp hcop_sq)
    have ⟨hsq_prodZ, hsq_xZ⟩ := eight_torsion_halve_sign hrs (by decide) hv_pos hu_pos
      (by rw [Nat.cast_one, mul_one, mul_one]
          exact_mod_cast (by linarith [hv2] : (v : ℤ) ^ 2 = r - s - -(r + s)))
      (by rw [Nat.cast_one, mul_one, sub_zero]; exact_mod_cast hu2)
      rfl (two_nsmul_eq_rootPoint₃_of_addOrderOf_eq_four hrs (by decide) hQ₁_ord) hQ₁_ord
    obtain ⟨a₀, b₀, d, ha₀_pos, hb₀_pos, hcop_ab0, hu_eq, hv_eq, hpyth⟩ :=
      eight_torsion_pos_branch hu_pos hv_pos hcop_uv
        (Int.isSquare_natCast_iff.mp (by simpa using hsq_prodZ))
        (Int.isSquare_natCast_iff.mp (by simpa using hsq_xZ))
    have ha₀_odd : a₀ % 2 = 1 := by
      by_contra hne; exact Nat.prime_two.not_dvd_one (hcop_ab0.gcd_eq_one ▸ Nat.dvd_gcd
        (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.Prime.dvd_of_dvd_pow Nat.prime_two
          (hv_eq ▸ hv_even)))
    obtain ⟨a, b, ha_pos, hb_pos, hba, hcop_ab, hmod_ab, ha0_eq, hb0_eq⟩ :=
      exists_nat_of_pythagoreanTriple_nat ha₀_pos hb₀_pos hcop_ab0 hpyth ha₀_odd
    have hu_Z : (u : ℤ) = (a₀ : ℤ) ^ 2 := by exact_mod_cast hu_eq
    have hv_Z : (v : ℤ) = (b₀ : ℤ) ^ 2 := by exact_mod_cast hv_eq
    have ha0_lt_b0 : (a₀ : ℤ) < b₀ := eight_torsion_lt_of_pow_four <| by
      linarith [hrs.r_add_s_pos, show (a₀ : ℤ) ^ 4 = r - s from by rw [← hu2, hu_Z]; ring,
        show (b₀ : ℤ) ^ 4 = 2 * r from by rw [← hv2, hv_Z]; ring]
    exact ⟨a, b, ha_pos, hb_pos, hcop_ab, hmod_ab, Or.inl ⟨rfl,
      by linarith [show 2 * r = (2 * (a : ℤ) * b) ^ 4 by rw [← hv2, hv_Z, ← hb0_eq]; ring],
      by rw [← hu2, hu_Z, ← ha0_eq]; ring,
      (real_lt_one_add_sqrt_two_mul_iff hba).mpr (by linarith [ha0_eq, hb0_eq]), hba⟩⟩
  · let v := v₀.natAbs
    have hv2 : (v : ℤ) ^ 2 = r := by dsimp [v]; rw [sq, Int.natAbs_mul_self', ← hv₀]
    have hv_pos : 0 < v := Nat.pos_of_ne_zero fun h0 ↦ hrs.r_pos.ne' (by simp [← hv2, h0])
    have h2u0 : 2 ∣ u₀.natAbs ^ 2 := Int.natCast_dvd_natCast.mp
      ⟨r - s, by rw [Nat.cast_pow, sq, Int.natAbs_mul_self', ← hu₀]; norm_num⟩
    obtain ⟨u, hu_nat⟩ := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2u0
    have hu2 : 2 * (u : ℤ) ^ 2 = r - s := by
      have h1 : (u₀.natAbs : ℤ) ^ 2 = 2 * (r - s) := by rw [sq, Int.natAbs_mul_self', ← hu₀]
      rw [show (u₀.natAbs : ℤ) = 2 * u by exact_mod_cast hu_nat] at h1; linarith
    have hu_pos : 0 < u := Nat.pos_of_ne_zero fun h0 ↦ hrs.r_sub_s_pos.ne' (by simp [← hu2, h0])
    have hv_odd : v % 2 = 1 := by
      by_contra hne; obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero (by omega : v % 2 = 0)
      have hv4 : (v : ℤ) ^ 2 = 4 * (m : ℤ) ^ 2 := by rw [hm]; push_cast; ring
      exact not_both_even_of_isCoprime hcop_pair ⟨2 * (m : ℤ) ^ 2, by linarith⟩
        ⟨2 * (m : ℤ) ^ 2 - (u : ℤ) ^ 2, by linarith⟩
    have hcop_uv : Nat.Coprime u v := by
      have h1 : (r - s).natAbs = 2 * u ^ 2 := Int.natCast_inj.mp <| by
        rw [Int.natAbs_of_nonneg hrs.r_sub_s_pos.le, ← hu2]; push_cast; rfl
      have h2 : (2 * r).natAbs = 2 * v ^ 2 := Int.natCast_inj.mp <| by
        rw [Int.natAbs_of_nonneg (mul_nonneg (by norm_num) hrs.r_pos.le), ← hv2]; push_cast; rfl
      have hg_dvd : 2 * Nat.gcd (u ^ 2) (v ^ 2) ∣ 2 * 1 := by
        rw [mul_one, ← Nat.gcd_mul_left, ← h1, ← h2]; exact int_gcd_sub_two_mul_dvd_two hcop_pair
      exact (Nat.coprime_pow_left_iff (by decide) _ _).mp
        ((Nat.coprime_pow_right_iff (by decide) _ _).mp
          (Nat.dvd_one.mp (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hg_dvd)))
    have ⟨hsq_prodZ, hsq_xZ⟩ := eight_torsion_halve_sign hrs (by decide) (by omega : 0 < 2 * v)
      (by omega : 0 < 2 * u)
      (by rw [Nat.cast_ofNat]; push_cast
          linear_combination 4 * (by exact_mod_cast hv2 : (v : ℚ) ^ 2 = r))
      (by rw [Nat.cast_ofNat, sub_zero]; push_cast
          linear_combination 2 * (by exact_mod_cast hu2 : 2 * (u : ℚ) ^ 2 = r - s))
      rfl (two_nsmul_eq_rootPoint₃_of_addOrderOf_eq_four hrs (by decide) hQ₁_ord) hQ₁_ord
    obtain ⟨a₀, b₀, d, ha₀_pos, hb₀_pos, hcop_ab0, hu_eq, hv_eq, hpyth⟩ :=
      eight_torsion_pos_branch hu_pos hv_pos hcop_uv
        (isSquare_of_four_mul_isSquare
          (Int.isSquare_natCast_iff.mp (by convert hsq_prodZ using 1; push_cast; ring)))
        (isSquare_of_four_mul_isSquare
          (Int.isSquare_natCast_iff.mp (by convert hsq_xZ using 1; push_cast; ring)))
    have hb₀_odd : b₀ % 2 = 1 := by
      have hsq : b₀ ^ 2 % 2 = 1 := hv_eq ▸ hv_odd
      rcases Nat.mod_two_eq_zero_or_one b₀ with hb0 | hb1 <;>
        [exact absurd (by rw [Nat.pow_mod, hb0] at hsq; exact hsq) (by decide); exact hb1]
    obtain ⟨a, b, ha_pos, hb_pos, _, hcop_ab, hmod_ab, hb0_eq, ha0_eq⟩ :=
      exists_nat_of_pythagoreanTriple_nat hb₀_pos ha₀_pos hcop_ab0.symm
        (by linarith [hpyth]) hb₀_odd
    have hu_Z : (u : ℤ) = (a₀ : ℤ) ^ 2 := by exact_mod_cast hu_eq
    have hv_Z : (v : ℤ) = (b₀ : ℤ) ^ 2 := by exact_mod_cast hv_eq
    have ha0_lt_b0 : (a₀ : ℤ) < b₀ := eight_torsion_lt_of_pow_four <| by
      linarith [hrs.r_add_s_pos, show 2 * (a₀ : ℤ) ^ 4 = r - s from by rw [← hu2, hu_Z]; ring,
        show (b₀ : ℤ) ^ 4 = r from by rw [← hv2, hv_Z]; ring]
    exact ⟨a, b, ha_pos, hb_pos, hcop_ab, hmod_ab, Or.inr ⟨rfl,
      by rw [← hv2, hv_Z, hb0_eq]; ring, by rw [← hu2, hu_Z, ha0_eq]; ring,
      (one_add_sqrt_two_mul_lt_real_iff hb_pos).mpr (by linarith [ha0_eq, hb0_eq])⟩⟩

private lemma eight_torsion_backward {r s : ℤ} {n : ℕ} (hrs : IsRationalCosinePair r s)
    (h8 : IsFujiwaraEightTorsionParam r s n) :
    ∃ P : (thetaCongruentCurve r s n).toAffine.Point, addOrderOf P = 8 := by
  obtain ⟨a, b, _, _, _, _, hcase⟩ := isFujiwaraEightTorsionParam_iff.mp h8
  have haux : ∀ (hn0 : 0 < n) (u v : ℚ)
      (_ : u ^ 2 = ((r : ℚ) - s) * n - (-((r : ℚ) + s) * n)) (_ : v ^ 2 = ((r : ℚ) - s) * n - 0),
      IsSquare (((r : ℚ) - s) * n + u * v - (-((r : ℚ) + s) * n)) →
      IsSquare (((r : ℚ) - s) * n + u * v - 0) →
      IsSquare (((r : ℚ) - s) * n + u * v - ((r : ℚ) - s) * n) →
      ∃ P : (thetaCongruentCurve r s n).toAffine.Point, addOrderOf P = 8 := by
    intro hn0 u v hu hv hsq1 hsq2 hsq3
    obtain ⟨h12, h23⟩ := rat_roots_lt hrs hn0; have h13 := h12.trans h23
    let Q₁ := halveRootPoint₃Add (two_ne_zero (α := ℚ)) h12.ne h13.ne h23.ne hu hv
    have h2Q₁ : 2 • Q₁ = rootPoint₃ h13.ne h23.ne :=
      (two_nsmul_eq_rootPoint₃_iff_of_sq two_ne_zero h12.ne h13.ne h23.ne hu hv Q₁).mpr (Or.inl rfl)
    have hne := halveRootPoint₃Add_ne_zero two_ne_zero h12.ne h13.ne h23.ne hu hv
    have hxQ₁ := xCoord_halveRootPoint₃Add two_ne_zero h12.ne h13.ne h23.ne hu hv
    obtain ⟨P₁, hP₁⟩ := (exists_two_nsmul_eq_some_splitCubicCurve_iff two_ne_zero h12.ne h13.ne
      h23.ne (Point.nonsingular_coords hne)).mpr ⟨hxQ₁ ▸ hsq1, hxQ₁ ▸ hsq2, hxQ₁ ▸ hsq3⟩
    rw [Point.some_coords hne] at hP₁
    have h4P₁ : 4 • P₁ = rootPoint₃ h13.ne h23.ne := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, mul_nsmul', hP₁, h2Q₁]
    have h8P₁ : 8 • P₁ = 0 := by
      rw [show (8 : ℕ) = 2 * 4 by rfl, mul_nsmul', h4P₁]; exact two_nsmul_rootPoint₃ h13.ne h23.ne
    have hordP₁ : addOrderOf P₁ = 8 :=
      addOrderOf_eq_of_nsmul_and_div_prime_nsmul h8P₁ fun p hp hdvd ↦ by
        have hp_eq : p = 2 := ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow
          (by rw [show (8 : ℕ) = 2 ^ 3 by decide] at hdvd; exact hdvd))).resolve_left hp.ne_one
        subst hp_eq; change 4 • P₁ ≠ 0; rw [h4P₁]; exact rootPoint₃_ne_zero h13.ne h23.ne
    exact ⟨(ratSplitAddEquiv r s n).symm P₁,
      ((ratSplitAddEquiv r s n).symm.addOrderOf_eq P₁).trans hordP₁⟩
  rcases hcase with ⟨rfl, hr_eq, hrs_eq, _, _⟩ | ⟨rfl, hr_eq, hrs_eq, _⟩
  · have hrQ : (r : ℚ) = 8 * (a : ℚ) ^ 4 * b ^ 4 := by exact_mod_cast hr_eq
    have hrsQ : (r : ℚ) - s = ((a : ℚ) ^ 2 - b ^ 2) ^ 4 := by exact_mod_cast hrs_eq
    have hsQ : (s : ℚ) = 8 * (a : ℚ) ^ 4 * b ^ 4 - ((a : ℚ) ^ 2 - b ^ 2) ^ 4 := by linarith
    refine haux (by decide) (4 * (a : ℚ) ^ 2 * b ^ 2) (((a : ℚ) ^ 2 - b ^ 2) ^ 2)
      (by rw [Nat.cast_one, mul_one, mul_one, hrQ, hsQ]; ring)
      (by rw [Nat.cast_one, mul_one, sub_zero, hrsQ]; ring)
      ⟨2 * (a : ℚ) * b * ((a : ℚ) ^ 2 + b ^ 2), by simp [hrQ, hsQ]; ring⟩
      ⟨((a : ℚ) ^ 2 - b ^ 2) * ((a : ℚ) ^ 2 + b ^ 2), by simp [hrsQ]; ring⟩
      ⟨2 * (a : ℚ) * b * ((a : ℚ) ^ 2 - b ^ 2), by ring⟩
  · have hrQ : (r : ℚ) = ((a : ℚ) ^ 2 - b ^ 2) ^ 4 := by exact_mod_cast hr_eq
    have hrsQ : (r : ℚ) - s = 32 * (a : ℚ) ^ 4 * b ^ 4 := by exact_mod_cast hrs_eq
    have hsQ : (s : ℚ) = ((a : ℚ) ^ 2 - b ^ 2) ^ 4 - 32 * (a : ℚ) ^ 4 * b ^ 4 := by linarith
    refine haux (by decide) (2 * ((a : ℚ) ^ 2 - b ^ 2) ^ 2) (8 * (a : ℚ) ^ 2 * b ^ 2)
      (by rw [Nat.cast_ofNat, hrQ, hsQ]; ring) (by rw [Nat.cast_ofNat, sub_zero, hrsQ]; ring)
      ⟨2 * ((a : ℚ) ^ 2 - b ^ 2) * ((a : ℚ) ^ 2 + b ^ 2), by simp [hrQ, hsQ]; ring⟩
      ⟨4 * (a : ℚ) * b * ((a : ℚ) ^ 2 + b ^ 2), by simp [hrsQ]; ring⟩
      ⟨4 * (a : ℚ) * b * ((a : ℚ) ^ 2 - b ^ 2), by ring⟩

/-- Characterization (in Lean with standard axioms) of points of additive order `8` on
`thetaCongruentCurve r s n` for squarefree `n > 0`. -/
theorem exists_addOrderOf_eq_eight_thetaCongruentCurve_iff {r s : ℤ} {n : ℕ}
    (hrs : IsRationalCosinePair r s) (hn0 : 0 < n) (hnsq : Squarefree n) :
    (∃ P : (thetaCongruentCurve r s n).toAffine.Point, addOrderOf P = 8) ↔
      IsFujiwaraEightTorsionParam r s n :=
  ⟨fun ⟨_, hP⟩ ↦ eight_torsion_forward hrs hn0 hnsq hP, eight_torsion_backward hrs⟩

end OrderEightCharacterization

section OrderThreeCharacterization

private lemma six_torsion_ab_coords {r s : ℤ} {n : ℕ} (hrs : IsRationalCosinePair r s)
    (hn0 : 0 < n) {P : (thetaCongruentCurve r s n).toAffine.Point} (hP : addOrderOf P = 3) :
    ∃ M N : ℕ, 0 < M ∧ 0 < N ∧
      (M ^ 2 + ((r + s) * (n : ℤ)).toNat) * (M ^ 2 - ((r - s) * (n : ℤ)).toNat) = N ^ 2 ∧
      ((r - s) * (n : ℤ)).toNat < M ^ 2 ∧ (2 * (M : ℤ) ^ 2 * N) ^ 2 =
        ((M : ℤ) ^ 4 + ((r + s) * (n : ℤ)) * ((r - s) * (n : ℤ))) ^ 2 := by
  let P₁ := ratSplitAddEquiv r s n P
  have hP₁ : addOrderOf P₁ = 3 := ((ratSplitAddEquiv r s n).addOrderOf_eq P).trans hP
  have hP₁_ne : P₁ ≠ 0 := fun h0 ↦ by rw [h0, addOrderOf_zero] at hP₁; omega
  have h2P₁_eq : 2 • P₁ = -P₁ := add_right_cancel (b := P₁) <| by
    rw [neg_add_cancel, show 2 • P₁ + P₁ = 3 • P₁ from by rw [show (3 : ℕ) = 2 + 1 by rfl,
      add_nsmul, one_nsmul], ← hP₁]; exact addOrderOf_nsmul_eq_zero P₁
  have h2P₁_ne : 2 • P₁ ≠ 0 := by rw [h2P₁_eq, neg_ne_zero]; exact hP₁_ne
  obtain ⟨x, y, hns₁, X, Y, hP₁_eq, hX, hY⟩ :=
    torsion_split_coords_int hP₁_ne (addOrderOf_pos_iff.mp (hP₁ ▸ by decide))
  have hy_ne : y ≠ 0 := fun hy0 ↦ h2P₁_ne <| by
    rw [hP₁_eq, two_nsmul, Point.add_self_of_Y_eq]
    simp [Affine.negY, a₁_of_isCharNeTwoNF, a₃_of_isCharNeTwoNF, hy0]
  have hY_ne : Y ≠ 0 := fun h0 ↦ hy_ne (by rw [← hY, h0, Int.cast_zero])
  have hx_dup := xCoord_two_nsmul_some_sub_second two_ne_zero hns₁ hy_ne
  rw [show (2 • Point.some x y hns₁).xCoord = x from by
    rw [← hP₁_eq, h2P₁_eq, Point.xCoord_neg, hP₁_eq, Point.xCoord_some], sub_zero] at hx_dup
  have hdup_Q : 4 * x * y ^ 2 = (x ^ 2 + ((r : ℚ) + s) * ((r : ℚ) - s) * (n : ℚ) ^ 2) ^ 2 := by
    have hmul := (eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hy_ne))).mp hx_dup
    rw [show 4 * x * y ^ 2 = x * (4 * y ^ 2) by ring, hmul]; ring
  have hdup_Z : 4 * X * Y ^ 2 = (X ^ 2 + (r + s) * (r - s) * (n : ℤ) ^ 2) ^ 2 := by
    exact_mod_cast (by rwa [← hX, ← hY] at hdup_Q : 4 * (X : ℚ) * (Y : ℚ) ^ 2 =
      ((X : ℚ) ^ 2 + ((r : ℚ) + s) * ((r : ℚ) - s) * (n : ℚ) ^ 2) ^ 2)
  have heq_Q : (Y : ℚ) ^ 2 = (X : ℚ) * ((X : ℚ) + ((r : ℚ) + s) * n) *
      ((X : ℚ) - ((r : ℚ) - s) * n) := by
    have h1 := (splitCubic_equation_iff _ _ _ _ _).mp hns₁.1
    rw [← hX, ← hY] at h1; linear_combination h1
  have heq_Z : Y ^ 2 = X * (X + (r + s) * n) * (X - (r - s) * n) := by exact_mod_cast heq_Q
  have hX_pos : 0 < X := by
    rcases lt_trichotomy X 0 with hlt | rfl | hgt
    · have hle : 4 * X * Y ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (sq_nonneg Y)
      have hge : 0 ≤ (X ^ 2 + (r + s) * (r - s) * (n : ℤ) ^ 2) ^ 2 := sq_nonneg _
      rcases mul_eq_zero.mp (by linarith [hdup_Z] : 4 * X * Y ^ 2 = 0) with h4X | hY2 <;>
        [linarith; exact absurd (sq_eq_zero_iff.mp hY2) hY_ne]
    · rw [zero_mul, zero_mul] at heq_Z; exact absurd heq_Z (pow_ne_zero 2 hY_ne)
    · exact hgt
  obtain ⟨M₀, hM₀⟩ := Rat.isSquare_intCast_iff.mp <| by
    rw [hX]; refine ⟨(x ^ 2 + ((r : ℚ) + s) * ((r : ℚ) - s) * (n : ℚ) ^ 2) / (2 * y), ?_⟩
    rw [← sq, div_pow, eq_div_iff (pow_ne_zero 2 (mul_ne_zero two_ne_zero hy_ne)),
      show x * (2 * y) ^ 2 = 4 * x * y ^ 2 by ring, hdup_Q]
  let M := M₀.natAbs
  have hM_eq : (M : ℤ) ^ 2 = X := by dsimp [M]; rw [sq, Int.natAbs_mul_self', ← hM₀]
  have hM_pos : 0 < M := Nat.pos_of_ne_zero fun h0 ↦ hX_pos.ne' (by simp [← hM_eq, h0])
  let A := ((r + s) * (n : ℤ)).toNat; let B := ((r - s) * (n : ℤ)).toNat
  have hA_pos : 0 < A := Int.lt_toNat.mpr (mul_pos hrs.r_add_s_pos (Int.natCast_pos.mpr hn0))
  have hA_Z : (A : ℤ) = (r + s) * n :=
    Int.toNat_of_nonneg (mul_nonneg hrs.r_add_s_pos.le (Int.natCast_nonneg n))
  have hB_Z : (B : ℤ) = (r - s) * n :=
    Int.toNat_of_nonneg (mul_nonneg hrs.r_sub_s_pos.le (Int.natCast_nonneg n))
  have hB_lt : B < M ^ 2 := by
    have hY2_pos : 0 < Y ^ 2 := sq_pos_of_ne_zero hY_ne
    rw [heq_Z, ← hM_eq, ← hA_Z, ← hB_Z] at hY2_pos
    have hpos1 : (0 : ℤ) < (M : ℤ) ^ 2 * ((M : ℤ) ^ 2 + A) := by positivity
    exact_mod_cast (by nlinarith : (B : ℤ) < (M : ℤ) ^ 2)
  have hcastZ : ((M ^ 2 - B : ℕ) : ℤ) = (M : ℤ) ^ 2 - B := Int.ofNat_sub hB_lt.le
  obtain ⟨N, hN⟩ : IsSquare ((M ^ 2 + A) * (M ^ 2 - B)) := by
    rw [← Int.isSquare_natCast_iff, ← Rat.isSquare_intCast_iff]; refine ⟨(Y : ℚ) / M, ?_⟩
    have hMQ : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
    have hcastQ : ((M ^ 2 - B : ℕ) : ℚ) = (M : ℚ) ^ 2 - B := by exact_mod_cast hcastZ
    have hAQ : (A : ℚ) = ((r : ℚ) + s) * n := by exact_mod_cast hA_Z
    have hBQ : (B : ℚ) = ((r : ℚ) - s) * n := by exact_mod_cast hB_Z
    have hMQ2 : (M : ℚ) ^ 2 = X := by exact_mod_cast hM_eq
    rw [← sq, div_pow, eq_div_iff (pow_ne_zero 2 hMQ)]
    push_cast; rw [hcastQ, hAQ, hBQ, hMQ2, heq_Q]; ring
  have hN_eq : (M ^ 2 + A) * (M ^ 2 - B) = N ^ 2 := by rw [hN, sq]
  have hN_pos : 0 < N := Nat.pos_of_ne_zero fun h0 ↦
    (Nat.mul_pos (Nat.add_pos_right (M ^ 2) hA_pos) (Nat.sub_pos_of_lt hB_lt)).ne'
      (by simp [hN_eq, h0])
  have hY2_eq : Y ^ 2 = ((M : ℤ) * N) ^ 2 := by
    have hN_Z : ((M ^ 2 + A : ℕ) : ℤ) * ((M ^ 2 - B : ℕ) : ℤ) = (N : ℤ) ^ 2 := by
      exact_mod_cast hN_eq
    push_cast [hcastZ] at hN_Z
    rw [heq_Z, ← hM_eq, ← hA_Z, ← hB_Z, mul_assoc, hN_Z]; ring
  exact ⟨M, N, hM_pos, hN_pos, hN_eq, hB_lt, by
    rw [show (2 * (M : ℤ) ^ 2 * N) ^ 2 = 4 * X * Y ^ 2 by rw [← hM_eq, hY2_eq]; ring, hdup_Z,
      show X ^ 2 = (M : ℤ) ^ 4 by rw [← hM_eq]; ring]; ring⟩

private lemma six_torsion_nat_decomp (A B M N : ℕ) (hA_pos : 0 < A) (hB_pos : 0 < B)
    (hM_pos : 0 < M) (hB_lt : B < M ^ 2) (hN_eq : (M ^ 2 + A) * (M ^ 2 - B) = N ^ 2)
    (hsq_dup : (2 * (M : ℤ) ^ 2 * N) ^ 2 = ((M : ℤ) ^ 4 + (A : ℤ) * B) ^ 2) :
    ∃ c u v : ℕ, 0 < c ∧ 0 < v ∧ 2 * v < u ∧ Nat.Coprime u v ∧
      (A : ℤ) = (c : ℤ) ^ 2 * (u : ℤ) ^ 3 * ((u : ℤ) - 2 * v) ∧
      (B : ℤ) = (c : ℤ) ^ 2 * (v : ℤ) ^ 3 * (2 * (u : ℤ) - v) := by
  have hgcd_pos : 0 < Nat.gcd (M ^ 2 + A) (M ^ 2 - B) :=
    Nat.gcd_pos_of_pos_left _ (Nat.add_pos_right _ hA_pos)
  set d := Nat.gcd (M ^ 2 + A) (M ^ 2 - B); set a' := (M ^ 2 + A) / d; set b' := (M ^ 2 - B) / d
  have ha'_eq : M ^ 2 + A = d * a' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have hb'_eq : M ^ 2 - B = d * b' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  have ha'_pos : 0 < a' := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at ha'_eq; omega
  have hb'_pos : 0 < b' := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hb'_eq; omega
  obtain ⟨k, hN_fac⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (⟨a' * b', by rw [← hN_eq, ha'_eq, hb'_eq]; ring⟩ : d ^ 2 ∣ N ^ 2)
  have h_ab'_sq : a' * b' = k ^ 2 := mul_left_cancel₀ (pow_pos hgcd_pos 2).ne'
    (by rw [show d ^ 2 * k ^ 2 = (d * k) ^ 2 by ring, ← hN_fac, ← hN_eq, ha'_eq, hb'_eq]; ring)
  have hcop_ab' : Nat.Coprime a' b' := Nat.coprime_div_gcd_div_gcd hgcd_pos
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := isSquare_and_isSquare_of_coprime_mul_eq_sq hcop_ab' h_ab'_sq
  have hu_pos : 0 < u := Nat.pos_of_ne_zero fun h0 ↦ ha'_pos.ne' (by simp [hu, h0])
  have hv_pos : 0 < v := Nat.pos_of_ne_zero fun h0 ↦ hb'_pos.ne' (by simp [hv, h0])
  have hcop_uv : Nat.Coprime u v := by
    rw [hu, hv, ← sq, ← sq] at hcop_ab'
    exact (Nat.coprime_pow_left_iff (by decide) _ _).mp
      ((Nat.coprime_pow_right_iff (by decide) _ _).mp hcop_ab')
  have hv_lt_u : v < u := by
    have hba' : b' < a' := (Nat.mul_lt_mul_left hgcd_pos).mp (by rw [← ha'_eq, ← hb'_eq]; omega)
    rw [hu, hv, ← sq, ← sq] at hba'; nlinarith
  have hk_eq : k = u * v :=
    (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp (by rw [← h_ab'_sq, hu, hv]; ring)
  have hA_d : (A : ℤ) = (d : ℤ) * (u : ℤ) ^ 2 - (M : ℤ) ^ 2 := by
    have hZ : (M : ℤ) ^ 2 + A = (d : ℤ) * (u : ℤ) ^ 2 := by
      exact_mod_cast (by rw [ha'_eq, hu, sq] : M ^ 2 + A = d * u ^ 2)
    linarith
  have hB_d : (B : ℤ) = (M : ℤ) ^ 2 - (d : ℤ) * (v : ℤ) ^ 2 := by
    have hZ : (M : ℤ) ^ 2 - B = (d : ℤ) * (v : ℤ) ^ 2 := by
      rw [show (M : ℤ) ^ 2 - B = ((M ^ 2 - B : ℕ) : ℤ) by rw [Int.ofNat_sub hB_lt.le, Nat.cast_pow]]
      exact_mod_cast (by rw [hb'_eq, hv, sq] : M ^ 2 - B = d * v ^ 2)
    linarith
  have hsq_dup' : (2 * (M : ℤ) ^ 2 * d * u * v) ^ 2 =
      ((M : ℤ) ^ 2 * d * ((u : ℤ) ^ 2 + v ^ 2) - (d : ℤ) ^ 2 * u ^ 2 * v ^ 2) ^ 2 := by
    calc (2 * (M : ℤ) ^ 2 * d * u * v) ^ 2 = (2 * (M : ℤ) ^ 2 * N) ^ 2 := by
          rw [hN_fac, hk_eq]; push_cast; ring
      _ = ((M : ℤ) ^ 4 + (A : ℤ) * B) ^ 2 := hsq_dup
      _ = _ := by rw [hA_d, hB_d]; ring
  have hd_eq_main : d * (u * v) ^ 2 = M ^ 2 * (u - v) ^ 2 := by
    have hdZ : (0 : ℤ) < d := Int.natCast_pos.mpr hgcd_pos
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_dup' with heq | hneg
    · have hZ : (d : ℤ) * ((u : ℤ) * v) ^ 2 = (M : ℤ) ^ 2 * ((u : ℤ) - v) ^ 2 :=
        mul_left_cancel₀ hdZ.ne' (by linear_combination heq)
      rw [← Int.ofNat_sub hv_lt_u.le] at hZ; exact_mod_cast hZ
    · exfalso
      have hZ : (d : ℤ) * ((u : ℤ) * v) ^ 2 = (M : ℤ) ^ 2 * ((u : ℤ) + v) ^ 2 :=
        mul_left_cancel₀ hdZ.ne' (by linear_combination -hneg)
      have hnat : d * (u * v) ^ 2 = M ^ 2 * (u + v) ^ 2 := by exact_mod_cast hZ
      have hcop_sum : Nat.Coprime (u * v) (u + v) := Nat.Coprime.mul_left
        (Nat.coprime_self_add_right.mpr hcop_uv) (Nat.coprime_add_self_left.mpr hcop_uv).symm
      obtain ⟨c, hcM⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
        ((hcop_sum.pow 2 2).dvd_of_dvd_mul_right ⟨d, by rw [← hnat]; ring⟩)
      have hd_c : d = c ^ 2 * (u + v) ^ 2 := mul_right_cancel₀
        (pow_pos (Nat.mul_pos hu_pos hv_pos) 2).ne' (by rw [hnat, hcM]; ring)
      have hB_fac : (B : ℤ) = -((c : ℤ) ^ 2 * (v : ℤ) ^ 2 * (2 * (u : ℤ) * v + v ^ 2)) := by
        rw [hB_d, hcM, hd_c]; push_cast; ring
      linarith only [hB_fac, Int.natCast_pos.mpr hB_pos, (by positivity :
        (0 : ℤ) ≤ (c : ℤ) ^ 2 * (v : ℤ) ^ 2 * (2 * (u : ℤ) * v + v ^ 2))]
  have hcop_sub : Nat.Coprime (u * v) (u - v) :=
    Nat.Coprime.mul_left ((Nat.coprime_self_sub_right hv_lt_u.le).mpr hcop_uv)
      ((Nat.coprime_sub_self_left hv_lt_u.le).mpr hcop_uv).symm
  obtain ⟨c, hcM⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    ((hcop_sub.pow 2 2).dvd_of_dvd_mul_right ⟨d, by rw [← hd_eq_main]; ring⟩)
  have hc_pos : 0 < c := Nat.pos_of_ne_zero fun h0 ↦ hM_pos.ne' (by simp [hcM, h0])
  have hd_c : d = c ^ 2 * (u - v) ^ 2 := mul_right_cancel₀
    (pow_pos (Nat.mul_pos hu_pos hv_pos) 2).ne' (by rw [hd_eq_main, hcM]; ring)
  have hA_c : (A : ℤ) = (c : ℤ) ^ 2 * (u : ℤ) ^ 3 * ((u : ℤ) - 2 * v) := by
    rw [hA_d, hcM, hd_c]; push_cast [Int.ofNat_sub hv_lt_u.le]; ring
  have hB_c : (B : ℤ) = (c : ℤ) ^ 2 * (v : ℤ) ^ 3 * (2 * (u : ℤ) - v) := by
    rw [hB_d, hcM, hd_c]; push_cast [Int.ofNat_sub hv_lt_u.le]; ring
  have h2v_lt_u : 2 * v < u := by
    have hA_Zpos : (0 : ℤ) < A := Int.natCast_pos.mpr hA_pos; rw [hA_c] at hA_Zpos
    have hcu3 : (0 : ℤ) < (c : ℤ) ^ 2 * (u : ℤ) ^ 3 := by positivity
    have hsub : (0 : ℤ) < (u : ℤ) - 2 * v := by
      by_contra hle
      exact absurd hA_Zpos (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hcu3.le (by omega)))
    exact_mod_cast (by omega : 2 * (v : ℤ) < u)
  exact ⟨c, u, v, hc_pos, hv_pos, h2v_lt_u, hcop_uv, hA_c, hB_c⟩

private lemma six_torsion_forward {r s : ℤ} {n : ℕ} (hrs : IsRationalCosinePair r s)
    (hn0 : 0 < n) (hnsq : Squarefree n)
    {P : (thetaCongruentCurve r s n).toAffine.Point} (hP : addOrderOf P = 3) :
    IsFujiwaraSixTorsionParam r s n := by
  obtain ⟨M, N, hM_pos, _, hN_eq, hB_lt, hsq_dup⟩ := six_torsion_ab_coords hrs hn0 hP
  let A := ((r + s) * (n : ℤ)).toNat; let B := ((r - s) * (n : ℤ)).toNat
  have hA_pos : 0 < A := Int.lt_toNat.mpr (mul_pos hrs.r_add_s_pos (Int.natCast_pos.mpr hn0))
  have hB_pos : 0 < B := Int.lt_toNat.mpr (mul_pos hrs.r_sub_s_pos (Int.natCast_pos.mpr hn0))
  have hA_Z : (A : ℤ) = (r + s) * n :=
    Int.toNat_of_nonneg (mul_nonneg hrs.r_add_s_pos.le (Int.natCast_nonneg n))
  have hB_Z : (B : ℤ) = (r - s) * n :=
    Int.toNat_of_nonneg (mul_nonneg hrs.r_sub_s_pos.le (Int.natCast_nonneg n))
  obtain ⟨c, u, v, _, hv_pos, h2v_lt_u, hcop_uv, hA_c, hB_c⟩ := six_torsion_nat_decomp A B M N
    hA_pos hB_pos hM_pos hB_lt hN_eq (by rw [hA_Z, hB_Z]; exact hsq_dup)
  have hA_nat : A = c ^ 2 * (u ^ 3 * (u - 2 * v)) := Int.natCast_inj.mp <| by
    push_cast [Int.ofNat_sub h2v_lt_u.le]; rw [hA_c]; ring
  have hB_nat : B = c ^ 2 * (v ^ 3 * (2 * u - v)) := Int.natCast_inj.mp <| by
    push_cast [Int.ofNat_sub (by omega : v ≤ 2 * u)]; rw [hB_c]; ring
  have hA_n : A = (r + s).natAbs * n := Int.natCast_inj.mp <| by
    rw [Nat.cast_mul, hA_Z, Int.natAbs_of_nonneg hrs.r_add_s_pos.le]
  have hB_n : B = (r - s).natAbs * n := Int.natCast_inj.mp <| by
    rw [Nat.cast_mul, hB_Z, Int.natAbs_of_nonneg hrs.r_sub_s_pos.le]
  have hc2_dvd_2n : c ^ 2 ∣ 2 * n := by
    refine (Nat.dvd_gcd ⟨u ^ 3 * (u - 2 * v), hA_nat⟩ ⟨v ^ 3 * (2 * u - v), hB_nat⟩).trans ?_
    rw [hA_n, hB_n, Nat.gcd_mul_right]
    exact Nat.mul_dvd_mul_right (int_gcd_add_sub_dvd_two (isRationalCosinePair_iff.mp hrs).2.2) n
  have hn_dvd_c2_3 : n ∣ c ^ 2 * 3 := by
    have hn_AB : n ∣ Nat.gcd A B := Nat.dvd_gcd (hA_n ▸ dvd_mul_left n _) (hB_n ▸ dvd_mul_left n _)
    rw [hA_nat, hB_nat, Nat.gcd_mul_left] at hn_AB
    exact hn_AB.trans (Nat.mul_dvd_mul_left (c ^ 2) (gcd_cube_sub_dvd_three h2v_lt_u hcop_uv))
  have h2rn_eq : 2 * r * n = (c : ℤ) ^ 2 * (((u : ℤ) - v) ^ 3 * (u + v)) := by
    linarith [hA_Z, hB_Z, show (A : ℤ) + B = (c : ℤ) ^ 2 * (((u : ℤ) - v) ^ 3 * (u + v)) from by
      rw [hA_c, hB_c]; ring]
  have hrpn_eq : (r + s) * n = (c : ℤ) ^ 2 * (u : ℤ) ^ 3 * ((u : ℤ) - 2 * v) := by
    linarith [hA_Z, hA_c]
  refine ⟨u, v, hv_pos, h2v_lt_u, hcop_uv, ?_⟩
  rcases eq_one_or_two_of_sq_dvd_two_mul_squarefree hnsq hc2_dvd_2n with rfl | rfl
  · simp only [one_pow, one_mul, Nat.cast_one] at hn_dvd_c2_3 h2rn_eq hrpn_eq
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hn_dvd_c2_3 with rfl | rfl
    · exact Or.inl ⟨rfl, by simpa using h2rn_eq, by simpa [mul_assoc] using hrpn_eq⟩
    · rw [Nat.cast_ofNat] at h2rn_eq hrpn_eq
      exact Or.inr (Or.inr (Or.inl ⟨rfl, by linarith, by linarith⟩))
  · obtain ⟨m, rfl⟩ := Nat.dvd_of_mul_dvd_mul_left (by decide)
      (by simpa [show 2 ^ 2 = 2 * 2 by decide] using hc2_dvd_2n : 2 * 2 ∣ 2 * n)
    have hm_dvd_6 : m ∣ 6 := Nat.dvd_of_mul_dvd_mul_left (by decide)
      (by simpa [show 2 ^ 2 * 3 = 2 * 6 by decide] using hn_dvd_c2_3 : 2 * m ∣ 2 * 6)
    have hm_not_2 : ¬ 2 ∣ m := fun h2m ↦
      Nat.squarefree_iff_prime_squarefree.mp hnsq 2 Nat.prime_two (Nat.mul_dvd_mul_left 2 h2m)
    have hm_le : m ≤ 6 := Nat.le_of_dvd (by decide) hm_dvd_6
    rw [show ((2 : ℕ) : ℤ) ^ 2 = 4 by norm_num] at h2rn_eq hrpn_eq
    rcases (by interval_cases m <;> simp_all : m = 1 ∨ m = 3) with rfl | rfl
    · rw [mul_one, Nat.cast_ofNat] at h2rn_eq hrpn_eq
      exact Or.inr (Or.inl ⟨rfl, by linarith only [h2rn_eq], by linarith only [hrpn_eq]⟩)
    · rw [show 2 * 3 = 6 by decide, Nat.cast_ofNat] at h2rn_eq hrpn_eq
      exact Or.inr (Or.inr (Or.inr ⟨rfl, by linarith only [h2rn_eq], by linarith only [hrpn_eq]⟩))

private lemma six_torsion_backward {r s : ℤ} {n : ℕ} (hrs : IsRationalCosinePair r s)
    (h6 : IsFujiwaraSixTorsionParam r s n) :
    ∃ P : (thetaCongruentCurve r s n).toAffine.Point, addOrderOf P = 3 := by
  obtain ⟨u, v, hv_pos, h2v_u, _, hcase⟩ := isFujiwaraSixTorsionParam_iff.mp h6
  have haux : ∀ (hn0 : 0 < n) (c : ℕ) (hc : 0 < c)
      (h2rn : 2 * r * n = (c : ℤ) ^ 2 * (((u : ℤ) - v) ^ 3 * (u + v)))
      (hrpn : (r + s) * n = (c : ℤ) ^ 2 * (u : ℤ) ^ 3 * ((u : ℤ) - 2 * v)),
      ∃ P : (thetaCongruentCurve r s n).toAffine.Point, addOrderOf P = 3 := by
    intro hn0 c hc h2rn hrpn
    obtain ⟨h12, h23⟩ := rat_roots_lt hrs hn0; have h13 := h12.trans h23
    have hrmn : (r - s) * n = (c : ℤ) ^ 2 * (v : ℤ) ^ 3 * (2 * (u : ℤ) - v) := by
      linear_combination h2rn - hrpn
    let x : ℚ := ((c : ℚ) * u * v) ^ 2
    let y : ℚ := (c : ℚ) ^ 3 * (u : ℚ) ^ 2 * (v : ℚ) ^ 2 * ((u : ℚ) - v) ^ 2
    have hrpnQ : ((r : ℚ) + s) * n = (c : ℚ) ^ 2 * (u : ℚ) ^ 3 * ((u : ℚ) - 2 * v) := by
      exact_mod_cast hrpn
    have hrmnQ : ((r : ℚ) - s) * n = (c : ℚ) ^ 2 * (v : ℚ) ^ 3 * (2 * (u : ℚ) - v) := by
      exact_mod_cast hrmn
    have hy_ne : y ≠ 0 := by
      have : (0 : ℚ) < (u : ℚ) - v := by exact_mod_cast (by omega : (0 : ℤ) < (u : ℤ) - v)
      have : (0 : ℚ) < c := Nat.cast_pos.mpr hc; have : (0 : ℚ) < u := Nat.cast_pos.mpr (by omega)
      have : (0 : ℚ) < v := Nat.cast_pos.mpr hv_pos; dsimp [y]; positivity
    have hns₁ :
        (splitCubic (-((r : ℚ) + s) * n) 0 (((r : ℚ) - s) * n)).toAffine.Nonsingular x y := by
      rw [nonsingular_splitCubic_iff (by simp) h12.ne h13.ne h23.ne, sub_zero,
        show x - (-((r : ℚ) + s) * n) = (c : ℚ) ^ 2 * (u : ℚ) ^ 2 * ((u : ℚ) - v) ^ 2 from by
          dsimp [x]; linear_combination hrpnQ,
        show x - ((r : ℚ) - s) * n = (c : ℚ) ^ 2 * (v : ℚ) ^ 2 * ((u : ℚ) - v) ^ 2 from by
          dsimp [x]; linear_combination -hrmnQ]
      dsimp [x, y]; ring
    let P₁ := Point.some x y hns₁
    have hx_2P : (2 • P₁).xCoord = x := by
      have hsub := xCoord_two_nsmul_some_sub_second two_ne_zero hns₁ hy_ne
      change (2 • P₁).xCoord - 0 = _ at hsub; rw [sub_zero] at hsub
      have hnum : (x - 0) ^ 2 - (-((r : ℚ) + s) * n - 0) * (((r : ℚ) - s) * n - 0) =
          2 * (c : ℚ) ^ 4 * (u : ℚ) ^ 3 * (v : ℚ) ^ 3 * ((u : ℚ) - v) ^ 2 := by
        dsimp [x]; linear_combination congrArg₂ (· * ·) hrpnQ hrmnQ
      rw [hsub, hnum, div_eq_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hy_ne))]
      dsimp [x, y]; ring
    have h2P₁_ne : 2 • P₁ ≠ 0 := by
      rw [two_nsmul, Point.add_self_of_Y_ne]
      · exact Point.some_ne_zero _
      · intro hneg; apply hy_ne; simp only [Affine.negY, a₁_of_isCharNeTwoNF,
          a₃_of_isCharNeTwoNF, zero_mul, sub_zero] at hneg; linarith
    rcases Point.eq_or_eq_neg_of_xCoord_eq h2P₁_ne (Point.some_ne_zero hns₁)
        (hx_2P.trans (Point.xCoord_some hns₁).symm) with h_eq | h_neg
    · exact absurd (add_right_cancel (b := P₁) (by rw [zero_add, ← two_nsmul]; exact h_eq))
        (Point.some_ne_zero hns₁)
    · exact ⟨(ratSplitAddEquiv r s n).symm P₁,
        ((ratSplitAddEquiv r s n).symm.addOrderOf_eq P₁).trans ((addOrderOf_eq_iff (by decide)).mpr
          ⟨by rw [show (3 : ℕ) = 2 + 1 by rfl, add_nsmul, one_nsmul, h_neg, neg_add_cancel],
           fun m hm hm0 ↦ by
            interval_cases m <;> [exact Point.some_ne_zero hns₁; exact h2P₁_ne]⟩)⟩
  rcases hcase with ⟨rfl, h2r, hrs1⟩ | ⟨rfl, hr, hrs2⟩ | ⟨rfl, h6r, hrs3⟩ | ⟨rfl, h3r, hrs6⟩
  · exact haux (by decide) 1 (by decide) (by linear_combination h2r) (by linear_combination hrs1)
  · exact haux (by decide) 2 (by decide) (by linear_combination 4 * hr)
      (by linear_combination 2 * hrs2)
  · exact haux (by decide) 1 (by decide) (by linear_combination h6r) (by linear_combination hrs3)
  · exact haux (by decide) 2 (by decide) (by linear_combination 4 * h3r)
      (by linear_combination 2 * hrs6)

/-- Characterization (in Lean with standard axioms) of points of additive order `3` on
`thetaCongruentCurve r s n` for squarefree `n > 0`. -/
theorem exists_addOrderOf_eq_three_thetaCongruentCurve_iff {r s : ℤ} {n : ℕ}
    (hrs : IsRationalCosinePair r s) (hn0 : 0 < n) (hnsq : Squarefree n) :
    (∃ P : (thetaCongruentCurve r s n).toAffine.Point, addOrderOf P = 3) ↔
      IsFujiwaraSixTorsionParam r s n :=
  ⟨fun ⟨_, hP⟩ ↦ six_torsion_forward hrs hn0 hnsq hP, six_torsion_backward hrs⟩

end OrderThreeCharacterization

/-! ### Fujiwara's torsion classification via `mazur_torsion` -/

section MazurTorsionClassification

private lemma exists_mem_mazurBicyclicHalves_addEquiv {r s : ℤ} {n : ℕ}
    (hrs : IsRationalCosinePair r s) (hn0 : 0 < n) :
    ∃ m ∈ PaperLib.AlgebraicGeometry.AbelianVariety.mazurBicyclicHalves,
      Nonempty (AddCommGroup.torsion (thetaCongruentCurve r s n).toAffine.Point ≃+
        ZMod 2 × ZMod (2 * m)) := by
  have : (thetaCongruentCurve r s n).IsElliptic := isElliptic_thetaCongruentCurve hrs hn0
  exact (TauCeti.AlgebraicGeometry.AbelianVariety.IsMazurTorsionGroup.not_isAddCyclic_iff
    (PaperLib.AlgebraicGeometry.AbelianVariety.mazur_torsion
      (thetaCongruentCurve r s n))).mp
    (not_isAddCyclic_torsion_thetaCongruentCurve hrs hn0)

private lemma addOrderOf_prod_zmod_zero_one (k : ℕ) :
    addOrderOf ((0, 1) : ZMod 2 × ZMod k) = k := by
  rw [Prod.addOrderOf_mk, addOrderOf_zero, ZMod.addOrderOf_one, Nat.lcm_one_left]

private lemma two_mul_nsmul_prod_zmod_eq_zero (m : ℕ) (x : ZMod 2 × ZMod (2 * m)) :
    (2 * m) • x = 0 := by
  rcases x with ⟨a, b⟩; ext
  · change (2 * m) • a = 0
    rw [mul_nsmul, show (2 : ℕ) • a = 0 from by fin_cases a <;> decide, smul_zero]
  · change (2 * m) • b = 0; rw [nsmul_eq_mul]; simp

private lemma exists_addOrderOf_of_addEquiv_zmod_two_prod {G : Type*} [AddCommGroup G]
    (m : ℕ) (e : AddCommGroup.torsion G ≃+ ZMod 2 × ZMod (2 * m)) (x : ZMod 2 × ZMod (2 * m))
    (k : ℕ) (hx : addOrderOf x = k) : ∃ P : G, addOrderOf P = k :=
  ⟨(e.symm x).1, (AddSubgroup.addOrderOf_coe (e.symm x)).trans ((e.symm.addOrderOf_eq x).trans hx)⟩

private lemma mazurBicyclic_of_order_dvd {r s : ℤ} {n k : ℕ} (hrs : IsRationalCosinePair r s)
    (hn0 : 0 < n) {P : (thetaCongruentCurve r s n).toAffine.Point} (hP : addOrderOf P = k)
    (hk : 0 < k) : ∃ m, (m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) ∧ k ∣ 2 * m ∧
      Nonempty (AddCommGroup.torsion (thetaCongruentCurve r s n).toAffine.Point ≃+
        ZMod 2 × ZMod (2 * m)) := by
  obtain ⟨m, hm, ⟨e⟩⟩ := exists_mem_mazurBicyclicHalves_addEquiv hrs hn0
  rw [PaperLib.AlgebraicGeometry.AbelianVariety.mem_mazurBicyclicHalves] at hm
  let x : AddCommGroup.torsion (thetaCongruentCurve r s n).toAffine.Point :=
    ⟨P, addOrderOf_pos_iff.mp (hP ▸ hk)⟩
  have hx : addOrderOf (e x) = k :=
    (e.addOrderOf_eq x).trans ((AddSubgroup.addOrderOf_coe x).symm.trans hP)
  exact ⟨m, hm, hx ▸ addOrderOf_dvd_of_nsmul_eq_zero (two_mul_nsmul_prod_zmod_eq_zero m (e x)), ⟨e⟩⟩

private lemma card_eq_of_addEquiv_zmod_prod {T : Type*} [AddCommGroup T] {a b : ℕ}
    (h : Nonempty (T ≃+ ZMod 2 × ZMod a)) (h' : Nonempty (T ≃+ ZMod 2 × ZMod b)) : a = b := by
  rcases h, h' with ⟨⟨e⟩, ⟨e'⟩⟩
  have hcard := Nat.card_congr (e.symm.trans e').toEquiv
  simp only [Nat.card_prod, Nat.card_zmod] at hcard; omega

/-- **Fujiwara's `2 × 8` torsion theorem**: for squarefree `n > 0` and rational-cosine pair
`(r, s)`, `T_{n,θ}(ℚ) ≃+ ZMod 2 × ZMod 8` iff `IsFujiwaraEightTorsionParam r s n`. -/
theorem torsion_thetaCongruentCurve_addEquiv_zmod_two_prod_zmod_eight_iff
    {r s : ℤ} {n : ℕ} (hrs : IsRationalCosinePair r s) (hn0 : 0 < n) (hnsq : Squarefree n) :
    Nonempty (AddCommGroup.torsion (thetaCongruentCurve r s n).toAffine.Point ≃+
        ZMod 2 × ZMod 8) ↔ IsFujiwaraEightTorsionParam r s n := by
  rw [← exists_addOrderOf_eq_eight_thetaCongruentCurve_iff hrs hn0 hnsq]
  refine ⟨fun ⟨e⟩ ↦ exists_addOrderOf_of_addEquiv_zmod_two_prod 4 e (0, 1) 8
    (addOrderOf_prod_zmod_zero_one 8), fun ⟨_, hP⟩ ↦ ?_⟩
  obtain ⟨m, hm, hdvd, ⟨e⟩⟩ := mazurBicyclic_of_order_dvd hrs hn0 hP (by decide)
  rcases hm with rfl | rfl | rfl | rfl <;> first | omega | exact ⟨e⟩

/-- **Fujiwara's `2 × 6` torsion theorem**: for squarefree `n > 0` and rational-cosine pair
`(r, s)`, `T_{n,θ}(ℚ) ≃+ ZMod 2 × ZMod 6` iff `IsFujiwaraSixTorsionParam r s n`. -/
theorem torsion_thetaCongruentCurve_addEquiv_zmod_two_prod_zmod_six_iff
    {r s : ℤ} {n : ℕ} (hrs : IsRationalCosinePair r s) (hn0 : 0 < n) (hnsq : Squarefree n) :
    Nonempty (AddCommGroup.torsion (thetaCongruentCurve r s n).toAffine.Point ≃+
        ZMod 2 × ZMod 6) ↔ IsFujiwaraSixTorsionParam r s n := by
  rw [← exists_addOrderOf_eq_three_thetaCongruentCurve_iff hrs hn0 hnsq]
  refine ⟨fun ⟨e⟩ ↦ exists_addOrderOf_of_addEquiv_zmod_two_prod 3 e (0, 2) 3 ?_, fun ⟨_, hP⟩ ↦ ?_⟩
  · have h2 : addOrderOf (2 : ZMod 6) = 3 := by
      simpa using ZMod.addOrderOf_coe (n := 6) 2 (by decide)
    rw [Prod.addOrderOf_mk, addOrderOf_zero, h2, Nat.lcm_one_left]
  · obtain ⟨m, hm, hdvd, ⟨e⟩⟩ := mazurBicyclic_of_order_dvd hrs hn0 hP (by decide)
    rcases hm with rfl | rfl | rfl | rfl <;> first | omega | exact ⟨e⟩

/-- **Fujiwara's `2 × 4` torsion theorem**: for squarefree `n > 0` and rational-cosine pair
`(r, s)`, `T_{n,θ}(ℚ) ≃+ ZMod 2 × ZMod 4` iff `IsFujiwaraFourTorsionParam r s n`. -/
theorem torsion_thetaCongruentCurve_addEquiv_zmod_two_prod_zmod_four_iff
    {r s : ℤ} {n : ℕ} (hrs : IsRationalCosinePair r s) (hn0 : 0 < n) (hnsq : Squarefree n) :
    Nonempty (AddCommGroup.torsion (thetaCongruentCurve r s n).toAffine.Point ≃+
        ZMod 2 × ZMod 4) ↔ IsFujiwaraFourTorsionParam r s n := by
  rw [isFujiwaraFourTorsionParam_iff,
    ← torsion_thetaCongruentCurve_addEquiv_zmod_two_prod_zmod_eight_iff hrs hn0 hnsq,
    ← exists_addOrderOf_eq_four_thetaCongruentCurve_iff hrs hn0 hnsq]
  constructor
  · rintro ⟨e⟩
    exact ⟨fun h8 ↦ by have := card_eq_of_addEquiv_zmod_prod ⟨e⟩ h8; omega,
      exists_addOrderOf_of_addEquiv_zmod_two_prod 2 e (0, 1) 4 (addOrderOf_prod_zmod_zero_one 4)⟩
  · rintro ⟨hne8, _, hP⟩
    obtain ⟨m, hm, hdvd, ⟨e⟩⟩ := mazurBicyclic_of_order_dvd hrs hn0 hP (by decide)
    rcases hm with rfl | rfl | rfl | rfl <;> first | omega | exact ⟨e⟩ | exact absurd ⟨e⟩ hne8

/-- **Fujiwara's `2 × 2` torsion theorem**: for squarefree `n > 0` and rational-cosine pair
`(r, s)`, `T_{n,θ}(ℚ) ≃+ ZMod 2 × ZMod 2` iff none of the `2 × 8`, `2 × 6`, `2 × 4` cases holds. -/
theorem torsion_thetaCongruentCurve_addEquiv_zmod_two_prod_zmod_two_iff
    {r s : ℤ} {n : ℕ} (hrs : IsRationalCosinePair r s) (hn0 : 0 < n) (hnsq : Squarefree n) :
    Nonempty (AddCommGroup.torsion (thetaCongruentCurve r s n).toAffine.Point ≃+
        ZMod 2 × ZMod 2) ↔
      ¬ IsFujiwaraEightTorsionParam r s n ∧ ¬ IsFujiwaraSixTorsionParam r s n ∧
        ¬ IsFujiwaraFourTorsionParam r s n := by
  rw [← torsion_thetaCongruentCurve_addEquiv_zmod_two_prod_zmod_eight_iff hrs hn0 hnsq,
    ← torsion_thetaCongruentCurve_addEquiv_zmod_two_prod_zmod_six_iff hrs hn0 hnsq,
    ← torsion_thetaCongruentCurve_addEquiv_zmod_two_prod_zmod_four_iff hrs hn0 hnsq]
  refine ⟨fun ⟨e2⟩ ↦ ⟨fun h8 ↦ by have := card_eq_of_addEquiv_zmod_prod ⟨e2⟩ h8; omega,
      fun h6 ↦ by have := card_eq_of_addEquiv_zmod_prod ⟨e2⟩ h6; omega,
      fun h4 ↦ by have := card_eq_of_addEquiv_zmod_prod ⟨e2⟩ h4; omega⟩, ?_⟩
  rintro ⟨hne8, hne6, hne4⟩
  obtain ⟨m, hm, ⟨e⟩⟩ := exists_mem_mazurBicyclicHalves_addEquiv hrs hn0
  rw [PaperLib.AlgebraicGeometry.AbelianVariety.mem_mazurBicyclicHalves] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact ⟨e⟩
  · exact absurd ⟨e⟩ hne4
  · exact absurd ⟨e⟩ hne6
  · exact absurd ⟨e⟩ hne8

/-- **Exhaustive rational torsion classification** for `thetaCongruentCurve r s n` when `n > 0` is
squarefree: `AddCommGroup.torsion (thetaCongruentCurve r s n).toAffine.Point` is isomorphic to one
of `ZMod 2 × ZMod 8`, `ZMod 2 × ZMod 6`, `ZMod 2 × ZMod 4`, or `ZMod 2 × ZMod 2`. -/
theorem torsion_thetaCongruentCurve_classification {r s : ℤ} {n : ℕ}
    (hrs : IsRationalCosinePair r s) (hn0 : 0 < n) (hnsq : Squarefree n) :
    Nonempty (AddCommGroup.torsion (thetaCongruentCurve r s n).toAffine.Point ≃+
        ZMod 2 × ZMod 8) ∨
      Nonempty (AddCommGroup.torsion (thetaCongruentCurve r s n).toAffine.Point ≃+
        ZMod 2 × ZMod 6) ∨
      Nonempty (AddCommGroup.torsion (thetaCongruentCurve r s n).toAffine.Point ≃+
        ZMod 2 × ZMod 4) ∨
      Nonempty (AddCommGroup.torsion (thetaCongruentCurve r s n).toAffine.Point ≃+
        ZMod 2 × ZMod 2) := by
  by_cases h8 : IsFujiwaraEightTorsionParam r s n
  · exact Or.inl
      ((torsion_thetaCongruentCurve_addEquiv_zmod_two_prod_zmod_eight_iff hrs hn0 hnsq).mpr h8)
  by_cases h6 : IsFujiwaraSixTorsionParam r s n
  · exact Or.inr (Or.inl
      ((torsion_thetaCongruentCurve_addEquiv_zmod_two_prod_zmod_six_iff hrs hn0 hnsq).mpr h6))
  by_cases h4 : IsFujiwaraFourTorsionParam r s n
  · exact Or.inr (Or.inr (Or.inl
      ((torsion_thetaCongruentCurve_addEquiv_zmod_two_prod_zmod_four_iff hrs hn0 hnsq).mpr h4)))
  exact Or.inr (Or.inr (Or.inr
    ((torsion_thetaCongruentCurve_addEquiv_zmod_two_prod_zmod_two_iff hrs hn0 hnsq).mpr
      ⟨h8, h6, h4⟩)))

/-- For squarefree `n ∉ {1, 2, 3, 6}`, the rational torsion subgroup of
`thetaCongruentCurve r s n` is isomorphic to `ZMod 2 × ZMod 2`. -/
theorem torsion_thetaCongruentCurve_addEquiv_zmod_two_prod_zmod_two_of_not_mem
    {r s : ℤ} {n : ℕ} (hrs : IsRationalCosinePair r s) (hn0 : 0 < n) (hnsq : Squarefree n)
    (hn : n ∉ ({1, 2, 3, 6} : Finset ℕ)) :
    Nonempty (AddCommGroup.torsion (thetaCongruentCurve r s n).toAffine.Point ≃+
      ZMod 2 × ZMod 2) := by
  have hn_ne : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 3 ∧ n ≠ 6 := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn; tauto
  exact (torsion_thetaCongruentCurve_addEquiv_zmod_two_prod_zmod_two_iff hrs hn0 hnsq).mpr
    ⟨by rintro ⟨_, _, _, _, _, _, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;> tauto,
     by rintro ⟨_, _, _, _, _, ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;> tauto,
     by rintro ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;> tauto⟩

/-- For squarefree `n ∉ {1, 2, 3, 6}`, every rational torsion point on
`thetaCongruentCurve r s n` satisfies `2 • P = 0`. -/
theorem two_nsmul_eq_zero_of_torsion_thetaCongruentCurve_of_not_mem
    {r s : ℤ} {n : ℕ} (hrs : IsRationalCosinePair r s) (hn0 : 0 < n) (hnsq : Squarefree n)
    (hn : n ∉ ({1, 2, 3, 6} : Finset ℕ))
    {P : (thetaCongruentCurve r s n).toAffine.Point} (hP : IsOfFinAddOrder P) :
    2 • P = 0 := by
  obtain ⟨e⟩ :=
    torsion_thetaCongruentCurve_addEquiv_zmod_two_prod_zmod_two_of_not_mem hrs hn0 hnsq hn
  have h2e : (2 * 1) • e ⟨P, hP⟩ = 0 := two_mul_nsmul_prod_zmod_eq_zero 1 (e ⟨P, hP⟩)
  rw [mul_one, ← map_nsmul] at h2e
  exact congrArg Subtype.val (e.injective (h2e.trans (map_zero e).symm))

end MazurTorsionClassification

/-! ### Fujiwara's positive-rank criterion for squarefree `n ∉ {1, 2, 3, 6}` -/

section PositiveRankCriterion

/-- **Fujiwara's positive-rank criterion**: for any rational-cosine pair `(r, s)` and squarefree
positive integer `n ∉ {1, 2, 3, 6}`, `n` is `θ`-congruent over `ℚ` if and only if
`0 < Module.finrank ℤ (thetaCongruentCurve r s n).toAffine.Point`. -/
theorem isThetaCongruentOver_rat_iff_pos_finrank
    {r s : ℤ} {n : ℕ} (hrs : IsRationalCosinePair r s) (hn0 : 0 < n) (hnsq : Squarefree n)
    (hn : n ∉ ({1, 2, 3, 6} : Finset ℕ)) :
    IsThetaCongruentOver ℚ r s n ↔
      0 < Module.finrank ℤ (thetaCongruentCurve r s n).toAffine.Point := by
  have : (thetaCongruentCurve r s n).IsElliptic := isElliptic_thetaCongruentCurve hrs hn0
  rw [isThetaCongruentOver_rat_iff_exists_order_gt_two hrs hn0]
  obtain ⟨e⟩ :=
    TauCeti.AlgebraicGeometry.AbelianVariety.nonempty_addEquiv_fin_finrank_prod_torsion_point
      (thetaCongruentCurve r s n)
  obtain ⟨eTor⟩ :=
    torsion_thetaCongruentCurve_addEquiv_zmod_two_prod_zmod_two_of_not_mem hrs hn0 hnsq hn
  have : Finite (AddCommGroup.torsion (thetaCongruentCurve r s n).toAffine.Point) :=
    Finite.of_equiv _ eTor.symm.toEquiv
  constructor
  · rintro ⟨P, hP⟩
    have hinf : ¬ IsOfFinAddOrder P := hP.elim id fun hgt ↦ by
      have hle := addOrderOf_le_of_nsmul_eq_zero zero_lt_two
        (two_nsmul_eq_zero_of_torsion_thetaCongruentCurve_of_not_mem hrs hn0 hnsq hn
          (addOrderOf_pos_iff.mp (by omega : 0 < addOrderOf P)))
      omega
    by_contra hrk0
    have hrk : Module.finrank ℤ (thetaCongruentCurve r s n).toAffine.Point = 0 := by omega
    obtain ⟨k, hk0, hk⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (isOfFinAddOrder_of_finite (e P).2)
    refine hinf (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨k, hk0, e.injective ?_⟩)
    rw [map_nsmul, map_zero]
    exact Prod.ext (funext fun i ↦ absurd (hrk ▸ i.2 : i.1 < 0) (Nat.not_lt_zero _)) hk
  · intro hr_pos
    let v1 : (Fin (Module.finrank ℤ (thetaCongruentCurve r s n).toAffine.Point) → ℤ) ×
        AddCommGroup.torsion (thetaCongruentCurve r s n).toAffine.Point := (fun _ ↦ 1, 0)
    refine ⟨e.symm v1, Or.inl fun hfin ↦ ?_⟩
    obtain ⟨k, hk0, hkP⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
    have hk_prod : k • v1 = 0 := by have h := congrArg e hkP; simpa [v1] using h
    have hk_fst : k • (1 : ℤ) = 0 := congrFun (congrArg Prod.fst hk_prod) ⟨0, hr_pos⟩
    simp only [nsmul_eq_mul, mul_one, Nat.cast_eq_zero] at hk_fst; omega

end PositiveRankCriterion

/-! ### Counterexamples for the printed `(1)(i)` exponent typo `(a - b)^4` vs `(a^2 - b^2)^4` -/

section Counterexamples

private lemma mul_eq_two_of_eight_mul_pow_four {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hr : (128 : ℤ) = 8 * (a : ℤ) ^ 4 * b ^ 4) : (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by
  have h : ((a : ℤ) * b) ^ 4 = 16 := mul_left_cancel₀ (by norm_num : (8 : ℤ) ≠ 0) <| by
    rw [show 8 * ((a : ℤ) * b) ^ 4 = 8 * (a : ℤ) ^ 4 * b ^ 4 by ring, ← hr]; norm_num
  have hab_pos : 0 < a * b := Nat.mul_pos ha hb
  have hab_lt : a * b < 3 := by
    by_contra hge; push Not at hge
    linarith [pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hge : (3 : ℤ) ≤ a * b) 4]
  have hab2 : a * b = 2 := (by omega : a * b = 1 ∨ a * b = 2).elim
    (fun h1 ↦ by rw [show ((a : ℤ) * b) = 1 by exact_mod_cast h1] at h; norm_num at h) id
  have : a ≤ 2 := Nat.le_of_dvd (by decide) ⟨b, hab2.symm⟩
  have : b ≤ 2 := Nat.le_of_dvd (by decide) ⟨a, by linarith⟩
  interval_cases a <;> interval_cases b <;> omega

/-- Explicit counterexample (in Lean with standard axioms) to the printed `(a - b)^4` exponent
in Fujiwara's `(1)(i)` condition: `(r, s, n, a, b) = (128, 127, 1, 2, 1)` satisfies
`IsRationalCosinePair 128 127` and all printed conditions (`r = 8 a^4 b^4`, `r - s = (a - b)^4`,
`b < a < (1 + √2) b`, `Nat.Coprime a b`, `¬ (a ≡ b [MOD 2])`), yet `E_{1,θ}(ℚ)` has no rational
point of order `8`, so `T_{1,θ}(ℚ)` is not isomorphic to `ZMod 2 × ZMod 8`. -/
theorem exists_counterexample_fujiwara_eightTorsion_printed :
    ∃ (r s : ℤ) (n a b : ℕ),
      IsRationalCosinePair r s ∧ 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧ ¬ (a ≡ b [MOD 2]) ∧
        n = 1 ∧ r = 8 * (a : ℤ) ^ 4 * (b : ℤ) ^ 4 ∧
        r - s = ((a : ℤ) - (b : ℤ)) ^ 4 ∧ b < a ∧ (a : ℝ) < (1 + Real.sqrt 2) * (b : ℝ) ∧
        ¬ Nonempty (AddCommGroup.torsion (thetaCongruentCurve r s n).toAffine.Point ≃+
          ZMod 2 × ZMod 8) := by
  have hrs : IsRationalCosinePair 128 127 :=
    isRationalCosinePair_iff.mpr ⟨by norm_num, by norm_num, ⟨1, -1, by norm_num⟩⟩
  refine ⟨128, 127, 1, 2, 1, hrs, by decide, by decide, by decide, by decide, rfl, by norm_num,
    by norm_num, by decide, (real_lt_one_add_sqrt_two_mul_iff (by decide)).mpr (by norm_num), ?_⟩
  rintro ⟨e⟩
  obtain ⟨P, hP⟩ := exists_addOrderOf_of_addEquiv_zmod_two_prod 4 e (0, 1) 8
    (addOrderOf_prod_zmod_zero_one 8)
  obtain ⟨a, b, ha, hb, _, _, ⟨_, hr_eq, hrs_eq, _, _⟩ | ⟨h2, _⟩⟩ :=
    isFujiwaraEightTorsionParam_iff.mp ((exists_addOrderOf_eq_eight_thetaCongruentCurve_iff hrs
      (by decide) squarefree_one).mp ⟨P, hP⟩)
  · rcases mul_eq_two_of_eight_mul_pow_four ha hb hr_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      norm_num at hrs_eq
  · exact absurd h2 (by decide)

/-- Converse sharpness witness for the printed `(a - b)^4` exponent typo: `(r, s, n) = (128, 47, 1)`
satisfies `IsRationalCosinePair 128 47` and `T_{1,θ}(ℚ) ≃+ ZMod 2 × ZMod 8` (via
`(a, b) = (2, 1)` with `r - s = (2^2 - 1^2)^4 = 81`), yet fails the printed condition
`r - s = (a - b)^4`. -/
theorem exists_counterexample_fujiwara_eightTorsion_printed_missed :
    ∃ (r s : ℤ) (n : ℕ),
      IsRationalCosinePair r s ∧ 0 < n ∧ Squarefree n ∧
        Nonempty (AddCommGroup.torsion (thetaCongruentCurve r s n).toAffine.Point ≃+
          ZMod 2 × ZMod 8) ∧
        ¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧ ¬ (a ≡ b [MOD 2]) ∧
          n = 1 ∧ r = 8 * (a : ℤ) ^ 4 * (b : ℤ) ^ 4 ∧ r - s = ((a : ℤ) - (b : ℤ)) ^ 4 := by
  have hrs : IsRationalCosinePair 128 47 :=
    isRationalCosinePair_iff.mpr ⟨by norm_num, by norm_num, ⟨18, -49, by norm_num⟩⟩
  have h8 : IsFujiwaraEightTorsionParam 128 47 1 := isFujiwaraEightTorsionParam_iff.mpr
    ⟨2, 1, by decide, by decide, by decide, by decide, Or.inl ⟨rfl, by norm_num, by norm_num,
      (real_lt_one_add_sqrt_two_mul_iff (by decide)).mpr (by norm_num), by decide⟩⟩
  refine ⟨128, 47, 1, hrs, by decide, squarefree_one,
    (torsion_thetaCongruentCurve_addEquiv_zmod_two_prod_zmod_eight_iff hrs (by decide)
      squarefree_one).mpr h8, ?_⟩
  rintro ⟨a, b, ha, hb, _, _, _, hr_eq, hrs_eq⟩
  rcases mul_eq_two_of_eight_mul_pow_four ha hb hr_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    norm_num at hrs_eq

end Counterexamples

end Papers.arxiv_1412_3258
