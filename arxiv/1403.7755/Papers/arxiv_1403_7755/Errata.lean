module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liqi Wang, Shixin Zhu, "On the Construction
   of Optimal Asymmetric Quantum Codes", arXiv:1403.7755 (v1), https://arxiv.org/abs/1403.7755.
   Original paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Counterexamples for Compiled Statement Discrepancies in `arXiv:1403.7755v1`

This module formalizes concrete counterexamples documenting two mathematical discrepancies in the
compiled source `main.tex` (`arXiv:1403.7755v1`), corresponding to
`Papers/arxiv-1403.7755/README.md` (`## Formalization Notes`):

1. **Multiplicative order `r` in Section 4.1 and Lemma 4.1 (`main.tex:178, 180-184`)**:
   The text defines `r = (q + 1) / Nat.gcd v (q - 1)` for `v ∈ {1, …, q}` alongside
   `η = ω ^ (v * (q - 1))`, where `ω` is a primitive element of `𝔽_{q^2}`. For `q = 9, v = 4`,
   `Nat.gcd 4 8 = 4` does not divide `q + 1 = 10`; for `q = 11, v = 3`,
   `(q + 1) / Nat.gcd v (q - 1) = 12`, whereas the actual multiplicative order of
   `η = ω ^ 30` in `𝔽_{121}^×` is `(q + 1) / Nat.gcd v (q + 1) = 4 ≠ 12`. Since any primitive
   `12 * 10`-th root of unity `δ` satisfies `orderOf (δ ^ 10) = 12`, whereas `η ^ 4 = 1` forces
   `δ ^ 40 = 1`, no primitive `120`-th root of unity `δ` satisfies `δ ^ 10 = η` (and
   `η ^ 10 ≠ 1`).
2. **Upper bound misprint in the proof of Theorem 4.9 (`main.tex:264`)**:
   In the proof of Theorem 4.9 (`q ≡ 1 (mod 4)`, `n = 2 * λ * (q + 1)`), the range of `s` is
   written as `1 ≤ t ≤ s ≤ (q - 1) / 2 + λ` instead of `1 ≤ t ≤ s ≤ (q - 1) / 2 + 2 * λ` from
   Lemma 4.8 (`main.tex:258`) and Theorem 4.9 (`main.tex:260`). For `q = 9, λ = 1`, `s = 6` lies
   in the theorem's range `[1, 6]` (`n = 20`) but violates `s ≤ 5`.

## Main declarations

* `Papers.«arxiv-1403.7755».errata_section_4_1_not_dvd_q9_v4`: for `q = 9, v = 4`,
  `¬ Nat.gcd 4 (9 - 1) ∣ (9 + 1)`.
* `Papers.«arxiv-1403.7755».errata_section_4_1_order_mismatch_q11_v3`: for `q = 11, v = 3` and any
  primitive element `ω` of a field `F` of cardinality `121`, `(11 + 1) / Nat.gcd 3 (11 - 1) = 12`
  while `orderOf (ω ^ (3 * (11 - 1))) = 4` and `(ω ^ (3 * (11 - 1))) ^ 10 ≠ 1`.
* `Papers.«arxiv-1403.7755».errata_theorem_4_9_proof_upper_bound_q9`: for `q = 9, λ = 1`,
  `(9 - 1) / 2 + λ = 5 < 6 = (9 - 1) / 2 + 2 * λ`.

## Source correspondence

* `main.tex` (`arXiv:1403.7755v1`), lines `178`, `180-184`, `264`.
-/

public section

namespace Papers.arxiv_1403_7755

/-- For `q = 9` and `v = 4 ∈ {1, …, 9}`, `Nat.gcd v (q - 1) = 4` does not divide `q + 1 = 10`,
so `(q + 1) / Nat.gcd v (q - 1)` is not an exact integer quotient. -/
theorem errata_section_4_1_not_dvd_q9_v4 :
    ¬ Nat.gcd 4 (9 - 1) ∣ (9 + 1) := by
  decide

/-- For `q = 11`, `v = 3 ∈ {1, …, 11}`, and any primitive element `ω` of a finite field `F` of
cardinality `11 ^ 2 = 121`, the paper's expression `(q + 1) / Nat.gcd v (q - 1)` evaluates to
`12`, whereas the actual multiplicative order of `η = ω ^ (v * (q - 1)) = ω ^ 30` is `4`,
`η ^ 10 ≠ 1` (with `λ = (q + 1) / 12 = 1` and `n = λ * (q - 1) = 10`), and no primitive
`12 * 10`-th root `δ` in any extension field `K` satisfies `δ ^ 10 = (η : K)`. -/
theorem errata_section_4_1_order_mismatch_q11_v3 {F K : Type*} [Field F]
    [Field K] [Algebra F K] (hF : Nat.card F = 11 ^ 2) {ω : F}
    (hω : IsPrimitiveRoot ω (Nat.card F - 1)) :
    (11 + 1) / Nat.gcd 3 (11 - 1) = 12 ∧
      (11 + 1) / Nat.gcd 3 (11 + 1) = 4 ∧
      orderOf (ω ^ (3 * (11 - 1))) = 4 ∧
      (ω ^ (3 * (11 - 1))) ^ (((11 + 1) / 12) * (11 - 1)) ≠ 1 ∧
      ∀ δ : K, IsPrimitiveRoot δ (12 * 10) → δ ^ 10 ≠ algebraMap F K (ω ^ (3 * (11 - 1))) := by
  rw [hF] at hω
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · have h30 : 3 * (11 - 1) = 30 := by decide
    rw [h30, orderOf_eq_iff (by decide)]
    refine ⟨?_, fun m hm hpos ↦ ?_⟩
    · rw [← pow_mul]
      have h120 : 30 * 4 = 11 ^ 2 - 1 := by decide
      rw [h120]
      exact hω.pow_eq_one
    · intro hm1
      rw [← pow_mul] at hm1
      have hdvd := hω.dvd_of_pow_eq_one (30 * m) hm1
      have h120 : 11 ^ 2 - 1 = 120 := by decide
      rw [h120] at hdvd
      omega
  · have h120 : 11 ^ 2 - 1 = 120 := by decide
    have hpow : (ω ^ (3 * (11 - 1))) ^ (((11 + 1) / 12) * (11 - 1)) = ω ^ 300 := by
      rw [← pow_mul]
    rw [hpow]
    intro h1
    have hdvd := hω.dvd_of_pow_eq_one 300 h1
    rw [h120] at hdvd
    exact absurd hdvd (by decide)
  · intro δ hδ hδ10
    have h4 : (δ ^ 10) ^ 4 = 1 := by
      rw [hδ10, ← map_pow, ← pow_mul]
      have h120 : 3 * (11 - 1) * 4 = 11 ^ 2 - 1 := by decide
      rw [h120, hω.pow_eq_one, map_one]
    rw [← pow_mul] at h4
    have hdvd := hδ.dvd_of_pow_eq_one (10 * 4) h4
    exact absurd hdvd (by decide)

/-- In Theorem 4.9 (`q = 9 ≡ 1 (mod 4)`, odd divisor `λ = 1` of `q - 1 = 8`, length
`n = 2 * λ * (q + 1) = 20`), the valid upper bound for `s` is `(q - 1) / 2 + 2 * λ = 6`,
strictly exceeding the misprinted bound `(q - 1) / 2 + λ = 5` in `main.tex:264`. -/
theorem errata_theorem_4_9_proof_upper_bound_q9 :
    (9 - 1) / 2 + 1 = 5 ∧ (9 - 1) / 2 + 2 * 1 = 6 ∧ 6 < 2 * 1 * (9 + 1) := by
  decide

end Papers.arxiv_1403_7755
