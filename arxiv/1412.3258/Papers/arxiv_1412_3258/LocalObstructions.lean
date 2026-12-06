module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali S. Janfada and Sajad Salami,
"On $\theta$-congruent numbers on real quadratic number fields", arXiv:1412.3258 (v1),
https://arxiv.org/abs/1412.3258. Original paper copyright (c) 2014 the author(s), licensed
under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Papers.arxiv_1412_3258.Defs

/-!
# Prime-Local Hilbert-Symbol Obstructions for Quadratic θ-Triangles

This module formalizes the prime-local conic and Hilbert-symbol obstruction criteria ruling out
quadratic `(ℚ(√m), θ, n)`-triangles of Types 2, 3, and 4 (`arXiv:1412.3258v1`), together with
self-contained counterexamples on `Real.ratSqrtSubfield m` illustrating the two statement
adjustments required at `p = 2` and for Type 2 triangles:

1. **Prime-local Hilbert-symbol obstruction (`IsPrimeLocalObstruction`)**:
   explicit dyadic (`p = 2`) modulo-`4`/`8` and odd-prime (`p % 4 = 1`, `p % 4 = 3`)
   Legendre-symbol conditions characterizing `(p ^ α * a, p ^ β * b)_p = -1` for
   `α, β ∈ {0, 1}` and `gcd(p, a * b) = 1`, along with symmetry under swapping `(α, a)` and
   `(β, b)`.
2. **Rational diagonal ternary quadratic obstruction
   (`eq_zero_of_sq_eq_add_of_isPrimeLocalObstruction`)**: elementary descent and
   congruence proof that `z ^ 2 = (p ^ α * a) * x ^ 2 + (p ^ β * b) * y ^ 2` admits only the
   trivial solution `(0, 0, 0)` over `ℚ` under `IsPrimeLocalObstruction p α β a b`.
3. **Obstructions to Type 2, Type 3, and Type 4 `(ℚ(√m), θ, n)`-triangles**: nonexistence of Type 2
   triangles when `(m, sqf(m * A)) = (p ^ α * a, p ^ β * b)` satisfies
   `IsPrimeLocalObstruction p α β a b`, and nonexistence of Type 3 and Type 4 triangles directly on
   `(m, B) = (p ^ α * a, p ^ β * b)` and `(m, C) = (p ^ α * a, p ^ β * b)` via the
   Brahmagupta–Fibonacci identity derived from `2 * r * (r - s) + 2 * r * (r + s) = (2 * r) ^ 2`,
   together with odd-prime corollaries matching the printed odd-prime conditions for Types 3 and 4.
4. **Counterexamples to the unadjusted conditions**: explicit quadratic `θ`-triangles over
   `Real.ratSqrtSubfield m` showing that Type 2 requires `(m, sqf(m * A))` rather than `(m, A)`
   (both at `p = 2` and at `p = 3`) and that Types 3 and 4 at `(m, B) = (15, 10)` and
   `(m, C) = (15, 10)` require the corrected dyadic `(α, β) = (0, 1)` residue table.

## Main declarations

* `exists_pos_mul_eq_sqfreeCore_mul_sq`: multiplicative square-free core factorization
  `m * k = sqfreeCore (m * sqfreeCore k) * t ^ 2` with `0 < t` for `0 < m` and `0 < k`.
* `IsPrimeLocalObstruction`, `isPrimeLocalObstruction_def`,
  `isPrimeLocalObstruction_iff`, `IsPrimeLocalObstruction.symm`:
  prime-local Hilbert-symbol obstruction predicate and its symmetry.
* `eq_zero_of_sq_eq_add_of_isPrimeLocalObstruction`: triviality of rational
  solutions to `z ^ 2 = (p ^ α * a) * x ^ 2 + (p ^ β * b) * y ^ 2` under a prime-local obstruction.
* `not_exists_isThetaTriangleType2_of_isPrimeLocalObstruction`,
  `not_exists_isThetaTriangleType3_of_isPrimeLocalObstruction`,
  `not_exists_isThetaTriangleType4_of_isPrimeLocalObstruction`,
  `not_exists_isThetaTriangleType3_of_odd_prime`,
  `not_exists_isThetaTriangleType4_of_odd_prime`: local nonexistence criteria for
  Type 2, Type 3, and Type 4 `(ℚ(√m), θ, n)`-triangles.
* `exists_counterexample_prop13_type2_two`,
  `exists_counterexample_prop13_type2_odd`,
  `exists_counterexample_prop13_type3_two`,
  `exists_counterexample_prop13_type4_two`: explicit counterexamples demonstrating
  sharpness of the adjusted Type 2 coefficient pair and dyadic residue table.

## Source correspondence

`main.tex` (`arXiv:1412.3258v1`):

* Proposition 1.3 (`\label{L1}`, lines 153–179): `IsPrimeLocalObstruction`,
  `not_exists_isThetaTriangleType2_of_isPrimeLocalObstruction`,
  `not_exists_isThetaTriangleType3_of_isPrimeLocalObstruction`,
  `not_exists_isThetaTriangleType4_of_isPrimeLocalObstruction`,
  `not_exists_isThetaTriangleType3_of_odd_prime`,
  `not_exists_isThetaTriangleType4_of_odd_prime`.
* Proof of Proposition 1.3 (`\label{eq1}`–`\label{eq3}`, lines 411–449):
  `exists_pos_mul_eq_sqfreeCore_mul_sq`,
  `eq_zero_of_sq_eq_add_of_isPrimeLocalObstruction`.

## Formalization notes

1. **Dyadic (`p = 2`) residue list in Proposition 1.3(1) (`\label{L1}`, lines 162–165) and its
   proof (lines 436–439)**: for odd integers `a, b`, the `2`-adic Hilbert symbol
   `(2 ^ α * a, 2 ^ β * b)_2` equals `-1` at `(α, β) = (0, 1)` precisely when `(a % 8, b % 8)` lies
   in `{(3, 1), (3, 5), (5, 1), (5, 3), (5, 5), (5, 7), (7, 3), (7, 7)}` (the printed list
   `{(3, 1), (3, 5), (7, 5), (7, 7)}` omits the `a ≡ 5 (mod 8)` pairs and lists `(7, 5)` in place
   of `(7, 3)`), and by symmetry at `(α, β) = (1, 0)` precisely when `(a % 8, b % 8)` lies in
   `{(1, 3), (1, 5), (3, 5), (3, 7), (5, 3), (5, 5), (7, 5), (7, 7)}` (the printed list has
   `(5, 7), (7, 3)` in place of `(5, 5), (7, 5)`). At `(m, B) = (15, 10)` and `(m, C) = (15, 10)`,
   where `(a % 8, b % 8) = (7, 5)`, explicit Type 3 and Type 4 triangles exist
   (`exists_counterexample_prop13_type3_two`, `exists_counterexample_prop13_type4_two`).
2. **Type 2 coefficient pair in Proposition 1.3 (`\label{L1}`, lines 156–158 and `\label{eq1}`,
   lines 415–417, 429–431)**: a Type 2 `(ℚ(√m), θ, n)`-triangle reduces to Equation (3.1),
   `z ^ 2 = m * x ^ 2 + m * (r ^ 2 - s ^ 2) * y ^ 2`, whose square-free coefficient pair is
   `(m, sqf(m * A))` with `A = sqf(r ^ 2 - s ^ 2)` rather than `(m, A)`. Because
   `(m, m * A)_p = (-1, m)_p * (m, A)_p`, testing `(m, A)` omits the factor `(-1, m)_p` (witnessed
   at `p = 2` by `exists_counterexample_prop13_type2_two` and at `p = 3` by
   `exists_counterexample_prop13_type2_odd`). For Types 3 and 4 (Equations (3.2) and (3.3)), the
   relation `2 * r * (r - s) + 2 * r * (r + s) = (2 * r) ^ 2` implies `(B, C)_p = 1`, so
   `(B, m * C)_p = (m, B)_p` and `(C, m * B)_p = (m, C)_p`; thus the obstruction holds directly on
   `(m, B)` and `(m, C)` (and verbatim as printed for odd primes in Conditions (2) and (3)).
-/

public section

namespace Papers.arxiv_1412_3258

open PaperLib.Nat

/-- For positive natural numbers `m` and `k`, the product `m * k` factors as
`sqfreeCore (m * sqfreeCore k) * t ^ 2` for some positive natural number `t`. -/
theorem exists_pos_mul_eq_sqfreeCore_mul_sq {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    ∃ t : ℕ, 0 < t ∧ m * k = sqfreeCore (m * sqfreeCore k) * t ^ 2 := by
  let c := m * (sqfreeCore k)
  have hc : 0 < c := Nat.mul_pos hm (sqfreeCore_pos k)
  refine ⟨(sqfreeRoot c) * (sqfreeRoot k), Nat.mul_pos (sqfreeRoot_pos hc) (sqfreeRoot_pos hk),
    ?_⟩
  calc m * k
    _ = m * (((sqfreeRoot k)) ^ 2 * (sqfreeCore k)) := by rw [sqfreeRoot_sq_mul_sqfreeCore]
    _ = c * ((sqfreeRoot k)) ^ 2 := by ring
    _ = (((sqfreeRoot c)) ^ 2 * (sqfreeCore c)) * ((sqfreeRoot k)) ^ 2 := by
        rw [sqfreeRoot_sq_mul_sqfreeCore]
    _ = (sqfreeCore c) * ((sqfreeRoot c) * (sqfreeRoot k)) ^ 2 := by ring

open WeierstrassCurve

/-! ### Prime-Local Hilbert-Symbol Obstruction Predicate -/

/-- Prime-local Hilbert-symbol obstruction predicate characterizing `(p ^ α * a, p ^ β * b)_p = -1`
for a prime `p`, exponents `α, β ∈ {0, 1}`, and natural numbers `a, b` coprime to `p`. -/
def IsPrimeLocalObstruction (p α β a b : ℕ) [Fact p.Prime] : Prop :=
  (p = 2 ∧
    ((α = 0 ∧ β = 0 ∧ a % 4 = 3 ∧ b % 4 = 3) ∨
      (α = 0 ∧ β = 1 ∧ (a % 8, b % 8) ∈
        ({(3, 1), (3, 5), (5, 1), (5, 3), (5, 5), (5, 7), (7, 3), (7, 7)} : Finset (ℕ × ℕ))) ∨
      (α = 1 ∧ β = 0 ∧ (a % 8, b % 8) ∈
        ({(1, 3), (1, 5), (3, 5), (3, 7), (5, 3), (5, 5), (7, 5), (7, 7)} : Finset (ℕ × ℕ))) ∨
      (α = 1 ∧ β = 1 ∧ (a % 8, b % 8) ∈
        ({(1, 3), (1, 5), (3, 1), (3, 3), (5, 1), (5, 7), (7, 5), (7, 7)} : Finset (ℕ × ℕ))))) ∨
  (p % 4 = 1 ∧
    ((α = 0 ∧ β = 1 ∧ legendreSym p (a : ℤ) = -1) ∨
      (α = 1 ∧ β = 0 ∧ legendreSym p (b : ℤ) = -1) ∨
      (α = 1 ∧ β = 1 ∧ legendreSym p (a : ℤ) * legendreSym p (b : ℤ) = -1))) ∨
  (p % 4 = 3 ∧
    ((α = 0 ∧ β = 1 ∧ legendreSym p (a : ℤ) = -1) ∨
      (α = 1 ∧ β = 0 ∧ legendreSym p (b : ℤ) = -1) ∨
      (α = 1 ∧ β = 1 ∧ legendreSym p (a : ℤ) * legendreSym p (b : ℤ) = 1)))

/-- Definitional unfolding of `IsPrimeLocalObstruction`. -/
theorem isPrimeLocalObstruction_def (p α β a b : ℕ) [Fact p.Prime] :
    IsPrimeLocalObstruction p α β a b ↔
      (p = 2 ∧
        ((α = 0 ∧ β = 0 ∧ a % 4 = 3 ∧ b % 4 = 3) ∨
          (α = 0 ∧ β = 1 ∧ (a % 8, b % 8) ∈
            ({(3, 1), (3, 5), (5, 1), (5, 3), (5, 5), (5, 7), (7, 3), (7, 7)} :
              Finset (ℕ × ℕ))) ∨
          (α = 1 ∧ β = 0 ∧ (a % 8, b % 8) ∈
            ({(1, 3), (1, 5), (3, 5), (3, 7), (5, 3), (5, 5), (7, 5), (7, 7)} :
              Finset (ℕ × ℕ))) ∨
          (α = 1 ∧ β = 1 ∧ (a % 8, b % 8) ∈
            ({(1, 3), (1, 5), (3, 1), (3, 3), (5, 1), (5, 7), (7, 5), (7, 7)} :
              Finset (ℕ × ℕ))))) ∨
      (p % 4 = 1 ∧
        ((α = 0 ∧ β = 1 ∧ legendreSym p (a : ℤ) = -1) ∨
          (α = 1 ∧ β = 0 ∧ legendreSym p (b : ℤ) = -1) ∨
          (α = 1 ∧ β = 1 ∧ legendreSym p (a : ℤ) * legendreSym p (b : ℤ) = -1))) ∨
      (p % 4 = 3 ∧
        ((α = 0 ∧ β = 1 ∧ legendreSym p (a : ℤ) = -1) ∨
          (α = 1 ∧ β = 0 ∧ legendreSym p (b : ℤ) = -1) ∨
          (α = 1 ∧ β = 1 ∧ legendreSym p (a : ℤ) * legendreSym p (b : ℤ) = 1))) := by
  rfl

/-- Simp/grind characterization of `IsPrimeLocalObstruction`. -/
@[simp, grind =]
theorem isPrimeLocalObstruction_iff {p α β a b : ℕ} [Fact p.Prime] :
    IsPrimeLocalObstruction p α β a b ↔
      (p = 2 ∧
        ((α = 0 ∧ β = 0 ∧ a % 4 = 3 ∧ b % 4 = 3) ∨
          (α = 0 ∧ β = 1 ∧ (a % 8, b % 8) ∈
            ({(3, 1), (3, 5), (5, 1), (5, 3), (5, 5), (5, 7), (7, 3), (7, 7)} :
              Finset (ℕ × ℕ))) ∨
          (α = 1 ∧ β = 0 ∧ (a % 8, b % 8) ∈
            ({(1, 3), (1, 5), (3, 5), (3, 7), (5, 3), (5, 5), (7, 5), (7, 7)} :
              Finset (ℕ × ℕ))) ∨
          (α = 1 ∧ β = 1 ∧ (a % 8, b % 8) ∈
            ({(1, 3), (1, 5), (3, 1), (3, 3), (5, 1), (5, 7), (7, 5), (7, 7)} :
              Finset (ℕ × ℕ))))) ∨
      (p % 4 = 1 ∧
        ((α = 0 ∧ β = 1 ∧ legendreSym p (a : ℤ) = -1) ∨
          (α = 1 ∧ β = 0 ∧ legendreSym p (b : ℤ) = -1) ∨
          (α = 1 ∧ β = 1 ∧ legendreSym p (a : ℤ) * legendreSym p (b : ℤ) = -1))) ∨
      (p % 4 = 3 ∧
        ((α = 0 ∧ β = 1 ∧ legendreSym p (a : ℤ) = -1) ∨
          (α = 1 ∧ β = 0 ∧ legendreSym p (b : ℤ) = -1) ∨
          (α = 1 ∧ β = 1 ∧ legendreSym p (a : ℤ) * legendreSym p (b : ℤ) = 1))) := by
  rfl

/-- Swapping `(α, a)` and `(β, b)` preserves `IsPrimeLocalObstruction`. -/
theorem IsPrimeLocalObstruction.symm {p α β a b : ℕ} [Fact p.Prime]
    (h : IsPrimeLocalObstruction p α β a b) :
    IsPrimeLocalObstruction p β α b a := by
  rw [isPrimeLocalObstruction_iff] at h ⊢
  rcases h with ⟨hp2, h2⟩ | ⟨hp1, h1⟩ | ⟨hp3, h3⟩
  · refine Or.inl ⟨hp2, ?_⟩
    rcases h2 with ⟨rfl, rfl, ha, hb⟩ | ⟨rfl, rfl, hmem⟩ | ⟨rfl, rfl, hmem⟩ | ⟨rfl, rfl, hmem⟩
    · exact Or.inl ⟨rfl, rfl, hb, ha⟩
    · refine Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ?_⟩))
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem ⊢; tauto
    · refine Or.inr (Or.inl ⟨rfl, rfl, ?_⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem ⊢; tauto
    · refine Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ?_⟩))
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem ⊢; tauto
  · refine Or.inr (Or.inl ⟨hp1, ?_⟩)
    rcases h1 with ⟨rfl, rfl, ha⟩ | ⟨rfl, rfl, hb⟩ | ⟨rfl, rfl, hab⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl, ha⟩)
    · exact Or.inl ⟨rfl, rfl, hb⟩
    · exact Or.inr (Or.inr ⟨rfl, rfl, by rw [mul_comm, hab]⟩)
  · refine Or.inr (Or.inr ⟨hp3, ?_⟩)
    rcases h3 with ⟨rfl, rfl, ha⟩ | ⟨rfl, rfl, hb⟩ | ⟨rfl, rfl, hab⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl, ha⟩)
    · exact Or.inl ⟨rfl, rfl, hb⟩
    · exact Or.inr (Or.inr ⟨rfl, rfl, by rw [mul_comm, hab]⟩)

/-! ### Elementary Rational Conic Obstruction -/

private lemma even_or_sq_eq_eight_mul_add_one (u : ℤ) :
    (∃ k : ℤ, u = 2 * k) ∨ (∃ q : ℤ, u ^ 2 = 8 * q + 1) := by
  have h : u % 2 = 0 ∨ u % 4 = 1 ∨ u % 4 = 3 := by omega
  rcases h with h0 | h1 | h3
  · exact Or.inl ⟨u / 2, by omega⟩
  · refine Or.inr ⟨2 * (u / 4) ^ 2 + (u / 4), ?_⟩
    have hu : u = 4 * (u / 4) + 1 := by omega
    conv_lhs => rw [hu]
    ring
  · refine Or.inr ⟨2 * (u / 4) ^ 2 + 3 * (u / 4) + 1, ?_⟩
    have hu : u = 4 * (u / 4) + 3 := by omega
    conv_lhs => rw [hu]
    ring

private lemma two_mul_sq_eq_eight_mul_or_add_two (u : ℤ) :
    (∃ q : ℤ, 2 * u ^ 2 = 8 * q) ∨ (∃ q : ℤ, 2 * u ^ 2 = 8 * q + 2) := by
  rcases even_or_sq_eq_eight_mul_add_one u with ⟨k, rfl⟩ | ⟨q, hq⟩
  · exact Or.inl ⟨k ^ 2, by ring⟩
  · exact Or.inr ⟨2 * q, by linarith⟩

private lemma two_dvd_of_dyadic_zero_one {a b : ℕ} {X Y Z : ℤ}
    (hmem : (a % 8, b % 8) ∈
      ({(3, 1), (3, 5), (5, 1), (5, 3), (5, 5), (5, 7), (7, 3), (7, 7)} : Finset (ℕ × ℕ)))
    (hZ : Z ^ 2 = (a : ℤ) * X ^ 2 + 2 * (b : ℤ) * Y ^ 2) :
    (2 : ℤ) ∣ X ∧ (2 : ℤ) ∣ Y ∧ (2 : ℤ) ∣ Z := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
  have ha8 : (a : ℤ) = 8 * (a / 8 : ℕ) + (a % 8 : ℕ) := by omega
  have hb8 : (b : ℤ) = 8 * (b / 8 : ℕ) + (b % 8 : ℕ) := by omega
  rcases even_or_sq_eq_eight_mul_add_one X with ⟨X₁, rfl⟩ | ⟨qx, hqx⟩
  · rcases even_or_sq_eq_eight_mul_add_one Z with ⟨Z₁, rfl⟩ | ⟨qz, hqz⟩
    · have hdiv2 : 2 * Z₁ ^ 2 = 2 * (a : ℤ) * X₁ ^ 2 + (b : ℤ) * Y ^ 2 := by linarith
      rcases even_or_sq_eq_eight_mul_add_one Y with ⟨Y₁, rfl⟩ | ⟨qy, hqy⟩
      · exact ⟨⟨X₁, rfl⟩, ⟨Y₁, rfl⟩, ⟨Z₁, rfl⟩⟩
      · exfalso
        have : 2 * Z₁ ^ 2 =
            2 * ((a : ℤ) * X₁ ^ 2 + 4 * (b : ℤ) * qy + 4 * (b / 8 : ℕ)) + (b % 8 : ℕ) := by
          rw [hdiv2, hqy]; linear_combination hb8
        omega
    · exfalso; have : 8 * qz + 1 = 2 * (2 * (a : ℤ) * X₁ ^ 2 + (b : ℤ) * Y ^ 2) := by linarith
      omega
  · exfalso; rcases even_or_sq_eq_eight_mul_add_one Z with ⟨Z₁, rfl⟩ | ⟨qz, hqz⟩
    · have : 4 * Z₁ ^ 2 =
          8 * ((a : ℤ) * qx + (a / 8 : ℕ)) + (a % 8 : ℕ) + 2 * ((b : ℤ) * Y ^ 2) := by
        linear_combination hZ + (a : ℤ) * hqx + ha8
      omega
    · rcases two_mul_sq_eq_eight_mul_or_add_two Y with ⟨qy, hqy⟩ | ⟨qy, hqy⟩
      · have hZ' : Z ^ 2 = (a : ℤ) * X ^ 2 + (b : ℤ) * (2 * Y ^ 2) := by linarith
        have : 8 * qz + 1 = 8 * ((a : ℤ) * qx + (a / 8 : ℕ) + (b : ℤ) * qy) + (a % 8 : ℕ) := by
          rw [← hqz, hZ', hqx, hqy]; linear_combination ha8
        omega
      · have hZ' : Z ^ 2 = (a : ℤ) * X ^ 2 + (b : ℤ) * (2 * Y ^ 2) := by linarith
        have : 8 * qz + 1 = 8 * ((a : ℤ) * qx + (a / 8 : ℕ) + (b : ℤ) * qy + 2 * (b / 8 : ℕ)) +
            (a % 8 : ℕ) + 2 * (b % 8 : ℕ) := by
          rw [← hqz, hZ', hqx, hqy]; linear_combination ha8 + 2 * hb8
        omega

private lemma two_dvd_of_dyadic_obstruction {α β a b : ℕ}
    (hobs :
      (α = 0 ∧ β = 0 ∧ a % 4 = 3 ∧ b % 4 = 3) ∨
        (α = 0 ∧ β = 1 ∧ (a % 8, b % 8) ∈
          ({(3, 1), (3, 5), (5, 1), (5, 3), (5, 5), (5, 7), (7, 3), (7, 7)} : Finset (ℕ × ℕ))) ∨
        (α = 1 ∧ β = 0 ∧ (a % 8, b % 8) ∈
          ({(1, 3), (1, 5), (3, 5), (3, 7), (5, 3), (5, 5), (7, 5), (7, 7)} : Finset (ℕ × ℕ))) ∨
        (α = 1 ∧ β = 1 ∧ (a % 8, b % 8) ∈
          ({(1, 3), (1, 5), (3, 1), (3, 3), (5, 1), (5, 7), (7, 5), (7, 7)} : Finset (ℕ × ℕ))))
    {X Y Z : ℤ}
    (hZ : Z ^ 2 = ((2 ^ α * a : ℕ) : ℤ) * X ^ 2 + ((2 ^ β * b : ℕ) : ℤ) * Y ^ 2) :
    (2 : ℤ) ∣ X ∧ (2 : ℤ) ∣ Y ∧ (2 : ℤ) ∣ Z := by
  rcases hobs with ⟨rfl, rfl, ha4, hb4⟩ | ⟨rfl, rfl, hmem⟩ | ⟨rfl, rfl, hmem⟩ | ⟨rfl, rfl, hmem⟩
  · push_cast at hZ
    have ha4' : (a : ℤ) = 4 * (a / 4 : ℕ) + 3 := by omega
    have hb4' : (b : ℤ) = 4 * (b / 4 : ℕ) + 3 := by omega
    have hZ4 : ∃ qz : ℤ, Z ^ 2 = 4 * qz ∨ Z ^ 2 = 4 * qz + 1 := by
      rcases even_or_sq_eq_eight_mul_add_one Z with ⟨Z₁, rfl⟩ | ⟨qz, hqz⟩
      · exact ⟨Z₁ ^ 2, Or.inl (by ring)⟩
      · exact ⟨2 * qz, Or.inr (by linarith)⟩
    rcases even_or_sq_eq_eight_mul_add_one X with ⟨X₁, rfl⟩ | ⟨qx, hqx⟩ <;>
      rcases even_or_sq_eq_eight_mul_add_one Y with ⟨Y₁, rfl⟩ | ⟨qy, hqy⟩
    · rcases even_or_sq_eq_eight_mul_add_one Z with ⟨Z₁, rfl⟩ | ⟨qz, hqz⟩
      · exact ⟨⟨X₁, rfl⟩, ⟨Y₁, rfl⟩, ⟨Z₁, rfl⟩⟩
      · exfalso; have : 8 * qz + 1 = 4 * ((a : ℤ) * X₁ ^ 2 + (b : ℤ) * Y₁ ^ 2) := by linarith
        omega
    · exfalso; obtain ⟨qz, hqz | hqz⟩ := hZ4
      · have : 4 * qz = 4 * ((a : ℤ) * X₁ ^ 2 + 2 * (b : ℤ) * qy + (b / 4 : ℕ)) + 3 := by
          linear_combination -hqz + hZ + (b : ℤ) * hqy + hb4'
        omega
      · have : 4 * qz + 1 = 4 * ((a : ℤ) * X₁ ^ 2 + 2 * (b : ℤ) * qy + (b / 4 : ℕ)) + 3 := by
          linear_combination -hqz + hZ + (b : ℤ) * hqy + hb4'
        omega
    · exfalso; obtain ⟨qz, hqz | hqz⟩ := hZ4
      · have : 4 * qz = 4 * (2 * (a : ℤ) * qx + (a / 4 : ℕ) + (b : ℤ) * Y₁ ^ 2) + 3 := by
          linear_combination -hqz + hZ + (a : ℤ) * hqx + ha4'
        omega
      · have : 4 * qz + 1 = 4 * (2 * (a : ℤ) * qx + (a / 4 : ℕ) + (b : ℤ) * Y₁ ^ 2) + 3 := by
          linear_combination -hqz + hZ + (a : ℤ) * hqx + ha4'
        omega
    · exfalso; obtain ⟨qz, hqz | hqz⟩ := hZ4
      · have : 4 * qz =
            4 * (2 * (a : ℤ) * qx + (a / 4 : ℕ) + 2 * (b : ℤ) * qy + (b / 4 : ℕ) + 1) + 2 := by
          linear_combination -hqz + hZ + (a : ℤ) * hqx + (b : ℤ) * hqy + ha4' + hb4'
        omega
      · have : 4 * qz + 1 =
            4 * (2 * (a : ℤ) * qx + (a / 4 : ℕ) + 2 * (b : ℤ) * qy + (b / 4 : ℕ) + 1) + 2 := by
          linear_combination -hqz + hZ + (a : ℤ) * hqx + (b : ℤ) * hqy + ha4' + hb4'
        omega
  · push_cast at hZ; exact two_dvd_of_dyadic_zero_one hmem (by linarith)
  · push_cast at hZ
    have hmem' : (b % 8, a % 8) ∈
        ({(3, 1), (3, 5), (5, 1), (5, 3), (5, 5), (5, 7), (7, 3), (7, 7)} : Finset (ℕ × ℕ)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem ⊢; tauto
    obtain ⟨hY, hX, hZd⟩ :=
      two_dvd_of_dyadic_zero_one hmem' (X := Y) (Y := X) (Z := Z) (by linarith)
    exact ⟨hX, hY, hZd⟩
  · push_cast at hZ
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    have ha8 : (a : ℤ) = 8 * (a / 8 : ℕ) + (a % 8 : ℕ) := by omega
    have hb8 : (b : ℤ) = 8 * (b / 8 : ℕ) + (b % 8 : ℕ) := by omega
    rcases even_or_sq_eq_eight_mul_add_one Z with ⟨Z₁, rfl⟩ | ⟨qz, hqz⟩
    · have hdiv2 : 2 * Z₁ ^ 2 = (a : ℤ) * X ^ 2 + (b : ℤ) * Y ^ 2 := by linarith
      rcases even_or_sq_eq_eight_mul_add_one X with ⟨X₁, rfl⟩ | ⟨qx, hqx⟩ <;>
        rcases even_or_sq_eq_eight_mul_add_one Y with ⟨Y₁, rfl⟩ | ⟨qy, hqy⟩
      · exact ⟨⟨X₁, rfl⟩, ⟨Y₁, rfl⟩, ⟨Z₁, rfl⟩⟩
      · exfalso
        have : 2 * Z₁ ^ 2 =
            2 * (2 * (a : ℤ) * X₁ ^ 2 + 4 * (b : ℤ) * qy + 4 * (b / 8 : ℕ)) + (b % 8 : ℕ) := by
          linear_combination hdiv2 + (b : ℤ) * hqy + hb8
        omega
      · exfalso
        have : 2 * Z₁ ^ 2 =
            2 * (4 * (a : ℤ) * qx + 4 * (a / 8 : ℕ) + 2 * (b : ℤ) * Y₁ ^ 2) + (a % 8 : ℕ) := by
          linear_combination hdiv2 + (a : ℤ) * hqx + ha8
        omega
      · exfalso
        rcases two_mul_sq_eq_eight_mul_or_add_two Z₁ with ⟨qz₁, hqz₁⟩ | ⟨qz₁, hqz₁⟩
        · have : 8 * qz₁ = 8 * ((a : ℤ) * qx + (a / 8 : ℕ) + (b : ℤ) * qy + (b / 8 : ℕ)) +
              (a % 8 : ℕ) + (b % 8 : ℕ) := by
            linear_combination -hqz₁ + hdiv2 + (a : ℤ) * hqx + (b : ℤ) * hqy + ha8 + hb8
          omega
        · have : 8 * qz₁ + 2 = 8 * ((a : ℤ) * qx + (a / 8 : ℕ) + (b : ℤ) * qy + (b / 8 : ℕ)) +
              (a % 8 : ℕ) + (b % 8 : ℕ) := by
            linear_combination -hqz₁ + hdiv2 + (a : ℤ) * hqx + (b : ℤ) * hqy + ha8 + hb8
          omega
    · exfalso; have : 8 * qz + 1 = 2 * ((a : ℤ) * X ^ 2 + (b : ℤ) * Y ^ 2) := by linarith
      omega

private lemma prime_dvd_of_odd_zero_one {p a b : ℕ} [Fact p.Prime]
    (hpb : Nat.Coprime p b) (hleg : legendreSym p (a : ℤ) = -1) {X Y Z : ℤ}
    (hZ : Z ^ 2 = (a : ℤ) * X ^ 2 + (p : ℤ) * (b : ℤ) * Y ^ 2) :
    (p : ℤ) ∣ X ∧ (p : ℤ) ∣ Y ∧ (p : ℤ) ∣ Z := by
  have hp_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have hdvd_diff : (p : ℤ) ∣ Z ^ 2 - (a : ℤ) * X ^ 2 := ⟨(b : ℤ) * Y ^ 2, by linarith⟩
  obtain ⟨⟨Z₁, rfl⟩, ⟨X₁, rfl⟩⟩ := legendreSym.prime_dvd_of_eq_neg_one hleg hdvd_diff
  have hdvd_bY2 : (p : ℤ) ∣ (b : ℤ) * Y ^ 2 :=
    ⟨Z₁ ^ 2 - (a : ℤ) * X₁ ^ 2, mul_left_cancel₀ hp_prime.ne_zero (by linarith)⟩
  have hnb : ¬ (p : ℤ) ∣ (b : ℤ) :=
    Int.ofNat_dvd.not.mpr ((Fact.out : p.Prime).coprime_iff_not_dvd.mp hpb)
  exact ⟨⟨X₁, rfl⟩, hp_prime.dvd_of_dvd_pow ((hp_prime.dvd_or_dvd hdvd_bY2).resolve_left hnb),
    ⟨Z₁, rfl⟩⟩

private lemma prime_dvd_of_odd_one_one {p a b : ℕ} [Fact p.Prime]
    (hpa : Nat.Coprime p a) (hleg_neg : legendreSym p (-(a * b : ℤ)) = -1) {X Y Z : ℤ}
    (hZ : Z ^ 2 = (p : ℤ) * (a : ℤ) * X ^ 2 + (p : ℤ) * (b : ℤ) * Y ^ 2) :
    (p : ℤ) ∣ X ∧ (p : ℤ) ∣ Y ∧ (p : ℤ) ∣ Z := by
  have hp_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have hpZ2 : (p : ℤ) ∣ Z ^ 2 := ⟨(a : ℤ) * X ^ 2 + (b : ℤ) * Y ^ 2, by linarith⟩
  obtain ⟨Z₁, rfl⟩ := hp_prime.dvd_of_dvd_pow hpZ2
  have hdiv : (p : ℤ) * Z₁ ^ 2 = (a : ℤ) * X ^ 2 + (b : ℤ) * Y ^ 2 :=
    mul_left_cancel₀ hp_prime.ne_zero (by linarith)
  have hdvd_diff : (p : ℤ) ∣ ((a : ℤ) * X) ^ 2 - (-(a * b : ℤ)) * Y ^ 2 :=
    ⟨(a : ℤ) * Z₁ ^ 2, by linear_combination (a : ℤ) * hdiv.symm⟩
  obtain ⟨hpaX, hpY⟩ := legendreSym.prime_dvd_of_eq_neg_one hleg_neg hdvd_diff
  have hna : ¬ (p : ℤ) ∣ (a : ℤ) :=
    Int.ofNat_dvd.not.mpr ((Fact.out : p.Prime).coprime_iff_not_dvd.mp hpa)
  exact ⟨(hp_prime.dvd_or_dvd hpaX).resolve_left hna, hpY, ⟨Z₁, rfl⟩⟩

private lemma prime_dvd_of_sq_eq_add_of_isPrimeLocalObstruction {p α β a b : ℕ} [Fact p.Prime]
    (hpab : Nat.Coprime p (a * b)) (hobs : IsPrimeLocalObstruction p α β a b) {X Y Z : ℤ}
    (hZ : Z ^ 2 = ((p ^ α * a : ℕ) : ℤ) * X ^ 2 + ((p ^ β * b : ℕ) : ℤ) * Y ^ 2) :
    (p : ℤ) ∣ X ∧ (p : ℤ) ∣ Y ∧ (p : ℤ) ∣ Z := by
  obtain ⟨hpa, hpb⟩ := Nat.coprime_mul_iff_right.mp hpab
  rw [isPrimeLocalObstruction_iff] at hobs
  rcases hobs with ⟨rfl, h2⟩ | ⟨hp1, h1⟩ | ⟨hp3, h3⟩
  · exact two_dvd_of_dyadic_obstruction h2 hZ
  · have hp2 : p ≠ 2 := by omega
    rcases h1 with ⟨rfl, rfl, ha⟩ | ⟨rfl, rfl, hb⟩ | ⟨rfl, rfl, hab⟩
    · push_cast at hZ; exact prime_dvd_of_odd_zero_one hpb ha (by linarith)
    · push_cast at hZ
      obtain ⟨hY, hX, hZd⟩ :=
        prime_dvd_of_odd_zero_one hpa hb (X := Y) (Y := X) (Z := Z) (by linarith)
      exact ⟨hX, hY, hZd⟩
    · push_cast at hZ
      have hleg : legendreSym p (-(a * b : ℤ)) = -1 := by
        rw [legendreSym.at_neg hp2, ZMod.χ₄_nat_one_mod_four hp1, one_mul, legendreSym.mul, hab]
      exact prime_dvd_of_odd_one_one hpa hleg (by linarith)
  · have hp2 : p ≠ 2 := by omega
    rcases h3 with ⟨rfl, rfl, ha⟩ | ⟨rfl, rfl, hb⟩ | ⟨rfl, rfl, hab⟩
    · push_cast at hZ; exact prime_dvd_of_odd_zero_one hpb ha (by linarith)
    · push_cast at hZ
      obtain ⟨hY, hX, hZd⟩ :=
        prime_dvd_of_odd_zero_one hpa hb (X := Y) (Y := X) (Z := Z) (by linarith)
      exact ⟨hX, hY, hZd⟩
    · push_cast at hZ
      have hleg : legendreSym p (-(a * b : ℤ)) = -1 := by
        rw [legendreSym.at_neg hp2, ZMod.χ₄_nat_three_mod_four hp3, legendreSym.mul, hab]; ring
      exact prime_dvd_of_odd_one_one hpa hleg (by linarith)

/-- Under a prime-local Hilbert-symbol obstruction `IsPrimeLocalObstruction p α β a b` with
`Nat.Coprime p (a * b)`, the rational conic `z ^ 2 = (p ^ α * a) * x ^ 2 + (p ^ β * b) * y ^ 2`
has only the trivial solution `x = 0 ∧ y = 0 ∧ z = 0`. -/
theorem eq_zero_of_sq_eq_add_of_isPrimeLocalObstruction {p α β a b : ℕ} [Fact p.Prime]
    (hpab : Nat.Coprime p (a * b)) (hobs : IsPrimeLocalObstruction p α β a b) {x y z : ℚ}
    (heq : z ^ 2 = ((p ^ α * a : ℕ) : ℚ) * x ^ 2 + ((p ^ β * b : ℕ) : ℚ) * y ^ 2) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  by_contra hnot
  let D : ℕ := x.den * y.den * z.den
  have hD_pos : 0 < D := Nat.mul_pos (Nat.mul_pos x.pos y.pos) z.pos
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  let X₀ : ℤ := x.num * (y.den : ℤ) * (z.den : ℤ)
  let Y₀ : ℤ := y.num * (x.den : ℤ) * (z.den : ℤ)
  let Z₀ : ℤ := z.num * (x.den : ℤ) * (y.den : ℤ)
  have hxD : x * (D : ℚ) = (X₀ : ℚ) := by
    dsimp only [D, X₀]; push_cast
    rw [← mul_assoc, ← mul_assoc, Rat.mul_den_eq_num]
  have hyD : y * (D : ℚ) = (Y₀ : ℚ) := by
    dsimp only [D, Y₀]; push_cast
    rw [mul_comm (x.den : ℚ) (y.den : ℚ), ← mul_assoc, ← mul_assoc, Rat.mul_den_eq_num]
  have hzD : z * (D : ℚ) = (Z₀ : ℚ) := by
    dsimp only [D, Z₀]; push_cast
    rw [mul_comm (_ * _) (z.den : ℚ), ← mul_assoc, Rat.mul_den_eq_num]; ring
  have hZ₀Q : (Z₀ : ℚ) ^ 2 =
      ((p ^ α * a : ℕ) : ℚ) * (X₀ : ℚ) ^ 2 + ((p ^ β * b : ℕ) : ℚ) * (Y₀ : ℚ) ^ 2 := by
    rw [← hxD, ← hyD, ← hzD]; linear_combination (D : ℚ) ^ 2 * heq
  have hZ₀ : Z₀ ^ 2 = ((p ^ α * a : ℕ) : ℤ) * X₀ ^ 2 + ((p ^ β * b : ℕ) : ℤ) * Y₀ ^ 2 := by
    exact_mod_cast hZ₀Q
  let g : ℕ := Int.gcd X₀ (Int.gcd Y₀ Z₀)
  have hg_ne : g ≠ 0 := fun hg0 ↦ by
    have hX0 : X₀ = 0 := (Int.gcd_eq_zero_iff.mp hg0).1
    have hYZ0' : Int.gcd Y₀ Z₀ = 0 := Int.ofNat_eq_zero.mp (Int.gcd_eq_zero_iff.mp hg0).2
    exact hnot ⟨mul_right_cancel₀ hD_ne (by rw [hxD, hX0]; simp),
      mul_right_cancel₀ hD_ne (by rw [hyD, (Int.gcd_eq_zero_iff.mp hYZ0').1]; simp),
      mul_right_cancel₀ hD_ne (by rw [hzD, (Int.gcd_eq_zero_iff.mp hYZ0').2]; simp)⟩
  obtain ⟨X, hX⟩ : (g : ℤ) ∣ X₀ := Int.gcd_dvd_left X₀ (Int.gcd Y₀ Z₀)
  have hgYZ : (g : ℤ) ∣ (Int.gcd Y₀ Z₀ : ℤ) := Int.gcd_dvd_right X₀ (Int.gcd Y₀ Z₀)
  obtain ⟨Y, hY⟩ : (g : ℤ) ∣ Y₀ := dvd_trans hgYZ (Int.gcd_dvd_left Y₀ Z₀)
  obtain ⟨Z, hZ_div⟩ : (g : ℤ) ∣ Z₀ := dvd_trans hgYZ (Int.gcd_dvd_right Y₀ Z₀)
  have hZ : Z ^ 2 = ((p ^ α * a : ℕ) : ℤ) * X ^ 2 + ((p ^ β * b : ℕ) : ℤ) * Y ^ 2 := by
    rw [hX, hY, hZ_div] at hZ₀
    exact mul_left_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hg_ne)) (by linear_combination hZ₀)
  obtain ⟨⟨X', rfl⟩, ⟨Y', rfl⟩, ⟨Z', rfl⟩⟩ :=
    prime_dvd_of_sq_eq_add_of_isPrimeLocalObstruction hpab hobs hZ
  have hdvd_g : ((g * p : ℕ) : ℤ) ∣ (g : ℤ) :=
    Int.dvd_coe_gcd ⟨X', by rw [hX]; push_cast; ring⟩
      (Int.dvd_coe_gcd ⟨Y', by rw [hY]; push_cast; ring⟩ ⟨Z', by rw [hZ_div]; push_cast; ring⟩)
  have hle : g * p ≤ g := Nat.le_of_dvd (Nat.pos_of_ne_zero hg_ne) (Int.ofNat_dvd.mp hdvd_g)
  nlinarith [Nat.pos_of_ne_zero hg_ne, (Fact.out : p.Prime).two_le]

/-! ### Prime-Local Nonexistence of Type 2, Type 3, and Type 4 Quadratic `θ`-Triangles -/

/-- No `(ℚ(√m), θ, n)`-triangle of Type 2 exists when `(m, sqf(m * sqf(|r ^ 2 - s ^ 2|)))` factors
as `(p ^ α * a, p ^ β * b)` with `Nat.Coprime p (a * b)` and
`IsPrimeLocalObstruction p α β a b`. -/
theorem not_exists_isThetaTriangleType2_of_isPrimeLocalObstruction {r s : ℤ}
    {m n p α β a b : ℕ} [Fact p.Prime] (hrs : IsRationalCosinePair r s)
    (hpab : Nat.Coprime p (a * b)) (hm : m = p ^ α * a)
    (hmA : sqfreeCore (m * sqfreeCore (r ^ 2 - s ^ 2).natAbs) = p ^ β * b)
    (hobs : IsPrimeLocalObstruction p α β a b) :
    ¬ ∃ U V W : Real.ratSqrtSubfield m,
      IsThetaTriangle r s n U V W ∧ IsThetaTriangleType2 m U V W := by
  rintro ⟨U, V, W, hT, hT2⟩
  obtain ⟨_, hV_pos, _, _, hW2⟩ := isThetaTriangle_iff.mp hT
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩, ⟨w', hw'⟩⟩ := isThetaTriangleType2_iff.mp hT2
  change (u : Real.ratSqrtSubfield m) = U at hu
  change (v : Real.ratSqrtSubfield m) = V at hv
  change (w' : Real.ratSqrtSubfield m) = W * ratSqrtGen m at hw'
  have hv_ne : v ≠ 0 := by
    rintro rfl; rw [Rat.cast_zero] at hv; exact hV_pos.ne hv
  have ha_pos : 0 < a := Nat.pos_of_ne_zero fun ha0 ↦
    (Fact.out : p.Prime).ne_one (Nat.coprime_zero_right p |>.mp (by simpa [ha0] using hpab))
  have hm_pos : 0 < m := hm ▸ Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos α) ha_pos
  let K : ℕ := (r ^ 2 - s ^ 2).natAbs
  have hK_pos : 0 < K := Int.natAbs_pos.mpr hrs.r_sq_sub_s_sq_pos.ne'
  have hK_eq : (K : ℤ) = r ^ 2 - s ^ 2 := Int.natAbs_of_nonneg hrs.r_sq_sub_s_sq_pos.le
  have hr_ne : (r : Real.ratSqrtSubfield m) ≠ 0 := Int.cast_ne_zero.mpr hrs.r_pos.ne'
  have hconicQ : ((r : ℚ) * w') ^ 2 =
      (m : ℚ) * ((r : ℚ) * u - (s : ℚ) * v) ^ 2 + ((m * K : ℕ) : ℚ) * v ^ 2 := by
    apply (algebraMap ℚ (Real.ratSqrtSubfield m)).injective
    have hK_cast : ((K : ℕ) : Real.ratSqrtSubfield m) =
        (r : Real.ratSqrtSubfield m) ^ 2 - (s : Real.ratSqrtSubfield m) ^ 2 := by
      have : ((K : ℤ) : Real.ratSqrtSubfield m) =
          (r : Real.ratSqrtSubfield m) ^ 2 - (s : Real.ratSqrtSubfield m) ^ 2 := by
        rw [hK_eq]; push_cast; rfl
      exact_mod_cast this
    simp only [eq_ratCast, Rat.cast_pow, Rat.cast_mul, Rat.cast_add, Rat.cast_sub,
      Rat.cast_intCast, Rat.cast_natCast, Nat.cast_mul]
    rw [hw', hu, hv, mul_pow, mul_pow, ratSqrtGen_sq, hW2, hK_cast]; field_simp; ring
  obtain ⟨t, ht_pos, hmk⟩ := exists_pos_mul_eq_sqfreeCore_mul_sq hm_pos hK_pos
  have ht_ne : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ht_pos.ne'
  have hconic' : ((r : ℚ) * w') ^ 2 =
      ((p ^ α * a : ℕ) : ℚ) * ((r : ℚ) * u - (s : ℚ) * v) ^ 2 +
        ((p ^ β * b : ℕ) : ℚ) * ((t : ℚ) * v) ^ 2 := by
    rw [hconicQ, ← hm, hmk, hmA]; push_cast; ring
  exact mul_ne_zero ht_ne hv_ne
    (eq_zero_of_sq_eq_add_of_isPrimeLocalObstruction hpab hobs hconic').2.1

private lemma false_of_sq_eq_add_mul_of_add_eq_sq {r B₀ C₀ : ℤ} {m p α β a b : ℕ} [Fact p.Prime]
    (hB₀ : 0 < B₀) (hC₀ : 0 < C₀) (hsum : B₀ + C₀ = (2 * r) ^ 2)
    (hpab : Nat.Coprime p (a * b)) (hm : m = p ^ α * a)
    (hB : (sqfreeCore B₀.natAbs) = p ^ β * b) (hobs : IsPrimeLocalObstruction p α β a b)
    {u v z : ℚ} (hv : v ≠ 0)
    (hz : z ^ 2 = (B₀ : ℚ) * u ^ 2 + (m : ℚ) * (C₀ : ℚ) * v ^ 2) : False := by
  have hC₀_ne : (C₀ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hC₀.ne'
  have hsumQ : (B₀ : ℚ) + (C₀ : ℚ) = (2 * (r : ℚ)) ^ 2 := by exact_mod_cast hsum
  have hbf : (2 * (r : ℚ) * z + (B₀ : ℚ) * u) ^ 2 =
      (m : ℚ) * ((C₀ : ℚ) * v) ^ 2 + (B₀ : ℚ) * (z + 2 * (r : ℚ) * u) ^ 2 := by
    linear_combination (C₀ : ℚ) * hz + (z ^ 2 - (B₀ : ℚ) * u ^ 2) * hsumQ.symm
  let K : ℕ := B₀.natAbs
  have hK_eq : (B₀ : ℚ) = ((K : ℕ) : ℚ) := by
    have : (K : ℤ) = B₀ := Int.natAbs_of_nonneg hB₀.le
    exact_mod_cast this.symm
  have hK_fac : ((K : ℕ) : ℚ) = ((p ^ β * b : ℕ) : ℚ) * ((sqfreeRoot K) : ℚ) ^ 2 := by
    conv_lhs => rw [← sqfreeRoot_sq_mul_sqfreeCore K, hB]
    push_cast; ring
  have hconic : (2 * (r : ℚ) * z + (B₀ : ℚ) * u) ^ 2 =
      ((p ^ α * a : ℕ) : ℚ) * ((C₀ : ℚ) * v) ^ 2 +
        ((p ^ β * b : ℕ) : ℚ) * (((sqfreeRoot K) : ℚ) * (z + 2 * (r : ℚ) * u)) ^ 2 := by
    rw [hbf, ← hm, hK_eq, hK_fac]; ring
  exact mul_ne_zero hC₀_ne hv
    (eq_zero_of_sq_eq_add_of_isPrimeLocalObstruction hpab hobs hconic).1

/-- No `(ℚ(√m), θ, n)`-triangle of Type 3 exists when `m > 1` is square-free, `σ` generates
`Gal(ℚ(√m)/ℚ)`, and `(m, sqf(|2 * r * (r - s)|)) = (p ^ α * a, p ^ β * b)` satisfies
`Nat.Coprime p (a * b)` and `IsPrimeLocalObstruction p α β a b`. -/
theorem not_exists_isThetaTriangleType3_of_isPrimeLocalObstruction {r s : ℤ}
    {m n p α β a b : ℕ} [Fact p.Prime] (hrs : IsRationalCosinePair r s)
    (hm1 : 1 < m) (hsq : Squarefree m)
    {σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m}
    (hσ : Subgroup.zpowers σ = ⊤) (hpab : Nat.Coprime p (a * b))
    (hm : m = p ^ α * a)
    (hB : sqfreeCore (2 * r * (r - s)).natAbs = p ^ β * b)
    (hobs : IsPrimeLocalObstruction p α β a b) :
    ¬ ∃ U V W : Real.ratSqrtSubfield m,
      IsThetaTriangle r s n U V W ∧ IsThetaTriangleType3 m σ U V W := by
  rintro ⟨U, V, W, hT, hT3⟩
  have hd : ¬ IsSquare m := not_isSquare_of_one_lt_of_squarefree hm1 hsq
  have hσ_eq : σ = ratSqrtConjAlgEquiv hd :=
    eq_ratSqrtConjAlgEquiv_of_zpowers_eq_top hd hσ
  obtain ⟨_, _, _, _, hW2⟩ := isThetaTriangle_iff.mp hT
  obtain ⟨hU_nrat, _, hσU, ⟨w, hw⟩⟩ := isThetaTriangleType3_iff.mp hT3
  rw [hσ_eq] at hσU
  change (w : Real.ratSqrtSubfield m) = W at hw
  have hgen_ne : ratSqrtGen m ≠ 0 := ratSqrtGen_ne_zero (by omega)
  obtain ⟨u, hu⟩ : (U + V) / 2 ∈ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) := by
    rw [← ratSqrtConjAlgEquiv_eq_self_iff hd]
    rw [map_div₀, map_add, map_ofNat, hσU, ← hσU, ratSqrtConjAlgEquiv_apply_apply, add_comm]
  obtain ⟨v, hv⟩ : (V - U) / (2 * ratSqrtGen m) ∈
      Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) := by
    rw [← ratSqrtConjAlgEquiv_eq_self_iff hd]
    rw [map_div₀, map_sub, map_mul, map_ofNat, ratSqrtConjAlgEquiv_ratSqrtGen, hσU, ← hσU,
      ratSqrtConjAlgEquiv_apply_apply]
    field_simp
    ring
  change (u : Real.ratSqrtSubfield m) = (U + V) / 2 at hu
  change (v : Real.ratSqrtSubfield m) = (V - U) / (2 * ratSqrtGen m) at hv
  have hUV_sum : U + V = 2 * (u : Real.ratSqrtSubfield m) := by rw [hu]; ring
  have hVU_sub : V - U = 2 * (v : Real.ratSqrtSubfield m) * ratSqrtGen m := by
    rw [hv]
    field_simp
  have hU_eq : U = (u : Real.ratSqrtSubfield m) -
      (v : Real.ratSqrtSubfield m) * ratSqrtGen m := by
    linear_combination (hUV_sum - hVU_sub) / 2
  have hV_eq : V = (u : Real.ratSqrtSubfield m) +
      (v : Real.ratSqrtSubfield m) * ratSqrtGen m := by
    linear_combination (hUV_sum + hVU_sub) / 2
  have hv_ne : v ≠ 0 := by
    rintro rfl
    exact hU_nrat ⟨u, by rw [hU_eq, Rat.cast_zero, zero_mul, sub_zero]; rfl⟩
  have hr_ne : (r : Real.ratSqrtSubfield m) ≠ 0 := Int.cast_ne_zero.mpr hrs.r_pos.ne'
  have hUV2 : U ^ 2 + V ^ 2 = 2 * (u : Real.ratSqrtSubfield m) ^ 2 +
      2 * (m : Real.ratSqrtSubfield m) * (v : Real.ratSqrtSubfield m) ^ 2 := by
    rw [hU_eq, hV_eq]; linear_combination 2 * (v : _) ^ 2 * ratSqrtGen_sq m
  have hUVm : U * V = (u : Real.ratSqrtSubfield m) ^ 2 -
      (m : Real.ratSqrtSubfield m) * (v : Real.ratSqrtSubfield m) ^ 2 := by
    rw [hU_eq, hV_eq]; linear_combination -(v : _) ^ 2 * ratSqrtGen_sq m
  have hzQ : ((r : ℚ) * w) ^ 2 = ((2 * r * (r - s) : ℤ) : ℚ) * u ^ 2 +
      (m : ℚ) * ((2 * r * (r + s) : ℤ) : ℚ) * v ^ 2 := by
    apply (algebraMap ℚ (Real.ratSqrtSubfield m)).injective
    simp only [eq_ratCast]; push_cast
    rw [hw, mul_pow, hW2, hUV2, hUVm]; field_simp; ring
  exact false_of_sq_eq_add_mul_of_add_eq_sq
    (mul_pos (mul_pos zero_lt_two hrs.r_pos) hrs.r_sub_s_pos)
    (mul_pos (mul_pos zero_lt_two hrs.r_pos) hrs.r_add_s_pos)
    (by ring) hpab hm hB hobs hv_ne hzQ

/-- No `(ℚ(√m), θ, n)`-triangle of Type 4 exists when `m > 1` is square-free, `σ` generates
`Gal(ℚ(√m)/ℚ)`, and `(m, sqf(|2 * r * (r + s)|)) = (p ^ α * a, p ^ β * b)` satisfies
`Nat.Coprime p (a * b)` and `IsPrimeLocalObstruction p α β a b`. -/
theorem not_exists_isThetaTriangleType4_of_isPrimeLocalObstruction {r s : ℤ}
    {m n p α β a b : ℕ} [Fact p.Prime] (hrs : IsRationalCosinePair r s)
    (hm1 : 1 < m) (hsq : Squarefree m)
    {σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m}
    (hσ : Subgroup.zpowers σ = ⊤) (hpab : Nat.Coprime p (a * b))
    (hm : m = p ^ α * a) (hC : sqfreeCore (2 * r * (r + s)).natAbs = p ^ β * b)
    (hobs : IsPrimeLocalObstruction p α β a b) :
    ¬ ∃ U V W : Real.ratSqrtSubfield m,
      IsThetaTriangle r s n U V W ∧ IsThetaTriangleType4 m σ U V W := by
  rintro ⟨U, V, W, hT, hT4⟩
  have hd : ¬ IsSquare m := not_isSquare_of_one_lt_of_squarefree hm1 hsq
  have hσ_eq : σ = ratSqrtConjAlgEquiv hd :=
    eq_ratSqrtConjAlgEquiv_of_zpowers_eq_top hd hσ
  obtain ⟨_, _, _, _, hW2⟩ := isThetaTriangle_iff.mp hT
  obtain ⟨hU_nrat, _, hσU, ⟨w, hw⟩⟩ := isThetaTriangleType4_iff.mp hT4
  rw [hσ_eq] at hσU
  change (w : Real.ratSqrtSubfield m) = W at hw
  have hgen_ne : ratSqrtGen m ≠ 0 := ratSqrtGen_ne_zero (by omega)
  have hσV : ratSqrtConjAlgEquiv hd V = -U := by
    have := congrArg (ratSqrtConjAlgEquiv hd) hσU
    rw [ratSqrtConjAlgEquiv_apply_apply, map_neg] at this; linear_combination this
  obtain ⟨u, hu⟩ : (V - U) / 2 ∈ Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) := by
    rw [← ratSqrtConjAlgEquiv_eq_self_iff hd, map_div₀, map_sub, map_ofNat, hσV, hσU]; ring
  obtain ⟨v, hv⟩ : (U + V) / (2 * ratSqrtGen m) ∈
      Set.range (algebraMap ℚ (Real.ratSqrtSubfield m)) := by
    rw [← ratSqrtConjAlgEquiv_eq_self_iff hd, map_div₀, map_add, map_mul, map_ofNat,
      ratSqrtConjAlgEquiv_ratSqrtGen, hσU, hσV]; field_simp; ring
  change (u : Real.ratSqrtSubfield m) = (V - U) / 2 at hu
  change (v : Real.ratSqrtSubfield m) = (U + V) / (2 * ratSqrtGen m) at hv
  have hVU_sub : V - U = 2 * (u : Real.ratSqrtSubfield m) := by rw [hu]; ring
  have hUV_sum : U + V = 2 * (v : Real.ratSqrtSubfield m) * ratSqrtGen m := by
    rw [hv]; field_simp
  have hU_eq : U = -(u : Real.ratSqrtSubfield m) +
      (v : Real.ratSqrtSubfield m) * ratSqrtGen m := by
    linear_combination (hUV_sum - hVU_sub) / 2
  have hV_eq : V = (u : Real.ratSqrtSubfield m) +
      (v : Real.ratSqrtSubfield m) * ratSqrtGen m := by
    linear_combination (hUV_sum + hVU_sub) / 2
  have hv_ne : v ≠ 0 := by
    rintro rfl
    exact hU_nrat ⟨-u, by rw [hU_eq, Rat.cast_zero, zero_mul, add_zero]; push_cast; rfl⟩
  have hr_ne : (r : Real.ratSqrtSubfield m) ≠ 0 := Int.cast_ne_zero.mpr hrs.r_pos.ne'
  have hUV2 : U ^ 2 + V ^ 2 = 2 * (u : Real.ratSqrtSubfield m) ^ 2 +
      2 * (m : Real.ratSqrtSubfield m) * (v : Real.ratSqrtSubfield m) ^ 2 := by
    rw [hU_eq, hV_eq]; linear_combination 2 * (v : _) ^ 2 * ratSqrtGen_sq m
  have hUVm : U * V = (m : Real.ratSqrtSubfield m) * (v : Real.ratSqrtSubfield m) ^ 2 -
      (u : Real.ratSqrtSubfield m) ^ 2 := by
    rw [hU_eq, hV_eq]; linear_combination (v : _) ^ 2 * ratSqrtGen_sq m
  have hzQ : ((r : ℚ) * w) ^ 2 = ((2 * r * (r + s) : ℤ) : ℚ) * u ^ 2 +
      (m : ℚ) * ((2 * r * (r - s) : ℤ) : ℚ) * v ^ 2 := by
    apply (algebraMap ℚ (Real.ratSqrtSubfield m)).injective
    simp only [eq_ratCast]; push_cast
    rw [hw, mul_pow, hW2, hUV2, hUVm]; field_simp; ring
  exact false_of_sq_eq_add_mul_of_add_eq_sq
    (mul_pos (mul_pos zero_lt_two hrs.r_pos) hrs.r_add_s_pos)
    (mul_pos (mul_pos zero_lt_two hrs.r_pos) hrs.r_sub_s_pos)
    (by ring) hpab hm hC hobs hv_ne hzQ

/-- Odd-prime (`p % 4 = 1` or `p % 4 = 3`) local nonexistence criterion for Type 3
`(ℚ(√m), θ, n)`-triangles directly on `(m, sqf(|2 * r * (r - s)|)) = (p ^ α * a, p ^ β * b)`. -/
theorem not_exists_isThetaTriangleType3_of_odd_prime {r s : ℤ}
    {m n p α β a b : ℕ} [Fact p.Prime] (hrs : IsRationalCosinePair r s)
    (hm1 : 1 < m) (hsq : Squarefree m)
    {σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m}
    (hσ : Subgroup.zpowers σ = ⊤) (hpab : Nat.Coprime p (a * b))
    (hm : m = p ^ α * a) (hB : sqfreeCore (2 * r * (r - s)).natAbs = p ^ β * b)
    (hodd : (p % 4 = 1 ∧ ((α = 0 ∧ β = 1 ∧ legendreSym p (a : ℤ) = -1) ∨
        (α = 1 ∧ β = 0 ∧ legendreSym p (b : ℤ) = -1) ∨
        (α = 1 ∧ β = 1 ∧ legendreSym p (a : ℤ) * legendreSym p (b : ℤ) = -1))) ∨
      (p % 4 = 3 ∧ ((α = 0 ∧ β = 1 ∧ legendreSym p (a : ℤ) = -1) ∨
        (α = 1 ∧ β = 0 ∧ legendreSym p (b : ℤ) = -1) ∨
        (α = 1 ∧ β = 1 ∧ legendreSym p (a : ℤ) * legendreSym p (b : ℤ) = 1)))) :
    ¬ ∃ U V W : Real.ratSqrtSubfield m,
      IsThetaTriangle r s n U V W ∧ IsThetaTriangleType3 m σ U V W :=
  not_exists_isThetaTriangleType3_of_isPrimeLocalObstruction hrs hm1 hsq hσ hpab hm hB
    (isPrimeLocalObstruction_iff.mpr (Or.inr hodd))

/-- Odd-prime (`p % 4 = 1` or `p % 4 = 3`) local nonexistence criterion for Type 4
`(ℚ(√m), θ, n)`-triangles directly on `(m, sqf(|2 * r * (r + s)|)) = (p ^ α * a, p ^ β * b)`. -/
theorem not_exists_isThetaTriangleType4_of_odd_prime {r s : ℤ}
    {m n p α β a b : ℕ} [Fact p.Prime] (hrs : IsRationalCosinePair r s)
    (hm1 : 1 < m) (hsq : Squarefree m)
    {σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m}
    (hσ : Subgroup.zpowers σ = ⊤) (hpab : Nat.Coprime p (a * b))
    (hm : m = p ^ α * a) (hC : sqfreeCore (2 * r * (r + s)).natAbs = p ^ β * b)
    (hodd : (p % 4 = 1 ∧ ((α = 0 ∧ β = 1 ∧ legendreSym p (a : ℤ) = -1) ∨
        (α = 1 ∧ β = 0 ∧ legendreSym p (b : ℤ) = -1) ∨
        (α = 1 ∧ β = 1 ∧ legendreSym p (a : ℤ) * legendreSym p (b : ℤ) = -1))) ∨
      (p % 4 = 3 ∧ ((α = 0 ∧ β = 1 ∧ legendreSym p (a : ℤ) = -1) ∨
        (α = 1 ∧ β = 0 ∧ legendreSym p (b : ℤ) = -1) ∨
        (α = 1 ∧ β = 1 ∧ legendreSym p (a : ℤ) * legendreSym p (b : ℤ) = 1)))) :
    ¬ ∃ U V W : Real.ratSqrtSubfield m,
      IsThetaTriangle r s n U V W ∧ IsThetaTriangleType4 m σ U V W :=
  not_exists_isThetaTriangleType4_of_isPrimeLocalObstruction hrs hm1 hsq hσ hpab hm hC
    (isPrimeLocalObstruction_iff.mpr (Or.inr hodd))

/-! ### Counterexamples to Unadjusted Local Conditions -/

private lemma isRationalCosinePair_of_pos_neg {r s : ℤ} (hs : 0 < -s) (hrs : -s < r)
    (hcop : IsCoprime r s) : IsRationalCosinePair r s := by
  rw [isRationalCosinePair_iff, abs_of_neg (by omega)]; exact ⟨hs, hrs, hcop⟩

private lemma lt_of_sq_lt_sq_nonneg {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {x y : F} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 < y ^ 2) : x < y := by
  by_contra! hle
  linarith [mul_nonneg (sub_nonneg.mpr hle) (add_nonneg hx hy)]

private lemma squarefree_of_prime_mul {p q a : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hcop : Nat.Coprime p q) (ha : p * q = a) : Squarefree a :=
  ha ▸ Nat.squarefree_mul_iff.mpr ⟨hcop, hp.squarefree, hq.squarefree⟩

/-- Explicit Type 2 `(ℚ(√31), θ, 5)`-triangle at `(r, s) = (2, -1)` showing that testing the dyadic
`(α, β) = (0, 0)` condition on `(m, A) = (31, 3)` (`31 % 4 = 3 ∧ 3 % 4 = 3`) rather than
`(m, sqf(m * A)) = (31, 93)` admits a genuine Type 2 triangle `(2, 10, 2 * √31)`. -/
theorem exists_counterexample_prop13_type2_two :
    IsRationalCosinePair 2 (-1) ∧
      1 < (31 : ℕ) ∧ Squarefree (31 : ℕ) ∧ Squarefree (5 : ℕ) ∧ Nat.Coprime 31 5 ∧
      (31 : ℕ) ≠ sqfreeCore (2 * (2 : ℤ) * (2 - (-1))).natAbs ∧
      (31 * 5 : ℕ) ∉ ({2, 3, 6} : Finset ℕ) ∧
      sqfreeCore ((2 : ℤ) ^ 2 - (-1) ^ 2).natAbs = 3 ∧
      Nat.Coprime 2 (31 * 3) ∧ (31 % 4 = 3 ∧ 3 % 4 = 3) ∧
      ∃ U V W : Real.ratSqrtSubfield 31,
        U ≤ V ∧ V < W ∧ IsThetaTriangle 2 (-1) 5 U V W ∧ IsThetaTriangleType2 31 U V W := by
  have hsq12 : sqfreeCore (2 * (2 : ℤ) * (2 - (-1))).natAbs = 3 :=
    sqfreeCore_sq_mul_of_squarefree (a := 3) (b := 2) (by decide : Nat.Prime 3).squarefree
      (by decide)
  have hsq3 : sqfreeCore ((2 : ℤ) ^ 2 - (-1) ^ 2).natAbs = 3 :=
    sqfreeCore_of_squarefree (a := 3) (by decide : Nat.Prime 3).squarefree
  have hgen_pos : 0 < ratSqrtGen 31 := ratSqrtGen_pos (by decide : 0 < 31)
  have hgen_sq : (ratSqrtGen 31) ^ 2 = 31 := by simp
  refine ⟨isRationalCosinePair_of_pos_neg (by omega) (by omega) ⟨1, 1, by ring⟩,
    by decide, (by decide : Nat.Prime 31).squarefree, (by decide : Nat.Prime 5).squarefree,
    by decide, by rw [hsq12]; decide, by decide, hsq3, by decide, ⟨by decide, by decide⟩,
    2, 10, 2 * ratSqrtGen 31, by norm_num,
    lt_of_sq_lt_sq_nonneg (by norm_num) (by linarith) (by rw [mul_pow, hgen_sq]; norm_num), ?_, ?_⟩
  · rw [isThetaTriangle_iff]
    refine ⟨by norm_num, by norm_num, mul_pos zero_lt_two hgen_pos, by norm_num, ?_⟩
    linear_combination 4 * hgen_sq
  · rw [isThetaTriangleType2_iff]
    refine ⟨⟨2, by norm_num⟩, ⟨10, by norm_num⟩, ⟨62, ?_⟩⟩
    change ((62 : ℚ) : Real.ratSqrtSubfield 31) = 2 * ratSqrtGen 31 * ratSqrtGen 31
    linear_combination -2 * hgen_sq

/-- Explicit Type 2 `(ℚ(√21), θ, 85)`-triangle at `(r, s) = (2, -1)` showing that testing the
`p = 3` (`3 % 4 = 3`), `(α, β) = (1, 1)` condition on `(m, A) = (3 ^ 1 * 7, 3 ^ 1 * 1)` with
`legendreSym 3 7 * legendreSym 3 1 = 1` rather than `(m, sqf(m * A)) = (21, 7)` admits a genuine
Type 2 triangle `(17, 20, 7 * √21)`. -/
theorem exists_counterexample_prop13_type2_odd :
    IsRationalCosinePair 2 (-1) ∧
      1 < (21 : ℕ) ∧ Squarefree (21 : ℕ) ∧ Squarefree (85 : ℕ) ∧ Nat.Coprime 21 85 ∧
      (21 : ℕ) ≠ sqfreeCore (2 * (2 : ℤ) * (2 - (-1))).natAbs ∧
      (21 * 85 : ℕ) ∉ ({2, 3, 6} : Finset ℕ) ∧
      ((21 : ℕ) = 3 ^ 1 * 7 ∧
        sqfreeCore ((2 : ℤ) ^ 2 - (-1) ^ 2).natAbs = 3 ^ 1 * 1) ∧
      3 % 4 = 3 ∧ Nat.Coprime 3 (7 * 1) ∧
      @legendreSym 3 ⟨by decide⟩ 7 * @legendreSym 3 ⟨by decide⟩ 1 = 1 ∧
      ∃ U V W : Real.ratSqrtSubfield 21,
        U ≤ V ∧ V < W ∧ IsThetaTriangle 2 (-1) 85 U V W ∧ IsThetaTriangleType2 21 U V W := by
  have hsq12 : sqfreeCore (2 * (2 : ℤ) * (2 - (-1))).natAbs = 3 :=
    sqfreeCore_sq_mul_of_squarefree (a := 3) (b := 2) (by decide : Nat.Prime 3).squarefree
      (by decide)
  have hsq3 : sqfreeCore ((2 : ℤ) ^ 2 - (-1) ^ 2).natAbs = 3 ^ 1 * 1 :=
    sqfreeCore_of_squarefree (a := 3) (by decide : Nat.Prime 3).squarefree
  have hgen_pos : 0 < ratSqrtGen 21 := ratSqrtGen_pos (by decide : 0 < 21)
  have hgen_sq : (ratSqrtGen 21) ^ 2 = 21 := by simp
  refine ⟨isRationalCosinePair_of_pos_neg (by omega) (by omega) ⟨1, 1, by ring⟩,
    by decide, squarefree_of_prime_mul (p := 3) (q := 7) (by decide) (by decide) (by decide) rfl,
    squarefree_of_prime_mul (p := 5) (q := 17) (by decide) (by decide) (by decide) rfl,
    by decide, by rw [hsq12]; decide, by decide, ⟨by decide, hsq3⟩, by decide, by decide,
    by decide, 17, 20, 7 * ratSqrtGen 21, by norm_num,
    lt_of_sq_lt_sq_nonneg (by norm_num) (by linarith) (by rw [mul_pow, hgen_sq]; norm_num), ?_, ?_⟩
  · rw [isThetaTriangle_iff]
    refine ⟨by norm_num, by norm_num, mul_pos (by norm_num) hgen_pos, by norm_num, ?_⟩
    linear_combination 49 * hgen_sq
  · rw [isThetaTriangleType2_iff]
    refine ⟨⟨17, by norm_num⟩, ⟨20, by norm_num⟩, ⟨147, ?_⟩⟩
    change ((147 : ℚ) : Real.ratSqrtSubfield 21) = 7 * ratSqrtGen 21 * ratSqrtGen 21
    linear_combination -7 * hgen_sq

/-- Explicit Type 3 `(ℚ(√15), θ, 17)`-triangle at `(r, s) = (4, -1)` where
`(m, B) = (15, 10) = (2 ^ 0 * 15, 2 ^ 1 * 5)` has `(15 % 8, 5 % 8) = (7, 5)`, demonstrating that
`(7, 5)` is not a `2`-adic obstruction at `(α, β) = (0, 1)`. -/
theorem exists_counterexample_prop13_type3_two :
    IsRationalCosinePair 4 (-1) ∧
      1 < (15 : ℕ) ∧ Squarefree (15 : ℕ) ∧ Squarefree (17 : ℕ) ∧ Nat.Coprime 15 17 ∧
      (15 : ℕ) ≠ sqfreeCore (2 * (4 : ℤ) * (4 - (-1))).natAbs ∧
      (15 * 17 : ℕ) ∉ ({2, 3, 6} : Finset ℕ) ∧
      ((15 : ℕ) = 2 ^ 0 * 15 ∧
        sqfreeCore (2 * (4 : ℤ) * (4 - (-1))).natAbs = 2 ^ 1 * 5) ∧
      Nat.Coprime 2 (15 * 5) ∧ (15 % 8, 5 % 8) = (7, 5) ∧
      ∃ U V W : Real.ratSqrtSubfield 15,
        U ≤ V ∧ V < W ∧ IsThetaTriangle 4 (-1) 17 U V W ∧
          IsThetaTriangleType3 15
            (ratSqrtConjAlgEquiv
              (not_isSquare_of_one_lt_of_squarefree (by decide)
                (Nat.squarefree_mul_iff.mpr ⟨by decide, (by decide : Nat.Prime 3).squarefree,
                  (by decide : Nat.Prime 5).squarefree⟩))) U V W := by
  have hsq15 : Squarefree 15 :=
    squarefree_of_prime_mul (p := 3) (q := 5) (by decide) (by decide) (by decide) rfl
  let hd := not_isSquare_of_one_lt_of_squarefree (by decide : 1 < 15) hsq15
  have hsq40 : sqfreeCore (2 * (4 : ℤ) * (4 - (-1))).natAbs = 10 :=
    sqfreeCore_sq_mul_of_squarefree (a := 10) (b := 2)
      (squarefree_of_prime_mul (p := 2) (q := 5) (by decide) (by decide) (by decide) rfl)
      (by decide)
  have hgen_pos : 0 < ratSqrtGen 15 := ratSqrtGen_pos (by decide : 0 < 15)
  have hgen_sq : (ratSqrtGen 15) ^ 2 = 15 := by simp
  have h2gen_lt_48 : 2 * ratSqrtGen 15 < 48 :=
    lt_of_sq_lt_sq_nonneg (by linarith) (by norm_num) (by rw [mul_pow, hgen_sq]; norm_num)
  refine ⟨isRationalCosinePair_of_pos_neg (by omega) (by omega) ⟨1, 3, by ring⟩,
    by decide, hsq15, (by decide : Nat.Prime 17).squarefree, by decide, by rw [hsq40]; decide,
    by decide, ⟨by decide, by rw [hsq40]; decide⟩, by decide, by decide,
    (82 - 2 * ratSqrtGen 15) / 7, (82 + 2 * ratSqrtGen 15) / 7, 130 / 7,
    by linarith, by linarith, ?_, ?_⟩
  · rw [isThetaTriangle_iff]
    refine ⟨by linarith, by linarith, by norm_num, ?_, ?_⟩
    · linear_combination -(4 / 49 : Real.ratSqrtSubfield 15) * hgen_sq
    · linear_combination -(6 / 49 : Real.ratSqrtSubfield 15) * hgen_sq
  · rw [isThetaTriangleType3_iff]
    refine ⟨?_, ?_, ?_, ⟨130 / 7, by norm_num⟩⟩
    · rw [← ratSqrtConjAlgEquiv_eq_self_iff hd, map_div₀, map_sub, map_mul, map_ofNat,
        map_ofNat, map_ofNat, ratSqrtConjAlgEquiv_ratSqrtGen]; intro heq; linarith
    · rw [← ratSqrtConjAlgEquiv_eq_self_iff hd, map_div₀, map_add, map_mul, map_ofNat,
        map_ofNat, map_ofNat, ratSqrtConjAlgEquiv_ratSqrtGen]; intro heq; linarith
    · rw [map_div₀, map_sub, map_mul, map_ofNat, map_ofNat, map_ofNat,
        ratSqrtConjAlgEquiv_ratSqrtGen]; ring

/-- Explicit Type 4 `(ℚ(√15), θ, 7)`-triangle at `(r, s) = (9, -4)` where
`(m, C) = (15, 10) = (2 ^ 0 * 15, 2 ^ 1 * 5)` has `(15 % 8, 5 % 8) = (7, 5)`, demonstrating that
`(7, 5)` is not a `2`-adic obstruction at `(α, β) = (0, 1)`. -/
theorem exists_counterexample_prop13_type4_two :
    IsRationalCosinePair 9 (-4) ∧
      1 < (15 : ℕ) ∧ Squarefree (15 : ℕ) ∧ Squarefree (7 : ℕ) ∧ Nat.Coprime 15 7 ∧
      (15 : ℕ) ≠ sqfreeCore (2 * (9 : ℤ) * (9 - (-4))).natAbs ∧
      (15 * 7 : ℕ) ∉ ({2, 3, 6} : Finset ℕ) ∧
      ((15 : ℕ) = 2 ^ 0 * 15 ∧
        sqfreeCore (2 * (9 : ℤ) * (9 + (-4))).natAbs = 2 ^ 1 * 5) ∧
      Nat.Coprime 2 (15 * 5) ∧ (15 % 8, 5 % 8) = (7, 5) ∧
      ∃ U V W : Real.ratSqrtSubfield 15,
        U ≤ V ∧ V < W ∧ IsThetaTriangle 9 (-4) 7 U V W ∧
          IsThetaTriangleType4 15
            (ratSqrtConjAlgEquiv
              (not_isSquare_of_one_lt_of_squarefree (by decide)
                (Nat.squarefree_mul_iff.mpr ⟨by decide, (by decide : Nat.Prime 3).squarefree,
                  (by decide : Nat.Prime 5).squarefree⟩))) U V W := by
  have hsq15 : Squarefree 15 :=
    squarefree_of_prime_mul (p := 3) (q := 5) (by decide) (by decide) (by decide) rfl
  let hd := not_isSquare_of_one_lt_of_squarefree (by decide : 1 < 15) hsq15
  have hsq234 : sqfreeCore (2 * (9 : ℤ) * (9 - (-4))).natAbs = 26 :=
    sqfreeCore_sq_mul_of_squarefree (a := 26) (b := 3)
      (squarefree_of_prime_mul (p := 2) (q := 13) (by decide) (by decide) (by decide) rfl)
      (by decide)
  have hsq90 : sqfreeCore (2 * (9 : ℤ) * (9 + (-4))).natAbs = 10 :=
    sqfreeCore_sq_mul_of_squarefree (a := 10) (b := 3)
      (squarefree_of_prime_mul (p := 2) (q := 5) (by decide) (by decide) (by decide) rfl)
      (by decide)
  have hgen_pos : 0 < ratSqrtGen 15 := ratSqrtGen_pos (by decide : 0 < 15)
  have hgen_sq : (ratSqrtGen 15) ^ 2 = 15 := by simp
  have h3_lt_3gen : 3 < 3 * ratSqrtGen 15 :=
    lt_of_sq_lt_sq_nonneg (by norm_num) (by linarith) (by rw [mul_pow, hgen_sq]; norm_num)
  have h3gen_lt_17 : 3 * ratSqrtGen 15 < 17 :=
    lt_of_sq_lt_sq_nonneg (by linarith) (by norm_num) (by rw [mul_pow, hgen_sq]; norm_num)
  refine ⟨isRationalCosinePair_of_pos_neg (by omega) (by omega) ⟨1, 2, by ring⟩,
    by decide, hsq15, (by decide : Nat.Prime 7).squarefree, by decide, by rw [hsq234]; decide,
    by decide, ⟨by decide, by rw [hsq90]; decide⟩, by decide, by decide,
    -3 + 3 * ratSqrtGen 15, 3 + 3 * ratSqrtGen 15, 20,
    by linarith, by linarith, ?_, ?_⟩
  · rw [isThetaTriangle_iff]
    refine ⟨by linarith, by linarith, by norm_num, ?_, ?_⟩
    · linear_combination (9 : Real.ratSqrtSubfield 15) * hgen_sq
    · linear_combination -(26 : Real.ratSqrtSubfield 15) * hgen_sq
  · rw [isThetaTriangleType4_iff]
    refine ⟨?_, ?_, ?_, ⟨20, by norm_num⟩⟩
    · rw [← ratSqrtConjAlgEquiv_eq_self_iff hd, map_add, map_neg, map_mul, map_ofNat,
        ratSqrtConjAlgEquiv_ratSqrtGen]; intro heq; linarith
    · rw [← ratSqrtConjAlgEquiv_eq_self_iff hd, map_add, map_mul, map_ofNat,
        ratSqrtConjAlgEquiv_ratSqrtGen]; intro heq; linarith
    · rw [map_add, map_neg, map_mul, map_ofNat, ratSqrtConjAlgEquiv_ratSqrtGen]; ring

end Papers.arxiv_1412_3258

end
