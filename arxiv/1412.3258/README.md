# Formalization of `arXiv:1412.3258v2`: On $\theta$-Congruent Numbers on Real Quadratic Number Fields

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On $\theta$-congruent numbers on real quadratic number fields*
- **Author(s)**: Ali S. Janfada, Sajad Salami
- **Copyright**: Copyright © 2014 Ali S. Janfada, Sajad Salami (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1412.3258 (`arXiv:1412.3258`, pinned to `arXiv:1412.3258v2`); arXiv math.NT (2014)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Axiom Scope

This directory contains a `sorry`-free Lean 4 formalization of every definition, theorem,
proposition, remark, and worked example in Ali S. Janfada and Sajad Salami, *On
$\theta$-congruent numbers on real quadratic number fields* (`arXiv:1412.3258v2`), placed
entirely inside `namespace Papers.arxiv_1412_3258` on shared `Mathlib`, `TauCeti`, and
`PaperLib` carriers (`Real.ratSqrtSubfield`, `PaperLib.Nat.sqfreeCore`, `WeierstrassCurve`,
Mordell–Weil finite generation, and Nagell–Lutz).

- **Standard Lean axioms**: all core definitions, quadratic twists, `2`-divisibility, prime-local
  obstructions, the point-triangle bijection and four-type classification, elementary `2`-descent
  rank-`0` computations, exact $8$-/$6$-/$4$-torsion parameterizations, Section 4 examples, explicit
  curve-addition and radical formulas, the Theorem 1.1 and Theorem 1.4 non-vacuity witnesses
  (`nonvacuity_th1_real_quadratic`, `nonvacuity_th3_repairs`), and **every target-paper
  counterexample/disproof theorem** rely strictly on standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`). (The Proposition 3.1 non-vacuity witnesses
  `nonvacuity_prop31_case1` and `nonvacuity_prop31_case2`, alongside the converse sharpness witness
  `exists_counterexample_fujiwara_eightTorsion_printed_missed` for Fujiwara's `ZMod 2 × ZMod 8`
  classification, additionally use Mazur's torsion theorem.)
- **Allowlisted external megatheorem**: `FujiwaraTorsion.lean` (and hence the general
  `n ∉ {1, 2, 3, 6}` / `n ∉ {1, 2}` classifications in `QuadraticTorsion.lean`,
  `RankCriteria.lean`, and `MainTheorems.lean`) uses the allowlisted external pillar
  `PaperLib.AlgebraicGeometry.AbelianVariety.mazur_torsion` (Mazur 1977) via
  `PaperLib.AlgebraicGeometry.AbelianVariety.MazurConsequences`.
- **Statement adjustments**: several printed claims and numerical computations in `arXiv:1412.3258v2`
  require sharp hypothesis or formula adjustments (while remaining valid and proved in full in
  repaired form, with all downstream theorems formalized). See
  [Formalization Notes](#formalization-notes) below for exact `main.tex` line references,
  standard-Lean-axiom counterexamples, and repaired statements.

## Module Map

- [Defs.lean](Papers/arxiv_1412_3258/Defs.lean): `Real.ratSqrtSubfield` conjugation and square arithmetic,
  `IsRationalCosinePair`, `IsThetaTriangle`, `IsThetaCongruentOver`, Types 1–4, and
  `thetaCongruentCurve`.
- [QuadraticTwist.lean](Papers/arxiv_1412_3258/QuadraticTwist.lean): `shortQuadTwist`, Theorem 2.1 rank additivity,
  Proposition 2.2 Kwon's quotient embedding, and `4`-torsion bound.
- [TwoDivisibility.lean](Papers/arxiv_1412_3258/TwoDivisibility.lean): `PaperLib.WeierstrassCurve.splitCubic`, `E[2]`, Theorem 2.3
  `2`-divisibility, `4`-torsion fibers, and sharp `2`-torsion coset bounds.
- [LocalObstructions.lean](Papers/arxiv_1412_3258/LocalObstructions.lean): Proposition 1.3 prime-local obstructions for
  Types 2–4, corrected Type 2 `(m, sqf(mA))` pair and dyadic `p = 2` table, and four
  counterexamples.
- [TriangleClassification.lean](Papers/arxiv_1412_3258/TriangleClassification.lean): `thetaTriangleDoublePointEquiv`
  (`S ↔ T`), Theorem 2.4(1), Theorem 1.2, and Theorem 1.4 Case 2.
- [RankZeroCurves.lean](Papers/arxiv_1412_3258/RankZeroCurves.lean): elementary `2`-descent rank-`0` proofs for
  `E_{1,2π/3}(ℚ)`, `E_{3,2π/3}(ℚ)`, `E_{1,π/3}(ℚ)`, `E_{5,π/3}(ℚ)`, and
  `E_{1,arccos(-1/8)}(ℚ)`.
- [FujiwaraTorsion.lean](Papers/arxiv_1412_3258/FujiwaraTorsion.lean): Theorem 2.5 rational torsion classification
  (`8`-, `6`-, `4`-, `2`-torsion), Theorem 2.4(2), and `(a - b)^4` typo counterexamples.
- [ThetaTwoTorsion.lean](Papers/arxiv_1412_3258/ThetaTwoTorsion.lean): Remark 2.6 twist identity `E_{n,θ}^m = E_{mn,θ}`
  and `E_{n,θ}[2](F) ≃+ ZMod 2 × ZMod 2`.
- [QuadraticTorsion.lean](Papers/arxiv_1412_3258/QuadraticTorsion.lean): Proposition 3.1 torsion classification over
  `ℚ(√m)` (`T_{n,θ}(ℚ) ⊆ E_{n,θ}[2]`), non-vacuity witnesses, and counterexamples.
- [Examples.lean](Papers/arxiv_1412_3258/Examples.lean): Section 4 examples (Examples 4.1–4.4), curve-point checks, and
  printed-triple/point refutations.
- [RankCriteria.lean](Papers/arxiv_1412_3258/RankCriteria.lean): Theorem 1.1 verbatim rational criterion, sharp rank
  criteria, `(2, -1, 1, 3)` and `(2, 1, 1, 5)` counterexamples, and `(2, 1, 11, 5)` non-vacuity
  witness.
- [MainTheorems.lean](Papers/arxiv_1412_3258/MainTheorems.lean): Theorem 1.4 forward direction, Case 1 addition and
  radical formulas, Galois characterization, sharp repairs (`n ∉ {1, 2}`, `s ≤ 0`), and
  `(2, -1, 19, 6)` non-vacuity witness.
- [MainCounterexamples.lean](Papers/arxiv_1412_3258/MainCounterexamples.lean): standard-Lean-axiom refutations of
  literal Theorem 1.4 `(2) → (1)` at `(2, 1, 11, 5)` (`θ = π / 3`) and `(8, -1, 1, 10)`
  (`s ≤ 0`, `n = 1` rank-`0` `4`-torsion obstruction).

## Formalization Notes

The mathematical and computational discrepancies identified during formalization of
`arXiv:1412.3258v2` are documented below together with their sharp statement repairs and
counterexamples in `namespace Papers.arxiv_1412_3258`. Every target-paper counterexample
theorem below is proved strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

### 1. Theorem 1.1 (`main.tex:123–129, 325–345`): Rank Equivalence at `n ∈ {1, 2, 3, 6}`

- **Discrepancy (`main.tex:126–127`, `arXiv:1412.3258v2`)**: The first assertion of Theorem 1.1
  claims that for any squarefree `n > 0` with `gcd(m, n) = 1`, `mn ∉ {2, 3, 6}`, and
  `m ≠ sqf(2r(r - s))`, `n` is `(ℚ(√m), θ)`-congruent if and only if
  `rank(E_{n,θ}(ℚ(√m))) > 0`. The proof invokes Proposition 3.1 without assuming
  `T_{n,θ}(ℚ) ⊆ E_{n,θ}[2]`, which fails when `n ∈ {1, 2, 3, 6}` admits rational `4`-torsion (or
  `3`-/`6`-/`8`-torsion).
- **Counterexample**: At `(r, s, n, m) = (2, 1, 1, 5)` (`θ = π / 3`), all stated hypotheses hold
  (`m = 5 ≠ 1 = sqf(4)` and `mn = 5 ∉ {2, 3, 6}`), and `1` is `(ℚ(√5), π / 3)`-congruent via
  `(2, 2, 2)`, yet `rank E_{1,π/3}(ℚ(√5)) = 0`
  (`Papers.arxiv_1412_3258.exists_counterexample_th1_rank_equiv` in `RankCriteria.lean`).
- **Repairs**:
  - `Papers.arxiv_1412_3258.isThetaCongruentOver_ratSqrtSubfield_iff_pos_finrank`: adds
    `n ∉ {1, 2, 3, 6}` (in which case `m ≠ sqf(2r(r - s))` is not even needed).
  - `Papers.arxiv_1412_3258.isThetaCongruentOver_ratSqrtSubfield_iff_pos_finrank_of_two_torsion`:
    assumes `∀ Q ∈ T_{n,θ}(ℚ), 2 • Q = 0` alongside `m ≠ sqf(2r(r - s))`.
  - The second assertion (`n` is `(ℚ(√m), θ)`-congruent iff `n` or `mn` is `θ`-congruent over
    `ℚ`) holds verbatim (`Papers.arxiv_1412_3258.isThetaCongruentOver_ratSqrtSubfield_iff_or_mul`).
  - The paper's own boundary witness `(r, s, n, m) = (2, -1, 1, 3)` (`main.tex:132–137`, where
    `m = sqf(2r(r - s))`) is formalized in
    `Papers.arxiv_1412_3258.exists_counterexample_th1_line133_m_eq_sqf`.

### 2. Theorem 1.4 (`main.tex:182–191, 451–527`): Strict `V < W`, `n ∈ {1, 2}` Torsion Obstruction, and Case 1 `b` Formula

- **Discrepancy A (`main.tex:187`, `arXiv:1412.3258v2`)**: Statement `(1)` requires
  `0 < U ≤ V < W`. Whenever `r ≤ 2s` (`cos θ ≥ 1 / 2`), every triangle with `0 < U ≤ V`
  satisfies `W ≤ V` (`Papers.arxiv_1412_3258.IsThetaTriangle.le_of_r_le_two_mul_s` in `Defs.lean`).
  At `(r, s, n, m) = (2, 1, 11, 5)` (`θ = π / 3`), both `11` and `55` are `π / 3`-congruent over
  `ℚ`, yet no `(ℚ(√5), π / 3, 11)`-triangle satisfies `0 < U ≤ V < W`
  (`Papers.arxiv_1412_3258.exists_counterexample_th3_acute_pi_div_three` in
  `MainCounterexamples.lean` and `Papers.arxiv_1412_3258.le_and_not_lt_of_isThetaTriangle_example42`
  in `Examples.lean`).
- **Discrepancy B (`main.tex:185–190, 488`, `arXiv:1412.3258v2`)**: Even for obtuse angles
  (`s ≤ 0`) and without requiring `V < W`, the `(2) → (1)` implication fails at `n ∈ {1, 2}` when
  `n` is `θ`-congruent over `ℚ` solely via a rational `4`-torsion point (`rank E_{n,θ}(ℚ) = 0`),
  because adding a Galois anti-fixed infinite-order point `P₂` to a rational `4`-torsion point
  `P₁` gives `P + σ(P) = 2P₁` of order `2` unless `P₁` can be avoided. At
  `(r, s, n, m) = (8, -1, 1, 10)` (`s = -1 ≤ 0`, `m = 10 ≠ 1 = sqf(144)`), both `1` and `10` are
  `θ`-congruent over `ℚ`, yet Nagell–Lutz and modulo-`7`/`5` norm obstructions show that **no**
  `(ℚ(√10), θ, 1)`-triangle satisfies `W ∉ ℚ ∧ W√10 ∉ ℚ`
  (`Papers.arxiv_1412_3258.exists_counterexample_th3_obtuse_rank_zero` in
  `MainCounterexamples.lean`).
- **Discrepancy C (`main.tex:467`, `arXiv:1412.3258v2`)**: In the Case 1 addition formula
  `u = a + b √m`, the displayed formula for `b` includes an extraneous factor of `√m` (computing
  `b √m` instead of `b`), and nondegeneracy (`b ≠ 0`, `W₂² ≠ m W₁²`) requires strict inequalities
  `U₁ < V₁`, `U₂ < V₂` and distinct abscissas.
- **Repairs (`MainTheorems.lean`)**:
  - `Papers.arxiv_1412_3258.exists_triangle_add_of_rat_triangles` proves the exact Case 1
    addition and radical formulas (lines 465–483) with the extraneous `√m` removed.
  - `Papers.arxiv_1412_3258.exists_triangle_not_mem_rat_iff_galois_two_nsmul_ne_zero` gives the
    exact Galois characterization without `V < W`.
  - `Papers.arxiv_1412_3258.exists_triangle_not_mem_rat_iff_of_not_mem_one_two` establishes `(1) ↔ (2)`
    for `n ∉ {1, 2}` (dropping `V < W`), and
    `Papers.arxiv_1412_3258.exists_lt_triangle_not_mem_rat_iff_of_s_nonpos_of_not_mem_one_two`
    retains strict `0 < U ≤ V < W` when `s ≤ 0` and `n ∉ {1, 2}`.

### 3. Theorem 1.2 (`main.tex:143`) and `S ↔ T` Bijection (`main.tex:327`)

- **Discrepancy (`main.tex:143, 327`, `arXiv:1412.3258v2`)**: Both the definition of `S` (line 327)
  and the hypothesis of Theorem 1.2 (line 143) require `V < W`, which excludes acute-angle
  triangles with `r ≤ 2s` (proved in general by
  `Papers.arxiv_1412_3258.IsThetaTriangle.le_of_r_le_two_mul_s` in `Defs.lean`, and
  illustrated by the Example 4.1 Type 2 triangle `(3, 4, √13)` at `θ = π / 3` over `ℚ(√13)` on
  `main.tex:573`, where `√13 < 4` is proved in
  `Papers.arxiv_1412_3258.isThetaTriangleType2_example41` in `Examples.lean`).
- **Repair**: Dropping `V < W` and requiring only `0 < U ≤ V` yields the universal `S ↔ T`
  bijection (`Papers.arxiv_1412_3258.thetaTriangleDoublePointEquiv`) and four-type
  classification (`Papers.arxiv_1412_3258.isThetaTriangle_type_classification`) in
  `TriangleClassification.lean`.
- **Coset abscissa lower bound (`main.tex:354`, `arXiv:1412.3258v2`)**: In the proof of
  Theorem 1.2, line 354 states that translating a non-`2`-torsion point `P` by
  `E_{n,θ}[2](K)` achieves `x > [(r + s) + √(2r(r - s))] n`. Translating across `((r - s)n, 0)`
  inverts `x - (r - s)n` around `2r(r - s)n^2`, yielding the sharp lower bound
  `x ≥ [(r - s) + √(2r(r - s))] n`
  (`Papers.arxiv_1412_3258.exists_add_twoTorsion_abscissa_ge` in `TwoDivisibility.lean`).

### 4. Proposition 1.3 (`main.tex:153–179, 411–449`): Type 2 Pair and Dyadic Residue Table

- **Discrepancy A (`main.tex:156–158, 415–417, 429–431`, `arXiv:1412.3258v2`)**: A Type 2
  triangle reduces to `z² = mx² + m(r² - s²)y²`, whose squarefree coefficient pair is
  `(m, sqf(mA))` (`A = sqf(r² - s²)`) rather than `(m, A)`. Testing `(m, A)` overlooks the Hilbert
  symbol factor `(-1, m)_p`.
  - Refuted at `p = 2` (`(r, s, n, m) = (2, -1, 5, 31)`, with `(m, A) = (31, 3)` and Type 2
    triangle `(2, 10, 2√31)`) by
    `Papers.arxiv_1412_3258.exists_counterexample_prop13_type2_two` and at `p = 3`
    (`(r, s, n, m) = (2, -1, 85, 21)`, with `(m, A) = (21, 3)` and Type 2 triangle
    `(17, 20, 7√21)`) by
    `Papers.arxiv_1412_3258.exists_counterexample_prop13_type2_odd` (`LocalObstructions.lean`).
- **Discrepancy B (`main.tex:162–165, 436–439`, `arXiv:1412.3258v2`)**: For `p = 2` and odd
  `a, b`, `(2^α a, 2^β b)_2 = -1` holds at `(α, β) = (0, 1)` precisely when `(a % 8, b % 8)` lies
  in `{(3, 1), (3, 5), (5, 1), (5, 3), (5, 5), (5, 7), (7, 3), (7, 7)}` (the printed list omits
  all `(5, *)` pairs and prints `(7, 5)` for `(7, 3)`), and at `(α, β) = (1, 0)` symmetrically
  (printing `(5, 7), (7, 3)` for `(5, 5), (7, 5)`).
  - Refuted at `(m, B) = (15, 10)` and `(m, C) = (15, 10)` (both `(a % 8, b % 8) = (7, 5)`) via
    explicit Type 3 and Type 4 triangles in
    `Papers.arxiv_1412_3258.exists_counterexample_prop13_type3_two` and
    `Papers.arxiv_1412_3258.exists_counterexample_prop13_type4_two` (`LocalObstructions.lean`).
- **Repairs**: `Papers.arxiv_1412_3258.IsPrimeLocalObstruction` and
  `not_exists_isThetaTriangleType{2,3,4}_of_isPrimeLocalObstruction` in `LocalObstructions.lean`
  use `(m, sqf(mA))` for Type 2, `(m, B)` / `(m, C)` directly for Types 3 and 4, and the exact
  dyadic condition.

### 5. Theorem 2.5 (`main.tex:251`) and Theorem 2.4(2) (`main.tex:235–236`)

- **Discrepancy A (`main.tex:251`, `arXiv:1412.3258v2`)**: In citing Fujiwara's `2 × 8` torsion
  condition for `n = 1`, `r - s = (a - b)^4` is printed in place of `r - s = (a^2 - b^2)^4`.
  - Refuted in both directions by `Papers.arxiv_1412_3258.exists_counterexample_fujiwara_eightTorsion_printed`
    (`(r, s, n, a, b) = (128, 127, 1, 2, 1)`, satisfying all printed conditions with
    `T_{1,θ}(ℚ) ≇ ZMod 2 × ZMod 8`, proved under standard Lean axioms) and
    `Papers.arxiv_1412_3258.exists_counterexample_fujiwara_eightTorsion_printed_missed`
    (`(128, 47, 1)`, realizing `ZMod 2 × ZMod 8` via Mazur's torsion theorem while failing the
    printed equation).
  - Repaired by `Papers.arxiv_1412_3258.IsFujiwaraEightTorsionParam` in `FujiwaraTorsion.lean`.
- **Discrepancy B (`main.tex:235–236`, `arXiv:1412.3258v2`)**: Theorem 2.4(2)
  relies on the standing `Squarefree n` convention from `main.tex:106` (which is needed when e.g.
  `n = 9 = 1 · 3^2`, where `rank E_{9,π/3}(ℚ) = rank E_{1,π/3}(ℚ) = 0` while `9` is
  `π / 3`-congruent via `(6, 6, 6)`). Restored explicitly in
  `Papers.arxiv_1412_3258.isThetaCongruentOver_rat_iff_pos_finrank`.

### 6. Proposition 3.1 (`main.tex:287–322`): Abscissa Formula and `T_{n,θ}(ℚ) ⊆ E[2]` Hypothesis

- **Discrepancy A (`main.tex:293–294`, `arXiv:1412.3258v2`)**: Case (1) prints the `4`-torsion
  abscissas as `(nh)^2 ± nd√m` instead of `(r - s)n ± nd√m = d^2 m / h^2 ± nd√m` (`2rn = (nh)^2`
  whereas `(r - s)n = d^2 m / h^2`).
  - Refuted at `(r, s, n, m) = (8, 3, 1, 5)` by
    `Papers.arxiv_1412_3258.exists_counterexample_prop31_case1_printed_xcoord`
    (`QuadraticTorsion.lean`).
- **Discrepancy B (`main.tex:287–303, 312`, `arXiv:1412.3258v2`)**: The statement omits the
  condition `T_{n,θ}(ℚ) ≃+ ZMod 2 × ZMod 2` assumed on line 312, which can fail when
  `n ∈ {1, 2, 3, 6}` even with `mn ∉ {2, 3, 6}` and `m ≠ sqf(2r(r - s))`.
  - Refuted at `(r, s, n, m) = (2, 1, 1, 5)` by
    `Papers.arxiv_1412_3258.exists_counterexample_prop31_without_rational_two_torsion`
    (`QuadraticTorsion.lean`).
- **Repairs**: `QuadraticTorsion.lean` uses the exact abscissa `(r - s)n ± nd√m` and assumes
  `T_{n,θ}(ℚ) ⊆ E_{n,θ}[2]` (preserved for Cases (1)–(2) where `gcd(m, n) = 1` forces
  `n ∈ {1, 2}`, verified non-vacuous by `nonvacuity_prop31_case1` and `nonvacuity_prop31_case2`),
  or directly for `n ∉ {1, 2, 3, 6}` (`torsion_thetaCongruentCurve_ratSqrtSubfield_of_not_mem`).

### 7. Section 4 Worked Examples (`main.tex:548–660`)

The following computational and typographical slips in Section 4 (`arXiv:1412.3258v2`) are
explicitly refuted and replaced by exact curve points and triangles in `Examples.lean`:

- **Example 4.1 (`main.tex:563–597`)**: `2P₁` on `E_{39,π/3}` is
  `(1849 / 16, -91805 / 64)` rather than `(1894 / 16, -91805 / 64)` (`not_equation_example41_printed_double`),
  giving Type 1 `Q = (1849 / 208, 91805√13 / 10816)` rather than `(1894 / 208, 91805√13 / 416)`
  (`not_equation_example41_type1_printed_point`). The Type 3 and Type 4 points on `E_{3,π/3}` are
  `(1600 / 9, 18040√13 / 27)` and `(24964 / 2601, 1262578√13 / 132651)` rather than
  `(1600 / 3, 18040√13 / 9)` (`not_equation_example41_type3_printed_point`) and
  `(24964 / 51, 1002352√13 / 51)` (`not_equation_example41_type4_printed_point`).
- **Example 4.2 (`main.tex:613–617`)**: The printed combined triple for
  `(n, m) = (11, 5)` has a negative third coordinate (`not_isThetaTriangle_example42_printed`),
  replaced by `isThetaTriangle_combined_example42`.
- **Example 4.3 (`main.tex:630–640`)**: On `E_{17,2π/3}`, the Type 1 and Type 2 points are
  `(47089 / 208, 9325575√13 / 10816)` and `(4693 / 4, 87837√13 / 8)` rather than
  `(47089 / 16, 9325575√13 / 10816)` (`not_equation_example43_type1_printed_point`) and the
  repeated `(13 / 4, 7√13 / 8)` (`not_equation_example43_type2_printed_point`).
- **Example 4.4 (`main.tex:644–660`)**: Line 646 prints `(ℚ, 2π / 3, 6)` instead of
  `(ℚ, 2π / 3, 19)` for `(544 / 105, 1995 / 136, 254659 / 14280)`
  (`not_isThetaTriangle_rat_example44_printed_six`), and lines 655–658 have strictly negative `V`
  and `W` (`not_isThetaTriangle_example44_printed`), replaced by `isThetaTriangle_combined_example44`.
