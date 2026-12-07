# Cauchy's Equations and Ulam's Problem (`arXiv:1406.1979v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ali Sadeghi's paper *"Cauchy's Equations and Ulam's Problem"* (`arXiv:1406.1979v1`, June 2014).

## Formalization Notes

All references below are to the compiled LaTeX paper (`arXiv:1406.1979v1`). For each false mathematical claim under the paper's standing assumptions, the Lean 4 formalization provides an explicit counterexample or unsatisfiability proof together with a sharp amended theorem; purely typographical or definitional discrepancies and necessary domain guards are noted directly.

1. **Definition 1.2, eq. `(1.2)`**: The right-hand argument of `d` prints `G_2[f(g_1(x,y)), f(g_2(x,y))]` instead of `G_2[f(g_3(x,y)), f(g_4(x,y))]`. `IsHURStable` in `Defs.lean` uses `(g_3, g_4)` as in eq. `(1.1)`.

2. **Theorem 1.9 (Székelyhidi)**:
   - The printed equation `f(1)f(xy) = g(x)f(y)` and conclusion `f(x) = g(x)f(1)` fail when `f(1) = 0` and `g ≡ 0` (`szekelyhidi_counterexample` in `ClassicalStability.lean`).
   - Placing `∃ δ > 0` outside `∀ f` in `IsSuperstable` fails even for `f(xy) = g(x)f(y)`: on `S = Multiplicative ℝ` with `g ≡ 1`, `M_1 = M_2 ≡ 1`, the family `f_C(x) = C + (1/2) sin(toAdd x)` satisfies `‖f_C(x * y) - g(x) f_C(y)‖ ≤ min 1 1` for every `C ∈ ℝ` without solving the equation or obeying any uniform `f`-independent bound (`szekelyhidi_quantifier_counterexample`).
   - Adjusted formulations (`szekelyhidi_exponential_superstability`, `szekelyhidi_exponential_superstability_monoid`) state the per-function disjunction `(∃ δ > 0, ∀ x, ‖f x‖ ≤ δ) ∨ ...` for `f(xy) = g(x)f(y)`.

3. **Corollaries 2.4, 2.6, 2.8, and 2.9 (unbounded-`g(N_{g,ψ})` corollaries)**:
   - Unboundedness of `f(N_{f,ψ})` or `g(N_{g,ψ})` does not force `inf_{a ∈ N} ψ(a, y)/(|g(a)| - 1) = 0` when `ψ(a, y)` grows with `a`. `cor_897_counterexample` (on the zero-multiplication semigroup `ZeroMulNat`) and `cor_homo3_counterexample` (on `(ℕ, *)`) construct explicit non-multiplicative functions satisfying all stated hypotheses.
   - Corollaries 2.6 and 2.9 also evaluate `f(1)` without assuming an identity element in `S`, and Corollary 2.9 prints `f(1)f(xy) = g(x)f(y)` with `g : S → ℂ` while taking `B` to be a complex Banach algebra. Adjusted formulations (`cor_897_repair`, `cor_homo3_repair`, `cor_1014_repair`, `cor_homo4_repair`) assume `⨅ a ∈ N, ψ(a, y)/(‖ĝ a‖ - 1) = 0` and `CommMonoid S` (plus `f ≠ 0` when deducing multiplicativity of `g`).

4. **Theorem 2.10, Corollaries 2.11–2.12, and Theorem 2.13 (Czerwik)**:
   - Theorem 2.10 assumes only `g(x_0) = 1_B` for an arbitrary fixed `x_0 ∈ S`, without requiring `x_0` to act as a left identity (`∀ y, x_0 * y = y`), and the proof uses `‖1_B‖ = 1`. On `S = Multiplicative ℕ` with `x_0 = Multiplicative.ofAdd 1`, `g(n) = 2^n / 2`, `h(n) = 2^n`, `f(n) = 2^n / 2`, and `ψ ≡ 0`, all stated hypotheses hold while no `T` satisfies both error bounds since `f(1) = 1/2 ≠ 1 = h(1)` (`thm_3_12_counterexample`). The adjusted formulation `thm_3_12_pexider_banach_alg` adds `∀ y, x_0 * y = y` and `[NormOneClass B]`.
   - Corollaries 2.11 and 2.12 fail even on a commutative monoid with `g(1) = 1` and `B = ℂ`: unboundedness of `g(N_{g,ψ})` does not force the `ψ̃`/`ψ̂` infima to vanish, and constant `ψ ≡ ε > 0` yields only `h(xy) = g(x)h(y)`, `h(x) = h(1)g(x)`, and `‖f(y) - h(y)‖ ≤ ε` (`cor_homo5_sharp_stability`), not `f = h`, `f(xy) = g(x)h(y)`, or `f(x) = f(1)g(x)`. On `S = Multiplicative ℕ` with `g(n) = h(n) = 2^n`, `f(n) = 2^n + 1`, and `ψ ≡ 1`, all stated hypotheses hold while all three conclusions fail (`cor_homo5_counterexample`). Adjusted formulations add vanishing `ψ̃`/`ψ̂` infima (`cor_q0_1_repair`) or `f = h` (`cor_homo5_repair`).
   - In Theorem 2.13 (Czerwik's theorem), `h : ℝ × E → ℝ^+` is a domain typo for `h : ℝ × V → ℝ^+`; `czerwik_homogeneous_stability` uses `h : ℝ → V → ℝ`.

5. **Theorem 3.1 and Corollary 3.2 (Section 3 additive/logarithmic semigroup theorems)**:
   - The standing hypotheses `|f(xy) - f(x) - f(y)| ≤ φ(x, y)`, `|f(x)| ≤ ψ(x)`, `ψ(xp) ≤ ψ(x)`, `Re(f(p)) > 0`, and `∑ φ(p, p^{m+1}) < ∞` are mutually contradictory: `ψ(xp) ≤ ψ(x)` forces `|f(p^{n+1})| ≤ ψ(p)`, whereas summability of `φ(p, p^{m+1})` forces `Re(f(p^{n+1})) ≥ (n+1) Re(f(p)) - C → ∞` (`thm_4_1_hypotheses_unsatisfiable`, `cor_4_10_hypotheses_unsatisfiable`).
   - Additionally, Section 3 defines `\widehat{ℂ} = {z ∈ ℂ | -π < arg(z) ≤ π}`, on which `Complex.exp` is `2πi`-periodic rather than injective (`not_injOn_exp_principalArgDomain`). Sharp exponential-strip repairs are given in `thm_4_1_exponential_strip_repair` and `cor_4_10_exponential_repair`.

6. **Corollary 4.2**:
   - Hyperstability of `f(x+y) = f(x) + f(y)` with control `ε(‖x‖^p + ‖y‖^q)` is false for `p < 0` and every `q ∈ [0, 1]`: at `q = 0`, `f(x) ≡ ε` is a counterexample (`cor_2r_counterexample_zero`), and for `0 < q ≤ 1` on any nontrivial normed space, `f(x) = (ε/2)‖x‖^q • e` satisfies the bound without being additive (`cor_2r_counterexample_pos`). The adjusted formulation `cor_2r_hyperstable_neg` holds for `p < 0` and `q < 0`.

7. **Section 4 asymptotic family `\mathfrak{S}` (Corollary 4.4 and Theorem 4.6)**:
   - Verbatim `\mathfrak{S}` quantifies over all `x_0, y_0`, making it empty at `x_0 = y_0 = 0` (`asympRadiusSetVerbatim_empty`), and `ρ_2(x, y) = ‖x + y‖` fails `ρ(x + n x_0, y + n y_0) → ∞` along `y_0 = -x_0` (`rho2_not_mem_asympRadiusSet`). The formalization uses `asympRadiusSet` (`(x_0 ≠ 0 ∨ y_0 ≠ 0)`) and proves `rho2_asymp_additive_iff` directly.

8. **Theorem 4.5**:
   - The unilateral Cesàro condition `(1/n) ∑_{i=0}^{n-1} ψ(x + i • x_0, x_0) → 0` fails to control `ψ(e, y)`. On `(ℕ, +)` with `e = 0`, `f(0) = g(0) = 0`, `f(n+1) = g(n+1) = n + 2`, `h(n) = n`, all hypotheses hold while `f, g` are non-additive (`thm_5_5_counterexample`). Adjusted formulations add `∀ y, ψ(e, y) = 0` or the symmetric Cesàro hypothesis (`thm_5_5_pexider_asymptotic_repair_of_left_zero`, `thm_5_5_pexider_asymptotic_repair`).

9. **Theorem 5.8**:
   - The printed second bound `‖g x - T x‖ ≤ (L / (1 - L)) * ((ψ̃ x + ψ x) / ‖p x‖)` is false (`thm_6_10_counterexample`: on `S = ℕ`, `ρ(n) = n + 1`, `p ≡ 100`, `L = 1/10`, `f ≡ 0`, `g(0) = -1/100`, `g(n+1) = 0` gives `1/100 > 1/300`).
   - Deducing `ψ̃(ρ x) ≤ L ‖p(ρ x)‖ ψ̃ x` from `‖f(ρ x) - g(ρ x)‖ ≤ L ‖f x - g x‖` also requires `1 ≤ ‖p x‖` (even constant `p ≡ 1/100` fails in `thm_6_10_small_p_counterexample`) or replacing `‖f(ρ x) - g(ρ x)‖ ≤ L ‖f x - g x‖` by the weighted contraction `‖f(ρ x) - g(ρ x)‖ ≤ L ‖p x‖ ‖f x - g x‖`. Adjusted formulations (`thm_6_10_pexider_linear_repair`, `thm_6_10_pexider_linear_repair_weighted`) prove `‖g x - T x‖ ≤ ((1 - L) ψ x + L ψ̃ x) / ((1 - L) ‖p x‖)`.

10. **Theorem 5.10, Corollary 5.11, and Theorem 5.12**:
    - Theorem 5.10 and Corollary 5.11 print the tautology `ρ_i ρ_j = ρ_i ρ_j` instead of commutativity `ρ_i ∘ ρ_j = ρ_j ∘ ρ_i`.
    - Corollary 5.11 omits the norm around `c_i` in the denominator and omits any cross-control relating `ψ_i` and `ρ_j` for `i ≠ j` (`cor_6_20_counterexample` on `ℕ × ℕ`). `cor_6_20_repair` adds `∀ i j ∈ J, i ≠ j → ∀ x, ψ i (ρ j x) ≤ ψ i x`.
    - Theorem 5.12 prints `ψ_i(x) = φ(i, x)` instead of `φ(x, i)` and fails when `φ(x, y)` is unbounded in `y` off the `i`-orbits or `⨅ i, φ(x, i)/((1 - L_i)|g i|) ≠ 0` (`thm_2062_counterexample`, `thm_2062_commMonoid_counterexample`). Adjusted formulations are given in `thm_2062_repair` and `thm_2062_repair_mul`.

11. **Skof Theorems 1.11, 1.12, 4.3, Corollary 4.4, and Theorem 4.6 (`[Nontrivial E₁]`)**:
    - On a trivial (subsingleton) domain `E₁ = {0}`, `‖x‖ + ‖y‖ > a` is vacuously false and the filter `‖x‖ + ‖y‖ → ∞` is `⊥`, so any nonzero constant map `f ≡ 1` satisfies the hypotheses without being additive (`skof_trivial_domain_counterexample` in `ClassicalStability.lean`). The formalizations add the necessary `[Nontrivial E₁]` guard.

12. **Corollary 5.7 (`a ≠ 0` and `p < 0` on `X \ {0}`)**:
    - The source statement for `f(a x) = k f(x)` with control `‖x‖^p` omits `a ≠ 0` (when `a = 0`, `‖a‖ < 1`, and `p = 0`, `f(0) = k f(x)` forces `f` to be constant, failing for `k = 1/2` and bounded `f`, e.g. `f(0) = 0`, `f(x) = 1` for `x ≠ 0`) and evaluates `‖0‖^p` for `p < 0`. `cor_1841_scaling_homog_hur` adds `a ≠ 0` and restricts to `0 ≤ p` on `X`, while `cor_1841_scaling_homog_hur_nonzero` covers all four cases including `p < 0` on `X \ {0}`.

## Source & Attribution

- **Title**: *Cauchy's Equations and Ulam's Problem*
- **Author(s)**: Ali Sadeghi
- **Copyright**: Copyright © 2014 Ali Sadeghi (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1406.1979v1 (`arXiv:1406.1979v1`); arXiv math.CA (2014)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Every compiled definition, theorem, and corollary in `arXiv:1406.1979v1` is formalized on canonical `Mathlib` and `PaperLib` carriers (`WeightedFunctionSpace`, `ContractingWith.diaz_margolis_alternative`, `WeightedFunctionSpace.exists_addMonoidHom_hyers`, `WeightedFunctionSpace.exists_addMonoidHom_rassias`), including explicit counterexamples and adjusted formulations for statements in the preprint that fail verbatim (documented in `## Formalization Notes`).

## Module Map

| Module | Source Coverage | Key Declarations |
| --- | --- | --- |
| `Papers.arxiv_1406_1979.Defs` | Sec. 1.1, 1.4, 2, 4, 5.1 | `TwoVarFuncEq`, `SingleVarFuncEq`, `IsHURStable`, `IsHUStable`, `IsSuperstable`, `IsHyperstable`, `IsSingleVarCHURStable`, `superstabSet`, `scalarLocus`, `scalarExtract`, `asympRadiusSet` |
| `Papers.arxiv_1406_1979.ClassicalStability` | Sec. 1 (Theorems 1.5–1.15) | `hyers_additive_stability`, `rassias_additive_stability`, `gajda_counterexample`, `baker_exponential_superstability`, `szekelyhidi_exponential_superstability`, `gavruta_mixed_superstability`, `skof_restricted_additive`, `skof_asymptotic_additive`, `diaz_margolis_alternative_paper`, `banach_contraction_principle_paper` |
| `Papers.arxiv_1406_1979.ExponentialSuperstability` | Sec. 2 (Theorems 2.3–2.13) | `baker_proof_via_contraction`, `thm_3_3_pexider_exp_hur`, `cor_912_exp_superstab`, `thm_3_10_banach_alg_hur`, `thm_3_12_pexider_banach_alg`, `cor_homo5_repair`, `czerwik_homogeneous_stability` |
| `Papers.arxiv_1406_1979.AdditiveSemigroup` | Sec. 3 (Theorem 3.1, Corollary 3.2) | `thm_4_1_hypotheses_unsatisfiable`, `cor_4_10_hypotheses_unsatisfiable`, `thm_4_1_exponential_strip_repair`, `cor_4_10_exponential_repair` |
| `Papers.arxiv_1406_1979.AdditiveAsymptotic` | Sec. 4 (Theorems 4.1–4.7) | `thm_5_1_additive_hyperstable`, `cor_2r_counterexample_zero`, `cor_2r_counterexample_pos`, `cor_2r_hyperstable_neg`, `skof_complex_additive_iff`, `thm_5_5_pexider_asymptotic_repair`, `thm_5_7_pexider_asymp_iff`, `thm_5_8_joung_jensen_iff` |
| `Papers.arxiv_1406_1979.LinearSystems` | Sec. 5 (Theorems 5.1–5.8) | `thm_6_1_linear_hur`, `cor_gaj_linear_counterexample`, `thm_6_5_linear_perm_hur`, `cor_1841_scaling_homog_hur`, `cor_1841_scaling_homog_hur_nonzero`, `thm_6_10_pexider_linear_repair` |
| `Papers.arxiv_1406_1979.CommonLinearSystems` | Sec. 5.1 (Theorem 5.10–Theorem 5.12) | `thm_6_15_chur_system`, `cor_6_20_counterexample`, `cor_6_20_repair`, `thm_2062_repair`, `thm_2062_repair_mul` |
| `Papers.arxiv_1406_1979` | Umbrella export | Public re-export of all seven submodules |
