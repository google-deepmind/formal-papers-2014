# Hardy–Littlewood Conjecture and Exceptional Real Zeros (`arXiv:1407.7289v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Hardy-Littlewood Conjecture and Exceptional real Zero* (`arXiv:1407.7289v2`, July 2014) by JinHua Fei.

## Source & Attribution

- **Title**: *Hardy-Littlewood Conjecture and Exceptional real Zero* (`arXiv:1407.7289v2`; later arXiv catalog metadata under `1407.7289` reflects a 2025 revision with a different title)
- **Author(s)**: JinHua Fei
- **Copyright**: Copyright © 2014 JinHua Fei (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1407.7289 (`arXiv:1407.7289v2`); arXiv math.GM (2014)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Axiom Disclosure

Every declaration in `Papers/arxiv-1407.7289/` is verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero external megatheorems:

- **Conditional open-conjecture assumption**: As in `arXiv:1407.7289v2`, the Goldbach multiple lower bounds (`lemma1_odd_goldbach_lower_bound`, `lemma1_even_goldbach_lower_bound`), the first-part second-moment lower bounds (`first_part_lower_bound_odd`, `first_part_lower_bound_even`), the main theorem (`theorem_exceptionalZero_bound`, `theorem_exceptionalZero_bound_odd_general`), and the closing extended-moduli bounds (`remark_extended_moduli_4q`, `remark_extended_moduli_8q`, `remark_extended_moduli_8q_odd_char`) assume the open Hardy–Littlewood Goldbach asymptotic conjecture via the explicit hypothesis `(hHL : Nat.HardyLittlewoodGoldbachConjecture)` defined in `PaperLib.NumberTheory.AsymptoticBasis.HardyLittlewood`.
- **Unconditional ingredients**: Lemma 2 (orthogonality of additive exponentials), Lemma 3 (the Landau–Page prime counting theorem in arithmetic progressions from Montgomery–Vaughan, *Multiplicative Number Theory I*, Corollary 11.20, proved under standard Lean axioms in `PaperLib.NumberTheory.Sieve.LandauPageProgression`, together with asymptotic and uniform remainder bounds for $\mathrm{Li}(x)$ and $\mathrm{Li}_\beta(x)$), Lemma 4 (shifted primitive Gauss sums), Lemma 5 (squarefreeness of odd primitive real conductors and Gauss sum sign evaluation), Lemma 6 (Ramanujan sum second moment and character orthogonality), the second-part asymptotic upper bound on the exponential-sum second moment, and the composite/extended non-vacuity witnesses (`q = 15`, `4q = 20`, `8q = 24`) hold unconditionally under standard Lean axioms.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-1407.7289/GoldbachAdditive.lean` | Normalized additive exponential `eAdd`, double-sum formula `goldbachPrimePairCount_eq_double_sum_real` for `Nat.goldbachPrimePairCount` using `Real.twinPrimeConstant`, Euler-product totient identity `totient_ratio_eq_prod_primeFactors`, Lemma 1 (`lemma1_odd_goldbach_lower_bound`, `lemma1_even_goldbach_lower_bound`), and Lemma 2 (`lemma2_exp_sum_orthogonality`, `lemma2_nat_exp_sum_orthogonality`). |
| `Papers/arxiv-1407.7289/CharacterSums.lean` | Standard Gauss sum `gaussSumStd`, Lemma 4 (`lemma4_gaussSum_shift`), odd conductor squarefreeness (`squarefree_of_odd_isPrimitive_isQuadratic`), Lemma 5 (`lemma5_quadratic_gaussSum_sign`, `gaussSum_of_isPrimitive_isQuadratic_odd`), extended-modulus Gauss sums (`gaussSum_mod_four_odd`, `gaussSum_mod_eight_even`, `gaussSum_extended_four_mul`, `gaussSum_extended_eight_mul_product`), and Lemma 6 (`lemma6_part1_ramanujan_sq`, `lemma6_part2_char_ramanujan_orthog`). |
| `Papers/arxiv-1407.7289/PrimeCountingAsymptotics.lean` | Lemma 3 (`lemma3_landauPage_primeCountingMod`, `lemma3_logIntegral_asymp`, `lemma3_logIntegralPow_asymp`), odd-prime exponential sum `primeExpSum`, and coprime residue-class decomposition (`primeExpSum_eq_coprime_residue_sum_add`). |
| `Papers/arxiv-1407.7289/SecondMomentLower.lean` | Exponential-sum second moment `primeExpSumSecondMoment`, exact prime-pair divisibility identity (`primeExpSumSecondMoment_eq_natCast`), and conditional lower bounds (`first_part_lower_bound_odd`, `first_part_lower_bound_even`). |
| `Papers/arxiv-1407.7289/SecondMomentUpper.lean` | Pointwise Ramanujan–Gauss approximation (`second_part_primeExpSum_approx`) and unconditional Landau–Page second-moment upper bound (`second_part_asymptotic_upper_bound`). |
| `Papers/arxiv-1407.7289/MainTheorem.lean` | Scale comparison (`synthesis_normalized_rpow_ineq`, `synthesis_rpow_bound_at_scale`), large- and bounded-modulus real-zero bounds (`large_moduli_exceptionalZero_bound`, `small_moduli_real_zero_bound`, `unified_odd_primitive_real_zero_bound`), the main theorem (`theorem_exceptionalZero_bound`, `theorem_exceptionalZero_bound_odd_general`), closing extended-moduli remarks (`remark_extended_moduli_4q`, `remark_extended_moduli_8q`, `remark_extended_moduli_8q_odd_char`), and intended-domain witnesses (`nonvacuity_composite_odd_modulus_15`, `nonvacuity_extended_4q_modulus_20`, `nonvacuity_extended_8q_modulus_24`). |

## Supporting `PaperLib` Modules

- `PaperLib.NumberTheory.AsymptoticBasis.HardyLittlewood`: ordered odd-prime Goldbach count `Nat.goldbachPrimePairCount`, twin-prime constant `Real.twinPrimeConstant`, coprime singular-series product `Nat.goldbachCoprimeEulerProd`, open conjecture `Nat.HardyLittlewoodGoldbachConjecture`, and Euler-totient ratio monotonicity.
- `PaperLib.NumberTheory.Sieve.LandauPageZeros`: weighted offset logarithmic integral `Real.logIntegralPow`, integration-by-parts asymptotic remainders, and Landau–Page real-zero simplicity and uniqueness.
- `PaperLib.NumberTheory.Sieve.LandauPageTwisted`: twisted Chebyshev function contour bounds with optional Landau–Page exceptional-zero secondary term.
- `PaperLib.NumberTheory.Sieve.LandauPageProgression`: unconditional Landau–Page prime number theorem in arithmetic progressions for `Nat.primeCountingMod`.
