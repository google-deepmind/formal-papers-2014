# Formalization of *On the "cracking" scheme in the paper "A directional coupler attack against the Kish key distribution system" by Gunn, Allison and Abbott* (`arXiv:1405.2034`)

## Source & Attribution

- **Title**: *On the "cracking" scheme in the paper "A directional coupler attack against the Kish key distribution system" by Gunn, Allison and Abbott*
- **Author(s)**: Hsien-Pu Chen, Laszlo B. Kish, Claes-Goran Granqvist, Gabor Schmera
- **Copyright**: Copyright © 2014 Hsien-Pu Chen, Laszlo B. Kish, Claes-Goran Granqvist, Gabor Schmera (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1405.2034 (`arXiv:1405.2034`); DOI: https://doi.org/10.2478/mms-2014-0033
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This Lean 4 formalization proves the mathematical results in Sections 1, 2, and 3 (Eqs. (1)–(24) and Figs. 2–5) of Chen, Kish, Granqvist, and Schmera (`arXiv:1405.2034`) unconditionally under standard Lean axioms inside `namespace Papers.arxiv_1405_2034`.

Experimental design commentary and qualitative instrumentation discussions in Sections 3.2–3.3 and Section 4 (which contain no formal mathematical claims beyond Gaussian closure of linear combinations) are represented through the exact Gaussian preservation theorem (`hasLaw_linearComb_gaussianReal`) and the quantitative Pinsker sample-complexity and parasitic DC-artifact theorems.

## Module Overview

| Module | Source sections | Main results |
| :--- | :--- | :--- |
| `Papers.arxiv_1405_2034.WaveModel` | §§1, 2.1–2.2 (Eqs. 1–5, 17–18) | Directional derivatives of Eq. (1) (`deriv_singleVelocityWave_add_mul_space`, `deriv_singleVelocityWave_sub_mul_space`), distinct directional phase velocities for mixed resistor states (`phaseVelocityRight_ne_phaseVelocityLeft`), exact separator extraction on Eq. (4)–(5) (`quasiStaticWave_separator_bob`, `quasiStaticWave_separator_alice`), and wrong-guess variance invariance (`wrongGuessWave_bob_variance`, `wrongGuessWave_alice_variance`). |
| `Papers.arxiv_1405_2034.CircuitModel` | §§2.1–2.3, 3.4 (Figs. 2–5, Eqs. 6, 11–23) | Passive lumped-impedance loop `KLJNLoop`, unique KVL/Ohm solution (`KLJNLoop.kvl_ohm_unique`), frequency- and time-domain lossless separators (`KLJNLoop.frequencyDomain_separator_bob`, `timeDomain_separator_bob`), exact `L²` complex-mode Bochner-integral PSDs and imbalance (`KLJNLoop.voltage1PSD_sub_voltage2PSD`), lossless active-power orthogonality (`integral_nodeVoltage2_mul_star_current_re_eq_zero`), repaired Eq. (21) Pythagorean sign-invariance (`variance_add_eq_variance_sub_of_covariance_eq_zero`, `integral_norm_sq_lossless_separator_node1_alice`), lossy integral orthogonality and separator PSD (`integral_nodeVoltage2_mul_star_lossy_integral_re_eq_zero`, `integral_norm_sq_lossy_separator_node2`, `integral_mul_deriv_eq_zero_of_periodic`), Gaussian linear-combination closure (`hasLaw_linearComb_gaussianReal`), parasitic DC drop and time-derivative enhancement (`dc_lossless_voltage_drop_eq_zero`, `dc_lossy_voltage_drop_ne_zero`, `dc_lossy_node2_distinguishes_swap`, `dc_lossy_separator_enhancement`), and unconditional intended-domain non-vacuity (`circuitModel_nonvacuity_witness`). |
| `Papers.arxiv_1405_2034.GaussianSecurity` | §§2.1, 2.4, 3.1 (Eqs. 7–9, 24) | Closed-form 1D real Gaussian KL divergence (`klDiv_gaussianReal`), `N`-fold product additivity (`klDiv_pi_const`), strict additive-variance contraction (`klDiv_pi_gaussianReal_add_variance_lt`, `relVarDiff_add_const_lt`, `tvDist_gaussianReal_add_variance_le`), Section 2.4 security comparisons for lossless and lossy cables (`gaa_lossless_klDiv_lt_scheuerYariv`, `gaa_lossy_klDiv_lt_scheuerYariv`, `gaa_zero_info_of_zero_impedance`), Eq. (24) relative mean-square bound (`relVarDiff_lossy_lt_sq_div_mul`, `eq24_gaa_circuit_relVarDiff_lt`), Eqs. (7)–(8) scaling (`eq7_eq8_guessing_probability_scaling`), and unconditional Pinsker sample-complexity bounds (`bayesGuessProb_le_of_gaussianReal_pi`, `gaa_few_correlation_times_bound`, `gaa_sample_complexity_lower_bound`). |

## Formalization Notes

During formalization of `arXiv:1405.2034`, four local algebraic/typographical discrepancies in the source expressions were identified, verified with compiling witnesses under standard Lean axioms, and repaired without affecting any of the paper's main physical or security conclusions:

1. **Right-hand side swap in d'Alembert directional equations (Section 1, Eqs. 2–3 of `arXiv:1405.2034`):**
   From `U(t, x) = U₊(t - x / v) + U₋(t + x / v)` (Eq. 1), the chain rule gives `∂_t U + v ∂_x U = 2 U₋'(t + x / v)` and `∂_t U - v ∂_x U = 2 U₊'(t - x / v)`, exchanging `U₊` and `U₋` relative to the printed Eqs. (2)–(3). The concrete counterexamples `Papers.arxiv_1405_2034.literal_eq2_counterexample` and `Papers.arxiv_1405_2034.literal_eq3_counterexample` verify the discrepancy, while `deriv_singleVelocityWave_add_mul_space` and `deriv_singleVelocityWave_sub_mul_space` prove the corrected identities. Notably, Eqs. (17)–(18) in Section 2.2 already use the consistent sign pairing (`∂_t U + v₊ ∂_x U = U_B'` for Bob's left-propagating wave from `x = D`, and `∂_t U - v₋ ∂_x U = U_A'` for Alice's right-propagating wave from `x = 0`).

2. **Voltage-drop and current-direction sign convention in Eqs. (13)–(16) (Section 2.1, Fig. 3 and Section 2.2, Eqs. (13)–(16) of `arXiv:1405.2034`):**
   With Alice at `x = 0` (`U₁`), Bob at `x = D` (`U₂`), and `U₁₂ = U₁ - U₂`, setting `I₁₂ = U₁₂ / (j ω L_c)` directs current from node 1 to node 2, under which Kirchhoff's voltage law at Bob's end gives `U₂ - R_B I₁₂ = U_B` rather than `U₂ + R_B I₁₂ = U_B` (verified in `Papers.arxiv_1405_2034.KLJNLoop.literal_eq14_eq16_sign_counterexample`). Taking the spatial increment `(U₂ - U₁) / D` and directing current `I = (U₂ - U₁) / Z_c` from node 2 to node 1 makes Eqs. (14), (16), (17), (18), and (19) simultaneously exact (`KLJNLoop.kvl_bob`, `KLJNLoop.kvl_alice`, `KLJNLoop.frequencyDomain_separator_bob`, `KLJNLoop.frequencyDomain_separator_alice`).

3. **Sign placement and factor of 2 in Eq. (21) (Section 2.2, Eq. (21) of `arXiv:1405.2034`):**
   Eq. (21) prints `⟨U_x²(t)⟩ = ⟨U₁²(t)⟩ + R_A² ⟨I²(t)⟩ = ⟨U₁²(t)⟩ - R_A² ⟨I²(t)⟩`. The second literal equality fails whenever `R_A ≠ 0` and `⟨I²⟩ > 0` (proved in `Papers.arxiv_1405_2034.literal_eq21_sign_typo_disproof`), and Eq. (19) defines `2 U_x = U₁ + R_A I` (so the left-hand side of the mean-square identity is `⟨(2 U_x)²⟩ = 4 ⟨U_x²⟩`). Matching the prose preceding Eq. (21) in Section 2.2 and Fig. 4 of `arXiv:1405.2034`, the sign flip acts inside the square: `Var(U₁ + R_A I) = Var(U₁) + R_A² Var(I) = Var(U₁ - R_A I) = Var(U_A)`, proved both for arbitrary uncorrelated `L²` real random variables (`variance_add_eq_variance_sub_of_covariance_eq_zero`) and exactly in the lossless spectral model (`integral_norm_sq_lossless_separator_node1_alice`).

4. **Missing square in the numerical evaluation of Eq. (24) (Section 3.1, Eq. (24) of `arXiv:1405.2034`):**
   For `R_c = 0.07 Ω`, `R_A = 10³ Ω`, and `R_B = 10⁴ Ω`, the paper writes `R_c² / (R_A R_B) = 0.07 / (10³ 10⁴) = 7 × 10⁻⁹`, omitting the square on `0.07`. As proved in `Papers.arxiv_1405_2034.literal_eq24_arithmetic_disproof` and `eq24_exact_evaluation`, the exact value is `0.07² / (10³ · 10⁴) = 4.9 × 10⁻¹⁰`, which strengthens the paper's stated upper bound `< 10⁻⁸` (verified for the exact circuit imbalance in `eq24_gaa_circuit_relVarDiff_lt`).
