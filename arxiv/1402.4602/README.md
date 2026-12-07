# New Quantitative Deformation Lemma and New Mountain Pass Theorem (`arXiv:1402.4602`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Liang Ding, Fode Zhang, and Shiqing Zhang, *New Quantitative Deformation Lemma and New Mountain Pass Theorem* (`arXiv:1402.4602`, submitted 2014-02-19, updated 2014-08-21).

## Source & Attribution

- **Title**: *New Quantitative Deformation Lemma and New Mountain Pass Theorem*
- **Author(s)**: Liang Ding, Fode Zhang, Shiqing Zhang
- **Copyright**: Copyright © 2014 Liang Ding, Fode Zhang, Shiqing Zhang (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1402.4602 (`arXiv:1402.4602v2`, submitted 2014-02-19, updated 2014-08-21); arXiv math.FA (2014)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

The notes below record mathematical statement discrepancies and proof obstructions observed while formalizing Liang Ding, Fode Zhang, and Shiqing Zhang, *New Quantitative Deformation Lemma and New Mountain Pass Theorem* (`arXiv:1402.4602`, `main.tex`, submitted 2014-02-19, updated 2014-08-21). Each discrepancy is witnessed by compiling counterexamples or structural obstruction lemmas in [`Papers/arxiv_1402_4602/Errata.lean`](Papers/arxiv_1402_4602/Errata.lean), paired with an amended theorem in [`Deformation.lean`](Papers/arxiv_1402_4602/Deformation.lean) or [`MountainPass.lean`](Papers/arxiv_1402_4602/MountainPass.lean).

*(Numbering note: in Section 4 of `main.tex`, `\newtheorem{remark}{Remark}[section]` renders the four remarks as Remarks 4.1, 4.2, 4.3, and 4.4, although the `.tex` source attaches labels `4.1`, `4.3`, `4.4`, and `4.5` respectively, and in Section 3 both Theorem 3.1 and Remark 3.1 carry label `3.1`.)*

---

### 1. Section 3, Theorem 3.1 (`main.tex:166–255`): Exceptional Set Overlap and ODE Equilibrium Obstruction

#### Source Statement and Proof Location

- **Statement** (`main.tex:174–182`): Given `φ ∈ C²(X, ℝ)`, `c ∈ ℝ`, `ε > 0`, and `‖φ'(u)‖ ≥ 2ε` on `φ⁻¹([c - 2ε, c + 2ε])`, Theorem 3.1 asserts the existence of `η ∈ C(X, X)` satisfying:
  - `(a')` `η(u) = u` for all `u ∉ φ⁻¹([c - 2ε, c + 2ε]) \ D`, where `D ⊆ φ⁻¹([c - 0.5ε, c + ε])`;
  - `(b')` `η(φ⁻¹([c - ε, c - 0.6ε])) ⊆ φ⁻¹([c + ε, +∞))`;
  - `(c')` `η(φ⁻¹([c + 0.6ε, c + ε])) ⊆ φ⁻¹((-∞, c - ε])`.
- **Proof** (`main.tex:185–255`): Defines `A := φ⁻¹([c - 2ε, c + 2ε]) \ D`, `B := φ⁻¹([c - ε, c - 0.6ε])`, `C := φ⁻¹([c + 0.6ε, c + ε])`, a cutoff `ψ` vanishing on `X \ A`, `ψ = 1` on `B`, `ψ = -1` on `C`, and the autonomous vector field `f(u) = ψ(u) ‖∇φ(u)‖⁻² ∇φ(u)` on `A` and `f(u) = 0` on `X \ A`, setting `η(u) := σ(2ε, u)` where `σ'(t, u) = f(σ(t, u))`, `σ(0, u) = u`.

#### Discrepancies

1. **Overlap of `D` with `C` (`main.tex:176, 180–182`)**: Permitting `D ⊆ φ⁻¹([c - 0.5ε, c + ε])` allows `D` to intersect `φ⁻¹([c + 0.6ε, c + ε])`. On any `u ∈ D ∩ φ⁻¹([c + 0.6ε, c + ε])`, property `(a')` forces `η(u) = u`, so `φ(η(u)) = φ(u) ≥ c + 0.6ε > c - ε`, contradicting `(c')`. (Even the definition of `ψ` in lines 191–193 suffers a `0/0` denominator at points of `D ∩ C`, where both `dist(u, C) = 0` and `dist(u, X \ A) = 0`.)
2. **Autonomous ODE equilibrium obstruction and unreachable premise (`main.tex:199–236`)**: Even when `D = φ⁻¹({c})`, setting `f = 0` on `X \ A` makes every point of `D = φ⁻¹({c})` an equilibrium of the autonomous locally Lipschitz vector field `f`. By uniqueness of solutions to the Cauchy problem, no integral curve `t ↦ σ(t, u)` starting at `u ∈ B` (`φ(u) ≤ c - 0.6ε < c`) can reach or cross `φ⁻¹({c})` in finite time, so `φ(σ(2ε, u)) < c < c + ε` for every autonomous flow with `f = 0` on `φ⁻¹({c})`. Moreover, the proof's assumed hypothesis `σ(t, u) ∈ B` for all `t ∈ [0, 2ε]` (`main.tex:222–225`) cannot hold along a trajectory reaching `c + ε > c - 0.6ε`, and the analogous premise `σ(t, u) ∈ C` for all `t ∈ [0, 2ε]` (`main.tex:239–242`) cannot hold for a trajectory reaching `c - ε`.

#### Lean Counterexamples and Repair

- **Counterexample for unguarded `D`**: [`erratum_thm3_1_unguarded_D`](Papers/arxiv_1402_4602/Errata.lean) on `ℝ` with `φ = id`, `c = 0`, `ε = 1 / 2`, and `D = φ⁻¹([-1 / 4, 1 / 2])` proves that all stated hypotheses hold while no `η : C(ℝ, ℝ)` satisfies `(a')`–`(c')`.
- **ODE equilibrium obstruction**: [`erratum_thm3_1_ode_equilibrium_obstruction`](Papers/arxiv_1402_4602/Errata.lean) proves via `ODE_solution_unique_of_mem_Icc_left` that for `φ = id`, `c = 0`, `ε = 1 / 2` on `ℝ`, any locally Lipschitz vector field `f` with `f 0 = 0` traps trajectories starting in `B` strictly below `0 < c + ε` throughout `[0, 2ε]`.
- **Formalized statement**: [`new_quantitative_deformation_lemma`](Papers/arxiv_1402_4602/Deformation.lean) strengthens the exceptional-set hypothesis to `D ⊆ φ⁻¹([c - (1 / 2) * ε, c + (1 / 2) * ε])` (which keeps `D` disjoint from both `[c - ε, c - 0.6ε]` and `[c + 0.6ε, c + ε]`), and constructs `η(u) := Φ u (timeReparam c ε (φ u))` by time-reparameterizing the global upward gradient flow `Φ` rather than vanishing the autonomous ODE on `D`. [`new_quantitative_deformation_lemma_level`](Papers/arxiv_1402_4602/Deformation.lean) specializes this to `D = φ⁻¹({c})`.

---

### 2. Section 3, Remark 3.1 (`main.tex:256–261`): Non-Critical Points on a `supinf` Critical Level Set

#### Source Statement Location

- **Remark 3.1** (`main.tex:256–261`, see also Abstract `main.tex:69` and Introduction `main.tex:92–93`): States that all points of the domain `D` in Theorem 3.1, and in particular `x = φ⁻¹(c)` for a `supinf` critical value `c`, are critical points.

#### Note

Theorem 3.1 does not imply that every point of `D = φ⁻¹({c})` is critical, even when `c` is a `supinf` critical value lying strictly below both endpoints under global Palais–Smale conditions. The deformation avoids `D = φ⁻¹({c})` by hypothesis; points of `φ⁻¹({c})` outside the minimax saddle set can have nonzero derivative.

#### Lean Counterexample

- [`remark31Counterexample`](Papers/arxiv_1402_4602/Errata.lean) (`φ(x) = x(x - 2)(x - 3)(x - 20)` on `ℝ`, `e = 2`) and [`erratum_remark3_1_level_set_not_all_critical`](Papers/arxiv_1402_4602/Errata.lean) prove that `φ` is `C²` and globally Palais–Smale, that `c₁ = midpointSupInfLevel φ 2 ∈ [-60, -38]` satisfies `c₁ < min (φ 0) (φ 2) = 0` and is attained at a critical point `u`, and simultaneously that there exists `x₀ ∈ [3, 4]` with `φ(x₀) = c₁` and `fderiv ℝ φ x₀ ≠ 0`.

---

### 3. Section 4 (`main.tex:269–507`) and Remark 4.4 (`main.tex:555–559`): Endpoint Minimax Equalities and Criticality of `0`, `e`

#### Source Statement and Proof Location

- **Section 4 ("An Example (New Mountain Pass Theorem)")** (`main.tex:269–297`): Assumes `X` is a Hilbert space, `φ ∈ C²(X, ℝ)`, `e ∈ X`, `r > 0` with `‖e‖ > r`,
  $$\varphi(0) = c_1, \quad \varphi(e) = c_2, \quad c_1 \neq c_2,$$
  where `c₁ = sup_{γ ∈ Γ} min_{t ∈ [0, 1]} φ(γ(t))`, `c₂ = inf_{γ ∈ Γ} max_{t ∈ [0, 1]} φ(γ(t))`, and `Γ = {γ ∈ C([0, 1], X) : γ(1/4) = 0, γ(1/2) = e}`, and concludes that for every `ε > 0` there exist `u*` and `u^△` satisfying `(I)`–`(IV)` around `c₁` and `c₂`.
- **Remark 4.4** (`main.tex:555–559`, see also Abstract `main.tex:70` and Introduction `main.tex:100–101`): Claims that under `(PS)_c`, one obtains two new critical points `x = 0` and `x = e`.

#### Discrepancies

1. **Counterexamples to literal hypotheses and Remark 4.4**: Every admissible path `γ ∈ Γ` passes through `0` at `t = 1/4` and `e` at `t = 1/2`, so unconditionally `c₁ ≤ min (φ 0) (φ e)` and `max (φ 0) (φ e) ≤ c₂`. Requiring only `φ(0) = c₁`, `φ(e) = c₂`, `c₁ ≠ c₂` (note also that `r > 0` with `‖e‖ > r` carries no sphere-barrier inequality in `main.tex:270–284`) admits linear and quadratic Palais–Smale functionals having no critical points near `c₁` or `c₂` and non-critical endpoints `0`, `e`. Even adding the lower sphere barrier `φ(0) < inf_{‖u‖=r} φ(u)` still permits `φ(e) = c₂` to fail approximate criticality near `c₂` and leave `e` non-critical.
2. **Obstruction in the proof (`main.tex:339–498`)**: Any continuous deformation `η` fixing `0` and `e` preserves `Γ` (`β = η ∘ γ ∈ Γ`). Consequently, `min_{t ∈ [0, 1]} φ(η(γ(t))) ≤ φ(0)` and `max_{t ∈ [0, 1]} φ(η(γ(t))) ≥ φ(e)` for every `γ ∈ Γ`. When `φ(0) = c₁`, `(b')` cannot lift `min_t φ(η(γ(t)))` above `c₁` (in particular, `γ(1/4) = 0 ∈ D` remains fixed at `c₁` and is outside `[c₁ - ε₂, c₁ - 0.6ε₂]`); symmetrically, when `φ(e) = c₂`, `(c')` cannot lower `max_t φ(η(γ(t)))` below `c₂` (`γ(1/2) = e ∈ D` stays fixed at `c₂`). In addition, `ε₂` (`main.tex:353`) and `ε₃` (`main.tex:479`) are chosen independently of `ε₁` (with `main.tex:483` writing `(c₁')` for `(c')`).

#### Lean Counterexamples and Repair

- **Linear counterexample**: [`erratum_sec4_linear_counterexample`](Papers/arxiv_1402_4602/Errata.lean) (`φ = id` on `ℝ`, `e = 2`, `r = 1`, `ε = 1 / 4`) proves all stated hypotheses of Section 4 together with `TauCeti.IsPalaisSmale φ` hold (`c₁ = 0 = φ 0`, `c₂ = 2 = φ e`), yet `¬ ∃ u, ‖fderiv ℝ φ u‖ < 2 * ε` and `fderiv ℝ φ 0 ≠ 0`, `fderiv ℝ φ e ≠ 0`.
- **Quadratic barrier counterexample**: [`erratum_sec4_quadratic_barrier_counterexample`](Papers/arxiv_1402_4602/Errata.lean) (`φ(x) = x ^ 2` on `ℝ`, `e = 2`, `r = 1`, `ε = 1 / 4`) adds the lower sphere barrier `φ 0 < sInf (φ '' {‖u‖ = 1})` and `IsPalaisSmale φ`, yet still fails approximate criticality near `c₂ = φ 2 = 4` and has `fderiv ℝ φ 2 ≠ 0`.
- **General deformation obstruction**: [`erratum_sec4_deformation_obstruction`](Papers/arxiv_1402_4602/Errata.lean) proves on any topological space `E` that `η 0 = 0` and `η e = e` force `η.comp γ ∈ midpointMountainPassPaths e`, `pathInfimum φ (η.comp γ) ≤ φ 0`, and `φ e ≤ TauCeti.pathSupremum φ (η.comp γ)`.
- **Amended theorems and non-vacuity witness**: [`exists_approx_critical_midpointInfMaxLevel`](Papers/arxiv_1402_4602/MountainPass.lean), [`exists_approx_critical_midpointSupInfLevel`](Papers/arxiv_1402_4602/MountainPass.lean), [`new_mountain_pass_theorem`](Papers/arxiv_1402_4602/MountainPass.lean), [`new_mountain_pass_critical_points`](Papers/arxiv_1402_4602/MountainPass.lean), and [`exists_critical_points_of_double_sphere_barrier`](Papers/arxiv_1402_4602/MountainPass.lean) repair Section 4 and Remark 4.4 under strict minimax separation `c₁ < min (φ 0) (φ e)` and `max (φ 0) (φ e) < c₂`, yielding two distinct critical points `u₁ ≠ u₂` both distinct from `0` and `e`. [`exists_critical_points_doubleBarrierPotential`](Papers/arxiv_1402_4602/MountainPass.lean) verifies joint satisfiability of all amended hypotheses on `EuclideanSpace ℝ (Fin 2)`.

---

### 4. Section 2, Theorem 2.1 (`main.tex:133–152`): Sphere Infimum Boundedness Guard

In [`mountain_pass_type_theorem`](Papers/arxiv_1402_4602/Deformation.lean), the hypothesis `hbdd_sphere : BddBelow (φ '' {u : X | ‖u‖ = r})` explicitly guards Lean's `Real.sInf` totalization (which defaults to `0` on sets not bounded below, whereas on an infinite-dimensional Hilbert space the sphere `{u : X | ‖u‖ = r}` is not compact).

## Scope and Verification

All Lean 4 theorems in this formalization are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms:

- **Section 2 (Preliminaries)**: `quantitative_deformation_lemma`, `mountain_pass_type_theorem` (with the `BddBelow` sphere guard for `Real.sInf`), and `isPalaisSmaleAt_iff_def` formalize Lemma 2.1 (`main.tex:116–130`), Theorem 2.1 (`main.tex:133–152`), and Definition 2.1 (`main.tex:154–161`) faithfully on real Hilbert spaces (and normed spaces for the Palais–Smale equivalence).
- **Section 3 (New Quantitative Deformation Lemma, repaired)**: Theorem 3.1 (`main.tex:166–184`) is formalized in amended form as `new_quantitative_deformation_lemma` by tightening the exceptional-set containment from `D ⊆ φ⁻¹([c - 0.5ε, c + ε])` to `D ⊆ φ⁻¹([c - 0.5ε, c + 0.5ε])` (covering the intended level set `D = φ⁻¹({c})` in `new_quantitative_deformation_lemma_level`) and constructing the deformation via a time-reparameterized gradient flow. The necessity of this restriction and an ODE equilibrium obstruction in the original proof are proved in `Errata.lean`, along with a counterexample refuting Remark 3.1's (`main.tex:256–261`) claim that every point of a `supinf` critical level set is critical.
- **Section 4 (New Mountain Pass Theorem, repaired)**: Formalizes the midpoint boundary `{1/4, 1/2}`, admissible path family `midpointMountainPassPaths`, and minimax levels `c₁ = midpointSupInfLevel` and `c₂ = midpointInfMaxLevel` (`main.tex:276–284`, Remark 4.1 `main.tex:510–532`). Because the literal hypotheses `φ(0) = c₁` and `φ(e) = c₂` (`c₁ ≠ c₂`) admit non-critical linear and quadratic Palais–Smale counterexamples (`Errata.lean`), the main theorem (`main.tex:269–297`, Remark 4.2 `main.tex:533–545`) and critical-point corollary (Remark 4.4 `main.tex:555–559`) are formalized in amended form under strict minimax separation `c₁ < min (φ 0) (φ e)` and `max (φ 0) (φ e) < c₂` (deducible from a double-sphere barrier `exists_critical_points_of_double_sphere_barrier`), yielding two distinct critical points `u₁ ≠ u₂` both distinct from `0` and `e`. Joint satisfiability of all hypotheses on a genuine Hilbert space is witnessed by `doubleBarrierPotential` on `EuclideanSpace ℝ (Fin 2)` (`exists_critical_points_doubleBarrierPotential`).

See `## Formalization Notes` for the exact source locations, mathematical explanations, and Lean counterexamples for each statement discrepancy.

## Module Structure

- [`Papers/arxiv_1402_4602/Deformation.lean`](Papers/arxiv_1402_4602/Deformation.lean): Section 2 preliminaries (`quantitative_deformation_lemma`, `mountain_pass_type_theorem`, `isPalaisSmaleAt_iff_def`) and repaired Section 3 deformation theorems (`new_quantitative_deformation_lemma`, `new_quantitative_deformation_lemma_level`).
- [`Papers/arxiv_1402_4602/MountainPass.lean`](Papers/arxiv_1402_4602/MountainPass.lean): midpoint minimax path space and levels (`midpointBoundary`, `midpointMountainPassPaths`, `pathInfimum`, `midpointSupInfLevel`, `midpointInfMaxLevel`), universal bounds, repaired Section 4 theorems (`new_mountain_pass_theorem`, `new_mountain_pass_critical_points`, `exists_critical_points_of_double_sphere_barrier`), and the non-vacuity witness `doubleBarrierPotential` on `EuclideanSpace ℝ (Fin 2)`.
- [`Papers/arxiv_1402_4602/Errata.lean`](Papers/arxiv_1402_4602/Errata.lean): compiling counterexamples and obstruction lemmas (`erratum_thm3_1_unguarded_D`, `erratum_thm3_1_ode_equilibrium_obstruction`, `erratum_remark3_1_level_set_not_all_critical`, `erratum_sec4_linear_counterexample`, `erratum_sec4_quadratic_barrier_counterexample`, `erratum_sec4_deformation_obstruction`).

## Source-to-Lean Mapping

Note on compiled numbering in `main.tex`: Section 4 contains four `remark` environments carrying labels `4.1`, `4.3`, `4.4`, and `4.5`; because `\newtheorem{remark}{Remark}[section]` numbers them sequentially, they compile as **Remarks 4.1, 4.2, 4.3, and 4.4**.

| Source Item (`main.tex`) | Lean Declaration(s) | Status |
|:--- |:--- |:--- |
| Sec. 2, Lemma 2.1 (`main.tex:116–130`) | `Papers.arxiv_1402_4602.quantitative_deformation_lemma` | Formalized |
| Sec. 2, Theorem 2.1 (`main.tex:133–152`) | `Papers.arxiv_1402_4602.mountain_pass_type_theorem` | Formalized (with `BddBelow` guard) |
| Sec. 2, Definition 2.1 (`main.tex:154–161`) | `Papers.arxiv_1402_4602.isPalaisSmaleAt_iff_def` | Formalized |
| Sec. 3, Theorem 3.1 (`main.tex:166–184`, proof `185–255`) | `Papers.arxiv_1402_4602.new_quantitative_deformation_lemma`, `Papers.arxiv_1402_4602.erratum_thm3_1_unguarded_D`, `Papers.arxiv_1402_4602.erratum_thm3_1_ode_equilibrium_obstruction` | Repaired + Counterexamples |
| Sec. 3, Remark 3.1 (`main.tex:256–261`) | `Papers.arxiv_1402_4602.new_quantitative_deformation_lemma_level`, `Papers.arxiv_1402_4602.erratum_remark3_1_level_set_not_all_critical` | Level specialization + Counterexample |
| Sec. 3, Remark 3.2 (`main.tex:262–265`) | *(prose comparison of Lemma 2.1 and Theorem 3.1)* | Prose note |
| Sec. 4, Path space & levels `c₁, c₂` (`main.tex:276–284`); Remark 4.1 (`main.tex:510–532`) | `midpointBoundary`, `midpointStraightLinePath`, `midpointMountainPassPaths`, `pathInfimum`, `midpointSupInfLevel`, `midpointInfMaxLevel`, `midpointInfMaxLevel_eq_minimaxValue` | Formalized |
| Sec. 4, New Mountain Pass Theorem (`main.tex:269–297`); Remark 4.2 (`main.tex:533–545`) | `exists_approx_critical_midpointInfMaxLevel`, `exists_approx_critical_midpointSupInfLevel`, `new_mountain_pass_theorem`, `erratum_sec4_linear_counterexample`, `erratum_sec4_quadratic_barrier_counterexample`, `erratum_sec4_deformation_obstruction` | Repaired + Counterexamples |
| Sec. 4, Remark 4.3 (`main.tex:546–553`) | `comp_mem_midpointMountainPassPaths`, `erratum_sec4_deformation_obstruction` | Formalized (boundary preservation) |
| Sec. 4, Remark 4.4 (`main.tex:555–559`) | `new_mountain_pass_critical_points`, `exists_critical_points_of_double_sphere_barrier`, `exists_critical_points_doubleBarrierPotential` | Repaired + Non-vacuity witness |
