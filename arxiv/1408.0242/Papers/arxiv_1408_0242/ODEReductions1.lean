module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehdi Nadjafikhah, Mehdi Jafari, "Symmetry
   Reduction of the Two-Dimensional Ricci Flow Equation", arXiv:1408.0242 (v1),
   https://arxiv.org/abs/1408.0242, DOI: https://doi.org/10.1155/2013/373701. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_1408_0242.Defs
public import Papers.arxiv_1408_0242.ChainRules
public import Papers.arxiv_1408_0242.SimilarityReductions

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Section 5 (Table 4, Rows 1–4): ODE Reductions and Formalization Note 2

Formalizes the first four rows of Table 4 (subalgebras `A^1_1` through `A^2_4`) in Section 5 of
Nadjafikhah–Jafari:
- All 11 ODE operators (`ode_A1_1` through `ode_A2_4`), plus the literal published operator
  `ode_A2_4_paper` for `A^2_4`;
- Verification that each optimal-system generator annihilates the corresponding invariants
  `{s, g_inv}` via `vfApply3`;
- Exact pointwise factored PDE-to-ODE reduction identities and `IsReducedODESolution →
  IsReducedPDESolution` lifting theorems for all 11 reductions;
- An explicit counterexample (`counterexample_table4_A2_4_paper`) disproving the literal
  published ODE for `A^2_4` (`g s = 2 / s` on `s > 0`), alongside the repaired reduction.

All proofs use only standard Lean axioms.
-/

namespace Papers.arxiv_1408_0242

public section

/-! ### Directional Derivative in Reduced Variables `(z, w, f)` -/

/-- Directional derivative of a function `I : ℝ × ℝ × ℝ → ℝ` along a vector field
`V : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ` in the reduced variables `(z, w, f)`. -/
noncomputable def vfApply3 (V : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (I : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  fderiv ℝ I q (V q)

theorem vfApply3_def (V : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (I : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) :
    vfApply3 V I q = fderiv ℝ I q (V q) := by rfl

/-! ### Reduced ODE Operators (Table 4, Rows 1–4) -/

/-- Reduced ODE operator for `A^1_1` (`V₂` on `reducedPDE1`):
`s (g')² - g g' - s g g''`. -/
noncomputable def ode_A1_1 (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  s * deriv g s ^ 2 - g s * deriv g s - s * g s * deriv (deriv g) s

theorem ode_A1_1_def (g : ℝ → ℝ) (s : ℝ) :
    ode_A1_1 g s = s * deriv g s ^ 2 - g s * deriv g s - s * g s * deriv (deriv g) s := by rfl

/-- Reduced ODE operator for `A^2_1` (`V₃` on `reducedPDE1`):
`g² (g' + 2)`. -/
noncomputable def ode_A2_1 (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  g s ^ 2 * (deriv g s + 2)

theorem ode_A2_1_def (g : ℝ → ℝ) (s : ℝ) :
    ode_A2_1 g s = g s ^ 2 * (deriv g s + 2) := by rfl

/-- Reduced ODE operator for `A^3_1` (`V₁ + V₃` on `reducedPDE1`):
`g³ - s² (g')² + s g g' + s² g g''`. -/
noncomputable def ode_A3_1 (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  g s ^ 3 - s ^ 2 * deriv g s ^ 2 + s * g s * deriv g s + s ^ 2 * g s * deriv (deriv g) s

theorem ode_A3_1_def (g : ℝ → ℝ) (s : ℝ) :
    ode_A3_1 g s =
      g s ^ 3 - s ^ 2 * deriv g s ^ 2 + s * g s * deriv g s +
        s ^ 2 * g s * deriv (deriv g) s := by rfl

/-- Reduced ODE operator for `A^4_1` (`V₂ + V₄` on `reducedPDE1`):
`g² g' - (g')² + g g''`. -/
noncomputable def ode_A4_1 (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  g s ^ 2 * deriv g s - deriv g s ^ 2 + g s * deriv (deriv g) s

theorem ode_A4_1_def (g : ℝ → ℝ) (s : ℝ) :
    ode_A4_1 g s = g s ^ 2 * deriv g s - deriv g s ^ 2 + g s * deriv (deriv g) s := by rfl

/-- Reduced ODE operator for `A^1_2` (`V₂` on `reducedPDE2`):
`g² g'`. -/
noncomputable def ode_A1_2 (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  g s ^ 2 * deriv g s

theorem ode_A1_2_def (g : ℝ → ℝ) (s : ℝ) :
    ode_A1_2 g s = g s ^ 2 * deriv g s := by rfl

/-- Reduced ODE operator for `A^2_2` (`V₃` on `reducedPDE2`):
`g² g'`. -/
noncomputable def ode_A2_2 (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  g s ^ 2 * deriv g s

theorem ode_A2_2_def (g : ℝ → ℝ) (s : ℝ) :
    ode_A2_2 g s = g s ^ 2 * deriv g s := by rfl

/-- Reduced ODE operator for `A^1_3` (`V₁` on `reducedPDE3 a`):
`g g' (g + 2 a s - 1) + a g² + s (a s - 1) (g g'' - (g')²)`. -/
noncomputable def ode_A1_3 (a : ℝ) (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  g s * deriv g s * (g s + 2 * a * s - 1) + a * g s ^ 2 +
    s * (a * s - 1) * (g s * deriv (deriv g) s - deriv g s ^ 2)

theorem ode_A1_3_def (a : ℝ) (g : ℝ → ℝ) (s : ℝ) :
    ode_A1_3 a g s =
      g s * deriv g s * (g s + 2 * a * s - 1) + a * g s ^ 2 +
        s * (a * s - 1) * (g s * deriv (deriv g) s - deriv g s ^ 2) := by rfl

/-- Reduced ODE operator for `A^2_3` (`V₂` on `reducedPDE3 a`):
`s (g')² - g g' - s g g''`. -/
noncomputable def ode_A2_3 (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  s * deriv g s ^ 2 - g s * deriv g s - s * g s * deriv (deriv g) s

theorem ode_A2_3_def (g : ℝ → ℝ) (s : ℝ) :
    ode_A2_3 g s = s * deriv g s ^ 2 - g s * deriv g s - s * g s * deriv (deriv g) s := by rfl

/-- Reduced ODE operator for `A^3_3` (`V₃` on `reducedPDE3 a`):
`g² g'`. -/
noncomputable def ode_A3_3 (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  g s ^ 2 * deriv g s

theorem ode_A3_3_def (g : ℝ → ℝ) (s : ℝ) :
    ode_A3_3 g s = g s ^ 2 * deriv g s := by rfl

/-- Reduced ODE operator for `A^1_4` (`V₄` on `reducedPDE4 a`):
`g² (g' + 2 a)`. -/
noncomputable def ode_A1_4 (a : ℝ) (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  g s ^ 2 * (deriv g s + 2 * a)

theorem ode_A1_4_def (a : ℝ) (g : ℝ → ℝ) (s : ℝ) :
    ode_A1_4 a g s = g s ^ 2 * (deriv g s + 2 * a) := by rfl

/-- Literal published ODE operator for `A^2_4` (`V₁ + V₃` on `reducedPDE4 a`):
`g³ - a (s (g')² + g g' + s g g'')`. This has sign errors relative to the true reduction
`ode_A2_4` (see `counterexample_table4_A2_4_paper`). -/
noncomputable def ode_A2_4_paper (a : ℝ) (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  g s ^ 3 - a * (s * deriv g s ^ 2 + g s * deriv g s + s * g s * deriv (deriv g) s)

theorem ode_A2_4_paper_def (a : ℝ) (g : ℝ → ℝ) (s : ℝ) :
    ode_A2_4_paper a g s =
      g s ^ 3 - a * (s * deriv g s ^ 2 + g s * deriv g s + s * g s * deriv (deriv g) s) := by rfl

/-- Repaired ODE operator for `A^2_4` (`V₁ + V₃` on `reducedPDE4 a`):
`g³ - a (s (g')² - g g' - s g g'')`. -/
noncomputable def ode_A2_4 (a : ℝ) (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  g s ^ 3 - a * (s * deriv g s ^ 2 - g s * deriv g s - s * g s * deriv (deriv g) s)

theorem ode_A2_4_def (a : ℝ) (g : ℝ → ℝ) (s : ℝ) :
    ode_A2_4 a g s =
      g s ^ 3 - a * (s * deriv g s ^ 2 - g s * deriv g s - s * g s * deriv (deriv g) s) := by rfl

/-! ### Private Calculus, Chain-Rule Expansion, and Lifting Helpers -/

private abbrev coord3z : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ _

private abbrev coord3w : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _)

private abbrev coord3f : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _)

private lemma vfApply3_eq_of_hasFDerivAt {V : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {I I' : ℝ × ℝ × ℝ → ℝ} {q : ℝ × ℝ × ℝ} {L : ℝ × ℝ × ℝ →L[ℝ] ℝ}
    (hL : HasFDerivAt I' L q) (hI : I = I' := by funext _; rfl) :
    vfApply3 V I q = L (V q) := by
  rw [hI, vfApply3_def, hL.fderiv]

private lemma hasFDerivAt_coord3z (q : ℝ × ℝ × ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ p.1) coord3z q :=
  coord3z.hasFDerivAt

private lemma hasFDerivAt_coord3w (q : ℝ × ℝ × ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ p.2.1) coord3w q :=
  coord3w.hasFDerivAt

private lemma hasFDerivAt_coord3f (q : ℝ × ℝ × ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ p.2.2) coord3f q :=
  coord3f.hasFDerivAt

private lemma hasFDerivAt_div_3 {f g : ℝ × ℝ × ℝ → ℝ} {Lf Lg : ℝ × ℝ × ℝ →L[ℝ] ℝ}
    {q : ℝ × ℝ × ℝ} (hf : HasFDerivAt f Lf q) (hg : HasFDerivAt g Lg q) (hgne : g q ≠ 0) :
    HasFDerivAt (fun p ↦ f p / g p)
      (f q • (-(g q ^ 2)⁻¹ • Lg) + (g q)⁻¹ • Lf) q := by
  have hinv : HasFDerivAt (fun p ↦ (g p)⁻¹) (-(g q ^ 2)⁻¹ • Lg) q := by
    simpa only [Function.comp_def] using (hasDerivAt_inv hgne).comp_hasFDerivAt q hg
  have h := hf.mul hinv
  have hfun : (fun p ↦ f p / g p) = f * (fun p ↦ (g p)⁻¹) := by
    funext p; exact div_eq_mul_inv _ _
  rwa [← hfun] at h

private lemma hasDerivAt_sq_id (x : ℝ) : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
  simpa using hasDerivAt_pow 2 x

private lemma hasDerivAt_log_sq {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ Real.log t ^ 2) (2 * Real.log x * x⁻¹) x := by
  simpa only [Function.comp_def] using
    (hasDerivAt_sq_id (Real.log x)).comp x (Real.hasDerivAt_log hx)

private lemma hasDerivAt_log_cube {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ Real.log t ^ 3) (3 * Real.log x ^ 2 * x⁻¹) x := by
  have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * Real.log x ^ 2) (Real.log x) := by
    simpa using hasDerivAt_pow 3 (Real.log x)
  simpa only [Function.comp_def] using h3.comp x (Real.hasDerivAt_log hx)

private lemma contDiffAt_uncurry2_eq {β : ℝ → ℝ → ℝ} {h : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (heq : ∀ z w, β z w = h (z, w)) (hh : ContDiffAt ℝ 2 h q) :
    ContDiffAt ℝ 2 (uncurry2 β) q := by
  have hfun : uncurry2 β = h := by
    funext ⟨z, w⟩; rw [uncurry2_apply, heq]
  rwa [hfun]

private lemma partialZ_eq_of_hasDerivAt {β : ℝ → ℝ → ℝ} {h : ℝ → ℝ} {z w v : ℝ}
    (hd : HasDerivAt h v z) (heq : (fun z' ↦ β z' w) = h := by funext _; rfl) :
    partialZ β z w = v := by
  rw [partialZ_def, heq, hd.deriv]

private lemma partialW_eq_of_hasDerivAt {β : ℝ → ℝ → ℝ} {h : ℝ → ℝ} {z w v : ℝ}
    (hd : HasDerivAt h v w) (heq : (fun w' ↦ β z w') = h := by funext _; rfl) :
    partialW β z w = v := by
  rw [partialW_def, heq, hd.deriv]

private lemma partialZZ_eq_of_ev_hasDerivAt {β : ℝ → ℝ → ℝ} {h : ℝ → ℝ} {z w v : ℝ}
    (hβz : (fun z' ↦ partialZ β z' w) =ᶠ[nhds z] h) (hh : HasDerivAt h v z) :
    partialZZ β z w = v := by
  rw [partialZZ_def, (hh.congr_of_eventuallyEq hβz).deriv]

private lemma partialZW_eq_of_ev_hasDerivAt {β : ℝ → ℝ → ℝ} {h : ℝ → ℝ} {z w v : ℝ}
    (hβz : (fun w' ↦ partialZ β z w') =ᶠ[nhds w] h) (hh : HasDerivAt h v w) :
    partialZW β z w = v := by
  rw [partialZW_def, (hh.congr_of_eventuallyEq hβz).deriv]

private lemma partialZZ_eq_zero_of_const {β : ℝ → ℝ → ℝ} {z w c : ℝ}
    (hβz : ∀ z', partialZ β z' w = c) :
    partialZZ β z w = 0 :=
  partialZZ_eq_of_ev_hasDerivAt (Filter.Eventually.of_forall hβz) (hasDerivAt_const z c)

private lemma partialZW_eq_zero_of_const {β : ℝ → ℝ → ℝ} {z w c : ℝ}
    (hβz : ∀ w', partialZ β z w' = c) :
    partialZW β z w = 0 :=
  partialZW_eq_of_ev_hasDerivAt (Filter.Eventually.of_forall hβz) (hasDerivAt_const w c)

private lemma cd2_const1 (z w : ℝ) :
    ContDiffAt ℝ 2 (uncurry2 fun _ _ ↦ (1 : ℝ)) (z, w) :=
  contDiffAt_uncurry2_eq (fun _ _ ↦ rfl) contDiffAt_const

private lemma cd2_z (z w : ℝ) :
    ContDiffAt ℝ 2 (uncurry2 fun z' _ ↦ z') (z, w) :=
  contDiffAt_uncurry2_eq (fun _ _ ↦ rfl) contDiffAt_fst

private lemma cd2_w (z w : ℝ) :
    ContDiffAt ℝ 2 (uncurry2 fun _ w' ↦ w') (z, w) :=
  contDiffAt_uncurry2_eq (fun _ _ ↦ rfl) contDiffAt_snd

private lemma cd2_invZ {z w : ℝ} (hz : z ≠ 0) :
    ContDiffAt ℝ 2 (uncurry2 fun z' _ ↦ z'⁻¹) (z, w) :=
  contDiffAt_uncurry2_eq (fun _ _ ↦ rfl) (contDiffAt_fst.inv hz)

private lemma cd2_wSubLogZ {z w : ℝ} (hz : 0 < z) :
    ContDiffAt ℝ 2 (uncurry2 fun z' w' ↦ w' - Real.log z') (z, w) :=
  contDiffAt_uncurry2_eq (fun _ _ ↦ rfl) (contDiffAt_snd.sub (contDiffAt_fst.log hz.ne'))

private lemma cd2_invLogZSq {z w : ℝ} (hz : 0 < z) (hlz : Real.log z ≠ 0) :
    ContDiffAt ℝ 2 (uncurry2 fun z' _ ↦ (Real.log z' ^ 2)⁻¹) (z, w) :=
  contDiffAt_uncurry2_eq (fun _ _ ↦ rfl)
    (((contDiffAt_fst.log hz.ne').pow 2).inv (pow_ne_zero 2 hlz))

private lemma cd2_wDivLogZ {z w : ℝ} (hz : 0 < z) (hlz : Real.log z ≠ 0) :
    ContDiffAt ℝ 2 (uncurry2 fun z' w' ↦ w' / Real.log z') (z, w) :=
  contDiffAt_uncurry2_eq (fun _ _ ↦ rfl) (contDiffAt_snd.div (contDiffAt_fst.log hz.ne') hlz)

private lemma cd2_invZLogZ {z w : ℝ} (hz : 0 < z) (hlz : Real.log z ≠ 0) :
    ContDiffAt ℝ 2 (uncurry2 fun z' _ ↦ (z' * Real.log z')⁻¹) (z, w) :=
  contDiffAt_uncurry2_eq (fun _ _ ↦ rfl)
    ((contDiffAt_fst.mul (contDiffAt_fst.log hz.ne')).inv (mul_ne_zero hz.ne' hlz))

private lemma cd2_invZQuadLog {z w : ℝ} (hz : 0 < z)
    (hp : 4 - Real.log z * (4 - Real.log z) ≠ 0) :
    ContDiffAt ℝ 2
      (uncurry2 fun z' _ ↦ (z' * (4 - Real.log z' * (4 - Real.log z')))⁻¹) (z, w) := by
  have hlog : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ Real.log q.1) (z, w) :=
    contDiffAt_fst.log hz.ne'
  have hP : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ 4 - Real.log q.1 * (4 - Real.log q.1)) (z, w) :=
    contDiffAt_const.sub (hlog.mul (contDiffAt_const.sub hlog))
  exact contDiffAt_uncurry2_eq (fun _ _ ↦ rfl)
    ((contDiffAt_fst.mul hP).inv (mul_ne_zero hz.ne' hp))

private lemma partials2_const1 (z w : ℝ) :
    partialZ (fun _ _ ↦ (1 : ℝ)) z w = 0 ∧
    partialW (fun _ _ ↦ (1 : ℝ)) z w = 0 ∧
    partialZZ (fun _ _ ↦ (1 : ℝ)) z w = 0 ∧
    partialZW (fun _ _ ↦ (1 : ℝ)) z w = 0 :=
  ⟨partialZ_eq_of_hasDerivAt (hasDerivAt_const z 1),
   partialW_eq_of_hasDerivAt (hasDerivAt_const w 1),
   partialZZ_eq_zero_of_const (fun _ ↦ partialZ_eq_of_hasDerivAt (hasDerivAt_const _ 1)),
   partialZW_eq_zero_of_const (fun _ ↦ partialZ_eq_of_hasDerivAt (hasDerivAt_const z 1))⟩

private lemma partials2_z (z w : ℝ) :
    partialZ (fun z' _ ↦ z') z w = 1 ∧
    partialW (fun z' _ ↦ z') z w = 0 ∧
    partialZZ (fun z' _ ↦ z') z w = 0 ∧
    partialZW (fun z' _ ↦ z') z w = 0 :=
  ⟨partialZ_eq_of_hasDerivAt (hasDerivAt_id' z),
   partialW_eq_of_hasDerivAt (hasDerivAt_const w z),
   partialZZ_eq_zero_of_const (fun _ ↦ partialZ_eq_of_hasDerivAt (hasDerivAt_id' _)),
   partialZW_eq_zero_of_const (fun _ ↦ partialZ_eq_of_hasDerivAt (hasDerivAt_id' z))⟩

private lemma partials2_w (z w : ℝ) :
    partialZ (fun _ w' ↦ w') z w = 0 ∧
    partialW (fun _ w' ↦ w') z w = 1 ∧
    partialZZ (fun _ w' ↦ w') z w = 0 ∧
    partialZW (fun _ w' ↦ w') z w = 0 :=
  ⟨partialZ_eq_of_hasDerivAt (hasDerivAt_const z w),
   partialW_eq_of_hasDerivAt (hasDerivAt_id' w),
   partialZZ_eq_zero_of_const (fun _ ↦ partialZ_eq_of_hasDerivAt (hasDerivAt_const _ w)),
   partialZW_eq_zero_of_const (fun w' ↦ partialZ_eq_of_hasDerivAt (hasDerivAt_const z w'))⟩

private lemma partials2_invZ {z w : ℝ} (hz : z ≠ 0) :
    partialZ (fun z' _ ↦ z'⁻¹) z w = -(z ^ 2)⁻¹ ∧
    partialW (fun z' _ ↦ z'⁻¹) z w = 0 ∧
    partialZZ (fun z' _ ↦ z'⁻¹) z w = 2 / z ^ 3 ∧
    partialZW (fun z' _ ↦ z'⁻¹) z w = 0 := by
  have hdz : ∀ z' ≠ 0, partialZ (fun z'' _ ↦ z''⁻¹) z' w = -(z' ^ 2)⁻¹ := fun z' hz' ↦ by
    simpa only [neg_div, one_div] using partialZ_eq_of_hasDerivAt ((hasDerivAt_id' z').inv hz')
  have hev : (fun z' ↦ partialZ (fun z'' _ ↦ z''⁻¹) z' w) =ᶠ[nhds z] fun z' ↦ -(z' ^ 2)⁻¹ := by
    filter_upwards [isOpen_ne.mem_nhds hz] with z' hz'
    exact hdz z' hz'
  refine ⟨hdz z hz, partialW_eq_of_hasDerivAt (hasDerivAt_const w z⁻¹), ?_,
    partialZW_eq_zero_of_const (fun _ ↦ by
      simpa only [neg_div, one_div] using partialZ_eq_of_hasDerivAt ((hasDerivAt_id' z).inv hz))⟩
  have hd : HasDerivAt (fun z' : ℝ ↦ -(z' ^ 2)⁻¹) (-(-(2 * z) / (z ^ 2) ^ 2)) z :=
    ((hasDerivAt_sq_id z).inv (pow_ne_zero 2 hz)).neg
  rw [partialZZ_eq_of_ev_hasDerivAt hev hd]
  field_simp [hz]

private lemma reducedPDE1_mul_comp1 {β s : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {z w : ℝ}
    (hβ : ContDiffAt ℝ 2 (uncurry2 β) (z, w))
    (hs : ContDiffAt ℝ 2 (uncurry2 s) (z, w))
    (hg : ContDiffAt ℝ 2 g (s z w)) :
    reducedPDE1 (fun z' w' ↦ β z' w' * g (s z' w')) z w =
      (β z w * g (s z w)) ^ 2 *
        (partialW β z w * g (s z w) + β z w * (deriv g (s z w) * partialW s z w)) -
      z ^ 2 *
        (partialZ β z w * g (s z w) + β z w * (deriv g (s z w) * partialZ s z w)) ^ 2 +
      z * (β z w * g (s z w)) *
        (partialZ β z w * g (s z w) + β z w * (deriv g (s z w) * partialZ s z w)) +
      z ^ 2 * (β z w * g (s z w)) *
        (partialZZ β z w * g (s z w) +
          2 * partialZ β z w * (deriv g (s z w) * partialZ s z w) +
          β z w * (deriv (deriv g) (s z w) * partialZ s z w ^ 2 +
            deriv g (s z w) * partialZZ s z w)) := by
  have hβd := hβ.differentiableAt (by norm_num)
  have hsd := hs.differentiableAt (by norm_num)
  have hgd := hg.differentiableAt (by norm_num)
  rw [reducedPDE1_def, partialW_mul_comp1 hβd hsd hgd, partialZ_mul_comp1 hβd hsd hgd,
    partialZZ_mul_comp1 hβ hs hg]

private lemma reducedPDE2_mul_comp1 {β s : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {z w : ℝ}
    (hβ : ContDiffAt ℝ 2 (uncurry2 β) (z, w))
    (hs : ContDiffAt ℝ 2 (uncurry2 s) (z, w))
    (hg : ContDiffAt ℝ 2 g (s z w)) :
    reducedPDE2 (fun z' w' ↦ β z' w' * g (s z' w')) z w =
      (β z w * g (s z w)) ^ 2 *
        (partialW β z w * g (s z w) + β z w * (deriv g (s z w) * partialW s z w)) -
      w * (partialZ β z w * g (s z w) + β z w * (deriv g (s z w) * partialZ s z w)) *
        (partialW β z w * g (s z w) + β z w * (deriv g (s z w) * partialW s z w)) +
      w * (β z w * g (s z w)) *
        (partialZW β z w * g (s z w) +
          partialZ β z w * (deriv g (s z w) * partialW s z w) +
          partialW β z w * (deriv g (s z w) * partialZ s z w) +
          β z w * (deriv (deriv g) (s z w) * partialW s z w * partialZ s z w +
            deriv g (s z w) * partialZW s z w)) := by
  have hβd := hβ.differentiableAt (by norm_num)
  have hsd := hs.differentiableAt (by norm_num)
  have hgd := hg.differentiableAt (by norm_num)
  rw [reducedPDE2_def, partialW_mul_comp1 hβd hsd hgd, partialZ_mul_comp1 hβd hsd hgd,
    partialZW_mul_comp1 hβ hs hg]

private lemma reducedPDE3_mul_comp1 (a : ℝ) {β s : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {z w : ℝ}
    (hβ : ContDiffAt ℝ 2 (uncurry2 β) (z, w))
    (hs : ContDiffAt ℝ 2 (uncurry2 s) (z, w))
    (hg : ContDiffAt ℝ 2 g (s z w)) :
    reducedPDE3 a (fun z' w' ↦ β z' w' * g (s z' w')) z w =
      (partialW β z w * g (s z w) + β z w * (deriv g (s z w) * partialW s z w)) *
        ((β z w * g (s z w)) ^ 2 -
          (partialZ β z w * g (s z w) + β z w * (deriv g (s z w) * partialZ s z w))) -
      a * z *
        (partialZ β z w * g (s z w) + β z w * (deriv g (s z w) * partialZ s z w)) ^ 2 +
      (β z w * g (s z w)) *
        (a * (partialZ β z w * g (s z w) + β z w * (deriv g (s z w) * partialZ s z w)) +
          a * z * (partialZZ β z w * g (s z w) +
            2 * partialZ β z w * (deriv g (s z w) * partialZ s z w) +
            β z w * (deriv (deriv g) (s z w) * partialZ s z w ^ 2 +
              deriv g (s z w) * partialZZ s z w)) +
          (partialZW β z w * g (s z w) +
            partialZ β z w * (deriv g (s z w) * partialW s z w) +
            partialW β z w * (deriv g (s z w) * partialZ s z w) +
            β z w * (deriv (deriv g) (s z w) * partialW s z w * partialZ s z w +
              deriv g (s z w) * partialZW s z w))) := by
  have hβd := hβ.differentiableAt (by norm_num)
  have hsd := hs.differentiableAt (by norm_num)
  have hgd := hg.differentiableAt (by norm_num)
  rw [reducedPDE3_def, partialW_mul_comp1 hβd hsd hgd, partialZ_mul_comp1 hβd hsd hgd,
    partialZZ_mul_comp1 hβ hs hg, partialZW_mul_comp1 hβ hs hg]

private lemma reducedPDE4_mul_comp1 (a : ℝ) {β s : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {z w : ℝ}
    (hβ : ContDiffAt ℝ 2 (uncurry2 β) (z, w))
    (hs : ContDiffAt ℝ 2 (uncurry2 s) (z, w))
    (hg : ContDiffAt ℝ 2 g (s z w)) :
    reducedPDE4 a (fun z' w' ↦ β z' w' * g (s z' w')) z w =
      (β z w * g (s z w)) ^ 2 *
        (partialW β z w * g (s z w) + β z w * (deriv g (s z w) * partialW s z w)) +
      a * ((β z w * g (s z w)) *
          (partialZ β z w * g (s z w) + β z w * (deriv g (s z w) * partialZ s z w)) -
        z * (partialZ β z w * g (s z w) + β z w * (deriv g (s z w) * partialZ s z w)) ^ 2 +
        z * (β z w * g (s z w)) *
          (partialZZ β z w * g (s z w) +
            2 * partialZ β z w * (deriv g (s z w) * partialZ s z w) +
            β z w * (deriv (deriv g) (s z w) * partialZ s z w ^ 2 +
              deriv g (s z w) * partialZZ s z w))) := by
  have hβd := hβ.differentiableAt (by norm_num)
  have hsd := hs.differentiableAt (by norm_num)
  have hgd := hg.differentiableAt (by norm_num)
  rw [reducedPDE4_def, partialW_mul_comp1 hβd hsd hgd, partialZ_mul_comp1 hβd hsd hgd,
    partialZZ_mul_comp1 hβ hs hg]

private lemma lift_ode_solution {pdeOp : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ}
    {odeOp : (ℝ → ℝ) → ℝ → ℝ} {I : Set ℝ} {g : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {s : ℝ → ℝ → ℝ} {f : ℝ → ℝ → ℝ} {pref : ℝ → ℝ → ℝ}
    (hD : IsOpen D)
    (hs : ∀ q ∈ D, ContDiffAt ℝ 2 (uncurry2 s) q)
    (hfcd : ∀ q ∈ D, ContDiffAt ℝ 2 g (s q.1 q.2) → ContDiffAt ℝ 2 (uncurry2 f) q)
    (hred : ∀ z w, (z, w) ∈ D → ContDiffAt ℝ 2 g (s z w) →
      pdeOp f z w = pref z w * odeOp g (s z w))
    (hg : IsReducedODESolution odeOp I g) :
    IsReducedPDESolution pdeOp { q : ℝ × ℝ | q ∈ D ∧ s q.1 q.2 ∈ I } f := by
  rw [isReducedODESolution_iff] at hg
  rcases hg with ⟨hIopen, hgcd, hgode⟩
  rw [isReducedPDESolution_iff]
  have hs_eq : ∀ q : ℝ × ℝ, uncurry2 s q = s q.1 q.2 := fun ⟨_, _⟩ ↦ by simp
  refine ⟨?_, ?_, ?_⟩
  · rw [isOpen_iff_mem_nhds]
    intro q ⟨hqD, hqI⟩
    have hcont : ContinuousAt (fun p : ℝ × ℝ ↦ s p.1 p.2) q := by
      have h1 := (hs q hqD).continuousAt
      have heq : uncurry2 s = fun p : ℝ × ℝ ↦ s p.1 p.2 := funext hs_eq
      rwa [heq] at h1
    exact Filter.inter_mem (hD.mem_nhds hqD) (hcont.preimage_mem_nhds (hIopen.mem_nhds hqI))
  · intro q ⟨hqD, hqI⟩
    exact hfcd q hqD (hgcd _ hqI)
  · intro ⟨z, w⟩ ⟨hqD, hqI⟩
    rw [hred z w hqD (hgcd _ hqI), hgode _ hqI, mul_zero]

private lemma isOpen_pos_and_log_ne_zero :
    IsOpen { q : ℝ × ℝ | 0 < q.1 ∧ Real.log q.1 ≠ 0 } := by
  rw [isOpen_iff_mem_nhds]
  intro q ⟨hqpos, hqlog⟩
  have h1 : { p : ℝ × ℝ | 0 < p.1 } ∈ nhds q :=
    (isOpen_lt continuous_const continuous_fst).mem_nhds hqpos
  have hcont : ContinuousAt (fun p : ℝ × ℝ ↦ Real.log p.1) q :=
    (Real.continuousAt_log hqpos.ne').comp continuous_fst.continuousAt
  have h2 : { p : ℝ × ℝ | Real.log p.1 ≠ 0 } ∈ nhds q :=
    hcont.preimage_mem_nhds (isOpen_ne.mem_nhds hqlog)
  exact Filter.inter_mem h1 h2

private lemma isOpen_pos_and_quadLog_ne_zero :
    IsOpen { q : ℝ × ℝ | 0 < q.1 ∧ 4 - Real.log q.1 * (4 - Real.log q.1) ≠ 0 } := by
  rw [isOpen_iff_mem_nhds]
  intro q ⟨hqpos, hqp⟩
  have h1 : { p : ℝ × ℝ | 0 < p.1 } ∈ nhds q :=
    (isOpen_lt continuous_const continuous_fst).mem_nhds hqpos
  have hlog : ContinuousAt (fun p : ℝ × ℝ ↦ Real.log p.1) q :=
    (Real.continuousAt_log hqpos.ne').comp continuous_fst.continuousAt
  have hcont : ContinuousAt (fun p : ℝ × ℝ ↦ 4 - Real.log p.1 * (4 - Real.log p.1)) q :=
    continuousAt_const.sub (hlog.mul (continuousAt_const.sub hlog))
  have h2 : { p : ℝ × ℝ | 4 - Real.log p.1 * (4 - Real.log p.1) ≠ 0 } ∈ nhds q :=
    hcont.preimage_mem_nhds (isOpen_ne.mem_nhds hqp)
  exact Filter.inter_mem h1 h2

/-! ### Row 1: Reductions of `reducedPDE1` (`A^1_1`–`A^4_1`) -/

/-- The invariants `{z, f}` of `A^1_1` are annihilated by `V₂ = (0, 1, 0)`. -/
theorem table4_A1_1_invariants (q : ℝ × ℝ × ℝ) :
    vfApply3 (fun _ ↦ (0, 1, 0)) (fun p ↦ p.1) q = 0 ∧
    vfApply3 (fun _ ↦ (0, 1, 0)) (fun p ↦ p.2.2) q = 0 := by
  rcases q with ⟨z, w, f⟩
  refine ⟨?_, ?_⟩
  · rw [vfApply3_eq_of_hasFDerivAt (hasFDerivAt_coord3z (z, w, f))]
    simp [coord3z]
  · rw [vfApply3_eq_of_hasFDerivAt (hasFDerivAt_coord3f (z, w, f))]
    simp [coord3f]

/-- Pointwise factored ODE reduction for `A^1_1`: `f(z, w) = g(z)` reduces `reducedPDE1`
to `-z * ode_A1_1 g z`. -/
theorem table4_A1_1_reduction {g : ℝ → ℝ} {z w : ℝ} (hg : ContDiffAt ℝ 2 g z) :
    reducedPDE1 (fun z' _ ↦ g z') z w = -z * ode_A1_1 g z := by
  have hfun : (fun z' (_ : ℝ) ↦ g z') = fun z' w' ↦ (1 : ℝ) * g z' := by
    funext z' _; ring
  rw [hfun, reducedPDE1_mul_comp1 (cd2_const1 z w) (cd2_z z w) hg, ode_A1_1_def]
  rcases partials2_const1 z w with ⟨hβz, hβw, hβzz, _⟩
  rcases partials2_z z w with ⟨hsz, hsw, hszz, _⟩
  rw [hβz, hβw, hβzz, hsz, hsw, hszz]
  ring

/-- Lifting theorem for `A^1_1`: any `C²` solution of `ode_A1_1` lifts to a `C²` solution of
`reducedPDE1` via `f(z, w) = g(z)`. -/
theorem table4_A1_1_solution {I : Set ℝ} {g : ℝ → ℝ}
    (hg : IsReducedODESolution ode_A1_1 I g) :
    IsReducedPDESolution reducedPDE1 { q : ℝ × ℝ | q.1 ∈ I } (fun z _ ↦ g z) := by
  have hsol := lift_ode_solution (pdeOp := reducedPDE1) (odeOp := ode_A1_1)
    (D := Set.univ) (s := fun z _ ↦ z) (f := fun z _ ↦ g z) (pref := fun z _ ↦ -z)
    isOpen_univ (fun ⟨z, w⟩ _ ↦ cd2_z z w)
    (fun ⟨z, w⟩ _ hgc ↦ contDiffAt_uncurry2_eq (fun _ _ ↦ rfl) (hgc.comp (z, w) contDiffAt_fst))
    (fun _ _ _ hgc ↦ table4_A1_1_reduction hgc) hg
  simpa only [Set.mem_univ, true_and] using hsol

/-- The invariants `{w, f (ln z)²}` of `A^2_1` are annihilated by `V₃ = (-½ z ln z, 0, f)`
for `z > 0`. -/
theorem table4_A2_1_invariants {q : ℝ × ℝ × ℝ} (hz : 0 < q.1) :
    vfApply3 (fun p ↦ (-(1 / 2) * p.1 * Real.log p.1, 0, p.2.2)) (fun p ↦ p.2.1) q = 0 ∧
    vfApply3 (fun p ↦ (-(1 / 2) * p.1 * Real.log p.1, 0, p.2.2))
      (fun p ↦ p.2.2 * Real.log p.1 ^ 2) q = 0 := by
  rcases q with ⟨z, w, f⟩
  dsimp only at hz
  refine ⟨?_, ?_⟩
  · rw [vfApply3_eq_of_hasFDerivAt (hasFDerivAt_coord3w (z, w, f))]
    simp [coord3w]
  · have hlog : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ Real.log p.1) (z⁻¹ • coord3z) (z, w, f) := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_log hz.ne').comp_hasFDerivAt (z, w, f) (hasFDerivAt_coord3z (z, w, f))
    have h := (hasFDerivAt_coord3f (z, w, f)).mul (hlog.pow 2)
    rw [vfApply3_eq_of_hasFDerivAt h]
    simp [coord3z, coord3f]
    field_simp [hz.ne']
    ring

private lemma partials2_invLogZSq {z w : ℝ} (hz : 0 < z) (hlz : Real.log z ≠ 0) :
    partialZ (fun z' _ ↦ (Real.log z' ^ 2)⁻¹) z w = -2 / (z * Real.log z ^ 3) ∧
    partialW (fun z' _ ↦ (Real.log z' ^ 2)⁻¹) z w = 0 ∧
    partialZZ (fun z' _ ↦ (Real.log z' ^ 2)⁻¹) z w =
      (2 * Real.log z + 6) / (z ^ 2 * Real.log z ^ 4) := by
  have hdz : ∀ z', 0 < z' → Real.log z' ≠ 0 →
      partialZ (fun z'' _ ↦ (Real.log z'' ^ 2)⁻¹) z' w = -2 / (z' * Real.log z' ^ 3) := by
    intro z' hz' hlz'
    have h2 := (hasDerivAt_log_sq hz'.ne').inv (pow_ne_zero 2 hlz')
    rw [partialZ_eq_of_hasDerivAt h2]
    field_simp [hz'.ne', hlz']
  have hev : (fun z' ↦ partialZ (fun z'' _ ↦ (Real.log z'' ^ 2)⁻¹) z' w) =ᶠ[nhds z]
      fun z' ↦ -2 / (z' * Real.log z' ^ 3) := by
    have hcont : ContinuousAt Real.log z := Real.continuousAt_log hz.ne'
    filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hz,
      hcont.preimage_mem_nhds (isOpen_ne.mem_nhds hlz)] with z' hz' hlz'
    exact hdz z' hz' hlz'
  refine ⟨hdz z hz hlz, partialW_eq_of_hasDerivAt (hasDerivAt_const w (Real.log z ^ 2)⁻¹), ?_⟩
  have hden := (hasDerivAt_id' z).mul (hasDerivAt_log_cube hz.ne')
  have hquot := (hasDerivAt_const z (-2 : ℝ)).div hden (mul_ne_zero hz.ne' (pow_ne_zero 3 hlz))
  rw [partialZZ_eq_of_ev_hasDerivAt hev hquot]
  simp only [Pi.mul_apply]
  field_simp [hz.ne', hlz]
  ring

/-- Pointwise factored ODE reduction for `A^2_1`: `f(z, w) = g(w) / (ln z)²` reduces
`reducedPDE1` to `((ln z)⁶)⁻¹ * ode_A2_1 g w` for `z > 0`, `ln z ≠ 0`. -/
theorem table4_A2_1_reduction {g : ℝ → ℝ} {z w : ℝ} (hz : 0 < z) (hlz : Real.log z ≠ 0)
    (hg : ContDiffAt ℝ 2 g w) :
    reducedPDE1 (fun z' w' ↦ g w' / Real.log z' ^ 2) z w =
      (Real.log z ^ 6)⁻¹ * ode_A2_1 g w := by
  have hfun : (fun z' w' ↦ g w' / Real.log z' ^ 2) =
      fun z' w' ↦ (Real.log z' ^ 2)⁻¹ * g w' := by
    funext z' w'; rw [div_eq_inv_mul]
  rw [hfun, reducedPDE1_mul_comp1 (cd2_invLogZSq hz hlz) (cd2_w z w) hg, ode_A2_1_def]
  rcases partials2_invLogZSq (w := w) hz hlz with ⟨hβz, hβw, hβzz⟩
  rcases partials2_w z w with ⟨hsz, hsw, hszz, _⟩
  rw [hβz, hβw, hβzz, hsz, hsw, hszz]
  field_simp [hz.ne', hlz]
  ring

/-- Lifting theorem for `A^2_1`: any `C²` solution of `ode_A2_1` lifts to a `C²` solution of
`reducedPDE1` via `f(z, w) = g(w) / (ln z)²`. -/
theorem table4_A2_1_solution {I : Set ℝ} {g : ℝ → ℝ}
    (hg : IsReducedODESolution ode_A2_1 I g) :
    IsReducedPDESolution reducedPDE1
      { q : ℝ × ℝ | 0 < q.1 ∧ Real.log q.1 ≠ 0 ∧ q.2 ∈ I }
      (fun z w ↦ g w / Real.log z ^ 2) := by
  have hsol := lift_ode_solution (pdeOp := reducedPDE1) (odeOp := ode_A2_1)
    (D := { q : ℝ × ℝ | 0 < q.1 ∧ Real.log q.1 ≠ 0 })
    (s := fun _ w ↦ w) (f := fun z w ↦ g w / Real.log z ^ 2)
    (pref := fun z _ ↦ (Real.log z ^ 6)⁻¹)
    isOpen_pos_and_log_ne_zero (fun ⟨z, w⟩ _ ↦ cd2_w z w)
    (fun ⟨z, w⟩ ⟨hz, hlz⟩ hgc ↦ contDiffAt_uncurry2_eq (fun _ _ ↦ rfl)
      ((hgc.comp (z, w) contDiffAt_snd).div
        ((contDiffAt_fst.log hz.ne').pow 2) (pow_ne_zero 2 hlz)))
    (fun _ _ ⟨hz, hlz⟩ hgc ↦ table4_A2_1_reduction hz hlz hgc) hg
  simpa only [Set.mem_ofPred_eq, and_assoc] using hsol

/-- The invariants `{z, f / w}` of `A^3_1` are annihilated by `V₁ + V₃ = (0, w, f)` for
`w ≠ 0`. -/
theorem table4_A3_1_invariants {q : ℝ × ℝ × ℝ} (hw : q.2.1 ≠ 0) :
    vfApply3 (fun p ↦ (0, p.2.1, p.2.2)) (fun p ↦ p.1) q = 0 ∧
    vfApply3 (fun p ↦ (0, p.2.1, p.2.2)) (fun p ↦ p.2.2 / p.2.1) q = 0 := by
  rcases q with ⟨z, w, f⟩
  dsimp only at hw
  refine ⟨?_, ?_⟩
  · rw [vfApply3_eq_of_hasFDerivAt (hasFDerivAt_coord3z (z, w, f))]
    simp [coord3z]
  · have h := hasFDerivAt_div_3 (hasFDerivAt_coord3f (z, w, f))
      (hasFDerivAt_coord3w (z, w, f)) hw
    rw [vfApply3_eq_of_hasFDerivAt h]
    simp [coord3w, coord3f]
    field_simp [hw]
    ring

/-- Pointwise factored ODE reduction for `A^3_1`: `f(z, w) = w * g(z)` reduces `reducedPDE1`
to `w² * ode_A3_1 g z`. -/
theorem table4_A3_1_reduction {g : ℝ → ℝ} {z w : ℝ} (hg : ContDiffAt ℝ 2 g z) :
    reducedPDE1 (fun z' w' ↦ w' * g z') z w = w ^ 2 * ode_A3_1 g z := by
  rw [reducedPDE1_mul_comp1 (cd2_w z w) (cd2_z z w) hg, ode_A3_1_def]
  rcases partials2_w z w with ⟨hβz, hβw, hβzz, _⟩
  rcases partials2_z z w with ⟨hsz, hsw, hszz, _⟩
  rw [hβz, hβw, hβzz, hsz, hsw, hszz]
  ring

/-- Lifting theorem for `A^3_1`: any `C²` solution of `ode_A3_1` lifts to a `C²` solution of
`reducedPDE1` via `f(z, w) = w * g(z)`. -/
theorem table4_A3_1_solution {I : Set ℝ} {g : ℝ → ℝ}
    (hg : IsReducedODESolution ode_A3_1 I g) :
    IsReducedPDESolution reducedPDE1 { q : ℝ × ℝ | q.1 ∈ I } (fun z w ↦ w * g z) := by
  have hsol := lift_ode_solution (pdeOp := reducedPDE1) (odeOp := ode_A3_1)
    (D := Set.univ) (s := fun z _ ↦ z) (f := fun z w ↦ w * g z) (pref := fun _ w ↦ w ^ 2)
    isOpen_univ (fun ⟨z, w⟩ _ ↦ cd2_z z w)
    (fun ⟨z, w⟩ _ hgc ↦ contDiffAt_uncurry2_eq (fun _ _ ↦ rfl)
      (contDiffAt_snd.mul (hgc.comp (z, w) contDiffAt_fst)))
    (fun _ _ _ hgc ↦ table4_A3_1_reduction hgc) hg
  simpa only [Set.mem_univ, true_and] using hsol

/-- The invariants `{w - ln z, f}` of `A^4_1` are annihilated by `V₂ + V₄ = (z, 1, 0)` for
`z > 0`. -/
theorem table4_A4_1_invariants {q : ℝ × ℝ × ℝ} (hz : 0 < q.1) :
    vfApply3 (fun p ↦ (p.1, 1, 0)) (fun p ↦ p.2.1 - Real.log p.1) q = 0 ∧
    vfApply3 (fun p ↦ (p.1, 1, 0)) (fun p ↦ p.2.2) q = 0 := by
  rcases q with ⟨z, w, f⟩
  dsimp only at hz
  refine ⟨?_, ?_⟩
  · have hlog : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ Real.log p.1) (z⁻¹ • coord3z) (z, w, f) := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_log hz.ne').comp_hasFDerivAt (z, w, f) (hasFDerivAt_coord3z (z, w, f))
    have h := (hasFDerivAt_coord3w (z, w, f)).sub hlog
    rw [vfApply3_eq_of_hasFDerivAt h]
    simp [coord3z, coord3w]
    field_simp [hz.ne']
    ring
  · rw [vfApply3_eq_of_hasFDerivAt (hasFDerivAt_coord3f (z, w, f))]
    simp [coord3f]

private lemma partials2_wSubLogZ {z w : ℝ} (hz : 0 < z) :
    partialZ (fun z' w' ↦ w' - Real.log z') z w = -z⁻¹ ∧
    partialW (fun z' w' ↦ w' - Real.log z') z w = 1 ∧
    partialZZ (fun z' w' ↦ w' - Real.log z') z w = (z ^ 2)⁻¹ := by
  have hdz : ∀ z', 0 < z' → partialZ (fun z'' w' ↦ w' - Real.log z'') z' w = -z'⁻¹ := by
    intro z' hz'
    simpa only [zero_sub] using
      partialZ_eq_of_hasDerivAt ((hasDerivAt_const z' w).sub (Real.hasDerivAt_log hz'.ne'))
  have hev : (fun z' ↦ partialZ (fun z'' w' ↦ w' - Real.log z'') z' w) =ᶠ[nhds z]
      fun z' ↦ -z'⁻¹ := by
    filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hz] with z' hz'
    exact hdz z' hz'
  refine ⟨hdz z hz, ?_, ?_⟩
  · simpa only [sub_zero] using
      partialW_eq_of_hasDerivAt ((hasDerivAt_id' w).sub (hasDerivAt_const w (Real.log z)))
  · have hd := ((hasDerivAt_id' z).inv hz.ne').neg
    rw [partialZZ_eq_of_ev_hasDerivAt hev hd]
    field_simp [hz.ne']

/-- Pointwise factored ODE reduction for `A^4_1`: `f(z, w) = g(w - ln z)` reduces `reducedPDE1`
to `ode_A4_1 g (w - ln z)` for `z > 0`. -/
theorem table4_A4_1_reduction {g : ℝ → ℝ} {z w : ℝ} (hz : 0 < z)
    (hg : ContDiffAt ℝ 2 g (w - Real.log z)) :
    reducedPDE1 (fun z' w' ↦ g (w' - Real.log z')) z w = ode_A4_1 g (w - Real.log z) := by
  have hfun : (fun z' w' ↦ g (w' - Real.log z')) =
      fun z' w' ↦ (1 : ℝ) * g (w' - Real.log z') := by
    funext z' w'; ring
  rw [hfun, reducedPDE1_mul_comp1 (cd2_const1 z w) (cd2_wSubLogZ hz) hg, ode_A4_1_def]
  rcases partials2_const1 z w with ⟨hβz, hβw, hβzz, _⟩
  rcases partials2_wSubLogZ (w := w) hz with ⟨hsz, hsw, hszz⟩
  rw [hβz, hβw, hβzz, hsz, hsw, hszz]
  field_simp [hz.ne']
  ring

/-- Lifting theorem for `A^4_1`: any `C²` solution of `ode_A4_1` lifts to a `C²` solution of
`reducedPDE1` via `f(z, w) = g(w - ln z)`. -/
theorem table4_A4_1_solution {I : Set ℝ} {g : ℝ → ℝ}
    (hg : IsReducedODESolution ode_A4_1 I g) :
    IsReducedPDESolution reducedPDE1
      { q : ℝ × ℝ | 0 < q.1 ∧ q.2 - Real.log q.1 ∈ I }
      (fun z w ↦ g (w - Real.log z)) := by
  have hD : IsOpen { q : ℝ × ℝ | 0 < q.1 } := isOpen_lt continuous_const continuous_fst
  have hsol := lift_ode_solution (pdeOp := reducedPDE1) (odeOp := ode_A4_1)
    (D := { q : ℝ × ℝ | 0 < q.1 }) (s := fun z w ↦ w - Real.log z)
    (f := fun z w ↦ g (w - Real.log z)) (pref := fun _ _ ↦ 1)
    hD (fun ⟨_, _⟩ hz ↦ cd2_wSubLogZ hz)
    (fun ⟨z, w⟩ hz hgc ↦ contDiffAt_uncurry2_eq (fun _ _ ↦ rfl)
      (hgc.comp (z, w) (contDiffAt_snd.sub (contDiffAt_fst.log hz.ne'))))
    (fun _ _ hz hgc ↦ by rw [one_mul]; exact table4_A4_1_reduction hz hgc) hg
  simpa only [Set.mem_ofPred_eq] using hsol

/-! ### Row 2: Reductions of `reducedPDE2` (`A^1_2`–`A^2_2`) -/

/-- The invariants `{w, f z}` of `A^1_2` are annihilated by `V₂ = (z, 0, -f)`. -/
theorem table4_A1_2_invariants (q : ℝ × ℝ × ℝ) :
    vfApply3 (fun p ↦ (p.1, 0, -p.2.2)) (fun p ↦ p.2.1) q = 0 ∧
    vfApply3 (fun p ↦ (p.1, 0, -p.2.2)) (fun p ↦ p.2.2 * p.1) q = 0 := by
  rcases q with ⟨z, w, f⟩
  refine ⟨?_, ?_⟩
  · rw [vfApply3_eq_of_hasFDerivAt (hasFDerivAt_coord3w (z, w, f))]
    simp [coord3w]
  · have h := (hasFDerivAt_coord3f (z, w, f)).mul (hasFDerivAt_coord3z (z, w, f))
    rw [vfApply3_eq_of_hasFDerivAt h]
    simp [coord3z, coord3f]
    ring

/-- Pointwise factored ODE reduction for `A^1_2`: `f(z, w) = g(w) / z` reduces `reducedPDE2`
to `(z³)⁻¹ * ode_A1_2 g w` for `z ≠ 0`. -/
theorem table4_A1_2_reduction {g : ℝ → ℝ} {z w : ℝ} (hz : z ≠ 0) (hg : ContDiffAt ℝ 2 g w) :
    reducedPDE2 (fun z' w' ↦ g w' / z') z w = (z ^ 3)⁻¹ * ode_A1_2 g w := by
  have hfun : (fun z' w' ↦ g w' / z') = fun z' w' ↦ z'⁻¹ * g w' := by
    funext z' w'; rw [div_eq_inv_mul]
  rw [hfun, reducedPDE2_mul_comp1 (cd2_invZ hz) (cd2_w z w) hg, ode_A1_2_def]
  rcases partials2_invZ (w := w) hz with ⟨hβz, hβw, _, hβzw⟩
  rcases partials2_w z w with ⟨hsz, hsw, _, hszw⟩
  rw [hβz, hβw, hβzw, hsz, hsw, hszw]
  field_simp [hz]
  ring

/-- Lifting theorem for `A^1_2`: any `C²` solution of `ode_A1_2` lifts to a `C²` solution of
`reducedPDE2` via `f(z, w) = g(w) / z`. -/
theorem table4_A1_2_solution {I : Set ℝ} {g : ℝ → ℝ}
    (hg : IsReducedODESolution ode_A1_2 I g) :
    IsReducedPDESolution reducedPDE2 { q : ℝ × ℝ | q.1 ≠ 0 ∧ q.2 ∈ I } (fun z w ↦ g w / z) := by
  have hD : IsOpen { q : ℝ × ℝ | q.1 ≠ 0 } := isOpen_ne.preimage continuous_fst
  have hsol := lift_ode_solution (pdeOp := reducedPDE2) (odeOp := ode_A1_2)
    (D := { q : ℝ × ℝ | q.1 ≠ 0 }) (s := fun _ w ↦ w) (f := fun z w ↦ g w / z)
    (pref := fun z _ ↦ (z ^ 3)⁻¹)
    hD (fun ⟨z, w⟩ _ ↦ cd2_w z w)
    (fun ⟨z, w⟩ hz hgc ↦ contDiffAt_uncurry2_eq (fun _ _ ↦ rfl)
      ((hgc.comp (z, w) contDiffAt_snd).div contDiffAt_fst hz))
    (fun _ _ hz hgc ↦ table4_A1_2_reduction hz hgc) hg
  simpa only [Set.mem_ofPred_eq] using hsol

/-- The invariants `{w, f}` of `A^2_2` are annihilated by `V₃ = (1, 0, 0)`. -/
theorem table4_A2_2_invariants (q : ℝ × ℝ × ℝ) :
    vfApply3 (fun _ ↦ (1, 0, 0)) (fun p ↦ p.2.1) q = 0 ∧
    vfApply3 (fun _ ↦ (1, 0, 0)) (fun p ↦ p.2.2) q = 0 := by
  rcases q with ⟨z, w, f⟩
  refine ⟨?_, ?_⟩
  · rw [vfApply3_eq_of_hasFDerivAt (hasFDerivAt_coord3w (z, w, f))]
    simp [coord3w]
  · rw [vfApply3_eq_of_hasFDerivAt (hasFDerivAt_coord3f (z, w, f))]
    simp [coord3f]

/-- Pointwise factored ODE reduction for `A^2_2`: `f(z, w) = g(w)` reduces `reducedPDE2`
to `ode_A2_2 g w`. -/
theorem table4_A2_2_reduction {g : ℝ → ℝ} {z w : ℝ} (hg : ContDiffAt ℝ 2 g w) :
    reducedPDE2 (fun _ w' ↦ g w') z w = ode_A2_2 g w := by
  have hfun : (fun (_ : ℝ) w' ↦ g w') = fun _ w' ↦ (1 : ℝ) * g w' := by
    funext _ w'; ring
  rw [hfun, reducedPDE2_mul_comp1 (cd2_const1 z w) (cd2_w z w) hg, ode_A2_2_def]
  rcases partials2_const1 z w with ⟨hβz, hβw, _, hβzw⟩
  rcases partials2_w z w with ⟨hsz, hsw, _, hszw⟩
  rw [hβz, hβw, hβzw, hsz, hsw, hszw]
  ring

/-- Lifting theorem for `A^2_2`: any `C²` solution of `ode_A2_2` lifts to a `C²` solution of
`reducedPDE2` via `f(z, w) = g(w)`. -/
theorem table4_A2_2_solution {I : Set ℝ} {g : ℝ → ℝ}
    (hg : IsReducedODESolution ode_A2_2 I g) :
    IsReducedPDESolution reducedPDE2 { q : ℝ × ℝ | q.2 ∈ I } (fun _ w ↦ g w) := by
  have hsol := lift_ode_solution (pdeOp := reducedPDE2) (odeOp := ode_A2_2)
    (D := Set.univ) (s := fun _ w ↦ w) (f := fun _ w ↦ g w) (pref := fun _ _ ↦ 1)
    isOpen_univ (fun ⟨z, w⟩ _ ↦ cd2_w z w)
    (fun ⟨z, w⟩ _ hgc ↦ contDiffAt_uncurry2_eq (fun _ _ ↦ rfl) (hgc.comp (z, w) contDiffAt_snd))
    (fun _ _ _ hgc ↦ by rw [one_mul]; exact table4_A2_2_reduction hgc) hg
  simpa only [Set.mem_univ, true_and] using hsol

/-! ### Row 3: Reductions of `reducedPDE3` (`A^1_3`–`A^3_3`) -/

/-- The invariants `{w / ln z, f z ln z}` of `A^1_3` are annihilated by
`V₁ = (z ln z, w, -f (1 + ln z))` for `z > 0`, `ln z ≠ 0`. -/
theorem table4_A1_3_invariants {q : ℝ × ℝ × ℝ} (hz : 0 < q.1) (hlz : Real.log q.1 ≠ 0) :
    vfApply3 (fun p ↦ (p.1 * Real.log p.1, p.2.1, -p.2.2 * (1 + Real.log p.1)))
      (fun p ↦ p.2.1 / Real.log p.1) q = 0 ∧
    vfApply3 (fun p ↦ (p.1 * Real.log p.1, p.2.1, -p.2.2 * (1 + Real.log p.1)))
      (fun p ↦ p.2.2 * p.1 * Real.log p.1) q = 0 := by
  rcases q with ⟨z, w, f⟩
  dsimp only at hz hlz
  have hlog : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ Real.log p.1) (z⁻¹ • coord3z) (z, w, f) := by
    simpa only [Function.comp_def] using
      (Real.hasDerivAt_log hz.ne').comp_hasFDerivAt (z, w, f) (hasFDerivAt_coord3z (z, w, f))
  refine ⟨?_, ?_⟩
  · have h := hasFDerivAt_div_3 (hasFDerivAt_coord3w (z, w, f)) hlog hlz
    rw [vfApply3_eq_of_hasFDerivAt h]
    simp [coord3z, coord3w]
    field_simp [hz.ne', hlz]
    ring
  · have h := ((hasFDerivAt_coord3f (z, w, f)).mul (hasFDerivAt_coord3z (z, w, f))).mul hlog
    rw [vfApply3_eq_of_hasFDerivAt h]
    simp [coord3z, coord3f]
    field_simp [hz.ne']
    ring

private lemma partials2_invZLogZ {z w : ℝ} (hz : 0 < z) (hlz : Real.log z ≠ 0) :
    partialZ (fun z' _ ↦ (z' * Real.log z')⁻¹) z w =
      -(Real.log z + 1) / (z ^ 2 * Real.log z ^ 2) ∧
    partialW (fun z' _ ↦ (z' * Real.log z')⁻¹) z w = 0 ∧
    partialZZ (fun z' _ ↦ (z' * Real.log z')⁻¹) z w =
      (2 * Real.log z ^ 2 + 3 * Real.log z + 2) / (z ^ 3 * Real.log z ^ 3) ∧
    partialZW (fun z' _ ↦ (z' * Real.log z')⁻¹) z w = 0 := by
  have hdz : ∀ z' w', 0 < z' → Real.log z' ≠ 0 →
      partialZ (fun z'' _ ↦ (z'' * Real.log z'')⁻¹) z' w' =
        -(Real.log z' + 1) / (z' ^ 2 * Real.log z' ^ 2) := by
    intro z' w' hz' hlz'
    have hmul : HasDerivAt (fun t ↦ t * Real.log t) (1 * Real.log z' + z' * z'⁻¹) z' :=
      (hasDerivAt_id' z').mul (Real.hasDerivAt_log hz'.ne')
    rw [partialZ_eq_of_hasDerivAt (hmul.inv (mul_ne_zero hz'.ne' hlz'))]
    field_simp [hz'.ne', hlz']
  have hev : (fun z' ↦ partialZ (fun z'' _ ↦ (z'' * Real.log z'')⁻¹) z' w) =ᶠ[nhds z]
      fun z' ↦ -(Real.log z' + 1) / (z' ^ 2 * Real.log z' ^ 2) := by
    have hcont : ContinuousAt Real.log z := Real.continuousAt_log hz.ne'
    filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hz,
      hcont.preimage_mem_nhds (isOpen_ne.mem_nhds hlz)] with z' hz' hlz'
    exact hdz z' w hz' hlz'
  refine ⟨hdz z w hz hlz, partialW_eq_of_hasDerivAt (hasDerivAt_const w (z * Real.log z)⁻¹), ?_,
    partialZW_eq_zero_of_const (fun w' ↦ hdz z w' hz hlz)⟩
  have hnum := ((Real.hasDerivAt_log hz.ne').add (hasDerivAt_const z 1)).neg
  have hden := (hasDerivAt_sq_id z).mul (hasDerivAt_log_sq hz.ne')
  have hq := hnum.div hden (mul_ne_zero (pow_ne_zero 2 hz.ne') (pow_ne_zero 2 hlz))
  rw [partialZZ_eq_of_ev_hasDerivAt hev hq]
  simp only [Pi.mul_apply, Pi.add_apply, Pi.neg_apply]
  field_simp [hz.ne', hlz]
  ring

private lemma partials2_wDivLogZ {z w : ℝ} (hz : 0 < z) (hlz : Real.log z ≠ 0) :
    partialZ (fun z' w' ↦ w' / Real.log z') z w = -w / (z * Real.log z ^ 2) ∧
    partialW (fun z' w' ↦ w' / Real.log z') z w = (Real.log z)⁻¹ ∧
    partialZZ (fun z' w' ↦ w' / Real.log z') z w =
      w * (Real.log z + 2) / (z ^ 2 * Real.log z ^ 3) ∧
    partialZW (fun z' w' ↦ w' / Real.log z') z w = -(z * Real.log z ^ 2)⁻¹ := by
  have hdz : ∀ z' w', 0 < z' → Real.log z' ≠ 0 →
      partialZ (fun z'' w'' ↦ w'' / Real.log z'') z' w' = -w' / (z' * Real.log z' ^ 2) := by
    intro z' w' hz' hlz'
    have h := (hasDerivAt_const z' w').div (Real.hasDerivAt_log hz'.ne') hlz'
    rw [partialZ_eq_of_hasDerivAt h]
    field_simp [hz'.ne', hlz']
    ring
  have hevZ : (fun z' ↦ partialZ (fun z'' w'' ↦ w'' / Real.log z'') z' w) =ᶠ[nhds z]
      fun z' ↦ -w / (z' * Real.log z' ^ 2) := by
    have hcont : ContinuousAt Real.log z := Real.continuousAt_log hz.ne'
    filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hz,
      hcont.preimage_mem_nhds (isOpen_ne.mem_nhds hlz)] with z' hz' hlz'
    exact hdz z' w hz' hlz'
  have hevW : (fun w' ↦ partialZ (fun z'' w'' ↦ w'' / Real.log z'') z w') =ᶠ[nhds w]
      fun w' ↦ -w' / (z * Real.log z ^ 2) :=
    Filter.Eventually.of_forall (fun w' ↦ hdz z w' hz hlz)
  refine ⟨hdz z w hz hlz, ?_, ?_, ?_⟩
  · simpa only [one_div] using partialW_eq_of_hasDerivAt ((hasDerivAt_id' w).div_const (Real.log z))
  · have hden := (hasDerivAt_id' z).mul (hasDerivAt_log_sq hz.ne')
    have hq := (hasDerivAt_const z (-w)).div hden (mul_ne_zero hz.ne' (pow_ne_zero 2 hlz))
    rw [partialZZ_eq_of_ev_hasDerivAt hevZ hq]
    simp only [Pi.mul_apply]
    field_simp [hz.ne', hlz]
    ring
  · have hq := (hasDerivAt_id' w).neg.div_const (z * Real.log z ^ 2)
    rw [partialZW_eq_of_ev_hasDerivAt hevW hq]
    field_simp [hz.ne', hlz]

/-- Pointwise factored ODE reduction for `A^1_3`: `f(z, w) = g(w / ln z) / (z ln z)` reduces
`reducedPDE3 a` to `(z³ (ln z)⁴)⁻¹ * ode_A1_3 a g (w / ln z)` for `z > 0`, `ln z ≠ 0`. -/
theorem table4_A1_3_reduction (a : ℝ) {g : ℝ → ℝ} {z w : ℝ} (hz : 0 < z) (hlz : Real.log z ≠ 0)
    (hg : ContDiffAt ℝ 2 g (w / Real.log z)) :
    reducedPDE3 a (fun z' w' ↦ g (w' / Real.log z') / (z' * Real.log z')) z w =
      (z ^ 3 * Real.log z ^ 4)⁻¹ * ode_A1_3 a g (w / Real.log z) := by
  have hfun : (fun z' w' ↦ g (w' / Real.log z') / (z' * Real.log z')) =
      fun z' w' ↦ (z' * Real.log z')⁻¹ * g (w' / Real.log z') := by
    funext z' w'; rw [div_eq_inv_mul]
  rw [hfun, reducedPDE3_mul_comp1 a (cd2_invZLogZ hz hlz) (cd2_wDivLogZ hz hlz) hg, ode_A1_3_def]
  rcases partials2_invZLogZ (w := w) hz hlz with ⟨hβz, hβw, hβzz, hβzw⟩
  rcases partials2_wDivLogZ (w := w) hz hlz with ⟨hsz, hsw, hszz, hszw⟩
  rw [hβz, hβw, hβzz, hβzw, hsz, hsw, hszz, hszw]
  field_simp [hz.ne', hlz]
  ring

/-- Lifting theorem for `A^1_3`: any `C²` solution of `ode_A1_3 a` lifts to a `C²` solution of
`reducedPDE3 a` via `f(z, w) = g(w / ln z) / (z ln z)`. -/
theorem table4_A1_3_solution (a : ℝ) {I : Set ℝ} {g : ℝ → ℝ}
    (hg : IsReducedODESolution (ode_A1_3 a) I g) :
    IsReducedPDESolution (reducedPDE3 a)
      { q : ℝ × ℝ | 0 < q.1 ∧ Real.log q.1 ≠ 0 ∧ q.2 / Real.log q.1 ∈ I }
      (fun z w ↦ g (w / Real.log z) / (z * Real.log z)) := by
  have hsol := lift_ode_solution (pdeOp := reducedPDE3 a) (odeOp := ode_A1_3 a)
    (D := { q : ℝ × ℝ | 0 < q.1 ∧ Real.log q.1 ≠ 0 })
    (s := fun z w ↦ w / Real.log z)
    (f := fun z w ↦ g (w / Real.log z) / (z * Real.log z))
    (pref := fun z _ ↦ (z ^ 3 * Real.log z ^ 4)⁻¹)
    isOpen_pos_and_log_ne_zero (fun ⟨_, _⟩ ⟨hz, hlz⟩ ↦ cd2_wDivLogZ hz hlz)
    (fun ⟨z, w⟩ ⟨hz, hlz⟩ hgc ↦ contDiffAt_uncurry2_eq (fun _ _ ↦ rfl)
      ((hgc.comp (z, w) (contDiffAt_snd.div (contDiffAt_fst.log hz.ne') hlz)).div
        (contDiffAt_fst.mul (contDiffAt_fst.log hz.ne')) (mul_ne_zero hz.ne' hlz)))
    (fun _ _ ⟨hz, hlz⟩ hgc ↦ table4_A1_3_reduction a hz hlz hgc) hg
  simpa only [Set.mem_ofPred_eq, and_assoc] using hsol

/-- The invariants `{z, f}` of `A^2_3` are annihilated by `V₂ = (0, 1, 0)`. -/
theorem table4_A2_3_invariants (q : ℝ × ℝ × ℝ) :
    vfApply3 (fun _ ↦ (0, 1, 0)) (fun p ↦ p.1) q = 0 ∧
    vfApply3 (fun _ ↦ (0, 1, 0)) (fun p ↦ p.2.2) q = 0 :=
  table4_A1_1_invariants q

/-- Pointwise factored ODE reduction for `A^2_3`: `f(z, w) = g(z)` reduces `reducedPDE3 a`
to `-a * ode_A2_3 g z`. -/
theorem table4_A2_3_reduction (a : ℝ) {g : ℝ → ℝ} {z w : ℝ} (hg : ContDiffAt ℝ 2 g z) :
    reducedPDE3 a (fun z' _ ↦ g z') z w = -a * ode_A2_3 g z := by
  have hfun : (fun z' (_ : ℝ) ↦ g z') = fun z' _ ↦ (1 : ℝ) * g z' := by
    funext z' _; ring
  rw [hfun, reducedPDE3_mul_comp1 a (cd2_const1 z w) (cd2_z z w) hg, ode_A2_3_def]
  rcases partials2_const1 z w with ⟨hβz, hβw, hβzz, hβzw⟩
  rcases partials2_z z w with ⟨hsz, hsw, hszz, hszw⟩
  rw [hβz, hβw, hβzz, hβzw, hsz, hsw, hszz, hszw]
  ring

/-- Lifting theorem for `A^2_3`: any `C²` solution of `ode_A2_3` lifts to a `C²` solution of
`reducedPDE3 a` via `f(z, w) = g(z)`. -/
theorem table4_A2_3_solution (a : ℝ) {I : Set ℝ} {g : ℝ → ℝ}
    (hg : IsReducedODESolution ode_A2_3 I g) :
    IsReducedPDESolution (reducedPDE3 a) { q : ℝ × ℝ | q.1 ∈ I } (fun z _ ↦ g z) := by
  have hsol := lift_ode_solution (pdeOp := reducedPDE3 a) (odeOp := ode_A2_3)
    (D := Set.univ) (s := fun z _ ↦ z) (f := fun z _ ↦ g z) (pref := fun _ _ ↦ -a)
    isOpen_univ (fun ⟨z, w⟩ _ ↦ cd2_z z w)
    (fun ⟨z, w⟩ _ hgc ↦ contDiffAt_uncurry2_eq (fun _ _ ↦ rfl) (hgc.comp (z, w) contDiffAt_fst))
    (fun _ _ _ hgc ↦ table4_A2_3_reduction a hgc) hg
  simpa only [Set.mem_univ, true_and] using hsol

/-- The invariants `{w, f z}` of `A^3_3` are annihilated by `V₃ = (z, 0, -f)`. -/
theorem table4_A3_3_invariants (q : ℝ × ℝ × ℝ) :
    vfApply3 (fun p ↦ (p.1, 0, -p.2.2)) (fun p ↦ p.2.1) q = 0 ∧
    vfApply3 (fun p ↦ (p.1, 0, -p.2.2)) (fun p ↦ p.2.2 * p.1) q = 0 :=
  table4_A1_2_invariants q

/-- Pointwise factored ODE reduction for `A^3_3`: `f(z, w) = g(w) / z` reduces `reducedPDE3 a`
to `(z³)⁻¹ * ode_A3_3 g w` for `z ≠ 0`. -/
theorem table4_A3_3_reduction (a : ℝ) {g : ℝ → ℝ} {z w : ℝ} (hz : z ≠ 0)
    (hg : ContDiffAt ℝ 2 g w) :
    reducedPDE3 a (fun z' w' ↦ g w' / z') z w = (z ^ 3)⁻¹ * ode_A3_3 g w := by
  have hfun : (fun z' w' ↦ g w' / z') = fun z' w' ↦ z'⁻¹ * g w' := by
    funext z' w'; rw [div_eq_inv_mul]
  rw [hfun, reducedPDE3_mul_comp1 a (cd2_invZ hz) (cd2_w z w) hg, ode_A3_3_def]
  rcases partials2_invZ (w := w) hz with ⟨hβz, hβw, hβzz, hβzw⟩
  rcases partials2_w z w with ⟨hsz, hsw, hszz, hszw⟩
  rw [hβz, hβw, hβzz, hβzw, hsz, hsw, hszz, hszw]
  field_simp [hz]
  ring

/-- Lifting theorem for `A^3_3`: any `C²` solution of `ode_A3_3` lifts to a `C²` solution of
`reducedPDE3 a` via `f(z, w) = g(w) / z`. -/
theorem table4_A3_3_solution (a : ℝ) {I : Set ℝ} {g : ℝ → ℝ}
    (hg : IsReducedODESolution ode_A3_3 I g) :
    IsReducedPDESolution (reducedPDE3 a) { q : ℝ × ℝ | q.1 ≠ 0 ∧ q.2 ∈ I }
      (fun z w ↦ g w / z) := by
  have hD : IsOpen { q : ℝ × ℝ | q.1 ≠ 0 } := isOpen_ne.preimage continuous_fst
  have hsol := lift_ode_solution (pdeOp := reducedPDE3 a) (odeOp := ode_A3_3)
    (D := { q : ℝ × ℝ | q.1 ≠ 0 }) (s := fun _ w ↦ w) (f := fun z w ↦ g w / z)
    (pref := fun z _ ↦ (z ^ 3)⁻¹)
    hD (fun ⟨z, w⟩ _ ↦ cd2_w z w)
    (fun ⟨z, w⟩ hz hgc ↦ contDiffAt_uncurry2_eq (fun _ _ ↦ rfl)
      ((hgc.comp (z, w) contDiffAt_snd).div contDiffAt_fst hz))
    (fun _ _ hz hgc ↦ table4_A3_3_reduction a hz hgc) hg
  simpa only [Set.mem_ofPred_eq] using hsol

/-! ### Row 4: Reductions of `reducedPDE4` (`A^1_4`–`A^2_4`) and Formalization Note 2 -/

/-- The invariants `{w, f z (4 - ln z (4 - ln z))}` of `A^1_4` are annihilated by
`V₄ = (z (2 - ln z), 0, f ln z)` for `z > 0`. -/
theorem table4_A1_4_invariants {q : ℝ × ℝ × ℝ} (hz : 0 < q.1) :
    vfApply3 (fun p ↦ (p.1 * (2 - Real.log p.1), 0, p.2.2 * Real.log p.1))
      (fun p ↦ p.2.1) q = 0 ∧
    vfApply3 (fun p ↦ (p.1 * (2 - Real.log p.1), 0, p.2.2 * Real.log p.1))
      (fun p ↦ p.2.2 * p.1 * (4 - Real.log p.1 * (4 - Real.log p.1))) q = 0 := by
  rcases q with ⟨z, w, f⟩
  dsimp only at hz
  refine ⟨?_, ?_⟩
  · rw [vfApply3_eq_of_hasFDerivAt (hasFDerivAt_coord3w (z, w, f))]
    simp [coord3w]
  · have hlog : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ Real.log p.1) (z⁻¹ • coord3z) (z, w, f) := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_log hz.ne').comp_hasFDerivAt (z, w, f) (hasFDerivAt_coord3z (z, w, f))
    have hP := (hasFDerivAt_const (4 : ℝ) (z, w, f)).sub
      (hlog.mul ((hasFDerivAt_const (4 : ℝ) (z, w, f)).sub hlog))
    have h := ((hasFDerivAt_coord3f (z, w, f)).mul (hasFDerivAt_coord3z (z, w, f))).mul hP
    rw [vfApply3_eq_of_hasFDerivAt h]
    simp [coord3z, coord3f]
    field_simp [hz.ne']
    ring

private lemma partials2_invZQuadLog {z w : ℝ} (hz : 0 < z)
    (hp : 4 - Real.log z * (4 - Real.log z) ≠ 0) :
    partialZ (fun z' _ ↦ (z' * (4 - Real.log z' * (4 - Real.log z')))⁻¹) z w =
      -(Real.log z * (Real.log z - 2)) / (z ^ 2 * (4 - Real.log z * (4 - Real.log z)) ^ 2) ∧
    partialW (fun z' _ ↦ (z' * (4 - Real.log z' * (4 - Real.log z')))⁻¹) z w = 0 ∧
    partialZZ (fun z' _ ↦ (z' * (4 - Real.log z' * (4 - Real.log z')))⁻¹) z w =
      (2 * Real.log z ^ 2 - 2 * Real.log z + 2) /
        (z ^ 3 * (4 - Real.log z * (4 - Real.log z)) ^ 2) := by
  have hL2 : Real.log z - 2 ≠ 0 := by
    intro h0; apply hp; nlinarith
  have hdz : ∀ z', 0 < z' → 4 - Real.log z' * (4 - Real.log z') ≠ 0 →
      partialZ (fun z'' _ ↦ (z'' * (4 - Real.log z'' * (4 - Real.log z'')))⁻¹) z' w =
        -(Real.log z' * (Real.log z' - 2)) /
          (z' ^ 2 * (4 - Real.log z' * (4 - Real.log z')) ^ 2) := by
    intro z' hz' hp'
    have hlog := Real.hasDerivAt_log hz'.ne'
    have hP := (hasDerivAt_const z' (4 : ℝ)).sub (hlog.mul ((hasDerivAt_const z' (4 : ℝ)).sub hlog))
    have hden := (hasDerivAt_id' z').mul hP
    rw [partialZ_eq_of_hasDerivAt (hden.inv (mul_ne_zero hz'.ne' hp'))]
    simp only [Pi.mul_apply, Pi.sub_apply]
    field_simp [hz'.ne', hp']
    ring
  have hev : (fun z' ↦
        partialZ (fun z'' _ ↦ (z'' * (4 - Real.log z'' * (4 - Real.log z'')))⁻¹) z' w) =ᶠ[nhds z]
      fun z' ↦ -(Real.log z' * (Real.log z' - 2)) /
        (z' ^ 2 * (4 - Real.log z' * (4 - Real.log z')) ^ 2) := by
    have hlog : ContinuousAt Real.log z := Real.continuousAt_log hz.ne'
    have hPc : ContinuousAt (fun t ↦ 4 - Real.log t * (4 - Real.log t)) z :=
      continuousAt_const.sub (hlog.mul (continuousAt_const.sub hlog))
    filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hz,
      hPc.preimage_mem_nhds (isOpen_ne.mem_nhds hp)] with z' hz' hp'
    exact hdz z' hz' hp'
  refine ⟨hdz z hz hp,
    partialW_eq_of_hasDerivAt (hasDerivAt_const w (z * (4 - Real.log z * (4 - Real.log z)))⁻¹), ?_⟩
  have hlog := Real.hasDerivAt_log hz.ne'
  have hnum := (hlog.mul (hlog.sub (hasDerivAt_const z 2))).neg
  have hP := (hasDerivAt_const z (4 : ℝ)).sub (hlog.mul ((hasDerivAt_const z (4 : ℝ)).sub hlog))
  have hP2 := hP.pow 2
  have hden := (hasDerivAt_sq_id z).mul hP2
  have hq := hnum.div hden (mul_ne_zero (pow_ne_zero 2 hz.ne') (pow_ne_zero 2 hp))
  rw [partialZZ_eq_of_ev_hasDerivAt hev hq]
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.neg_apply, Pi.pow_apply, Nat.cast_ofNat]
  have hPeq : 4 - Real.log z * (4 - Real.log z) = (Real.log z - 2) ^ 2 := by ring
  rw [hPeq]
  field_simp [hz.ne', hL2]
  ring

/-- Pointwise factored ODE reduction for `A^1_4`:
`f(z, w) = g(w) / (z (4 - ln z (4 - ln z)))` reduces `reducedPDE4 a` to
`(z³ (4 - ln z (4 - ln z))³)⁻¹ * ode_A1_4 a g w` for `z > 0`, `4 - ln z (4 - ln z) ≠ 0`. -/
theorem table4_A1_4_reduction (a : ℝ) {g : ℝ → ℝ} {z w : ℝ} (hz : 0 < z)
    (hp : 4 - Real.log z * (4 - Real.log z) ≠ 0) (hg : ContDiffAt ℝ 2 g w) :
    reducedPDE4 a (fun z' w' ↦ g w' / (z' * (4 - Real.log z' * (4 - Real.log z')))) z w =
      (z ^ 3 * (4 - Real.log z * (4 - Real.log z)) ^ 3)⁻¹ * ode_A1_4 a g w := by
  have hfun : (fun z' w' ↦ g w' / (z' * (4 - Real.log z' * (4 - Real.log z')))) =
      fun z' w' ↦ (z' * (4 - Real.log z' * (4 - Real.log z')))⁻¹ * g w' := by
    funext z' w'; rw [div_eq_inv_mul]
  rw [hfun, reducedPDE4_mul_comp1 a (cd2_invZQuadLog hz hp) (cd2_w z w) hg, ode_A1_4_def]
  rcases partials2_invZQuadLog (w := w) hz hp with ⟨hβz, hβw, hβzz⟩
  rcases partials2_w z w with ⟨hsz, hsw, hszz, _⟩
  rw [hβz, hβw, hβzz, hsz, hsw, hszz]
  have hL2 : Real.log z - 2 ≠ 0 := by intro h0; apply hp; nlinarith
  have hPeq : 4 - Real.log z * (4 - Real.log z) = (Real.log z - 2) ^ 2 := by ring
  rw [hPeq]
  field_simp [hz.ne', hL2]
  ring

/-- Lifting theorem for `A^1_4`: any `C²` solution of `ode_A1_4 a` lifts to a `C²` solution of
`reducedPDE4 a` via `f(z, w) = g(w) / (z (4 - ln z (4 - ln z)))`. -/
theorem table4_A1_4_solution (a : ℝ) {I : Set ℝ} {g : ℝ → ℝ}
    (hg : IsReducedODESolution (ode_A1_4 a) I g) :
    IsReducedPDESolution (reducedPDE4 a)
      { q : ℝ × ℝ | 0 < q.1 ∧ 4 - Real.log q.1 * (4 - Real.log q.1) ≠ 0 ∧ q.2 ∈ I }
      (fun z w ↦ g w / (z * (4 - Real.log z * (4 - Real.log z)))) := by
  have hsol := lift_ode_solution (pdeOp := reducedPDE4 a) (odeOp := ode_A1_4 a)
    (D := { q : ℝ × ℝ | 0 < q.1 ∧ 4 - Real.log q.1 * (4 - Real.log q.1) ≠ 0 })
    (s := fun _ w ↦ w)
    (f := fun z w ↦ g w / (z * (4 - Real.log z * (4 - Real.log z))))
    (pref := fun z _ ↦ (z ^ 3 * (4 - Real.log z * (4 - Real.log z)) ^ 3)⁻¹)
    isOpen_pos_and_quadLog_ne_zero (fun ⟨z, w⟩ _ ↦ cd2_w z w)
    (fun ⟨z, w⟩ ⟨hz, hp⟩ hgc ↦ by
      have hlog : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ Real.log q.1) (z, w) :=
        contDiffAt_fst.log hz.ne'
      have hP : ContDiffAt ℝ 2
          (fun q : ℝ × ℝ ↦ 4 - Real.log q.1 * (4 - Real.log q.1)) (z, w) :=
        contDiffAt_const.sub (hlog.mul (contDiffAt_const.sub hlog))
      exact contDiffAt_uncurry2_eq (fun _ _ ↦ rfl)
        ((hgc.comp (z, w) contDiffAt_snd).div
          (contDiffAt_fst.mul hP) (mul_ne_zero hz.ne' hp)))
    (fun _ _ ⟨hz, hp⟩ hgc ↦ table4_A1_4_reduction a hz hp hgc) hg
  simpa only [Set.mem_ofPred_eq, and_assoc] using hsol

/-- The invariants `{z, f / w}` of `A^2_4` are annihilated by `V₁ + V₃ = (0, w, f)` for
`w ≠ 0`. -/
theorem table4_A2_4_invariants {q : ℝ × ℝ × ℝ} (hw : q.2.1 ≠ 0) :
    vfApply3 (fun p ↦ (0, p.2.1, p.2.2)) (fun p ↦ p.1) q = 0 ∧
    vfApply3 (fun p ↦ (0, p.2.1, p.2.2)) (fun p ↦ p.2.2 / p.2.1) q = 0 :=
  table4_A3_1_invariants hw

/-- Pointwise factored ODE reduction for `A^2_4` (repaired): `f(z, w) = w * g(z)` reduces
`reducedPDE4 a` to `w² * ode_A2_4 a g z`. -/
theorem table4_A2_4_reduction (a : ℝ) {g : ℝ → ℝ} {z w : ℝ} (hg : ContDiffAt ℝ 2 g z) :
    reducedPDE4 a (fun z' w' ↦ w' * g z') z w = w ^ 2 * ode_A2_4 a g z := by
  rw [reducedPDE4_mul_comp1 a (cd2_w z w) (cd2_z z w) hg, ode_A2_4_def]
  rcases partials2_w z w with ⟨hβz, hβw, hβzz, _⟩
  rcases partials2_z z w with ⟨hsz, hsw, hszz, _⟩
  rw [hβz, hβw, hβzz, hsz, hsw, hszz]
  ring

/-- Lifting theorem for `A^2_4` (repaired): any `C²` solution of `ode_A2_4 a` lifts to a `C²`
solution of `reducedPDE4 a` via `f(z, w) = w * g(z)`. -/
theorem table4_A2_4_solution (a : ℝ) {I : Set ℝ} {g : ℝ → ℝ}
    (hg : IsReducedODESolution (ode_A2_4 a) I g) :
    IsReducedPDESolution (reducedPDE4 a) { q : ℝ × ℝ | q.1 ∈ I } (fun z w ↦ w * g z) := by
  have hsol := lift_ode_solution (pdeOp := reducedPDE4 a) (odeOp := ode_A2_4 a)
    (D := Set.univ) (s := fun z _ ↦ z) (f := fun z w ↦ w * g z) (pref := fun _ w ↦ w ^ 2)
    isOpen_univ (fun ⟨z, w⟩ _ ↦ cd2_z z w)
    (fun ⟨z, w⟩ _ hgc ↦ contDiffAt_uncurry2_eq (fun _ _ ↦ rfl)
      (contDiffAt_snd.mul (hgc.comp (z, w) contDiffAt_fst)))
    (fun _ _ _ hgc ↦ table4_A2_4_reduction a hgc) hg
  simpa only [Set.mem_univ, true_and] using hsol

/-- Disproof of the literal published ODE for `A^2_4`: the smooth function `g(s) = 2 / s` on
`s > 0` is an exact `C²` solution of `ode_A2_4_paper 1 g s = 0`, yet its similarity lift
`f(z, w) = w * (2 / z)` evaluates `reducedPDE4 1 f 1 1 = 8 ≠ 0`, hence fails to solve
`reducedPDE4 1` on `{q : ℝ × ℝ | 0 < q.1}`. -/
theorem counterexample_table4_A2_4_paper :
    IsReducedODESolution (ode_A2_4_paper 1) { s : ℝ | 0 < s } (fun s ↦ 2 / s) ∧
    reducedPDE4 1 (fun z w ↦ w * (2 / z)) 1 1 = 8 ∧
    ¬ IsReducedPDESolution (reducedPDE4 1) { q : ℝ × ℝ | 0 < q.1 }
      (fun z w ↦ w * (2 / z)) := by
  have hd1 : ∀ s : ℝ, s ≠ 0 → deriv (fun t : ℝ ↦ 2 / t) s = -2 / s ^ 2 := by
    intro s hs
    have hfun : (fun t : ℝ ↦ 2 / t) = (fun _ ↦ (2 : ℝ)) / (fun t ↦ t) := rfl
    have h := (hasDerivAt_const s (2 : ℝ)).div (hasDerivAt_id' s) hs
    rw [hfun, h.deriv]
    field_simp [hs]
    ring
  have hd2 : ∀ s : ℝ, s ≠ 0 → deriv (deriv (fun t : ℝ ↦ 2 / t)) s = 4 / s ^ 3 := by
    intro s hs
    have hev : deriv (fun t : ℝ ↦ 2 / t) =ᶠ[nhds s] fun t ↦ -2 / t ^ 2 := by
      filter_upwards [isOpen_ne.mem_nhds hs] with t ht
      exact hd1 t ht
    have hq := (hasDerivAt_const s (-2 : ℝ)).div (hasDerivAt_sq_id s) (pow_ne_zero 2 hs)
    rw [(hq.congr_of_eventuallyEq hev).deriv]
    field_simp [hs]
    ring
  have hcd : ∀ s : ℝ, 0 < s → ContDiffAt ℝ 2 (fun t : ℝ ↦ 2 / t) s := fun s hs ↦
    contDiffAt_const.div contDiffAt_id hs.ne'
  have hode : IsReducedODESolution (ode_A2_4_paper 1) { s : ℝ | 0 < s } (fun s ↦ 2 / s) := by
    rw [isReducedODESolution_iff]
    refine ⟨isOpen_lt continuous_const continuous_id, hcd, fun s hs ↦ ?_⟩
    rw [Set.mem_ofPred_eq] at hs
    rw [ode_A2_4_paper_def, hd1 s hs.ne', hd2 s hs.ne']
    field_simp [hs.ne']
    ring
  have heval : reducedPDE4 1 (fun z w ↦ w * (2 / z)) 1 1 = 8 := by
    rw [table4_A2_4_reduction 1 (hcd 1 zero_lt_one), ode_A2_4_def,
      hd1 1 one_ne_zero, hd2 1 one_ne_zero]
    norm_num
  refine ⟨hode, heval, ?_⟩
  intro hsol
  rw [isReducedPDESolution_iff] at hsol
  have h0 := hsol.2.2 (1, 1) (Set.mem_ofPred_eq.mpr zero_lt_one)
  dsimp only at h0
  linarith

end

end Papers.arxiv_1408_0242
