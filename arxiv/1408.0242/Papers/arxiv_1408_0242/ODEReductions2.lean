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

public import Papers.arxiv_1408_0242.Defs
public import Papers.arxiv_1408_0242.ChainRules
public import Papers.arxiv_1408_0242.SimilarityReductions

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Section 5: ODE Reductions for Table 4, Rows 5–9

Formalizes the 14 second-stage symmetry reductions in Table 4, Rows 5–9 (`A^1_5` through `A^2_9`)
of Nadjafikhah–Jafari:
- All ODE differential operators `ode_A1_5` through `ode_A2_9` (including both the literal
  `ode_A3_5_paper` and repaired `ode_A3_5` operators for `A^3_5`);
- Annihilation of each pair of similarity invariants `{s, g}` by the corresponding generator `V`;
- Exact pointwise factored PDE-to-ODE reduction identities and `C²` solution lifting theorems
  `IsReducedODESolution → IsReducedPDESolution` for all 14 entries;
- Explicit counterexample `counterexample_table4_A3_5_paper` refuting the extraneous factor `s`
  in the literal Table 4 entry for `A^3_5` (`main.tex:312`) using the paper's own Table 5
  solution `g(s) = 2 e^s / (-1 + e^s)`.

All proofs use only standard Lean axioms.
-/

namespace Papers.arxiv_1408_0242

public section

/-! ### ODE Operators -/

/-- Reduced ODE operator for `A^1_5`:
`g g' (1 - g - 2 s) - g² + s (s - 1) (g'² - g g'')`. -/
noncomputable def ode_A1_5 (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  g s * deriv g s * (1 - g s - 2 * s) - g s ^ 2 +
    s * (s - 1) * (deriv g s ^ 2 - g s * deriv (deriv g) s)

theorem ode_A1_5_def (g : ℝ → ℝ) (s : ℝ) :
    ode_A1_5 g s =
      g s * deriv g s * (1 - g s - 2 * s) - g s ^ 2 +
        s * (s - 1) * (deriv g s ^ 2 - g s * deriv (deriv g) s) := by rfl

/-- Reduced ODE operator for `A^2_5`: `-g'² + g g''`. -/
noncomputable def ode_A2_5 (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  -(deriv g s ^ 2) + g s * deriv (deriv g) s

theorem ode_A2_5_def (g : ℝ → ℝ) (s : ℝ) :
    ode_A2_5 g s = -(deriv g s ^ 2) + g s * deriv (deriv g) s := by rfl

/-- Literal ODE operator printed for `A^3_5` (with the extraneous factor `s`):
`g² g' - 2 g'² + 2 s g g''`. -/
noncomputable def ode_A3_5_paper (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  g s ^ 2 * deriv g s - 2 * deriv g s ^ 2 + 2 * s * g s * deriv (deriv g) s

theorem ode_A3_5_paper_def (g : ℝ → ℝ) (s : ℝ) :
    ode_A3_5_paper g s =
      g s ^ 2 * deriv g s - 2 * deriv g s ^ 2 + 2 * s * g s * deriv (deriv g) s := by rfl

/-- Repaired reduced ODE operator for `A^3_5`: `g² g' - 2 g'² + 2 g g''`. -/
noncomputable def ode_A3_5 (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  g s ^ 2 * deriv g s - 2 * deriv g s ^ 2 + 2 * g s * deriv (deriv g) s

theorem ode_A3_5_def (g : ℝ → ℝ) (s : ℝ) :
    ode_A3_5 g s =
      g s ^ 2 * deriv g s - 2 * deriv g s ^ 2 + 2 * g s * deriv (deriv g) s := by rfl

/-- Reduced ODE operator for `A^1_6`: `g' + 2`. -/
noncomputable def ode_A1_6 (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  deriv g s + 2

theorem ode_A1_6_def (g : ℝ → ℝ) (s : ℝ) :
    ode_A1_6 g s = deriv g s + 2 := by rfl

/-- Reduced ODE operator for `A^2_6`: `g³ - g'² + g g''`. -/
noncomputable def ode_A2_6 (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  g s ^ 3 - deriv g s ^ 2 + g s * deriv (deriv g) s

theorem ode_A2_6_def (g : ℝ → ℝ) (s : ℝ) :
    ode_A2_6 g s = g s ^ 3 - deriv g s ^ 2 + g s * deriv (deriv g) s := by rfl

/-- Reduced ODE operator for `A^3_6`: `g² g' - g'² + g g''`. -/
noncomputable def ode_A3_6 (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  g s ^ 2 * deriv g s - deriv g s ^ 2 + g s * deriv (deriv g) s

theorem ode_A3_6_def (g : ℝ → ℝ) (s : ℝ) :
    ode_A3_6 g s = g s ^ 2 * deriv g s - deriv g s ^ 2 + g s * deriv (deriv g) s := by rfl

/-- Reduced ODE operator for `A^1_7`: `g'`. -/
noncomputable def ode_A1_7 (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  deriv g s

theorem ode_A1_7_def (g : ℝ → ℝ) (s : ℝ) :
    ode_A1_7 g s = deriv g s := by rfl

/-- Reduced ODE operator for `A^2_7`: `g² g' - g'² + g g''`. -/
noncomputable def ode_A2_7 (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  g s ^ 2 * deriv g s - deriv g s ^ 2 + g s * deriv (deriv g) s

theorem ode_A2_7_def (g : ℝ → ℝ) (s : ℝ) :
    ode_A2_7 g s = g s ^ 2 * deriv g s - deriv g s ^ 2 + g s * deriv (deriv g) s := by rfl

/-- Reduced ODE operator for `A^1_8`: `g'² - g g''`. -/
noncomputable def ode_A1_8 (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  deriv g s ^ 2 - g s * deriv (deriv g) s

theorem ode_A1_8_def (g : ℝ → ℝ) (s : ℝ) :
    ode_A1_8 g s = deriv g s ^ 2 - g s * deriv (deriv g) s := by rfl

/-- Reduced ODE operator for `A^2_8`: `g² (g' + 2 a)`. -/
noncomputable def ode_A2_8 (a : ℝ) (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  g s ^ 2 * (deriv g s + 2 * a)

theorem ode_A2_8_def (a : ℝ) (g : ℝ → ℝ) (s : ℝ) :
    ode_A2_8 a g s = g s ^ 2 * (deriv g s + 2 * a) := by rfl

/-- Reduced ODE operator for `A^3_8`: `g² g' - a g'² + a g g''`. -/
noncomputable def ode_A3_8 (a : ℝ) (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  g s ^ 2 * deriv g s - a * deriv g s ^ 2 + a * g s * deriv (deriv g) s

theorem ode_A3_8_def (a : ℝ) (g : ℝ → ℝ) (s : ℝ) :
    ode_A3_8 a g s =
      g s ^ 2 * deriv g s - a * deriv g s ^ 2 + a * g s * deriv (deriv g) s := by rfl

/-- Reduced ODE operator for `A^4_8`:
`g² g' - a s² g'² + 2 a s g g' + a g² + a s² g g''`. -/
noncomputable def ode_A4_8 (a : ℝ) (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  g s ^ 2 * deriv g s - a * s ^ 2 * deriv g s ^ 2 + 2 * a * s * g s * deriv g s +
    a * g s ^ 2 + a * s ^ 2 * g s * deriv (deriv g) s

theorem ode_A4_8_def (a : ℝ) (g : ℝ → ℝ) (s : ℝ) :
    ode_A4_8 a g s =
      g s ^ 2 * deriv g s - a * s ^ 2 * deriv g s ^ 2 + 2 * a * s * g s * deriv g s +
        a * g s ^ 2 + a * s ^ 2 * g s * deriv (deriv g) s := by rfl

/-- Reduced ODE operator for `A^1_9`: `a g² g' + g'² - g g''`. -/
noncomputable def ode_A1_9 (a : ℝ) (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  a * g s ^ 2 * deriv g s + deriv g s ^ 2 - g s * deriv (deriv g) s

theorem ode_A1_9_def (a : ℝ) (g : ℝ → ℝ) (s : ℝ) :
    ode_A1_9 a g s =
      a * g s ^ 2 * deriv g s + deriv g s ^ 2 - g s * deriv (deriv g) s := by rfl

/-- Reduced ODE operator for `A^2_9`: `a g² g' + g'² - g g''`. -/
noncomputable def ode_A2_9 (a : ℝ) (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  a * g s ^ 2 * deriv g s + deriv g s ^ 2 - g s * deriv (deriv g) s

theorem ode_A2_9_def (a : ℝ) (g : ℝ → ℝ) (s : ℝ) :
    ode_A2_9 a g s =
      a * g s ^ 2 * deriv g s + deriv g s ^ 2 - g s * deriv (deriv g) s := by rfl

/-! ### Private 3D Directional Derivative, Coordinate Calculus & Lifting Helpers -/

private abbrev coord3z : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ _

private abbrev coord3w : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _)

private abbrev coord3f : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _)

private lemma fderiv3_apply_eq {I I' : ℝ × ℝ × ℝ → ℝ} {q v : ℝ × ℝ × ℝ}
    {L : ℝ × ℝ × ℝ →L[ℝ] ℝ} (hL : HasFDerivAt I' L q)
    (hI : I = I' := by funext _; rfl) :
    fderiv ℝ I q v = L v := by
  rw [hI, hL.fderiv]

private lemma hasFDerivAt_coord3z (q : ℝ × ℝ × ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ p.1) coord3z q :=
  coord3z.hasFDerivAt

private lemma hasFDerivAt_coord3w (q : ℝ × ℝ × ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ p.2.1) coord3w q :=
  coord3w.hasFDerivAt

private lemma hasFDerivAt_coord3f (q : ℝ × ℝ × ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ p.2.2) coord3f q :=
  coord3f.hasFDerivAt

private lemma inv_wDivZ_fMulZ {q : ℝ × ℝ × ℝ} (hz : q.1 ≠ 0) :
    fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ p.2.1 / p.1) q (q.1, q.2.1, -q.2.2) = 0 ∧
    fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ p.2.2 * p.1) q (q.1, q.2.1, -q.2.2) = 0 := by
  rcases q with ⟨z, w, f⟩
  dsimp only at hz
  refine ⟨?_, ?_⟩
  · have hinv : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ p.1⁻¹) (-(z ^ 2)⁻¹ • coord3z) (z, w, f) := by
      simpa only [Function.comp_def] using
        (hasDerivAt_inv hz).comp_hasFDerivAt (z, w, f) (hasFDerivAt_coord3z (z, w, f))
    have h := (hasFDerivAt_coord3w (z, w, f)).mul hinv
    have hfun : (fun p : ℝ × ℝ × ℝ ↦ p.2.1 / p.1) =
        (fun p : ℝ × ℝ × ℝ ↦ p.2.1) * (fun p : ℝ × ℝ × ℝ ↦ p.1⁻¹) := by
      funext p; exact div_eq_mul_inv _ _
    rw [fderiv3_apply_eq h hfun]
    simp [coord3z, coord3w]
    field_simp [hz]
    ring
  · have h := (hasFDerivAt_coord3f (z, w, f)).mul (hasFDerivAt_coord3z (z, w, f))
    rw [fderiv3_apply_eq h]
    simp [coord3z, coord3f]
    ring

private lemma inv_z_f_V2 (q : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ p.1) q (0, 1, 0) = 0 ∧
    fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ p.2.2) q (0, 1, 0) = 0 := by
  rcases q with ⟨z, w, f⟩
  exact ⟨by rw [fderiv3_apply_eq (hasFDerivAt_coord3z (z, w, f))]; simp [coord3z],
    by rw [fderiv3_apply_eq (hasFDerivAt_coord3f (z, w, f))]; simp [coord3f]⟩

private lemma inv_w_fZSq (q : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ p.2.1) q (-q.1 / 2, 0, q.2.2) = 0 ∧
    fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ p.2.2 * p.1 ^ 2) q (-q.1 / 2, 0, q.2.2) = 0 := by
  rcases q with ⟨z, w, f⟩
  refine ⟨by rw [fderiv3_apply_eq (hasFDerivAt_coord3w (z, w, f))]; simp [coord3w], ?_⟩
  have h := (hasFDerivAt_coord3f (z, w, f)).mul ((hasFDerivAt_coord3z (z, w, f)).pow 2)
  rw [fderiv3_apply_eq h]
  simp [coord3z, coord3f]
  ring

private lemma inv_wSubZ_f (q : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ p.2.1 - p.1) q (1, 1, 0) = 0 ∧
    fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ p.2.2) q (1, 1, 0) = 0 := by
  rcases q with ⟨z, w, f⟩
  refine ⟨?_, by rw [fderiv3_apply_eq (hasFDerivAt_coord3f (z, w, f))]; simp [coord3f]⟩
  have h := (hasFDerivAt_coord3w (z, w, f)).sub (hasFDerivAt_coord3z (z, w, f))
  rw [fderiv3_apply_eq h]
  simp [coord3z, coord3w]

private lemma inv_wSubLogZ_zMulF {q : ℝ × ℝ × ℝ} (hz : 0 < q.1) :
    fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ p.2.1 - Real.log p.1) q (q.1, 1, -q.2.2) = 0 ∧
    fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ p.1 * p.2.2) q (q.1, 1, -q.2.2) = 0 := by
  rcases q with ⟨z, w, f⟩
  dsimp only at hz
  refine ⟨?_, ?_⟩
  · have h := (hasFDerivAt_coord3w (z, w, f)).sub ((hasFDerivAt_coord3z (z, w, f)).log hz.ne')
    rw [fderiv3_apply_eq h]
    simp [coord3z, coord3w]
    field_simp [hz.ne']
    ring
  · have h := (hasFDerivAt_coord3z (z, w, f)).mul (hasFDerivAt_coord3f (z, w, f))
    rw [fderiv3_apply_eq h]
    simp [coord3z, coord3f]
    ring

private lemma contDiffAt_uncurry2_eq {f : ℝ → ℝ → ℝ} {h : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (heq : ∀ z w, f z w = h (z, w)) (hh : ContDiffAt ℝ 2 h q) :
    ContDiffAt ℝ 2 (uncurry2 f) q := by
  have hfun : uncurry2 f = h := by
    funext ⟨z, w⟩; rw [uncurry2_apply, heq]
  rwa [hfun]

private lemma partialZ_eq_of_hasDerivAt {h : ℝ → ℝ → ℝ} {k : ℝ → ℝ} {z w v : ℝ}
    (hd : HasDerivAt k v z) (heq : (fun z' ↦ h z' w) = k := by funext _; rfl) :
    partialZ h z w = v := by
  rw [partialZ_def, heq, hd.deriv]

private lemma partialW_eq_of_hasDerivAt {h : ℝ → ℝ → ℝ} {k : ℝ → ℝ} {z w v : ℝ}
    (hd : HasDerivAt k v w) (heq : (fun w' ↦ h z w') = k := by funext _; rfl) :
    partialW h z w = v := by
  rw [partialW_def, heq, hd.deriv]

private lemma partialZZ_eq_of_hasDerivAt_ev {h : ℝ → ℝ → ℝ} {k : ℝ → ℝ} {z w v : ℝ}
    (hev : (fun z' ↦ partialZ h z' w) =ᶠ[nhds z] k) (hk : HasDerivAt k v z) :
    partialZZ h z w = v := by
  rw [partialZZ_def, (hk.congr_of_eventuallyEq hev).deriv]

private lemma partialZW_eq_of_hasDerivAt {h : ℝ → ℝ → ℝ} {k : ℝ → ℝ} {z w v : ℝ}
    (hzw : ∀ w', partialZ h z w' = k w') (hk : HasDerivAt k v w) :
    partialZW h z w = v := by
  rw [partialZW_def]
  have hfun : (fun w' ↦ partialZ h z w') = k := funext hzw
  rw [hfun, hk.deriv]

private lemma partialZW_eq_zero_of_const {h : ℝ → ℝ → ℝ} {z w c : ℝ}
    (hzw : ∀ w', partialZ h z w' = c) :
    partialZW h z w = 0 :=
  partialZW_eq_of_hasDerivAt hzw (hasDerivAt_const w c)

/-! #### Shared 2D `ContDiffAt` and Partial-Derivative Lemmas -/

private lemma cd2_const1 (z w : ℝ) :
    ContDiffAt ℝ 2 (uncurry2 fun _ _ ↦ (1 : ℝ)) (z, w) :=
  contDiffAt_uncurry2_eq (fun _ _ ↦ rfl) contDiffAt_const

private lemma cd2_coordZ (z w : ℝ) :
    ContDiffAt ℝ 2 (uncurry2 fun z' _ ↦ z') (z, w) :=
  contDiffAt_uncurry2_eq (fun _ _ ↦ rfl) contDiffAt_fst

private lemma cd2_coordW (z w : ℝ) :
    ContDiffAt ℝ 2 (uncurry2 fun _ w' ↦ w') (z, w) :=
  contDiffAt_uncurry2_eq (fun _ _ ↦ rfl) contDiffAt_snd

private lemma cd2_invZ {z w : ℝ} (hz : z ≠ 0) :
    ContDiffAt ℝ 2 (uncurry2 fun z' _ ↦ z'⁻¹) (z, w) :=
  contDiffAt_uncurry2_eq (fun _ _ ↦ rfl) (contDiffAt_fst.inv hz)

private lemma cd2_invZSq {z w : ℝ} (hz : z ≠ 0) :
    ContDiffAt ℝ 2 (uncurry2 fun z' _ ↦ (z' ^ 2)⁻¹) (z, w) :=
  contDiffAt_uncurry2_eq (fun _ _ ↦ rfl) ((contDiffAt_fst.pow 2).inv (pow_ne_zero 2 hz))

private lemma cd2_zAddW (z w : ℝ) :
    ContDiffAt ℝ 2 (uncurry2 fun z' w' ↦ z' + w') (z, w) :=
  contDiffAt_uncurry2_eq (fun _ _ ↦ rfl) (contDiffAt_fst.add contDiffAt_snd)

private lemma cd2_wSubZ (z w : ℝ) :
    ContDiffAt ℝ 2 (uncurry2 fun z' w' ↦ w' - z') (z, w) :=
  contDiffAt_uncurry2_eq (fun _ _ ↦ rfl) (contDiffAt_snd.sub contDiffAt_fst)

private lemma cd2_wDivZ {z w : ℝ} (hz : z ≠ 0) :
    ContDiffAt ℝ 2 (uncurry2 fun z' w' ↦ w' / z') (z, w) :=
  contDiffAt_uncurry2_eq (fun _ _ ↦ rfl) (contDiffAt_snd.div contDiffAt_fst hz)

private lemma cd2_wSubLogZ {z w : ℝ} (hz : 0 < z) :
    ContDiffAt ℝ 2 (uncurry2 fun z' w' ↦ w' - Real.log z') (z, w) :=
  contDiffAt_uncurry2_eq (fun _ _ ↦ rfl) (contDiffAt_snd.sub (contDiffAt_fst.log hz.ne'))

private lemma partials2_const1 (z w : ℝ) :
    partialZ (fun _ _ ↦ (1 : ℝ)) z w = 0 ∧
    partialW (fun _ _ ↦ (1 : ℝ)) z w = 0 ∧
    partialZZ (fun _ _ ↦ (1 : ℝ)) z w = 0 ∧
    partialZW (fun _ _ ↦ (1 : ℝ)) z w = 0 := by
  have hz : ∀ z' w', partialZ (fun _ _ ↦ (1 : ℝ)) z' w' = 0 := fun z' _ ↦
    partialZ_eq_of_hasDerivAt (hasDerivAt_const z' 1)
  exact ⟨hz z w, partialW_eq_of_hasDerivAt (hasDerivAt_const w 1),
    partialZZ_eq_of_hasDerivAt_ev (Filter.Eventually.of_forall (fun z' ↦ hz z' w))
      (hasDerivAt_const z 0),
    partialZW_eq_zero_of_const (hz z)⟩

private lemma partials2_coordZ (z w : ℝ) :
    partialZ (fun z' _ ↦ z') z w = 1 ∧
    partialW (fun z' _ ↦ z') z w = 0 ∧
    partialZZ (fun z' _ ↦ z') z w = 0 ∧
    partialZW (fun z' _ ↦ z') z w = 0 := by
  have hz : ∀ z' w', partialZ (fun z'' _ ↦ z'') z' w' = 1 := fun z' _ ↦
    partialZ_eq_of_hasDerivAt (hasDerivAt_id' z')
  exact ⟨hz z w, partialW_eq_of_hasDerivAt (hasDerivAt_const w z),
    partialZZ_eq_of_hasDerivAt_ev (Filter.Eventually.of_forall (fun z' ↦ hz z' w))
      (hasDerivAt_const z 1),
    partialZW_eq_zero_of_const (hz z)⟩

private lemma partials2_coordW (z w : ℝ) :
    partialZ (fun _ w' ↦ w') z w = 0 ∧
    partialW (fun _ w' ↦ w') z w = 1 ∧
    partialZZ (fun _ w' ↦ w') z w = 0 ∧
    partialZW (fun _ w' ↦ w') z w = 0 := by
  have hz : ∀ z' w', partialZ (fun _ w'' ↦ w'') z' w' = 0 := fun z' w' ↦
    partialZ_eq_of_hasDerivAt (hasDerivAt_const z' w')
  exact ⟨hz z w, partialW_eq_of_hasDerivAt (hasDerivAt_id' w),
    partialZZ_eq_of_hasDerivAt_ev (Filter.Eventually.of_forall (fun z' ↦ hz z' w))
      (hasDerivAt_const z 0),
    partialZW_eq_zero_of_const (hz z)⟩

private lemma partials2_invZ {z w : ℝ} (hz : z ≠ 0) :
    partialZ (fun z' _ ↦ z'⁻¹) z w = -(z ^ 2)⁻¹ ∧
    partialW (fun z' _ ↦ z'⁻¹) z w = 0 ∧
    partialZZ (fun z' _ ↦ z'⁻¹) z w = 2 * (z ^ 3)⁻¹ ∧
    partialZW (fun z' _ ↦ z'⁻¹) z w = 0 := by
  have hz' : ∀ z' w', z' ≠ 0 → partialZ (fun z'' _ ↦ z''⁻¹) z' w' = -(z' ^ 2)⁻¹ :=
    fun z' _ hz' ↦ by
      simpa only [neg_div, one_div] using partialZ_eq_of_hasDerivAt ((hasDerivAt_id' z').inv hz')
  refine ⟨hz' z w hz, partialW_eq_of_hasDerivAt (hasDerivAt_const w z⁻¹), ?_,
    partialZW_eq_zero_of_const (fun w' ↦ hz' z w' hz)⟩
  have hev : (fun z' ↦ partialZ (fun z'' _ ↦ z''⁻¹) z' w) =ᶠ[nhds z] fun z' ↦ -(z' ^ 2)⁻¹ := by
    filter_upwards [isOpen_ne.mem_nhds hz] with z' hne
    exact hz' z' w hne
  have hd : HasDerivAt (fun z' : ℝ ↦ -(z' ^ 2)⁻¹) (2 * (z ^ 3)⁻¹) z := by
    have h1 := ((hasDerivAt_pow 2 z).inv (pow_ne_zero 2 hz)).neg
    convert h1 using 1
    field_simp [hz]
    ring
  exact partialZZ_eq_of_hasDerivAt_ev hev hd

private lemma partials2_invZSq {z w : ℝ} (hz : z ≠ 0) :
    partialZ (fun z' _ ↦ (z' ^ 2)⁻¹) z w = -2 * (z ^ 3)⁻¹ ∧
    partialW (fun z' _ ↦ (z' ^ 2)⁻¹) z w = 0 ∧
    partialZZ (fun z' _ ↦ (z' ^ 2)⁻¹) z w = 6 * (z ^ 4)⁻¹ ∧
    partialZW (fun z' _ ↦ (z' ^ 2)⁻¹) z w = 0 := by
  have hz' : ∀ z' w', z' ≠ 0 → partialZ (fun z'' _ ↦ (z'' ^ 2)⁻¹) z' w' = -2 * (z' ^ 3)⁻¹ :=
    fun z' _ hz' ↦ by
      have h1 : HasDerivAt (fun z'' : ℝ ↦ (z'' ^ 2)⁻¹) (-2 * (z' ^ 3)⁻¹) z' := by
        convert (hasDerivAt_pow 2 z').inv (pow_ne_zero 2 hz') using 1
        field_simp [hz']
        ring
      exact partialZ_eq_of_hasDerivAt h1
  refine ⟨hz' z w hz, partialW_eq_of_hasDerivAt (hasDerivAt_const w (z ^ 2)⁻¹), ?_,
    partialZW_eq_zero_of_const (fun w' ↦ hz' z w' hz)⟩
  have hev : (fun z' ↦ partialZ (fun z'' _ ↦ (z'' ^ 2)⁻¹) z' w) =ᶠ[nhds z]
      fun z' ↦ -2 * (z' ^ 3)⁻¹ := by
    filter_upwards [isOpen_ne.mem_nhds hz] with z' hne
    exact hz' z' w hne
  have hd : HasDerivAt (fun z' : ℝ ↦ -2 * (z' ^ 3)⁻¹) (6 * (z ^ 4)⁻¹) z := by
    have h1 := ((hasDerivAt_pow 3 z).inv (pow_ne_zero 3 hz)).const_mul (-2)
    convert h1 using 1
    field_simp [hz]
    ring
  exact partialZZ_eq_of_hasDerivAt_ev hev hd

private lemma partials2_zAddW (z w : ℝ) :
    partialZ (fun z' w' ↦ z' + w') z w = 1 ∧
    partialW (fun z' w' ↦ z' + w') z w = 1 ∧
    partialZZ (fun z' w' ↦ z' + w') z w = 0 ∧
    partialZW (fun z' w' ↦ z' + w') z w = 0 := by
  have hz : ∀ z' w', partialZ (fun z'' w'' ↦ z'' + w'') z' w' = 1 := fun z' w' ↦ by
    simpa only [add_zero] using
      partialZ_eq_of_hasDerivAt ((hasDerivAt_id' z').add (hasDerivAt_const z' w'))
  refine ⟨hz z w, ?_,
    partialZZ_eq_of_hasDerivAt_ev (Filter.Eventually.of_forall (fun z' ↦ hz z' w))
      (hasDerivAt_const z 1),
    partialZW_eq_zero_of_const (hz z)⟩
  simpa only [zero_add] using
    partialW_eq_of_hasDerivAt ((hasDerivAt_const w z).add (hasDerivAt_id' w))

private lemma partials2_wSubZ (z w : ℝ) :
    partialZ (fun z' w' ↦ w' - z') z w = -1 ∧
    partialW (fun z' w' ↦ w' - z') z w = 1 ∧
    partialZZ (fun z' w' ↦ w' - z') z w = 0 ∧
    partialZW (fun z' w' ↦ w' - z') z w = 0 := by
  have hz : ∀ z' w', partialZ (fun z'' w'' ↦ w'' - z'') z' w' = -1 := fun z' w' ↦ by
    simpa only [zero_sub] using
      partialZ_eq_of_hasDerivAt ((hasDerivAt_const z' w').sub (hasDerivAt_id' z'))
  refine ⟨hz z w, ?_,
    partialZZ_eq_of_hasDerivAt_ev (Filter.Eventually.of_forall (fun z' ↦ hz z' w))
      (hasDerivAt_const z (-1)),
    partialZW_eq_zero_of_const (hz z)⟩
  simpa only [sub_zero] using
    partialW_eq_of_hasDerivAt ((hasDerivAt_id' w).sub (hasDerivAt_const w z))

private lemma partials2_wDivZ {z w : ℝ} (hz : z ≠ 0) :
    partialZ (fun z' w' ↦ w' / z') z w = -w * (z ^ 2)⁻¹ ∧
    partialW (fun z' w' ↦ w' / z') z w = z⁻¹ ∧
    partialZZ (fun z' w' ↦ w' / z') z w = 2 * w * (z ^ 3)⁻¹ ∧
    partialZW (fun z' w' ↦ w' / z') z w = -(z ^ 2)⁻¹ := by
  have hz' : ∀ z' w', z' ≠ 0 → partialZ (fun z'' w'' ↦ w'' / z'') z' w' = -w' * (z' ^ 2)⁻¹ :=
    fun z' w' hz' ↦ by
      have h1 : HasDerivAt (fun z'' : ℝ ↦ w' / z'') (-w' * (z' ^ 2)⁻¹) z' := by
        convert (hasDerivAt_const z' w').div (hasDerivAt_id' z') hz' using 1
        field_simp [hz']
        ring
      exact partialZ_eq_of_hasDerivAt h1
  refine ⟨hz' z w hz, ?_, ?_, ?_⟩
  · simpa only [one_div] using partialW_eq_of_hasDerivAt ((hasDerivAt_id' w).div_const z)
  · have hev : (fun z' ↦ partialZ (fun z'' w'' ↦ w'' / z'') z' w) =ᶠ[nhds z]
        fun z' ↦ -w * (z' ^ 2)⁻¹ := by
      filter_upwards [isOpen_ne.mem_nhds hz] with z' hne
      exact hz' z' w hne
    have hd : HasDerivAt (fun z' : ℝ ↦ -w * (z' ^ 2)⁻¹) (2 * w * (z ^ 3)⁻¹) z := by
      have h1 := ((hasDerivAt_pow 2 z).inv (pow_ne_zero 2 hz)).const_mul (-w)
      convert h1 using 1
      field_simp [hz]
      ring
    exact partialZZ_eq_of_hasDerivAt_ev hev hd
  · have h1 : HasDerivAt (fun w' : ℝ ↦ -w' * (z ^ 2)⁻¹) (-(z ^ 2)⁻¹) w := by
      simpa only [Pi.neg_apply, neg_one_mul] using ((hasDerivAt_id' w).neg).mul_const (z ^ 2)⁻¹
    exact partialZW_eq_of_hasDerivAt (fun w' ↦ hz' z w' hz) h1

private lemma partials2_wSubLogZ {z w : ℝ} (hz : 0 < z) :
    partialZ (fun z' w' ↦ w' - Real.log z') z w = -z⁻¹ ∧
    partialW (fun z' w' ↦ w' - Real.log z') z w = 1 ∧
    partialZZ (fun z' w' ↦ w' - Real.log z') z w = (z ^ 2)⁻¹ ∧
    partialZW (fun z' w' ↦ w' - Real.log z') z w = 0 := by
  have hz' : ∀ z' w', 0 < z' → partialZ (fun z'' w'' ↦ w'' - Real.log z'') z' w' = -z'⁻¹ :=
    fun z' w' hz' ↦ by
      simpa only [zero_sub] using
        partialZ_eq_of_hasDerivAt ((hasDerivAt_const z' w').sub (Real.hasDerivAt_log hz'.ne'))
  refine ⟨hz' z w hz, ?_, ?_, partialZW_eq_zero_of_const (fun w' ↦ hz' z w' hz)⟩
  · simpa only [sub_zero] using
      partialW_eq_of_hasDerivAt ((hasDerivAt_id' w).sub (hasDerivAt_const w (Real.log z)))
  · have hev : (fun z' ↦ partialZ (fun z'' w'' ↦ w'' - Real.log z'') z' w) =ᶠ[nhds z]
        fun z' ↦ -z'⁻¹ := by
      filter_upwards [isOpen_Ioi.mem_nhds hz] with z' hpos
      exact hz' z' w hpos
    have hd : HasDerivAt (fun z' : ℝ ↦ -z'⁻¹) ((z ^ 2)⁻¹) z := by
      have h1 := ((hasDerivAt_id' z).inv hz.ne').neg
      convert h1 using 1
      field_simp [hz.ne']
    exact partialZZ_eq_of_hasDerivAt_ev hev hd

private lemma lift_ode_solution {pdeOp : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ}
    {odeOp : (ℝ → ℝ) → ℝ → ℝ} {I : Set ℝ} {g : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {β s : ℝ → ℝ → ℝ} {pref : ℝ → ℝ → ℝ}
    (hD : IsOpen D)
    (hβ : ∀ q ∈ D, ContDiffAt ℝ 2 (uncurry2 β) q)
    (hs : ∀ q ∈ D, ContDiffAt ℝ 2 (uncurry2 s) q)
    (hred : ∀ z w, (z, w) ∈ D → ContDiffAt ℝ 2 g (s z w) →
      pdeOp (fun z' w' ↦ β z' w' * g (s z' w')) z w = pref z w * odeOp g (s z w))
    (hg : IsReducedODESolution odeOp I g) :
    IsReducedPDESolution pdeOp { q : ℝ × ℝ | q ∈ D ∧ s q.1 q.2 ∈ I }
      (fun z w ↦ β z w * g (s z w)) := by
  rw [isReducedODESolution_iff] at hg
  rcases hg with ⟨hIopen, hgcd, hgode⟩
  rw [isReducedPDESolution_iff]
  have hs_eq : ∀ q : ℝ × ℝ, uncurry2 s q = s q.1 q.2 := fun ⟨_, _⟩ ↦ by simp
  refine ⟨?_, ?_, ?_⟩
  · rw [isOpen_iff_mem_nhds]
    intro q ⟨hqD, hqI⟩
    have hcont : ContinuousAt (fun p : ℝ × ℝ ↦ s p.1 p.2) q := by
      have h1 := (hs q hqD).continuousAt
      have heq : uncurry2 s = fun p : ℝ × ℝ ↦ s p.1 p.2 := by funext p; exact hs_eq p
      rwa [heq] at h1
    exact Filter.inter_mem (hD.mem_nhds hqD) (hcont.preimage_mem_nhds (hIopen.mem_nhds hqI))
  · intro q ⟨hqD, hqI⟩
    have hqI' : uncurry2 s q ∈ I := by rwa [hs_eq]
    have hcomp : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ g (uncurry2 s p)) q :=
      (hgcd _ hqI').comp q (hs q hqD)
    have hfun : uncurry2 (fun z w ↦ β z w * g (s z w)) =
        fun p ↦ uncurry2 β p * g (uncurry2 s p) := by
      funext ⟨z, w⟩; simp
    rw [hfun]
    exact (hβ q hqD).mul hcomp
  · intro ⟨z, w⟩ ⟨hqD, hqI⟩
    rw [hred z w hqD (hgcd _ hqI), hgode _ hqI, mul_zero]

private lemma partials_mul_comp1 {β s : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {z w : ℝ}
    (hβ : ContDiffAt ℝ 2 (uncurry2 β) (z, w))
    (hs : ContDiffAt ℝ 2 (uncurry2 s) (z, w))
    (hg : ContDiffAt ℝ 2 g (s z w)) :
    partialZ (fun z' w' ↦ β z' w' * g (s z' w')) z w =
      partialZ β z w * g (s z w) + β z w * (deriv g (s z w) * partialZ s z w) ∧
    partialW (fun z' w' ↦ β z' w' * g (s z' w')) z w =
      partialW β z w * g (s z w) + β z w * (deriv g (s z w) * partialW s z w) ∧
    partialZZ (fun z' w' ↦ β z' w' * g (s z' w')) z w =
      partialZZ β z w * g (s z w) +
      2 * partialZ β z w * (deriv g (s z w) * partialZ s z w) +
      β z w * (deriv (deriv g) (s z w) * (partialZ s z w) ^ 2 +
        deriv g (s z w) * partialZZ s z w) ∧
    partialZW (fun z' w' ↦ β z' w' * g (s z' w')) z w =
      partialZW β z w * g (s z w) +
      partialZ β z w * (deriv g (s z w) * partialW s z w) +
      partialW β z w * (deriv g (s z w) * partialZ s z w) +
      β z w * (deriv (deriv g) (s z w) * partialW s z w * partialZ s z w +
        deriv g (s z w) * partialZW s z w) :=
  ⟨partialZ_mul_comp1 (hβ.differentiableAt (by norm_num)) (hs.differentiableAt (by norm_num))
      (hg.differentiableAt (by norm_num)),
   partialW_mul_comp1 (hβ.differentiableAt (by norm_num)) (hs.differentiableAt (by norm_num))
      (hg.differentiableAt (by norm_num)),
   partialZZ_mul_comp1 hβ hs hg, partialZW_mul_comp1 hβ hs hg⟩

private lemma lift_ode_solution_const1 {pdeOp : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ}
    {odeOp : (ℝ → ℝ) → ℝ → ℝ} {I : Set ℝ} {g : ℝ → ℝ}
    {s : ℝ → ℝ → ℝ} {pref : ℝ → ℝ → ℝ}
    (hs : ∀ q : ℝ × ℝ, ContDiffAt ℝ 2 (uncurry2 s) q)
    (hred : ∀ z w, ContDiffAt ℝ 2 g (s z w) →
      pdeOp (fun z' w' ↦ g (s z' w')) z w = pref z w * odeOp g (s z w))
    (hg : IsReducedODESolution odeOp I g) :
    IsReducedPDESolution pdeOp { q : ℝ × ℝ | s q.1 q.2 ∈ I } (fun z w ↦ g (s z w)) := by
  have hfun : (fun z w ↦ g (s z w)) = fun z w ↦ (1 : ℝ) * g (s z w) := by
    funext z w; rw [one_mul]
  rw [hfun]
  have hsol := lift_ode_solution (pdeOp := pdeOp) (odeOp := odeOp)
    (D := Set.univ) (β := fun _ _ ↦ (1 : ℝ)) (s := s) (pref := pref)
    isOpen_univ (fun ⟨z, w⟩ _ ↦ cd2_const1 z w) (fun q _ ↦ hs q)
    (fun z w _ hgc ↦ by rw [← hfun]; exact hred z w hgc) hg
  simpa only [Set.mem_univ, true_and] using hsol

private lemma lift_ode_solution_div {pdeOp : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ}
    {odeOp : (ℝ → ℝ) → ℝ → ℝ} {I : Set ℝ} {g : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {d : ℝ → ℝ} {s : ℝ → ℝ → ℝ} {pref : ℝ → ℝ → ℝ}
    (hD : IsOpen D)
    (hinv : ∀ q ∈ D, ContDiffAt ℝ 2 (uncurry2 fun z _ ↦ (d z)⁻¹) q)
    (hs : ∀ q ∈ D, ContDiffAt ℝ 2 (uncurry2 s) q)
    (hred : ∀ z w, (z, w) ∈ D → ContDiffAt ℝ 2 g (s z w) →
      pdeOp (fun z' w' ↦ g (s z' w') / d z') z w = pref z w * odeOp g (s z w))
    (hg : IsReducedODESolution odeOp I g) :
    IsReducedPDESolution pdeOp { q : ℝ × ℝ | q ∈ D ∧ s q.1 q.2 ∈ I }
      (fun z w ↦ g (s z w) / d z) := by
  have hfun : (fun z w ↦ g (s z w) / d z) = fun z w ↦ (d z)⁻¹ * g (s z w) := by
    funext z w; rw [div_eq_inv_mul]
  rw [hfun]
  exact lift_ode_solution (pdeOp := pdeOp) (odeOp := odeOp) (D := D)
    (β := fun z _ ↦ (d z)⁻¹) (s := s) (pref := pref) hD hinv hs
    (fun z w hq hgc ↦ by rw [← hfun]; exact hred z w hq hgc) hg

/-! ### Row 5: Reductions of `reducedPDE5` (`A^1_5`, `A^2_5`, `A^3_5`) -/

/-- The invariants `{w / z, f z}` are annihilated by `V₁ = z ∂_z + w ∂_w - f ∂_f` on `z ≠ 0`. -/
theorem table4_A1_5_invariants {q : ℝ × ℝ × ℝ} (hz : q.1 ≠ 0) :
    fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ p.2.1 / p.1) q (q.1, q.2.1, -q.2.2) = 0 ∧
    fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ p.2.2 * p.1) q (q.1, q.2.1, -q.2.2) = 0 :=
  inv_wDivZ_fMulZ hz

/-- Factored PDE-to-ODE reduction for `A^1_5` on `z ≠ 0`:
`reducedPDE5 (fun z w ↦ g (w / z) / z) z w = -(z ^ 4)⁻¹ * ode_A1_5 g (w / z)`. -/
theorem table4_A1_5_reduction {g : ℝ → ℝ} {z w : ℝ} (hz : z ≠ 0)
    (hg : ContDiffAt ℝ 2 g (w / z)) :
    reducedPDE5 (fun z' w' ↦ g (w' / z') / z') z w = -(z ^ 4)⁻¹ * ode_A1_5 g (w / z) := by
  have hfun : (fun z' w' ↦ g (w' / z') / z') = fun z' w' ↦ z'⁻¹ * g (w' / z') := by
    funext z' w'; rw [div_eq_inv_mul]
  rcases partials_mul_comp1 (cd2_invZ (w := w) hz) (cd2_wDivZ (w := w) hz) hg with
    ⟨hz', hw', hzz', hzw'⟩
  rcases partials2_invZ (w := w) hz with ⟨hβz, hβw, hβzz, hβzw⟩
  rcases partials2_wDivZ (w := w) hz with ⟨hsz, hsw, hszz, hszw⟩
  rw [hfun, reducedPDE5_def, ode_A1_5_def, hz', hw', hzz', hzw',
    hβz, hβw, hβzz, hβzw, hsz, hsw, hszz, hszw]
  field_simp [hz]
  ring

/-- Lifting theorem for `A^1_5`: any `C²` solution of `ode_A1_5` lifts to a `C²` solution of
`reducedPDE5` via `f(z, w) = g(w / z) / z`. -/
theorem table4_A1_5_solution {I : Set ℝ} {g : ℝ → ℝ}
    (hg : IsReducedODESolution ode_A1_5 I g) :
    IsReducedPDESolution reducedPDE5 { q : ℝ × ℝ | q.1 ≠ 0 ∧ q.2 / q.1 ∈ I }
      (fun z w ↦ g (w / z) / z) :=
  lift_ode_solution_div (pdeOp := reducedPDE5) (odeOp := ode_A1_5)
    (D := { q : ℝ × ℝ | q.1 ≠ 0 }) (d := id) (s := fun z w ↦ w / z)
    (pref := fun z _ ↦ -(z ^ 4)⁻¹) (isOpen_ne.preimage continuous_fst)
    (fun ⟨_, _⟩ hq ↦ cd2_invZ hq) (fun ⟨_, _⟩ hq ↦ cd2_wDivZ hq)
    (fun _ _ hq hgc ↦ table4_A1_5_reduction hq hgc) hg

/-- The invariants `{z, f}` are annihilated by `V₂ = ∂_w`. -/
theorem table4_A2_5_invariants (q : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ p.1) q (0, 1, 0) = 0 ∧
    fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ p.2.2) q (0, 1, 0) = 0 :=
  inv_z_f_V2 q

/-- Factored PDE-to-ODE reduction for `A^2_5`:
`reducedPDE5 (fun z _ ↦ g z) z w = ode_A2_5 g z`. -/
theorem table4_A2_5_reduction {g : ℝ → ℝ} {z w : ℝ} (hg : ContDiffAt ℝ 2 g z) :
    reducedPDE5 (fun z' _ ↦ g z') z w = ode_A2_5 g z := by
  have hfun : (fun z' (_ : ℝ) ↦ g z') = fun z' _ ↦ (1 : ℝ) * g z' := by
    funext z' _; rw [one_mul]
  rcases partials_mul_comp1 (cd2_const1 z w) (cd2_coordZ z w) hg with ⟨hz', hw', hzz', hzw'⟩
  rcases partials2_const1 z w with ⟨hβz, hβw, hβzz, hβzw⟩
  rcases partials2_coordZ z w with ⟨hsz, hsw, hszz, hszw⟩
  rw [hfun, reducedPDE5_def, ode_A2_5_def, hz', hw', hzz', hzw',
    hβz, hβw, hβzz, hβzw, hsz, hsw, hszz, hszw]
  ring

/-- Lifting theorem for `A^2_5`: any `C²` solution of `ode_A2_5` lifts to a `C²` solution of
`reducedPDE5` via `f(z, w) = g(z)`. -/
theorem table4_A2_5_solution {I : Set ℝ} {g : ℝ → ℝ}
    (hg : IsReducedODESolution ode_A2_5 I g) :
    IsReducedPDESolution reducedPDE5 { q : ℝ × ℝ | q.1 ∈ I } (fun z _ ↦ g z) :=
  lift_ode_solution_const1 (pdeOp := reducedPDE5) (odeOp := ode_A2_5)
    (s := fun z _ ↦ z) (pref := fun _ _ ↦ 1) (fun ⟨z, w⟩ ↦ cd2_coordZ z w)
    (fun _ _ hgc ↦ by rw [one_mul]; exact table4_A2_5_reduction hgc) hg

/-- The invariants `{z + w, f}` are annihilated by `V₂ - V₃ = -∂_z + ∂_w`. -/
theorem table4_A3_5_invariants (q : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ p.1 + p.2.1) q (-1, 1, 0) = 0 ∧
    fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ p.2.2) q (-1, 1, 0) = 0 := by
  rcases q with ⟨z, w, f⟩
  refine ⟨?_, by rw [fderiv3_apply_eq (hasFDerivAt_coord3f (z, w, f))]; simp [coord3f]⟩
  have h := (hasFDerivAt_coord3z (z, w, f)).add (hasFDerivAt_coord3w (z, w, f))
  rw [fderiv3_apply_eq h]
  simp [coord3z, coord3w]

/-- Factored PDE-to-ODE reduction for the repaired `A^3_5` ODE:
`reducedPDE5 (fun z w ↦ g (z + w)) z w = ode_A3_5 g (z + w)`. -/
theorem table4_A3_5_reduction {g : ℝ → ℝ} {z w : ℝ} (hg : ContDiffAt ℝ 2 g (z + w)) :
    reducedPDE5 (fun z' w' ↦ g (z' + w')) z w = ode_A3_5 g (z + w) := by
  have hfun : (fun z' w' ↦ g (z' + w')) = fun z' w' ↦ (1 : ℝ) * g (z' + w') := by
    funext z' w'; rw [one_mul]
  rcases partials_mul_comp1 (cd2_const1 z w) (cd2_zAddW z w) hg with ⟨hz', hw', hzz', hzw'⟩
  rcases partials2_const1 z w with ⟨hβz, hβw, hβzz, hβzw⟩
  rcases partials2_zAddW z w with ⟨hsz, hsw, hszz, hszw⟩
  rw [hfun, reducedPDE5_def, ode_A3_5_def, hz', hw', hzz', hzw',
    hβz, hβw, hβzz, hβzw, hsz, hsw, hszz, hszw]
  ring

/-- Lifting theorem for `A^3_5`: any `C²` solution of the repaired `ode_A3_5` lifts to a `C²`
solution of `reducedPDE5` via `f(z, w) = g(z + w)`. -/
theorem table4_A3_5_solution {I : Set ℝ} {g : ℝ → ℝ}
    (hg : IsReducedODESolution ode_A3_5 I g) :
    IsReducedPDESolution reducedPDE5 { q : ℝ × ℝ | q.1 + q.2 ∈ I } (fun z w ↦ g (z + w)) :=
  lift_ode_solution_const1 (pdeOp := reducedPDE5) (odeOp := ode_A3_5)
    (s := fun z w ↦ z + w) (pref := fun _ _ ↦ 1) (fun ⟨z, w⟩ ↦ cd2_zAddW z w)
    (fun _ _ hgc ↦ by rw [one_mul]; exact table4_A3_5_reduction hgc) hg

/-! ### Row 6: Reductions of `reducedPDE6` (`A^1_6`, `A^2_6`, `A^3_6`) -/

/-- The invariants `{w, f z²}` are annihilated by `V₃ = -(z / 2) ∂_z + f ∂_f`. -/
theorem table4_A1_6_invariants (q : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ p.2.1) q (-q.1 / 2, 0, q.2.2) = 0 ∧
    fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ p.2.2 * p.1 ^ 2) q (-q.1 / 2, 0, q.2.2) = 0 :=
  inv_w_fZSq q

/-- Factored PDE-to-ODE reduction for `A^1_6` on `z ≠ 0`:
`reducedPDE6 (fun z w ↦ g w / z ^ 2) z w = (z ^ 6)⁻¹ * (g w ^ 2 * ode_A1_6 g w)`. -/
theorem table4_A1_6_reduction {g : ℝ → ℝ} {z w : ℝ} (hz : z ≠ 0)
    (hg : ContDiffAt ℝ 2 g w) :
    reducedPDE6 (fun z' w' ↦ g w' / z' ^ 2) z w = (z ^ 6)⁻¹ * (g w ^ 2 * ode_A1_6 g w) := by
  have hfun : (fun z' w' ↦ g w' / z' ^ 2) = fun z' w' ↦ (z' ^ 2)⁻¹ * g w' := by
    funext z' w'; rw [div_eq_inv_mul]
  rcases partials_mul_comp1 (cd2_invZSq (w := w) hz) (cd2_coordW z w) hg with ⟨hz', hw', hzz', _⟩
  rcases partials2_invZSq (w := w) hz with ⟨hβz, hβw, hβzz, _⟩
  rcases partials2_coordW z w with ⟨hsz, hsw, hszz, _⟩
  rw [hfun, reducedPDE6_def, ode_A1_6_def, hz', hw', hzz', hβz, hβw, hβzz, hsz, hsw, hszz]
  field_simp [hz]
  ring

/-- Lifting theorem for `A^1_6`: any `C²` solution of `ode_A1_6` lifts to a `C²` solution of
`reducedPDE6` via `f(z, w) = g(w) / z²`. -/
theorem table4_A1_6_solution {I : Set ℝ} {g : ℝ → ℝ}
    (hg : IsReducedODESolution ode_A1_6 I g) :
    IsReducedPDESolution reducedPDE6 { q : ℝ × ℝ | q.1 ≠ 0 ∧ q.2 ∈ I }
      (fun z w ↦ g w / z ^ 2) :=
  lift_ode_solution_div (pdeOp := reducedPDE6) (odeOp := ode_A1_6)
    (D := { q : ℝ × ℝ | q.1 ≠ 0 }) (d := fun z ↦ z ^ 2) (s := fun _ w ↦ w)
    (pref := fun z w ↦ (z ^ 6)⁻¹ * g w ^ 2) (isOpen_ne.preimage continuous_fst)
    (fun ⟨_, _⟩ hq ↦ cd2_invZSq hq) (fun ⟨z, w⟩ _ ↦ cd2_coordW z w)
    (fun _ _ hq hgc ↦ by rw [table4_A1_6_reduction hq hgc, mul_assoc]) hg

/-- The invariants `{z, f / w}` are annihilated by `V₁ + V₃ = w ∂_w + f ∂_f` on `w ≠ 0`. -/
theorem table4_A2_6_invariants {q : ℝ × ℝ × ℝ} (hw : q.2.1 ≠ 0) :
    fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ p.1) q (0, q.2.1, q.2.2) = 0 ∧
    fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ p.2.2 / p.2.1) q (0, q.2.1, q.2.2) = 0 := by
  rcases q with ⟨z, w, f⟩
  dsimp only at hw
  refine ⟨by rw [fderiv3_apply_eq (hasFDerivAt_coord3z (z, w, f))]; simp [coord3z], ?_⟩
  have hinv : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ p.2.1⁻¹) (-(w ^ 2)⁻¹ • coord3w) (z, w, f) := by
    simpa only [Function.comp_def] using
      (hasDerivAt_inv hw).comp_hasFDerivAt (z, w, f) (hasFDerivAt_coord3w (z, w, f))
  have h := (hasFDerivAt_coord3f (z, w, f)).mul hinv
  have hfun : (fun p : ℝ × ℝ × ℝ ↦ p.2.2 / p.2.1) =
      (fun p : ℝ × ℝ × ℝ ↦ p.2.2) * (fun p : ℝ × ℝ × ℝ ↦ p.2.1⁻¹) := by
    funext p; exact div_eq_mul_inv _ _
  rw [fderiv3_apply_eq h hfun]
  simp [coord3w, coord3f]
  field_simp [hw]
  ring

/-- Factored PDE-to-ODE reduction for `A^2_6`:
`reducedPDE6 (fun z w ↦ w * g z) z w = w ^ 2 * ode_A2_6 g z`. -/
theorem table4_A2_6_reduction {g : ℝ → ℝ} {z w : ℝ} (hg : ContDiffAt ℝ 2 g z) :
    reducedPDE6 (fun z' w' ↦ w' * g z') z w = w ^ 2 * ode_A2_6 g z := by
  rcases partials_mul_comp1 (cd2_coordW z w) (cd2_coordZ z w) hg with ⟨hz', hw', hzz', _⟩
  rcases partials2_coordW z w with ⟨hβz, hβw, hβzz, _⟩
  rcases partials2_coordZ z w with ⟨hsz, hsw, hszz, _⟩
  rw [reducedPDE6_def, ode_A2_6_def, hz', hw', hzz', hβz, hβw, hβzz, hsz, hsw, hszz]
  ring

/-- Lifting theorem for `A^2_6`: any `C²` solution of `ode_A2_6` lifts to a `C²` solution of
`reducedPDE6` via `f(z, w) = w g(z)`. -/
theorem table4_A2_6_solution {I : Set ℝ} {g : ℝ → ℝ}
    (hg : IsReducedODESolution ode_A2_6 I g) :
    IsReducedPDESolution reducedPDE6 { q : ℝ × ℝ | q.1 ∈ I } (fun z w ↦ w * g z) := by
  have hsol := lift_ode_solution (pdeOp := reducedPDE6) (odeOp := ode_A2_6)
    (D := Set.univ) (β := fun _ w ↦ w) (s := fun z _ ↦ z) (pref := fun _ w ↦ w ^ 2)
    isOpen_univ (fun ⟨z, w⟩ _ ↦ cd2_coordW z w) (fun ⟨z, w⟩ _ ↦ cd2_coordZ z w)
    (fun _ _ _ hgc ↦ table4_A2_6_reduction hgc) hg
  simpa only [Set.mem_univ, true_and] using hsol

/-- The invariants `{w - z, f}` are annihilated by `V₂ + V₄ = ∂_z + ∂_w`. -/
theorem table4_A3_6_invariants (q : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ p.2.1 - p.1) q (1, 1, 0) = 0 ∧
    fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ p.2.2) q (1, 1, 0) = 0 :=
  inv_wSubZ_f q

/-- Factored PDE-to-ODE reduction for `A^3_6`:
`reducedPDE6 (fun z w ↦ g (w - z)) z w = ode_A3_6 g (w - z)`. -/
theorem table4_A3_6_reduction {g : ℝ → ℝ} {z w : ℝ} (hg : ContDiffAt ℝ 2 g (w - z)) :
    reducedPDE6 (fun z' w' ↦ g (w' - z')) z w = ode_A3_6 g (w - z) := by
  have hfun : (fun z' w' ↦ g (w' - z')) = fun z' w' ↦ (1 : ℝ) * g (w' - z') := by
    funext z' w'; rw [one_mul]
  rcases partials_mul_comp1 (cd2_const1 z w) (cd2_wSubZ z w) hg with ⟨hz', hw', hzz', _⟩
  rcases partials2_const1 z w with ⟨hβz, hβw, hβzz, _⟩
  rcases partials2_wSubZ z w with ⟨hsz, hsw, hszz, _⟩
  rw [hfun, reducedPDE6_def, ode_A3_6_def, hz', hw', hzz', hβz, hβw, hβzz, hsz, hsw, hszz]
  ring

/-- Lifting theorem for `A^3_6`: any `C²` solution of `ode_A3_6` lifts to a `C²` solution of
`reducedPDE6` via `f(z, w) = g(w - z)`. -/
theorem table4_A3_6_solution {I : Set ℝ} {g : ℝ → ℝ}
    (hg : IsReducedODESolution ode_A3_6 I g) :
    IsReducedPDESolution reducedPDE6 { q : ℝ × ℝ | q.2 - q.1 ∈ I } (fun z w ↦ g (w - z)) :=
  lift_ode_solution_const1 (pdeOp := reducedPDE6) (odeOp := ode_A3_6)
    (s := fun z w ↦ w - z) (pref := fun _ _ ↦ 1) (fun ⟨z, w⟩ ↦ cd2_wSubZ z w)
    (fun _ _ hgc ↦ by rw [one_mul]; exact table4_A3_6_reduction hgc) hg

/-! ### Row 7: Reductions of `reducedPDE7` (`A^1_7`, `A^2_7`) -/

/-- The invariants `{w, f}` are annihilated by `V₄ = ∂_z`. -/
theorem table4_A1_7_invariants (q : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ p.2.1) q (1, 0, 0) = 0 ∧
    fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ p.2.2) q (1, 0, 0) = 0 := by
  rcases q with ⟨z, w, f⟩
  exact ⟨by rw [fderiv3_apply_eq (hasFDerivAt_coord3w (z, w, f))]; simp [coord3w],
    by rw [fderiv3_apply_eq (hasFDerivAt_coord3f (z, w, f))]; simp [coord3f]⟩

/-- Factored PDE-to-ODE reduction for `A^1_7`:
`reducedPDE7 (fun _ w ↦ g w) z w = g w ^ 2 * ode_A1_7 g w`. -/
theorem table4_A1_7_reduction {g : ℝ → ℝ} {z w : ℝ} (hg : ContDiffAt ℝ 2 g w) :
    reducedPDE7 (fun _ w' ↦ g w') z w = g w ^ 2 * ode_A1_7 g w := by
  have hfun : (fun (_ : ℝ) w' ↦ g w') = fun _ w' ↦ (1 : ℝ) * g w' := by
    funext _ w'; rw [one_mul]
  rcases partials_mul_comp1 (cd2_const1 z w) (cd2_coordW z w) hg with ⟨hz', hw', _, hzw'⟩
  rcases partials2_const1 z w with ⟨hβz, hβw, _, hβzw⟩
  rcases partials2_coordW z w with ⟨hsz, hsw, _, hszw⟩
  rw [hfun, reducedPDE7_def, ode_A1_7_def, hz', hw', hzw', hβz, hβw, hβzw, hsz, hsw, hszw]
  ring

/-- Lifting theorem for `A^1_7`: any `C²` solution of `ode_A1_7` lifts to a `C²` solution of
`reducedPDE7` via `f(z, w) = g(w)`. -/
theorem table4_A1_7_solution {I : Set ℝ} {g : ℝ → ℝ}
    (hg : IsReducedODESolution ode_A1_7 I g) :
    IsReducedPDESolution reducedPDE7 { q : ℝ × ℝ | q.2 ∈ I } (fun _ w ↦ g w) :=
  lift_ode_solution_const1 (pdeOp := reducedPDE7) (odeOp := ode_A1_7)
    (s := fun _ w ↦ w) (pref := fun _ w ↦ g w ^ 2) (fun ⟨z, w⟩ ↦ cd2_coordW z w)
    (fun _ _ hgc ↦ table4_A1_7_reduction hgc) hg

/-- The invariants `{w - ln z, z f}` are annihilated by `V₂ + V₃ = z ∂_z + ∂_w - f ∂_f` on
`z > 0`. -/
theorem table4_A2_7_invariants {q : ℝ × ℝ × ℝ} (hz : 0 < q.1) :
    fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ p.2.1 - Real.log p.1) q (q.1, 1, -q.2.2) = 0 ∧
    fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ p.1 * p.2.2) q (q.1, 1, -q.2.2) = 0 :=
  inv_wSubLogZ_zMulF hz

/-- Factored PDE-to-ODE reduction for `A^2_7` on `z > 0`:
`reducedPDE7 (fun z w ↦ g (w - Real.log z) / z) z w = (z ^ 3)⁻¹ * ode_A2_7 g (w - Real.log z)`. -/
theorem table4_A2_7_reduction {g : ℝ → ℝ} {z w : ℝ} (hz : 0 < z)
    (hg : ContDiffAt ℝ 2 g (w - Real.log z)) :
    reducedPDE7 (fun z' w' ↦ g (w' - Real.log z') / z') z w =
      (z ^ 3)⁻¹ * ode_A2_7 g (w - Real.log z) := by
  have hfun : (fun z' w' ↦ g (w' - Real.log z') / z') =
      fun z' w' ↦ z'⁻¹ * g (w' - Real.log z') := by
    funext z' w'; rw [div_eq_inv_mul]
  rcases partials_mul_comp1 (cd2_invZ (w := w) hz.ne') (cd2_wSubLogZ (w := w) hz) hg with
    ⟨hz', hw', _, hzw'⟩
  rcases partials2_invZ (w := w) hz.ne' with ⟨hβz, hβw, _, hβzw⟩
  rcases partials2_wSubLogZ (w := w) hz with ⟨hsz, hsw, _, hszw⟩
  rw [hfun, reducedPDE7_def, ode_A2_7_def, hz', hw', hzw', hβz, hβw, hβzw, hsz, hsw, hszw]
  field_simp [hz.ne']
  ring

/-- Lifting theorem for `A^2_7`: any `C²` solution of `ode_A2_7` lifts to a `C²` solution of
`reducedPDE7` via `f(z, w) = g(w - ln z) / z`. -/
theorem table4_A2_7_solution {I : Set ℝ} {g : ℝ → ℝ}
    (hg : IsReducedODESolution ode_A2_7 I g) :
    IsReducedPDESolution reducedPDE7 { q : ℝ × ℝ | 0 < q.1 ∧ q.2 - Real.log q.1 ∈ I }
      (fun z w ↦ g (w - Real.log z) / z) :=
  lift_ode_solution_div (pdeOp := reducedPDE7) (odeOp := ode_A2_7)
    (D := { q : ℝ × ℝ | 0 < q.1 }) (d := id) (s := fun z w ↦ w - Real.log z)
    (pref := fun z _ ↦ (z ^ 3)⁻¹) (isOpen_lt continuous_const continuous_fst)
    (fun ⟨_, _⟩ hq ↦ cd2_invZ hq.ne') (fun ⟨_, _⟩ hq ↦ cd2_wSubLogZ hq)
    (fun _ _ hq hgc ↦ table4_A2_7_reduction hq hgc) hg

/-! ### Row 8: Reductions of `reducedPDE8` (`A^1_8`, `A^2_8`, `A^3_8`, `A^4_8`) -/

/-- The invariants `{z, f}` are annihilated by `V₂ = ∂_w`. -/
theorem table4_A1_8_invariants (q : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ p.1) q (0, 1, 0) = 0 ∧
    fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ p.2.2) q (0, 1, 0) = 0 :=
  inv_z_f_V2 q

/-- Factored PDE-to-ODE reduction for `A^1_8`:
`reducedPDE8 a (fun z _ ↦ g z) z w = -a * ode_A1_8 g z`. -/
theorem table4_A1_8_reduction (a : ℝ) {g : ℝ → ℝ} {z w : ℝ} (hg : ContDiffAt ℝ 2 g z) :
    reducedPDE8 a (fun z' _ ↦ g z') z w = -a * ode_A1_8 g z := by
  have hfun : (fun z' (_ : ℝ) ↦ g z') = fun z' _ ↦ (1 : ℝ) * g z' := by
    funext z' _; rw [one_mul]
  rcases partials_mul_comp1 (cd2_const1 z w) (cd2_coordZ z w) hg with ⟨hz', hw', hzz', _⟩
  rcases partials2_const1 z w with ⟨hβz, hβw, hβzz, _⟩
  rcases partials2_coordZ z w with ⟨hsz, hsw, hszz, _⟩
  rw [hfun, reducedPDE8_def, ode_A1_8_def, hz', hw', hzz', hβz, hβw, hβzz, hsz, hsw, hszz]
  ring

/-- Lifting theorem for `A^1_8`: any `C²` solution of `ode_A1_8` lifts to a `C²` solution of
`reducedPDE8 a` via `f(z, w) = g(z)`. -/
theorem table4_A1_8_solution (a : ℝ) {I : Set ℝ} {g : ℝ → ℝ}
    (hg : IsReducedODESolution ode_A1_8 I g) :
    IsReducedPDESolution (reducedPDE8 a) { q : ℝ × ℝ | q.1 ∈ I } (fun z _ ↦ g z) :=
  lift_ode_solution_const1 (pdeOp := reducedPDE8 a) (odeOp := ode_A1_8)
    (s := fun z _ ↦ z) (pref := fun _ _ ↦ -a) (fun ⟨z, w⟩ ↦ cd2_coordZ z w)
    (fun _ _ hgc ↦ table4_A1_8_reduction a hgc) hg

/-- The invariants `{w, f z²}` are annihilated by `V₃ = -(z / 2) ∂_z + f ∂_f`. -/
theorem table4_A2_8_invariants (q : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ p.2.1) q (-q.1 / 2, 0, q.2.2) = 0 ∧
    fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ p.2.2 * p.1 ^ 2) q (-q.1 / 2, 0, q.2.2) = 0 :=
  inv_w_fZSq q

/-- Factored PDE-to-ODE reduction for `A^2_8` on `z ≠ 0`:
`reducedPDE8 a (fun z w ↦ g w / z ^ 2) z w = (z ^ 6)⁻¹ * ode_A2_8 a g w`. -/
theorem table4_A2_8_reduction (a : ℝ) {g : ℝ → ℝ} {z w : ℝ} (hz : z ≠ 0)
    (hg : ContDiffAt ℝ 2 g w) :
    reducedPDE8 a (fun z' w' ↦ g w' / z' ^ 2) z w = (z ^ 6)⁻¹ * ode_A2_8 a g w := by
  have hfun : (fun z' w' ↦ g w' / z' ^ 2) = fun z' w' ↦ (z' ^ 2)⁻¹ * g w' := by
    funext z' w'; rw [div_eq_inv_mul]
  rcases partials_mul_comp1 (cd2_invZSq (w := w) hz) (cd2_coordW z w) hg with ⟨hz', hw', hzz', _⟩
  rcases partials2_invZSq (w := w) hz with ⟨hβz, hβw, hβzz, _⟩
  rcases partials2_coordW z w with ⟨hsz, hsw, hszz, _⟩
  rw [hfun, reducedPDE8_def, ode_A2_8_def, hz', hw', hzz', hβz, hβw, hβzz, hsz, hsw, hszz]
  field_simp [hz]
  ring

/-- Lifting theorem for `A^2_8`: any `C²` solution of `ode_A2_8 a` lifts to a `C²` solution of
`reducedPDE8 a` via `f(z, w) = g(w) / z²`. -/
theorem table4_A2_8_solution (a : ℝ) {I : Set ℝ} {g : ℝ → ℝ}
    (hg : IsReducedODESolution (ode_A2_8 a) I g) :
    IsReducedPDESolution (reducedPDE8 a) { q : ℝ × ℝ | q.1 ≠ 0 ∧ q.2 ∈ I }
      (fun z w ↦ g w / z ^ 2) :=
  lift_ode_solution_div (pdeOp := reducedPDE8 a) (odeOp := ode_A2_8 a)
    (D := { q : ℝ × ℝ | q.1 ≠ 0 }) (d := fun z ↦ z ^ 2) (s := fun _ w ↦ w)
    (pref := fun z _ ↦ (z ^ 6)⁻¹) (isOpen_ne.preimage continuous_fst)
    (fun ⟨_, _⟩ hq ↦ cd2_invZSq hq) (fun ⟨z, w⟩ _ ↦ cd2_coordW z w)
    (fun _ _ hq hgc ↦ table4_A2_8_reduction a hq hgc) hg

/-- The invariants `{w - z, f}` are annihilated by `V₂ + V₄ = ∂_z + ∂_w`. -/
theorem table4_A3_8_invariants (q : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ p.2.1 - p.1) q (1, 1, 0) = 0 ∧
    fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ p.2.2) q (1, 1, 0) = 0 :=
  inv_wSubZ_f q

/-- Factored PDE-to-ODE reduction for `A^3_8`:
`reducedPDE8 a (fun z w ↦ g (w - z)) z w = ode_A3_8 a g (w - z)`. -/
theorem table4_A3_8_reduction (a : ℝ) {g : ℝ → ℝ} {z w : ℝ} (hg : ContDiffAt ℝ 2 g (w - z)) :
    reducedPDE8 a (fun z' w' ↦ g (w' - z')) z w = ode_A3_8 a g (w - z) := by
  have hfun : (fun z' w' ↦ g (w' - z')) = fun z' w' ↦ (1 : ℝ) * g (w' - z') := by
    funext z' w'; rw [one_mul]
  rcases partials_mul_comp1 (cd2_const1 z w) (cd2_wSubZ z w) hg with ⟨hz', hw', hzz', _⟩
  rcases partials2_const1 z w with ⟨hβz, hβw, hβzz, _⟩
  rcases partials2_wSubZ z w with ⟨hsz, hsw, hszz, _⟩
  rw [hfun, reducedPDE8_def, ode_A3_8_def, hz', hw', hzz', hβz, hβw, hβzz, hsz, hsw, hszz]
  ring

/-- Lifting theorem for `A^3_8`: any `C²` solution of `ode_A3_8 a` lifts to a `C²` solution of
`reducedPDE8 a` via `f(z, w) = g(w - z)`. -/
theorem table4_A3_8_solution (a : ℝ) {I : Set ℝ} {g : ℝ → ℝ}
    (hg : IsReducedODESolution (ode_A3_8 a) I g) :
    IsReducedPDESolution (reducedPDE8 a) { q : ℝ × ℝ | q.2 - q.1 ∈ I }
      (fun z w ↦ g (w - z)) :=
  lift_ode_solution_const1 (pdeOp := reducedPDE8 a) (odeOp := ode_A3_8 a)
    (s := fun z w ↦ w - z) (pref := fun _ _ ↦ 1) (fun ⟨z, w⟩ ↦ cd2_wSubZ z w)
    (fun _ _ hgc ↦ by rw [one_mul]; exact table4_A3_8_reduction a hgc) hg

/-- The invariants `{w / z, f z}` are annihilated by `V₁ - V₃ = z ∂_z + w ∂_w - f ∂_f` on
`z ≠ 0`. -/
theorem table4_A4_8_invariants {q : ℝ × ℝ × ℝ} (hz : q.1 ≠ 0) :
    fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ p.2.1 / p.1) q (q.1, q.2.1, -q.2.2) = 0 ∧
    fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ p.2.2 * p.1) q (q.1, q.2.1, -q.2.2) = 0 :=
  inv_wDivZ_fMulZ hz

/-- Factored PDE-to-ODE reduction for `A^4_8` on `z ≠ 0`:
`reducedPDE8 a (fun z w ↦ g (w / z) / z) z w = (z ^ 4)⁻¹ * ode_A4_8 a g (w / z)`. -/
theorem table4_A4_8_reduction (a : ℝ) {g : ℝ → ℝ} {z w : ℝ} (hz : z ≠ 0)
    (hg : ContDiffAt ℝ 2 g (w / z)) :
    reducedPDE8 a (fun z' w' ↦ g (w' / z') / z') z w = (z ^ 4)⁻¹ * ode_A4_8 a g (w / z) := by
  have hfun : (fun z' w' ↦ g (w' / z') / z') = fun z' w' ↦ z'⁻¹ * g (w' / z') := by
    funext z' w'; rw [div_eq_inv_mul]
  rcases partials_mul_comp1 (cd2_invZ (w := w) hz) (cd2_wDivZ (w := w) hz) hg with
    ⟨hz', hw', hzz', _⟩
  rcases partials2_invZ (w := w) hz with ⟨hβz, hβw, hβzz, _⟩
  rcases partials2_wDivZ (w := w) hz with ⟨hsz, hsw, hszz, _⟩
  rw [hfun, reducedPDE8_def, ode_A4_8_def, hz', hw', hzz', hβz, hβw, hβzz, hsz, hsw, hszz]
  field_simp [hz]
  ring

/-- Lifting theorem for `A^4_8`: any `C²` solution of `ode_A4_8 a` lifts to a `C²` solution of
`reducedPDE8 a` via `f(z, w) = g(w / z) / z`. -/
theorem table4_A4_8_solution (a : ℝ) {I : Set ℝ} {g : ℝ → ℝ}
    (hg : IsReducedODESolution (ode_A4_8 a) I g) :
    IsReducedPDESolution (reducedPDE8 a) { q : ℝ × ℝ | q.1 ≠ 0 ∧ q.2 / q.1 ∈ I }
      (fun z w ↦ g (w / z) / z) :=
  lift_ode_solution_div (pdeOp := reducedPDE8 a) (odeOp := ode_A4_8 a)
    (D := { q : ℝ × ℝ | q.1 ≠ 0 }) (d := id) (s := fun z w ↦ w / z)
    (pref := fun z _ ↦ (z ^ 4)⁻¹) (isOpen_ne.preimage continuous_fst)
    (fun ⟨_, _⟩ hq ↦ cd2_invZ hq) (fun ⟨_, _⟩ hq ↦ cd2_wDivZ hq)
    (fun _ _ hq hgc ↦ table4_A4_8_reduction a hq hgc) hg

/-! ### Row 9: Reductions of `reducedPDE9` (`A^1_9`, `A^2_9`) -/

/-- The invariants `{w - z, f}` are annihilated by `V₂ + V₄ = ∂_z + ∂_w`. -/
theorem table4_A1_9_invariants (q : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ p.2.1 - p.1) q (1, 1, 0) = 0 ∧
    fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ p.2.2) q (1, 1, 0) = 0 :=
  inv_wSubZ_f q

/-- Factored PDE-to-ODE reduction for `A^1_9`:
`reducedPDE9 a (fun z w ↦ g (w - z)) z w = ode_A1_9 a g (w - z)`. -/
theorem table4_A1_9_reduction (a : ℝ) {g : ℝ → ℝ} {z w : ℝ} (hg : ContDiffAt ℝ 2 g (w - z)) :
    reducedPDE9 a (fun z' w' ↦ g (w' - z')) z w = ode_A1_9 a g (w - z) := by
  have hfun : (fun z' w' ↦ g (w' - z')) = fun z' w' ↦ (1 : ℝ) * g (w' - z') := by
    funext z' w'; rw [one_mul]
  rcases partials_mul_comp1 (cd2_const1 z w) (cd2_wSubZ z w) hg with ⟨hz', hw', _, hzw'⟩
  rcases partials2_const1 z w with ⟨hβz, hβw, _, hβzw⟩
  rcases partials2_wSubZ z w with ⟨hsz, hsw, _, hszw⟩
  rw [hfun, reducedPDE9_def, ode_A1_9_def, hz', hw', hzw', hβz, hβw, hβzw, hsz, hsw, hszw]
  ring

/-- Lifting theorem for `A^1_9`: any `C²` solution of `ode_A1_9 a` lifts to a `C²` solution of
`reducedPDE9 a` via `f(z, w) = g(w - z)`. -/
theorem table4_A1_9_solution (a : ℝ) {I : Set ℝ} {g : ℝ → ℝ}
    (hg : IsReducedODESolution (ode_A1_9 a) I g) :
    IsReducedPDESolution (reducedPDE9 a) { q : ℝ × ℝ | q.2 - q.1 ∈ I }
      (fun z w ↦ g (w - z)) :=
  lift_ode_solution_const1 (pdeOp := reducedPDE9 a) (odeOp := ode_A1_9 a)
    (s := fun z w ↦ w - z) (pref := fun _ _ ↦ 1) (fun ⟨z, w⟩ ↦ cd2_wSubZ z w)
    (fun _ _ hgc ↦ by rw [one_mul]; exact table4_A1_9_reduction a hgc) hg

/-- The invariants `{w - ln z, z f}` are annihilated by `V₂ + V₃ = z ∂_z + ∂_w - f ∂_f` on
`z > 0`. -/
theorem table4_A2_9_invariants {q : ℝ × ℝ × ℝ} (hz : 0 < q.1) :
    fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ p.2.1 - Real.log p.1) q (q.1, 1, -q.2.2) = 0 ∧
    fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ p.1 * p.2.2) q (q.1, 1, -q.2.2) = 0 :=
  inv_wSubLogZ_zMulF hz

/-- Factored PDE-to-ODE reduction for `A^2_9` on `z > 0`:
`reducedPDE9 a (fun z w ↦ g (w - Real.log z) / z) z w =
  (z ^ 3)⁻¹ * ode_A2_9 a g (w - Real.log z)`. -/
theorem table4_A2_9_reduction (a : ℝ) {g : ℝ → ℝ} {z w : ℝ} (hz : 0 < z)
    (hg : ContDiffAt ℝ 2 g (w - Real.log z)) :
    reducedPDE9 a (fun z' w' ↦ g (w' - Real.log z') / z') z w =
      (z ^ 3)⁻¹ * ode_A2_9 a g (w - Real.log z) := by
  have hfun : (fun z' w' ↦ g (w' - Real.log z') / z') =
      fun z' w' ↦ z'⁻¹ * g (w' - Real.log z') := by
    funext z' w'; rw [div_eq_inv_mul]
  rcases partials_mul_comp1 (cd2_invZ (w := w) hz.ne') (cd2_wSubLogZ (w := w) hz) hg with
    ⟨hz', hw', _, hzw'⟩
  rcases partials2_invZ (w := w) hz.ne' with ⟨hβz, hβw, _, hβzw⟩
  rcases partials2_wSubLogZ (w := w) hz with ⟨hsz, hsw, _, hszw⟩
  rw [hfun, reducedPDE9_def, ode_A2_9_def, hz', hw', hzw', hβz, hβw, hβzw, hsz, hsw, hszw]
  field_simp [hz.ne']
  ring

/-- Lifting theorem for `A^2_9`: any `C²` solution of `ode_A2_9 a` lifts to a `C²` solution of
`reducedPDE9 a` via `f(z, w) = g(w - ln z) / z`. -/
theorem table4_A2_9_solution (a : ℝ) {I : Set ℝ} {g : ℝ → ℝ}
    (hg : IsReducedODESolution (ode_A2_9 a) I g) :
    IsReducedPDESolution (reducedPDE9 a) { q : ℝ × ℝ | 0 < q.1 ∧ q.2 - Real.log q.1 ∈ I }
      (fun z w ↦ g (w - Real.log z) / z) :=
  lift_ode_solution_div (pdeOp := reducedPDE9 a) (odeOp := ode_A2_9 a)
    (D := { q : ℝ × ℝ | 0 < q.1 }) (d := id) (s := fun z w ↦ w - Real.log z)
    (pref := fun z _ ↦ (z ^ 3)⁻¹) (isOpen_lt continuous_const continuous_fst)
    (fun ⟨_, _⟩ hq ↦ cd2_invZ hq.ne') (fun ⟨_, _⟩ hq ↦ cd2_wSubLogZ hq)
    (fun _ _ hq hgc ↦ table4_A2_9_reduction a hq hgc) hg

/-! ### Formalization Note 3 Disproof for `A^3_5` -/

private lemma hasDerivAt_counterexample_g {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t : ℝ ↦ 2 * Real.exp t / (-1 + Real.exp t))
      (-2 * Real.exp s / (-1 + Real.exp s) ^ 2) s := by
  have hden : -1 + Real.exp s ≠ 0 := by linarith [Real.one_lt_exp_iff.mpr hs]
  have hnum : HasDerivAt (fun t : ℝ ↦ 2 * Real.exp t) (2 * Real.exp s) s :=
    (Real.hasDerivAt_exp s).const_mul 2
  have hd : HasDerivAt (fun t : ℝ ↦ -1 + Real.exp t) (Real.exp s) s :=
    (Real.hasDerivAt_exp s).const_add (-1)
  convert hnum.div hd hden using 1
  field_simp [hden]
  ring

private lemma deriv_counterexample_g {s : ℝ} (hs : 0 < s) :
    deriv (fun t : ℝ ↦ 2 * Real.exp t / (-1 + Real.exp t)) s =
      -2 * Real.exp s / (-1 + Real.exp s) ^ 2 :=
  (hasDerivAt_counterexample_g hs).deriv

private lemma deriv2_counterexample_g {s : ℝ} (hs : 0 < s) :
    deriv (deriv (fun t : ℝ ↦ 2 * Real.exp t / (-1 + Real.exp t))) s =
      2 * Real.exp s * (Real.exp s + 1) / (-1 + Real.exp s) ^ 3 := by
  have hden : -1 + Real.exp s ≠ 0 := by linarith [Real.one_lt_exp_iff.mpr hs]
  have hev : deriv (fun t : ℝ ↦ 2 * Real.exp t / (-1 + Real.exp t)) =ᶠ[nhds s]
      fun t ↦ -2 * Real.exp t / (-1 + Real.exp t) ^ 2 := by
    filter_upwards [isOpen_Ioi.mem_nhds hs] with t ht
    exact deriv_counterexample_g ht
  have hnum : HasDerivAt (fun t : ℝ ↦ -2 * Real.exp t) (-2 * Real.exp s) s :=
    (Real.hasDerivAt_exp s).const_mul (-2)
  have hd : HasDerivAt (fun t : ℝ ↦ (-1 + Real.exp t) ^ 2)
      (2 * (-1 + Real.exp s) * Real.exp s) s := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -1 + Real.exp t) (Real.exp s) s :=
      (Real.hasDerivAt_exp s).const_add (-1)
    convert h1.pow 2 using 1
    ring
  have hq : HasDerivAt (fun t : ℝ ↦ -2 * Real.exp t / (-1 + Real.exp t) ^ 2)
      (2 * Real.exp s * (Real.exp s + 1) / (-1 + Real.exp s) ^ 3) s := by
    convert hnum.div hd (pow_ne_zero 2 hden) using 1
    field_simp [hden]
    ring
  exact (hq.congr_of_eventuallyEq hev).deriv

/-- Counterexample refuting the literal `A^3_5` reduced ODE `g² g' - 2 g'² + 2 s g g'' = 0`:
the function `g(s) = 2 e^s / (-1 + e^s)` on `{s | 0 < s}` solves the repaired ODE `ode_A3_5`,
its lift `(z, w) ↦ g(z + w)` solves `reducedPDE5` on `{q | 0 < q.1 + q.2}`, yet the literal
operator `ode_A3_5_paper g 2` is nonzero. -/
theorem counterexample_table4_A3_5_paper :
    let g : ℝ → ℝ := fun s ↦ 2 * Real.exp s / (-1 + Real.exp s)
    IsReducedODESolution ode_A3_5 { s : ℝ | 0 < s } g ∧
    IsReducedPDESolution reducedPDE5 { q : ℝ × ℝ | 0 < q.1 + q.2 } (fun z w ↦ g (z + w)) ∧
    ode_A3_5_paper g 2 ≠ 0 := by
  intro g
  have hode : IsReducedODESolution ode_A3_5 { s : ℝ | 0 < s } g := by
    rw [isReducedODESolution_iff]
    refine ⟨isOpen_Ioi, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · have hden : -1 + Real.exp s ≠ 0 := by linarith [Real.one_lt_exp_iff.mpr hs]
      exact (contDiffAt_const.mul Real.contDiff_exp.contDiffAt).div
        (contDiffAt_const.add Real.contDiff_exp.contDiffAt) hden
    · have hden : -1 + Real.exp s ≠ 0 := by linarith [Real.one_lt_exp_iff.mpr hs]
      rw [ode_A3_5_def, deriv_counterexample_g hs, deriv2_counterexample_g hs]
      dsimp only [g]
      field_simp [hden]
      ring
  refine ⟨hode, table4_A3_5_solution hode, ?_⟩
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hdenpos : 0 < -1 + Real.exp 2 := by linarith [Real.one_lt_exp_iff.mpr h2]
  have hden : -1 + Real.exp 2 ≠ 0 := hdenpos.ne'
  rw [ode_A3_5_paper_def, deriv_counterexample_g h2, deriv2_counterexample_g h2]
  dsimp only [g]
  have hval :
      (2 * Real.exp 2 / (-1 + Real.exp 2)) ^ 2 * (-2 * Real.exp 2 / (-1 + Real.exp 2) ^ 2) -
        2 * (-2 * Real.exp 2 / (-1 + Real.exp 2) ^ 2) ^ 2 +
        2 * 2 * (2 * Real.exp 2 / (-1 + Real.exp 2)) *
          (2 * Real.exp 2 * (Real.exp 2 + 1) / (-1 + Real.exp 2) ^ 3) =
      8 * Real.exp 2 ^ 2 * (Real.exp 2 + 1) / (-1 + Real.exp 2) ^ 4 := by
    field_simp [hden]
    ring
  rw [hval]
  have hpos : 0 < 8 * Real.exp 2 ^ 2 * (Real.exp 2 + 1) / (-1 + Real.exp 2) ^ 4 := by
    positivity
  exact hpos.ne'

end

end Papers.arxiv_1408_0242
