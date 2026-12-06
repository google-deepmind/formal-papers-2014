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
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_1408_0242.Defs
public import Papers.arxiv_1408_0242.ChainRules

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Section 4: Similarity Reductions of the Two-Dimensional Ricci Flow Equation

Formalizes Section 4 (Eq. (10)–(12) and Table 3) of Nadjafikhah–Jafari:
- All 9 reduced two-variable PDE operators (`reducedPDE1` through `reducedPDE9`);
- The worked example for `X₁ + X₆` with all four explicit derivative formulas of Eq. (10)
  and the factored reduction of Eq. (11);
- For all 9 rows of Table 3: annihilation of the three invariants `{zᵢ, wᵢ, vᵢ}` by the
  corresponding infinitesimal generator `𝔥ᵢ`, the exact pointwise factored PDE reduction
  identity, and the `IsReducedPDESolution → IsRicciFlow2DSolution` lifting theorem.

All proofs use only standard Lean axioms.
-/

namespace Papers.arxiv_1408_0242

public section

/-! ### Reduced PDE Operators (Table 3) -/

/-- Reduced PDE operator for the `X₁ + X₆` similarity reduction (Eq. (12), `main.tex:233-235`):
`f² f_w - z² f_z² + z f f_z + z² f f_{zz}`. -/
noncomputable def reducedPDE1 (f : ℝ → ℝ → ℝ) (z w : ℝ) : ℝ :=
  f z w ^ 2 * partialW f z w - z ^ 2 * partialZ f z w ^ 2 +
    z * f z w * partialZ f z w + z ^ 2 * f z w * partialZZ f z w

theorem reducedPDE1_def (f : ℝ → ℝ → ℝ) (z w : ℝ) :
    reducedPDE1 f z w =
      f z w ^ 2 * partialW f z w - z ^ 2 * partialZ f z w ^ 2 +
        z * f z w * partialZ f z w + z ^ 2 * f z w * partialZZ f z w := by rfl

/-- Reduced PDE operator for the `X₂ + X₄` similarity reduction:
`f² f_w - w f_z f_w + w f f_{zw}`. -/
noncomputable def reducedPDE2 (f : ℝ → ℝ → ℝ) (z w : ℝ) : ℝ :=
  f z w ^ 2 * partialW f z w - w * partialZ f z w * partialW f z w +
    w * f z w * partialZW f z w

theorem reducedPDE2_def (f : ℝ → ℝ → ℝ) (z w : ℝ) :
    reducedPDE2 f z w =
      f z w ^ 2 * partialW f z w - w * partialZ f z w * partialW f z w +
        w * f z w * partialZW f z w := by rfl

/-- Reduced PDE operator for the `X₃ + X₅ + a X₆` similarity reduction:
`f_w (f² - f_z) - a z f_z² + f (a f_z + a z f_{zz} + f_{zw})`. -/
noncomputable def reducedPDE3 (a : ℝ) (f : ℝ → ℝ → ℝ) (z w : ℝ) : ℝ :=
  partialW f z w * (f z w ^ 2 - partialZ f z w) - a * z * partialZ f z w ^ 2 +
    f z w * (a * partialZ f z w + a * z * partialZZ f z w + partialZW f z w)

theorem reducedPDE3_def (a : ℝ) (f : ℝ → ℝ → ℝ) (z w : ℝ) :
    reducedPDE3 a f z w =
      partialW f z w * (f z w ^ 2 - partialZ f z w) - a * z * partialZ f z w ^ 2 +
        f z w * (a * partialZ f z w + a * z * partialZZ f z w + partialZW f z w) := by rfl

/-- Reduced PDE operator for the `X₅ + a X₆` similarity reduction:
`f² f_w + a (f f_z - z f_z² + z f f_{zz})`. -/
noncomputable def reducedPDE4 (a : ℝ) (f : ℝ → ℝ → ℝ) (z w : ℝ) : ℝ :=
  f z w ^ 2 * partialW f z w +
    a * (f z w * partialZ f z w - z * partialZ f z w ^ 2 + z * f z w * partialZZ f z w)

theorem reducedPDE4_def (a : ℝ) (f : ℝ → ℝ → ℝ) (z w : ℝ) :
    reducedPDE4 a f z w =
      f z w ^ 2 * partialW f z w +
        a * (f z w * partialZ f z w - z * partialZ f z w ^ 2 + z * f z w * partialZZ f z w) := by
  rfl

/-- Reduced PDE operator for the `X₂ + X₃ + X₅` similarity reduction:
`f² f_w - f_z² - f_w f_z + f f_{zz} + f f_{zw}`. -/
noncomputable def reducedPDE5 (f : ℝ → ℝ → ℝ) (z w : ℝ) : ℝ :=
  f z w ^ 2 * partialW f z w - partialZ f z w ^ 2 - partialW f z w * partialZ f z w +
    f z w * partialZZ f z w + f z w * partialZW f z w

theorem reducedPDE5_def (f : ℝ → ℝ → ℝ) (z w : ℝ) :
    reducedPDE5 f z w =
      f z w ^ 2 * partialW f z w - partialZ f z w ^ 2 - partialW f z w * partialZ f z w +
        f z w * partialZZ f z w + f z w * partialZW f z w := by rfl

/-- Reduced PDE operator for the `X₂ + X₅` similarity reduction:
`f² f_w - f_z² + f f_{zz}`. -/
noncomputable def reducedPDE6 (f : ℝ → ℝ → ℝ) (z w : ℝ) : ℝ :=
  f z w ^ 2 * partialW f z w - partialZ f z w ^ 2 + f z w * partialZZ f z w

theorem reducedPDE6_def (f : ℝ → ℝ → ℝ) (z w : ℝ) :
    reducedPDE6 f z w =
      f z w ^ 2 * partialW f z w - partialZ f z w ^ 2 + f z w * partialZZ f z w := by rfl

/-- Reduced PDE operator for the `-X₃ + X₆` similarity reduction:
`f² f_w + f_z f_w - f f_{zw}`. -/
noncomputable def reducedPDE7 (f : ℝ → ℝ → ℝ) (z w : ℝ) : ℝ :=
  f z w ^ 2 * partialW f z w + partialZ f z w * partialW f z w - f z w * partialZW f z w

theorem reducedPDE7_def (f : ℝ → ℝ → ℝ) (z w : ℝ) :
    reducedPDE7 f z w =
      f z w ^ 2 * partialW f z w + partialZ f z w * partialW f z w - f z w * partialZW f z w := by
  rfl

/-- Reduced PDE operator for the `X₁ + a X₂` similarity reduction:
`f² f_w - a f_z² + a f f_{zz}`. -/
noncomputable def reducedPDE8 (a : ℝ) (f : ℝ → ℝ → ℝ) (z w : ℝ) : ℝ :=
  f z w ^ 2 * partialW f z w - a * partialZ f z w ^ 2 + a * f z w * partialZZ f z w

theorem reducedPDE8_def (a : ℝ) (f : ℝ → ℝ → ℝ) (z w : ℝ) :
    reducedPDE8 a f z w =
      f z w ^ 2 * partialW f z w - a * partialZ f z w ^ 2 + a * f z w * partialZZ f z w := by rfl

/-- Reduced PDE operator for the `a X₂ + X₃` similarity reduction:
`a f² f_w - f_z f_w + f f_{zw}`. -/
noncomputable def reducedPDE9 (a : ℝ) (f : ℝ → ℝ → ℝ) (z w : ℝ) : ℝ :=
  a * f z w ^ 2 * partialW f z w - partialZ f z w * partialW f z w + f z w * partialZW f z w

theorem reducedPDE9_def (a : ℝ) (f : ℝ → ℝ → ℝ) (z w : ℝ) :
    reducedPDE9 a f z w =
      a * f z w ^ 2 * partialW f z w - partialZ f z w * partialW f z w +
        f z w * partialZW f z w := by rfl

/-! ### Private Calculus, Derivative & Lifting Helpers -/

private abbrev coord4x : ℝ × ℝ × ℝ × ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ _

private abbrev coord4y : ℝ × ℝ × ℝ × ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _)

private abbrev coord4t : ℝ × ℝ × ℝ × ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ _).comp
    ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _))

private abbrev coord4u : ℝ × ℝ × ℝ × ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ _).comp
    ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _))

private lemma vfApply_eq_of_hasFDerivAt {V : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ × ℝ}
    {I I' : ℝ × ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ × ℝ}
    {L : ℝ × ℝ × ℝ × ℝ →L[ℝ] ℝ} (hL : HasFDerivAt I' L p)
    (hI : I = I' := by funext _; rfl) :
    vfApply V I p = L (V p) := by
  rw [hI, vfApply_def, hL.fderiv]

private lemma hasFDerivAt_coord4x (p : ℝ × ℝ × ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.1) coord4x p :=
  coord4x.hasFDerivAt

private lemma hasFDerivAt_coord4y (p : ℝ × ℝ × ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2.1) coord4y p :=
  coord4y.hasFDerivAt

private lemma hasFDerivAt_coord4t (p : ℝ × ℝ × ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2.2.1) coord4t p :=
  coord4t.hasFDerivAt

private lemma hasFDerivAt_coord4u (p : ℝ × ℝ × ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2.2.2) coord4u p :=
  coord4u.hasFDerivAt

private lemma hasFDerivAt_rpow_coord4x {p : ℝ × ℝ × ℝ × ℝ} (hx : 0 < p.1) (c : ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.1 ^ c) ((c * p.1 ^ (c - 1)) • coord4x) p := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ c) (c * p.1 ^ (c - 1)) p.1 :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  simpa only [Function.comp_def] using h1.comp_hasFDerivAt p (hasFDerivAt_coord4x p)

private lemma hasFDerivAt_div_y_rpow {p : ℝ × ℝ × ℝ × ℝ} (hx : 0 < p.1) (a : ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2.1 / q.1 ^ a)
      (p.2.1 • (-((p.1 ^ a) ^ 2)⁻¹ • (a * p.1 ^ (a - 1)) • coord4x) +
        (p.1 ^ a)⁻¹ • coord4y) p := by
  have hxa : p.1 ^ a ≠ 0 := (Real.rpow_pos_of_pos hx a).ne'
  have hinv : HasFDerivAt (fun q : ℝ × ℝ × ℝ × ℝ ↦ (q.1 ^ a)⁻¹)
      (-((p.1 ^ a) ^ 2)⁻¹ • (a * p.1 ^ (a - 1)) • coord4x) p := by
    simpa only [Function.comp_def] using
      (hasDerivAt_inv hxa).comp_hasFDerivAt p (hasFDerivAt_rpow_coord4x hx a)
  have h := (hasFDerivAt_coord4y p).mul hinv
  have hfun : (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2.1 / q.1 ^ a) =
      (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2.1) * (fun q : ℝ × ℝ × ℝ × ℝ ↦ (q.1 ^ a)⁻¹) := by
    funext q; exact div_eq_mul_inv _ _
  rwa [← hfun] at h

private lemma contDiffAt_x3 (p : ℝ × ℝ × ℝ) :
    ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ q.1) p :=
  contDiffAt_fst

private lemma contDiffAt_y3 (p : ℝ × ℝ × ℝ) :
    ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ q.2.1) p :=
  contDiffAt_fst.comp p contDiffAt_snd

private lemma contDiffAt_t3 (p : ℝ × ℝ × ℝ) :
    ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ q.2.2) p :=
  contDiffAt_snd.comp p contDiffAt_snd

private lemma contDiffAt_rpow_x3 {p : ℝ × ℝ × ℝ} (hx : 0 < p.1) (c : ℝ) :
    ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ q.1 ^ c) p :=
  (Real.contDiffAt_rpow_const (n := 2) (Or.inl hx.ne')).comp p (contDiffAt_x3 p)

private lemma contDiffAt_uncurry3_eq {g : ℝ → ℝ → ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (heq : ∀ x y t, g x y t = h (x, y, t)) (hh : ContDiffAt ℝ 2 h p) :
    ContDiffAt ℝ 2 (uncurry3 g) p := by
  have hfun : uncurry3 g = h := by
    funext ⟨x, y, t⟩; rw [uncurry3_apply, heq]
  rwa [hfun]

private lemma partialX_eq_of_hasDerivAt {g : ℝ → ℝ → ℝ → ℝ} {h : ℝ → ℝ} {x y t v : ℝ}
    (hd : HasDerivAt h v x) (heq : (fun x' ↦ g x' y t) = h := by funext _; rfl) :
    partialX g x y t = v := by
  rw [partialX_def, heq, hd.deriv]

private lemma partialY_eq_of_hasDerivAt {g : ℝ → ℝ → ℝ → ℝ} {h : ℝ → ℝ} {x y t v : ℝ}
    (hd : HasDerivAt h v y) (heq : (fun y' ↦ g x y' t) = h := by funext _; rfl) :
    partialY g x y t = v := by
  rw [partialY_def, heq, hd.deriv]

private lemma partialT_eq_of_hasDerivAt {g : ℝ → ℝ → ℝ → ℝ} {h : ℝ → ℝ} {x y t v : ℝ}
    (hd : HasDerivAt h v t) (heq : (fun t' ↦ g x y t') = h := by funext _; rfl) :
    partialT g x y t = v := by
  rw [partialT_def, heq, hd.deriv]

private lemma partialXY_eq_of_hasDerivAt {g : ℝ → ℝ → ℝ → ℝ} {h : ℝ → ℝ} {x y t v : ℝ}
    (hgx : ∀ y', partialX g x y' t = h y') (hh : HasDerivAt h v y) :
    partialXY g x y t = v := by
  rw [partialXY_def]
  have hfun : (fun y' ↦ partialX g x y' t) = h := funext hgx
  rw [hfun, hh.deriv]

private lemma partialXY_eq_zero_of_const {g : ℝ → ℝ → ℝ → ℝ} {x y t c : ℝ}
    (hgx : ∀ y', partialX g x y' t = c) :
    partialXY g x y t = 0 :=
  partialXY_eq_of_hasDerivAt hgx (hasDerivAt_const y c)

/-! #### Shared `ContDiffAt` and Partial-Derivative Lemmas for Coordinate Maps -/

private lemma cd_const1 (x y t : ℝ) :
    ContDiffAt ℝ 2 (uncurry3 fun _ _ _ ↦ (1 : ℝ)) (x, y, t) :=
  contDiffAt_uncurry3_eq (fun _ _ _ ↦ rfl) contDiffAt_const

private lemma cd_coordX (x y t : ℝ) :
    ContDiffAt ℝ 2 (uncurry3 fun x' _ _ ↦ x') (x, y, t) :=
  contDiffAt_uncurry3_eq (fun _ _ _ ↦ rfl) (contDiffAt_x3 (x, y, t))

private lemma cd_coordT (x y t : ℝ) :
    ContDiffAt ℝ 2 (uncurry3 fun _ _ t' ↦ t') (x, y, t) :=
  contDiffAt_uncurry3_eq (fun _ _ _ ↦ rfl) (contDiffAt_t3 (x, y, t))

private lemma cd_invX {x y t : ℝ} (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (uncurry3 fun x' _ _ ↦ x'⁻¹) (x, y, t) :=
  contDiffAt_uncurry3_eq (fun _ _ _ ↦ rfl) ((contDiffAt_x3 (x, y, t)).inv hx)

private lemma cd_invY {x y t : ℝ} (hy : y ≠ 0) :
    ContDiffAt ℝ 2 (uncurry3 fun _ y' _ ↦ y'⁻¹) (x, y, t) :=
  contDiffAt_uncurry3_eq (fun _ _ _ ↦ rfl) ((contDiffAt_y3 (x, y, t)).inv hy)

private lemma cd_rpowX (c : ℝ) {x y t : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ 2 (uncurry3 fun x' _ _ ↦ x' ^ c) (x, y, t) :=
  contDiffAt_uncurry3_eq (fun _ _ _ ↦ rfl) (contDiffAt_rpow_x3 hx c)

private lemma cd_yDivRpowX (a : ℝ) {x y t : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ 2 (uncurry3 fun x' y' _ ↦ y' / x' ^ a) (x, y, t) :=
  contDiffAt_uncurry3_eq (fun _ _ _ ↦ rfl)
    ((contDiffAt_y3 (x, y, t)).div (contDiffAt_rpow_x3 hx a) (Real.rpow_pos_of_pos hx a).ne')

private lemma cd_tSubLogX {x y t : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ 2 (uncurry3 fun x' _ t' ↦ t' - Real.log x') (x, y, t) :=
  contDiffAt_uncurry3_eq (fun _ _ _ ↦ rfl)
    ((contDiffAt_t3 (x, y, t)).sub ((contDiffAt_x3 (x, y, t)).log hx.ne'))

private lemma cd_ySubLogX {x y t : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ 2 (uncurry3 fun x' y' _ ↦ y' - Real.log x') (x, y, t) :=
  contDiffAt_uncurry3_eq (fun _ _ _ ↦ rfl)
    ((contDiffAt_y3 (x, y, t)).sub ((contDiffAt_x3 (x, y, t)).log hx.ne'))

private lemma partials_const1 (x y t : ℝ) :
    partialX (fun _ _ _ ↦ (1 : ℝ)) x y t = 0 ∧
    partialY (fun _ _ _ ↦ (1 : ℝ)) x y t = 0 ∧
    partialT (fun _ _ _ ↦ (1 : ℝ)) x y t = 0 ∧
    partialXY (fun _ _ _ ↦ (1 : ℝ)) x y t = 0 :=
  ⟨partialX_eq_of_hasDerivAt (hasDerivAt_const x 1),
   partialY_eq_of_hasDerivAt (hasDerivAt_const y 1),
   partialT_eq_of_hasDerivAt (hasDerivAt_const t 1),
   partialXY_eq_zero_of_const (fun _ ↦ partialX_eq_of_hasDerivAt (hasDerivAt_const x 1))⟩

private lemma partials_coordX (x y t : ℝ) :
    partialX (fun x' _ _ ↦ x') x y t = 1 ∧
    partialY (fun x' _ _ ↦ x') x y t = 0 ∧
    partialT (fun x' _ _ ↦ x') x y t = 0 ∧
    partialXY (fun x' _ _ ↦ x') x y t = 0 :=
  ⟨partialX_eq_of_hasDerivAt (hasDerivAt_id' x),
   partialY_eq_of_hasDerivAt (hasDerivAt_const y x),
   partialT_eq_of_hasDerivAt (hasDerivAt_const t x),
   partialXY_eq_zero_of_const (fun _ ↦ partialX_eq_of_hasDerivAt (hasDerivAt_id' x))⟩

private lemma partials_coordT (x y t : ℝ) :
    partialX (fun _ _ t' ↦ t') x y t = 0 ∧
    partialY (fun _ _ t' ↦ t') x y t = 0 ∧
    partialT (fun _ _ t' ↦ t') x y t = 1 ∧
    partialXY (fun _ _ t' ↦ t') x y t = 0 :=
  ⟨partialX_eq_of_hasDerivAt (hasDerivAt_const x t),
   partialY_eq_of_hasDerivAt (hasDerivAt_const y t),
   partialT_eq_of_hasDerivAt (hasDerivAt_id' t),
   partialXY_eq_zero_of_const (fun _ ↦ partialX_eq_of_hasDerivAt (hasDerivAt_const x t))⟩

private lemma partials_invX {x y t : ℝ} (hx : x ≠ 0) :
    partialX (fun x' _ _ ↦ x'⁻¹) x y t = -(x ^ 2)⁻¹ ∧
    partialY (fun x' _ _ ↦ x'⁻¹) x y t = 0 ∧
    partialT (fun x' _ _ ↦ x'⁻¹) x y t = 0 ∧
    partialXY (fun x' _ _ ↦ x'⁻¹) x y t = 0 := by
  have hx' : ∀ y', partialX (fun x' _ _ ↦ x'⁻¹) x y' t = -(x ^ 2)⁻¹ := fun _ ↦ by
    simpa only [neg_div, one_div] using partialX_eq_of_hasDerivAt ((hasDerivAt_id' x).inv hx)
  exact ⟨hx' y, partialY_eq_of_hasDerivAt (hasDerivAt_const y x⁻¹),
    partialT_eq_of_hasDerivAt (hasDerivAt_const t x⁻¹), partialXY_eq_zero_of_const hx'⟩

private lemma partials_invY {x y t : ℝ} (hy : y ≠ 0) :
    partialX (fun _ y' _ ↦ y'⁻¹) x y t = 0 ∧
    partialY (fun _ y' _ ↦ y'⁻¹) x y t = -(y ^ 2)⁻¹ ∧
    partialT (fun _ y' _ ↦ y'⁻¹) x y t = 0 ∧
    partialXY (fun _ y' _ ↦ y'⁻¹) x y t = 0 := by
  have hx' : ∀ y', partialX (fun _ y'' _ ↦ y''⁻¹) x y' t = 0 := fun y' ↦
    partialX_eq_of_hasDerivAt (hasDerivAt_const x y'⁻¹)
  refine ⟨hx' y, ?_, partialT_eq_of_hasDerivAt (hasDerivAt_const t y⁻¹),
    partialXY_eq_zero_of_const hx'⟩
  simpa only [neg_div, one_div] using partialY_eq_of_hasDerivAt ((hasDerivAt_id' y).inv hy)

private lemma partials_rpowX (c : ℝ) {x y t : ℝ} (hx : 0 < x) :
    partialX (fun x' _ _ ↦ x' ^ c) x y t = c * x ^ (c - 1) ∧
    partialY (fun x' _ _ ↦ x' ^ c) x y t = 0 ∧
    partialT (fun x' _ _ ↦ x' ^ c) x y t = 0 ∧
    partialXY (fun x' _ _ ↦ x' ^ c) x y t = 0 := by
  have hx' : ∀ y', partialX (fun x' _ _ ↦ x' ^ c) x y' t = c * x ^ (c - 1) := fun _ ↦
    partialX_eq_of_hasDerivAt (Real.hasDerivAt_rpow_const (Or.inl hx.ne'))
  exact ⟨hx' y, partialY_eq_of_hasDerivAt (hasDerivAt_const y (x ^ c)),
    partialT_eq_of_hasDerivAt (hasDerivAt_const t (x ^ c)), partialXY_eq_zero_of_const hx'⟩

private lemma partials_yDivRpowX (a : ℝ) {x y t : ℝ} (hx : 0 < x) :
    partialX (fun x' y' _ ↦ y' / x' ^ a) x y t = -(y * (a * x ^ (a - 1))) / (x ^ a) ^ 2 ∧
    partialY (fun x' y' _ ↦ y' / x' ^ a) x y t = (x ^ a)⁻¹ ∧
    partialT (fun x' y' _ ↦ y' / x' ^ a) x y t = 0 ∧
    partialXY (fun x' y' _ ↦ y' / x' ^ a) x y t = -(a * x ^ (a - 1)) / (x ^ a) ^ 2 := by
  have hxa : x ^ a ≠ 0 := (Real.rpow_pos_of_pos hx a).ne'
  have hx' : ∀ y', partialX (fun x' y'' _ ↦ y'' / x' ^ a) x y' t =
      -(y' * (a * x ^ (a - 1))) / (x ^ a) ^ 2 := fun y' ↦ by
    have h := (hasDerivAt_const x y').div
      (Real.hasDerivAt_rpow_const (p := a) (Or.inl hx.ne')) hxa
    simpa only [zero_mul, zero_sub] using partialX_eq_of_hasDerivAt h
  refine ⟨hx' y, ?_, partialT_eq_of_hasDerivAt (hasDerivAt_const t (y / x ^ a)), ?_⟩
  · simpa only [one_div] using partialY_eq_of_hasDerivAt ((hasDerivAt_id' y).div_const (x ^ a))
  · have h := (((hasDerivAt_id' y).mul_const (a * x ^ (a - 1))).neg).div_const ((x ^ a) ^ 2)
    simpa only [one_mul] using partialXY_eq_of_hasDerivAt hx' h

private lemma partials_tSubLogX {x y t : ℝ} (hx : 0 < x) :
    partialX (fun x' _ t' ↦ t' - Real.log x') x y t = -x⁻¹ ∧
    partialY (fun x' _ t' ↦ t' - Real.log x') x y t = 0 ∧
    partialT (fun x' _ t' ↦ t' - Real.log x') x y t = 1 ∧
    partialXY (fun x' _ t' ↦ t' - Real.log x') x y t = 0 := by
  have hx' : ∀ y', partialX (fun x' _ t' ↦ t' - Real.log x') x y' t = -x⁻¹ := fun _ ↦ by
    simpa only [zero_sub] using
      partialX_eq_of_hasDerivAt ((hasDerivAt_const x t).sub (Real.hasDerivAt_log hx.ne'))
  refine ⟨hx' y, partialY_eq_of_hasDerivAt (hasDerivAt_const y (t - Real.log x)), ?_,
    partialXY_eq_zero_of_const hx'⟩
  simpa only [sub_zero] using
    partialT_eq_of_hasDerivAt ((hasDerivAt_id' t).sub (hasDerivAt_const t (Real.log x)))

private lemma partials_ySubLogX {x y t : ℝ} (hx : 0 < x) :
    partialX (fun x' y' _ ↦ y' - Real.log x') x y t = -x⁻¹ ∧
    partialY (fun x' y' _ ↦ y' - Real.log x') x y t = 1 ∧
    partialT (fun x' y' _ ↦ y' - Real.log x') x y t = 0 ∧
    partialXY (fun x' y' _ ↦ y' - Real.log x') x y t = 0 := by
  have hx' : ∀ y', partialX (fun x' y'' _ ↦ y'' - Real.log x') x y' t = -x⁻¹ := fun y' ↦ by
    simpa only [zero_sub] using
      partialX_eq_of_hasDerivAt ((hasDerivAt_const x y').sub (Real.hasDerivAt_log hx.ne'))
  refine ⟨hx' y, ?_, partialT_eq_of_hasDerivAt (hasDerivAt_const t (y - Real.log x)),
    partialXY_eq_zero_of_const hx'⟩
  simpa only [sub_zero] using
    partialY_eq_of_hasDerivAt ((hasDerivAt_id' y).sub (hasDerivAt_const y (Real.log x)))

private lemma lift_reduced_solution {op : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ}
    {V : Set (ℝ × ℝ)} {f : ℝ → ℝ → ℝ} {D : Set (ℝ × ℝ × ℝ)}
    {α z w : ℝ → ℝ → ℝ → ℝ} {pref : ℝ → ℝ → ℝ → ℝ}
    (hD : IsOpen D)
    (hα : ∀ p ∈ D, ContDiffAt ℝ 2 (uncurry3 α) p)
    (hz : ∀ p ∈ D, ContDiffAt ℝ 2 (uncurry3 z) p)
    (hw : ∀ p ∈ D, ContDiffAt ℝ 2 (uncurry3 w) p)
    (hred : ∀ x y t, (x, y, t) ∈ D → ContDiffAt ℝ 2 (uncurry2 f) (z x y t, w x y t) →
      ricciFlow2DOp (fun x' y' t' ↦ α x' y' t' * f (z x' y' t') (w x' y' t')) x y t =
        pref x y t * op f (z x y t) (w x y t))
    (hf : IsReducedPDESolution op V f) :
    IsRicciFlow2DSolution
      { p : ℝ × ℝ × ℝ | p ∈ D ∧ (z p.1 p.2.1 p.2.2, w p.1 p.2.1 p.2.2) ∈ V }
      (fun x y t ↦ α x y t * f (z x y t) (w x y t)) := by
  rw [isReducedPDESolution_iff] at hf
  rcases hf with ⟨hVopen, hfcd, hfpde⟩
  rw [isRicciFlow2DSolution_iff]
  have hz_eq : ∀ q : ℝ × ℝ × ℝ, uncurry3 z q = z q.1 q.2.1 q.2.2 := fun ⟨_, _, _⟩ ↦ by simp
  have hw_eq : ∀ q : ℝ × ℝ × ℝ, uncurry3 w q = w q.1 q.2.1 q.2.2 := fun ⟨_, _, _⟩ ↦ by simp
  refine ⟨?_, ?_, ?_⟩
  · rw [isOpen_iff_mem_nhds]
    intro p ⟨hpD, hpV⟩
    have hcont : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ (z q.1 q.2.1 q.2.2, w q.1 q.2.1 q.2.2)) p := by
      have h1 := (hz p hpD).continuousAt.prodMk (hw p hpD).continuousAt
      have heq : (fun q : ℝ × ℝ × ℝ ↦ (uncurry3 z q, uncurry3 w q)) =
          fun q ↦ (z q.1 q.2.1 q.2.2, w q.1 q.2.1 q.2.2) := by
        funext q; simp only [hz_eq, hw_eq]
      rwa [heq] at h1
    exact Filter.inter_mem (hD.mem_nhds hpD) (hcont.preimage_mem_nhds (hVopen.mem_nhds hpV))
  · intro p ⟨hpD, hpV⟩
    have hpair : ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ (uncurry3 z q, uncurry3 w q)) p :=
      (hz p hpD).prodMk (hw p hpD)
    have hpV' : (uncurry3 z p, uncurry3 w p) ∈ V := by rwa [hz_eq, hw_eq]
    have hcomp : ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ uncurry2 f (uncurry3 z q, uncurry3 w q)) p :=
      (hfcd _ hpV').comp p hpair
    have hfun : uncurry3 (fun x y t ↦ α x y t * f (z x y t) (w x y t)) =
        fun q ↦ uncurry3 α q * uncurry2 f (uncurry3 z q, uncurry3 w q) := by
      funext ⟨x, y, t⟩; simp
    rw [hfun]
    exact (hα p hpD).mul hcomp
  · intro ⟨x, y, t⟩ ⟨hpD, hpV⟩
    rw [hred x y t hpD (hfcd _ hpV), hfpde _ hpV, mul_zero]

private lemma ricciFlow2DOp_mul_comp2 {α z w : ℝ → ℝ → ℝ → ℝ} {f : ℝ → ℝ → ℝ} {x y t : ℝ}
    (hα : ContDiffAt ℝ 2 (uncurry3 α) (x, y, t))
    (hz : ContDiffAt ℝ 2 (uncurry3 z) (x, y, t))
    (hw : ContDiffAt ℝ 2 (uncurry3 w) (x, y, t))
    (hf : ContDiffAt ℝ 2 (uncurry2 f) (z x y t, w x y t)) :
    ricciFlow2DOp (fun x' y' t' ↦ α x' y' t' * f (z x' y' t') (w x' y' t')) x y t =
      (α x y t * f (z x y t) (w x y t)) ^ 2 *
        (partialT α x y t * f (z x y t) (w x y t) +
          α x y t * (partialZ f (z x y t) (w x y t) * partialT z x y t +
            partialW f (z x y t) (w x y t) * partialT w x y t)) +
      (partialY α x y t * f (z x y t) (w x y t) +
          α x y t * (partialZ f (z x y t) (w x y t) * partialY z x y t +
            partialW f (z x y t) (w x y t) * partialY w x y t)) *
        (partialX α x y t * f (z x y t) (w x y t) +
          α x y t * (partialZ f (z x y t) (w x y t) * partialX z x y t +
            partialW f (z x y t) (w x y t) * partialX w x y t)) -
      (α x y t * f (z x y t) (w x y t)) *
        (partialXY α x y t * f (z x y t) (w x y t) +
          partialX α x y t * (partialZ f (z x y t) (w x y t) * partialY z x y t +
            partialW f (z x y t) (w x y t) * partialY w x y t) +
          partialY α x y t * (partialZ f (z x y t) (w x y t) * partialX z x y t +
            partialW f (z x y t) (w x y t) * partialX w x y t) +
          α x y t * ((partialZZ f (z x y t) (w x y t) * partialY z x y t +
              partialZW f (z x y t) (w x y t) * partialY w x y t) * partialX z x y t +
            partialZ f (z x y t) (w x y t) * partialXY z x y t +
            (partialZW f (z x y t) (w x y t) * partialY z x y t +
              partialWW f (z x y t) (w x y t) * partialY w x y t) * partialX w x y t +
            partialW f (z x y t) (w x y t) * partialXY w x y t)) := by
  have hαd := hα.differentiableAt (by norm_num)
  have hzd := hz.differentiableAt (by norm_num)
  have hwd := hw.differentiableAt (by norm_num)
  have hfd := hf.differentiableAt (by norm_num)
  rw [ricciFlow2DOp_def, partialT_mul_comp2 hαd hzd hwd hfd, partialY_mul_comp2 hαd hzd hwd hfd,
    partialX_mul_comp2 hαd hzd hwd hfd, partialXY_mul_comp2 hα hz hw hf]

/-! ### Row 1 (`X₁ + X₆`) and Worked Example -/

/-- The three invariants `z = y e^{-x}`, `w = t`, `v = u y` are annihilated by `X₁ + X₆`. -/
theorem table3_row1_invariants (p : ℝ × ℝ × ℝ × ℝ) :
    vfApply (fun q ↦ vfX 0 q + vfX 5 q) (fun q ↦ q.2.1 * Real.exp (-q.1)) p = 0 ∧
    vfApply (fun q ↦ vfX 0 q + vfX 5 q) (fun q ↦ q.2.2.1) p = 0 ∧
    vfApply (fun q ↦ vfX 0 q + vfX 5 q) (fun q ↦ q.2.2.2 * q.2.1) p = 0 := by
  rcases p with ⟨x, y, t, u⟩
  refine ⟨?_, ?_, ?_⟩
  · have h := (hasFDerivAt_coord4y (x, y, t, u)).mul
      ((hasFDerivAt_coord4x (x, y, t, u)).neg.exp)
    rw [vfApply_eq_of_hasFDerivAt h]
    simp [coord4x, coord4y]
    ring
  · rw [vfApply_eq_of_hasFDerivAt (hasFDerivAt_coord4t (x, y, t, u))]
    simp [coord4t]
  · have h := (hasFDerivAt_coord4u (x, y, t, u)).mul (hasFDerivAt_coord4y (x, y, t, u))
    rw [vfApply_eq_of_hasFDerivAt h]
    simp [coord4y, coord4u]
    ring

private lemma cd_row1_z (x y t : ℝ) :
    ContDiffAt ℝ 2 (uncurry3 fun x' y' _ ↦ y' * Real.exp (-x')) (x, y, t) :=
  contDiffAt_uncurry3_eq (fun _ _ _ ↦ rfl)
    ((contDiffAt_y3 (x, y, t)).mul (contDiffAt_x3 (x, y, t)).neg.exp)

private lemma partials_row1_z (x y t : ℝ) :
    partialX (fun x' y' _ ↦ y' * Real.exp (-x')) x y t = -(y * Real.exp (-x)) ∧
    partialY (fun x' y' _ ↦ y' * Real.exp (-x')) x y t = Real.exp (-x) ∧
    partialT (fun x' y' _ ↦ y' * Real.exp (-x')) x y t = 0 ∧
    partialXY (fun x' y' _ ↦ y' * Real.exp (-x')) x y t = -Real.exp (-x) := by
  have hx' : ∀ y', partialX (fun x' y'' _ ↦ y'' * Real.exp (-x')) x y' t =
      -(y' * Real.exp (-x)) := fun y' ↦ by
    simpa only [Pi.neg_apply, mul_neg, mul_one] using
      partialX_eq_of_hasDerivAt (((hasDerivAt_id' x).neg.exp).const_mul y')
  refine ⟨hx' y, ?_, partialT_eq_of_hasDerivAt (hasDerivAt_const t (y * Real.exp (-x))), ?_⟩
  · simpa only [one_mul] using
      partialY_eq_of_hasDerivAt ((hasDerivAt_id' y).mul_const (Real.exp (-x)))
  · have h := ((hasDerivAt_id' y).mul_const (Real.exp (-x))).neg
    simpa only [one_mul] using partialXY_eq_of_hasDerivAt hx' h

/-- Derivative formula `u_t = f_w / y` for the worked example `u(x, y, t) = f(y e^{-x}, t) / y`. -/
theorem workedExample_partialT {f : ℝ → ℝ → ℝ} {x y t : ℝ} (hy : y ≠ 0)
    (hf : ContDiffAt ℝ 2 (uncurry2 f) (y * Real.exp (-x), t)) :
    partialT (fun x' y' t' ↦ f (y' * Real.exp (-x')) t' / y') x y t =
      partialW f (y * Real.exp (-x)) t / y := by
  have hfun : (fun x' y' t' ↦ f (y' * Real.exp (-x')) t' / y') =
      fun x' y' t' ↦ y'⁻¹ * f (y' * Real.exp (-x')) t' := by
    funext x' y' t'; rw [div_eq_inv_mul]
  rw [hfun, partialT_mul_comp2 ((cd_invY hy).differentiableAt (by norm_num))
    ((cd_row1_z x y t).differentiableAt (by norm_num))
    ((cd_coordT x y t).differentiableAt (by norm_num)) (hf.differentiableAt (by norm_num))]
  rcases partials_invY (x := x) (t := t) hy with ⟨_, _, hαt, _⟩
  rcases partials_row1_z x y t with ⟨_, _, hzt, _⟩
  rcases partials_coordT x y t with ⟨_, _, hwt, _⟩
  rw [hαt, hzt, hwt, div_eq_inv_mul]
  ring

/-- Derivative formula `u_x = -f_z e^{-x}` for the worked example
`u(x, y, t) = f(y e^{-x}, t) / y`. -/
theorem workedExample_partialX {f : ℝ → ℝ → ℝ} {x y t : ℝ} (hy : y ≠ 0)
    (hf : ContDiffAt ℝ 2 (uncurry2 f) (y * Real.exp (-x), t)) :
    partialX (fun x' y' t' ↦ f (y' * Real.exp (-x')) t' / y') x y t =
      -partialZ f (y * Real.exp (-x)) t * Real.exp (-x) := by
  have hfun : (fun x' y' t' ↦ f (y' * Real.exp (-x')) t' / y') =
      fun x' y' t' ↦ y'⁻¹ * f (y' * Real.exp (-x')) t' := by
    funext x' y' t'; rw [div_eq_inv_mul]
  rw [hfun, partialX_mul_comp2 ((cd_invY hy).differentiableAt (by norm_num))
    ((cd_row1_z x y t).differentiableAt (by norm_num))
    ((cd_coordT x y t).differentiableAt (by norm_num)) (hf.differentiableAt (by norm_num))]
  rcases partials_invY (x := x) (t := t) hy with ⟨hαx, _, _, _⟩
  rcases partials_row1_z x y t with ⟨hzx, _, _, _⟩
  rcases partials_coordT x y t with ⟨hwx, _, _, _⟩
  rw [hαx, hzx, hwx]
  field_simp [hy]
  ring

/-- Derivative formula `u_y = f_z e^{-x} / y - f / y²` for the worked example
`u(x, y, t) = f(y e^{-x}, t) / y`. -/
theorem workedExample_partialY {f : ℝ → ℝ → ℝ} {x y t : ℝ} (hy : y ≠ 0)
    (hf : ContDiffAt ℝ 2 (uncurry2 f) (y * Real.exp (-x), t)) :
    partialY (fun x' y' t' ↦ f (y' * Real.exp (-x')) t' / y') x y t =
      partialZ f (y * Real.exp (-x)) t * Real.exp (-x) / y -
        f (y * Real.exp (-x)) t / y ^ 2 := by
  have hfun : (fun x' y' t' ↦ f (y' * Real.exp (-x')) t' / y') =
      fun x' y' t' ↦ y'⁻¹ * f (y' * Real.exp (-x')) t' := by
    funext x' y' t'; rw [div_eq_inv_mul]
  rw [hfun, partialY_mul_comp2 ((cd_invY hy).differentiableAt (by norm_num))
    ((cd_row1_z x y t).differentiableAt (by norm_num))
    ((cd_coordT x y t).differentiableAt (by norm_num)) (hf.differentiableAt (by norm_num))]
  rcases partials_invY (x := x) (t := t) hy with ⟨_, hαy, _, _⟩
  rcases partials_row1_z x y t with ⟨_, hzy, _, _⟩
  rcases partials_coordT x y t with ⟨_, hwy, _, _⟩
  rw [hαy, hzy, hwy]
  field_simp [hy]
  ring

/-- Derivative formula `u_{xy} = -e^{-2x} f_{zz}` for the worked example
`u(x, y, t) = f(y e^{-x}, t) / y`. -/
theorem workedExample_partialXY {f : ℝ → ℝ → ℝ} {x y t : ℝ} (hy : y ≠ 0)
    (hf : ContDiffAt ℝ 2 (uncurry2 f) (y * Real.exp (-x), t)) :
    partialXY (fun x' y' t' ↦ f (y' * Real.exp (-x')) t' / y') x y t =
      -Real.exp (-(2 * x)) * partialZZ f (y * Real.exp (-x)) t := by
  have hfun : (fun x' y' t' ↦ f (y' * Real.exp (-x')) t' / y') =
      fun x' y' t' ↦ y'⁻¹ * f (y' * Real.exp (-x')) t' := by
    funext x' y' t'; rw [div_eq_inv_mul]
  rw [hfun, partialXY_mul_comp2 (cd_invY hy) (cd_row1_z x y t) (cd_coordT x y t) hf]
  rcases partials_invY (x := x) (t := t) hy with ⟨hαx, hαy, _, hαxy⟩
  rcases partials_row1_z x y t with ⟨hzx, hzy, _, hzxy⟩
  rcases partials_coordT x y t with ⟨hwx, hwy, _, hwxy⟩
  rw [hαx, hαy, hαxy, hzx, hzy, hzxy, hwx, hwy, hwxy]
  have hexp : Real.exp (-(2 * x)) = Real.exp (-x) * Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]
  field_simp [hy]
  ring

/-- Factored Ricci flow reduction identity for the worked example (Eq. (12), `main.tex:233-235`)
`u(x, y, t) = f(y e^{-x}, t) / y`:
`u² u_t + u_y u_x - u u_{xy} = y⁻³ (f² f_w - z² f_z² + z f f_z + z² f f_{zz})`. -/
theorem workedExample_ricciFlow2DOp {f : ℝ → ℝ → ℝ} {x y t : ℝ} (hy : y ≠ 0)
    (hf : ContDiffAt ℝ 2 (uncurry2 f) (y * Real.exp (-x), t)) :
    ricciFlow2DOp (fun x' y' t' ↦ f (y' * Real.exp (-x')) t' / y') x y t =
      (y ^ 3)⁻¹ * reducedPDE1 f (y * Real.exp (-x)) t := by
  rw [ricciFlow2DOp_def, workedExample_partialT hy hf, workedExample_partialX hy hf,
    workedExample_partialY hy hf, workedExample_partialXY hy hf, reducedPDE1_def]
  have hexp : Real.exp (-(2 * x)) = Real.exp (-x) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hexp]
  field_simp [hy]
  ring

/-- Pointwise factored reduction identity for Table 3, Row 1 (`X₁ + X₆`). -/
theorem table3_row1_reduction {f : ℝ → ℝ → ℝ} {x y t : ℝ} (hy : y ≠ 0)
    (hf : ContDiffAt ℝ 2 (uncurry2 f) (y * Real.exp (-x), t)) :
    ricciFlow2DOp (fun x' y' t' ↦ y'⁻¹ * f (y' * Real.exp (-x')) t') x y t =
      (y ^ 3)⁻¹ * reducedPDE1 f (y * Real.exp (-x)) t := by
  have hfun : (fun x' y' t' ↦ y'⁻¹ * f (y' * Real.exp (-x')) t') =
      fun x' y' t' ↦ f (y' * Real.exp (-x')) t' / y' := by
    funext x' y' t'; rw [div_eq_inv_mul]
  rw [hfun]
  exact workedExample_ricciFlow2DOp hy hf

/-- Lifting theorem for Table 3, Row 1: any `C²` solution of `reducedPDE1` lifts to a `C²`
solution of the 2D Ricci flow PDE via `u(x, y, t) = f(y e^{-x}, t) / y`. -/
theorem table3_row1_solution {V : Set (ℝ × ℝ)} {f : ℝ → ℝ → ℝ}
    (hf : IsReducedPDESolution reducedPDE1 V f) :
    IsRicciFlow2DSolution
      { p : ℝ × ℝ × ℝ | p.2.1 ≠ 0 ∧ (p.2.1 * Real.exp (-p.1), p.2.2) ∈ V }
      (fun x y t ↦ f (y * Real.exp (-x)) t / y) := by
  have hD : IsOpen { p : ℝ × ℝ × ℝ | p.2.1 ≠ 0 } :=
    isOpen_ne.preimage (continuous_fst.comp continuous_snd)
  have hsol := lift_reduced_solution (op := reducedPDE1)
    (D := { p : ℝ × ℝ × ℝ | p.2.1 ≠ 0 })
    (α := fun _ y _ ↦ y⁻¹) (z := fun x y _ ↦ y * Real.exp (-x)) (w := fun _ _ t ↦ t)
    (pref := fun _ y _ ↦ (y ^ 3)⁻¹)
    hD (fun ⟨_, _, _⟩ hp ↦ cd_invY hp) (fun ⟨x, y, t⟩ _ ↦ cd_row1_z x y t)
    (fun ⟨x, y, t⟩ _ ↦ cd_coordT x y t)
    (fun _ _ _ hp hfc ↦ table3_row1_reduction hp hfc) hf
  exact hsol.congr (fun _ _ ↦ (div_eq_inv_mul _ _).symm)

/-! ### Row 2 (`X₂ + X₄`) -/

/-- The three invariants `z = x`, `w = t e^{-y}`, `v = u e^{-y}` are annihilated by `X₂ + X₄`. -/
theorem table3_row2_invariants (p : ℝ × ℝ × ℝ × ℝ) :
    vfApply (fun q ↦ vfX 1 q + vfX 3 q) (fun q ↦ q.1) p = 0 ∧
    vfApply (fun q ↦ vfX 1 q + vfX 3 q) (fun q ↦ q.2.2.1 * Real.exp (-q.2.1)) p = 0 ∧
    vfApply (fun q ↦ vfX 1 q + vfX 3 q) (fun q ↦ q.2.2.2 * Real.exp (-q.2.1)) p = 0 := by
  rcases p with ⟨x, y, t, u⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [vfApply_eq_of_hasFDerivAt (hasFDerivAt_coord4x (x, y, t, u))]
    simp [coord4x]
  · have h := (hasFDerivAt_coord4t (x, y, t, u)).mul
      ((hasFDerivAt_coord4y (x, y, t, u)).neg.exp)
    rw [vfApply_eq_of_hasFDerivAt h]
    simp [coord4y, coord4t]
    ring
  · have h := (hasFDerivAt_coord4u (x, y, t, u)).mul
      ((hasFDerivAt_coord4y (x, y, t, u)).neg.exp)
    rw [vfApply_eq_of_hasFDerivAt h]
    simp [coord4y, coord4u]
    ring

private lemma cd_row2_alpha (x y t : ℝ) :
    ContDiffAt ℝ 2 (uncurry3 fun _ y' _ ↦ Real.exp y') (x, y, t) :=
  contDiffAt_uncurry3_eq (fun _ _ _ ↦ rfl) (contDiffAt_y3 (x, y, t)).exp

private lemma cd_row2_w (x y t : ℝ) :
    ContDiffAt ℝ 2 (uncurry3 fun _ y' t' ↦ t' * Real.exp (-y')) (x, y, t) :=
  contDiffAt_uncurry3_eq (fun _ _ _ ↦ rfl)
    ((contDiffAt_t3 (x, y, t)).mul (contDiffAt_y3 (x, y, t)).neg.exp)

/-- Pointwise factored reduction identity for Table 3, Row 2 (`X₂ + X₄`). -/
theorem table3_row2_reduction {f : ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ 2 (uncurry2 f) (x, t * Real.exp (-y))) :
    ricciFlow2DOp (fun x' y' t' ↦ Real.exp y' * f x' (t' * Real.exp (-y'))) x y t =
      Real.exp (2 * y) * reducedPDE2 f x (t * Real.exp (-y)) := by
  have hα := cd_row2_alpha x y t
  have hz := cd_coordX x y t
  have hw := cd_row2_w x y t
  rw [ricciFlow2DOp_mul_comp2 hα hz hw hf, reducedPDE2_def]
  have hαx : ∀ y', partialX (fun _ y'' _ ↦ Real.exp y'') x y' t = 0 := fun y' ↦
    partialX_eq_of_hasDerivAt (hasDerivAt_const x (Real.exp y'))
  have hαy : partialY (fun _ y' _ ↦ Real.exp y') x y t = Real.exp y :=
    partialY_eq_of_hasDerivAt (Real.hasDerivAt_exp y)
  have hαt : partialT (fun _ y' _ ↦ Real.exp y') x y t = 0 :=
    partialT_eq_of_hasDerivAt (hasDerivAt_const t (Real.exp y))
  have hαxy : partialXY (fun _ y' _ ↦ Real.exp y') x y t = 0 :=
    partialXY_eq_zero_of_const hαx
  rcases partials_coordX x y t with ⟨hzx, hzy, hzt, hzxy⟩
  have hwx : ∀ y', partialX (fun _ y'' t' ↦ t' * Real.exp (-y'')) x y' t = 0 := fun y' ↦
    partialX_eq_of_hasDerivAt (hasDerivAt_const x (t * Real.exp (-y')))
  have hwy : partialY (fun _ y' t' ↦ t' * Real.exp (-y')) x y t = -(t * Real.exp (-y)) := by
    simpa only [Pi.neg_apply, mul_neg, mul_one] using
      partialY_eq_of_hasDerivAt (((hasDerivAt_id' y).neg.exp).const_mul t)
  have hwt : partialT (fun _ y' t' ↦ t' * Real.exp (-y')) x y t = Real.exp (-y) := by
    simpa only [one_mul] using
      partialT_eq_of_hasDerivAt ((hasDerivAt_id' t).mul_const (Real.exp (-y)))
  have hwxy : partialXY (fun _ y' t' ↦ t' * Real.exp (-y')) x y t = 0 :=
    partialXY_eq_zero_of_const hwx
  rw [hαx y, hαy, hαt, hαxy, hzx, hzy, hzt, hzxy, hwx y, hwy, hwt, hwxy]
  have h1 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2 : Real.exp y ^ 2 = Real.exp (2 * y) := by rw [sq, ← Real.exp_add]; congr 1; ring
  rw [← h2]
  linear_combination (Real.exp y) ^ 2 * (f x (t * Real.exp (-y))) ^ 2 *
    partialW f x (t * Real.exp (-y)) * h1

/-- Lifting theorem for Table 3, Row 2: any `C²` solution of `reducedPDE2` lifts to a `C²`
solution of the 2D Ricci flow PDE via `u(x, y, t) = e^y f(x, t e^{-y})`. -/
theorem table3_row2_solution {V : Set (ℝ × ℝ)} {f : ℝ → ℝ → ℝ}
    (hf : IsReducedPDESolution reducedPDE2 V f) :
    IsRicciFlow2DSolution
      { p : ℝ × ℝ × ℝ | (p.1, p.2.2 * Real.exp (-p.2.1)) ∈ V }
      (fun x y t ↦ Real.exp y * f x (t * Real.exp (-y))) := by
  have hsol := lift_reduced_solution (op := reducedPDE2) (D := Set.univ)
    (α := fun _ y _ ↦ Real.exp y) (z := fun x _ _ ↦ x) (w := fun _ y t ↦ t * Real.exp (-y))
    (pref := fun _ y _ ↦ Real.exp (2 * y))
    isOpen_univ (fun ⟨x, y, t⟩ _ ↦ cd_row2_alpha x y t) (fun ⟨x, y, t⟩ _ ↦ cd_coordX x y t)
    (fun ⟨x, y, t⟩ _ ↦ cd_row2_w x y t) (fun _ _ _ _ hfc ↦ table3_row2_reduction hfc) hf
  simpa only [Set.mem_univ, true_and] using hsol

/-! ### Row 3 (`X₃ + X₅ + a X₆`) -/

/-- The three invariants `z = y / x^a`, `w = t - ln x`, `v = u x^{a+1}` are annihilated by
`X₃ + X₅ + a X₆` on `x > 0`. -/
theorem table3_row3_invariants (a : ℝ) {p : ℝ × ℝ × ℝ × ℝ} (hx : 0 < p.1) :
    vfApply (fun q ↦ vfX 2 q + vfX 4 q + a • vfX 5 q) (fun q ↦ q.2.1 / q.1 ^ a) p = 0 ∧
    vfApply (fun q ↦ vfX 2 q + vfX 4 q + a • vfX 5 q) (fun q ↦ q.2.2.1 - Real.log q.1) p = 0 ∧
    vfApply (fun q ↦ vfX 2 q + vfX 4 q + a • vfX 5 q) (fun q ↦ q.2.2.2 * q.1 ^ (a + 1)) p = 0 := by
  rcases p with ⟨x, y, t, u⟩
  dsimp only at hx
  have hxne : x ≠ 0 := hx.ne'
  have hxa : x ^ a ≠ 0 := (Real.rpow_pos_of_pos hx a).ne'
  refine ⟨?_, ?_, ?_⟩
  · have hpow : x ^ (a - 1) * x = x ^ a := by
      rw [← Real.rpow_add_one hxne]; congr 1; ring
    rw [vfApply_eq_of_hasFDerivAt (hasFDerivAt_div_y_rpow hx a)]
    simp only [neg_smul, smul_neg, Fin.isValue, vfX_2, vfX_4, Prod.mk_add_mk, zero_add, add_zero,
      vfX_5, Prod.smul_mk, smul_eq_mul, mul_zero, mul_neg, add_apply, neg_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd']
    field_simp [hxa]
    linear_combination -a * y * hpow
  · have h := (hasFDerivAt_coord4t (x, y, t, u)).sub ((hasFDerivAt_coord4x (x, y, t, u)).log hxne)
    rw [vfApply_eq_of_hasFDerivAt h]
    simp [coord4x, coord4t]
    field_simp [hxne]
    ring
  · have h := (hasFDerivAt_coord4u (x, y, t, u)).mul (hasFDerivAt_rpow_coord4x hx (a + 1))
    rw [vfApply_eq_of_hasFDerivAt h]
    simp [coord4x, coord4u, Real.rpow_add_one hxne]
    ring

private lemma rpow_identities_row34 (a : ℝ) {x : ℝ} (hx : 0 < x) :
    x ^ (-(a + 1)) = (x ^ a * x)⁻¹ ∧
    x ^ (-(a + 1) - 1) = (x ^ a * x ^ 2)⁻¹ ∧
    x ^ (a - 1) = x ^ a * x⁻¹ ∧
    x ^ (-(3 * a + 3)) = ((x ^ a) ^ 3 * x ^ 3)⁻¹ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Real.rpow_neg hx.le, Real.rpow_add_one hx.ne']
  · have he : -(a + 1) - 1 = -(a + 2) := by ring
    rw [he, Real.rpow_neg hx.le, Real.rpow_add hx, Real.rpow_two]
  · rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_neg_one]
  · rw [Real.rpow_neg hx.le, Real.rpow_add hx,
      show (3 : ℝ) * a = a * (3 : ℕ) by norm_num; ring,
      Real.rpow_mul_natCast hx.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]

/-- Pointwise factored reduction identity for Table 3, Row 3 (`X₃ + X₅ + a X₆`) on `x > 0`. -/
theorem table3_row3_reduction (a : ℝ) {f : ℝ → ℝ → ℝ} {x y t : ℝ} (hx : 0 < x)
    (hf : ContDiffAt ℝ 2 (uncurry2 f) (y / x ^ a, t - Real.log x)) :
    ricciFlow2DOp (fun x' y' t' ↦ x' ^ (-(a + 1)) * f (y' / x' ^ a) (t' - Real.log x')) x y t =
      x ^ (-(3 * a + 3)) * reducedPDE3 a f (y / x ^ a) (t - Real.log x) := by
  have hα := cd_rpowX (-(a + 1)) (y := y) (t := t) hx
  have hz := cd_yDivRpowX a (y := y) (t := t) hx
  have hw := cd_tSubLogX (y := y) (t := t) hx
  have hxa : x ^ a ≠ 0 := (Real.rpow_pos_of_pos hx a).ne'
  rw [ricciFlow2DOp_mul_comp2 hα hz hw hf, reducedPDE3_def]
  rcases partials_rpowX (-(a + 1)) (y := y) (t := t) hx with ⟨hαx, hαy, hαt, hαxy⟩
  rcases partials_yDivRpowX a (y := y) (t := t) hx with ⟨hzx, hzy, hzt, hzxy⟩
  rcases partials_tSubLogX (y := y) (t := t) hx with ⟨hwx, hwy, hwt, hwxy⟩
  rcases rpow_identities_row34 a hx with ⟨hp1, hp2, hp3, hp4⟩
  rw [hαx, hαy, hαt, hαxy, hzx, hzy, hzt, hzxy, hwx, hwy, hwt, hwxy, hp1, hp2, hp3, hp4]
  field_simp [hx.ne', hxa]
  ring

/-- Lifting theorem for Table 3, Row 3: any `C²` solution of `reducedPDE3 a` lifts to a `C²`
solution of the 2D Ricci flow PDE via `u(x, y, t) = x^{-(a+1)} f(y / x^a, t - ln x)`. -/
theorem table3_row3_solution (a : ℝ) {V : Set (ℝ × ℝ)} {f : ℝ → ℝ → ℝ}
    (hf : IsReducedPDESolution (reducedPDE3 a) V f) :
    IsRicciFlow2DSolution
      { p : ℝ × ℝ × ℝ | 0 < p.1 ∧ (p.2.1 / p.1 ^ a, p.2.2 - Real.log p.1) ∈ V }
      (fun x y t ↦ x ^ (-(a + 1)) * f (y / x ^ a) (t - Real.log x)) := by
  have hD : IsOpen { p : ℝ × ℝ × ℝ | 0 < p.1 } := isOpen_lt continuous_const continuous_fst
  exact lift_reduced_solution (op := reducedPDE3 a) (D := { p : ℝ × ℝ × ℝ | 0 < p.1 })
    (α := fun x _ _ ↦ x ^ (-(a + 1))) (z := fun x y _ ↦ y / x ^ a)
    (w := fun x _ t ↦ t - Real.log x) (pref := fun x _ _ ↦ x ^ (-(3 * a + 3)))
    hD (fun ⟨_, _, _⟩ hp ↦ cd_rpowX (-(a + 1)) hp) (fun ⟨_, _, _⟩ hp ↦ cd_yDivRpowX a hp)
    (fun ⟨_, _, _⟩ hp ↦ cd_tSubLogX hp) (fun _ _ _ hp hfc ↦ table3_row3_reduction a hp hfc) hf

/-! ### Row 4 (`X₅ + a X₆`) -/

/-- The three invariants `z = y / x^a`, `w = t`, `v = u x^{a+1}` are annihilated by `X₅ + a X₆`
on `x > 0`. -/
theorem table3_row4_invariants (a : ℝ) {p : ℝ × ℝ × ℝ × ℝ} (hx : 0 < p.1) :
    vfApply (fun q ↦ vfX 4 q + a • vfX 5 q) (fun q ↦ q.2.1 / q.1 ^ a) p = 0 ∧
    vfApply (fun q ↦ vfX 4 q + a • vfX 5 q) (fun q ↦ q.2.2.1) p = 0 ∧
    vfApply (fun q ↦ vfX 4 q + a • vfX 5 q) (fun q ↦ q.2.2.2 * q.1 ^ (a + 1)) p = 0 := by
  rcases p with ⟨x, y, t, u⟩
  dsimp only at hx
  have hxne : x ≠ 0 := hx.ne'
  have hxa : x ^ a ≠ 0 := (Real.rpow_pos_of_pos hx a).ne'
  refine ⟨?_, ?_, ?_⟩
  · have hpow : x ^ (a - 1) * x = x ^ a := by
      rw [← Real.rpow_add_one hxne]; congr 1; ring
    rw [vfApply_eq_of_hasFDerivAt (hasFDerivAt_div_y_rpow hx a)]
    simp only [neg_smul, smul_neg, Fin.isValue, vfX_4, vfX_5, Prod.smul_mk, smul_eq_mul, mul_zero,
      mul_neg, Prod.mk_add_mk, add_zero, zero_add, add_apply, neg_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd']
    field_simp [hxa]
    linear_combination -a * y * hpow
  · rw [vfApply_eq_of_hasFDerivAt (hasFDerivAt_coord4t (x, y, t, u))]
    simp [coord4t]
  · have h := (hasFDerivAt_coord4u (x, y, t, u)).mul (hasFDerivAt_rpow_coord4x hx (a + 1))
    rw [vfApply_eq_of_hasFDerivAt h]
    simp [coord4x, coord4u, Real.rpow_add_one hxne]
    ring

/-- Pointwise factored reduction identity for Table 3, Row 4 (`X₅ + a X₆`) on `x > 0`. -/
theorem table3_row4_reduction (a : ℝ) {f : ℝ → ℝ → ℝ} {x y t : ℝ} (hx : 0 < x)
    (hf : ContDiffAt ℝ 2 (uncurry2 f) (y / x ^ a, t)) :
    ricciFlow2DOp (fun x' y' t' ↦ x' ^ (-(a + 1)) * f (y' / x' ^ a) t') x y t =
      x ^ (-(3 * a + 3)) * reducedPDE4 a f (y / x ^ a) t := by
  have hα := cd_rpowX (-(a + 1)) (y := y) (t := t) hx
  have hz := cd_yDivRpowX a (y := y) (t := t) hx
  have hw := cd_coordT x y t
  have hxa : x ^ a ≠ 0 := (Real.rpow_pos_of_pos hx a).ne'
  rw [ricciFlow2DOp_mul_comp2 hα hz hw hf, reducedPDE4_def]
  rcases partials_rpowX (-(a + 1)) (y := y) (t := t) hx with ⟨hαx, hαy, hαt, hαxy⟩
  rcases partials_yDivRpowX a (y := y) (t := t) hx with ⟨hzx, hzy, hzt, hzxy⟩
  rcases partials_coordT x y t with ⟨hwx, hwy, hwt, hwxy⟩
  rcases rpow_identities_row34 a hx with ⟨hp1, hp2, hp3, hp4⟩
  rw [hαx, hαy, hαt, hαxy, hzx, hzy, hzt, hzxy, hwx, hwy, hwt, hwxy, hp1, hp2, hp3, hp4]
  field_simp [hx.ne', hxa]
  ring

/-- Lifting theorem for Table 3, Row 4: any `C²` solution of `reducedPDE4 a` lifts to a `C²`
solution of the 2D Ricci flow PDE via `u(x, y, t) = x^{-(a+1)} f(y / x^a, t)`. -/
theorem table3_row4_solution (a : ℝ) {V : Set (ℝ × ℝ)} {f : ℝ → ℝ → ℝ}
    (hf : IsReducedPDESolution (reducedPDE4 a) V f) :
    IsRicciFlow2DSolution
      { p : ℝ × ℝ × ℝ | 0 < p.1 ∧ (p.2.1 / p.1 ^ a, p.2.2) ∈ V }
      (fun x y t ↦ x ^ (-(a + 1)) * f (y / x ^ a) t) := by
  have hD : IsOpen { p : ℝ × ℝ × ℝ | 0 < p.1 } := isOpen_lt continuous_const continuous_fst
  exact lift_reduced_solution (op := reducedPDE4 a) (D := { p : ℝ × ℝ × ℝ | 0 < p.1 })
    (α := fun x _ _ ↦ x ^ (-(a + 1))) (z := fun x y _ ↦ y / x ^ a) (w := fun _ _ t ↦ t)
    (pref := fun x _ _ ↦ x ^ (-(3 * a + 3)))
    hD (fun ⟨_, _, _⟩ hp ↦ cd_rpowX (-(a + 1)) hp) (fun ⟨_, _, _⟩ hp ↦ cd_yDivRpowX a hp)
    (fun ⟨x, y, t⟩ _ ↦ cd_coordT x y t) (fun _ _ _ hp hfc ↦ table3_row4_reduction a hp hfc) hf

/-! ### Row 5 (`X₂ + X₃ + X₅`) -/

/-- The three invariants `z = y - ln x`, `w = t - ln x`, `v = u x` are annihilated by
`X₂ + X₃ + X₅` on `x > 0`. -/
theorem table3_row5_invariants {p : ℝ × ℝ × ℝ × ℝ} (hx : 0 < p.1) :
    vfApply (fun q ↦ vfX 1 q + vfX 2 q + vfX 4 q) (fun q ↦ q.2.1 - Real.log q.1) p = 0 ∧
    vfApply (fun q ↦ vfX 1 q + vfX 2 q + vfX 4 q) (fun q ↦ q.2.2.1 - Real.log q.1) p = 0 ∧
    vfApply (fun q ↦ vfX 1 q + vfX 2 q + vfX 4 q) (fun q ↦ q.2.2.2 * q.1) p = 0 := by
  rcases p with ⟨x, y, t, u⟩
  dsimp only at hx
  have hxne : x ≠ 0 := hx.ne'
  refine ⟨?_, ?_, ?_⟩
  · have h := (hasFDerivAt_coord4y (x, y, t, u)).sub ((hasFDerivAt_coord4x (x, y, t, u)).log hxne)
    rw [vfApply_eq_of_hasFDerivAt h]
    simp [coord4x, coord4y]
    field_simp [hxne]
    ring
  · have h := (hasFDerivAt_coord4t (x, y, t, u)).sub ((hasFDerivAt_coord4x (x, y, t, u)).log hxne)
    rw [vfApply_eq_of_hasFDerivAt h]
    simp [coord4x, coord4t]
    field_simp [hxne]
    ring
  · have h := (hasFDerivAt_coord4u (x, y, t, u)).mul (hasFDerivAt_coord4x (x, y, t, u))
    rw [vfApply_eq_of_hasFDerivAt h]
    simp [coord4x, coord4u]
    ring

/-- Pointwise factored reduction identity for Table 3, Row 5 (`X₂ + X₃ + X₅`) on `x > 0`. -/
theorem table3_row5_reduction {f : ℝ → ℝ → ℝ} {x y t : ℝ} (hx : 0 < x)
    (hf : ContDiffAt ℝ 2 (uncurry2 f) (y - Real.log x, t - Real.log x)) :
    ricciFlow2DOp (fun x' y' t' ↦ x'⁻¹ * f (y' - Real.log x') (t' - Real.log x')) x y t =
      (x ^ 3)⁻¹ * reducedPDE5 f (y - Real.log x) (t - Real.log x) := by
  have hα := cd_invX (y := y) (t := t) hx.ne'
  have hz := cd_ySubLogX (y := y) (t := t) hx
  have hw := cd_tSubLogX (y := y) (t := t) hx
  rw [ricciFlow2DOp_mul_comp2 hα hz hw hf, reducedPDE5_def]
  rcases partials_invX (y := y) (t := t) hx.ne' with ⟨hαx, hαy, hαt, hαxy⟩
  rcases partials_ySubLogX (y := y) (t := t) hx with ⟨hzx, hzy, hzt, hzxy⟩
  rcases partials_tSubLogX (y := y) (t := t) hx with ⟨hwx, hwy, hwt, hwxy⟩
  rw [hαx, hαy, hαt, hαxy, hzx, hzy, hzt, hzxy, hwx, hwy, hwt, hwxy]
  field_simp [hx.ne']
  ring

/-- Lifting theorem for Table 3, Row 5: any `C²` solution of `reducedPDE5` lifts to a `C²`
solution of the 2D Ricci flow PDE via `u(x, y, t) = x⁻¹ f(y - ln x, t - ln x)`. -/
theorem table3_row5_solution {V : Set (ℝ × ℝ)} {f : ℝ → ℝ → ℝ}
    (hf : IsReducedPDESolution reducedPDE5 V f) :
    IsRicciFlow2DSolution
      { p : ℝ × ℝ × ℝ | 0 < p.1 ∧ (p.2.1 - Real.log p.1, p.2.2 - Real.log p.1) ∈ V }
      (fun x y t ↦ x⁻¹ * f (y - Real.log x) (t - Real.log x)) := by
  have hD : IsOpen { p : ℝ × ℝ × ℝ | 0 < p.1 } := isOpen_lt continuous_const continuous_fst
  exact lift_reduced_solution (op := reducedPDE5) (D := { p : ℝ × ℝ × ℝ | 0 < p.1 })
    (α := fun x _ _ ↦ x⁻¹) (z := fun x y _ ↦ y - Real.log x)
    (w := fun x _ t ↦ t - Real.log x) (pref := fun x _ _ ↦ (x ^ 3)⁻¹)
    hD (fun ⟨_, _, _⟩ hp ↦ cd_invX hp.ne') (fun ⟨_, _, _⟩ hp ↦ cd_ySubLogX hp)
    (fun ⟨_, _, _⟩ hp ↦ cd_tSubLogX hp) (fun _ _ _ hp hfc ↦ table3_row5_reduction hp hfc) hf

/-! ### Row 6 (`X₂ + X₅`) -/

/-- The three invariants `z = y - ln x`, `w = t`, `v = u x` are annihilated by `X₂ + X₅`
on `x > 0`. -/
theorem table3_row6_invariants {p : ℝ × ℝ × ℝ × ℝ} (hx : 0 < p.1) :
    vfApply (fun q ↦ vfX 1 q + vfX 4 q) (fun q ↦ q.2.1 - Real.log q.1) p = 0 ∧
    vfApply (fun q ↦ vfX 1 q + vfX 4 q) (fun q ↦ q.2.2.1) p = 0 ∧
    vfApply (fun q ↦ vfX 1 q + vfX 4 q) (fun q ↦ q.2.2.2 * q.1) p = 0 := by
  rcases p with ⟨x, y, t, u⟩
  dsimp only at hx
  have hxne : x ≠ 0 := hx.ne'
  refine ⟨?_, ?_, ?_⟩
  · have h := (hasFDerivAt_coord4y (x, y, t, u)).sub ((hasFDerivAt_coord4x (x, y, t, u)).log hxne)
    rw [vfApply_eq_of_hasFDerivAt h]
    simp [coord4x, coord4y]
    field_simp [hxne]
    ring
  · rw [vfApply_eq_of_hasFDerivAt (hasFDerivAt_coord4t (x, y, t, u))]
    simp [coord4t]
  · have h := (hasFDerivAt_coord4u (x, y, t, u)).mul (hasFDerivAt_coord4x (x, y, t, u))
    rw [vfApply_eq_of_hasFDerivAt h]
    simp [coord4x, coord4u]
    ring

/-- Pointwise factored reduction identity for Table 3, Row 6 (`X₂ + X₅`) on `x > 0`. -/
theorem table3_row6_reduction {f : ℝ → ℝ → ℝ} {x y t : ℝ} (hx : 0 < x)
    (hf : ContDiffAt ℝ 2 (uncurry2 f) (y - Real.log x, t)) :
    ricciFlow2DOp (fun x' y' t' ↦ x'⁻¹ * f (y' - Real.log x') t') x y t =
      (x ^ 3)⁻¹ * reducedPDE6 f (y - Real.log x) t := by
  have hα := cd_invX (y := y) (t := t) hx.ne'
  have hz := cd_ySubLogX (y := y) (t := t) hx
  have hw := cd_coordT x y t
  rw [ricciFlow2DOp_mul_comp2 hα hz hw hf, reducedPDE6_def]
  rcases partials_invX (y := y) (t := t) hx.ne' with ⟨hαx, hαy, hαt, hαxy⟩
  rcases partials_ySubLogX (y := y) (t := t) hx with ⟨hzx, hzy, hzt, hzxy⟩
  rcases partials_coordT x y t with ⟨hwx, hwy, hwt, hwxy⟩
  rw [hαx, hαy, hαt, hαxy, hzx, hzy, hzt, hzxy, hwx, hwy, hwt, hwxy]
  field_simp [hx.ne']
  ring

/-- Lifting theorem for Table 3, Row 6: any `C²` solution of `reducedPDE6` lifts to a `C²`
solution of the 2D Ricci flow PDE via `u(x, y, t) = x⁻¹ f(y - ln x, t)`. -/
theorem table3_row6_solution {V : Set (ℝ × ℝ)} {f : ℝ → ℝ → ℝ}
    (hf : IsReducedPDESolution reducedPDE6 V f) :
    IsRicciFlow2DSolution
      { p : ℝ × ℝ × ℝ | 0 < p.1 ∧ (p.2.1 - Real.log p.1, p.2.2) ∈ V }
      (fun x y t ↦ x⁻¹ * f (y - Real.log x) t) := by
  have hD : IsOpen { p : ℝ × ℝ × ℝ | 0 < p.1 } := isOpen_lt continuous_const continuous_fst
  exact lift_reduced_solution (op := reducedPDE6) (D := { p : ℝ × ℝ × ℝ | 0 < p.1 })
    (α := fun x _ _ ↦ x⁻¹) (z := fun x y _ ↦ y - Real.log x) (w := fun _ _ t ↦ t)
    (pref := fun x _ _ ↦ (x ^ 3)⁻¹)
    hD (fun ⟨_, _, _⟩ hp ↦ cd_invX hp.ne') (fun ⟨_, _, _⟩ hp ↦ cd_ySubLogX hp)
    (fun ⟨x, y, t⟩ _ ↦ cd_coordT x y t) (fun _ _ _ hp hfc ↦ table3_row6_reduction hp hfc) hf

/-! ### Row 7 (`-X₃ + X₆`) -/

/-- The three invariants `z = x`, `w = t + ln y`, `v = u y` are annihilated by `-X₃ + X₆`
on `y > 0`. -/
theorem table3_row7_invariants {p : ℝ × ℝ × ℝ × ℝ} (hy : 0 < p.2.1) :
    vfApply (fun q ↦ -vfX 2 q + vfX 5 q) (fun q ↦ q.1) p = 0 ∧
    vfApply (fun q ↦ -vfX 2 q + vfX 5 q) (fun q ↦ q.2.2.1 + Real.log q.2.1) p = 0 ∧
    vfApply (fun q ↦ -vfX 2 q + vfX 5 q) (fun q ↦ q.2.2.2 * q.2.1) p = 0 := by
  rcases p with ⟨x, y, t, u⟩
  dsimp only at hy
  have hyne : y ≠ 0 := hy.ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [vfApply_eq_of_hasFDerivAt (hasFDerivAt_coord4x (x, y, t, u))]
    simp [coord4x]
  · have h := (hasFDerivAt_coord4t (x, y, t, u)).add ((hasFDerivAt_coord4y (x, y, t, u)).log hyne)
    rw [vfApply_eq_of_hasFDerivAt h]
    simp [coord4y, coord4t]
    field_simp [hyne]
    ring
  · have h := (hasFDerivAt_coord4u (x, y, t, u)).mul (hasFDerivAt_coord4y (x, y, t, u))
    rw [vfApply_eq_of_hasFDerivAt h]
    simp [coord4y, coord4u]
    ring

private lemma cd_row7_w {x y t : ℝ} (hy : 0 < y) :
    ContDiffAt ℝ 2 (uncurry3 fun _ y' t' ↦ t' + Real.log y') (x, y, t) :=
  contDiffAt_uncurry3_eq (fun _ _ _ ↦ rfl)
    ((contDiffAt_t3 (x, y, t)).add ((contDiffAt_y3 (x, y, t)).log hy.ne'))

/-- Pointwise factored reduction identity for Table 3, Row 7 (`-X₃ + X₆`) on `y > 0`. -/
theorem table3_row7_reduction {f : ℝ → ℝ → ℝ} {x y t : ℝ} (hy : 0 < y)
    (hf : ContDiffAt ℝ 2 (uncurry2 f) (x, t + Real.log y)) :
    ricciFlow2DOp (fun x' y' t' ↦ y'⁻¹ * f x' (t' + Real.log y')) x y t =
      (y ^ 3)⁻¹ * reducedPDE7 f x (t + Real.log y) := by
  have hyne : y ≠ 0 := hy.ne'
  have hα := cd_invY (x := x) (t := t) hyne
  have hz := cd_coordX x y t
  have hw := cd_row7_w (x := x) (t := t) hy
  rw [ricciFlow2DOp_mul_comp2 hα hz hw hf, reducedPDE7_def]
  rcases partials_invY (x := x) (t := t) hyne with ⟨hαx, hαy, hαt, hαxy⟩
  rcases partials_coordX x y t with ⟨hzx, hzy, hzt, hzxy⟩
  have hwx : ∀ y', partialX (fun _ y'' t' ↦ t' + Real.log y'') x y' t = 0 := fun y' ↦
    partialX_eq_of_hasDerivAt (hasDerivAt_const x (t + Real.log y'))
  have hwy : partialY (fun _ y' t' ↦ t' + Real.log y') x y t = y⁻¹ := by
    simpa only [zero_add] using
      partialY_eq_of_hasDerivAt ((hasDerivAt_const y t).add (Real.hasDerivAt_log hyne))
  have hwt : partialT (fun _ y' t' ↦ t' + Real.log y') x y t = 1 := by
    simpa only [add_zero] using
      partialT_eq_of_hasDerivAt ((hasDerivAt_id' t).add (hasDerivAt_const t (Real.log y)))
  have hwxy : partialXY (fun _ y' t' ↦ t' + Real.log y') x y t = 0 :=
    partialXY_eq_zero_of_const hwx
  rw [hαx, hαy, hαt, hαxy, hzx, hzy, hzt, hzxy, hwx y, hwy, hwt, hwxy]
  field_simp [hyne]
  ring

/-- Lifting theorem for Table 3, Row 7: any `C²` solution of `reducedPDE7` lifts to a `C²`
solution of the 2D Ricci flow PDE via `u(x, y, t) = y⁻¹ f(x, t + ln y)`. -/
theorem table3_row7_solution {V : Set (ℝ × ℝ)} {f : ℝ → ℝ → ℝ}
    (hf : IsReducedPDESolution reducedPDE7 V f) :
    IsRicciFlow2DSolution
      { p : ℝ × ℝ × ℝ | 0 < p.2.1 ∧ (p.1, p.2.2 + Real.log p.2.1) ∈ V }
      (fun x y t ↦ y⁻¹ * f x (t + Real.log y)) := by
  have hD : IsOpen { p : ℝ × ℝ × ℝ | 0 < p.2.1 } :=
    isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
  exact lift_reduced_solution (op := reducedPDE7) (D := { p : ℝ × ℝ × ℝ | 0 < p.2.1 })
    (α := fun _ y _ ↦ y⁻¹) (z := fun x _ _ ↦ x) (w := fun _ y t ↦ t + Real.log y)
    (pref := fun _ y _ ↦ (y ^ 3)⁻¹)
    hD (fun ⟨_, _, _⟩ hp ↦ cd_invY hp.ne') (fun ⟨x, y, t⟩ _ ↦ cd_coordX x y t)
    (fun ⟨_, _, _⟩ hp ↦ cd_row7_w hp) (fun _ _ _ hp hfc ↦ table3_row7_reduction hp hfc) hf

/-! ### Row 8 (`X₁ + a X₂`) -/

/-- The three invariants `z = y - a x`, `w = t`, `v = u` are annihilated by `X₁ + a X₂`. -/
theorem table3_row8_invariants (a : ℝ) (p : ℝ × ℝ × ℝ × ℝ) :
    vfApply (fun q ↦ vfX 0 q + a • vfX 1 q) (fun q ↦ q.2.1 - a * q.1) p = 0 ∧
    vfApply (fun q ↦ vfX 0 q + a • vfX 1 q) (fun q ↦ q.2.2.1) p = 0 ∧
    vfApply (fun q ↦ vfX 0 q + a • vfX 1 q) (fun q ↦ q.2.2.2) p = 0 := by
  rcases p with ⟨x, y, t, u⟩
  refine ⟨?_, ?_, ?_⟩
  · have h := (hasFDerivAt_coord4y (x, y, t, u)).sub
      ((hasFDerivAt_coord4x (x, y, t, u)).const_mul a)
    rw [vfApply_eq_of_hasFDerivAt h]
    simp [coord4x, coord4y]
  · rw [vfApply_eq_of_hasFDerivAt (hasFDerivAt_coord4t (x, y, t, u))]
    simp [coord4t]
  · rw [vfApply_eq_of_hasFDerivAt (hasFDerivAt_coord4u (x, y, t, u))]
    simp [coord4u]

private lemma cd_row8_z (a x y t : ℝ) :
    ContDiffAt ℝ 2 (uncurry3 fun x' y' _ ↦ y' - a * x') (x, y, t) :=
  contDiffAt_uncurry3_eq (fun _ _ _ ↦ rfl)
    ((contDiffAt_y3 (x, y, t)).sub (contDiffAt_const.mul (contDiffAt_x3 (x, y, t))))

/-- Pointwise factored reduction identity for Table 3, Row 8 (`X₁ + a X₂`). -/
theorem table3_row8_reduction (a : ℝ) {f : ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ 2 (uncurry2 f) (y - a * x, t)) :
    ricciFlow2DOp (fun x' y' t' ↦ f (y' - a * x') t') x y t =
      reducedPDE8 a f (y - a * x) t := by
  have hfun : (fun x' y' t' ↦ f (y' - a * x') t') =
      fun x' y' t' ↦ (1 : ℝ) * f (y' - a * x') t' := by
    funext x' y' t'; rw [one_mul]
  have hα := cd_const1 x y t
  have hz := cd_row8_z a x y t
  have hw := cd_coordT x y t
  rw [hfun, ricciFlow2DOp_mul_comp2 hα hz hw hf, reducedPDE8_def]
  rcases partials_const1 x y t with ⟨hαx, hαy, hαt, hαxy⟩
  have hzx : ∀ y', partialX (fun x' y'' _ ↦ y'' - a * x') x y' t = -a := fun y' ↦ by
    simpa only [mul_one, zero_sub] using
      partialX_eq_of_hasDerivAt ((hasDerivAt_const x y').sub ((hasDerivAt_id' x).const_mul a))
  have hzy : partialY (fun x' y' _ ↦ y' - a * x') x y t = 1 := by
    simpa only [sub_zero] using
      partialY_eq_of_hasDerivAt ((hasDerivAt_id' y).sub (hasDerivAt_const y (a * x)))
  have hzt : partialT (fun x' y' _ ↦ y' - a * x') x y t = 0 :=
    partialT_eq_of_hasDerivAt (hasDerivAt_const t (y - a * x))
  have hzxy : partialXY (fun x' y' _ ↦ y' - a * x') x y t = 0 :=
    partialXY_eq_zero_of_const hzx
  rcases partials_coordT x y t with ⟨hwx, hwy, hwt, hwxy⟩
  rw [hαx, hαy, hαt, hαxy, hzx y, hzy, hzt, hzxy, hwx, hwy, hwt, hwxy]
  ring

/-- Lifting theorem for Table 3, Row 8: any `C²` solution of `reducedPDE8 a` lifts to a `C²`
solution of the 2D Ricci flow PDE via `u(x, y, t) = f(y - a x, t)`. -/
theorem table3_row8_solution (a : ℝ) {V : Set (ℝ × ℝ)} {f : ℝ → ℝ → ℝ}
    (hf : IsReducedPDESolution (reducedPDE8 a) V f) :
    IsRicciFlow2DSolution
      { p : ℝ × ℝ × ℝ | (p.2.1 - a * p.1, p.2.2) ∈ V }
      (fun x y t ↦ f (y - a * x) t) := by
  have hsol := lift_reduced_solution (op := reducedPDE8 a) (D := Set.univ)
    (α := fun _ _ _ ↦ (1 : ℝ)) (z := fun x y _ ↦ y - a * x) (w := fun _ _ t ↦ t)
    (pref := fun _ _ _ ↦ (1 : ℝ))
    isOpen_univ (fun ⟨x, y, t⟩ _ ↦ cd_const1 x y t) (fun ⟨x, y, t⟩ _ ↦ cd_row8_z a x y t)
    (fun ⟨x, y, t⟩ _ ↦ cd_coordT x y t)
    (fun x y t _ hfc ↦ by
      have hfun : (fun x' y' t' ↦ (1 : ℝ) * f (y' - a * x') t') =
          fun x' y' t' ↦ f (y' - a * x') t' := by
        funext x' y' t'; rw [one_mul]
      rw [hfun, one_mul]
      exact table3_row8_reduction a hfc) hf
  have hsol' : IsRicciFlow2DSolution { p : ℝ × ℝ × ℝ | (p.2.1 - a * p.1, p.2.2) ∈ V }
      (fun x y t ↦ (1 : ℝ) * f (y - a * x) t) := by
    simpa only [Set.mem_univ, true_and] using hsol
  exact hsol'.congr (fun _ _ ↦ one_mul _)

/-! ### Row 9 (`a X₂ + X₃`) -/

/-- The three invariants `z = x`, `w = (t a - y) / a`, `v = u` are annihilated by `a X₂ + X₃`
when `a ≠ 0`. -/
theorem table3_row9_invariants {a : ℝ} (ha : a ≠ 0) (p : ℝ × ℝ × ℝ × ℝ) :
    vfApply (fun q ↦ a • vfX 1 q + vfX 2 q) (fun q ↦ q.1) p = 0 ∧
    vfApply (fun q ↦ a • vfX 1 q + vfX 2 q) (fun q ↦ (q.2.2.1 * a - q.2.1) / a) p = 0 ∧
    vfApply (fun q ↦ a • vfX 1 q + vfX 2 q) (fun q ↦ q.2.2.2) p = 0 := by
  rcases p with ⟨x, y, t, u⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [vfApply_eq_of_hasFDerivAt (hasFDerivAt_coord4x (x, y, t, u))]
    simp [coord4x]
  · have hfun : (fun q : ℝ × ℝ × ℝ × ℝ ↦ (q.2.2.1 * a - q.2.1) / a) =
        (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2.2.1) - (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2.1 * a⁻¹) := by
      funext q; rw [sub_div, mul_div_cancel_right₀ _ ha, div_eq_mul_inv]; rfl
    have h := (hasFDerivAt_coord4t (x, y, t, u)).sub
      ((hasFDerivAt_coord4y (x, y, t, u)).mul_const a⁻¹)
    rw [vfApply_eq_of_hasFDerivAt h hfun]
    simp [coord4y, coord4t, inv_mul_cancel₀ ha]
  · rw [vfApply_eq_of_hasFDerivAt (hasFDerivAt_coord4u (x, y, t, u))]
    simp [coord4u]

private lemma cd_row9_w (a x y t : ℝ) :
    ContDiffAt ℝ 2 (uncurry3 fun _ y' t' ↦ (t' * a - y') / a) (x, y, t) :=
  contDiffAt_uncurry3_eq (fun _ _ _ ↦ rfl)
    ((((contDiffAt_t3 (x, y, t)).mul contDiffAt_const).sub (contDiffAt_y3 (x, y, t))).div_const a)

/-- Pointwise factored reduction identity for Table 3, Row 9 (`a X₂ + X₃`) when `a ≠ 0`. -/
theorem table3_row9_reduction {a : ℝ} (ha : a ≠ 0) {f : ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ 2 (uncurry2 f) (x, (t * a - y) / a)) :
    ricciFlow2DOp (fun x' y' t' ↦ f x' ((t' * a - y') / a)) x y t =
      a⁻¹ * reducedPDE9 a f x ((t * a - y) / a) := by
  have hfun : (fun x' y' t' ↦ f x' ((t' * a - y') / a)) =
      fun x' y' t' ↦ (1 : ℝ) * f x' ((t' * a - y') / a) := by
    funext x' y' t'; rw [one_mul]
  have hα := cd_const1 x y t
  have hz := cd_coordX x y t
  have hw := cd_row9_w a x y t
  rw [hfun, ricciFlow2DOp_mul_comp2 hα hz hw hf, reducedPDE9_def]
  rcases partials_const1 x y t with ⟨hαx, hαy, hαt, hαxy⟩
  rcases partials_coordX x y t with ⟨hzx, hzy, hzt, hzxy⟩
  have hwx : ∀ y', partialX (fun _ y'' t' ↦ (t' * a - y'') / a) x y' t = 0 := fun y' ↦
    partialX_eq_of_hasDerivAt (hasDerivAt_const x ((t * a - y') / a))
  have hwy : partialY (fun _ y' t' ↦ (t' * a - y') / a) x y t = -a⁻¹ := by
    have h := ((hasDerivAt_const y (t * a)).sub (hasDerivAt_id' y)).div_const a
    simpa only [zero_sub, neg_div, one_div] using partialY_eq_of_hasDerivAt h
  have hwt : partialT (fun _ y' t' ↦ (t' * a - y') / a) x y t = 1 := by
    have h := (((hasDerivAt_id' t).mul_const a).sub (hasDerivAt_const t y)).div_const a
    simpa only [one_mul, sub_zero, div_self ha] using partialT_eq_of_hasDerivAt h
  have hwxy : partialXY (fun _ y' t' ↦ (t' * a - y') / a) x y t = 0 :=
    partialXY_eq_zero_of_const hwx
  rw [hαx, hαy, hαt, hαxy, hzx, hzy, hzt, hzxy, hwx y, hwy, hwt, hwxy]
  field_simp [ha]
  ring

/-- Lifting theorem for Table 3, Row 9: any `C²` solution of `reducedPDE9 a` lifts to a `C²`
solution of the 2D Ricci flow PDE via `u(x, y, t) = f(x, (t a - y) / a)`. -/
theorem table3_row9_solution {a : ℝ} (ha : a ≠ 0) {V : Set (ℝ × ℝ)} {f : ℝ → ℝ → ℝ}
    (hf : IsReducedPDESolution (reducedPDE9 a) V f) :
    IsRicciFlow2DSolution
      { p : ℝ × ℝ × ℝ | (p.1, (p.2.2 * a - p.2.1) / a) ∈ V }
      (fun x y t ↦ f x ((t * a - y) / a)) := by
  have hsol := lift_reduced_solution (op := reducedPDE9 a) (D := Set.univ)
    (α := fun _ _ _ ↦ (1 : ℝ)) (z := fun x _ _ ↦ x) (w := fun _ y t ↦ (t * a - y) / a)
    (pref := fun _ _ _ ↦ a⁻¹)
    isOpen_univ (fun ⟨x, y, t⟩ _ ↦ cd_const1 x y t) (fun ⟨x, y, t⟩ _ ↦ cd_coordX x y t)
    (fun ⟨x, y, t⟩ _ ↦ cd_row9_w a x y t)
    (fun x y t _ hfc ↦ by
      have hfun : (fun x' y' t' ↦ (1 : ℝ) * f x' ((t' * a - y') / a)) =
          fun x' y' t' ↦ f x' ((t' * a - y') / a) := by
        funext x' y' t'; rw [one_mul]
      rw [hfun]
      exact table3_row9_reduction ha hfc) hf
  have hsol' : IsRicciFlow2DSolution { p : ℝ × ℝ × ℝ | (p.1, (p.2.2 * a - p.2.1) / a) ∈ V }
      (fun x y t ↦ (1 : ℝ) * f x ((t * a - y) / a)) := by
    simpa only [Set.mem_univ, true_and] using hsol
  exact hsol'.congr (fun _ _ ↦ one_mul _)

end

end Papers.arxiv_1408_0242
