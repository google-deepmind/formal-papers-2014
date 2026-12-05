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

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# `C²` Chain-Rule Identities and Local Congruence for Similarity Reductions

Proves Schwarz's symmetry for `partialXY`/`partialZW`, local congruence of
`IsRicciFlow2DSolution`, and general `C²` chain rules for the similarity reduction ansätze
`u(x, y, t) = α(x, y, t) * f(z(x, y, t), w(x, y, t))` (Section 4, Table 3) and
`f(z, w) = β(z, w) * g(s(z, w))` (Section 5, Table 4).
-/

namespace Papers.arxiv_1408_0242

public section

private lemma hasDerivAt_uncurry3_x {u : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hu : DifferentiableAt ℝ (uncurry3 u) (x, y, t)) :
    HasDerivAt (fun x' ↦ u x' y t) (fderiv ℝ (uncurry3 u) (x, y, t) (1, 0, 0)) x := by
  have h1 : HasDerivAt (fun x' : ℝ ↦ ((x', y, t) : ℝ × ℝ × ℝ)) (1, 0, 0) x :=
    (hasDerivAt_id x).prodMk ((hasDerivAt_const x y).prodMk (hasDerivAt_const x t))
  simpa only [Function.comp_def, uncurry3_apply] using hu.hasFDerivAt.comp_hasDerivAt x h1

private lemma hasDerivAt_uncurry3_y {u : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hu : DifferentiableAt ℝ (uncurry3 u) (x, y, t)) :
    HasDerivAt (fun y' ↦ u x y' t) (fderiv ℝ (uncurry3 u) (x, y, t) (0, 1, 0)) y := by
  have h1 : HasDerivAt (fun y' : ℝ ↦ ((x, y', t) : ℝ × ℝ × ℝ)) (0, 1, 0) y :=
    (hasDerivAt_const y x).prodMk ((hasDerivAt_id y).prodMk (hasDerivAt_const y t))
  simpa only [Function.comp_def, uncurry3_apply] using hu.hasFDerivAt.comp_hasDerivAt y h1

private lemma hasDerivAt_uncurry3_t {u : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hu : DifferentiableAt ℝ (uncurry3 u) (x, y, t)) :
    HasDerivAt (fun t' ↦ u x y t') (fderiv ℝ (uncurry3 u) (x, y, t) (0, 0, 1)) t := by
  have h1 : HasDerivAt (fun t' : ℝ ↦ ((x, y, t') : ℝ × ℝ × ℝ)) (0, 0, 1) t :=
    (hasDerivAt_const t x).prodMk ((hasDerivAt_const t y).prodMk (hasDerivAt_id t))
  simpa only [Function.comp_def, uncurry3_apply] using hu.hasFDerivAt.comp_hasDerivAt t h1

private lemma hasDerivAt_uncurry2_z {f : ℝ → ℝ → ℝ} {z w : ℝ}
    (hf : DifferentiableAt ℝ (uncurry2 f) (z, w)) :
    HasDerivAt (fun z' ↦ f z' w) (fderiv ℝ (uncurry2 f) (z, w) (1, 0)) z := by
  have h1 : HasDerivAt (fun z' : ℝ ↦ ((z', w) : ℝ × ℝ)) (1, 0) z :=
    (hasDerivAt_id z).prodMk (hasDerivAt_const z w)
  simpa only [Function.comp_def, uncurry2_apply] using hf.hasFDerivAt.comp_hasDerivAt z h1

private lemma hasDerivAt_uncurry2_w {f : ℝ → ℝ → ℝ} {z w : ℝ}
    (hf : DifferentiableAt ℝ (uncurry2 f) (z, w)) :
    HasDerivAt (fun w' ↦ f z w') (fderiv ℝ (uncurry2 f) (z, w) (0, 1)) w := by
  have h1 : HasDerivAt (fun w' : ℝ ↦ ((z, w') : ℝ × ℝ)) (0, 1) w :=
    (hasDerivAt_const w z).prodMk (hasDerivAt_id w)
  simpa only [Function.comp_def, uncurry2_apply] using hf.hasFDerivAt.comp_hasDerivAt w h1

theorem partialX_eq_fderiv {u : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hu : DifferentiableAt ℝ (uncurry3 u) (x, y, t)) :
    partialX u x y t = fderiv ℝ (uncurry3 u) (x, y, t) (1, 0, 0) := by
  rw [partialX_def]; exact (hasDerivAt_uncurry3_x hu).deriv

theorem partialY_eq_fderiv {u : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hu : DifferentiableAt ℝ (uncurry3 u) (x, y, t)) :
    partialY u x y t = fderiv ℝ (uncurry3 u) (x, y, t) (0, 1, 0) := by
  rw [partialY_def]; exact (hasDerivAt_uncurry3_y hu).deriv

theorem partialT_eq_fderiv {u : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hu : DifferentiableAt ℝ (uncurry3 u) (x, y, t)) :
    partialT u x y t = fderiv ℝ (uncurry3 u) (x, y, t) (0, 0, 1) := by
  rw [partialT_def]; exact (hasDerivAt_uncurry3_t hu).deriv

theorem partialZ_eq_fderiv {f : ℝ → ℝ → ℝ} {z w : ℝ}
    (hf : DifferentiableAt ℝ (uncurry2 f) (z, w)) :
    partialZ f z w = fderiv ℝ (uncurry2 f) (z, w) (1, 0) := by
  rw [partialZ_def]; exact (hasDerivAt_uncurry2_z hf).deriv

theorem partialW_eq_fderiv {f : ℝ → ℝ → ℝ} {z w : ℝ}
    (hf : DifferentiableAt ℝ (uncurry2 f) (z, w)) :
    partialW f z w = fderiv ℝ (uncurry2 f) (z, w) (0, 1) := by
  rw [partialW_def]; exact (hasDerivAt_uncurry2_w hf).deriv

theorem fderiv_uncurry2_apply {f : ℝ → ℝ → ℝ} {z w : ℝ}
    (hf : DifferentiableAt ℝ (uncurry2 f) (z, w)) (dz dw : ℝ) :
    fderiv ℝ (uncurry2 f) (z, w) (dz, dw) =
      partialZ f z w * dz + partialW f z w * dw := by
  have hdecomp : (dz, dw) = dz • ((1 : ℝ), (0 : ℝ)) + dw • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    ← partialZ_eq_fderiv hf, ← partialW_eq_fderiv hf]
  ring

theorem fderiv_uncurry3_apply {u : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hu : DifferentiableAt ℝ (uncurry3 u) (x, y, t)) (dx dy dt : ℝ) :
    fderiv ℝ (uncurry3 u) (x, y, t) (dx, dy, dt) =
      partialX u x y t * dx + partialY u x y t * dy + partialT u x y t * dt := by
  have hdecomp : (dx, dy, dt) =
      dx • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + dy • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
        dt • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hdecomp, map_add, map_add, map_smul, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul,
    ← partialX_eq_fderiv hu, ← partialY_eq_fderiv hu, ← partialT_eq_fderiv hu]
  ring

private lemma contDiffAt_partialZ {f : ℝ → ℝ → ℝ} {z w : ℝ}
    (hf : ContDiffAt ℝ 2 (uncurry2 f) (z, w)) :
    ContDiffAt ℝ 1 (uncurry2 (partialZ f)) (z, w) := by
  have hfd : ContDiffAt ℝ 1 (fderiv ℝ (uncurry2 f)) (z, w) :=
    hf.fderiv_right (m := 1) (by norm_num)
  have hev : (uncurry2 (partialZ f)) =ᶠ[nhds (z, w)]
      fun q ↦ fderiv ℝ (uncurry2 f) q (1, 0) := by
    filter_upwards [hf.eventually (by simp)] with q hq
    rcases q with ⟨z', w'⟩
    rw [uncurry2_apply]
    exact partialZ_eq_fderiv (hq.differentiableAt (by norm_num))
  exact ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.contDiffAt.comp
    (z, w) hfd).congr_of_eventuallyEq hev

private lemma contDiffAt_partialW {f : ℝ → ℝ → ℝ} {z w : ℝ}
    (hf : ContDiffAt ℝ 2 (uncurry2 f) (z, w)) :
    ContDiffAt ℝ 1 (uncurry2 (partialW f)) (z, w) := by
  have hfd : ContDiffAt ℝ 1 (fderiv ℝ (uncurry2 f)) (z, w) :=
    hf.fderiv_right (m := 1) (by norm_num)
  have hev : (uncurry2 (partialW f)) =ᶠ[nhds (z, w)]
      fun q ↦ fderiv ℝ (uncurry2 f) q (0, 1) := by
    filter_upwards [hf.eventually (by simp)] with q hq
    rcases q with ⟨z', w'⟩
    rw [uncurry2_apply]
    exact partialW_eq_fderiv (hq.differentiableAt (by norm_num))
  exact ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.contDiffAt.comp
    (z, w) hfd).congr_of_eventuallyEq hev

private lemma contDiffAt_partialX {u : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hu : ContDiffAt ℝ 2 (uncurry3 u) (x, y, t)) :
    ContDiffAt ℝ 1 (uncurry3 (partialX u)) (x, y, t) := by
  have hfd : ContDiffAt ℝ 1 (fderiv ℝ (uncurry3 u)) (x, y, t) :=
    hu.fderiv_right (m := 1) (by norm_num)
  have hev : (uncurry3 (partialX u)) =ᶠ[nhds (x, y, t)]
      fun p ↦ fderiv ℝ (uncurry3 u) p (1, 0, 0) := by
    filter_upwards [hu.eventually (by simp)] with p hp
    rcases p with ⟨x', y', t'⟩
    rw [uncurry3_apply]
    exact partialX_eq_fderiv (hp.differentiableAt (by norm_num))
  exact ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ), (0 : ℝ))).contDiff.contDiffAt.comp
    (x, y, t) hfd).congr_of_eventuallyEq hev

private lemma differentiableAt_deriv_of_contDiffAt {g : ℝ → ℝ} {r : ℝ}
    (hg : ContDiffAt ℝ 2 g r) : DifferentiableAt ℝ (deriv g) r := by
  have hfd : ContDiffAt ℝ 1 (fderiv ℝ g) r := hg.fderiv_right (m := 1) (by norm_num)
  have h1 : ContDiffAt ℝ 1 (deriv g) r := by
    have hev : deriv g =ᶠ[nhds r] fun s ↦ fderiv ℝ g s 1 := by
      filter_upwards [hg.eventually (by simp)] with s hs
      exact ((hs.differentiableAt (by norm_num)).hasFDerivAt.hasDerivAt).deriv
    exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp r
      hfd).congr_of_eventuallyEq hev
  exact h1.differentiableAt (by norm_num)

/-- Schwarz's theorem for `C²` two-variable functions: `∂_w ∂_z f = ∂_z ∂_w f`. -/
theorem partialZW_eq_partialWZ {f : ℝ → ℝ → ℝ} {z w : ℝ}
    (hf : ContDiffAt ℝ 2 (uncurry2 f) (z, w)) :
    partialZW f z w = partialWZ f z w := by
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (uncurry2 f)) (z, w) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hsymm := hf.isSymmSndFDerivAt (by norm_num)
  have hzw : HasDerivAt (fun w' ↦ partialZ f z w')
      (fderiv ℝ (fderiv ℝ (uncurry2 f)) (z, w) (0, 1) (1, 0)) w := by
    have h1 : HasDerivAt (fun w' ↦ fderiv ℝ (uncurry2 f) (z, w') (1, 0))
        (fderiv ℝ (fderiv ℝ (uncurry2 f)) (z, w) (0, 1) (1, 0)) w := by
      have hpath : HasDerivAt (fun w' : ℝ ↦ ((z, w') : ℝ × ℝ)) (0, 1) w :=
        (hasDerivAt_const w z).prodMk (hasDerivAt_id w)
      exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt w
        (hfd_diff.hasFDerivAt.comp_hasDerivAt w hpath)
    have hev : (fun w' ↦ partialZ f z w') =ᶠ[nhds w]
        fun w' ↦ fderiv ℝ (uncurry2 f) (z, w') (1, 0) := by
      have hcont : ContinuousAt (fun w' : ℝ ↦ ((z, w') : ℝ × ℝ)) w :=
        continuousAt_const.prodMk continuousAt_id
      filter_upwards [hcont.eventually (hf.eventually (by simp))] with w' hw'
      exact partialZ_eq_fderiv (hw'.differentiableAt (by norm_num))
    exact h1.congr_of_eventuallyEq hev
  have hwz : HasDerivAt (fun z' ↦ partialW f z' w)
      (fderiv ℝ (fderiv ℝ (uncurry2 f)) (z, w) (1, 0) (0, 1)) z := by
    have h1 : HasDerivAt (fun z' ↦ fderiv ℝ (uncurry2 f) (z', w) (0, 1))
        (fderiv ℝ (fderiv ℝ (uncurry2 f)) (z, w) (1, 0) (0, 1)) z := by
      have hpath : HasDerivAt (fun z' : ℝ ↦ ((z', w) : ℝ × ℝ)) (1, 0) z :=
        (hasDerivAt_id z).prodMk (hasDerivAt_const z w)
      exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt z
        (hfd_diff.hasFDerivAt.comp_hasDerivAt z hpath)
    have hev : (fun z' ↦ partialW f z' w) =ᶠ[nhds z]
        fun z' ↦ fderiv ℝ (uncurry2 f) (z', w) (0, 1) := by
      have hcont : ContinuousAt (fun z' : ℝ ↦ ((z', w) : ℝ × ℝ)) z :=
        continuousAt_id.prodMk continuousAt_const
      filter_upwards [hcont.eventually (hf.eventually (by simp))] with z' hz'
      exact partialW_eq_fderiv (hz'.differentiableAt (by norm_num))
    exact h1.congr_of_eventuallyEq hev
  rw [partialZW_def, partialWZ_def, hzw.deriv, hwz.deriv]
  exact hsymm.eq (0, 1) (1, 0)

/-- Schwarz's theorem for `C²` three-variable functions: `∂_y ∂_x u = ∂_x ∂_y u`. -/
theorem partialXY_eq_partialYX {u : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hu : ContDiffAt ℝ 2 (uncurry3 u) (x, y, t)) :
    partialXY u x y t = partialYX u x y t := by
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (uncurry3 u)) (x, y, t) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hsymm := hu.isSymmSndFDerivAt (by norm_num)
  have hxy : HasDerivAt (fun y' ↦ partialX u x y' t)
      (fderiv ℝ (fderiv ℝ (uncurry3 u)) (x, y, t) (0, 1, 0) (1, 0, 0)) y := by
    have h1 : HasDerivAt (fun y' ↦ fderiv ℝ (uncurry3 u) (x, y', t) (1, 0, 0))
        (fderiv ℝ (fderiv ℝ (uncurry3 u)) (x, y, t) (0, 1, 0) (1, 0, 0)) y := by
      have hpath : HasDerivAt (fun y' : ℝ ↦ ((x, y', t) : ℝ × ℝ × ℝ)) (0, 1, 0) y :=
        (hasDerivAt_const y x).prodMk ((hasDerivAt_id y).prodMk (hasDerivAt_const y t))
      exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt
        y (hfd_diff.hasFDerivAt.comp_hasDerivAt y hpath)
    have hev : (fun y' ↦ partialX u x y' t) =ᶠ[nhds y]
        fun y' ↦ fderiv ℝ (uncurry3 u) (x, y', t) (1, 0, 0) := by
      have hcont : ContinuousAt (fun y' : ℝ ↦ ((x, y', t) : ℝ × ℝ × ℝ)) y :=
        continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)
      filter_upwards [hcont.eventually (hu.eventually (by simp))] with y' hy'
      exact partialX_eq_fderiv (hy'.differentiableAt (by norm_num))
    exact h1.congr_of_eventuallyEq hev
  have hyx : HasDerivAt (fun x' ↦ partialY u x' y t)
      (fderiv ℝ (fderiv ℝ (uncurry3 u)) (x, y, t) (1, 0, 0) (0, 1, 0)) x := by
    have h1 : HasDerivAt (fun x' ↦ fderiv ℝ (uncurry3 u) (x', y, t) (0, 1, 0))
        (fderiv ℝ (fderiv ℝ (uncurry3 u)) (x, y, t) (1, 0, 0) (0, 1, 0)) x := by
      have hpath : HasDerivAt (fun x' : ℝ ↦ ((x', y, t) : ℝ × ℝ × ℝ)) (1, 0, 0) x :=
        (hasDerivAt_id x).prodMk ((hasDerivAt_const x y).prodMk (hasDerivAt_const x t))
      exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt
        x (hfd_diff.hasFDerivAt.comp_hasDerivAt x hpath)
    have hev : (fun x' ↦ partialY u x' y t) =ᶠ[nhds x]
        fun x' ↦ fderiv ℝ (uncurry3 u) (x', y, t) (0, 1, 0) := by
      have hcont : ContinuousAt (fun x' : ℝ ↦ ((x', y, t) : ℝ × ℝ × ℝ)) x :=
        continuousAt_id.prodMk (continuousAt_const.prodMk continuousAt_const)
      filter_upwards [hcont.eventually (hu.eventually (by simp))] with x' hx'
      exact partialY_eq_fderiv (hx'.differentiableAt (by norm_num))
    exact h1.congr_of_eventuallyEq hev
  rw [partialXY_def, partialYX_def, hxy.deriv, hyx.deriv]
  exact hsymm.eq (0, 1, 0) (1, 0, 0)

/-- Congruence of `IsRicciFlow2DSolution` for two functions agreeing on the open domain `U`. -/
theorem IsRicciFlow2DSolution.congr {U : Set (ℝ × ℝ × ℝ)} {u v : ℝ → ℝ → ℝ → ℝ}
    (hu : IsRicciFlow2DSolution U u)
    (huv : ∀ p ∈ U, u p.1 p.2.1 p.2.2 = v p.1 p.2.1 p.2.2) :
    IsRicciFlow2DSolution U v := by
  rw [isRicciFlow2DSolution_iff] at hu ⊢
  rcases hu with ⟨hopen, hcd, hpde⟩
  have hev_all : ∀ p ∈ U, uncurry3 v =ᶠ[nhds p] uncurry3 u := fun p hp ↦ by
    filter_upwards [hopen.mem_nhds hp] with q hq
    rcases q with ⟨x', y', t'⟩
    rw [uncurry3_apply, uncurry3_apply]
    exact (huv (x', y', t') hq).symm
  refine ⟨hopen, fun p hp ↦ (hcd p hp).congr_of_eventuallyEq (hev_all p hp), fun p hp ↦ ?_⟩
  rcases p with ⟨x, y, t⟩
  have hnb := hopen.mem_nhds hp
  have hx : partialX v x y t = partialX u x y t := by
    rw [partialX_def, partialX_def]
    have hcont : ContinuousAt (fun x' : ℝ ↦ ((x', y, t) : ℝ × ℝ × ℝ)) x :=
      continuousAt_id.prodMk (continuousAt_const.prodMk continuousAt_const)
    exact Filter.EventuallyEq.deriv_eq <| by
      filter_upwards [hcont.eventually hnb] with x' hx'
      exact (huv (x', y, t) hx').symm
  have hy : partialY v x y t = partialY u x y t := by
    rw [partialY_def, partialY_def]
    have hcont : ContinuousAt (fun y' : ℝ ↦ ((x, y', t) : ℝ × ℝ × ℝ)) y :=
      continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)
    exact Filter.EventuallyEq.deriv_eq <| by
      filter_upwards [hcont.eventually hnb] with y' hy'
      exact (huv (x, y', t) hy').symm
  have ht : partialT v x y t = partialT u x y t := by
    rw [partialT_def, partialT_def]
    have hcont : ContinuousAt (fun t' : ℝ ↦ ((x, y, t') : ℝ × ℝ × ℝ)) t :=
      continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)
    exact Filter.EventuallyEq.deriv_eq <| by
      filter_upwards [hcont.eventually hnb] with t' ht'
      exact (huv (x, y, t') ht').symm
  have hxy : partialXY v x y t = partialXY u x y t := by
    rw [partialXY_def, partialXY_def]
    have hcont : ContinuousAt (fun y' : ℝ ↦ ((x, y', t) : ℝ × ℝ × ℝ)) y :=
      continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)
    exact Filter.EventuallyEq.deriv_eq <| by
      filter_upwards [hcont.eventually hnb] with y' hy'
      rw [partialX_def, partialX_def]
      have hcx : ContinuousAt (fun x' : ℝ ↦ ((x', y', t) : ℝ × ℝ × ℝ)) x :=
        continuousAt_id.prodMk (continuousAt_const.prodMk continuousAt_const)
      exact Filter.EventuallyEq.deriv_eq <| by
        filter_upwards [hcx.eventually (hopen.mem_nhds hy')] with x' hx'
        exact (huv (x', y', t) hx').symm
  rw [ricciFlow2DOp_def, ← huv (x, y, t) hp, hx, hy, ht, hxy, ← ricciFlow2DOp_def]
  exact hpde (x, y, t) hp

/-! ### Chain Rules for `u(x, y, t) = α(x, y, t) * f(z(x, y, t), w(x, y, t))` -/

private lemma hasDerivAt_comp2_x {f : ℝ → ℝ → ℝ} {z w : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hz : DifferentiableAt ℝ (uncurry3 z) (x, y, t))
    (hw : DifferentiableAt ℝ (uncurry3 w) (x, y, t))
    (hf : DifferentiableAt ℝ (uncurry2 f) (z x y t, w x y t)) :
    HasDerivAt (fun x' ↦ f (z x' y t) (w x' y t))
      (partialZ f (z x y t) (w x y t) * partialX z x y t +
        partialW f (z x y t) (w x y t) * partialX w x y t) x := by
  have hpair : HasDerivAt (fun x' ↦ (z x' y t, w x' y t))
      (partialX z x y t, partialX w x y t) x := by
    rw [partialX_eq_fderiv hz, partialX_eq_fderiv hw]
    exact (hasDerivAt_uncurry3_x hz).prodMk (hasDerivAt_uncurry3_x hw)
  simpa only [Function.comp_def, uncurry2_apply, fderiv_uncurry2_apply hf] using
    hf.hasFDerivAt.comp_hasDerivAt x hpair

private lemma hasDerivAt_comp2_y {f : ℝ → ℝ → ℝ} {z w : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hz : DifferentiableAt ℝ (uncurry3 z) (x, y, t))
    (hw : DifferentiableAt ℝ (uncurry3 w) (x, y, t))
    (hf : DifferentiableAt ℝ (uncurry2 f) (z x y t, w x y t)) :
    HasDerivAt (fun y' ↦ f (z x y' t) (w x y' t))
      (partialZ f (z x y t) (w x y t) * partialY z x y t +
        partialW f (z x y t) (w x y t) * partialY w x y t) y := by
  have hpair : HasDerivAt (fun y' ↦ (z x y' t, w x y' t))
      (partialY z x y t, partialY w x y t) y := by
    rw [partialY_eq_fderiv hz, partialY_eq_fderiv hw]
    exact (hasDerivAt_uncurry3_y hz).prodMk (hasDerivAt_uncurry3_y hw)
  simpa only [Function.comp_def, uncurry2_apply, fderiv_uncurry2_apply hf] using
    hf.hasFDerivAt.comp_hasDerivAt y hpair

private lemma hasDerivAt_comp2_t {f : ℝ → ℝ → ℝ} {z w : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hz : DifferentiableAt ℝ (uncurry3 z) (x, y, t))
    (hw : DifferentiableAt ℝ (uncurry3 w) (x, y, t))
    (hf : DifferentiableAt ℝ (uncurry2 f) (z x y t, w x y t)) :
    HasDerivAt (fun t' ↦ f (z x y t') (w x y t'))
      (partialZ f (z x y t) (w x y t) * partialT z x y t +
        partialW f (z x y t) (w x y t) * partialT w x y t) t := by
  have hpair : HasDerivAt (fun t' ↦ (z x y t', w x y t'))
      (partialT z x y t, partialT w x y t) t := by
    rw [partialT_eq_fderiv hz, partialT_eq_fderiv hw]
    exact (hasDerivAt_uncurry3_t hz).prodMk (hasDerivAt_uncurry3_t hw)
  simpa only [Function.comp_def, uncurry2_apply, fderiv_uncurry2_apply hf] using
    hf.hasFDerivAt.comp_hasDerivAt t hpair

theorem partialX_mul_comp2 {α z w : ℝ → ℝ → ℝ → ℝ} {f : ℝ → ℝ → ℝ} {x y t : ℝ}
    (hα : DifferentiableAt ℝ (uncurry3 α) (x, y, t))
    (hz : DifferentiableAt ℝ (uncurry3 z) (x, y, t))
    (hw : DifferentiableAt ℝ (uncurry3 w) (x, y, t))
    (hf : DifferentiableAt ℝ (uncurry2 f) (z x y t, w x y t)) :
    partialX (fun x' y' t' ↦ α x' y' t' * f (z x' y' t') (w x' y' t')) x y t =
      partialX α x y t * f (z x y t) (w x y t) +
        α x y t * (partialZ f (z x y t) (w x y t) * partialX z x y t +
          partialW f (z x y t) (w x y t) * partialX w x y t) := by
  rw [partialX_def]
  have h1 : HasDerivAt (fun x' ↦ α x' y t) (partialX α x y t) x := by
    rw [partialX_eq_fderiv hα]; exact hasDerivAt_uncurry3_x hα
  exact (h1.mul (hasDerivAt_comp2_x hz hw hf)).deriv

theorem partialY_mul_comp2 {α z w : ℝ → ℝ → ℝ → ℝ} {f : ℝ → ℝ → ℝ} {x y t : ℝ}
    (hα : DifferentiableAt ℝ (uncurry3 α) (x, y, t))
    (hz : DifferentiableAt ℝ (uncurry3 z) (x, y, t))
    (hw : DifferentiableAt ℝ (uncurry3 w) (x, y, t))
    (hf : DifferentiableAt ℝ (uncurry2 f) (z x y t, w x y t)) :
    partialY (fun x' y' t' ↦ α x' y' t' * f (z x' y' t') (w x' y' t')) x y t =
      partialY α x y t * f (z x y t) (w x y t) +
        α x y t * (partialZ f (z x y t) (w x y t) * partialY z x y t +
          partialW f (z x y t) (w x y t) * partialY w x y t) := by
  rw [partialY_def]
  have h1 : HasDerivAt (fun y' ↦ α x y' t) (partialY α x y t) y := by
    rw [partialY_eq_fderiv hα]; exact hasDerivAt_uncurry3_y hα
  exact (h1.mul (hasDerivAt_comp2_y hz hw hf)).deriv

theorem partialT_mul_comp2 {α z w : ℝ → ℝ → ℝ → ℝ} {f : ℝ → ℝ → ℝ} {x y t : ℝ}
    (hα : DifferentiableAt ℝ (uncurry3 α) (x, y, t))
    (hz : DifferentiableAt ℝ (uncurry3 z) (x, y, t))
    (hw : DifferentiableAt ℝ (uncurry3 w) (x, y, t))
    (hf : DifferentiableAt ℝ (uncurry2 f) (z x y t, w x y t)) :
    partialT (fun x' y' t' ↦ α x' y' t' * f (z x' y' t') (w x' y' t')) x y t =
      partialT α x y t * f (z x y t) (w x y t) +
        α x y t * (partialZ f (z x y t) (w x y t) * partialT z x y t +
          partialW f (z x y t) (w x y t) * partialT w x y t) := by
  rw [partialT_def]
  have h1 : HasDerivAt (fun t' ↦ α x y t') (partialT α x y t) t := by
    rw [partialT_eq_fderiv hα]; exact hasDerivAt_uncurry3_t hα
  exact (h1.mul (hasDerivAt_comp2_t hz hw hf)).deriv

theorem partialXY_mul_comp2 {α z w : ℝ → ℝ → ℝ → ℝ} {f : ℝ → ℝ → ℝ} {x y t : ℝ}
    (hα : ContDiffAt ℝ 2 (uncurry3 α) (x, y, t))
    (hz : ContDiffAt ℝ 2 (uncurry3 z) (x, y, t))
    (hw : ContDiffAt ℝ 2 (uncurry3 w) (x, y, t))
    (hf : ContDiffAt ℝ 2 (uncurry2 f) (z x y t, w x y t)) :
    partialXY (fun x' y' t' ↦ α x' y' t' * f (z x' y' t') (w x' y' t')) x y t =
      partialXY α x y t * f (z x y t) (w x y t) +
      partialX α x y t * (partialZ f (z x y t) (w x y t) * partialY z x y t +
        partialW f (z x y t) (w x y t) * partialY w x y t) +
      partialY α x y t * (partialZ f (z x y t) (w x y t) * partialX z x y t +
        partialW f (z x y t) (w x y t) * partialX w x y t) +
      α x y t * ((partialZZ f (z x y t) (w x y t) * partialY z x y t +
          partialZW f (z x y t) (w x y t) * partialY w x y t) * partialX z x y t +
        partialZ f (z x y t) (w x y t) * partialXY z x y t +
        (partialZW f (z x y t) (w x y t) * partialY z x y t +
          partialWW f (z x y t) (w x y t) * partialY w x y t) * partialX w x y t +
        partialW f (z x y t) (w x y t) * partialXY w x y t) := by
  have hαd := hα.differentiableAt (by norm_num)
  have hzd := hz.differentiableAt (by norm_num)
  have hwd := hw.differentiableAt (by norm_num)
  have hfd := hf.differentiableAt (by norm_num)
  have hαx_d := (contDiffAt_partialX hα).differentiableAt (by norm_num)
  have hzx_d := (contDiffAt_partialX hz).differentiableAt (by norm_num)
  have hwx_d := (contDiffAt_partialX hw).differentiableAt (by norm_num)
  have hfz_d := (contDiffAt_partialZ hf).differentiableAt (by norm_num)
  have hfw_d := (contDiffAt_partialW hf).differentiableAt (by norm_num)
  have hd_α : HasDerivAt (fun y' ↦ α x y' t) (partialY α x y t) y := by
    rw [partialY_eq_fderiv hαd]; exact hasDerivAt_uncurry3_y hαd
  have hd_αx : HasDerivAt (fun y' ↦ partialX α x y' t) (partialXY α x y t) y := by
    have h := hasDerivAt_uncurry3_y hαx_d; rw [partialXY_def, h.deriv]; exact h
  have hd_zx : HasDerivAt (fun y' ↦ partialX z x y' t) (partialXY z x y t) y := by
    have h := hasDerivAt_uncurry3_y hzx_d; rw [partialXY_def, h.deriv]; exact h
  have hd_wx : HasDerivAt (fun y' ↦ partialX w x y' t) (partialXY w x y t) y := by
    have h := hasDerivAt_uncurry3_y hwx_d; rw [partialXY_def, h.deriv]; exact h
  have hd_f := hasDerivAt_comp2_y hzd hwd hfd
  have hd_fz : HasDerivAt (fun y' ↦ partialZ f (z x y' t) (w x y' t))
      (partialZZ f (z x y t) (w x y t) * partialY z x y t +
        partialZW f (z x y t) (w x y t) * partialY w x y t) y := by
    have h := hasDerivAt_comp2_y hzd hwd hfz_d
    rwa [partialZ_def, partialW_def, ← partialZZ_def, ← partialZW_def] at h
  have hd_fw : HasDerivAt (fun y' ↦ partialW f (z x y' t) (w x y' t))
      (partialZW f (z x y t) (w x y t) * partialY z x y t +
        partialWW f (z x y t) (w x y t) * partialY w x y t) y := by
    rw [partialZW_eq_partialWZ hf]
    have h := hasDerivAt_comp2_y hzd hwd hfw_d
    rwa [partialZ_def, partialW_def, ← partialWZ_def, ← partialWW_def] at h
  have htot := (hd_αx.mul hd_f).add (hd_α.mul ((hd_fz.mul hd_zx).add (hd_fw.mul hd_wx)))
  have hev : (fun y' ↦ partialX (fun x' y'' t' ↦ α x' y'' t' * f (z x' y'' t') (w x' y'' t'))
        x y' t) =ᶠ[nhds y]
      fun y' ↦ partialX α x y' t * f (z x y' t) (w x y' t) +
        α x y' t * (partialZ f (z x y' t) (w x y' t) * partialX z x y' t +
          partialW f (z x y' t) (w x y' t) * partialX w x y' t) := by
    have hpath : ContinuousAt (fun y' : ℝ ↦ ((x, y', t) : ℝ × ℝ × ℝ)) y :=
      continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)
    have hzw_cont : ContinuousAt (fun y' : ℝ ↦ (z x y' t, w x y' t)) y :=
      (hasDerivAt_uncurry3_y hzd).continuousAt.prodMk (hasDerivAt_uncurry3_y hwd).continuousAt
    filter_upwards [
      hpath.eventually (hα.eventually (by simp)),
      hpath.eventually (hz.eventually (by simp)),
      hpath.eventually (hw.eventually (by simp)),
      hzw_cont.eventually (hf.eventually (by simp))] with y' hα' hz' hw' hf'
    exact partialX_mul_comp2 (hα'.differentiableAt (by norm_num))
      (hz'.differentiableAt (by norm_num)) (hw'.differentiableAt (by norm_num))
      (hf'.differentiableAt (by norm_num))
  rw [partialXY_def, (htot.congr_of_eventuallyEq hev).deriv]
  simp only [Pi.add_apply, Pi.mul_apply]
  ring

/-! ### Chain Rules for `f(z, w) = β(z, w) * g(s(z, w))` -/

private lemma hasDerivAt_comp1_z {g : ℝ → ℝ} {s : ℝ → ℝ → ℝ} {z w : ℝ}
    (hs : DifferentiableAt ℝ (uncurry2 s) (z, w))
    (hg : DifferentiableAt ℝ g (s z w)) :
    HasDerivAt (fun z' ↦ g (s z' w)) (deriv g (s z w) * partialZ s z w) z := by
  have hs' : HasDerivAt (fun z' ↦ s z' w) (partialZ s z w) z := by
    rw [partialZ_eq_fderiv hs]; exact hasDerivAt_uncurry2_z hs
  exact hg.hasDerivAt.comp z hs'

private lemma hasDerivAt_comp1_w {g : ℝ → ℝ} {s : ℝ → ℝ → ℝ} {z w : ℝ}
    (hs : DifferentiableAt ℝ (uncurry2 s) (z, w))
    (hg : DifferentiableAt ℝ g (s z w)) :
    HasDerivAt (fun w' ↦ g (s z w')) (deriv g (s z w) * partialW s z w) w := by
  have hs' : HasDerivAt (fun w' ↦ s z w') (partialW s z w) w := by
    rw [partialW_eq_fderiv hs]; exact hasDerivAt_uncurry2_w hs
  exact hg.hasDerivAt.comp w hs'

theorem partialZ_mul_comp1 {β s : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {z w : ℝ}
    (hβ : DifferentiableAt ℝ (uncurry2 β) (z, w))
    (hs : DifferentiableAt ℝ (uncurry2 s) (z, w))
    (hg : DifferentiableAt ℝ g (s z w)) :
    partialZ (fun z' w' ↦ β z' w' * g (s z' w')) z w =
      partialZ β z w * g (s z w) + β z w * (deriv g (s z w) * partialZ s z w) := by
  rw [partialZ_def]
  have h1 : HasDerivAt (fun z' ↦ β z' w) (partialZ β z w) z := by
    rw [partialZ_eq_fderiv hβ]; exact hasDerivAt_uncurry2_z hβ
  exact (h1.mul (hasDerivAt_comp1_z hs hg)).deriv

theorem partialW_mul_comp1 {β s : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {z w : ℝ}
    (hβ : DifferentiableAt ℝ (uncurry2 β) (z, w))
    (hs : DifferentiableAt ℝ (uncurry2 s) (z, w))
    (hg : DifferentiableAt ℝ g (s z w)) :
    partialW (fun z' w' ↦ β z' w' * g (s z' w')) z w =
      partialW β z w * g (s z w) + β z w * (deriv g (s z w) * partialW s z w) := by
  rw [partialW_def]
  have h1 : HasDerivAt (fun w' ↦ β z w') (partialW β z w) w := by
    rw [partialW_eq_fderiv hβ]; exact hasDerivAt_uncurry2_w hβ
  exact (h1.mul (hasDerivAt_comp1_w hs hg)).deriv

theorem partialZZ_mul_comp1 {β s : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {z w : ℝ}
    (hβ : ContDiffAt ℝ 2 (uncurry2 β) (z, w))
    (hs : ContDiffAt ℝ 2 (uncurry2 s) (z, w))
    (hg : ContDiffAt ℝ 2 g (s z w)) :
    partialZZ (fun z' w' ↦ β z' w' * g (s z' w')) z w =
      partialZZ β z w * g (s z w) +
      2 * partialZ β z w * (deriv g (s z w) * partialZ s z w) +
      β z w * (deriv (deriv g) (s z w) * (partialZ s z w) ^ 2 +
        deriv g (s z w) * partialZZ s z w) := by
  have hβd := hβ.differentiableAt (by norm_num)
  have hsd := hs.differentiableAt (by norm_num)
  have hgd := hg.differentiableAt (by norm_num)
  have hβz_d := (contDiffAt_partialZ hβ).differentiableAt (by norm_num)
  have hsz_d := (contDiffAt_partialZ hs).differentiableAt (by norm_num)
  have hg'_d := differentiableAt_deriv_of_contDiffAt hg
  have hd_β : HasDerivAt (fun z' ↦ β z' w) (partialZ β z w) z := by
    rw [partialZ_eq_fderiv hβd]; exact hasDerivAt_uncurry2_z hβd
  have hd_βz : HasDerivAt (fun z' ↦ partialZ β z' w) (partialZZ β z w) z := by
    have h := hasDerivAt_uncurry2_z hβz_d; rw [partialZZ_def, h.deriv]; exact h
  have hd_sz : HasDerivAt (fun z' ↦ partialZ s z' w) (partialZZ s z w) z := by
    have h := hasDerivAt_uncurry2_z hsz_d; rw [partialZZ_def, h.deriv]; exact h
  have hd_g := hasDerivAt_comp1_z hsd hgd
  have hd_g' := hasDerivAt_comp1_z hsd hg'_d
  have htot := (hd_βz.mul hd_g).add (hd_β.mul (hd_g'.mul hd_sz))
  have hev : (fun z' ↦ partialZ (fun z'' w'' ↦ β z'' w'' * g (s z'' w'')) z' w) =ᶠ[nhds z]
      fun z' ↦ partialZ β z' w * g (s z' w) + β z' w * (deriv g (s z' w) * partialZ s z' w) := by
    have hpath : ContinuousAt (fun z' : ℝ ↦ ((z', w) : ℝ × ℝ)) z :=
      continuousAt_id.prodMk continuousAt_const
    have hs_cont : ContinuousAt (fun z' : ℝ ↦ s z' w) z :=
      (hasDerivAt_uncurry2_z hsd).continuousAt
    filter_upwards [
      hpath.eventually (hβ.eventually (by simp)),
      hpath.eventually (hs.eventually (by simp)),
      hs_cont.eventually (hg.eventually (by simp))] with z' hβ' hs' hg'
    exact partialZ_mul_comp1 (hβ'.differentiableAt (by norm_num))
      (hs'.differentiableAt (by norm_num)) (hg'.differentiableAt (by norm_num))
  rw [partialZZ_def, (htot.congr_of_eventuallyEq hev).deriv]
  simp only [Pi.mul_apply]
  ring

theorem partialZW_mul_comp1 {β s : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {z w : ℝ}
    (hβ : ContDiffAt ℝ 2 (uncurry2 β) (z, w))
    (hs : ContDiffAt ℝ 2 (uncurry2 s) (z, w))
    (hg : ContDiffAt ℝ 2 g (s z w)) :
    partialZW (fun z' w' ↦ β z' w' * g (s z' w')) z w =
      partialZW β z w * g (s z w) +
      partialZ β z w * (deriv g (s z w) * partialW s z w) +
      partialW β z w * (deriv g (s z w) * partialZ s z w) +
      β z w * (deriv (deriv g) (s z w) * partialW s z w * partialZ s z w +
        deriv g (s z w) * partialZW s z w) := by
  have hβd := hβ.differentiableAt (by norm_num)
  have hsd := hs.differentiableAt (by norm_num)
  have hgd := hg.differentiableAt (by norm_num)
  have hβz_d := (contDiffAt_partialZ hβ).differentiableAt (by norm_num)
  have hsz_d := (contDiffAt_partialZ hs).differentiableAt (by norm_num)
  have hg'_d := differentiableAt_deriv_of_contDiffAt hg
  have hd_β : HasDerivAt (fun w' ↦ β z w') (partialW β z w) w := by
    rw [partialW_eq_fderiv hβd]; exact hasDerivAt_uncurry2_w hβd
  have hd_βz : HasDerivAt (fun w' ↦ partialZ β z w') (partialZW β z w) w := by
    have h := hasDerivAt_uncurry2_w hβz_d; rw [partialZW_def, h.deriv]; exact h
  have hd_sz : HasDerivAt (fun w' ↦ partialZ s z w') (partialZW s z w) w := by
    have h := hasDerivAt_uncurry2_w hsz_d; rw [partialZW_def, h.deriv]; exact h
  have hd_g := hasDerivAt_comp1_w hsd hgd
  have hd_g' := hasDerivAt_comp1_w hsd hg'_d
  have htot := (hd_βz.mul hd_g).add (hd_β.mul (hd_g'.mul hd_sz))
  have hev : (fun w' ↦ partialZ (fun z'' w'' ↦ β z'' w'' * g (s z'' w'')) z w') =ᶠ[nhds w]
      fun w' ↦ partialZ β z w' * g (s z w') + β z w' * (deriv g (s z w') * partialZ s z w') := by
    have hpath : ContinuousAt (fun w' : ℝ ↦ ((z, w') : ℝ × ℝ)) w :=
      continuousAt_const.prodMk continuousAt_id
    have hs_cont : ContinuousAt (fun w' : ℝ ↦ s z w') w := by
      simpa only [Function.comp_def, uncurry2_apply] using
        ContinuousAt.comp (g := uncurry2 s) hsd.continuousAt hpath
    filter_upwards [
      hpath.eventually (hβ.eventually (by simp)),
      hpath.eventually (hs.eventually (by simp)),
      hs_cont.eventually (hg.eventually (by simp))] with w' hβ' hs' hg'
    exact partialZ_mul_comp1 (hβ'.differentiableAt (by norm_num))
      (hs'.differentiableAt (by norm_num)) (hg'.differentiableAt (by norm_num))
  rw [partialZW_def, (htot.congr_of_eventuallyEq hev).deriv]
  simp only [Pi.mul_apply]
  ring

end

end Papers.arxiv_1408_0242
