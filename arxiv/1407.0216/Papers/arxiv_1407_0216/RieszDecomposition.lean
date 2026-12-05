module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alp Arslan Kirac, "On the Riesz Basisness
   of Systems Composed of Root Functions of Periodic Boundary Value Problems", arXiv:1407.0216,
   https://arxiv.org/abs/1407.0216. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1407_0216.RieszCalculus
public import TauCeti.Topology.Algebra.Module.LinearPMap.Restrict

import TauCeti.Analysis.Contour.Cycle.Grid

/-!
# Nonself-Adjoint Periodic and Antiperiodic Sturm–Liouville Operators: Riesz Decomposition

Self-contained Riesz spectral decomposition theorem for closed partial linear maps
`A : E →ₗ.[ℂ] E` on a complex Banach space `E`, used for the spectral restriction operators
`pairOperator` in the formalization of Alp Arslan Kıraç, *On the Riesz Basisness of Systems
Composed of Root Functions of Periodic Boundary Value Problems* (`arXiv:1407.0216v1`,
https://arxiv.org/abs/1407.0216).

## Main declarations

* `Papers.«arxiv-1407.0216».SturmLiouville.range_rieszProjection_le_domain`: range containment
  $\mathrm{ran}\,P \subseteq \mathrm{dom}\,A$.
* `Papers.«arxiv-1407.0216».SturmLiouville.spectralPartOnRange`,
  `Papers.«arxiv-1407.0216».SturmLiouville.coe_spectralPartOnRange_apply`: bounded restriction
  $A_M : M \to M$ on $M = \mathrm{ran}\,P$.
* `Papers.«arxiv-1407.0216».SturmLiouville.spectrum_spectralPartOnRange`: exact spectral
  identification $\sigma(A_M) = W$.
-/

public section

noncomputable section

namespace Papers.arxiv_1407_0216.SturmLiouville

open Complex Metric Set Topology TauCeti.Contour
open scoped Real

section SpectralDecomposition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- The range of `rieszProjection A C` is contained in `A.domain`. -/
theorem range_rieszProjection_le_domain {A : E →ₗ.[ℂ] E} {W : Set ℂ} {C : Cycle}
    (hC : IsSpectralCycle A W C) :
    LinearMap.range (rieszProjection A C).toLinearMap ≤ A.domain := by
  rintro x ⟨y, rfl⟩
  exact rieszProjection_mem_domain hC.isIn_resolventSet y

private theorem rieszIntegral_id_mem_range_rieszProjection {A : E →ₗ.[ℂ] E} {W : Set ℂ}
    {C : Cycle} (hC : IsSpectralCycle A W C) (x : E) :
    rieszIntegral A id C x ∈ LinearMap.range (rieszProjection A C).toLinearMap := by
  have hmul : rieszProjection A C * rieszIntegral A id C = rieszIntegral A id C := by
    simpa only [rieszProjection_def, one_mul] using
      rieszIntegral_mul_rieszIntegral isOpen_univ (differentiableOn_const 1) differentiableOn_id hC
        (Cycle.isIn_iff.mpr (subset_univ _)) (Cycle.isNullHomologous_univ _)
  exact ⟨rieszIntegral A id C x, DFunLike.congr_fun hmul x⟩

/-- The **bounded part of `A` on the spectral subspace `M = range P`**, defined as the restriction
of `rieszIntegral A id C` to `M`. -/
def spectralPartOnRange {A : E →ₗ.[ℂ] E} {W : Set ℂ} {C : Cycle}
    (hC : IsSpectralCycle A W C) :
    LinearMap.range (rieszProjection A C).toLinearMap →L[ℂ]
      LinearMap.range (rieszProjection A C).toLinearMap :=
  ((rieszIntegral A id C).comp
    (LinearMap.range (rieszProjection A C).toLinearMap).subtypeL).codRestrict
      (LinearMap.range (rieszProjection A C).toLinearMap)
      fun y ↦ rieszIntegral_id_mem_range_rieszProjection hC (y : E)

/-- Unfolding lemma for `spectralPartOnRange`. -/
theorem spectralPartOnRange_def {A : E →ₗ.[ℂ] E} {W : Set ℂ} {C : Cycle}
    (hC : IsSpectralCycle A W C) (y : LinearMap.range (rieszProjection A C).toLinearMap) :
    (spectralPartOnRange hC y : E) = rieszIntegral A id C (y : E) := by
  rw [spectralPartOnRange]
  rfl

/-- `spectralPartOnRange hC` agrees with `A` on `M = range P`. -/
@[simp]
theorem coe_spectralPartOnRange_apply {A : E →ₗ.[ℂ] E} {W : Set ℂ} {C : Cycle}
    (hC : IsSpectralCycle A W C) (y : LinearMap.range (rieszProjection A C).toLinearMap) :
    (spectralPartOnRange hC y : E) = A ⟨(y : E), range_rieszProjection_le_domain hC y.2⟩ := by
  obtain ⟨z, hz⟩ := y.2
  have hyP : rieszProjection A C (y : E) = (y : E) := by
    have hz' : rieszProjection A C z = (y : E) := hz
    rw [← hz', rieszProjection_apply_idem hC]
  have hEq : (⟨rieszProjection A C (y : E),
      rieszProjection_mem_domain hC.isIn_resolventSet (y : E)⟩ : A.domain) =
      ⟨(y : E), range_rieszProjection_le_domain hC y.2⟩ :=
    Subtype.ext hyP
  rw [spectralPartOnRange_def, ← apply_rieszProjection hC.isIn_resolventSet (y : E), hEq]

/-- The kernel `N = ker P` of the Riesz projection is invariant under `A`. -/
theorem isInvariant_ker_rieszProjection {A : E →ₗ.[ℂ] E} {C : Cycle}
    (hC : C.IsIn A.resolventSet) :
    A.IsInvariant (LinearMap.ker (rieszProjection A C).toLinearMap) := by
  rw [LinearPMap.isInvariant_iff]
  intro x hx
  change rieszProjection A C (A x) = 0
  rw [rieszProjection_apply_comm hC x]
  have hx0 : (⟨rieszProjection A C (x : E),
      rieszProjection_mem_domain hC (x : E)⟩ : A.domain) = 0 :=
    Subtype.ext hx
  rw [hx0]
  exact A.map_zero

/-- The **closed part of `A` on the complementary subspace `N = ker P`**, defined via
`LinearPMap.restrict`. -/
def spectralPartOnKer {A : E →ₗ.[ℂ] E} {C : Cycle} (hC : C.IsIn A.resolventSet) :
    LinearMap.ker (rieszProjection A C).toLinearMap →ₗ.[ℂ]
      LinearMap.ker (rieszProjection A C).toLinearMap :=
  A.restrict (isInvariant_ker_rieszProjection hC).apply_mem

/-- Unfolding lemma for `spectralPartOnKer`. -/
theorem spectralPartOnKer_def {A : E →ₗ.[ℂ] E} {C : Cycle} (hC : C.IsIn A.resolventSet) :
    spectralPartOnKer hC = A.restrict (isInvariant_ker_rieszProjection hC).apply_mem := by
  rw [spectralPartOnKer]

/-- Membership in the domain of `spectralPartOnKer hC`. -/
@[simp]
theorem mem_spectralPartOnKer_domain {A : E →ₗ.[ℂ] E} {C : Cycle} (hC : C.IsIn A.resolventSet)
    {x : LinearMap.ker (rieszProjection A C).toLinearMap} :
    x ∈ (spectralPartOnKer hC).domain ↔ (x : E) ∈ A.domain := by
  rw [spectralPartOnKer_def, LinearPMap.mem_restrict_domain]

/-- Action of `spectralPartOnKer hC` in the ambient space `E`. -/
@[simp]
theorem coe_spectralPartOnKer_apply {A : E →ₗ.[ℂ] E} {C : Cycle} (hC : C.IsIn A.resolventSet)
    (x : (spectralPartOnKer hC).domain) :
    ((spectralPartOnKer hC x : LinearMap.ker (rieszProjection A C).toLinearMap) : E) =
      A ⟨((x : LinearMap.ker (rieszProjection A C).toLinearMap) : E),
        (mem_spectralPartOnKer_domain hC).1 x.2⟩ := by
  unfold spectralPartOnKer
  exact LinearPMap.coe_restrict_apply (isInvariant_ker_rieszProjection hC).apply_mem x

private theorem mem_resolventSet_of_mem_range_ker {A : E →ₗ.[ℂ] E} {W : Set ℂ} {C : Cycle}
    (hC : IsSpectralCycle A W C) {z : ℂ}
    (hM : z ∈ _root_.resolventSet ℂ (spectralPartOnRange hC))
    (hN : z ∈ (spectralPartOnKer hC.isIn_resolventSet).resolventSet) :
    z ∈ A.resolventSet := by
  let P := rieszProjection A C
  let M := LinearMap.range P.toLinearMap
  let N := LinearMap.ker P.toLinearMap
  let P_M : E →L[ℂ] M := P.codRestrict M fun x ↦ ⟨x, rfl⟩
  let Q_N : E →L[ℂ] N := (1 - P).codRestrict N fun x ↦ by
    change P (x - P x) = 0
    rw [P.map_sub, rieszProjection_apply_idem hC, sub_self]
  have hMres := IsUnit.isResolventAt_toPMap_top hM
  let R_M : M →L[ℂ] M := ((hM.unit⁻¹ : (M →L[ℂ] M)ˣ) : M →L[ℂ] M)
  let R_N : N →L[ℂ] N := (spectralPartOnKer hC.isIn_resolventSet).resolvent z
  let R : E →L[ℂ] E := M.subtypeL ∘L R_M ∘L P_M + N.subtypeL ∘L R_N ∘L Q_N
  have hRM_right : ∀ u : M, z • (R_M u : E) - (spectralPartOnRange hC (R_M u) : E) = (u : E) :=
    fun u ↦ congrArg Subtype.val (hMres.smul_sub_apply u)
  have hRM_left : ∀ u : M, R_M (z • u - spectralPartOnRange hC u) = u :=
    fun u ↦ hMres.apply_smul_sub ⟨u, Submodule.mem_top⟩
  refine LinearPMap.IsResolventAt.mem_resolventSet (R := R) ⟨fun y ↦ ?_, fun y ↦ ?_, fun x ↦ ?_⟩
  · exact A.domain.add_mem (range_rieszProjection_le_domain hC (R_M (P_M y)).2)
      ((mem_spectralPartOnKer_domain hC.isIn_resolventSet).1
        (LinearPMap.resolvent_mem_domain hN (Q_N y)))
  · have hmem1 : (R_M (P_M y) : E) ∈ A.domain :=
      range_rieszProjection_le_domain hC (R_M (P_M y)).2
    have hmem2 : (R_N (Q_N y) : E) ∈ A.domain :=
      (mem_spectralPartOnKer_domain hC.isIn_resolventSet).1
        (LinearPMap.resolvent_mem_domain hN (Q_N y))
    have hsum : (⟨R y, A.domain.add_mem hmem1 hmem2⟩ : A.domain) =
        ⟨(R_M (P_M y) : E), hmem1⟩ + ⟨(R_N (Q_N y) : E), hmem2⟩ := rfl
    rw [hsum, A.map_add]
    have hA1 : A ⟨(R_M (P_M y) : E), hmem1⟩ = (spectralPartOnRange hC (R_M (P_M y)) : E) :=
      (coe_spectralPartOnRange_apply hC (R_M (P_M y))).symm
    have hN_eq : z • (R_N (Q_N y) : E) - A ⟨(R_N (Q_N y) : E), hmem2⟩ = (Q_N y : E) := by
      have h := congrArg Subtype.val (LinearPMap.smul_sub_apply_resolvent hN (Q_N y))
      change z • (R_N (Q_N y) : E) -
          ((spectralPartOnKer hC.isIn_resolventSet
            ⟨R_N (Q_N y), LinearPMap.resolvent_mem_domain hN (Q_N y)⟩ : N) : E) = (Q_N y : E) at h
      rw [coe_spectralPartOnKer_apply] at h
      exact h
    have hy_split : (P_M y : E) + (Q_N y : E) = y := by
      change P y + (y - P y) = y
      abel
    calc z • R y - (A ⟨(R_M (P_M y) : E), hmem1⟩ + A ⟨(R_N (Q_N y) : E), hmem2⟩)
        = (z • (R_M (P_M y) : E) - (spectralPartOnRange hC (R_M (P_M y)) : E)) +
          (z • (R_N (Q_N y) : E) - A ⟨(R_N (Q_N y) : E), hmem2⟩) := by
          rw [hA1]
          change z • ((R_M (P_M y) : E) + (R_N (Q_N y) : E)) - _ = _
          rw [smul_add]
          abel
      _ = (P_M y : E) + (Q_N y : E) := by rw [hRM_right (P_M y), hN_eq]
      _ = y := hy_split
  · have hPx_dom : P (x : E) ∈ A.domain := rieszProjection_mem_domain hC.isIn_resolventSet (x : E)
    have hQx_dom : (Q_N (x : E) : E) ∈ A.domain := A.domain.sub_mem x.2 hPx_dom
    have hPM_eq : P_M (z • (x : E) - A x) =
        z • P_M (x : E) - spectralPartOnRange hC (P_M (x : E)) := by
      apply Subtype.ext
      change P (z • (x : E) - A x) = z • P (x : E) - (spectralPartOnRange hC (P_M (x : E)) : E)
      rw [P.map_sub, P.map_smul, rieszProjection_apply_comm hC.isIn_resolventSet x,
        coe_spectralPartOnRange_apply]
      rfl
    have hQN_eq : Q_N (z • (x : E) - A x) =
        z • Q_N (x : E) - spectralPartOnKer hC.isIn_resolventSet
          ⟨Q_N (x : E), (mem_spectralPartOnKer_domain hC.isIn_resolventSet).2 hQx_dom⟩ := by
      apply Subtype.ext
      change (z • (x : E) - A x) - P (z • (x : E) - A x) =
        z • ((x : E) - P (x : E)) -
          ((spectralPartOnKer hC.isIn_resolventSet ⟨Q_N (x : E), _⟩ : N) : E)
      rw [coe_spectralPartOnKer_apply]
      have hsub_dom : (⟨((⟨Q_N (x : E),
          (mem_spectralPartOnKer_domain hC.isIn_resolventSet).2 hQx_dom⟩ :
            (spectralPartOnKer hC.isIn_resolventSet).domain).1 : E), hQx_dom⟩ : A.domain) =
          x - ⟨P (x : E), hPx_dom⟩ := rfl
      rw [hsub_dom, A.map_sub, P.map_sub, P.map_smul,
        rieszProjection_apply_comm hC.isIn_resolventSet x, smul_sub]
      abel
    have hRN_eq : R_N (Q_N (z • (x : E) - A x)) = Q_N (x : E) := by
      rw [hQN_eq]
      exact LinearPMap.resolvent_smul_sub_apply hN
        ⟨Q_N (x : E), (mem_spectralPartOnKer_domain hC.isIn_resolventSet).2 hQx_dom⟩
    change (R_M (P_M (z • (x : E) - A x)) : E) + (R_N (Q_N (z • (x : E) - A x)) : E) = (x : E)
    rw [hPM_eq, hRM_left, hRN_eq]
    change P (x : E) + ((x : E) - P (x : E)) = (x : E)
    abel

private theorem mem_resolventSet_spectralPartOnRange_of_notMem {A : E →ₗ.[ℂ] E} {W : Set ℂ}
    {C : Cycle} (hC : IsSpectralCycle A W C) {z : ℂ} (hz : z ∉ W) :
    z ∈ _root_.resolventSet ℂ (spectralPartOnRange hC) := by
  let P := rieszProjection A C
  let M := LinearMap.range P.toLinearMap
  set G := (A.spectrum \ W)ᶜ ∩ ({z} : Set ℂ)ᶜ
  have hG : IsOpen G := hC.isClosed_sdiff.isOpen_compl.inter isClosed_singleton.isOpen_compl
  have hWG : W ⊆ G := fun s hs ↦ ⟨fun h ↦ h.2 hs, fun h ↦ hz (mem_singleton_iff.mp h ▸ hs)⟩
  obtain ⟨Γ, hΓ, hnΓ, hwΓ⟩ := hC.isCompact.exists_cycle_windingNumber_eq_one hG hWG
  have hscΓ : IsSpectralCycle A W Γ :=
    { isIn_resolventSet := Cycle.isIn_iff.mpr fun s hs ↦ by
        have hs' := Cycle.isIn_iff.mp hΓ hs
        exact not_not.mp
          ((LinearPMap.mem_spectrum_iff A s).not.mp fun hA ↦ hs'.1.1 ⟨hA, hs'.2⟩)
      subset_spectrum := hC.subset_spectrum
      isCompact := hC.isCompact
      isClosed_sdiff := hC.isClosed_sdiff
      windingNumber_eq_one := hwΓ
      windingNumber_eq_zero := fun s hs ↦ Cycle.isNullHomologous_iff.mp hnΓ s (fun h ↦ h.1 hs) }
  have hP_eq : rieszProjection A Γ = P := rieszProjection_eq_of_isSpectralCycle hscΓ hC
  have hz_not_tr : z ∉ Cycle.trace Γ := fun hztr ↦
    (Cycle.isIn_iff.mp hΓ hztr).1.2 (mem_singleton z)
  have hsub_ne : ∀ s ∈ Cycle.trace Γ, z - s ≠ 0 := fun s hs ↦
    sub_ne_zero.mpr fun h ↦ hz_not_tr (h ▸ hs)
  let ψ : ℂ → ℂ := fun s ↦ (z - s)⁻¹
  have hψ_diff : DifferentiableOn ℂ ψ G :=
    (differentiableOn_const z |>.sub differentiableOn_id).inv fun s hs ↦
      sub_ne_zero.mpr fun h ↦ hs.2 (mem_singleton_iff.mp h.symm)
  have hψ_cont : ContinuousOn ψ (Cycle.trace Γ) :=
    hψ_diff.continuousOn.mono fun s hs ↦ (Cycle.isIn_iff.mp hΓ hs).1
  let S : E →L[ℂ] E := rieszIntegral A ψ Γ
  have hPS : P * S = S := by
    rw [← hP_eq, rieszProjection_def]
    simpa only [one_mul] using rieszIntegral_mul_rieszIntegral hG (differentiableOn_const 1)
      hψ_diff hscΓ (Cycle.isIn_iff.mpr fun s hs ↦ (Cycle.isIn_iff.mp hΓ hs).1) hnΓ
  let S_M : M →L[ℂ] M := (S.comp M.subtypeL).codRestrict M fun y ↦ ⟨S (y : E),
    DFunLike.congr_fun hPS (y : E)⟩
  have hwind_z : Cycle.windingNumber z Γ = 0 :=
    Cycle.isNullHomologous_iff.mp hnΓ z (fun h ↦ h.2 (mem_singleton z))
  have hint_ψ : Cycle.integral ψ Γ = 0 := by
    have hcongr : Cycle.integral ψ Γ = -Cycle.integral (fun s ↦ (s - z)⁻¹) Γ := by
      rw [← neg_one_smul ℂ, ← Cycle.integral_smul]
      refine Cycle.integral_congr fun s _ ↦ ?_
      dsimp only [ψ]
      rw [← neg_sub s z, inv_neg, neg_one_smul]
    have hwn := Cycle.windingNumber_eq_integral_of_not_mem_trace Γ hz_not_tr
    rw [hwind_z] at hwn
    have h2pi : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ ≠ 0 :=
      inv_ne_zero (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
    have h0 : Cycle.integral (fun s ↦ (s - z)⁻¹) Γ = 0 :=
      (mul_eq_zero.mp hwn.symm).resolve_left h2pi
    rw [hcongr, h0, neg_zero]
  have hkey : ∀ x : E,
      z • S x - A ⟨S x, rieszIntegral_mem_domain hscΓ.isIn_resolventSet hψ_cont x⟩ = P x :=
    fun x ↦ by
      rw [apply_rieszIntegral hscΓ.isIn_resolventSet hψ_cont x, hint_ψ, mul_zero, zero_smul,
        sub_zero]
      have hsub_eq : z • S x - rieszIntegral A (fun s ↦ s * ψ s) Γ x =
          rieszIntegral A (fun s ↦ (z - s) * ψ s) Γ x := by
        have h1 : rieszIntegral A (fun s ↦ z * ψ s) Γ x = z • S x := by
          rw [rieszIntegral_const_smul]; rfl
        have hcont1 : ContinuousOn (fun s ↦ z * ψ s) (Cycle.trace Γ) :=
          continuousOn_const.mul hψ_cont
        have hcont2 : ContinuousOn (fun s ↦ s * ψ s) (Cycle.trace Γ) :=
          continuousOn_id.mul hψ_cont
        rw [← h1, ← sub_apply,
          ← rieszIntegral_sub hscΓ.isIn_resolventSet hcont1 hcont2]
        exact DFunLike.congr_fun (rieszIntegral_congr fun s _ ↦ by ring) x
      rw [hsub_eq, ← hP_eq, rieszProjection_def]
      exact DFunLike.congr_fun (rieszIntegral_congr fun s hs ↦ mul_inv_cancel₀ (hsub_ne s hs)) x
  have hright : (algebraMap ℂ (M →L[ℂ] M) z - spectralPartOnRange hC) * S_M = 1 := by
    ext y
    change z • S (y : E) - (spectralPartOnRange hC (S_M y) : E) = (y : E)
    rw [coe_spectralPartOnRange_apply]
    change z • S (y : E) - A ⟨S (y : E), _⟩ = (y : E)
    rw [hkey (y : E)]
    obtain ⟨u, hu⟩ := y.2
    have hu' : P u = (y : E) := hu
    rw [← hu', rieszProjection_apply_idem hC]
  have hleft : S_M * (algebraMap ℂ (M →L[ℂ] M) z - spectralPartOnRange hC) = 1 := by
    ext y
    change S (z • (y : E) - (spectralPartOnRange hC y : E)) = (y : E)
    rw [coe_spectralPartOnRange_apply, S.map_sub, S.map_smul,
      rieszIntegral_apply_comm hscΓ.isIn_resolventSet hψ_cont
        ⟨(y : E), range_rieszProjection_le_domain hC y.2⟩, hkey (y : E)]
    obtain ⟨u, hu⟩ := y.2
    have hu' : P u = (y : E) := hu
    rw [← hu', rieszProjection_apply_idem hC]
  exact _root_.spectrum.mem_resolventSet_of_left_right_inverse hright hleft

private theorem mem_resolventSet_spectralPartOnKer_of_mem {A : E →ₗ.[ℂ] E} {W : Set ℂ}
    {C : Cycle} (hC : IsSpectralCycle A W C) {z : ℂ} (hz : z ∈ W) :
    z ∈ (spectralPartOnKer hC.isIn_resolventSet).resolventSet := by
  let P := rieszProjection A C
  let N := LinearMap.ker P.toLinearMap
  have hz_not_tr : z ∉ Cycle.trace C := fun hztr ↦
    (LinearPMap.mem_spectrum_iff A z).mp (hC.subset_spectrum hz)
      (Cycle.isIn_iff.mp hC.isIn_resolventSet hztr)
  have hsub_ne : ∀ s ∈ Cycle.trace C, s - z ≠ 0 := fun s hs ↦
    sub_ne_zero.mpr fun h ↦ hz_not_tr (h ▸ hs)
  let ψ : ℂ → ℂ := fun s ↦ (s - z)⁻¹
  have hψ_cont : ContinuousOn ψ (Cycle.trace C) :=
    (continuousOn_id.sub continuousOn_const).inv₀ hsub_ne
  let T : E →L[ℂ] E := rieszIntegral A ψ C
  have hPT : P * T = T * P := by
    dsimp only [P, T]
    rw [rieszProjection_def]
    exact rieszIntegral_comm_rieszIntegral hC.isIn_resolventSet continuousOn_const
      hC.isIn_resolventSet hψ_cont
  let T_N : N →L[ℂ] N := (T.comp N.subtypeL).codRestrict N fun y ↦ by
    change (P * T) (y : E) = 0
    rw [hPT]
    change T (P (y : E)) = 0
    rw [show P (y : E) = 0 from y.2, T.map_zero]
  have hint_ψ : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * Cycle.integral ψ C = 1 := by
    rw [← Cycle.windingNumber_eq_integral_of_not_mem_trace C hz_not_tr,
      hC.windingNumber_eq_one z hz]
  have hkey : ∀ x : E,
      z • T x - A ⟨T x, rieszIntegral_mem_domain hC.isIn_resolventSet hψ_cont x⟩ = x - P x :=
    fun x ↦ by
      rw [apply_rieszIntegral hC.isIn_resolventSet hψ_cont x, hint_ψ, one_smul]
      have hsub_eq : z • T x - rieszIntegral A (fun s ↦ s * ψ s) C x = -P x := by
        have h1 : rieszIntegral A (fun s ↦ z * ψ s) C x = z • T x := by
          rw [rieszIntegral_const_smul]; rfl
        have hcont1 : ContinuousOn (fun s ↦ z * ψ s) (Cycle.trace C) :=
          continuousOn_const.mul hψ_cont
        have hcont2 : ContinuousOn (fun s ↦ s * ψ s) (Cycle.trace C) :=
          continuousOn_id.mul hψ_cont
        rw [← h1, ← sub_apply,
          ← rieszIntegral_sub hC.isIn_resolventSet hcont1 hcont2]
        have hcongr : rieszIntegral A (fun s ↦ z * ψ s - s * ψ s) C = (-1 : ℂ) • P := by
          dsimp only [P]
          rw [rieszProjection_def, ← rieszIntegral_const_smul]
          refine rieszIntegral_congr fun s hs ↦ ?_
          have hne := hsub_ne s hs
          calc z * (s - z)⁻¹ - s * (s - z)⁻¹ = -(s - z) * (s - z)⁻¹ := by ring
            _ = -1 * 1 := by rw [neg_mul, mul_inv_cancel₀ hne, mul_one]
        rw [hcongr]
        simp
      calc z • T x - (rieszIntegral A (fun s ↦ s * ψ s) C x - x)
          = (z • T x - rieszIntegral A (fun s ↦ s * ψ s) C x) + x := by abel
        _ = -P x + x := by rw [hsub_eq]
        _ = x - P x := by abel
  refine LinearPMap.IsResolventAt.mem_resolventSet (R := T_N) ⟨fun y ↦ ?_, fun y ↦ ?_, fun x ↦ ?_⟩
  · exact (mem_spectralPartOnKer_domain hC.isIn_resolventSet).2
      (rieszIntegral_mem_domain hC.isIn_resolventSet hψ_cont (y : E))
  · refine Subtype.ext ?_
    change z • T (y : E) - ((spectralPartOnKer hC.isIn_resolventSet ⟨T_N y, _⟩ : N) : E) = (y : E)
    rw [coe_spectralPartOnKer_apply]
    have hy := hkey (y : E)
    rw [show P (y : E) = 0 from y.2, sub_zero] at hy
    exact hy
  · refine Subtype.ext ?_
    have hxdom : ((x : N) : E) ∈ A.domain :=
      (mem_spectralPartOnKer_domain hC.isIn_resolventSet).1 x.2
    change T (z • ((x : N) : E) - ((spectralPartOnKer hC.isIn_resolventSet x : N) : E)) =
      ((x : N) : E)
    rw [coe_spectralPartOnKer_apply, T.map_sub, T.map_smul,
      rieszIntegral_apply_comm hC.isIn_resolventSet hψ_cont ⟨_, hxdom⟩, hkey _,
      show P ((x : N) : E) = 0 from x.1.2, sub_zero]

/-- **Spectral Decomposition Theorem (bounded part).** The spectrum of the bounded restriction
`A_M = spectralPartOnRange hC` equals `W`. -/
theorem spectrum_spectralPartOnRange {A : E →ₗ.[ℂ] E} {W : Set ℂ} {C : Cycle}
    (hC : IsSpectralCycle A W C) :
    _root_.spectrum ℂ (spectralPartOnRange hC) = W := by
  ext z
  constructor
  · intro hz
    by_contra hzW
    exact hz (mem_resolventSet_spectralPartOnRange_of_notMem hC hzW)
  · intro hzW hzres
    have hzA := mem_resolventSet_of_mem_range_ker hC hzres
      (mem_resolventSet_spectralPartOnKer_of_mem hC hzW)
    exact (LinearPMap.mem_spectrum_iff A z).mp (hC.subset_spectrum hzW) hzA

end SpectralDecomposition

end Papers.arxiv_1407_0216.SturmLiouville

end
