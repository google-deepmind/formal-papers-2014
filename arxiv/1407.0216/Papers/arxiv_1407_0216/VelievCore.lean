module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alp Arslan Kirac, "On the Riesz Basisness
   of Systems Composed of Root Functions of Periodic Boundary Value Problems", arXiv:1407.0216,
   https://arxiv.org/abs/1407.0216. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1407_0216.FourierModes
public import Papers.arxiv_1407_0216.NormalSystems

import Papers.arxiv_1407_0216.FourierAsymptotics

/-!
# Nonself-Adjoint Periodic and Antiperiodic Sturm–Liouville Operators: Shkalikov–Veliev Core

Proof of the Shkalikov–Veliev Riesz-basis equivalence theorem (`arXiv:1407.0216v1`, Theorem 2,
lines 207–219) for normal systems of root functions of periodic ($\nu = 0$)
and antiperiodic ($\nu = 1$) Sturm–Liouville (Hill) operators on $L^2([0, 1]; \mathbb{C})$ under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-1407.0216».SturmLiouville.normalCutoff`,
  `Papers.«arxiv-1407.0216».SturmLiouville.normalEquiv`,
  `Papers.«arxiv-1407.0216».SturmLiouville.normalPairVec`,
  `Papers.«arxiv-1407.0216».SturmLiouville.isPairNormalBasis_normalPairVec`: canonical extraction of
  the high-frequency pair basis $(\Psi_{m, 0}, \Psi_{m, 1})$ from a normal system of root functions
  `IsNormalRootSystem ν q Φ`.
* `Papers.«arxiv-1407.0216».SturmLiouville.dense_span_range_of_isNormalRootSystem`: completeness
  (density of the $\mathbb{C}$-linear span) of every normal system of root functions in
  $L^2([0, 1]; \mathbb{C})$.
* `Papers.«arxiv-1407.0216».SturmLiouville.veliev_rieszBasis_tfae`,
  `Papers.«arxiv-1407.0216».SturmLiouville.veliev_rieszBasis_iff`: the Shkalikov–Veliev criterion
  (Theorem 2), proving the equivalence between:
  (i) $\Phi$ forming a Riesz basis of $L^2([0, 1]; \mathbb{C})$,
  (ii) finiteness of Jordan chains together with $u_{m, j} \sim v_{m, j}$ on simple pairs for both
  $j \in \{0, 1\}$, and
  (iii) finiteness of Jordan chains together with $u_{m, j} \sim v_{m, j}$ on simple pairs for at
  least one $j \in \{0, 1\}$.

## Source correspondence

* Normal system pair indexing, completeness, and Theorem 2 (lines 159–162,
  207–219): `Papers.«arxiv-1407.0216».SturmLiouville.normalPairVec`,
  `Papers.«arxiv-1407.0216».SturmLiouville.dense_span_range_of_isNormalRootSystem`,
  `Papers.«arxiv-1407.0216».SturmLiouville.veliev_rieszBasis_tfae`,
  `Papers.«arxiv-1407.0216».SturmLiouville.veliev_rieszBasis_iff`.
-/

public section

noncomputable section

namespace Papers.arxiv_1407_0216.SturmLiouville

open Complex Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Real Topology lp

/-! ### High-frequency pair extraction and completeness of normal root systems -/

/-- The high-frequency cutoff index $N_0 \ge \mathrm{spectralThreshold}\,\nu\,q$ associated to a
normal system of root functions `hΦ : IsNormalRootSystem ν q Φ`. -/
def normalCutoff {ν : ℕ} {q : ℝ → ℂ} {ι : Type*} {Φ : ι → HillSpace}
    (hΦ : IsNormalRootSystem ν q Φ) : ℕ :=
  hΦ.decomp.choose

/-- The high-frequency cutoff `normalCutoff hΦ` is at least `spectralThreshold ν q`. -/
theorem spectralThreshold_le_normalCutoff {ν : ℕ} {q : ℝ → ℂ} {ι : Type*} {Φ : ι → HillSpace}
    (hΦ : IsNormalRootSystem ν q Φ) :
    spectralThreshold ν q ≤ normalCutoff hΦ :=
  hΦ.decomp.choose_spec.choose_spec.1

/-- The partition equivalence `Fin (2 * N₀ + 1 + ν) ⊕ ({m : ℕ // N₀ < m} × Fin 2) ≃ ι`
associated to `hΦ : IsNormalRootSystem ν q Φ`. -/
def normalEquiv {ν : ℕ} {q : ℝ → ℂ} {ι : Type*} {Φ : ι → HillSpace}
    (hΦ : IsNormalRootSystem ν q Φ) :
    Fin (2 * normalCutoff hΦ + 1 + ν) ⊕ ({m : ℕ // normalCutoff hΦ < m} × Fin 2) ≃ ι :=
  hΦ.decomp.choose_spec.choose

/-- The $j$-th high-frequency root vector $\Psi_{m, j}$ ($j \in \{0, 1\}$) of a normal system
`hΦ : IsNormalRootSystem ν q Φ` for $m > \mathrm{normalCutoff}\,hΦ$ (and $0$ otherwise). -/
def normalPairVec {ν : ℕ} {q : ℝ → ℂ} {ι : Type*} {Φ : ι → HillSpace}
    (hΦ : IsNormalRootSystem ν q Φ) (j : Fin 2) (m : ℕ) : HillSpace :=
  if hm : normalCutoff hΦ < m then
    Φ (normalEquiv hΦ (Sum.inr (⟨m, hm⟩, j)))
  else 0

theorem normalPairVec_def {ν : ℕ} {q : ℝ → ℂ} {ι : Type*} {Φ : ι → HillSpace}
    (hΦ : IsNormalRootSystem ν q Φ) (j : Fin 2) (m : ℕ) :
    normalPairVec hΦ j m =
      if hm : normalCutoff hΦ < m then
        Φ (normalEquiv hΦ (Sum.inr (⟨m, hm⟩, j)))
      else 0 := by rfl

/-- Evaluation of `normalPairVec hΦ j m` for $m > \mathrm{normalCutoff}\,hΦ$. -/
theorem normalPairVec_of_gt {ν : ℕ} {q : ℝ → ℂ} {ι : Type*} {Φ : ι → HillSpace}
    (hΦ : IsNormalRootSystem ν q Φ) (j : Fin 2) {m : ℕ} (hm : normalCutoff hΦ < m) :
    normalPairVec hΦ j m = Φ (normalEquiv hΦ (Sum.inr (⟨m, hm⟩, j))) := by
  simp [normalPairVec, hm]

/-- For every $m > \mathrm{normalCutoff}\,hΦ$, `(normalPairVec hΦ 0 m, normalPairVec hΦ 1 m)` is a
normal pair basis of `range (pairProjection ν q m)`. -/
theorem isPairNormalBasis_normalPairVec {ν : ℕ} {q : ℝ → ℂ} {ι : Type*} {Φ : ι → HillSpace}
    (hΦ : IsNormalRootSystem ν q Φ) {m : ℕ} (hm : normalCutoff hΦ < m) :
    IsPairNormalBasis ν q m (normalPairVec hΦ 0 m) (normalPairVec hΦ 1 m) := by
  rw [normalPairVec_of_gt hΦ 0 hm, normalPairVec_of_gt hΦ 1 hm]
  exact hΦ.decomp.choose_spec.choose_spec.2.2.2 ⟨m, hm⟩

/-- **Completeness of normal root systems**: for every $q \in L^1([0, 1])$ and $\nu \in \{0, 1\}$,
the $\mathbb{C}$-linear span of any normal system of root functions is dense in `HillSpace`. -/
theorem dense_span_range_of_isNormalRootSystem {ν : ℕ} (hν : ν = 0 ∨ ν = 1) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) {ι : Type*} {Φ : ι → HillSpace}
    (hΦ : IsNormalRootSystem ν q Φ) :
    Dense (Submodule.span ℂ (Set.range Φ) : Set HillSpace) := by
  let N₀ : ℕ := normalCutoff hΦ
  let σ := normalEquiv hΦ
  let S : Submodule ℂ HillSpace := Submodule.span ℂ (Set.range Φ)
  have hN₀ : spectralThreshold ν q ≤ N₀ := spectralThreshold_le_normalCutoff hΦ
  have hlow_span :
      Submodule.span ℂ (Set.range fun j : Fin (2 * N₀ + 1 + ν) ↦ Φ (σ (Sum.inl j))) =
        LinearMap.range (cumulativeProjection ν q N₀).toLinearMap :=
    hΦ.decomp.choose_spec.choose_spec.2.2.1
  have hmem_cum : ∀ M : ℕ, N₀ ≤ M → ∀ f : HillSpace, cumulativeProjection ν q M f ∈ S := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base =>
      intro f
      have hf_rng : cumulativeProjection ν q N₀ f ∈
          LinearMap.range (cumulativeProjection ν q N₀).toLinearMap := ⟨f, rfl⟩
      rw [← hlow_span] at hf_rng
      refine Submodule.span_mono ?_ hf_rng
      rintro _ ⟨j, rfl⟩
      exact ⟨σ (Sum.inl j), rfl⟩
    | succ M hM ih =>
      intro f
      rw [cumulativeProjection_succ hν hq (hN₀.trans hM), add_apply]
      refine S.add_mem (ih f) ?_
      have hpair := isPairNormalBasis_normalPairVec hΦ (by omega : normalCutoff hΦ < M + 1)
      rw [isPairNormalBasis_def] at hpair
      have hf_pair : pairProjection ν q (M + 1) f ∈
          LinearMap.range (pairProjection ν q (M + 1)).toLinearMap := ⟨f, rfl⟩
      rw [← hpair.2.1] at hf_pair
      refine Submodule.span_mono ?_ hf_pair
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact ⟨_, (normalPairVec_of_gt hΦ 0 (by omega : normalCutoff hΦ < M + 1)).symm⟩
      · exact ⟨_, (normalPairVec_of_gt hΦ 1 (by omega : normalCutoff hΦ < M + 1)).symm⟩
  rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff]
  intro f _
  exact S.isClosed_topologicalClosure.mem_of_tendsto (tendsto_cumulativeProjection_apply hν hq f)
    (Filter.eventually_atTop.mpr ⟨N₀, fun M hM ↦ S.le_topologicalClosure (hmem_cum M hM f)⟩)

/-! ### Uniform sup-norm and Riemann–Lebesgue decay for Jordan-chain associated functions -/

private lemma exists_sup_bound_hillRep_of_sub_smul_eq {ν : ℕ} (hν : ν = 0 ∨ ν = 1) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C_sup > 0, ∀ m : ℕ, spectralThreshold ν q ≤ m → ∀ lam : ℂ,
      ‖lam - unperturbedEigenvalue ν (m : ℤ)‖ ≤ localizationRadius q →
      ∀ Ψ₀ Ψ₁ : (hillOperator q ((-1 : ℂ) ^ ν)).domain,
        ‖(Ψ₀ : HillSpace)‖ ≤ 1 →
        ‖(Ψ₁ : HillSpace)‖ ≤ B →
        hillOperator q ((-1 : ℂ) ^ ν) Ψ₁ - lam • (Ψ₁ : HillSpace) = (Ψ₀ : HillSpace) →
        ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖hillRep Ψ₁ x‖ ≤ C_sup := by
  have hrad_pos : 0 < localizationRadius q := localizationRadius_pos q
  obtain ⟨N₁, hN₁, hsep⟩ := exists_eigenvalueShift_separation ν (localizationRadius q)
  obtain ⟨C₂, hC₂, hsq_conv⟩ := exists_tsum_inv_sq_mul_sub_sq_le
  let S_hi : ℝ := 2 / localizationRadius q ^ 2 + C₂ + 1
  have hS_hi_pos : 0 < S_hi := by positivity
  let fin_set : Finset ℕ := Finset.Icc (spectralThreshold ν q) (max (spectralThreshold ν q) N₁)
  let S_lo : ℝ := fin_set.sup' ⟨spectralThreshold ν q, Finset.left_mem_Icc.mpr (le_max_left _ _)⟩
    fun m : ℕ ↦ ∑' k : ℤ,
      1 / ‖(unperturbedEigenvalue ν (m : ℤ) + (localizationRadius q : ℂ)) -
        unperturbedEigenvalue ν k‖ ^ 2
  let S_max : ℝ := max S_hi S_lo
  have hS_max_pos : 0 < S_max := lt_of_lt_of_le hS_hi_pos (le_max_left _ _)
  let g_bound : ℝ := 2 * localizationRadius q * B + 1
  refine ⟨2 * Real.sqrt S_max * g_bound + 1, by positivity,
    fun m hm lam hlam Ψ₀ Ψ₁ hΨ₀_norm hΨ₁_norm hchain x hx ↦ ?_⟩
  let z_m : ℂ := unperturbedEigenvalue ν (m : ℤ) + (localizationRadius q : ℂ)
  have hz_sph : z_m ∈ Metric.sphere (unperturbedEigenvalue ν (m : ℤ)) (localizationRadius q) := by
    rw [mem_sphere, dist_eq_norm]
    simp [z_m, abs_of_pos hrad_pos]
  obtain ⟨hz_ne, hK_le⟩ := exterior_bound_of_sphere_pair hν hq hm hz_sph
  have hK_lt : ‖birmanSchwingerOp ν q z_m‖ < 1 := by linarith
  let g : HillSpace := z_m • (Ψ₁ : HillSpace) - hillOperator q ((-1 : ℂ) ^ ν) Ψ₁
  have hg_eq : g = (z_m - lam) • (Ψ₁ : HillSpace) - (Ψ₀ : HillSpace) := by
    dsimp only [g]
    have hL : hillOperator q ((-1 : ℂ) ^ ν) Ψ₁ = lam • (Ψ₁ : HillSpace) + (Ψ₀ : HillSpace) :=
      sub_eq_iff_eq_add'.mp hchain
    rw [hL, sub_smul]
    abel
  have hz_lam : ‖z_m - lam‖ ≤ 2 * localizationRadius q := by
    calc
      ‖z_m - lam‖ = ‖(z_m - unperturbedEigenvalue ν (m : ℤ)) +
          (unperturbedEigenvalue ν (m : ℤ) - lam)‖ := by ring_nf
      _ ≤ ‖z_m - unperturbedEigenvalue ν (m : ℤ)‖ + ‖unperturbedEigenvalue ν (m : ℤ) - lam‖ :=
        norm_add_le _ _
      _ = localizationRadius q + ‖lam - unperturbedEigenvalue ν (m : ℤ)‖ := by
        rw [mem_sphere, dist_eq_norm] at hz_sph
        rw [hz_sph, norm_sub_rev]
      _ ≤ 2 * localizationRadius q := by linarith
  have hg_norm : ‖g‖ ≤ g_bound := by
    rw [hg_eq]
    calc
      ‖(z_m - lam) • (Ψ₁ : HillSpace) - (Ψ₀ : HillSpace)‖
          ≤ ‖(z_m - lam) • (Ψ₁ : HillSpace)‖ + ‖(Ψ₀ : HillSpace)‖ := norm_sub_le _ _
      _ = ‖z_m - lam‖ * ‖(Ψ₁ : HillSpace)‖ + ‖(Ψ₀ : HillSpace)‖ := by rw [norm_smul]
      _ ≤ (2 * localizationRadius q) * B + 1 := by gcongr
  let hres := isResolventAt_hillOperator_of_norm_birmanSchwingerOp_lt_one hν hq hz_ne hK_lt
  let Ψ₁' : (hillOperator q ((-1 : ℂ) ^ ν)).domain :=
    ⟨(hillOperator q ((-1 : ℂ) ^ ν)).resolvent z_m g,
      LinearPMap.resolvent_mem_domain hres.mem_resolventSet g⟩
  have hΨ₁'_val : (Ψ₁' : HillSpace) = (Ψ₁ : HillSpace) := by
    change (hillOperator q ((-1 : ℂ) ^ ν)).resolvent z_m g = (Ψ₁ : HillSpace)
    rw [LinearPMap.resolvent_eq_of_isResolventAt hres]
    exact hres.apply_smul_sub Ψ₁
  have hrep_eq : hillRep Ψ₁ x = hillRep Ψ₁' x := by
    have hae : hillRep Ψ₁ =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] hillRep Ψ₁' := by
      filter_upwards [coeFn_eq_hillRep Ψ₁, coeFn_eq_hillRep Ψ₁'] with t ht₁ ht₂
      rw [← ht₁, ← ht₂, hΨ₁'_val]
    exact Measure.eqOn_Icc_of_ae_eq volume zero_ne_one hae
      (continuousOn_hillRep Ψ₁) (continuousOn_hillRep Ψ₁') hx
  have hsum_le : (∑' k : ℤ, 1 / ‖z_m - unperturbedEigenvalue ν k‖ ^ 2) ≤ S_max := by
    by_cases hm_le : m ≤ max (spectralThreshold ν q) N₁
    · exact (Finset.le_sup' (fun n : ℕ ↦ ∑' k : ℤ,
        1 / ‖(unperturbedEigenvalue ν (n : ℤ) + (localizationRadius q : ℂ)) -
          unperturbedEigenvalue ν k‖ ^ 2)
        (Finset.mem_Icc.mpr ⟨hm, hm_le⟩)).trans (le_max_right _ _)
    · push Not at hm_le
      have hm_N₁ : N₁ ≤ m := le_of_lt (lt_of_le_of_lt (le_max_right _ _) hm_le)
      have hz_rad : ‖z_m - unperturbedEigenvalue ν (m : ℤ)‖ ≤ localizationRadius q := by
        rw [mem_sphere, dist_eq_norm] at hz_sph; exact hz_sph.le
      obtain ⟨hsep_main, _⟩ := hsep m hm_N₁ z_m hz_rad
      let K : ℕ := 2 * m + ν
      have hK1 : 1 ≤ K := by dsimp only [K]; omega
      let f : ℤ → ℝ := fun k ↦ 1 / ‖z_m - unperturbedEigenvalue ν k‖ ^ 2
      let f_pair : ℤ → ℝ := fun k ↦
        if k = (m : ℤ) ∨ k = -(m : ℤ) - (ν : ℤ) then 1 / localizationRadius q ^ 2 else 0
      let f_tail : ℤ → ℝ := fun k ↦
        if k = (m : ℤ) ∨ k = -(m : ℤ) - (ν : ℤ) then 0 else
          1 / ‖z_m - unperturbedEigenvalue ν k‖ ^ 2
      have hf_eq : f = fun k ↦ f_pair k + f_tail k := by
        ext k; dsimp only [f, f_pair, f_tail]
        split_ifs with hk
        · rcases hk with rfl | rfl
          · rw [add_zero]
            have hnorm : ‖z_m - unperturbedEigenvalue ν (m : ℤ)‖ = localizationRadius q := by
              rw [mem_sphere, dist_eq_norm] at hz_sph; exact hz_sph
            rw [hnorm]
          · rw [add_zero, unperturbedEigenvalue_neg_sub]
            have hnorm : ‖z_m - unperturbedEigenvalue ν (m : ℤ)‖ = localizationRadius q := by
              rw [mem_sphere, dist_eq_norm] at hz_sph; exact hz_sph
            rw [hnorm]
        · rw [zero_add]
      have hf_pair_sum : Summable f_pair := summable_pair_finset ν m
      have hf_pair_le : (∑' k : ℤ, f_pair k) ≤ 2 * (1 / localizationRadius q ^ 2) :=
        pair_finset_sum_le (by positivity) fun _ _ ↦ le_rfl
      let g_maj : ℤ → ℝ := fun m₁ ↦
        if m₁ = 0 ∨ m₁ = (K : ℤ) then 0 else
          1 / (((m₁ : ℝ) ^ 2) * (((K : ℤ) - m₁ : ℝ) ^ 2))
      have hg_maj_sum : Summable g_maj := summable_inv_sq_mul_sub_sq (K : ℤ)
      let σ_shift : ℤ ≃ ℤ := Equiv.subLeft (m : ℤ)
      have hf_tail_le_maj : ∀ k : ℤ, f_tail k ≤ g_maj (σ_shift k) := fun k ↦ by
        have hσk : σ_shift k = (m : ℤ) - k := rfl
        rw [hσk]
        dsimp only [f_tail, g_maj, K]
        by_cases hk : k = (m : ℤ) ∨ k = -(m : ℤ) - (ν : ℤ)
        · have hk' : (m : ℤ) - k = 0 ∨ (m : ℤ) - k = ((2 * m + ν : ℕ) : ℤ) := by
            push_cast; omega
          simp only [hk, hk', ↓reduceIte, le_rfl]
        · have hk' : ¬ ((m : ℤ) - k = 0 ∨ (m : ℤ) - k = ((2 * m + ν : ℕ) : ℤ)) := by
            push_cast; omega
          simp only [hk, hk', ↓reduceIte]
          have hm1_ne0 : (m : ℤ) - k ≠ 0 := by omega
          have hm1_neK : (m : ℤ) - k ≠ 2 * (m : ℤ) + (ν : ℤ) := by omega
          obtain ⟨_, hgt, _, _⟩ := hsep_main ((m : ℤ) - k) hm1_ne0 hm1_neK
          have hsub_idx : (m : ℤ) - ((m : ℤ) - k) = k := by ring
          rw [hsub_idx, eigenvalueShift_def] at hgt
          let lhs : ℝ := ((|((m : ℤ) - k)| : ℤ) : ℝ) *
            ((|(2 * (m : ℤ) + (ν : ℤ)) - ((m : ℤ) - k)| : ℤ) : ℝ)
          have hgt' : lhs < ‖z_m - unperturbedEigenvalue ν k‖ := by
            dsimp only [lhs]; push_cast at hgt ⊢; exact hgt
          have hpos1 : 0 < lhs := by
            dsimp only [lhs]
            exact mul_pos (Int.cast_pos.mpr (abs_pos.mpr hm1_ne0))
              (Int.cast_pos.mpr (abs_pos.mpr (by omega)))
          have hsq_id : (((m : ℤ) - k : ℤ) : ℝ) ^ 2 *
              (((2 * m + ν : ℕ) : ℤ) - ((m : ℤ) - k) : ℝ) ^ 2 = lhs ^ 2 := by
            dsimp only [lhs]
            push_cast
            rw [mul_pow, sq_abs, sq_abs]
          have hsq_le : (((m : ℤ) - k : ℤ) : ℝ) ^ 2 *
              (((2 * m + ν : ℕ) : ℤ) - ((m : ℤ) - k) : ℝ) ^ 2 ≤
              ‖z_m - unperturbedEigenvalue ν k‖ ^ 2 := by
            rw [hsq_id]
            exact sq_le_sq.mpr (by
              rw [abs_of_pos hpos1, abs_of_pos (hpos1.trans hgt')]
              exact hgt'.le)
          push_cast at hsq_id hsq_le ⊢
          rw [hsq_id] at hsq_le ⊢
          exact one_div_le_one_div_of_le (sq_pos_of_pos hpos1) hsq_le
      have hf_tail_sum : Summable f_tail :=
        Summable.of_nonneg_of_le (fun _ ↦ by dsimp only [f_tail]; split_ifs <;> positivity)
          hf_tail_le_maj (σ_shift.summable_iff.mpr hg_maj_sum)
      have hf_tail_le : (∑' k : ℤ, f_tail k) ≤ C₂ := by
        calc
          (∑' k : ℤ, f_tail k) ≤ ∑' k : ℤ, g_maj (σ_shift k) :=
            hf_tail_sum.tsum_le_tsum hf_tail_le_maj (σ_shift.summable_iff.mpr hg_maj_sum)
          _ = ∑' m₁ : ℤ, g_maj m₁ := σ_shift.tsum_eq g_maj
          _ ≤ C₂ / (K : ℝ) ^ 2 := hsq_conv K hK1
          _ ≤ C₂ := by
            have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) ^ 2 := by
              have : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK1
              nlinarith
            exact div_le_self hC₂.le hK_ge1
      have htsum_eq : (∑' k : ℤ, f k) = (∑' k : ℤ, f_pair k) + (∑' k : ℤ, f_tail k) := by
        rw [hf_eq]
        exact hf_pair_sum.tsum_add hf_tail_sum
      calc
        (∑' k : ℤ, f k) ≤ 2 * (1 / localizationRadius q ^ 2) + C₂ := by
          rw [htsum_eq]; linarith
        _ ≤ S_hi := by
          dsimp only [S_hi]
          linarith [show 2 * (1 / localizationRadius q ^ 2) = 2 / localizationRadius q ^ 2 by ring]
        _ ≤ S_max := le_max_left _ _
  have hres_bnd := norm_hillRep_resolvent_le hν hq hz_ne hK_lt g hx
  have hunp_bnd : ‖unperturbedResolventToContinuous ν z_m g‖ ≤ Real.sqrt S_max * g_bound := by
    calc
      ‖unperturbedResolventToContinuous ν z_m g‖
          ≤ ‖unperturbedResolventToContinuous ν z_m‖ * ‖g‖ :=
        (unperturbedResolventToContinuous ν z_m).le_opNorm g
      _ ≤ Real.sqrt (∑' k : ℤ, 1 / ‖z_m - unperturbedEigenvalue ν k‖ ^ 2) * ‖g‖ :=
        mul_le_mul_of_nonneg_right (norm_unperturbedResolventToContinuous_le hz_ne) (norm_nonneg g)
      _ ≤ Real.sqrt S_max * g_bound :=
        mul_le_mul (Real.sqrt_le_sqrt hsum_le) hg_norm (norm_nonneg _) (Real.sqrt_nonneg _)
  have hinv_le : (1 - ‖birmanSchwingerOp ν q z_m‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  rw [hrep_eq]
  calc
    ‖hillRep Ψ₁' x‖ ≤ (1 - ‖birmanSchwingerOp ν q z_m‖)⁻¹ *
        ‖unperturbedResolventToContinuous ν z_m g‖ := hres_bnd
    _ ≤ 2 * (Real.sqrt S_max * g_bound) :=
      mul_le_mul hinv_le hunp_bnd (norm_nonneg _) (by positivity)
    _ ≤ 2 * Real.sqrt S_max * g_bound + 1 := by linarith

private lemma l1_le_hillSpace_norm_aux (h : HillSpace) :
    (∫ x in Icc (0 : ℝ) 1, ‖h x‖) ≤ ‖h‖ := by
  have hint_sq : Integrable (fun x : ℝ ↦ ‖h x‖ ^ 2) (volume.restrict (Icc (0 : ℝ) 1)) := by
    convert (Lp.memLp h).integrable_norm_rpow (by norm_num) (by norm_num) using 2 with x
    simp
  have hint_norm : Integrable (fun x : ℝ ↦ ‖h x‖) (volume.restrict (Icc (0 : ℝ) 1)) :=
    ((Lp.memLp h).integrable one_le_two).norm
  have hsq : (∫ x in Icc (0 : ℝ) 1, ‖h x‖ ^ 2) = ‖h‖ ^ 2 := by
    have hinner : ⟪h, h⟫_ℂ = ∫ x in Icc (0 : ℝ) 1, ⟪h x, h x⟫_ℂ :=
      MeasureTheory.L2.inner_def h h
    have hre := congrArg Complex.re hinner
    have h_lhs : (⟪h, h⟫_ℂ).re = ‖h‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    have hint_c : Integrable (fun x : ℝ ↦ ⟪h x, h x⟫_ℂ) (volume.restrict (Icc (0 : ℝ) 1)) := by
      have h1 : (fun x : ℝ ↦ ⟪h x, h x⟫_ℂ) = fun x : ℝ ↦ ((‖h x‖ ^ 2 : ℝ) : ℂ) := by
        ext x; rw [inner_self_eq_norm_sq_to_K]; simp
      rw [h1]
      exact hint_sq.ofReal
    have hre_int : (∫ x in Icc (0 : ℝ) 1, ⟪h x, h x⟫_ℂ).re =
        ∫ x in Icc (0 : ℝ) 1, (⟪h x, h x⟫_ℂ).re :=
      (integral_re hint_c).symm
    rw [h_lhs, hre_int] at hre
    have hpt : ∀ x : ℝ, (⟪h x, h x⟫_ℂ).re = ‖h x‖ ^ 2 := fun x ↦ by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    simp_rw [hpt] at hre
    exact hre.symm
  by_cases hh : ‖h‖ = 0
  · have hzero : h = 0 := norm_eq_zero.mp hh
    rw [hzero, norm_zero]
    have hae : (fun x : ℝ ↦ ‖(0 : HillSpace) x‖) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume.restrict (Icc (0 : ℝ) 1))] with x hx
      rw [hx, Pi.zero_apply, norm_zero]
    rw [integral_congr_ae hae, integral_zero]
  · have hpos : 0 < ‖h‖ := lt_of_le_of_ne (norm_nonneg h) (Ne.symm hh)
    have hpt : ∀ x : ℝ, ‖h x‖ ≤ ‖h x‖ ^ 2 / (2 * ‖h‖) + ‖h‖ / 2 := fun x ↦ by
      have hnonneg : 0 ≤ (‖h x‖ - ‖h‖) ^ 2 := sq_nonneg _
      have hcomb : ‖h x‖ ^ 2 / (2 * ‖h‖) + ‖h‖ / 2 = (‖h x‖ ^ 2 + ‖h‖ ^ 2) / (2 * ‖h‖) := by
        field_simp
      rw [hcomb, le_div_iff₀ (by positivity)]
      nlinarith
    have hconst_int : Integrable (fun _ : ℝ ↦ ‖h‖ / 2) (volume.restrict (Icc (0 : ℝ) 1)) :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    have hconst_val : (∫ _ in Icc (0 : ℝ) 1, (‖h‖ / 2)) = ‖h‖ / 2 := by simp
    calc
      (∫ x in Icc (0 : ℝ) 1, ‖h x‖)
          ≤ ∫ x in Icc (0 : ℝ) 1, (‖h x‖ ^ 2 / (2 * ‖h‖) + ‖h‖ / 2) :=
        integral_mono hint_norm ((hint_sq.div_const _).add hconst_int) hpt
      _ = (∫ x in Icc (0 : ℝ) 1, ‖h x‖ ^ 2) / (2 * ‖h‖) + ‖h‖ / 2 := by
        rw [integral_add (hint_sq.div_const _) hconst_int, integral_div, hconst_val]
      _ = ‖h‖ := by
        rw [hsq]
        field_simp
        ring

private lemma exists_trigPoly_approx_l1_aux {q : ℝ → ℂ}
    (hq : IntegrableOn q (Icc (0 : ℝ) 1) volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Finset ℤ) (c : ℤ → ℂ),
      (∫ x in Icc (0 : ℝ) 1, ‖q x - ∑ k ∈ F, c k * hillModeFun 0 k x‖) < ε := by
  let clamp : ℕ → ℂ → ℂ := fun n z ↦ (((n + 1 : ℝ) / max (n + 1 : ℝ) ‖z‖ : ℝ) : ℂ) * z
  have hclamp_cont : ∀ n : ℕ, Continuous (clamp n) := fun n ↦ by
    have hne : ∀ z : ℂ, max (n + 1 : ℝ) ‖z‖ ≠ 0 := fun z ↦ by
      have : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      exact (lt_of_lt_of_le this (le_max_left _ _)).ne'
    have hreal : Continuous (fun z : ℂ ↦ (n + 1 : ℝ) / max (n + 1 : ℝ) ‖z‖) :=
      continuous_const.div (continuous_const.max continuous_norm) hne
    exact (Complex.continuous_ofReal.comp hreal).mul continuous_id
  have hclamp_le : ∀ (n : ℕ) (z : ℂ), ‖clamp n z‖ ≤ (n + 1 : ℝ) := fun n z ↦ by
    dsimp only [clamp]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_mul_eq_mul_div, div_le_iff₀ (lt_of_lt_of_le (by positivity) (le_max_left _ _))]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  have hclamp_sub_le : ∀ (n : ℕ) (z : ℂ), ‖z - clamp n z‖ ≤ ‖z‖ := fun n z ↦ by
    dsimp only [clamp]
    by_cases hz : ‖z‖ ≤ (n + 1 : ℝ)
    · rw [max_eq_left hz, div_self (by positivity), Complex.ofReal_one, one_mul, sub_self,
        norm_zero]
      exact norm_nonneg z
    · push Not at hz
      have hz_pos : 0 < ‖z‖ := lt_trans (by positivity) hz
      rw [max_eq_right hz.le]
      have hfactor : z - (((n + 1 : ℝ) / ‖z‖ : ℝ) : ℂ) * z =
          (((1 - (n + 1 : ℝ) / ‖z‖ : ℝ) : ℂ)) * z := by push_cast; ring
      have hsub_nonneg : 0 ≤ 1 - (n + 1 : ℝ) / ‖z‖ := by
        rw [sub_nonneg, div_le_one hz_pos]
        exact hz.le
      rw [hfactor, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsub_nonneg]
      nlinarith [div_mul_cancel₀ (n + 1 : ℝ) hz_pos.ne']
  have hclamp_tendsto : ∀ x : ℝ, Tendsto (fun n : ℕ ↦ ‖q x - clamp n (q x)‖) Filter.atTop (𝓝 0) :=
    fun x ↦ tendsto_nhds_of_eventually_eq <| by
      obtain ⟨N, hN⟩ := exists_nat_ge ‖q x‖
      filter_upwards [eventually_ge_atTop N] with n hn
      have hle : ‖q x‖ ≤ (n + 1 : ℝ) := by
        calc ‖q x‖ ≤ (N : ℝ) := hN
          _ ≤ (n : ℝ) := Nat.cast_le.mpr hn
          _ ≤ (n + 1 : ℝ) := by linarith
      dsimp only [clamp]
      rw [max_eq_left hle, div_self (by positivity), Complex.ofReal_one, one_mul, sub_self,
        norm_zero]
  have hdct : Tendsto (fun n : ℕ ↦ ∫ x in Icc (0 : ℝ) 1, ‖q x - clamp n (q x)‖)
      Filter.atTop (𝓝 (∫ _ in Icc (0 : ℝ) 1, (0 : ℝ))) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ ‖q x‖)
      (fun n ↦ (hq.aestronglyMeasurable.sub
        ((hclamp_cont n).comp_aestronglyMeasurable hq.aestronglyMeasurable)).norm)
      hq.norm
      (fun n ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hclamp_sub_le n (q x))
      (Eventually.of_forall hclamp_tendsto)
  rw [integral_zero] at hdct
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdct (ε / 2) (by positivity)
  have hN_lt : (∫ x in Icc (0 : ℝ) 1, ‖q x - clamp N (q x)‖) < ε / 2 := by
    have h := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at h
    exact h
  have hmemLp : MemLp (fun x ↦ clamp N (q x)) 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
    MemLp.of_bound ((hclamp_cont N).comp_aestronglyMeasurable hq.aestronglyMeasurable) (N + 1 : ℝ)
      (Eventually.of_forall fun x ↦ hclamp_le N (q x))
  set g : HillSpace := hmemLp.toLp (fun x ↦ clamp N (q x))
  have hhasSum : HasSum (fun k : ℤ ↦ ((hillModeBasis 0).repr g k) • hillMode 0 k) g := by
    simpa only [hillModeBasis_apply] using (hillModeBasis 0).hasSum_repr g
  obtain ⟨F, hF⟩ := (Metric.tendsto_nhds.mp hhasSum (ε / 2) (by positivity)).exists
  let c : ℤ → ℂ := fun k ↦ (hillModeBasis 0).repr g k
  refine ⟨F, c, ?_⟩
  let p : ℝ → ℂ := fun x ↦ ∑ k ∈ F, c k * hillModeFun 0 k x
  have hp_int : IntegrableOn p (Icc (0 : ℝ) 1) volume := by
    have hp_cont : Continuous p := by dsimp only [p]; fun_prop
    exact hp_cont.integrableOn_Icc
  have hsum_coe : ∀ G : Finset ℤ, ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)),
      (∑ k ∈ G, c k • hillMode 0 k : HillSpace) x = ∑ k ∈ G, c k * hillModeFun 0 k x := by
    intro G
    classical
    induction G using Finset.induction_on with
    | empty =>
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume.restrict (Icc (0 : ℝ) 1))] with x hx
      simpa using hx
    | insert a s ha ih =>
      filter_upwards [Lp.coeFn_add (c a • hillMode 0 a) (∑ k ∈ s, c k • hillMode 0 k),
        Lp.coeFn_smul (c a) (hillMode 0 a), coeFn_hillMode 0 a, ih] with x hadd hsmul hm hs
      simp only [Finset.sum_insert ha]
      rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, hm, smul_eq_mul, hs]
  have hgp_l1 : (∫ x in Icc (0 : ℝ) 1, ‖clamp N (q x) - p x‖) < ε / 2 := by
    have hae : (fun x ↦ ‖clamp N (q x) - p x‖) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
        fun x ↦ ‖(g - ∑ k ∈ F, c k • hillMode 0 k : HillSpace) x‖ := by
      filter_upwards [Lp.coeFn_sub g (∑ k ∈ F, c k • hillMode 0 k), hmemLp.coeFn_toLp,
        hsum_coe F] with x hsub hg hp'
      rw [hsub, Pi.sub_apply, hg, hp']
    rw [integral_congr_ae hae]
    calc
      (∫ x in Icc (0 : ℝ) 1, ‖(g - ∑ k ∈ F, c k • hillMode 0 k : HillSpace) x‖)
          ≤ ‖g - ∑ k ∈ F, c k • hillMode 0 k‖ := l1_le_hillSpace_norm_aux _
      _ = dist (∑ k ∈ F, c k • hillMode 0 k) g := by rw [dist_comm, dist_eq_norm]
      _ < ε / 2 := hF
  have hqp_int₁ : IntegrableOn (fun x ↦ ‖q x - clamp N (q x)‖) (Icc (0 : ℝ) 1) volume :=
    (hq.sub (hmemLp.integrable one_le_two)).norm
  have hqp_int₂ : IntegrableOn (fun x ↦ ‖clamp N (q x) - p x‖) (Icc (0 : ℝ) 1) volume :=
    ((hmemLp.integrable one_le_two).sub hp_int).norm
  have hqp_int₀ : IntegrableOn (fun x ↦ ‖q x - p x‖) (Icc (0 : ℝ) 1) volume :=
    (hq.sub hp_int).norm
  calc
    (∫ x in Icc (0 : ℝ) 1, ‖q x - p x‖)
        ≤ ∫ x in Icc (0 : ℝ) 1, (‖q x - clamp N (q x)‖ + ‖clamp N (q x) - p x‖) :=
      integral_mono hqp_int₀ (hqp_int₁.add hqp_int₂) fun x ↦ norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = (∫ x in Icc (0 : ℝ) 1, ‖q x - clamp N (q x)‖) +
          (∫ x in Icc (0 : ℝ) 1, ‖clamp N (q x) - p x‖) :=
      integral_add hqp_int₁ hqp_int₂
    _ < ε / 2 + ε / 2 := add_lt_add hN_lt hgp_l1
    _ = ε := add_halves ε

private lemma star_hillModeFun_aux (ν : ℕ) (k : ℤ) (x : ℝ) :
    star (hillModeFun ν k x) =
      Complex.exp (-Complex.I * ((2 * k + (ν : ℤ) : ℤ) : ℂ) * Real.pi * x) := by
  rw [RCLike.star_def, hillModeFun_def, ← Complex.exp_conj]; congr 1
  rw [map_mul, map_mul, map_mul, Complex.conj_I, map_intCast, Complex.conj_ofReal,
    Complex.conj_ofReal]

private lemma inner_hillMode_eq_setIntegral_star_aux (ν : ℕ) (k : ℤ) (f : HillSpace) :
    ⟪hillMode ν k, f⟫_ℂ = ∫ t in Set.Icc (0 : ℝ) 1, f t * star (hillModeFun ν k t) := by
  rw [inner_hillMode_left]
  exact setIntegral_congr_fun measurableSet_Icc fun t _ ↦ by rw [star_hillModeFun_aux]

private lemma integrableOn_mul_continuousOn_Icc_aux {p φ : ℝ → ℂ}
    (hp : IntegrableOn p (Icc (0 : ℝ) 1) volume) (hφ : ContinuousOn φ (Icc (0 : ℝ) 1)) :
    IntegrableOn (fun t ↦ p t * φ t) (Icc (0 : ℝ) 1) volume := by
  have hii : IntervalIntegrable (fun t ↦ p t * φ t) volume 0 1 :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (hp.mono_set Ioc_subset_Icc_self)).mul_continuousOn
      (by simpa only [uIcc_of_le zero_le_one] using hφ)
  rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
    IntegrableOn, restrict_Ioc_eq_restrict_Icc] at hii

theorem exists_potentialModeInner_jordan_small {ν : ℕ} (hν : ν = 0 ∨ ν = 1) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) (hq₀ : potentialFourierCoeff q 0 = 0)
    {B : ℝ} (hB : 0 ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, spectralThreshold ν q ≤ N ∧ ∀ m : ℕ, N ≤ m → ∀ lam : ℂ,
      ‖lam - unperturbedEigenvalue ν (m : ℤ)‖ ≤ localizationRadius q →
      ∀ Ψ₀ Ψ₁ : (hillOperator q ((-1 : ℂ) ^ ν)).domain,
        ‖(Ψ₀ : HillSpace)‖ ≤ 1 →
        ‖(Ψ₁ : HillSpace)‖ ≤ B →
        hillOperator q ((-1 : ℂ) ^ ν) Ψ₁ - lam • (Ψ₁ : HillSpace) = (Ψ₀ : HillSpace) →
        ∀ k : ℤ, k = (m : ℤ) ∨ k = -(m : ℤ) - (ν : ℤ) →
          ‖potentialModeInner ν Ψ₁ k‖ < ε := by
  have hq_int0 : (∫ x in Icc (0 : ℝ) 1, q x) = 0 := by
    have h1 := potentialFourierCoeff_eq_setIntegral q 0
    rw [hq₀] at h1
    simpa only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one] using h1.symm
  obtain ⟨C_sup, hC_sup, hsup⟩ := exists_sup_bound_hillRep_of_sub_smul_eq hν hq hB
  obtain ⟨F₀, c, hFc₀⟩ :=
    exists_trigPoly_approx_l1_aux hq (div_pos (div_pos hε (by norm_num : (0 : ℝ) < 4)) hC_sup)
  let F : Finset ℤ := F₀.erase 0
  let c₀ : ℂ := if 0 ∈ F₀ then c 0 else 0
  have hpoly_split : ∀ x : ℝ,
      (∑ n ∈ F₀, c n * hillModeFun 0 n x) = c₀ + ∑ n ∈ F, c n * hillModeFun 0 n x := fun x ↦ by
    dsimp only [c₀, F]
    by_cases h0 : (0 : ℤ) ∈ F₀
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h h0), ← Finset.add_sum_erase F₀ _ h0]
      simp [hillModeFun_def]
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (h0 h), Finset.erase_eq_of_notMem h0, zero_add]
  have hzero_mode : ∀ n ∈ F, (∫ x in Icc (0 : ℝ) 1, hillModeFun 0 n x) = 0 := fun n hn ↦ by
    have hn_ne : n ≠ 0 := (Finset.mem_erase.mp hn).1
    have horth : ⟪hillMode 0 0, hillMode 0 n⟫_ℂ = 0 := by
      have h1 := (hillModeBasis 0).orthonormal.2 (Ne.symm hn_ne)
      dsimp only at h1
      rwa [hillModeBasis_apply, hillModeBasis_apply] at h1
    rw [inner_hillMode_left] at horth
    have hae : (fun t : ℝ ↦ (hillMode 0 n) t *
        Complex.exp (-Complex.I * ((2 * (0 : ℤ) + ((0 : ℕ) : ℤ) : ℤ) : ℂ) * Real.pi * t)) =ᵐ[
          volume.restrict (Icc (0 : ℝ) 1)]
        fun t : ℝ ↦ hillModeFun 0 n t := by
      filter_upwards [coeFn_hillMode 0 n] with t ht
      rw [ht]; simp
    rwa [integral_congr_ae hae] at horth
  have hc₀_le : ‖c₀‖ < ε / 4 / C_sup := by
    have hc₀_eq : ∫ x in Icc (0 : ℝ) 1, ((∑ n ∈ F₀, c n * hillModeFun 0 n x) - q x) = c₀ := by
      have hp₀_cont : Continuous (fun x : ℝ ↦ ∑ n ∈ F₀, c n * hillModeFun 0 n x) := by fun_prop
      rw [integral_sub hp₀_cont.integrableOn_Icc hq, hq_int0, sub_zero]
      simp_rw [hpoly_split]
      have hconst_int : IntegrableOn (fun _ : ℝ ↦ c₀) (Icc (0 : ℝ) 1) volume :=
        integrableOn_const (hs := measure_Icc_lt_top.ne)
      have hsum_int_F : IntegrableOn (fun x : ℝ ↦ ∑ n ∈ F, c n * hillModeFun 0 n x)
          (Icc (0 : ℝ) 1) volume :=
        (by fun_prop : Continuous fun x : ℝ ↦ ∑ n ∈ F, c n * hillModeFun 0 n x).integrableOn_Icc
      rw [integral_add hconst_int hsum_int_F]
      have h1 : (∫ _ in Icc (0 : ℝ) 1, c₀) = c₀ := by simp
      have h2 : ∀ G : Finset ℤ, (∀ n ∈ G, (∫ x in Icc (0 : ℝ) 1, hillModeFun 0 n x) = 0) →
          (∫ x in Icc (0 : ℝ) 1, ∑ n ∈ G, c n * hillModeFun 0 n x) = 0 := by
        intro G
        classical
        induction G using Finset.induction_on with
        | empty => intro _; simp
        | insert a s ha ih =>
          intro hG
          have ha_int : IntegrableOn (fun x : ℝ ↦ c a * hillModeFun 0 a x) (Icc (0 : ℝ) 1) volume :=
            (by fun_prop : Continuous fun x : ℝ ↦ c a * hillModeFun 0 a x).integrableOn_Icc
          have hs_int : IntegrableOn (fun x : ℝ ↦ ∑ n ∈ s, c n * hillModeFun 0 n x)
              (Icc (0 : ℝ) 1) volume :=
            (by fun_prop : Continuous fun x : ℝ ↦ ∑ n ∈ s, c n * hillModeFun 0 n x).integrableOn_Icc
          simp only [Finset.sum_insert ha]
          rw [integral_add ha_int hs_int, integral_const_mul,
            hG a (Finset.mem_insert_self a s), mul_zero, zero_add]
          exact ih fun n hn ↦ hG n (Finset.mem_insert_of_mem hn)
      rw [h1, h2 F hzero_mode, add_zero]
    calc
      ‖c₀‖ = ‖∫ x in Icc (0 : ℝ) 1, ((∑ n ∈ F₀, c n * hillModeFun 0 n x) - q x)‖ := by
        rw [hc₀_eq]
      _ ≤ ∫ x in Icc (0 : ℝ) 1, ‖(∑ n ∈ F₀, c n * hillModeFun 0 n x) - q x‖ :=
        norm_integral_le_integral_norm _
      _ = ∫ x in Icc (0 : ℝ) 1, ‖q x - ∑ n ∈ F₀, c n * hillModeFun 0 n x‖ := by
        refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ norm_sub_rev _ _
      _ < ε / 4 / C_sup := hFc₀
  have hFc : ∫ x in Icc (0 : ℝ) 1, ‖q x - ∑ k ∈ F, c k * hillModeFun 0 k x‖ < ε / 2 / C_sup := by
    have hp₀_cont : Continuous (fun x : ℝ ↦ ∑ n ∈ F₀, c n * hillModeFun 0 n x) := by fun_prop
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ ‖c₀‖) (Icc (0 : ℝ) 1) volume :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    calc
      (∫ x in Icc (0 : ℝ) 1, ‖q x - ∑ k ∈ F, c k * hillModeFun 0 k x‖)
          ≤ ∫ x in Icc (0 : ℝ) 1, (‖q x - ∑ n ∈ F₀, c n * hillModeFun 0 n x‖ + ‖c₀‖) := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
              ((hq.sub hp₀_cont.integrableOn_Icc).norm.add hconst_int)
              (Filter.Eventually.of_forall fun x ↦ ?_)
            dsimp only
            have hdiff : q x - ∑ k ∈ F, c k * hillModeFun 0 k x =
                (q x - ∑ n ∈ F₀, c n * hillModeFun 0 n x) + c₀ := by
              rw [hpoly_split x]; ring
            rw [hdiff]
            exact norm_add_le _ _
      _ = (∫ x in Icc (0 : ℝ) 1, ‖q x - ∑ n ∈ F₀, c n * hillModeFun 0 n x‖) +
            (∫ _ in Icc (0 : ℝ) 1, ‖c₀‖) :=
          integral_add (hq.sub hp₀_cont.integrableOn_Icc).norm hconst_int
      _ = (∫ x in Icc (0 : ℝ) 1, ‖q x - ∑ n ∈ F₀, c n * hillModeFun 0 n x‖) + ‖c₀‖ := by simp
      _ < ε / 4 / C_sup + ε / 4 / C_sup := add_lt_add hFc₀ hc₀_le
      _ = ε / 2 / C_sup := by ring
  obtain ⟨N_sep, hN_sep, hsep⟩ := exists_eigenvalueShift_separation ν (localizationRadius q)
  let K₀ : ℕ := F.sup Int.natAbs
  let Q₁ : ℝ := ∫ x in Icc (0 : ℝ) 1, ‖q x‖
  have hQ₁_nn : 0 ≤ Q₁ := integral_nonneg fun _ ↦ norm_nonneg _
  let S_c : ℝ := ∑ n ∈ F, ‖c n‖
  have hSc_nn : 0 ≤ S_c := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let C_mode : ℝ := (1 + Q₁ * C_sup) / (2 * Real.pi ^ 2)
  obtain ⟨M_gap, hM_gap⟩ := exists_nat_gt (S_c * C_mode / (ε / 2))
  let N : ℕ := max (spectralThreshold ν q) (max N_sep (max (K₀ + 2) (M_gap + 1)))
  refine ⟨N, le_max_left _ _, fun m hm lam hlam Ψ₀ Ψ₁ hΨ₀_norm hΨ₁_norm hchain k hk ↦ ?_⟩
  have hm_thresh : spectralThreshold ν q ≤ m := (le_max_left _ _).trans hm
  have hm_sep : N_sep ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hm
  have hm_K₀ : K₀ + 2 ≤ m :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hm
  have hm_M : M_gap + 1 ≤ m :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hf_sup := hsup m hm_thresh lam hlam Ψ₀ Ψ₁ hΨ₀_norm hΨ₁_norm hchain
  let p : ℝ → ℂ := fun x ↦ ∑ n ∈ F, c n * hillModeFun 0 n x
  have hp_cont : Continuous p := by dsimp only [p]; fun_prop
  have hp_int : IntegrableOn p (Icc (0 : ℝ) 1) volume := hp_cont.integrableOn_Icc
  let e_conj : ℝ → ℂ :=
    fun x ↦ Complex.exp (-Complex.I * ((2 * k + (ν : ℤ) : ℤ) : ℂ) * Real.pi * x)
  have he_norm : ∀ x : ℝ, ‖e_conj x‖ = 1 := fun x ↦ by
    dsimp only [e_conj]
    have h1 : -Complex.I * ((2 * k + (ν : ℤ) : ℤ) : ℂ) * Real.pi * x =
        ((-(2 * (k : ℝ) + (ν : ℝ)) * Real.pi * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h1]
    exact Complex.norm_exp_ofReal_mul_I _
  have hrep_cont : ContinuousOn (hillRep Ψ₁) (Icc (0 : ℝ) 1) := continuousOn_hillRep Ψ₁
  have hint_q : IntegrableOn (fun x ↦ q x * hillRep Ψ₁ x * e_conj x) (Icc (0 : ℝ) 1) volume := by
    have he_cont : Continuous e_conj := by dsimp only [e_conj]; fun_prop
    exact integrableOn_mul_continuousOn_Icc_aux
      (integrableOn_mul_continuousOn_Icc_aux hq hrep_cont) he_cont.continuousOn
  have hint_p : IntegrableOn (fun x ↦ p x * hillRep Ψ₁ x * e_conj x) (Icc (0 : ℝ) 1) volume := by
    have he_cont : Continuous e_conj := by dsimp only [e_conj]; fun_prop
    exact integrableOn_mul_continuousOn_Icc_aux
      (integrableOn_mul_continuousOn_Icc_aux hp_int hrep_cont) he_cont.continuousOn
  have hqp_err : ‖∫ x in Icc (0 : ℝ) 1, (q x - p x) * hillRep Ψ₁ x * e_conj x‖ < ε / 2 := by
    have hint_dom : IntegrableOn (fun x ↦ ‖q x - p x‖ * C_sup) (Icc (0 : ℝ) 1) volume :=
      (hq.sub hp_int).norm.mul_const C_sup
    calc
      ‖∫ x in Icc (0 : ℝ) 1, (q x - p x) * hillRep Ψ₁ x * e_conj x‖
          ≤ ∫ x in Icc (0 : ℝ) 1, ‖q x - p x‖ * C_sup := by
            refine norm_integral_le_of_norm_le hint_dom
              ((ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ ?_)
            rw [norm_mul, norm_mul, he_norm, mul_one]
            exact mul_le_mul_of_nonneg_left (hf_sup x hx) (norm_nonneg _)
      _ = (∫ x in Icc (0 : ℝ) 1, ‖q x - p x‖) * C_sup := integral_mul_const C_sup _
      _ < (ε / 2 / C_sup) * C_sup := mul_lt_mul_of_pos_right hFc hC_sup
      _ = ε / 2 := div_mul_cancel₀ _ hC_sup.ne'
  have hp_val : (∫ x in Icc (0 : ℝ) 1, p x * hillRep Ψ₁ x * e_conj x) =
      ∑ n ∈ F, c n * ⟪hillMode ν (k - n), (Ψ₁ : HillSpace)⟫_ℂ := by
    have hterm_eq : ∀ x : ℝ, p x * hillRep Ψ₁ x * e_conj x =
        ∑ n ∈ F, c n * (hillRep Ψ₁ x * star (hillModeFun ν (k - n) x)) := fun x ↦ by
      dsimp only [p, e_conj]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [hillModeFun_def, star_hillModeFun_aux]
      have hrearr :
          c n * Complex.exp (Complex.I * ((2 * n + ((0 : ℕ) : ℤ) : ℤ) : ℂ) * Real.pi * x) *
              hillRep Ψ₁ x *
              Complex.exp (-Complex.I * ((2 * k + (ν : ℤ) : ℤ) : ℂ) * Real.pi * x) =
            c n * (hillRep Ψ₁ x *
              (Complex.exp (Complex.I * ((2 * n + ((0 : ℕ) : ℤ) : ℤ) : ℂ) * Real.pi * x) *
                Complex.exp (-Complex.I * ((2 * k + (ν : ℤ) : ℤ) : ℂ) * Real.pi * x))) := by
        ring
      rw [hrearr, ← Complex.exp_add]
      have hexp : Complex.I * ((2 * n + ((0 : ℕ) : ℤ) : ℤ) : ℂ) * Real.pi * x +
          -Complex.I * ((2 * k + (ν : ℤ) : ℤ) : ℂ) * Real.pi * x =
          -Complex.I * ((2 * (k - n) + (ν : ℤ) : ℤ) : ℂ) * Real.pi * x := by push_cast; ring
      rw [hexp]
    simp_rw [hterm_eq]
    have hsum_int : ∀ G : Finset ℤ,
        (∫ x in Icc (0 : ℝ) 1,
          ∑ n ∈ G, c n * (hillRep Ψ₁ x * star (hillModeFun ν (k - n) x))) =
        ∑ n ∈ G, ∫ x in Icc (0 : ℝ) 1,
          c n * (hillRep Ψ₁ x * star (hillModeFun ν (k - n) x)) := by
      intro G
      classical
      induction G using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have hint_a : IntegrableOn
            (fun x : ℝ ↦ c a * (hillRep Ψ₁ x * star (hillModeFun ν (k - a) x)))
            (Icc (0 : ℝ) 1) volume :=
          (continuousOn_const.mul (hrep_cont.mul
            ((continuous_star.comp
              (continuous_hillModeFun ν (k - a))).continuousOn))).integrableOn_Icc
        have hint_s : IntegrableOn
            (fun x : ℝ ↦ ∑ n ∈ s, c n * (hillRep Ψ₁ x * star (hillModeFun ν (k - n) x)))
            (Icc (0 : ℝ) 1) volume := by
          clear ha ih
          induction s using Finset.induction_on with
          | empty => simp
          | insert b t hb iht =>
            have hint_b : IntegrableOn
                (fun x : ℝ ↦ c b * (hillRep Ψ₁ x * star (hillModeFun ν (k - b) x)))
                (Icc (0 : ℝ) 1) volume :=
              (continuousOn_const.mul (hrep_cont.mul
                ((continuous_star.comp
                  (continuous_hillModeFun ν (k - b))).continuousOn))).integrableOn_Icc
            simp only [Finset.sum_insert hb]
            exact hint_b.add iht
        simp only [Finset.sum_insert ha]
        rw [integral_add hint_a hint_s, ih]
    rw [hsum_int F]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [integral_const_mul]
    congr 1
    rw [inner_hillMode_eq_setIntegral_star_aux]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_eq_hillRep Ψ₁] with x hx
    rw [hx]
  have hmode_le : ∀ n ∈ F, ‖⟪hillMode ν (k - n), (Ψ₁ : HillSpace)⟫_ℂ‖ ≤ C_mode / (m : ℝ) := by
    intro n hn
    have hn_ne : n ≠ 0 := (Finset.mem_erase.mp hn).1
    have hn_abs : |n| ≤ (K₀ : ℤ) := by
      have h1 : n.natAbs ≤ K₀ := Finset.le_sup (f := Int.natAbs) hn
      have h2 : (n.natAbs : ℤ) = |n| := Int.natCast_natAbs n
      omega
    obtain ⟨hn_lo, hn_hi⟩ := abs_le.mp hn_abs
    have hm_K₀_int : (K₀ : ℤ) + 2 ≤ (m : ℤ) := by exact_mod_cast hm_K₀
    obtain ⟨hsep_main, _⟩ := hsep m hm_sep lam hlam
    let shift : ℤ := if k = (m : ℤ) then n else 2 * (m : ℤ) + (ν : ℤ) + n
    have hshift_eq : (m : ℤ) - shift = k - n := by
      dsimp only [shift]
      rcases hk with rfl | rfl
      · simp
      · have hne : -(m : ℤ) - (ν : ℤ) ≠ (m : ℤ) := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne h)]; ring
    have hshift_ne0 : shift ≠ 0 := by
      rcases hk with rfl | rfl <;> (dsimp only [shift]; split_ifs <;> omega)
    have hshift_neK : shift ≠ 2 * (m : ℤ) + (ν : ℤ) := by
      rcases hk with rfl | rfl <;> (dsimp only [shift]; split_ifs <;> omega)
    obtain ⟨_, _, hden_ge, _⟩ := hsep_main shift hshift_ne0 hshift_neK
    rw [hshift_eq] at hden_ge
    have hgap_ge : 2 * Real.pi ^ 2 * (m : ℝ) ≤ ‖eigenvalueShift ν lam (k - n)‖ := by
      have h1 : (m : ℝ) ≤ (|shift| : ℝ) * |(2 * (m : ℤ) + (ν : ℤ)) - shift| := by
        exact_mod_cast (hsep_main shift hshift_ne0 hshift_neK).1.le
      calc
        2 * Real.pi ^ 2 * (m : ℝ)
            ≤ 2 * Real.pi ^ 2 * ((|shift| : ℝ) * |(2 * (m : ℤ) + (ν : ℤ)) - shift|) := by gcongr
        _ ≤ ‖eigenvalueShift ν lam (k - n)‖ := hden_ge
    have hibp := inner_hillMode_hillOperator_apply ν hq Ψ₁ (k - n)
    have hL : hillOperator q ((-1 : ℂ) ^ ν) Ψ₁ = lam • (Ψ₁ : HillSpace) + (Ψ₀ : HillSpace) :=
      sub_eq_iff_eq_add'.mp hchain
    rw [hL, inner_add_right, inner_smul_right, ← unperturbedEigenvalue_def,
      ← potentialModeInner_def] at hibp
    have hshift_mul : eigenvalueShift ν lam (k - n) * ⟪hillMode ν (k - n), (Ψ₁ : HillSpace)⟫_ℂ =
        potentialModeInner ν Ψ₁ (k - n) - ⟪hillMode ν (k - n), (Ψ₀ : HillSpace)⟫_ℂ := by
      rw [eigenvalueShift_def]; linear_combination hibp
    have hpot_le : ‖potentialModeInner ν Ψ₁ (k - n)‖ ≤ Q₁ * C_sup := by
      rw [potentialModeInner_def]
      have hint_dom : IntegrableOn (fun x ↦ ‖q x‖ * C_sup) (Icc (0 : ℝ) 1) volume :=
        hq.norm.mul_const C_sup
      calc
        ‖∫ x in Icc (0 : ℝ) 1, q x * hillRep Ψ₁ x *
            Complex.exp (-Complex.I * ((2 * (k - n) + (ν : ℤ) : ℤ) : ℂ) * Real.pi * x)‖
            ≤ ∫ x in Icc (0 : ℝ) 1, ‖q x‖ * C_sup := by
              refine norm_integral_le_of_norm_le hint_dom
                ((ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ ?_)
              have hexp1 : ‖Complex.exp (-Complex.I * ((2 * (k - n) + (ν : ℤ) : ℤ) : ℂ) *
                  Real.pi * x)‖ = 1 := by
                have h1 : -Complex.I * ((2 * (k - n) + (ν : ℤ) : ℤ) : ℂ) * Real.pi * x =
                    ((-(2 * ((k - n : ℤ) : ℝ) + (ν : ℝ)) * Real.pi * x : ℝ) : ℂ) *
                      Complex.I := by push_cast; ring
                rw [h1]; exact Complex.norm_exp_ofReal_mul_I _
              rw [norm_mul, norm_mul, hexp1, mul_one]
              exact mul_le_mul_of_nonneg_left (hf_sup x hx) (norm_nonneg _)
        _ = Q₁ * C_sup := integral_mul_const C_sup _
    have hnum_le : ‖potentialModeInner ν Ψ₁ (k - n) - ⟪hillMode ν (k - n), (Ψ₀ : HillSpace)⟫_ℂ‖ ≤
        1 + Q₁ * C_sup := by
      calc
        ‖potentialModeInner ν Ψ₁ (k - n) - ⟪hillMode ν (k - n), (Ψ₀ : HillSpace)⟫_ℂ‖
            ≤ ‖potentialModeInner ν Ψ₁ (k - n)‖ + ‖⟪hillMode ν (k - n), (Ψ₀ : HillSpace)⟫_ℂ‖ :=
          norm_sub_le _ _
        _ ≤ Q₁ * C_sup + ‖hillMode ν (k - n)‖ * ‖(Ψ₀ : HillSpace)‖ :=
          add_le_add hpot_le (norm_inner_le_norm _ _)
        _ ≤ 1 + Q₁ * C_sup := by rw [norm_hillMode, one_mul]; linarith
    have hden_pos : 0 < 2 * Real.pi ^ 2 * (m : ℝ) := by positivity
    have hnorm_prod := congrArg norm hshift_mul
    rw [norm_mul] at hnorm_prod
    calc
      ‖⟪hillMode ν (k - n), (Ψ₁ : HillSpace)⟫_ℂ‖
          ≤ (1 + Q₁ * C_sup) / (2 * Real.pi ^ 2 * (m : ℝ)) := by
            rw [le_div_iff₀' hden_pos]
            calc
              (2 * Real.pi ^ 2 * (m : ℝ)) * ‖⟪hillMode ν (k - n), (Ψ₁ : HillSpace)⟫_ℂ‖
                  ≤ ‖eigenvalueShift ν lam (k - n)‖ *
                      ‖⟪hillMode ν (k - n), (Ψ₁ : HillSpace)⟫_ℂ‖ :=
                    mul_le_mul_of_nonneg_right hgap_ge (norm_nonneg _)
              _ = ‖potentialModeInner ν Ψ₁ (k - n) - ⟪hillMode ν (k - n), (Ψ₀ : HillSpace)⟫_ℂ‖ :=
                    hnorm_prod
              _ ≤ 1 + Q₁ * C_sup := hnum_le
      _ = C_mode / (m : ℝ) := by dsimp only [C_mode]; ring
  have hp_sum_lt : ‖∑ n ∈ F, c n * ⟪hillMode ν (k - n), (Ψ₁ : HillSpace)⟫_ℂ‖ < ε / 2 := by
    calc
      ‖∑ n ∈ F, c n * ⟪hillMode ν (k - n), (Ψ₁ : HillSpace)⟫_ℂ‖
          ≤ ∑ n ∈ F, ‖c n * ⟪hillMode ν (k - n), (Ψ₁ : HillSpace)⟫_ℂ‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ F, ‖c n‖ * (C_mode / (m : ℝ)) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hmode_le n hn) (norm_nonneg _)
      _ = S_c * C_mode / (m : ℝ) := by rw [← Finset.sum_mul]; ring
      _ < ε / 2 := by
          rw [div_lt_iff₀ hm_pos]
          have hm_gt : S_c * C_mode / (ε / 2) < (m : ℝ) :=
            hM_gap.trans_le (by exact_mod_cast (by omega : M_gap ≤ m))
          calc
            S_c * C_mode = (ε / 2) * (S_c * C_mode / (ε / 2)) := by
              rw [mul_div_cancel₀ _ (by positivity)]
            _ < (ε / 2) * (m : ℝ) := mul_lt_mul_of_pos_left hm_gt (half_pos hε)
  have hdecomp_int : potentialModeInner ν Ψ₁ k =
      (∫ x in Icc (0 : ℝ) 1, (q x - p x) * hillRep Ψ₁ x * e_conj x) +
        (∫ x in Icc (0 : ℝ) 1, p x * hillRep Ψ₁ x * e_conj x) := by
    have hint_sub : IntegrableOn (fun x : ℝ ↦ (q x - p x) * hillRep Ψ₁ x * e_conj x)
        (Icc (0 : ℝ) 1) volume := by
      convert hint_q.sub hint_p using 2 with x
      dsimp only [Pi.sub_apply]; ring
    rw [potentialModeInner_def, ← integral_add hint_sub hint_p]
    refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
    dsimp only [Pi.add_apply, e_conj]; ring
  rw [hdecomp_int, hp_val]
  calc
    ‖(∫ x in Icc (0 : ℝ) 1, (q x - p x) * hillRep Ψ₁ x * e_conj x) +
        ∑ n ∈ F, c n * ⟪hillMode ν (k - n), (Ψ₁ : HillSpace)⟫_ℂ‖
        ≤ ‖∫ x in Icc (0 : ℝ) 1, (q x - p x) * hillRep Ψ₁ x * e_conj x‖ +
            ‖∑ n ∈ F, c n * ⟪hillMode ν (k - n), (Ψ₁ : HillSpace)⟫_ℂ‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hqp_err hp_sum_lt
    _ = ε := add_halves ε

/-! ### Algebraic two-mode relations and $2 \times 2$ pair-exchange operators -/

private lemma star_hillMode (ν : ℕ) (k : ℤ) :
    star (hillMode ν k) = hillMode ν (-k - (ν : ℤ)) := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_star (hillMode ν k), coeFn_hillMode ν k,
    coeFn_hillMode ν (-k - (ν : ℤ))] with x hstar hk hneg
  rw [hstar, Pi.star_apply, hk, hneg, star_hillModeFun_aux, hillModeFun_def]
  congr 1; push_cast; ring

theorem hillBilinear_of_mode_decomp {ν m : ℕ} (hm : 1 ≤ m)
    {Ψ Φ h₀ h₁ : HillSpace} {u₀ v₀ u₁ v₁ : ℂ}
    (hΨ : Ψ = u₀ • hillMode ν (m : ℤ) + v₀ • hillMode ν (-(m : ℤ) - (ν : ℤ)) + h₀)
    (hΦ : Φ = u₁ • hillMode ν (m : ℤ) + v₁ • hillMode ν (-(m : ℤ) - (ν : ℤ)) + h₁)
    (hh₀_pos : ⟪hillMode ν (m : ℤ), h₀⟫_ℂ = 0)
    (hh₀_neg : ⟪hillMode ν (-(m : ℤ) - (ν : ℤ)), h₀⟫_ℂ = 0)
    (hh₁_pos : ⟪hillMode ν (m : ℤ), h₁⟫_ℂ = 0)
    (hh₁_neg : ⟪hillMode ν (-(m : ℤ) - (ν : ℤ)), h₁⟫_ℂ = 0) :
    hillBilinear Ψ Φ = u₀ * v₁ + v₀ * u₁ + hillBilinear h₀ h₁ := by
  have hne_pos : (2 * (m : ℤ) + (ν : ℤ)) + (2 * (m : ℤ) + (ν : ℤ)) ≠ 0 := by omega
  have hne_neg : (2 * (-(m : ℤ) - (ν : ℤ)) + (ν : ℤ)) +
      (2 * (-(m : ℤ) - (ν : ℤ)) + (ν : ℤ)) ≠ 0 := by omega
  have heq_pn : (2 * (m : ℤ) + (ν : ℤ)) + (2 * (-(m : ℤ) - (ν : ℤ)) + (ν : ℤ)) = 0 := by omega
  have heq_np : (2 * (-(m : ℤ) - (ν : ℤ)) + (ν : ℤ)) + (2 * (m : ℤ) + (ν : ℤ)) = 0 := by omega
  have hbh₁_pos : hillBilinear (hillMode ν (m : ℤ)) h₁ = 0 := by
    rw [hillBilinear_eq_inner_star_left, star_hillMode]; exact hh₁_neg
  have hbh₁_neg : hillBilinear (hillMode ν (-(m : ℤ) - (ν : ℤ))) h₁ = 0 := by
    rw [hillBilinear_eq_inner_star_left, star_hillMode]
    have hidx : -(-(m : ℤ) - (ν : ℤ)) - (ν : ℤ) = (m : ℤ) := by ring
    rw [hidx]; exact hh₁_pos
  have hbh₀_pos : hillBilinear h₀ (hillMode ν (m : ℤ)) = 0 := by
    rw [hillBilinear_comm, hillBilinear_eq_inner_star_left, star_hillMode]; exact hh₀_neg
  have hbh₀_neg : hillBilinear h₀ (hillMode ν (-(m : ℤ) - (ν : ℤ))) = 0 := by
    rw [hillBilinear_comm, hillBilinear_eq_inner_star_left, star_hillMode]
    have hidx : -(-(m : ℤ) - (ν : ℤ)) - (ν : ℤ) = (m : ℤ) := by ring
    rw [hidx]; exact hh₀_pos
  rw [hΨ, hΦ]
  simp only [hillBilinear_add_left, hillBilinear_add_right, hillBilinear_smul_left,
    hillBilinear_smul_right, hillBilinear_hillMode, hne_pos, hne_neg, heq_pn, heq_np, ↓reduceIte,
    hbh₁_pos, hbh₁_neg, hbh₀_pos, hbh₀_neg]
  ring

theorem norm_det_sq_add_gram_sq (u₀ v₀ u₁ v₁ : ℂ) :
    ‖u₀ * v₁ - u₁ * v₀‖ ^ 2 + ‖u₀ * star u₁ + v₀ * star v₁‖ ^ 2 =
      (‖u₀‖ ^ 2 + ‖v₀‖ ^ 2) * (‖u₁‖ ^ 2 + ‖v₁‖ ^ 2) := by
  have hre : ((u₀ * v₁ - u₁ * v₀) * star (u₀ * v₁ - u₁ * v₀) +
      (u₀ * star u₁ + v₀ * star v₁) * star (u₀ * star u₁ + v₀ * star v₁)).re =
      ((u₀ * star u₀ + v₀ * star v₀) * (u₁ * star u₁ + v₁ * star v₁)).re := by
    congr 1
    simp only [star_sub, star_add, star_mul, star_star]
    ring
  simp only [RCLike.star_def, Complex.mul_conj, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, add_zero, mul_zero, sub_zero,
    Complex.normSq_eq_norm_sq] at hre
  exact hre

theorem exists_pair_exchange_cle {ν : ℕ} (hν : ν = 0 ∨ ν = 1) {N₂ : ℕ} (hN₂ : 1 ≤ N₂)
    (u₀ v₀ u₁ v₁ : ℕ → ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hbnd : ∀ m : ℕ, N₂ ≤ m → ‖u₀ m‖ ≤ 1 ∧ ‖v₀ m‖ ≤ 1 ∧ ‖u₁ m‖ ≤ 1 ∧ ‖v₁ m‖ ≤ 1)
    (hdet : ∀ m : ℕ, N₂ ≤ m → δ ≤ ‖u₀ m * v₁ m - u₁ m * v₀ m‖) :
    ∃ A : HillSpace ≃L[ℂ] HillSpace, ∀ m : ℕ, N₂ ≤ m →
      A (hillMode ν (m : ℤ)) =
        u₀ m • hillMode ν (m : ℤ) + v₀ m • hillMode ν (-(m : ℤ) - (ν : ℤ)) ∧
      A (hillMode ν (-(m : ℤ) - (ν : ℤ))) =
        u₁ m • hillMode ν (m : ℤ) + v₁ m • hillMode ν (-(m : ℤ) - (ν : ℤ)) := by
  let σ_ν : ℤ ≃ ℤ :=
    { toFun := fun k ↦ -k - (ν : ℤ)
      invFun := fun k ↦ -k - (ν : ℤ)
      left_inv := fun k ↦ by dsimp only; ring
      right_inv := fun k ↦ by dsimp only; ring }
  have hσ_app : ∀ k : ℤ, σ_ν k = -k - (ν : ℤ) := fun _ ↦ rfl
  let pairIdx : ℤ → ℕ := fun k ↦ if 0 ≤ k then k.toNat else (-k - (ν : ℤ)).toNat
  have hpair_symm : ∀ k : ℤ, pairIdx (σ_ν k) = pairIdx k := fun k ↦ by
    rw [hσ_app]
    dsimp only [pairIdx]
    rcases hν with rfl | rfl
    · rcases le_or_gt 0 k with hk | hk
      · by_cases hk0 : k = 0
        · subst hk0; simp
        · have hneg : ¬ (0 ≤ -k - (0 : ℕ)) := by omega
          simp only [hk, hneg, ↓reduceIte]; omega
      · have hpos : 0 ≤ -k - (0 : ℕ) := by omega
        simp only [not_le.mpr hk, hpos, ↓reduceIte]
    · rcases le_or_gt 0 k with hk | hk
      · have hneg : ¬ (0 ≤ -k - (1 : ℕ)) := by omega
        simp only [hk, hneg, ↓reduceIte]; omega
      · have hpos : 0 ≤ -k - (1 : ℕ) := by omega
        simp only [not_le.mpr hk, hpos, ↓reduceIte]
  let Δ : ℕ → ℂ := fun m ↦ u₀ m * v₁ m - u₁ m * v₀ m
  have hΔ_ne : ∀ m : ℕ, N₂ ≤ m → Δ m ≠ 0 := fun m hm h0 ↦ by
    have hge := hdet m hm
    dsimp only [Δ] at h0
    rw [h0, norm_zero] at hge
    linarith
  let α : ℤ → ℂ := fun k ↦
    if N₂ ≤ pairIdx k then
      if 0 ≤ k then u₀ (pairIdx k) else v₁ (pairIdx k)
    else 1
  let β : ℤ → ℂ := fun k ↦
    if N₂ ≤ pairIdx k then
      if 0 ≤ k then v₀ (pairIdx k) else u₁ (pairIdx k)
    else 0
  let α' : ℤ → ℂ := fun k ↦
    if N₂ ≤ pairIdx k then
      if 0 ≤ k then v₁ (pairIdx k) / Δ (pairIdx k) else u₀ (pairIdx k) / Δ (pairIdx k)
    else 1
  let β' : ℤ → ℂ := fun k ↦
    if N₂ ≤ pairIdx k then
      if 0 ≤ k then -v₀ (pairIdx k) / Δ (pairIdx k) else -u₁ (pairIdx k) / Δ (pairIdx k)
    else 0
  have hα_le : ∀ k : ℤ, ‖α k‖ ≤ 1 := fun k ↦ by
    dsimp only [α]; split_ifs with hm hpos
    · exact (hbnd _ hm).1
    · exact (hbnd _ hm).2.2.2
    · simp
  have hβ_le : ∀ k : ℤ, ‖β k‖ ≤ 1 := fun k ↦ by
    dsimp only [β]; split_ifs with hm hpos
    · exact (hbnd _ hm).2.1
    · exact (hbnd _ hm).2.2.1
    · simp
  let C' : ℝ := max 1 (1 / δ)
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hα'_le : ∀ k : ℤ, ‖α' k‖ ≤ C' := fun k ↦ by
    dsimp only [α']; split_ifs with hm hpos
    · rw [norm_div]
      exact (div_le_div₀ zero_le_one (hbnd _ hm).2.2.2 hδ (hdet _ hm)).trans (le_max_right _ _)
    · rw [norm_div]
      exact (div_le_div₀ zero_le_one (hbnd _ hm).1 hδ (hdet _ hm)).trans (le_max_right _ _)
    · simp only [norm_one]; exact le_max_left _ _
  have hβ'_le : ∀ k : ℤ, ‖β' k‖ ≤ C' := fun k ↦ by
    dsimp only [β']; split_ifs with hm hpos
    · rw [norm_div, norm_neg]
      exact (div_le_div₀ zero_le_one (hbnd _ hm).2.1 hδ (hdet _ hm)).trans (le_max_right _ _)
    · rw [norm_div, norm_neg]
      exact (div_le_div₀ zero_le_one (hbnd _ hm).2.2.1 hδ (hdet _ hm)).trans (le_max_right _ _)
    · simp only [norm_zero]; exact hC'_pos.le
  let seqOf : (ℤ → ℂ) → (ℤ → ℂ) → HillSpace → ℤ → ℂ := fun a b f k ↦
    a k * (hillModeBasis ν).repr f k + b (σ_ν k) * (hillModeBasis ν).repr f (σ_ν k)
  have hseq_mem : ∀ (a b : ℤ → ℂ) (C : ℝ) (hC : 0 ≤ C) (ha : ∀ k, ‖a k‖ ≤ C)
      (hb : ∀ k, ‖b k‖ ≤ C) (f : HillSpace),
      Summable (fun k : ℤ ↦ ‖seqOf a b f k‖ ^ 2) ∧
        (∑' k : ℤ, ‖seqOf a b f k‖ ^ 2) ≤ (2 * C * ‖f‖) ^ 2 := by
    intro a b C hC ha hb f
    have hsum_f : HasSum (fun k : ℤ ↦ ‖(hillModeBasis ν).repr f k‖ ^ 2) (‖f‖ ^ 2) := by
      have h1 : HasSum (fun k : ℤ ↦ ‖(hillModeBasis ν).repr f k‖ ^ 2)
          (‖(hillModeBasis ν).repr f‖ ^ 2) := by
        apply_mod_cast lp.hasSum_norm (by simp) ((hillModeBasis ν).repr f)
      rwa [LinearIsometryEquiv.norm_map] at h1
    have hsum_perm : Summable (fun k : ℤ ↦ ‖(hillModeBasis ν).repr f (σ_ν k)‖ ^ 2) :=
      σ_ν.summable_iff.mpr hsum_f.summable
    have hmaj_sum : Summable (fun k : ℤ ↦
        2 * C ^ 2 * ‖(hillModeBasis ν).repr f k‖ ^ 2 +
          2 * C ^ 2 * ‖(hillModeBasis ν).repr f (σ_ν k)‖ ^ 2) :=
      (hsum_f.summable.mul_left _).add (hsum_perm.mul_left _)
    have hpt : ∀ k : ℤ, ‖seqOf a b f k‖ ^ 2 ≤
        2 * C ^ 2 * ‖(hillModeBasis ν).repr f k‖ ^ 2 +
          2 * C ^ 2 * ‖(hillModeBasis ν).repr f (σ_ν k)‖ ^ 2 := fun k ↦ by
      dsimp only [seqOf]
      have htri : ‖a k * (hillModeBasis ν).repr f k +
          b (σ_ν k) * (hillModeBasis ν).repr f (σ_ν k)‖ ≤
          C * ‖(hillModeBasis ν).repr f k‖ + C * ‖(hillModeBasis ν).repr f (σ_ν k)‖ :=
        (norm_add_le _ _).trans (by
          rw [norm_mul, norm_mul]
          exact add_le_add (mul_le_mul_of_nonneg_right (ha k) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (hb (σ_ν k)) (norm_nonneg _)))
      have hsq1 : ‖a k * (hillModeBasis ν).repr f k +
          b (σ_ν k) * (hillModeBasis ν).repr f (σ_ν k)‖ ^ 2 ≤
          (C * ‖(hillModeBasis ν).repr f k‖ + C * ‖(hillModeBasis ν).repr f (σ_ν k)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hsq2 : (C * ‖(hillModeBasis ν).repr f k‖ +
          C * ‖(hillModeBasis ν).repr f (σ_ν k)‖) ^ 2 ≤
          2 * C ^ 2 * ‖(hillModeBasis ν).repr f k‖ ^ 2 +
            2 * C ^ 2 * ‖(hillModeBasis ν).repr f (σ_ν k)‖ ^ 2 := by
        nlinarith [sq_nonneg (C * ‖(hillModeBasis ν).repr f k‖ -
          C * ‖(hillModeBasis ν).repr f (σ_ν k)‖)]
      exact hsq1.trans hsq2
    have hsumm : Summable (fun k : ℤ ↦ ‖seqOf a b f k‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt hmaj_sum
    refine ⟨hsumm, ?_⟩
    calc
      (∑' k : ℤ, ‖seqOf a b f k‖ ^ 2)
          ≤ ∑' k : ℤ, (2 * C ^ 2 * ‖(hillModeBasis ν).repr f k‖ ^ 2 +
              2 * C ^ 2 * ‖(hillModeBasis ν).repr f (σ_ν k)‖ ^ 2) :=
            hsumm.tsum_le_tsum hpt hmaj_sum
      _ = 2 * C ^ 2 * (∑' k : ℤ, ‖(hillModeBasis ν).repr f k‖ ^ 2) +
            2 * C ^ 2 * (∑' k : ℤ, ‖(hillModeBasis ν).repr f (σ_ν k)‖ ^ 2) := by
            rw [(hsum_f.summable.mul_left _).tsum_add (hsum_perm.mul_left _),
              tsum_mul_left, tsum_mul_left]
      _ = 2 * C ^ 2 * ‖f‖ ^ 2 + 2 * C ^ 2 * ‖f‖ ^ 2 := by
            rw [σ_ν.tsum_eq (fun k ↦ ‖(hillModeBasis ν).repr f k‖ ^ 2), hsum_f.tsum_eq]
      _ = (2 * C * ‖f‖) ^ 2 := by ring
  let mkOp : (a b : ℤ → ℂ) → (C : ℝ) → (0 ≤ C) →
      (∀ k, ‖a k‖ ≤ C) → (∀ k, ‖b k‖ ≤ C) → HillSpace →L[ℂ] HillSpace :=
    fun a b C hC ha hb ↦
      LinearMap.mkContinuous
        { toFun := fun f ↦ (hillModeBasis ν).repr.symm
            ⟨seqOf a b f, memℓp_gen (by
              simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
                (hseq_mem a b C hC ha hb f).1)⟩
          map_add' := fun f g ↦ by
            apply (hillModeBasis ν).repr.injective
            ext k
            simp only [LinearIsometryEquiv.apply_symm_apply, lp.coeFn_add, Pi.add_apply,
              seqOf, map_add]
            ring
          map_smul' := fun c f ↦ by
            apply (hillModeBasis ν).repr.injective
            ext k
            simp only [RingHom.id_apply, LinearIsometryEquiv.apply_symm_apply, lp.coeFn_smul,
              Pi.smul_apply, smul_eq_mul, seqOf, map_smul]
            ring }
        (2 * C)
        (fun f ↦ by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
          rw [LinearIsometryEquiv.norm_map]
          have hsq := (hseq_mem a b C hC ha hb f).2
          have hlp_sq : ‖(⟨seqOf a b f, memℓp_gen (by
              simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
                (hseq_mem a b C hC ha hb f).1)⟩ : ℓ²(ℤ, ℂ))‖ ^ 2 =
              ∑' k : ℤ, ‖seqOf a b f k‖ ^ 2 := by
            simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
              lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
                (⟨seqOf a b f, memℓp_gen (by
                  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
                    (hseq_mem a b C hC ha hb f).1)⟩ : ℓ²(ℤ, ℂ))
          have hsqrt := Real.sqrt_le_sqrt (hlp_sq.trans_le hsq)
          rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hsqrt)
  have hmkOp_mode : ∀ (a b : ℤ → ℂ) (C : ℝ) (hC : 0 ≤ C) (ha : ∀ k, ‖a k‖ ≤ C)
      (hb : ∀ k, ‖b k‖ ≤ C) (hb0 : ν = 0 → b 0 = 0) (k : ℤ),
      mkOp a b C hC ha hb (hillMode ν k) =
        a k • hillMode ν k + b k • hillMode ν (σ_ν k) := by
    intro a b C hC ha hb hb0 k
    rw [← hillModeBasis_apply ν k, ← hillModeBasis_apply ν (σ_ν k)]
    apply (hillModeBasis ν).repr.injective
    ext l
    simp only [mkOp, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
      LinearIsometryEquiv.apply_symm_apply, HilbertBasis.repr_self, lp.coeFn_add, Pi.add_apply,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply, seqOf, map_add, map_smul]
    have hσ_iff : σ_ν l = k ↔ l = σ_ν k := Equiv.eq_symm_apply σ_ν |>.symm
    by_cases hlk : l = k
    · subst hlk
      by_cases hfix : l = σ_ν l
      · have hν0 : ν = 0 := by
          rw [hσ_app] at hfix
          rcases hν with rfl | rfl
          · rfl
          · simp only [Nat.cast_one] at hfix; omega
        have hl0 : l = 0 := by
          rw [hσ_app, hν0] at hfix; simp only [Nat.cast_zero] at hfix; omega
        subst hl0
        have hσ0 : σ_ν 0 = 0 := by rw [hσ_app, hν0]; simp
        simp [hσ0, hb0 hν0]
      · simp [hfix]
    · by_cases hls : l = σ_ν k
      · subst hls
        have hσ2 : σ_ν (σ_ν k) = k := σ_ν.symm_apply_apply k
        simp [hσ2, hlk]
      · have hσ_ne : σ_ν l ≠ k := fun h ↦ hls (hσ_iff.mp h)
        simp [hlk, hσ_ne, hls]
  have hβ0 : ν = 0 → β 0 = 0 := fun _ ↦ by
    have hlt : ¬ (N₂ ≤ pairIdx 0) := by simp [pairIdx]; omega
    simp [β, hlt]
  have hβ'0 : ν = 0 → β' 0 = 0 := fun _ ↦ by
    have hlt : ¬ (N₂ ≤ pairIdx 0) := by simp [pairIdx]; omega
    simp [β', hlt]
  let Op : HillSpace →L[ℂ] HillSpace := mkOp α β 1 zero_le_one hα_le hβ_le
  let Op' : HillSpace →L[ℂ] HillSpace := mkOp α' β' C' hC'_pos.le hα'_le hβ'_le
  have hOp_mode := hmkOp_mode α β 1 zero_le_one hα_le hβ_le hβ0
  have hOp'_mode := hmkOp_mode α' β' C' hC'_pos.le hα'_le hβ'_le hβ'0
  have hleft_inv : ∀ k : ℤ, Op' (Op (hillMode ν k)) = hillMode ν k := fun k ↦ by
    rw [hOp_mode k, map_add, map_smul, map_smul, hOp'_mode k, hOp'_mode (σ_ν k)]
    have hσ2 : σ_ν (σ_ν k) = k := σ_ν.symm_apply_apply k
    rw [hσ2]
    have hexp : α k • (α' k • hillMode ν k + β' k • hillMode ν (σ_ν k)) +
        β k • (α' (σ_ν k) • hillMode ν (σ_ν k) + β' (σ_ν k) • hillMode ν k) =
        (α' k * α k + β' (σ_ν k) * β k) • hillMode ν k +
        (α' (σ_ν k) * β k + β' k * α k) • hillMode ν (σ_ν k) := by
      module
    rw [hexp]
    by_cases hm : N₂ ≤ pairIdx k
    · have hm' : N₂ ≤ pairIdx (σ_ν k) := by rwa [hpair_symm]
      have hd : Δ (pairIdx k) ≠ 0 := hΔ_ne _ hm
      dsimp only [Δ] at hd
      have hd' : v₁ (pairIdx k) * u₀ (pairIdx k) - u₁ (pairIdx k) * v₀ (pairIdx k) ≠ 0 :=
        fun h ↦ hd (by linear_combination h)
      by_cases hpos : 0 ≤ k
      · have hneg : ¬ (0 ≤ σ_ν k) := by
          rw [hσ_app]; dsimp only [pairIdx] at hm; simp only [hpos, ↓reduceIte] at hm; omega
        have h1 : α' k * α k + β' (σ_ν k) * β k = 1 := by
          simp only [α, β, α', β', hm, hpos, hneg, hpair_symm k, ↓reduceIte]
          dsimp only [Δ]; field_simp [hd, hd']; ring
        have h2 : α' (σ_ν k) * β k + β' k * α k = 0 := by
          simp only [α, β, α', β', hm, hpos, hneg, hpair_symm k, ↓reduceIte]
          dsimp only [Δ]; field_simp [hd, hd']; ring
        rw [h1, h2, one_smul, zero_smul, add_zero]
      · have hpos' : 0 ≤ σ_ν k := by
          rw [hσ_app]; dsimp only [pairIdx] at hm; simp only [hpos, ↓reduceIte] at hm; omega
        have h1 : α' k * α k + β' (σ_ν k) * β k = 1 := by
          simp only [α, β, α', β', hm, hpos, hpos', hpair_symm k, ↓reduceIte]
          dsimp only [Δ]; field_simp [hd, hd']; ring
        have h2 : α' (σ_ν k) * β k + β' k * α k = 0 := by
          simp only [α, β, α', β', hm, hpos, hpos', hpair_symm k, ↓reduceIte]
          dsimp only [Δ]; field_simp [hd, hd']; ring
        rw [h1, h2, one_smul, zero_smul, add_zero]
    · have hm' : ¬ (N₂ ≤ pairIdx (σ_ν k)) := by rwa [hpair_symm]
      simp [α, β, α', β', hm, hm']
  have hright_inv : ∀ k : ℤ, Op (Op' (hillMode ν k)) = hillMode ν k := fun k ↦ by
    rw [hOp'_mode k, map_add, map_smul, map_smul, hOp_mode k, hOp_mode (σ_ν k)]
    have hσ2 : σ_ν (σ_ν k) = k := σ_ν.symm_apply_apply k
    rw [hσ2]
    have hexp : α' k • (α k • hillMode ν k + β k • hillMode ν (σ_ν k)) +
        β' k • (α (σ_ν k) • hillMode ν (σ_ν k) + β (σ_ν k) • hillMode ν k) =
        (α k * α' k + β (σ_ν k) * β' k) • hillMode ν k +
        (α (σ_ν k) * β' k + β k * α' k) • hillMode ν (σ_ν k) := by
      module
    rw [hexp]
    by_cases hm : N₂ ≤ pairIdx k
    · have hm' : N₂ ≤ pairIdx (σ_ν k) := by rwa [hpair_symm]
      have hd : Δ (pairIdx k) ≠ 0 := hΔ_ne _ hm
      dsimp only [Δ] at hd
      have hd' : v₁ (pairIdx k) * u₀ (pairIdx k) - u₁ (pairIdx k) * v₀ (pairIdx k) ≠ 0 :=
        fun h ↦ hd (by linear_combination h)
      by_cases hpos : 0 ≤ k
      · have hneg : ¬ (0 ≤ σ_ν k) := by
          rw [hσ_app]; dsimp only [pairIdx] at hm; simp only [hpos, ↓reduceIte] at hm; omega
        have h1 : α k * α' k + β (σ_ν k) * β' k = 1 := by
          simp only [α, β, α', β', hm, hpos, hneg, hpair_symm k, ↓reduceIte]
          dsimp only [Δ]; field_simp [hd, hd']; ring
        have h2 : α (σ_ν k) * β' k + β k * α' k = 0 := by
          simp only [α, β, α', β', hm, hpos, hneg, hpair_symm k, ↓reduceIte]
          dsimp only [Δ]; field_simp [hd, hd']; ring
        rw [h1, h2, one_smul, zero_smul, add_zero]
      · have hpos' : 0 ≤ σ_ν k := by
          rw [hσ_app]; dsimp only [pairIdx] at hm; simp only [hpos, ↓reduceIte] at hm; omega
        have h1 : α k * α' k + β (σ_ν k) * β' k = 1 := by
          simp only [α, β, α', β', hm, hpos, hpos', hpair_symm k, ↓reduceIte]
          dsimp only [Δ]; field_simp [hd, hd']; ring
        have h2 : α (σ_ν k) * β' k + β k * α' k = 0 := by
          simp only [α, β, α', β', hm, hpos, hpos', hpair_symm k, ↓reduceIte]
          dsimp only [Δ]; field_simp [hd, hd']; ring
        rw [h1, h2, one_smul, zero_smul, add_zero]
    · have hm' : ¬ (N₂ ≤ pairIdx (σ_ν k)) := by rwa [hpair_symm]
      simp [α, β, α', β', hm, hm']
  have hOp'_Op : Op'.comp Op = ContinuousLinearMap.id ℂ HillSpace := by
    refine ContinuousLinearMap.ext fun f ↦ ?_
    have hsum := (hillModeBasis ν).hasSum_repr f
    have hT := hsum.map (Op'.comp Op) (Op'.comp Op).continuous
    have hT_eq : ((Op'.comp Op) ∘ fun i : ℤ ↦ (hillModeBasis ν).repr f i • (hillModeBasis ν) i) =
        fun i : ℤ ↦ (hillModeBasis ν).repr f i • (hillModeBasis ν) i := by
      ext i
      rw [Function.comp_apply, map_smul, ContinuousLinearMap.comp_apply, hillModeBasis_apply,
        hleft_inv, ← hillModeBasis_apply]
    rw [hT_eq] at hT
    exact hT.unique hsum
  have hOp_Op' : Op.comp Op' = ContinuousLinearMap.id ℂ HillSpace := by
    refine ContinuousLinearMap.ext fun f ↦ ?_
    have hsum := (hillModeBasis ν).hasSum_repr f
    have hT := hsum.map (Op.comp Op') (Op.comp Op').continuous
    have hT_eq : ((Op.comp Op') ∘ fun i : ℤ ↦ (hillModeBasis ν).repr f i • (hillModeBasis ν) i) =
        fun i : ℤ ↦ (hillModeBasis ν).repr f i • (hillModeBasis ν) i := by
      ext i
      rw [Function.comp_apply, map_smul, ContinuousLinearMap.comp_apply, hillModeBasis_apply,
        hright_inv, ← hillModeBasis_apply]
    rw [hT_eq] at hT
    exact hT.unique hsum
  let A : HillSpace ≃L[ℂ] HillSpace :=
    { Op with
      invFun := Op'
      left_inv := fun f ↦ DFunLike.congr_fun hOp'_Op f
      right_inv := fun f ↦ DFunLike.congr_fun hOp_Op' f
      continuous_toFun := Op.continuous
      continuous_invFun := Op'.continuous }
  refine ⟨A, fun m hm ↦ ?_⟩
  have hpos : (0 : ℤ) ≤ (m : ℤ) := Nat.cast_nonneg m
  have hidx_pos : pairIdx (m : ℤ) = m := by simp [pairIdx, hpos]
  have hneg : ¬ ((0 : ℤ) ≤ -(m : ℤ) - (ν : ℤ)) := by omega
  have hidx_neg : pairIdx (-(m : ℤ) - (ν : ℤ)) = m := by
    dsimp only [pairIdx]; simp only [hneg, ↓reduceIte]; omega
  refine ⟨?_, ?_⟩
  · change Op (hillMode ν (m : ℤ)) =
      u₀ m • hillMode ν (m : ℤ) + v₀ m • hillMode ν (-(m : ℤ) - (ν : ℤ))
    rw [hOp_mode (m : ℤ), hσ_app]
    simp only [α, β, hidx_pos, hm, hpos, ↓reduceIte]
  · change Op (hillMode ν (-(m : ℤ) - (ν : ℤ))) =
      u₁ m • hillMode ν (m : ℤ) + v₁ m • hillMode ν (-(m : ℤ) - (ν : ℤ))
    rw [hOp_mode (-(m : ℤ) - (ν : ℤ))]
    have hσ_neg : σ_ν (-(m : ℤ) - (ν : ℤ)) = (m : ℤ) := by rw [hσ_app]; ring
    rw [hσ_neg]
    simp only [α, β, hidx_neg, hm, hneg, ↓reduceIte, add_comm]


end Papers.arxiv_1407_0216.SturmLiouville

end
