module

public import Papers.arxiv_1411_0155.PartialVariationMeasure

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Subinterval Discrepancy Bounds and Atom Criteria for the Partial Variation Measure

Formalizes the second half of Section 4 of R. B. Vinter, *Multifunctions of Bounded Variation*
(`arXiv:1411.0155`, `CC0 1.0`):

1. Subinterval discrepancy estimate `Papers.«arxiv-1411.0155».norm_partialVarMeasure_Icc_sub_le`
   comparing `partialVarMeasure` on `[a, b] ⊆ [S, T]` against the frozen-state increment
   `m(b, ξ) - m(a, ξ)` for `ξ = x̄(t)` (`t ∈ [a, b]`).
2. Singleton atom bound `Papers.«arxiv-1411.0155».norm_partialVarMeasure_singleton_le` and
   endpoint zero-atom criteria
   `Papers.«arxiv-1411.0155».partialVarMeasure_singleton_eq_zero_of_tendsto_nhdsGT_left` and
   `Papers.«arxiv-1411.0155».partialVarMeasure_singleton_eq_zero_of_tendsto_nhdsLT_right`.
3. Canonical monotone modulus of continuity `Papers.«arxiv-1411.0155».canonicalModulus` on `[S, T]`
   and non-degenerate witness
   `Papers.«arxiv-1411.0155».partialVarMeasure_linearTestMap_nondegenerate` verifying simultaneous
   satisfiability of smoothness and bounded-variation hypotheses with non-zero partial variation
   measure on `[0, 1]`.
4. Counterexample `Papers.«arxiv-1411.0155».counterexample_prop4_3_nonmonotone_modulus` showing
   that Proposition `\ref{4_3}` requires `MonotoneOn θ (Ici 0)` in addition to Section 1's
   definition `θ : [0, ∞) → [0, ∞)` with `lim_{s ↓ 0} θ(s) = 0`.

All theorems are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-1411.0155».norm_partialVarMeasure_Icc_sub_le`
- `Papers.«arxiv-1411.0155».canonicalModulus`
- `Papers.«arxiv-1411.0155».norm_partialVarMeasure_singleton_le`
- `Papers.«arxiv-1411.0155».partialVarMeasure_singleton_eq_zero_of_tendsto_nhdsGT_left`
- `Papers.«arxiv-1411.0155».partialVarMeasure_singleton_eq_zero_of_tendsto_nhdsLT_right`
- `Papers.«arxiv-1411.0155».partialVarMeasure_linearTestMap_nondegenerate`
- `Papers.«arxiv-1411.0155».counterexample_prop4_3_nonmonotone_modulus`

## Source correspondence

- `main.tex` (Section 4, lines 1209–1422):
  - Proposition (`\label{4_3}`) and Eq. (`\ref{modulus}`): `norm_partialVarMeasure_Icc_sub_le`.
  - Singleton jump and endpoint atom corollaries (used in Section 5, line 1827):
    `norm_partialVarMeasure_singleton_le`,
    `partialVarMeasure_singleton_eq_zero_of_tendsto_nhdsGT_left`,
    `partialVarMeasure_singleton_eq_zero_of_tendsto_nhdsLT_right`.

## Formalization notes

Section 1 (line 210) defines a modulus of continuity as any `θ : [0, ∞) → [0, ∞)` satisfying
`lim_{s ↓ 0} θ(s) = 0`, without requiring monotonicity. Proposition `\ref{4_3}` invokes
`|x̄(t_i^j) - ξ| ≤ θ(|t_i^j - t|) ≤ θ(|b - a|)` at line 1345, which requires `MonotoneOn θ (Ici 0)`;
without monotonicity, `counterexample_prop4_3_nonmonotone_modulus` exhibits a `C^∞` map `m` and
tent trajectory `x̄` on `[0, 2]` satisfying all literal hypotheses with right-hand side `0` and
strictly positive left-hand side.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_1411_0155

/-! ### 1. Subinterval discrepancy, singleton bounds, and zero-atom criteria -/

section SubintervalDiscrepancy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ}

private lemma sum_fin_split5 {M : Type*} [AddCommMonoid M] (n i₁ i₂ i₃ i₄ : ℕ)
    (h12 : i₁ ≤ i₂) (h23 : i₂ ≤ i₃) (h34 : i₃ ≤ i₄) (h4n : i₄ ≤ n) (f : ℕ → M) :
    ∑ i ∈ Finset.range n, f i = ∑ i ∈ Finset.Ico 0 i₁, f i + ∑ i ∈ Finset.Ico i₁ i₂, f i +
      ∑ i ∈ Finset.Ico i₂ i₃, f i + ∑ i ∈ Finset.Ico i₃ i₄, f i +
      ∑ i ∈ Finset.Ico i₄ n, f i := by
  have h1 := Finset.sum_Ico_consecutive f (Nat.zero_le i₁) (h12.trans (h23.trans (h34.trans h4n)))
  have h2 := Finset.sum_Ico_consecutive f h12 (h23.trans (h34.trans h4n))
  have h3 := Finset.sum_Ico_consecutive f h23 (h34.trans h4n)
  have h4 := Finset.sum_Ico_consecutive f h34 h4n
  rw [Finset.range_eq_Ico, ← h1, ← h2, ← h3, ← h4]; abel

private lemma tendsto_fin_sum_add {α : Type*} {n : ℕ} {l : Filter α}
    {f : Fin n → α → ℝ} {L : Fin n → ℝ} (hf : ∀ k, Tendsto (f k) l (𝓝 (L k))) :
    Tendsto (fun x ↦ ∑ k : Fin n, f k x) l (𝓝 (∑ k : Fin n, L k)) := by
  induction n with
  | zero => simp [tendsto_const_nhds]
  | succ n ih =>
    simp_rw [Fin.sum_univ_castSucc]
    exact (ih fun k ↦ hf k.castSucc).add (hf (Fin.last n))

private lemma tendsto_cumVar_nhdsLT {X P V : Type*} [PseudoMetricSpace X] [PseudoEMetricSpace V]
    (F : ℝ → X → P → Set V) (xBar : ℝ → X) (A : Set P) {S a : ℝ} (hSa : S < a) :
    Tendsto (fun a' ↦ cumVar F xBar A S a') (𝓝[<] a)
      (𝓝 (⨆ a' ∈ Ico S a, cumVar F xBar A S a')) := by
  rw [tendsto_order]; refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · simp only [lt_iSup_iff, mem_Ico, exists_prop] at hc
    obtain ⟨a₀, ha₀, hca₀⟩ := hc
    filter_upwards [Ioo_mem_nhdsLT ha₀.2] with a' ha'
    exact hca₀.trans_le
      (cumVar_monotoneOn (V := V) F xBar A S ha₀.1 (ha₀.1.trans ha'.1.le) ha'.1.le)
  · filter_upwards [Ioo_mem_nhdsLT hSa] with a' ha'
    exact (le_iSup₂ (f := fun x (_ : x ∈ Ico S a) ↦ cumVar F xBar A S x)
      a' ⟨ha'.1.le, ha'.2⟩).trans_lt hc

private lemma tendsto_cumVar_nhdsGT {X P V : Type*} [PseudoMetricSpace X] [PseudoEMetricSpace V]
    (F : ℝ → X → P → Set V) (xBar : ℝ → X) (A : Set P) {S b T : ℝ} (hSb : S ≤ b) (hbT : b < T) :
    Tendsto (fun b' ↦ cumVar F xBar A S b') (𝓝[>] b)
      (𝓝 (⨅ b' ∈ Ioc b T, cumVar F xBar A S b')) := by
  rw [tendsto_order]; refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hbT] with b' hb'
    exact hc.trans_le (iInf₂_le b' ⟨hb'.1, hb'.2.le⟩)
  · simp only [iInf_lt_iff, mem_Ioc, exists_prop] at hc
    obtain ⟨b₀, hb₀, hbc⟩ := hc
    filter_upwards [Ioo_mem_nhdsGT hb₀.1] with b' hb'
    exact (cumVar_monotoneOn (V := V) F xBar A S (hSb.trans hb'.1.le)
      (hSb.trans hb₀.1.le) hb'.2.le).trans_lt hbc

private def bumpFn (a b : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  max 0 (min 1
    (min ((k + 1 : ℝ) * (x - (a - 1 / (k + 1)))) ((k + 1 : ℝ) * (b + 1 / (k + 1) - x))))

private lemma continuous_bumpFn (a b : ℝ) (k : ℕ) : Continuous (bumpFn a b k) := by
  unfold bumpFn; fun_prop

private lemma bumpFn_nonneg (a b : ℝ) (k : ℕ) (x : ℝ) : 0 ≤ bumpFn a b k x := le_max_left 0 _

private lemma bumpFn_le_one (a b : ℝ) (k : ℕ) (x : ℝ) : bumpFn a b k x ≤ 1 :=
  max_le zero_le_one (min_le_left 1 _)

private lemma bumpFn_eq_one {a b : ℝ} (k : ℕ) {x : ℝ} (hx : x ∈ Icc a b) :
    bumpFn a b k x = 1 := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  have h1 : 1 ≤ (k + 1 : ℝ) * (x - (a - 1 / (k + 1))) := by
    have hid : (k + 1 : ℝ) * (x - (a - 1 / (k + 1))) = (k + 1 : ℝ) * (x - a) + 1 := by
      field_simp; ring
    rw [hid]; nlinarith [hx.1]
  have h2 : 1 ≤ (k + 1 : ℝ) * (b + 1 / (k + 1) - x) := by
    have hid : (k + 1 : ℝ) * (b + 1 / (k + 1) - x) = (k + 1 : ℝ) * (b - x) + 1 := by
      field_simp; ring
    rw [hid]; nlinarith [hx.2]
  rw [bumpFn, min_eq_left (le_min h1 h2), max_eq_right zero_le_one]

private lemma bumpFn_eq_zero_left (a b : ℝ) (k : ℕ) {x : ℝ} (hx : x ≤ a - 1 / (k + 1 : ℝ)) :
    bumpFn a b k x = 0 :=
  max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hx))))

private lemma bumpFn_eq_zero_right (a b : ℝ) (k : ℕ) {x : ℝ} (hx : b + 1 / (k + 1 : ℝ) ≤ x) :
    bumpFn a b k x = 0 :=
  max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hx))))

private lemma tendsto_pairVecMeasure_bump_indicator {S T : ℝ}
    (μ : Fin r → RadonSignedMeasure (Icc S T)) (a b : ℝ) (v : EuclideanSpace ℝ (Fin r)) :
    Tendsto (fun k : ℕ ↦ pairVecMeasure μ ⟨fun s ↦ bumpFn a b k s.1 • v,
      ((continuous_bumpFn a b k).comp continuous_subtype_val).smul continuous_const⟩)
      atTop (𝓝 (inner ℝ v (evalVecMeasure μ (Subtype.val ⁻¹' Icc a b)))) := by
  classical
  have hmeas : MeasurableSet (Subtype.val ⁻¹' Icc a b : Set (Icc S T)) :=
    (isClosed_Icc.preimage continuous_subtype_val).measurableSet
  rw [(integralVecMeasure_indicator_const μ hmeas v).symm]
  simp_rw [← integralVecMeasure_continuous, integralVecMeasure_apply]
  refine tendsto_fin_sum_add fun l ↦ ?_
  have hconv : ∀ (ρ : Measure (Icc S T)) [IsFiniteMeasure ρ],
      Tendsto (fun k : ℕ ↦ ∫ s : Icc S T, bumpFn a b k s.1 * v l ∂ρ) atTop
        (𝓝 (∫ s : Icc S T,
          ((Subtype.val ⁻¹' Icc a b).indicator (fun _ ↦ v) s) l ∂ρ)) := fun ρ _ ↦ by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ |v l|)
      (fun k ↦ (((continuous_bumpFn a b k).comp continuous_subtype_val).mul
        continuous_const).aestronglyMeasurable)
      (integrable_const _) (fun k ↦ .of_forall fun s ↦ ?_) (.of_forall fun s ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bumpFn_nonneg a b k s.1)]
      exact mul_le_of_le_one_left (abs_nonneg _) (bumpFn_le_one a b k s.1)
    · by_cases hs : s.1 ∈ Icc a b
      · have hs' : s ∈ (Subtype.val ⁻¹' Icc a b : Set (Icc S T)) := hs
        simp_rw [bumpFn_eq_one _ hs, one_mul, indicator_of_mem hs']
        exact tendsto_const_nhds
      · have hs' : s ∉ (Subtype.val ⁻¹' Icc a b : Set (Icc S T)) := hs
        rw [indicator_of_notMem hs', PiLp.zero_apply]
        rcases (by by_contra h; push Not at h; exact hs h : s.1 < a ∨ b < s.1) with hsa | hsb
        · obtain ⟨K, hK⟩ := exists_nat_one_div_lt (sub_pos.mpr hsa)
          refine tendsto_atTop_of_eventually_const (i₀ := K) fun k hk ↦ ?_
          have hK_pos : (0 : ℝ) < K + 1 := by positivity
          have hk_le : (K + 1 : ℝ) ≤ k + 1 := by exact_mod_cast Nat.succ_le_succ hk
          have hdiv_le : 1 / (k + 1 : ℝ) ≤ 1 / (K + 1 : ℝ) :=
            one_div_le_one_div_of_le hK_pos hk_le
          have hx_le : s.1 ≤ a - 1 / (k + 1 : ℝ) := by linarith [hdiv_le, hK]
          rw [bumpFn_eq_zero_left a b k hx_le, zero_mul]
        · obtain ⟨K, hK⟩ := exists_nat_one_div_lt (sub_pos.mpr hsb)
          refine tendsto_atTop_of_eventually_const (i₀ := K) fun k hk ↦ ?_
          have hK_pos : (0 : ℝ) < K + 1 := by positivity
          have hk_le : (K + 1 : ℝ) ≤ k + 1 := by exact_mod_cast Nat.succ_le_succ hk
          have hdiv_le : 1 / (k + 1 : ℝ) ≤ 1 / (K + 1 : ℝ) :=
            one_div_le_one_div_of_le hK_pos hk_le
          have hx_ge : b + 1 / (k + 1 : ℝ) ≤ s.1 := by linarith [hdiv_le, hK]
          rw [bumpFn_eq_zero_right a b k hx_ge, zero_mul]
  simpa only [ContinuousMap.coe_mk, PiLp.smul_apply, smul_eq_mul] using
    (hconv (μ l).toSignedMeasure.toJordanDecomposition.posPart).sub
      (hconv (μ l).toSignedMeasure.toJordanDecomposition.negPart)

omit [NormedSpace ℝ E] in
private lemma norm_bump_subinterval_piece_le {S T δ₀ ε : ℝ}
    (m : ℝ → E → EuclideanSpace ℝ (Fin r)) (xBar : ℝ → E)
    (P : IntervalPartition S T) (hmesh : P.mesh ≤ ε)
    (hfin : cumVarEpsDelta (fun t x (_ : Unit) ↦ {m t x}) xBar univ S δ₀ ε T < ⊤)
    (hδ₀ : 0 ≤ δ₀) (a b : ℝ) (k : ℕ) (i₀ i₁ : Fin (P.n + 1)) (hi : i₀ ≤ i₁) :
    ‖∑ idx ∈ Finset.Ico i₀.1 i₁.1, if hidx : idx < P.n then
        bumpFn a b k (P.pts ⟨idx, Nat.lt_succ_of_lt hidx⟩) •
          (m (P.pts ⟨idx + 1, Nat.succ_lt_succ hidx⟩)
              (xBar (P.pts ⟨idx, Nat.lt_succ_of_lt hidx⟩)) -
            m (P.pts ⟨idx, Nat.lt_succ_of_lt hidx⟩)
              (xBar (P.pts ⟨idx, Nat.lt_succ_of_lt hidx⟩)))
      else 0‖ ≤
      (cumVarEpsDelta (fun t x (_ : Unit) ↦ {m t x}) xBar univ S δ₀ ε (P.pts i₁)).toReal -
        (cumVarEpsDelta (fun t x (_ : Unit) ↦ {m t x}) xBar univ S δ₀ ε (P.pts i₀)).toReal := by
  let mMF : ℝ → E → Unit → Set (EuclideanSpace ℝ (Fin r)) := fun t x _ ↦ {m t x}
  let subP := subPartition P i₀ i₁ hi
  refine (norm_sum_le _ _).trans ?_
  have hbij := sum_Ico_dite_eq_sum_subPartition P i₀ i₁ hi
    (fun s t ↦ ‖bumpFn a b k s • (m t (xBar s) - m s (xBar s))‖)
  rw [show (∑ idx ∈ Finset.Ico i₀.1 i₁.1, ‖if hidx : idx < P.n then
      bumpFn a b k (P.pts ⟨idx, Nat.lt_succ_of_lt hidx⟩) •
        (m (P.pts ⟨idx + 1, Nat.succ_lt_succ hidx⟩)
            (xBar (P.pts ⟨idx, Nat.lt_succ_of_lt hidx⟩)) -
          m (P.pts ⟨idx, Nat.lt_succ_of_lt hidx⟩)
            (xBar (P.pts ⟨idx, Nat.lt_succ_of_lt hidx⟩)))
      else 0‖) = ∑ l : Fin subP.n, ‖bumpFn a b k (subP.pts l.castSucc) •
      (m (subP.pts l.succ) (xBar (subP.pts l.castSucc)) -
        m (subP.pts l.castSucc) (xBar (subP.pts l.castSucc)))‖ from by
    rw [← hbij]; refine Finset.sum_congr rfl fun idx _ ↦ ?_; split_ifs <;> simp]
  have hsub_fin : cumVarEpsDelta mMF xBar univ (P.pts i₀) δ₀ ε (P.pts i₁) < ⊤ :=
    (le_add_self.trans (cumVarEpsDelta_add_le mMF xBar univ δ₀ ε
      (P.pts_mem_Icc i₀).1 (P.monotone hi))).trans_lt
      ((cumVarEpsDelta_monotoneOn (V := EuclideanSpace ℝ (Fin r)) mMF xBar univ S δ₀ ε
        (P.pts_mem_Icc i₁).1 P.le (P.pts_mem_Icc i₁).2).trans_lt hfin)
  have hpart_lt : partVarSum mMF xBar univ δ₀ subP < ⊤ :=
    (partVarSum_le_cumVarEpsDelta subP
      ((mesh_subPartition_le P i₀ i₁ hi).trans hmesh)).trans_lt hsub_fin
  have hsum := sum_le_toReal_partVarSum mMF xBar univ subP hpart_lt
    (fun l ↦ ‖bumpFn a b k (subP.pts l.castSucc) •
      (m (subP.pts l.succ) (xBar (subP.pts l.castSucc)) -
        m (subP.pts l.castSucc) (xBar (subP.pts l.castSucc)))‖)
    (fun _ ↦ norm_nonneg _) fun l ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (bumpFn_nonneg a b k _)]
      refine (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (norm_nonneg _)
        (bumpFn_le_one a b k _))).trans (le_iSup₂_of_le (xBar (subP.pts l.castSucc))
        (mem_trajectoryTube.mpr
          ⟨subP.pts l.castSucc, ⟨le_rfl, (subP.step_lt l).le⟩, by simpa using hδ₀⟩)
        (le_iSup₂_of_le () (mem_univ ()) (by
          simp only [mMF, Metric.hausdorffEDist_singleton, edist_dist, dist_eq_norm, le_rfl])))
  exact hsum.trans (partVarSum_subPartition_le_sub mMF xBar univ P hmesh hfin i₀ i₁ hi)

private lemma norm_bump_mid_piece_le {S T δ' δ ε : ℝ}
    (m : ℝ → E → EuclideanSpace ℝ (Fin r)) (xBar : ℝ → E)
    (hm_c1 : ∀ t ∈ Icc S T, ContDiffOn ℝ 1 (m t) (Metric.ball (xBar t) δ'))
    (hδ : δ ∈ Ioo 0 δ')
    (hfin : cumVarEpsDelta (fun t x (_ : Unit) ↦ {fderiv ℝ (m t) x}) xBar univ S δ ε T < ⊤)
    {a b t : ℝ} (ha : a ∈ Icc S T) (hb : b ∈ Icc S T) (ht : t ∈ Icc a b)
    {ξ : E} (hξ : ξ = xBar t) {θ : ℝ → ℝ} (hθ_mono : MonotoneOn θ (Ici 0))
    (hθ_mod : ∀ u ∈ Icc S T, ∀ v ∈ Icc S T, dist (xBar u) (xBar v) ≤ θ |u - v|)
    (hθ_le : θ |b - a| ≤ δ) (P : IntervalPartition S T) (hmesh : P.mesh ≤ ε) (k : ℕ)
    (i₂ i₃ : Fin (P.n + 1)) (h23 : i₂ ≤ i₃) (hi₂ : P.pts i₂ = a) (hi₃ : P.pts i₃ = b) :
    ‖(∑ idx ∈ Finset.Ico i₂.1 i₃.1, if hidx : idx < P.n then
        bumpFn a b k (P.pts ⟨idx, Nat.lt_succ_of_lt hidx⟩) •
          (m (P.pts ⟨idx + 1, Nat.succ_lt_succ hidx⟩)
              (xBar (P.pts ⟨idx, Nat.lt_succ_of_lt hidx⟩)) -
            m (P.pts ⟨idx, Nat.lt_succ_of_lt hidx⟩)
              (xBar (P.pts ⟨idx, Nat.lt_succ_of_lt hidx⟩)))
      else 0) - (m b ξ - m a ξ)‖ ≤ θ |b - a| *
        ((cumVarEpsDelta
            (fun t x (_ : Unit) ↦ {fderiv ℝ (m t) x}) xBar univ S δ ε b).toReal -
          (cumVarEpsDelta
            (fun t x (_ : Unit) ↦ {fderiv ℝ (m t) x}) xBar univ S δ ε a).toReal) := by
  let DmMF : ℝ → E → Unit → Set (E →L[ℝ] EuclideanSpace ℝ (Fin r)) :=
    fun t x _ ↦ {fderiv ℝ (m t) x}
  let subP := subPartition P i₂ i₃ h23
  have hsum_eq : (∑ idx ∈ Finset.Ico i₂.1 i₃.1, if hidx : idx < P.n then
      bumpFn a b k (P.pts ⟨idx, Nat.lt_succ_of_lt hidx⟩) •
        (m (P.pts ⟨idx + 1, Nat.succ_lt_succ hidx⟩)
            (xBar (P.pts ⟨idx, Nat.lt_succ_of_lt hidx⟩)) -
          m (P.pts ⟨idx, Nat.lt_succ_of_lt hidx⟩)
            (xBar (P.pts ⟨idx, Nat.lt_succ_of_lt hidx⟩)))
      else 0) = ∑ l : Fin subP.n, (m (subP.pts l.succ) (xBar (subP.pts l.castSucc)) -
        m (subP.pts l.castSucc) (xBar (subP.pts l.castSucc))) := by
    rw [sum_Ico_dite_eq_sum_subPartition P i₂ i₃ h23
      (fun s t ↦ bumpFn a b k s • (m t (xBar s) - m s (xBar s)))]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [bumpFn_eq_one k ⟨hi₂ ▸ (subP.pts_mem_Icc l.castSucc).1,
      hi₃ ▸ (subP.pts_mem_Icc l.castSucc).2⟩, one_smul]
  have htele : m b ξ - m a ξ =
      ∑ l : Fin subP.n, (m (subP.pts l.succ) ξ - m (subP.pts l.castSucc) ξ) := by
    rw [← hi₃, ← hi₂, ← sum_subPartition_sub P i₂ i₃ h23 (fun s ↦ m s ξ)]
  rw [hsum_eq, htele, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hsub_fin : cumVarEpsDelta DmMF xBar univ (P.pts i₂) δ ε (P.pts i₃) < ⊤ :=
    (le_add_self.trans (cumVarEpsDelta_add_le DmMF xBar univ δ ε
      (P.pts_mem_Icc i₂).1 (P.monotone h23))).trans_lt
      ((cumVarEpsDelta_monotoneOn (V := E →L[ℝ] EuclideanSpace ℝ (Fin r)) DmMF xBar univ S δ ε
        (P.pts_mem_Icc i₃).1 P.le (P.pts_mem_Icc i₃).2).trans_lt hfin)
  have hpart_lt : partVarSum DmMF xBar univ δ subP < ⊤ :=
    (partVarSum_le_cumVarEpsDelta subP
      ((mesh_subPartition_le P i₂ i₃ h23).trans hmesh)).trans_lt hsub_fin
  let Φ : Fin subP.n → ℝ := fun l ↦
    (⨆ y ∈ trajectoryTube xBar (subP.pts l.castSucc) (subP.pts l.succ) δ,
      ⨆ u ∈ (univ : Set Unit),
        Metric.hausdorffEDist
          (DmMF (subP.pts l.succ) y u) (DmMF (subP.pts l.castSucc) y u)).toReal
  have hterm : ∀ l : Fin subP.n, ‖(m (subP.pts l.succ) (xBar (subP.pts l.castSucc)) -
      m (subP.pts l.castSucc) (xBar (subP.pts l.castSucc))) -
      (m (subP.pts l.succ) ξ - m (subP.pts l.castSucc) ξ)‖ ≤ θ |b - a| * Φ l := fun l ↦ by
    let t₁ := subP.pts l.castSucc; let t₂ := subP.pts l.succ
    have ht₁ : t₁ ∈ Icc a b :=
      ⟨hi₂ ▸ (subP.pts_mem_Icc l.castSucc).1, hi₃ ▸ (subP.pts_mem_Icc l.castSucc).2⟩
    have ht₂ : t₂ ∈ Icc a b :=
      ⟨hi₂ ▸ (subP.pts_mem_Icc l.succ).1, hi₃ ▸ (subP.pts_mem_Icc l.succ).2⟩
    have hdist_le : ∀ {u₁ u₂ : ℝ}, u₁ ∈ Icc a b → u₂ ∈ Icc a b →
        dist (xBar u₁) (xBar u₂) ≤ θ |b - a| := fun hu₁ hu₂ ↦
      (hθ_mod _ ⟨ha.1.trans hu₁.1, hu₁.2.trans hb.2⟩
        _ ⟨ha.1.trans hu₂.1, hu₂.2.trans hb.2⟩).trans
        (hθ_mono (abs_nonneg _) (abs_nonneg _) (abs_le.mpr
          ⟨by linarith [hu₁.1, hu₂.2, abs_nonneg (b - a), le_abs_self (b - a)],
           by linarith [hu₁.2, hu₂.1, abs_nonneg (b - a), le_abs_self (b - a)]⟩))
    have hξ_cb : ξ ∈ Metric.closedBall (xBar t₁) δ := by
      rw [Metric.mem_closedBall, hξ]; exact (hdist_le ht ht₁).trans hθ_le
    have hmvt := norm_diff_sub_diff_le_of_segment hm_c1 ⟨ha.1.trans ht₁.1, ht₁.2.trans hb.2⟩
      ⟨ha.1.trans ht₂.1, ht₂.2.trans hb.2⟩
      ⟨Metric.mem_ball_self (hδ.1.trans hδ.2),
        Metric.mem_ball.mpr (by rw [hξ]; exact (hdist_le ht ht₁).trans_lt (hθ_le.trans_lt hδ.2))⟩
      ⟨Metric.mem_ball.mpr ((hdist_le ht₁ ht₂).trans_lt (hθ_le.trans_lt hδ.2)),
        Metric.mem_ball.mpr (by rw [hξ]; exact (hdist_le ht ht₂).trans_lt (hθ_le.trans_lt hδ.2))⟩
      (fun x hx ↦ mem_trajectoryTube.mpr ⟨t₁, ⟨le_rfl, (subP.step_lt l).le⟩,
        (convex_closedBall (xBar t₁) δ).segment_subset
          hξ_cb (Metric.mem_closedBall_self hδ.1.le) hx⟩)
      (lt_of_le_of_lt (iSup_hausdorffEDist_le_partVarSum DmMF xBar univ δ subP l) hpart_lt)
      (fun x hx ↦ le_iSup₂_of_le x hx (le_iSup₂_of_le () (mem_univ ()) le_rfl))
    have hnx : ‖xBar t₁ - ξ‖ ≤ θ |b - a| := by rw [← dist_eq_norm, hξ]; exact hdist_le ht₁ ht
    exact (hmvt.trans
      (mul_le_mul_of_nonneg_left hnx ENNReal.toReal_nonneg)).trans_eq (mul_comm _ _)
  have hθ_nn : 0 ≤ θ |b - a| :=
    dist_nonneg.trans ((hθ_mod a ha b hb).trans_eq (by rw [abs_sub_comm]))
  have hΦ_le := sum_le_toReal_partVarSum DmMF xBar univ subP hpart_lt Φ
    (fun _ ↦ ENNReal.toReal_nonneg) fun _ ↦ ENNReal.ofReal_toReal_le
  have hsub_le := partVarSum_subPartition_le_sub DmMF xBar univ P hmesh hfin i₂ i₃ h23
  calc ∑ l : Fin subP.n, ‖(m (subP.pts l.succ) (xBar (subP.pts l.castSucc)) -
          m (subP.pts l.castSucc) (xBar (subP.pts l.castSucc))) -
        (m (subP.pts l.succ) ξ - m (subP.pts l.castSucc) ξ)‖
      ≤ ∑ l : Fin subP.n, θ |b - a| * Φ l := Finset.sum_le_sum fun l _ ↦ hterm l
    _ = θ |b - a| * ∑ l : Fin subP.n, Φ l := (Finset.mul_sum _ _ _).symm
    _ ≤ θ |b - a| * ((cumVarEpsDelta DmMF xBar univ S δ ε b).toReal -
          (cumVarEpsDelta DmMF xBar univ S δ ε a).toReal) :=
        mul_le_mul_of_nonneg_left (hΦ_le.trans (hsub_le.trans_eq (by rw [hi₂, hi₃]))) hθ_nn

private lemma inner_bump_sub_le_eps {S T δ' : ℝ}
    (m : ℝ → E → EuclideanSpace ℝ (Fin r)) (xBar : ℝ → E)
    (hxBar : ContinuousOn xBar (Icc S T)) (hδ' : 0 < δ')
    (hm_c1 : ∀ t ∈ Icc S T, ContDiffOn ℝ 1 (m t) (Metric.ball (xBar t) δ'))
    (hm_bv : HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {m t x}) xBar univ S T)
    (hDm_bv : HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {fderiv ℝ (m t) x}) xBar univ S T)
    (hST : S < T) {a b : ℝ} (ha : a ∈ Icc S T) (hb : b ∈ Icc S T) (hab : a ≤ b)
    {δ : ℝ} (hδ : δ ∈ Ioo 0 δ') {t : ℝ} (ht : t ∈ Icc a b) {ξ : E} (hξ : ξ = xBar t)
    {θ : ℝ → ℝ} (hθ_mono : MonotoneOn θ (Ici 0))
    (hθ_mod : ∀ u ∈ Icc S T, ∀ v ∈ Icc S T, dist (xBar u) (xBar v) ≤ θ |u - v|)
    (hθ_le : θ |b - a| ≤ δ) (v : EuclideanSpace ℝ (Fin r)) (hv : ‖v‖ ≤ 1)
    (k : ℕ) {δ₀ ε : ℝ} (hδ₀_nn : 0 ≤ δ₀) (hε_pos : 0 < ε)
    (hfin_m_ε : cumVarEpsDelta (fun t x (_ : Unit) ↦ {m t x}) xBar univ S δ₀ ε T < ⊤)
    (hfin_Dm_ε : cumVarEpsDelta (fun t x (_ : Unit) ↦ {fderiv ℝ (m t) x}) xBar univ S δ ε T < ⊤) :
    |pairVecMeasure (partialVarMeasure m xBar S T)
        ⟨fun s ↦ bumpFn a b k s.1 • v,
          ((continuous_bumpFn a b k).comp continuous_subtype_val).smul continuous_const⟩ -
        inner ℝ (m b ξ - m a ξ) v| ≤
      θ |b - a| *
        ((cumVarEpsDelta (fun t x (_ : Unit) ↦ {fderiv ℝ (m t) x}) xBar univ S δ ε b).toReal -
          (cumVarEpsDelta (fun t x (_ : Unit) ↦ {fderiv ℝ (m t) x}) xBar univ S δ ε a).toReal) +
        (if a = S then 0 else
          (cumVarEpsDelta (fun t x (_ : Unit) ↦ {m t x}) xBar univ S δ₀ ε a).toReal -
            (cumVarEpsDelta (fun t x (_ : Unit) ↦ {m t x}) xBar univ S δ₀ ε
              (max S (a - 1 / (k + 1 : ℝ)))).toReal) +
        (if b = T then 0 else
          (cumVarEpsDelta (fun t x (_ : Unit) ↦ {m t x}) xBar univ S δ₀ ε
              (min T (b + 1 / (k + 1 : ℝ)))).toReal -
            (cumVarEpsDelta (fun t x (_ : Unit) ↦ {m t x}) xBar univ S δ₀ ε b).toReal) := by
  let ak := max S (a - 1 / (k + 1 : ℝ)); let bk := min T (b + 1 / (k + 1 : ℝ))
  have hak_mem : ak ∈ Icc S T :=
    ⟨le_max_left S _, max_le hST.le ((sub_le_self a (by positivity)).trans ha.2)⟩
  have hbk_mem : bk ∈ Icc S T :=
    ⟨le_min hST.le (hb.1.trans (le_add_of_nonneg_right (by positivity))), min_le_left T _⟩
  have hak_a : ak ≤ a := max_le ha.1 (sub_le_self a (by positivity))
  have hbbk : b ≤ bk := le_min hb.2 (le_add_of_nonneg_right (by positivity))
  let P : ℕ → IntervalPartition S T := fun j ↦
    ((((IntervalPartition.uniform hST (j + 1) (Nat.succ_pos j)).insertPoint
      hak_mem).insertPoint ha).insertPoint hb).insertPoint hbk_mem
  have hPm : ∀ j : ℕ, (P j).mesh ≤
      (IntervalPartition.uniform hST (j + 1) (Nat.succ_pos j)).mesh := fun _ ↦
    (IntervalPartition.mesh_insertPoint_le _ _).trans
      ((IntervalPartition.mesh_insertPoint_le _ _).trans
        ((IntervalPartition.mesh_insertPoint_le _ _).trans
          (IntervalPartition.mesh_insertPoint_le _ _)))
  have hP_tend : Tendsto (fun j ↦ (P j).mesh) atTop (𝓝 0) :=
    squeeze_zero (fun j ↦ (P j).mesh_nonneg) hPm (tendsto_mesh_uniform hST)
  let Gk : C(Icc S T, EuclideanSpace ℝ (Fin r)) :=
    ⟨fun s ↦ bumpFn a b k s.1 • v,
      ((continuous_bumpFn a b k).comp continuous_subtype_val).smul continuous_const⟩
  let ξSeq : ∀ j, Fin (P j).n → E := fun j i ↦ xBar ((P j).pts i.castSucc)
  have h_weak := tendsto_pairVecMeasure_partialVarMeasure m xBar hxBar hδ' hm_c1 hm_bv hDm_bv
    P hP_tend (fun _ ↦ 0) (fun _ ↦ le_rfl) tendsto_const_nhds ξSeq (fun j i ↦
      mem_trajectoryTube.mpr
        ⟨(P j).pts i.castSucc, ⟨le_rfl, ((P j).step_lt i).le⟩, by simp [ξSeq]⟩) Gk
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp hP_tend ε hε_pos
  refine le_of_tendsto
    ((continuous_abs.continuousAt.tendsto).comp (h_weak.sub tendsto_const_nhds)) ?_
  refine eventually_atTop.mpr ⟨J, fun j hj ↦ ?_⟩
  have hjm : (P j).mesh ≤ ε := by
    simpa [Real.dist_eq, abs_of_nonneg (P j).mesh_nonneg] using (hJ j hj).le
  obtain ⟨i₁, hi₁⟩ := IntervalPartition.mem_toFinset.mp (by simp [P] : ak ∈ (P j).toFinset)
  obtain ⟨i₂, hi₂⟩ := IntervalPartition.mem_toFinset.mp (by simp [P] : a ∈ (P j).toFinset)
  obtain ⟨i₃, hi₃⟩ := IntervalPartition.mem_toFinset.mp (by simp [P] : b ∈ (P j).toFinset)
  obtain ⟨i₄, hi₄⟩ := IntervalPartition.mem_toFinset.mp (by simp [P] : bk ∈ (P j).toFinset)
  have h12 : i₁ ≤ i₂ := (P j).strictMono.le_iff_le.mp (by rw [hi₁, hi₂]; exact hak_a)
  have h23 : i₂ ≤ i₃ := (P j).strictMono.le_iff_le.mp (by rw [hi₂, hi₃]; exact hab)
  have h34 : i₃ ≤ i₄ := (P j).strictMono.le_iff_le.mp (by rw [hi₃, hi₄]; exact hbbk)
  have h4n : i₄.1 ≤ (P j).n := Nat.le_of_lt_succ i₄.isLt
  let sv : ℕ → EuclideanSpace ℝ (Fin r) := fun idx ↦ if hidx : idx < (P j).n then
    bumpFn a b k ((P j).pts ⟨idx, Nat.lt_succ_of_lt hidx⟩) •
      (m ((P j).pts ⟨idx + 1, Nat.succ_lt_succ hidx⟩)
          (xBar ((P j).pts ⟨idx, Nat.lt_succ_of_lt hidx⟩)) -
        m ((P j).pts ⟨idx, Nat.lt_succ_of_lt hidx⟩)
          (xBar ((P j).pts ⟨idx, Nat.lt_succ_of_lt hidx⟩))) else 0
  have hpair_eq : pairVecMeasure (discretePartialMeasure m (P j) (ξSeq j)) Gk =
      inner ℝ (∑ idx ∈ Finset.range (P j).n, sv idx) v := by
    rw [pairVecMeasure_discretePartialMeasure, sum_inner]
    refine Finset.sum_bij' (fun i _ ↦ i.1)
      (fun idx hidx ↦ ⟨idx, Finset.mem_range.mp hidx⟩)
      (fun i _ ↦ Finset.mem_range.mpr i.isLt) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun i _ ↦ by
        simp only [Gk, ContinuousMap.coe_mk, sv, dite_eq_left i.isLt, ξSeq,
          inner_smul_left, inner_smul_right, conj_trivial]
        have hc : (⟨i.1, Nat.lt_succ_of_lt i.isLt⟩ : Fin ((P j).n + 1)) = i.castSucc :=
          Fin.ext rfl
        have hs : (⟨i.1 + 1, Nat.succ_lt_succ i.isLt⟩ : Fin ((P j).n + 1)) = i.succ :=
          Fin.ext rfl
        rw [hc, hs])
  have hP0 : ∑ idx ∈ Finset.Ico 0 i₁.1, sv idx = 0 := Finset.sum_eq_zero fun idx hidx ↦ by
    rw [Finset.mem_Ico] at hidx
    have hlt : idx < (P j).n := hidx.2.trans_le (Nat.le_of_lt_succ i₁.isLt)
    simp only [sv, dite_eq_left hlt]
    have hak_eq : ak = a - 1 / (k + 1 : ℝ) := by
      rcases le_total (a - 1 / (k + 1 : ℝ)) S with hle | hlt'
      · exfalso
        have hlt_S : (P j).pts ⟨idx, Nat.lt_succ_of_lt hlt⟩ < S :=
          (((P j).strictMono (Fin.mk_lt_mk.mpr hidx.2)).trans_eq hi₁).trans_eq (max_eq_left hle)
        linarith [((P j).pts_mem_Icc ⟨idx, Nat.lt_succ_of_lt hlt⟩).1]
      · exact max_eq_right hlt'
    have hle_ak : (P j).pts ⟨idx, Nat.lt_succ_of_lt hlt⟩ ≤ a - 1 / (k + 1 : ℝ) :=
      hak_eq ▸ (((P j).strictMono (Fin.mk_lt_mk.mpr hidx.2)).trans_eq hi₁).le
    rw [bumpFn_eq_zero_left a b k hle_ak, zero_smul]
  have hP4 : ∑ idx ∈ Finset.Ico i₄.1 (P j).n, sv idx = 0 := Finset.sum_eq_zero fun idx hidx ↦ by
    rw [Finset.mem_Ico] at hidx; simp only [sv, dite_eq_left hidx.2]
    have hbk_eq : bk = b + 1 / (k + 1 : ℝ) := by
      rcases le_total T (b + 1 / (k + 1 : ℝ)) with hle | hlt'
      · exfalso
        have hgt_T : T < (P j).pts (Fin.last (P j).n) :=
          ((min_eq_left hle).symm.trans_le
            (hi₄.symm.le.trans ((P j).monotone (Fin.mk_le_mk.mpr hidx.1)))).trans_lt
            ((P j).strictMono
              (show (⟨idx, Nat.lt_succ_of_lt hidx.2⟩ : Fin ((P j).n + 1)) < Fin.last (P j).n from
                hidx.2))
        rw [(P j).pts_last] at hgt_T
        exact lt_irrefl T hgt_T
      · exact min_eq_right hlt'
    have hge_bk : b + 1 / (k + 1 : ℝ) ≤ (P j).pts ⟨idx, Nat.lt_succ_of_lt hidx.2⟩ :=
      hbk_eq ▸ (hi₄.symm.le.trans ((P j).monotone (Fin.mk_le_mk.mpr hidx.1)))
    rw [bumpFn_eq_zero_right a b k hge_bk, zero_smul]
  have hP1 : ‖∑ idx ∈ Finset.Ico i₁.1 i₂.1, sv idx‖ ≤ if a = S then 0 else
      (cumVarEpsDelta (fun t x (_ : Unit) ↦ {m t x}) xBar univ S δ₀ ε a).toReal -
        (cumVarEpsDelta (fun t x (_ : Unit) ↦ {m t x}) xBar univ S δ₀ ε ak).toReal := by
    by_cases haS : a = S
    · have hak_S : ak = S := by
        dsimp [ak]; rw [haS, max_eq_left]
        linarith [show (0 : ℝ) ≤ 1 / (k + 1 : ℝ) by positivity]
      have hi12 : i₁ = i₂ :=
        (P j).strictMono.injective (hi₁.trans (hak_S.trans (haS.symm.trans hi₂.symm)))
      rw [ite_eq_left haS, hi12, Finset.Ico_self, Finset.sum_empty, norm_zero]
    · rw [ite_eq_right haS]; simpa [sv, hi₁, hi₂] using
        norm_bump_subinterval_piece_le m xBar (P j) hjm hfin_m_ε hδ₀_nn a b k i₁ i₂ h12
  have hP3 : ‖∑ idx ∈ Finset.Ico i₃.1 i₄.1, sv idx‖ ≤ if b = T then 0 else
      (cumVarEpsDelta (fun t x (_ : Unit) ↦ {m t x}) xBar univ S δ₀ ε bk).toReal -
        (cumVarEpsDelta (fun t x (_ : Unit) ↦ {m t x}) xBar univ S δ₀ ε b).toReal := by
    by_cases hbT : b = T
    · have hbk_T : bk = T := by
        dsimp [bk]; rw [hbT, min_eq_left]
        linarith [show (0 : ℝ) ≤ 1 / (k + 1 : ℝ) by positivity]
      have hi34 : i₃ = i₄ :=
        (P j).strictMono.injective (hi₃.trans (hbT.trans (hbk_T.symm.trans hi₄.symm)))
      rw [ite_eq_left hbT, hi34, Finset.Ico_self, Finset.sum_empty, norm_zero]
    · rw [ite_eq_right hbT]; simpa [sv, hi₃, hi₄] using
        norm_bump_subinterval_piece_le m xBar (P j) hjm hfin_m_ε hδ₀_nn a b k i₃ i₄ h34
  have hP2 := norm_bump_mid_piece_le m xBar hm_c1 hδ hfin_Dm_ε ha hb ht hξ hθ_mono hθ_mod hθ_le
    (P j) hjm k i₂ i₃ h23 hi₂ hi₃
  dsimp only [Function.comp_apply]
  rw [hpair_eq, ← inner_sub_left]
  refine (abs_real_inner_le_norm _ v).trans
    ((mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans ?_)
  rw [mul_one, sum_fin_split5 (P j).n i₁.1 i₂.1 i₃.1 i₄.1 h12 h23 h34 h4n sv,
    hP0, hP4, zero_add, add_zero,
    show (∑ idx ∈ Finset.Ico i₁.1 i₂.1, sv idx + ∑ idx ∈ Finset.Ico i₂.1 i₃.1, sv idx +
      ∑ idx ∈ Finset.Ico i₃.1 i₄.1, sv idx) - (m b ξ - m a ξ) =
      (∑ idx ∈ Finset.Ico i₂.1 i₃.1, sv idx - (m b ξ - m a ξ)) +
        ∑ idx ∈ Finset.Ico i₁.1 i₂.1, sv idx +
        ∑ idx ∈ Finset.Ico i₃.1 i₄.1, sv idx by abel]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    (add_le_add (add_le_add hP2 hP1) hP3)

private lemma tendsto_discrepancy_rhs {l : Filter ℝ} (c : ℝ) {S T a b : ℝ}
    (fD_b fD_a f_a f_ak f_bk f_b : ℝ → ℝ) {LD_b LD_a L_a L_ak L_bk L_b : ℝ}
    (hDb : Tendsto fD_b l (𝓝 LD_b)) (hDa : Tendsto fD_a l (𝓝 LD_a)) (ha : Tendsto f_a l (𝓝 L_a))
    (hak : Tendsto f_ak l (𝓝 L_ak)) (hbk : Tendsto f_bk l (𝓝 L_bk)) (hb : Tendsto f_b l (𝓝 L_b)) :
    Tendsto (fun x ↦ c * (fD_b x - fD_a x) + (if a = S then 0 else f_a x - f_ak x) +
      (if b = T then 0 else f_bk x - f_b x)) l
      (𝓝 (c * (LD_b - LD_a) + (if a = S then 0 else L_a - L_ak) +
        (if b = T then 0 else L_bk - L_b))) :=
  ((tendsto_const_nhds.mul (hDb.sub hDa)).add
    (by split_ifs <;> [exact tendsto_const_nhds; exact ha.sub hak])).add
    (by split_ifs <;> [exact tendsto_const_nhds; exact hbk.sub hb])

/-- Subinterval discrepancy bound for `partialVarMeasure` on `[a, b] ⊆ [S, T]`: the difference
between the measure of `[a, b]` and the frozen-state increment `m(b, ξ) - m(a, ξ)` (with
`ξ = x̄(t)` for some `t ∈ [a, b]`) is bounded by the derivative variation times `θ |b - a|`
plus the one-sided jump contributions of the cumulative variation at `a` (zero when `a = S`)
and `b` (zero when `b = T`). -/
theorem norm_partialVarMeasure_Icc_sub_le {S T δ' : ℝ}
    (m : ℝ → E → EuclideanSpace ℝ (Fin r)) (xBar : ℝ → E)
    (hxBar : ContinuousOn xBar (Icc S T)) (hδ' : 0 < δ')
    (hm_c1 : ∀ t ∈ Icc S T, ContDiffOn ℝ 1 (m t) (Metric.ball (xBar t) δ'))
    (hm_bv : HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {m t x}) xBar univ S T)
    (hDm_bv : HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {fderiv ℝ (m t) x}) xBar univ S T)
    {a b : ℝ} (ha : a ∈ Icc S T) (hb : b ∈ Icc S T) (hab : a ≤ b)
    {δ : ℝ} (hδ : δ ∈ Ioo 0 δ')
    (hδ_m : cumVarDelta (fun t x (_ : Unit) ↦ {m t x}) xBar univ S δ T < ⊤)
    (hδ_Dm : cumVarDelta (fun t x (_ : Unit) ↦ {fderiv ℝ (m t) x}) xBar univ S δ T < ⊤)
    {t : ℝ} (ht : t ∈ Icc a b) {ξ : E} (hξ : ξ = xBar t)
    {θ : ℝ → ℝ} (hθ_mono : MonotoneOn θ (Ici 0))
    (hθ_mod : ∀ u ∈ Icc S T, ∀ v ∈ Icc S T, dist (xBar u) (xBar v) ≤ θ |u - v|)
    (hθ_le : θ |b - a| ≤ δ) :
    ‖evalVecMeasure (partialVarMeasure m xBar S T) (Subtype.val ⁻¹' Icc a b) -
        (m b ξ - m a ξ)‖ ≤
      θ |b - a| *
        ((cumVarDelta (fun t x (_ : Unit) ↦ {fderiv ℝ (m t) x}) xBar univ S δ b).toReal -
          (cumVarDelta (fun t x (_ : Unit) ↦ {fderiv ℝ (m t) x}) xBar univ S δ a).toReal)
      + (if a = S then 0 else
        (cumVar (fun t x (_ : Unit) ↦ {m t x}) xBar univ S a).toReal -
          (⨆ a' ∈ Ico S a, cumVar (fun t x (_ : Unit) ↦ {m t x}) xBar univ S a').toReal)
      + (if b = T then 0 else
        (⨅ b' ∈ Ioc b T, cumVar (fun t x (_ : Unit) ↦ {m t x}) xBar univ S b').toReal -
          (cumVar (fun t x (_ : Unit) ↦ {m t x}) xBar univ S b).toReal) := by
  classical
  let mMF : ℝ → E → Unit → Set (EuclideanSpace ℝ (Fin r)) := fun t x _ ↦ {m t x}
  let DmMF : ℝ → E → Unit → Set (E →L[ℝ] EuclideanSpace ℝ (Fin r)) :=
    fun t x _ ↦ {fderiv ℝ (m t) x}
  let μ := partialVarMeasure m xBar S T
  have hST_le : S ≤ T := ha.1.trans ha.2
  rcases hST_le.eq_or_lt with hST_eq | hST
  · subst hST_eq
    rw [partialVarMeasure_eq_zero_of_le m xBar le_rfl, evalVecMeasure_zero,
      le_antisymm ha.2 ha.1, le_antisymm hb.2 hb.1]; simp
  have h_inner_bound : ∀ v : EuclideanSpace ℝ (Fin r), ‖v‖ ≤ 1 →
      |inner ℝ (evalVecMeasure μ (Subtype.val ⁻¹' Icc a b) - (m b ξ - m a ξ)) v| ≤
        θ |b - a| * ((cumVarDelta DmMF xBar univ S δ b).toReal -
            (cumVarDelta DmMF xBar univ S δ a).toReal) +
          (if a = S then 0 else (cumVar mMF xBar univ S a).toReal -
              (⨆ a' ∈ Ico S a, cumVar mMF xBar univ S a').toReal) +
          (if b = T then 0 else (⨅ b' ∈ Ioc b T, cumVar mMF xBar univ S b').toReal -
              (cumVar mMF xBar univ S b).toReal) := fun v hv ↦ by
    let Gk (k : ℕ) : C(Icc S T, EuclideanSpace ℝ (Fin r)) :=
      ⟨fun s ↦ bumpFn a b k s.1 • v,
        ((continuous_bumpFn a b k).comp continuous_subtype_val).smul continuous_const⟩
    have hm_t : ∀ {δ₀ ε₀ : ℝ} (hε₀ : 0 < ε₀)
        (hfin₀ : cumVarEpsDelta mMF xBar univ S δ₀ ε₀ T < ⊤) {x : ℝ} (hx : x ∈ Icc S T),
        Tendsto (fun ε ↦ (cumVarEpsDelta mMF xBar univ S δ₀ ε x).toReal)
          (𝓝[>] 0) (𝓝 (cumVarDelta mMF xBar univ S δ₀ x).toReal) :=
      fun {δ₀ ε₀} hε₀ hfin₀ {x} hx ↦
        tendsto_toReal_cumVarEpsDelta hε₀ ((cumVarEpsDelta_monotoneOn
          (V := EuclideanSpace ℝ (Fin r)) mMF xBar univ S δ₀ ε₀ hx.1 hST_le hx.2).trans_lt hfin₀)
    have hDm_t : ∀ {ε₁ : ℝ} (hε₁ : 0 < ε₁)
        (hfin₁ : cumVarEpsDelta DmMF xBar univ S δ ε₁ T < ⊤) {x : ℝ} (hx : x ∈ Icc S T),
        Tendsto (fun ε ↦ (cumVarEpsDelta DmMF xBar univ S δ ε x).toReal)
          (𝓝[>] 0) (𝓝 (cumVarDelta DmMF xBar univ S δ x).toReal) :=
      fun {ε₁} hε₁ hfin₁ {x} hx ↦
        tendsto_toReal_cumVarEpsDelta hε₁ ((cumVarEpsDelta_monotoneOn
          (V := E →L[ℝ] EuclideanSpace ℝ (Fin r)) DmMF xBar univ S δ ε₁
            hx.1 hST_le hx.2).trans_lt hfin₁)
    have h_k_bound : ∀ k : ℕ, |pairVecMeasure μ (Gk k) - inner ℝ (m b ξ - m a ξ) v| ≤
        θ |b - a| * ((cumVarDelta DmMF xBar univ S δ b).toReal -
            (cumVarDelta DmMF xBar univ S δ a).toReal) +
          (if a = S then 0 else (cumVar mMF xBar univ S a).toReal -
              (cumVar mMF xBar univ S (max S (a - 1 / (k + 1 : ℝ)))).toReal) +
          (if b = T then 0 else (cumVar mMF xBar univ S (min T (b + 1 / (k + 1 : ℝ)))).toReal -
              (cumVar mMF xBar univ S b).toReal) := fun k ↦ by
      let ak := max S (a - 1 / (k + 1 : ℝ)); let bk := min T (b + 1 / (k + 1 : ℝ))
      have hak_mem : ak ∈ Icc S T :=
        ⟨le_max_left S _, max_le hST_le ((sub_le_self a (by positivity)).trans ha.2)⟩
      have hbk_mem : bk ∈ Icc S T :=
        ⟨le_min hST_le (hb.1.trans (le_add_of_nonneg_right (by positivity))), min_le_left T _⟩
      have h_d0 : ∀ δ₀ ∈ Ioo 0 δ, |pairVecMeasure μ (Gk k) - inner ℝ (m b ξ - m a ξ) v| ≤
          θ |b - a| * ((cumVarDelta DmMF xBar univ S δ b).toReal -
              (cumVarDelta DmMF xBar univ S δ a).toReal) +
            (if a = S then 0 else (cumVarDelta mMF xBar univ S δ₀ a).toReal -
                (cumVarDelta mMF xBar univ S δ₀ ak).toReal) +
            (if b = T then 0 else (cumVarDelta mMF xBar univ S δ₀ bk).toReal -
                (cumVarDelta mMF xBar univ S δ₀ b).toReal) := fun δ₀ hδ₀ ↦ by
        obtain ⟨ε₁, hε₁, hfin₁⟩ : ∃ ε₁ > 0, cumVarEpsDelta DmMF xBar univ S δ ε₁ T < ⊤ := by
          simpa only [cumVarDelta_def, iInf_lt_iff, mem_Ioi, exists_prop] using hδ_Dm
        obtain ⟨ε₀, hε₀, hfin₀⟩ : ∃ ε₀ > 0, cumVarEpsDelta mMF xBar univ S δ₀ ε₀ T < ⊤ := by
          simpa only [cumVarDelta_def, iInf_lt_iff, mem_Ioi, exists_prop] using
            (cumVarDelta_mono_params mMF xBar Subset.rfl hδ₀.2.le S T).trans_lt hδ_m
        refine le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_discrepancy_rhs (θ |b - a|)
          (S := S) (T := T) (a := a) (b := b) _ _ _ _ _ _
          (hDm_t hε₁ hfin₁ hb) (hDm_t hε₁ hfin₁ ha)
          (hm_t hε₀ hfin₀ ha) (hm_t hε₀ hfin₀ hak_mem)
          (hm_t hε₀ hfin₀ hbk_mem) (hm_t hε₀ hfin₀ hb)) ?_
        filter_upwards [Ioo_mem_nhdsGT (lt_min hε₀ hε₁)] with ε hε
        exact inner_bump_sub_le_eps m xBar hxBar hδ' hm_c1 hm_bv hDm_bv hST ha hb hab hδ ht hξ
          hθ_mono hθ_mod hθ_le v hv k hδ₀.1.le hε.1
          (HasBoundedVariationAlong.cumVarEpsDelta_lt_top hfin₀ le_rfl
            (hε.2.le.trans (min_le_left _ _)) ⟨hST_le, le_rfl⟩)
          (HasBoundedVariationAlong.cumVarEpsDelta_lt_top hfin₁ le_rfl
            (hε.2.le.trans (min_le_right _ _)) ⟨hST_le, le_rfl⟩)
      have hm_d : ∀ {x : ℝ} (hx : x ∈ Icc S T),
          Tendsto (fun δ₀ ↦ (cumVarDelta mMF xBar univ S δ₀ x).toReal)
            (𝓝[>] 0) (𝓝 (cumVar mMF xBar univ S x).toReal) := fun {x} hx ↦
        tendsto_toReal_cumVarDelta hδ.1 ((cumVarDelta_monotoneOn
          (V := EuclideanSpace ℝ (Fin r)) mMF xBar univ S δ hx.1 hST_le hx.2).trans_lt hδ_m)
      refine le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_discrepancy_rhs (θ |b - a|)
        (S := S) (T := T) (a := a) (b := b) _ _ _ _ _ _ tendsto_const_nhds tendsto_const_nhds
        (hm_d ha) (hm_d hak_mem) (hm_d hbk_mem) (hm_d hb)) ?_
      filter_upwards [Ioo_mem_nhdsGT hδ.1] with δ₀ hδ₀; exact h_d0 δ₀ hδ₀
    have h_lhs_tend :
        Tendsto (fun k : ℕ ↦ |pairVecMeasure μ (Gk k) - inner ℝ (m b ξ - m a ξ) v|) atTop
          (𝓝 |inner ℝ (evalVecMeasure μ (Subtype.val ⁻¹' Icc a b) - (m b ξ - m a ξ)) v|) := by
      have hp := (tendsto_pairVecMeasure_bump_indicator μ a b v).sub
        (tendsto_const_nhds (x := inner ℝ (m b ξ - m a ξ) v))
      rw [real_inner_comm (evalVecMeasure μ (Subtype.val ⁻¹' Icc a b)) v, ← inner_sub_left] at hp
      exact (continuous_abs.continuousAt.tendsto).comp hp
    have h_t2 : Tendsto (fun k : ℕ ↦
        if a = S then (0 : ℝ)
        else (cumVar mMF xBar univ S a).toReal -
          (cumVar mMF xBar univ S (max S (a - 1 / (k + 1 : ℝ)))).toReal) atTop
        (𝓝 (if a = S then 0
          else (cumVar mMF xBar univ S a).toReal -
            (⨆ a' ∈ Ico S a, cumVar mMF xBar univ S a').toReal)) := by
      by_cases haS : a = S
      · simp [haS]
      · simp only [ite_eq_right haS]; have hSa : S < a := lt_of_le_of_ne ha.1 (Ne.symm haS)
        have h_sup_ne : (⨆ a' ∈ Ico S a, cumVar mMF xBar univ S a') ≠ ⊤ :=
          (lt_of_le_of_lt (iSup₂_le fun a' ha' ↦ cumVar_monotoneOn (V := EuclideanSpace ℝ (Fin r))
            mMF xBar univ S ha'.1 ha.1 ha'.2.le) (hm_bv.cumVar_lt_top ha)).ne
        have hak_t : Tendsto (fun k : ℕ ↦ max S (a - 1 / (k + 1 : ℝ))) atTop (𝓝[<] a) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, Eventually.of_forall fun k ↦ max_lt hSa (sub_lt_self a (by positivity))⟩
          have hm := (tendsto_const_nhds (x := S)).max ((tendsto_const_nhds (x := a)).sub
            (tendsto_one_div_add_atTop_nhds_zero_nat :
              Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0)))
          simpa only [sub_zero, max_eq_right hSa.le] using hm
        exact tendsto_const_nhds.sub (((ENNReal.tendsto_toReal h_sup_ne).comp
          (tendsto_cumVar_nhdsLT mMF xBar univ hSa)).comp hak_t)
    have h_t3 : Tendsto (fun k : ℕ ↦
        if b = T then (0 : ℝ)
        else (cumVar mMF xBar univ S (min T (b + 1 / (k + 1 : ℝ)))).toReal -
          (cumVar mMF xBar univ S b).toReal) atTop
        (𝓝 (if b = T then 0
          else (⨅ b' ∈ Ioc b T, cumVar mMF xBar univ S b').toReal -
            (cumVar mMF xBar univ S b).toReal)) := by
      by_cases hbT : b = T
      · simp [hbT]
      · simp only [ite_eq_right hbT]; have hbT_lt : b < T := lt_of_le_of_ne hb.2 hbT
        have h_inf_ne : (⨅ b' ∈ Ioc b T, cumVar mMF xBar univ S b') ≠ ⊤ :=
          (lt_of_le_of_lt (iInf₂_le T ⟨hbT_lt, le_rfl⟩)
            ((hasBoundedVariationAlong_iff mMF xBar univ S T).mp hm_bv)).ne
        have hbk_t : Tendsto (fun k : ℕ ↦ min T (b + 1 / (k + 1 : ℝ))) atTop (𝓝[>] b) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, Eventually.of_forall fun k ↦
            lt_min hbT_lt (lt_add_of_pos_right b (by positivity))⟩
          have hm := (tendsto_const_nhds (x := T)).min ((tendsto_const_nhds (x := b)).add
            (tendsto_one_div_add_atTop_nhds_zero_nat :
              Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0)))
          simpa only [add_zero, min_eq_right hbT_lt.le] using hm
        exact (((ENNReal.tendsto_toReal h_inf_ne).comp
          (tendsto_cumVar_nhdsGT mMF xBar univ hb.1 hbT_lt)).comp hbk_t).sub tendsto_const_nhds
    exact le_of_tendsto_of_tendsto h_lhs_tend ((tendsto_const_nhds.add h_t2).add h_t3)
      (Eventually.of_forall h_k_bound)
  let w := evalVecMeasure μ (Subtype.val ⁻¹' Icc a b) - (m b ξ - m a ξ)
  by_cases hw : w = 0
  · have hw_eq : evalVecMeasure μ (Subtype.val ⁻¹' Icc a b) - (m b ξ - m a ξ) = w := rfl
    rw [hw_eq, hw, norm_zero]
    simpa using h_inner_bound 0 (by simp)
  · have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    have h1 := h_inner_bound ((‖w‖)⁻¹ • w) (by simp [norm_smul, inv_mul_cancel₀ hwn])
    have h_eq : inner ℝ w ((‖w‖)⁻¹ • w) = ‖w‖ := by
      simp only [inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hwn]
    rwa [h_eq, abs_of_nonneg (norm_nonneg w)] at h1

/-- Canonical monotone modulus of continuity of `x̄` on `[S, T]`, defined for `S ≤ T` and `r ≥ 0`
as `sup { dist (x̄ u) (x̄ v) | u, v ∈ [S, T], |u - v| ≤ r }` and `0` otherwise. -/
def canonicalModulus {X : Type*} [PseudoMetricSpace X] (xBar : ℝ → X) (S T r : ℝ) : ℝ :=
  if S ≤ T ∧ 0 ≤ r then
    sSup {d : ℝ | ∃ u ∈ Icc S T, ∃ v ∈ Icc S T, |u - v| ≤ r ∧ d = dist (xBar u) (xBar v)}
  else 0

private lemma bddAbove_canonicalModulus_set {X : Type*} [PseudoMetricSpace X] {S T : ℝ}
    {xBar : ℝ → X} (hxBar : ContinuousOn xBar (Icc S T)) (r : ℝ) :
    BddAbove {d : ℝ | ∃ u ∈ Icc S T, ∃ v ∈ Icc S T, |u - v| ≤ r ∧ d = dist (xBar u) (xBar v)} := by
  by_cases hne : (Icc S T).Nonempty
  · obtain ⟨t₀, ht₀⟩ := hne
    obtain ⟨R, hR⟩ :=
      (isCompact_Icc.image_of_continuousOn hxBar).isBounded.subset_closedBall (xBar t₀)
    refine ⟨2 * R, ?_⟩; rintro d ⟨u, hu, v, hv, _, rfl⟩
    calc dist (xBar u) (xBar v)
        ≤ dist (xBar u) (xBar t₀) + dist (xBar v) (xBar t₀) := dist_triangle_right _ _ _
      _ ≤ R + R := add_le_add (Metric.mem_closedBall.mp (hR (mem_image_of_mem xBar hu)))
          (Metric.mem_closedBall.mp (hR (mem_image_of_mem xBar hv)))
      _ = 2 * R := by ring
  · refine ⟨0, ?_⟩; rintro d ⟨u, hu, _⟩; exact (hne ⟨u, hu⟩).elim

/-- `canonicalModulus xBar S T 0 = 0` for any continuous curve `xBar` on `[S, T]`. -/
@[simp]
theorem canonicalModulus_zero {X : Type*} [PseudoMetricSpace X] (xBar : ℝ → X) (S T : ℝ) :
    canonicalModulus xBar S T 0 = 0 := by
  rw [canonicalModulus]
  split_ifs with h
  · refine le_antisymm (csSup_le ⟨0, S, left_mem_Icc.mpr h.1, S, left_mem_Icc.mpr h.1,
        by simp, by simp⟩ ?_)
      (le_csSup ⟨0, by
        rintro d ⟨u, _, v, _, huv, rfl⟩
        rw [sub_eq_zero.mp (abs_nonpos_iff.mp huv), dist_self]⟩
        ⟨S, left_mem_Icc.mpr h.1, S, left_mem_Icc.mpr h.1, by simp, by simp⟩)
    rintro d ⟨u, _, v, _, huv, rfl⟩
    rw [sub_eq_zero.mp (abs_nonpos_iff.mp huv), dist_self]
  · rfl

/-- `canonicalModulus xBar S T` is nondecreasing on `[0, ∞)` when `xBar` is continuous on `[S, T]`.
-/
theorem monotoneOn_canonicalModulus {X : Type*} [PseudoMetricSpace X] {S T : ℝ}
    {xBar : ℝ → X} (hxBar : ContinuousOn xBar (Icc S T)) :
    MonotoneOn (canonicalModulus xBar S T) (Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ h12
  rw [mem_Ici] at hr₁ hr₂
  by_cases hST : S ≤ T
  · simp only [canonicalModulus, hST, hr₁, hr₂, and_self, ↓reduceIte]
    exact csSup_le_csSup (bddAbove_canonicalModulus_set hxBar r₂)
      ⟨0, S, left_mem_Icc.mpr hST, S, left_mem_Icc.mpr hST, by simpa using hr₁, by simp⟩
      fun _ ⟨u, hu, v, hv, huv, hd⟩ ↦ ⟨u, hu, v, hv, huv.trans h12, hd⟩
  · simp [canonicalModulus, hST]

/-- `canonicalModulus xBar S T` bounds the oscillation of `xBar` on `[S, T]`. -/
theorem dist_le_canonicalModulus {X : Type*} [PseudoMetricSpace X] {S T : ℝ}
    {xBar : ℝ → X} (hxBar : ContinuousOn xBar (Icc S T))
    {u v : ℝ} (hu : u ∈ Icc S T) (hv : v ∈ Icc S T) :
    dist (xBar u) (xBar v) ≤ canonicalModulus xBar S T |u - v| := by
  have hST : S ≤ T := hu.1.trans hu.2
  simp only [canonicalModulus, hST, abs_nonneg, and_self, ↓reduceIte]
  exact le_csSup (bddAbove_canonicalModulus_set hxBar |u - v|) ⟨u, hu, v, hv, le_rfl, rfl⟩

/-- `canonicalModulus xBar S T` is nonnegative on `[0, ∞)`. -/
theorem canonicalModulus_nonneg {X : Type*} [PseudoMetricSpace X] {S T r : ℝ}
    {xBar : ℝ → X} (hxBar : ContinuousOn xBar (Icc S T)) (hr : 0 ≤ r) :
    0 ≤ canonicalModulus xBar S T r := by
  simpa only [canonicalModulus_zero] using
    monotoneOn_canonicalModulus hxBar (le_rfl : (0 : ℝ) ∈ Ici 0) hr hr

/-- For a continuous curve `xBar` on `[S, T]`, `canonicalModulus xBar S T r → 0` as `r ↓ 0`. -/
theorem tendsto_canonicalModulus_nhdsGT_zero {X : Type*} [PseudoMetricSpace X] {S T : ℝ}
    {xBar : ℝ → X} (hxBar : ContinuousOn xBar (Icc S T)) :
    Tendsto (canonicalModulus xBar S T) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hxBar) (ε / 2) (half_pos hε)
  refine ⟨δ, hδ_pos, fun r hr_pos hr_lt ↦ ?_⟩
  rw [mem_Ioi] at hr_pos
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (canonicalModulus_nonneg hxBar hr_pos.le)]
  rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos] at hr_lt
  by_cases hST : S ≤ T
  · simp only [canonicalModulus, hST, hr_pos.le, and_self, ↓reduceIte]
    refine lt_of_le_of_lt (csSup_le ⟨0, S, left_mem_Icc.mpr hST, S, left_mem_Icc.mpr hST,
      by simpa using hr_pos.le, by simp⟩ ?_) (half_lt_self hε)
    rintro d ⟨u, hu, v, hv, huv, rfl⟩
    exact (hδ u hu v hv (by rw [Real.dist_eq]; exact huv.trans_lt hr_lt)).le
  · simp [canonicalModulus, hST, hε]

omit [NormedSpace ℝ E] in
private lemma exists_modulus_of_continuousOn {S T : ℝ} (_hST : S ≤ T)
    {xBar : ℝ → E} (hxBar : ContinuousOn xBar (Icc S T)) :
    ∃ θ : ℝ → ℝ, θ 0 = 0 ∧ MonotoneOn θ (Ici 0) ∧
      ∀ u ∈ Icc S T, ∀ v ∈ Icc S T, dist (xBar u) (xBar v) ≤ θ |u - v| :=
  ⟨canonicalModulus xBar S T, canonicalModulus_zero xBar S T,
    monotoneOn_canonicalModulus hxBar, fun _ hu _ hv ↦ dist_le_canonicalModulus hxBar hu hv⟩

/-- Point-mass bound on `partialVarMeasure {t₀}`: the Euclidean norm of the partial variation
measure at any point `t₀ ∈ [S, T]` is bounded by the sum of the left jump (zero if `t₀ = S`)
and right jump (zero if `t₀ = T`) of the cumulative variation. -/
theorem norm_partialVarMeasure_singleton_le {S T δ' : ℝ}
    (m : ℝ → E → EuclideanSpace ℝ (Fin r)) (xBar : ℝ → E)
    (hxBar : ContinuousOn xBar (Icc S T)) (hδ' : 0 < δ')
    (hm_c1 : ∀ t ∈ Icc S T, ContDiffOn ℝ 1 (m t) (Metric.ball (xBar t) δ'))
    (hm_bv : HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {m t x}) xBar univ S T)
    (hDm_bv : HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {fderiv ℝ (m t) x}) xBar univ S T)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc S T) :
    ‖evalVecMeasure (partialVarMeasure m xBar S T) {⟨t₀, ht₀⟩}‖ ≤
      (if t₀ = S then 0 else
        (cumVar (fun t x (_ : Unit) ↦ {m t x}) xBar univ S t₀).toReal -
          (⨆ a' ∈ Ico S t₀, cumVar (fun t x (_ : Unit) ↦ {m t x}) xBar univ S a').toReal) +
      (if t₀ = T then 0 else
        (⨅ b' ∈ Ioc t₀ T, cumVar (fun t x (_ : Unit) ↦ {m t x}) xBar univ S b').toReal -
          (cumVar (fun t x (_ : Unit) ↦ {m t x}) xBar univ S t₀).toReal) := by
  obtain ⟨δ₁, hδ₁, hfin₁⟩ := hm_bv.exists_delta_lt_top
  obtain ⟨δ₂, hδ₂, hfin₂⟩ := hDm_bv.exists_delta_lt_top
  let δ := min (min δ₁ δ₂) (δ' / 2)
  have hδ : δ ∈ Ioo 0 δ' :=
    ⟨lt_min (lt_min hδ₁ hδ₂) (by linarith), (min_le_right _ _).trans_lt (by linarith)⟩
  have hδ_m := HasBoundedVariationAlong.cumVarDelta_lt_top (δ := δ) hfin₁
    ((min_le_left (min δ₁ δ₂) (δ' / 2)).trans (min_le_left δ₁ δ₂)) ⟨ht₀.1.trans ht₀.2, le_rfl⟩
  have hδ_Dm := HasBoundedVariationAlong.cumVarDelta_lt_top (δ := δ) hfin₂
    ((min_le_left (min δ₁ δ₂) (δ' / 2)).trans (min_le_right δ₁ δ₂)) ⟨ht₀.1.trans ht₀.2, le_rfl⟩
  obtain ⟨θ, hθ0, hθ_mono, hθ_mod⟩ := exists_modulus_of_continuousOn (ht₀.1.trans ht₀.2) hxBar
  have hIcc : (Subtype.val ⁻¹' Icc t₀ t₀ : Set (Icc S T)) = {⟨t₀, ht₀⟩} := by
    ext x; simp only [mem_preimage, mem_Icc, mem_singleton_iff, Subtype.ext_iff]
    exact ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ ⟨h.ge, h.le⟩⟩
  simpa only [hIcc, sub_self, sub_zero, abs_zero, hθ0, zero_mul, zero_add] using
    norm_partialVarMeasure_Icc_sub_le m xBar hxBar hδ' hm_c1 hm_bv hDm_bv ht₀ ht₀ le_rfl hδ
      hδ_m hδ_Dm ⟨le_rfl, le_rfl⟩ rfl hθ_mono hθ_mod (by simp [hθ0, hδ.1.le])

/-- If the cumulative variation is right-continuous at `S` (tends to `0` from the right), then
`partialVarMeasure` has no atom at the left endpoint `S`. -/
theorem partialVarMeasure_singleton_eq_zero_of_tendsto_nhdsGT_left {S T δ' : ℝ}
    (m : ℝ → E → EuclideanSpace ℝ (Fin r)) (xBar : ℝ → E)
    (hxBar : ContinuousOn xBar (Icc S T)) (hδ' : 0 < δ')
    (hm_c1 : ∀ t ∈ Icc S T, ContDiffOn ℝ 1 (m t) (Metric.ball (xBar t) δ'))
    (hm_bv : HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {m t x}) xBar univ S T)
    (hDm_bv : HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {fderiv ℝ (m t) x}) xBar univ S T)
    (hST : S ≤ T) (hcont : Tendsto (fun s ↦ cumVar (fun t x (_ : Unit) ↦ {m t x}) xBar univ S s)
      (𝓝[>] S) (𝓝 0)) :
    evalVecMeasure (partialVarMeasure m xBar S T) {⟨S, left_mem_Icc.mpr hST⟩} = 0 := by
  have hbd := norm_partialVarMeasure_singleton_le m xBar hxBar hδ' hm_c1 hm_bv hDm_bv
    (left_mem_Icc.mpr hST)
  simp only [↓reduceIte, zero_add] at hbd
  rcases hST.eq_or_lt with rfl | hlt
  · simpa using hbd
  · have hu := tendsto_nhds_unique
      (tendsto_cumVar_nhdsGT (fun t x (_ : Unit) ↦ {m t x}) xBar univ le_rfl hlt) hcont
    rw [ite_eq_right hlt.ne, hu, ENNReal.toReal_zero, cumVar_self,
      ENNReal.toReal_zero, sub_self] at hbd
    exact norm_eq_zero.mp (le_antisymm hbd (norm_nonneg _))

/-- If the cumulative variation is left-continuous at `T`, then `partialVarMeasure` has no atom
at the right endpoint `T`. -/
theorem partialVarMeasure_singleton_eq_zero_of_tendsto_nhdsLT_right {S T δ' : ℝ}
    (m : ℝ → E → EuclideanSpace ℝ (Fin r)) (xBar : ℝ → E)
    (hxBar : ContinuousOn xBar (Icc S T)) (hδ' : 0 < δ')
    (hm_c1 : ∀ t ∈ Icc S T, ContDiffOn ℝ 1 (m t) (Metric.ball (xBar t) δ'))
    (hm_bv : HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {m t x}) xBar univ S T)
    (hDm_bv : HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {fderiv ℝ (m t) x}) xBar univ S T)
    (hST : S ≤ T) (hcont : Tendsto (fun s ↦ cumVar (fun t x (_ : Unit) ↦ {m t x}) xBar univ S s)
      (𝓝[<] T) (𝓝 (cumVar (fun t x (_ : Unit) ↦ {m t x}) xBar univ S T))) :
    evalVecMeasure (partialVarMeasure m xBar S T) {⟨T, right_mem_Icc.mpr hST⟩} = 0 := by
  have hbd := norm_partialVarMeasure_singleton_le m xBar hxBar hδ' hm_c1 hm_bv hDm_bv
    (right_mem_Icc.mpr hST)
  simp only [↓reduceIte, add_zero] at hbd
  rcases hST.eq_or_lt with rfl | hlt
  · simpa using hbd
  · have hu := tendsto_nhds_unique
      (tendsto_cumVar_nhdsLT (fun t x (_ : Unit) ↦ {m t x}) xBar univ hlt) hcont
    rw [ite_eq_right hlt.ne', hu, sub_self] at hbd
    exact norm_eq_zero.mp (le_antisymm hbd (norm_nonneg _))

end SubintervalDiscrepancy

/-! ### 2. Non-degenerate non-vacuity witness on `[0, 1]` -/

section Witness

private def linearTestMap (t x : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  (t * x) • EuclideanSpace.single 0 (1 : ℝ)

private lemma linearTestMap_bv_m :
    HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {linearTestMap t x}) id univ 0 1 := by
  rw [hasBoundedVariationAlong_iff]
  refine lt_of_le_of_lt ((cumVar_le_cumVarDelta _ _ _ 0 (δ := 1) one_pos 1).trans
    (cumVarDelta_le_cumVarEpsDelta _ _ _ 0 1 one_pos 1)) ?_
  rw [cumVarEpsDelta_eq_iSup_of_lt _ _ _ zero_lt_one]
  refine lt_of_le_of_lt (iSup₂_le fun P _ ↦ ?_) (ENNReal.ofReal_lt_top (r := 2))
  rw [partVarSum_def]
  have hterm : ∀ i : Fin P.n, (⨆ x ∈ trajectoryTube id (P.pts i.castSucc) (P.pts i.succ) 1,
      ⨆ _ ∈ (univ : Set Unit), Metric.hausdorffEDist {linearTestMap (P.pts i.succ) x}
        {linearTestMap (P.pts i.castSucc) x}) ≤
      ENNReal.ofReal (2 * (P.pts i.succ - P.pts i.castSucc)) := fun i ↦ iSup₂_le fun x hx ↦
    iSup₂_le fun _ _ ↦ by
      rw [Metric.hausdorffEDist_singleton, edist_dist, dist_eq_norm, linearTestMap, linearTestMap,
        ← sub_smul, ← sub_mul, norm_smul, Real.norm_eq_abs, abs_mul,
        show ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 by simp, mul_one,
        abs_of_pos (P.step_pos i)]
      obtain ⟨s, hs, hxs⟩ := mem_trajectoryTube.mp hx
      rw [Metric.mem_closedBall, id_eq, Real.dist_eq] at hxs
      have hx_le : |x| ≤ 2 := by
        have htri : |x| ≤ |x - s| + |s| := by simpa [sub_add_cancel] using abs_add_le (x - s) s
        rw [abs_of_nonneg ((P.pts_mem_Icc i.castSucc).1.trans hs.1)] at htri
        linarith [hs.2.trans (P.pts_mem_Icc i.succ).2]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [(P.step_pos i).le])
  refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by linarith [(P.step_pos i).le], ← Finset.mul_sum,
    sum_step_eq_sub P, sub_zero, mul_one]

private lemma linearTestMap_bv_Dm :
    HasBoundedVariationAlong
      (fun t x (_ : Unit) ↦ {fderiv ℝ (linearTestMap t) x}) id univ 0 1 := by
  rw [hasBoundedVariationAlong_iff]
  refine lt_of_le_of_lt ((cumVar_le_cumVarDelta _ _ _ 0 (δ := 1) one_pos 1).trans
    (cumVarDelta_le_cumVarEpsDelta _ _ _ 0 1 one_pos 1)) ?_
  rw [cumVarEpsDelta_eq_iSup_of_lt _ _ _ zero_lt_one]
  refine lt_of_le_of_lt (iSup₂_le fun P _ ↦ ?_) (ENNReal.ofReal_lt_top (r := 1))
  rw [partVarSum_def]
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have hfd : ∀ t x : ℝ, fderiv ℝ (linearTestMap t) x =
      (ContinuousLinearMap.id ℝ ℝ).smulRight (t • e₀) := fun t x ↦ by
    rw [show linearTestMap t = ⇑((ContinuousLinearMap.id ℝ ℝ).smulRight (t • e₀)) from by
      ext z k; simp [linearTestMap, e₀, mul_comm, smul_smul], ContinuousLinearMap.fderiv]
  have hterm : ∀ i : Fin P.n, (⨆ x ∈ trajectoryTube id (P.pts i.castSucc) (P.pts i.succ) 1,
      ⨆ _ ∈ (univ : Set Unit), Metric.hausdorffEDist {fderiv ℝ (linearTestMap (P.pts i.succ)) x}
        {fderiv ℝ (linearTestMap (P.pts i.castSucc)) x}) ≤
      ENNReal.ofReal (P.pts i.succ - P.pts i.castSucc) := fun i ↦ iSup₂_le fun x _ ↦
    iSup₂_le fun _ _ ↦ by
      rw [Metric.hausdorffEDist_singleton, edist_dist, dist_eq_norm, hfd, hfd, show
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (P.pts i.succ • e₀) -
          (ContinuousLinearMap.id ℝ ℝ).smulRight (P.pts i.castSucc • e₀)) =
        (ContinuousLinearMap.id ℝ ℝ).smulRight
          ((P.pts i.succ - P.pts i.castSucc) • e₀) from by ext z; simp [sub_smul]]
      refine ENNReal.ofReal_le_ofReal
        (ContinuousLinearMap.opNorm_le_bound _ (P.step_pos i).le fun z ↦ ?_)
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, norm_smul,
        Real.norm_eq_abs, show ‖e₀‖ = 1 by simp [e₀], mul_one, abs_of_pos (P.step_pos i)]
      rw [mul_comm]
  refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (P.step_pos i).le, sum_step_eq_sub P, sub_zero]

/-- Non-degenerate witness on `[0, 1]` for `m(t, x) = (t * x) • e₀` along `x̄(t) = t`:
smoothness and both bounded-variation hypotheses hold simultaneously and `partialVarMeasure` is
non-zero with total mass `(1 / 2) • e₀`. -/
theorem partialVarMeasure_linearTestMap_nondegenerate :
    let m : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun t x ↦ (t * x) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    ContinuousOn id (Icc (0 : ℝ) 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ContDiffOn ℝ 1 (m t) (Metric.ball (id t) 1)) ∧
    HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {m t x}) id univ 0 1 ∧
    HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {fderiv ℝ (m t) x}) id univ 0 1 ∧
    evalVecMeasure (partialVarMeasure m id 0 1) Set.univ ≠ 0 := by
  change ContinuousOn id (Icc (0 : ℝ) 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ContDiffOn ℝ 1 (linearTestMap t) (Metric.ball (id t) 1)) ∧
    HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {linearTestMap t x}) id univ 0 1 ∧
    HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {fderiv ℝ (linearTestMap t) x}) id univ 0 1 ∧
    evalVecMeasure (partialVarMeasure linearTestMap id 0 1) Set.univ ≠ 0
  have hxBar : ContinuousOn id (Icc (0 : ℝ) 1) := continuous_id.continuousOn
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have hm_c1 : ∀ t ∈ Icc (0 : ℝ) 1,
      ContDiffOn ℝ 1 (linearTestMap t) (Metric.ball (id t) 1) := fun t _ ↦ by
    rw [show linearTestMap t = ⇑((ContinuousLinearMap.id ℝ ℝ).smulRight (t • e₀)) from by
      ext x k; simp [linearTestMap, e₀, mul_comm, smul_smul]]
    exact ((ContinuousLinearMap.id ℝ ℝ).smulRight (t • e₀)).contDiff.contDiffOn
  refine ⟨hxBar, hm_c1, linearTestMap_bv_m, linearTestMap_bv_Dm, fun hzero ↦ ?_⟩
  let g : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 1)) := ContinuousMap.const _ e₀
  let P : ℕ → IntervalPartition 0 1 :=
    fun j ↦ IntervalPartition.uniform zero_lt_one (j + 1) (Nat.succ_pos j)
  have h_weak := tendsto_pairVecMeasure_partialVarMeasure linearTestMap id hxBar one_pos hm_c1
    linearTestMap_bv_m linearTestMap_bv_Dm P (tendsto_mesh_uniform zero_lt_one)
    (fun _ ↦ 0) (fun _ ↦ le_rfl) tendsto_const_nhds (fun j i ↦ (P j).pts i.castSucc)
    (fun j i ↦ mem_trajectoryTube.mpr
      ⟨(P j).pts i.castSucc, ⟨le_rfl, ((P j).step_lt i).le⟩, by simp⟩) g
  have hpair0 : pairVecMeasure (partialVarMeasure linearTestMap id 0 1) g = 0 := by
    rw [← integralVecMeasure_continuous, show (⇑g : Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 1)) =
        (Set.univ : Set (Icc (0 : ℝ) 1)).indicator fun _ ↦ e₀ from by ext s; simp [g],
      integralVecMeasure_indicator_const _ MeasurableSet.univ e₀, hzero, inner_zero_right]
  rw [hpair0] at h_weak
  have h_low : ∀ j : ℕ, 1 / 2 - (P j).mesh / 2 ≤
      pairVecMeasure
        (discretePartialMeasure linearTestMap (P j) (fun i ↦ (P j).pts i.castSucc)) g :=
    fun j ↦ by
      rw [pairVecMeasure_discretePartialMeasure]
      have hterm : ∀ i : Fin (P j).n, ((P j).pts i.succ ^ 2 - (P j).pts i.castSucc ^ 2) / 2 -
          ((P j).mesh * ((P j).pts i.succ - (P j).pts i.castSucc)) / 2 ≤
          inner ℝ (linearTestMap ((P j).pts i.succ) ((P j).pts i.castSucc) -
            linearTestMap ((P j).pts i.castSucc) ((P j).pts i.castSucc))
            (g ⟨(P j).pts i.castSucc, (P j).pts_mem_Icc i.castSucc⟩) := fun i ↦ by
        rw [linearTestMap, linearTestMap, ← sub_smul, ← sub_mul]
        change _ ≤
          inner ℝ ((((P j).pts i.succ - (P j).pts i.castSucc) * (P j).pts i.castSucc) • e₀) e₀
        rw [inner_smul_left, show inner ℝ e₀ e₀ = (1 : ℝ) by simp [e₀], mul_one, conj_trivial]
        have hsq : ((P j).pts i.succ - (P j).pts i.castSucc) ^ 2 ≤
            (P j).mesh * ((P j).pts i.succ - (P j).pts i.castSucc) := by
          nlinarith [((P j).step_pos i).le, (P j).step_le_mesh i]
        linarith [show ((P j).pts i.succ - (P j).pts i.castSucc) * (P j).pts i.castSucc =
          ((P j).pts i.succ ^ 2 - (P j).pts i.castSucc ^ 2) / 2 -
            ((P j).pts i.succ - (P j).pts i.castSucc) ^ 2 / 2 by ring]
      refine le_trans ?_ (Finset.sum_le_sum fun i _ ↦ hterm i)
      simp_rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum,
        (sum_pts_sub (P j) (fun x ↦ x ^ 2)).trans (by norm_num : (1 : ℝ) ^ 2 - 0 ^ 2 = 1),
        show (∑ i : Fin (P j).n, ((P j).pts i.succ - (P j).pts i.castSucc)) = 1 by
          simpa using sum_step_eq_sub (P j)]
      linarith
  have h_half : Tendsto (fun j : ℕ ↦ 1 / 2 - (P j).mesh / 2) atTop (𝓝 (1 / 2)) := by
    simpa only [zero_div, sub_zero] using
      (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub ((tendsto_mesh_uniform zero_lt_one).div_const 2)
  have hle0 := le_of_tendsto_of_tendsto h_half h_weak (Eventually.of_forall h_low)
  norm_num at hle0

end Witness

/-! ### 3. Counterexample to Proposition 4.3 for a non-monotone modulus of continuity -/

section NonMonotoneModulusCounterexample

/-- Piecewise-linear tent trajectory `x̄(t) = 1 - |t - 1|` on `[0, 2]`, vanishing at both endpoints
`0` and `2` and reaching `1` at `t = 1`. -/
def tentTraj (t : ℝ) : ℝ := 1 - |t - 1|

/-- Non-monotone modulus of continuity `θ(r) = max 0 (min r (2 - r))`, satisfying Section 1's
definition (`θ(r) ≥ 0` and `lim_{r ↓ 0} θ(r) = 0`) and `|tentTraj u - tentTraj v| ≤ θ |u - v|`
for all `u, v ∈ [0, 2]`, while vanishing at `r = 2`. -/
def nonMonotoneModulus (r : ℝ) : ℝ := max 0 (min r (2 - r))

private lemma dist_tentTraj_le_nonMonotoneModulus {u v : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 2) (hv : v ∈ Icc (0 : ℝ) 2) :
    dist (tentTraj u) (tentTraj v) ≤ nonMonotoneModulus |u - v| := by
  rw [Real.dist_eq, tentTraj, tentTraj, nonMonotoneModulus]
  refine le_trans ?_ (le_max_right 0 _)
  refine le_min ?_ ?_
  · rw [show 1 - |u - 1| - (1 - |v - 1|) = |v - 1| - |u - 1| by ring]
    exact (abs_abs_sub_abs_le_abs_sub (v - 1) (u - 1)).trans_eq
      (by rw [show v - 1 - (u - 1) = v - u by ring, abs_sub_comm])
  · have hu_abs : |u - 1| = if u ≤ 1 then 1 - u else u - 1 := by
      split_ifs with h
      · exact (abs_of_nonpos (by linarith)).trans (by ring)
      · exact abs_of_nonneg (by linarith)
    have hv_abs : |v - 1| = if v ≤ 1 then 1 - v else v - 1 := by
      split_ifs with h
      · exact (abs_of_nonpos (by linarith)).trans (by ring)
      · exact abs_of_nonneg (by linarith)
    have huv_abs : |u - v| = if u ≤ v then v - u else u - v := by
      split_ifs with h
      · exact (abs_of_nonpos (by linarith)).trans (by ring)
      · exact abs_of_nonneg (by linarith)
    rw [hu_abs, hv_abs, huv_abs]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]

private lemma tentTraj_cumVarDelta_m_lt_top :
    cumVarDelta (fun t x (_ : Unit) ↦ {linearTestMap t x}) tentTraj univ 0 1 2 < ⊤ := by
  refine lt_of_le_of_lt (cumVarDelta_le_cumVarEpsDelta _ _ _ 0 1 one_pos 2) ?_
  rw [cumVarEpsDelta_eq_iSup_of_lt _ _ _ (by norm_num : (0 : ℝ) < 2)]
  refine lt_of_le_of_lt (iSup₂_le fun P _ ↦ ?_) (ENNReal.ofReal_lt_top (r := 4))
  rw [partVarSum_def]
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have hterm : ∀ i : Fin P.n, (⨆ x ∈ trajectoryTube tentTraj (P.pts i.castSucc) (P.pts i.succ) 1,
      ⨆ _ ∈ (univ : Set Unit), Metric.hausdorffEDist {linearTestMap (P.pts i.succ) x}
        {linearTestMap (P.pts i.castSucc) x}) ≤
      ENNReal.ofReal (2 * (P.pts i.succ - P.pts i.castSucc)) := fun i ↦ iSup₂_le fun x hx ↦
    iSup₂_le fun _ _ ↦ by
      obtain ⟨τ, hτ, hdist⟩ := mem_trajectoryTube.mp hx
      have hτI : τ ∈ Icc (0 : ℝ) 2 :=
        ⟨(P.pts_mem_Icc i.castSucc).1.trans hτ.1, hτ.2.trans (P.pts_mem_Icc i.succ).2⟩
      have htent : tentTraj τ ∈ Icc (0 : ℝ) 1 := by
        rw [tentTraj, mem_Icc]
        rcases le_total τ 1 with h1 | h1
        · rw [abs_of_nonpos (by linarith)]; constructor <;> linarith [hτI.1, hτI.2]
        · rw [abs_of_nonneg (by linarith)]; constructor <;> linarith [hτI.1, hτI.2]
      have hx_abs : |x| ≤ 2 := by
        have h1 : |x - tentTraj τ| ≤ 1 := by
          simpa [Real.dist_eq] using Metric.mem_closedBall.mp hdist
        rw [abs_le] at h1 ⊢; constructor <;> linarith [htent.1, htent.2]
      rw [Metric.hausdorffEDist_singleton, edist_dist, dist_eq_norm, linearTestMap, linearTestMap,
        ← sub_smul, norm_smul, Real.norm_eq_abs, show ‖e₀‖ = 1 by simp [e₀], mul_one, ← sub_mul,
        abs_mul, abs_of_pos (P.step_pos i)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [P.step_pos i])
  refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by linarith [(P.step_pos i).le], ← Finset.mul_sum,
    sum_step_eq_sub P]
  norm_num

private lemma tentTraj_cumVarDelta_Dm_lt_top :
    cumVarDelta (fun t x (_ : Unit) ↦ {fderiv ℝ (linearTestMap t) x}) tentTraj univ 0 1 2 < ⊤ := by
  refine lt_of_le_of_lt (cumVarDelta_le_cumVarEpsDelta _ _ _ 0 1 one_pos 2) ?_
  rw [cumVarEpsDelta_eq_iSup_of_lt _ _ _ (by norm_num : (0 : ℝ) < 2)]
  refine lt_of_le_of_lt (iSup₂_le fun P _ ↦ ?_) (ENNReal.ofReal_lt_top (r := 2))
  rw [partVarSum_def]
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have hfd : ∀ t x : ℝ, fderiv ℝ (linearTestMap t) x =
      (ContinuousLinearMap.id ℝ ℝ).smulRight (t • e₀) := fun t x ↦ by
    rw [show linearTestMap t = ⇑((ContinuousLinearMap.id ℝ ℝ).smulRight (t • e₀)) from by
      ext z k; simp [linearTestMap, e₀, mul_comm, smul_smul], ContinuousLinearMap.fderiv]
  have hterm : ∀ i : Fin P.n, (⨆ x ∈ trajectoryTube tentTraj (P.pts i.castSucc) (P.pts i.succ) 1,
      ⨆ _ ∈ (univ : Set Unit), Metric.hausdorffEDist {fderiv ℝ (linearTestMap (P.pts i.succ)) x}
        {fderiv ℝ (linearTestMap (P.pts i.castSucc)) x}) ≤
      ENNReal.ofReal (P.pts i.succ - P.pts i.castSucc) := fun i ↦ iSup₂_le fun x _ ↦
    iSup₂_le fun _ _ ↦ by
      rw [Metric.hausdorffEDist_singleton, edist_dist, dist_eq_norm, hfd, hfd, show
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (P.pts i.succ • e₀) -
          (ContinuousLinearMap.id ℝ ℝ).smulRight (P.pts i.castSucc • e₀)) =
        (ContinuousLinearMap.id ℝ ℝ).smulRight
          ((P.pts i.succ - P.pts i.castSucc) • e₀) from by ext z; simp [sub_smul]]
      refine ENNReal.ofReal_le_ofReal
        (ContinuousLinearMap.opNorm_le_bound _ (P.step_pos i).le fun z ↦ ?_)
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, norm_smul,
        Real.norm_eq_abs, show ‖e₀‖ = 1 by simp [e₀], mul_one, abs_of_pos (P.step_pos i)]
      rw [mul_comm]
  refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (P.step_pos i).le, sum_step_eq_sub P]
  norm_num

/-- Counterexample showing that Proposition `\ref{4_3}` fails without `MonotoneOn θ (Ici 0)`:
on `[S, T] = [a, b] = [0, 2]` with `m(t, x) = (t * x) • e₀`, `x̄ = tentTraj`, `ξ = x̄(0) = 0`,
`δ' = 2`, `δ = 1`, and `θ = nonMonotoneModulus`, every literal hypothesis of Proposition `\ref{4_3}`
under Section 1's definition of modulus of continuity holds, the right-hand side of Proposition
`\ref{4_3}` equals `0`, and the left-hand side is strictly positive. -/
theorem counterexample_prop4_3_nonmonotone_modulus :
    let m : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun t x ↦ (t * x) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    ContinuousOn tentTraj (Icc 0 2) ∧
    (∀ t ∈ Icc (0 : ℝ) 2, ContDiffOn ℝ 1 (m t) (Metric.ball (tentTraj t) 2)) ∧
    HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {m t x}) tentTraj univ 0 2 ∧
    HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {fderiv ℝ (m t) x}) tentTraj univ 0 2 ∧
    cumVarDelta (fun t x (_ : Unit) ↦ {m t x}) tentTraj univ 0 1 2 < ⊤ ∧
    cumVarDelta (fun t x (_ : Unit) ↦ {fderiv ℝ (m t) x}) tentTraj univ 0 1 2 < ⊤ ∧
    (∀ r ≥ 0, 0 ≤ nonMonotoneModulus r) ∧
    Tendsto nonMonotoneModulus (𝓝[>] 0) (𝓝 0) ∧
    (∀ u ∈ Icc (0 : ℝ) 2, ∀ v ∈ Icc (0 : ℝ) 2,
      dist (tentTraj u) (tentTraj v) ≤ nonMonotoneModulus |u - v|) ∧
    nonMonotoneModulus |(2 : ℝ) - 0| ≤ 1 ∧
    nonMonotoneModulus |(2 : ℝ) - 0| *
        ((cumVarDelta (fun t x (_ : Unit) ↦ {fderiv ℝ (m t) x}) tentTraj univ 0 1 2).toReal -
          (cumVarDelta (fun t x (_ : Unit) ↦ {fderiv ℝ (m t) x}) tentTraj univ 0 1 0).toReal) +
      (if (0 : ℝ) = 0 then 0 else
        (cumVar (fun t x (_ : Unit) ↦ {m t x}) tentTraj univ 0 0).toReal -
          (⨆ a' ∈ Ico (0 : ℝ) 0,
            cumVar (fun t x (_ : Unit) ↦ {m t x}) tentTraj univ 0 a').toReal) +
      (if (2 : ℝ) = 2 then 0 else
        (⨅ b' ∈ Ioc (2 : ℝ) 2,
          cumVar (fun t x (_ : Unit) ↦ {m t x}) tentTraj univ 0 b').toReal -
          (cumVar (fun t x (_ : Unit) ↦ {m t x}) tentTraj univ 0 2).toReal) <
      ‖evalVecMeasure (partialVarMeasure m tentTraj 0 2) (Subtype.val ⁻¹' Icc 0 2) -
        (m 2 (tentTraj 0) - m 0 (tentTraj 0))‖ := by
  change ContinuousOn tentTraj (Icc 0 2) ∧
    (∀ t ∈ Icc (0 : ℝ) 2, ContDiffOn ℝ 1 (linearTestMap t) (Metric.ball (tentTraj t) 2)) ∧
    HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {linearTestMap t x}) tentTraj univ 0 2 ∧
    HasBoundedVariationAlong
      (fun t x (_ : Unit) ↦ {fderiv ℝ (linearTestMap t) x}) tentTraj univ 0 2 ∧
    cumVarDelta (fun t x (_ : Unit) ↦ {linearTestMap t x}) tentTraj univ 0 1 2 < ⊤ ∧
    cumVarDelta (fun t x (_ : Unit) ↦ {fderiv ℝ (linearTestMap t) x}) tentTraj univ 0 1 2 < ⊤ ∧
    (∀ r ≥ 0, 0 ≤ nonMonotoneModulus r) ∧
    Tendsto nonMonotoneModulus (𝓝[>] 0) (𝓝 0) ∧
    (∀ u ∈ Icc (0 : ℝ) 2, ∀ v ∈ Icc (0 : ℝ) 2,
      dist (tentTraj u) (tentTraj v) ≤ nonMonotoneModulus |u - v|) ∧
    nonMonotoneModulus |(2 : ℝ) - 0| ≤ 1 ∧
    nonMonotoneModulus |(2 : ℝ) - 0| *
        ((cumVarDelta (fun t x (_ : Unit) ↦ {fderiv ℝ (linearTestMap t) x})
            tentTraj univ 0 1 2).toReal -
          (cumVarDelta (fun t x (_ : Unit) ↦ {fderiv ℝ (linearTestMap t) x})
            tentTraj univ 0 1 0).toReal) +
      (if (0 : ℝ) = 0 then 0 else
        (cumVar (fun t x (_ : Unit) ↦ {linearTestMap t x}) tentTraj univ 0 0).toReal -
          (⨆ a' ∈ Ico (0 : ℝ) 0,
            cumVar (fun t x (_ : Unit) ↦ {linearTestMap t x}) tentTraj univ 0 a').toReal) +
      (if (2 : ℝ) = 2 then 0 else
        (⨅ b' ∈ Ioc (2 : ℝ) 2,
          cumVar (fun t x (_ : Unit) ↦ {linearTestMap t x}) tentTraj univ 0 b').toReal -
          (cumVar (fun t x (_ : Unit) ↦ {linearTestMap t x}) tentTraj univ 0 2).toReal) <
      ‖evalVecMeasure (partialVarMeasure linearTestMap tentTraj 0 2) (Subtype.val ⁻¹' Icc 0 2) -
        (linearTestMap 2 (tentTraj 0) - linearTestMap 0 (tentTraj 0))‖
  have hxBar : ContinuousOn tentTraj (Icc 0 2) := by
    unfold tentTraj; fun_prop
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have hm_c1 : ∀ t ∈ Icc (0 : ℝ) 2,
      ContDiffOn ℝ 1 (linearTestMap t) (Metric.ball (tentTraj t) 2) := fun t _ ↦ by
    rw [show linearTestMap t = ⇑((ContinuousLinearMap.id ℝ ℝ).smulRight (t • e₀)) from by
      ext x k; simp [linearTestMap, e₀, mul_comm, smul_smul]]
    exact ((ContinuousLinearMap.id ℝ ℝ).smulRight (t • e₀)).contDiff.contDiffOn
  have hm_bv : HasBoundedVariationAlong
      (fun t x (_ : Unit) ↦ {linearTestMap t x}) tentTraj univ 0 2 :=
    (hasBoundedVariationAlong_iff _ _ _ _ _).mpr
      ((cumVar_le_cumVarDelta _ _ _ 0 one_pos 2).trans_lt tentTraj_cumVarDelta_m_lt_top)
  have hDm_bv : HasBoundedVariationAlong
      (fun t x (_ : Unit) ↦ {fderiv ℝ (linearTestMap t) x}) tentTraj univ 0 2 :=
    (hasBoundedVariationAlong_iff _ _ _ _ _).mpr
      ((cumVar_le_cumVarDelta _ _ _ 0 one_pos 2).trans_lt tentTraj_cumVarDelta_Dm_lt_top)
  have hθ_tend : Tendsto nonMonotoneModulus (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous nonMonotoneModulus := by unfold nonMonotoneModulus; fun_prop
    have h0 : Tendsto nonMonotoneModulus (𝓝[>] 0) (𝓝 (nonMonotoneModulus 0)) :=
      (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    simpa [nonMonotoneModulus] using h0
  refine ⟨hxBar, hm_c1, hm_bv, hDm_bv, tentTraj_cumVarDelta_m_lt_top,
    tentTraj_cumVarDelta_Dm_lt_top, fun _ _ ↦ le_max_left 0 _, hθ_tend,
    fun _ hu _ hv ↦ dist_tentTraj_le_nonMonotoneModulus hu hv,
    by norm_num [nonMonotoneModulus], ?_⟩
  have h_rhs : nonMonotoneModulus |(2 : ℝ) - 0| = 0 := by norm_num [nonMonotoneModulus]
  have h_tent0 : tentTraj 0 = 0 := by norm_num [tentTraj]
  have h_pre : (Subtype.val ⁻¹' Icc (0 : ℝ) 2 : Set (Icc (0 : ℝ) 2)) = Set.univ := by
    ext s; exact ⟨fun _ ↦ mem_univ _, fun _ ↦ s.2⟩
  rw [h_rhs, zero_mul, ite_eq_left rfl, ite_eq_left rfl, add_zero, add_zero, h_tent0, h_pre]
  simp only [linearTestMap, mul_zero, zero_smul, sub_zero]
  rw [norm_pos_iff]
  intro hzero
  have h02 : (0 : ℝ) < 2 := by norm_num
  have h_half_mem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 2 := by norm_num
  have h_one_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 2 := by norm_num
  let Q : ℕ → IntervalPartition 0 2 := fun j ↦
    ((IntervalPartition.uniform h02 (j + 1) (Nat.succ_pos j)).insertPoint
      h_half_mem).insertPoint h_one_mem
  have hQm : ∀ j : ℕ, (Q j).mesh ≤ (IntervalPartition.uniform h02 (j + 1) (Nat.succ_pos j)).mesh :=
    fun j ↦ (IntervalPartition.mesh_insertPoint_le _ _).trans
      (IntervalPartition.mesh_insertPoint_le _ _)
  have hQ_tend : Tendsto (fun j ↦ (Q j).mesh) atTop (𝓝 0) :=
    squeeze_zero (fun j ↦ (Q j).mesh_nonneg) hQm (tendsto_mesh_uniform h02)
  let g : C(Icc (0 : ℝ) 2, EuclideanSpace ℝ (Fin 1)) := ContinuousMap.const _ e₀
  have h_weak := tendsto_pairVecMeasure_partialVarMeasure linearTestMap tentTraj hxBar
    (by norm_num : (0 : ℝ) < 2) hm_c1 hm_bv hDm_bv Q hQ_tend (fun _ ↦ 0) (fun _ ↦ le_rfl)
    tendsto_const_nhds (fun j i ↦ tentTraj ((Q j).pts i.castSucc))
    (fun j i ↦ mem_trajectoryTube.mpr
      ⟨(Q j).pts i.castSucc, ⟨le_rfl, ((Q j).step_lt i).le⟩, by simp⟩) g
  have hpair0 : pairVecMeasure (partialVarMeasure linearTestMap tentTraj 0 2) g = 0 := by
    rw [← integralVecMeasure_continuous, show (⇑g : Icc (0 : ℝ) 2 → EuclideanSpace ℝ (Fin 1)) =
        (Set.univ : Set (Icc (0 : ℝ) 2)).indicator fun _ ↦ e₀ from by ext s; simp [g],
      integralVecMeasure_indicator_const _ MeasurableSet.univ e₀, hzero, inner_zero_right]
  rw [hpair0] at h_weak
  let φ : ℝ → ℝ := fun t ↦ min (max t (1 / 2)) 1
  have h_low : ∀ j : ℕ, (1 / 4 : ℝ) ≤ pairVecMeasure (discretePartialMeasure linearTestMap (Q j)
      (fun i ↦ tentTraj ((Q j).pts i.castSucc))) g := fun j ↦ by
    rw [pairVecMeasure_discretePartialMeasure]
    obtain ⟨i₁, hi₁⟩ := IntervalPartition.mem_toFinset.mp
      (by simp [Q] : (1 / 2 : ℝ) ∈ (Q j).toFinset)
    obtain ⟨i₂, hi₂⟩ := IntervalPartition.mem_toFinset.mp
      (by simp [Q] : (1 : ℝ) ∈ (Q j).toFinset)
    have hterm : ∀ i : Fin (Q j).n,
        (1 / 2 : ℝ) * (φ ((Q j).pts i.succ) - φ ((Q j).pts i.castSucc)) ≤
        inner ℝ (linearTestMap ((Q j).pts i.succ) (tentTraj ((Q j).pts i.castSucc)) -
          linearTestMap ((Q j).pts i.castSucc) (tentTraj ((Q j).pts i.castSucc)))
          (g ⟨(Q j).pts i.castSucc, (Q j).pts_mem_Icc i.castSucc⟩) := fun i ↦ by
      rw [linearTestMap, linearTestMap, ← sub_smul, ← sub_mul]
      change _ ≤ inner ℝ
        ((((Q j).pts i.succ - (Q j).pts i.castSucc) * tentTraj ((Q j).pts i.castSucc)) • e₀) e₀
      rw [inner_smul_left, show inner ℝ e₀ e₀ = (1 : ℝ) by simp [e₀], mul_one, conj_trivial]
      have hti := (Q j).pts_mem_Icc i.castSucc
      have hstep := ((Q j).step_pos i).le
      have htent_nn : 0 ≤ tentTraj ((Q j).pts i.castSucc) := by
        rw [tentTraj]
        rcases le_total ((Q j).pts i.castSucc) 1 with h1 | h1
        · rw [abs_of_nonpos (by linarith)]; linarith [hti.1]
        · rw [abs_of_nonneg (by linarith)]; linarith [hti.2]
      by_cases h_left : i.succ ≤ i₁
      · have hs_le : (Q j).pts i.succ ≤ 1 / 2 := hi₁ ▸ (Q j).monotone h_left
        have hc_le : (Q j).pts i.castSucc ≤ 1 / 2 := ((Q j).step_lt i).le.trans hs_le
        have hφs : φ ((Q j).pts i.succ) = 1 / 2 := by
          rw [show φ ((Q j).pts i.succ) = min (max ((Q j).pts i.succ) (1 / 2)) 1 from rfl,
            max_eq_right hs_le]
          norm_num
        have hφc : φ ((Q j).pts i.castSucc) = 1 / 2 := by
          rw [show φ ((Q j).pts i.castSucc) =
              min (max ((Q j).pts i.castSucc) (1 / 2)) 1 from rfl,
            max_eq_right hc_le]
          norm_num
        rw [hφs, hφc, sub_self, mul_zero]
        exact mul_nonneg hstep htent_nn
      · by_cases h_right : i₂ ≤ i.castSucc
        · have hc_ge : 1 ≤ (Q j).pts i.castSucc := hi₂ ▸ (Q j).monotone h_right
          have hs_ge : 1 ≤ (Q j).pts i.succ := hc_ge.trans ((Q j).step_lt i).le
          have hφs : φ ((Q j).pts i.succ) = 1 :=
            min_eq_right (le_trans (by norm_num) (le_max_of_le_left hs_ge))
          have hφc : φ ((Q j).pts i.castSucc) = 1 :=
            min_eq_right (le_trans (by norm_num) (le_max_of_le_left hc_ge))
          rw [hφs, hφc, sub_self, mul_zero]
          exact mul_nonneg hstep htent_nn
        · have hi₁_le : i₁ ≤ i.castSucc := by
            rw [Fin.le_def]; push Not at h_left; rw [Fin.lt_def, Fin.val_succ] at h_left
            rw [Fin.val_castSucc]; omega
          have hi_le₂ : i.succ ≤ i₂ := by
            rw [Fin.le_def]; push Not at h_right; rw [Fin.lt_def, Fin.val_castSucc] at h_right
            rw [Fin.val_succ]; omega
          have hc_ge : 1 / 2 ≤ (Q j).pts i.castSucc := hi₁ ▸ (Q j).monotone hi₁_le
          have hs_le : (Q j).pts i.succ ≤ 1 := hi₂ ▸ (Q j).monotone hi_le₂
          have hc_le : (Q j).pts i.castSucc ≤ 1 := ((Q j).step_lt i).le.trans hs_le
          have hs_ge : 1 / 2 ≤ (Q j).pts i.succ := hc_ge.trans ((Q j).step_lt i).le
          have hφs : φ ((Q j).pts i.succ) = (Q j).pts i.succ := by
            rw [show φ ((Q j).pts i.succ) = min (max ((Q j).pts i.succ) (1 / 2)) 1 from rfl,
              max_eq_left hs_ge, min_eq_left hs_le]
          have hφc : φ ((Q j).pts i.castSucc) = (Q j).pts i.castSucc := by
            rw [show φ ((Q j).pts i.castSucc) =
                min (max ((Q j).pts i.castSucc) (1 / 2)) 1 from rfl,
              max_eq_left hc_ge, min_eq_left hc_le]
          have htent_eq : tentTraj ((Q j).pts i.castSucc) = (Q j).pts i.castSucc := by
            rw [tentTraj, abs_of_nonpos (by linarith)]; ring
          rw [hφs, hφc, htent_eq]
          nlinarith
    refine le_trans ?_ (Finset.sum_le_sum fun i _ ↦ hterm i)
    rw [← Finset.mul_sum, sum_pts_sub (Q j) φ]
    norm_num [φ]
  have hle0 := le_of_tendsto_of_tendsto tendsto_const_nhds h_weak (Eventually.of_forall h_low)
  norm_num at hle0

end NonMonotoneModulusCounterexample

end Papers.arxiv_1411_0155

end
