module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Baker, Karma Dajani, Kan Jiang, "On
   univoque points for self-similar sets", arXiv:1406.3263 (v2), https://arxiv.org/abs/1406.3263.
   Original paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1406_3263.GraphDirected
public import PaperLib.Dynamics.IntervalMap.AffineCantorSet
import TauCeti.Probability.Kernel.Matrix.Invariance
import TauCeti.Probability.Process.MarkovChain

/-!
# Mauldin–Williams Hausdorff Dimension Theorem for Strongly Connected Directed Graphs

This module establishes the Hausdorff dimension theorem $\dim_H(K^*) = t_0$ (where $\Phi(t_0) = 1$)
for strongly connected graph-directed self-similar constructions in $\mathbb{R}$ satisfying the
strong separation condition:
- the upper bound via finite-walk coverings and Perron–Frobenius eigenvector weights;
- the lower bound via pushforward of the Parry–Markov measure (`TauCeti.Probability.markovChainLaw`)
  along `gdPathProj` and the mass distribution principle (`Dynamics.le_dimH_of_forall_ediam_le`).

General directed graphs, strongly connected components $SC(G)$, the homogeneous ratio
specialization, and a concrete 3-vertex non-strongly-connected witness are formalized in
`Papers.arxiv_1406_3263.GraphDirectedGeneral`.

## Main declarations

- `Papers.arxiv_1406_3263.dimH_gdAttractor_le_of_isStronglyConnected`: upper bound
  $\dim_H(K^*) \le t_0$.
- `Papers.arxiv_1406_3263.le_dimH_gdAttractor_of_isStronglyConnected`: lower bound
  $t_0 \le \dim_H(K^*)$.
- `Papers.arxiv_1406_3263.dimH_gdAttractor_of_isStronglyConnected`: Mauldin–Williams Hausdorff
  dimension theorem $\dim_H(K^*) = t_0$ for strongly connected directed graphs.

## Source correspondence

Corresponds to Simon Baker, Karma Dajani, and Kan Jiang, *On univoque points for self-similar
sets*, `arXiv:1406.3263v2`, Section 5.1 (Theorem 5.2 `\label{SC}`, lines 458–463):
`dimH_gdAttractor_le_of_isStronglyConnected`, `le_dimH_gdAttractor_of_isStronglyConnected`,
`dimH_gdAttractor_of_isStronglyConnected`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_1406_3263

/-! ### 1. Mauldin–Williams dimension theorem for strongly connected graphs (Theorem 5.2) -/

section StronglyConnectedDimension

variable {V : Type*}

/-- Finite path tuple $p : \mathrm{Fin}\,(k + 1) \to V$ is an $E$-walk of length $k$ if
$(p_i, p_{i+1}) \in E$ for all $i \in \mathrm{Fin}\,k$. -/
private def IsFiniteGDWalk (E : Set (V × V)) {k : ℕ} (p : Fin (k + 1) → V) : Prop :=
  ∀ i : Fin k, (p i.castSucc, p i.succ) ∈ E

/-- Contraction ratio product along a finite walk $p : \mathrm{Fin}\,(k + 1) \to V$. -/
private def finiteWalkRatio (r : V → V → ℝ) {k : ℕ} (p : Fin (k + 1) → V) : ℝ :=
  ∏ i : Fin k, r (p i.castSucc) (p i.succ)

/-- Affine composition $f_{p_0, p_1} \circ \cdots \circ f_{p_{k-1}, p_k}$ along a finite walk
$p : \mathrm{Fin}\,(k + 1) \to V$. -/
private def finiteWalkMap (r a : V → V → ℝ) : ∀ {k : ℕ}, (Fin (k + 1) → V) → ℝ → ℝ
  | 0, _, x => x
  | k + 1, p, x =>
      gdEdgeMap r a (p 0) (p ⟨1, by omega⟩) (finiteWalkMap r a (fun i : Fin (k + 1) ↦ p i.succ) x)

private lemma finiteWalkMap_eq_gdPathMap (r a : V → V → ℝ) (γ : ℕ → V) :
    ∀ (k : ℕ) (x : ℝ), finiteWalkMap r a (fun i : Fin (k + 1) ↦ γ i.1) x = gdPathMap r a γ k x
  | 0, _ => rfl
  | k + 1, x => by
    rw [gdPathMap_shift]
    change gdEdgeMap r a (γ 0) (γ 1)
      (finiteWalkMap r a (fun i : Fin (k + 1) ↦ γ (i.1 + 1)) x) = _
    rw [finiteWalkMap_eq_gdPathMap r a (fun n ↦ γ (n + 1)) k x]

private lemma finiteWalkRatio_eq_gdPathRatio (r : V → V → ℝ) (γ : ℕ → V) :
    ∀ k : ℕ, finiteWalkRatio r (fun i : Fin (k + 1) ↦ γ i.1) = gdPathRatio r γ k
  | 0 => by simp [finiteWalkRatio]
  | k + 1 => by
    rw [gdPathRatio_shift, finiteWalkRatio, Fin.prod_univ_succ]
    congr 1
    exact finiteWalkRatio_eq_gdPathRatio r (fun n ↦ γ (n + 1)) k

private lemma finiteWalkMap_sub (r a : V → V → ℝ) {k : ℕ} (p : Fin (k + 1) → V) (x y : ℝ) :
    finiteWalkMap r a p x - finiteWalkMap r a p y = finiteWalkRatio r p * (x - y) := by
  let γ : ℕ → V := fun n ↦ if h : n < k + 1 then p ⟨n, h⟩ else p 0
  have hp : p = fun i : Fin (k + 1) ↦ γ i.1 := by
    ext i
    dsimp only [γ]
    split_ifs with h
    · rfl
    · exact absurd i.2 h
  rw [hp, finiteWalkMap_eq_gdPathMap, finiteWalkMap_eq_gdPathMap,
    finiteWalkRatio_eq_gdPathRatio, gdPathMap_sub]

/-- Weighted sum identity along finite walks: if $A^{(t)} w = w$, then summing
$r_p^t w_{p_k}$ over all $E$-walks $p$ of length $k$ starting at $u$ gives $w_u$. -/
private lemma sum_finiteWalkRatio_rpow_mul_eq [Fintype V] {E : Set (V × V)} {r : V → V → ℝ}
    (hr : ∀ u v : V, (u, v) ∈ E → 0 < r u v) {t : ℝ} {w : V → ℝ}
    (hw : gdWeightMatrix E r t *ᵥ w = w) :
    ∀ (k : ℕ) (u : V),
      (∑ p : Fin (k + 1) → V,
        @ite ℝ (p 0 = u ∧ IsFiniteGDWalk E p) (Classical.propDecidable _)
          ((finiteWalkRatio r p) ^ t * w (p (Fin.last k))) 0) = w u
  | 0, u => by
    let p₀ : Fin 1 → V := fun _ ↦ u
    rw [Finset.sum_eq_single p₀]
    · have hw0 : IsFiniteGDWalk E p₀ := fun i ↦ Fin.elim0 i
      have hcond : p₀ 0 = u ∧ IsFiniteGDWalk E p₀ := ⟨rfl, hw0⟩
      split_ifs with h
      · simp [p₀, finiteWalkRatio]
      · exact absurd hcond h
    · intro p _ hp_ne
      have hp0 : p 0 ≠ u := fun h ↦ hp_ne (funext fun i ↦ by rw [Subsingleton.elim i 0, h])
      split_ifs with h
      · exact absurd h.1 hp0
      · rfl
    · intro h
      exact absurd (Finset.mem_univ p₀) h
  | k + 1, u => by
    let consV : V → (Fin (k + 1) → V) → (Fin (k + 2) → V) :=
      fun v₀ q ↦ Fin.cons (α := fun _ ↦ V) v₀ q
    let e : V × (Fin (k + 1) → V) ≃ (Fin (k + 2) → V) :=
      { toFun := fun q ↦ consV q.1 q.2
        invFun := fun p ↦ (p 0, Fin.tail p)
        left_inv := fun ⟨v₀, q⟩ ↦ by simp [consV]
        right_inv := fun p ↦ Fin.cons_self_tail p }
    rw [← Equiv.sum_comp e]
    simp only [e, consV, Equiv.coe_fn_mk, Fin.cons_zero]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single u
      (fun v₀ _ hv₀ ↦ Finset.sum_eq_zero fun q _ ↦ by
        split_ifs with h
        · exact absurd h.1 hv₀
        · rfl)
      (fun hu ↦ absurd (Finset.mem_univ u) hu)]
    have hstep : ∀ q : Fin (k + 1) → V,
        (@ite ℝ (u = u ∧ IsFiniteGDWalk E (Fin.cons (α := fun _ ↦ V) u q))
          (Classical.propDecidable _)
          (finiteWalkRatio r (Fin.cons (α := fun _ ↦ V) u q) ^ t *
            w (Fin.cons (α := fun _ ↦ V) u q (Fin.last (k + 1)))) 0) =
        @ite ℝ ((u, q 0) ∈ E ∧ IsFiniteGDWalk E q) (Classical.propDecidable _)
          ((r u (q 0)) ^ t * (finiteWalkRatio r q ^ t * w (q (Fin.last k)))) 0 := fun q ↦ by
      have h1 : Fin.cons (α := fun _ ↦ V) u q ((0 : Fin (k + 1)).succ) = q 0 :=
        Fin.cons_succ (α := fun _ ↦ V) u q 0
      have hwalk : IsFiniteGDWalk E (Fin.cons (α := fun _ ↦ V) u q) ↔
          (u, q 0) ∈ E ∧ IsFiniteGDWalk E q := by
        unfold IsFiniteGDWalk
        rw [Fin.forall_fin_succ]
        refine and_congr ?_ (forall_congr' fun i ↦ ?_)
        · change (Fin.cons (α := fun _ ↦ V) u q 0,
            Fin.cons (α := fun _ ↦ V) u q ((0 : Fin (k + 1)).succ)) ∈ E ↔ (u, q 0) ∈ E
          rw [Fin.cons_zero, h1]
        · rw [Fin.castSucc_succ, Fin.cons_succ, Fin.cons_succ]
      split_ifs with hL' hR' hR'
      · have hR := hwalk.mp hL'.2
        have hrat_nn : 0 ≤ finiteWalkRatio r q :=
          Finset.prod_nonneg fun i _ ↦ (hr _ _ (hR.2 i)).le
        have hcons_rat : finiteWalkRatio r (Fin.cons (α := fun _ ↦ V) u q) =
            r u (q 0) * finiteWalkRatio r q := by
          change (∏ i : Fin (k + 1),
              r (Fin.cons (α := fun _ ↦ V) u q i.castSucc)
                (Fin.cons (α := fun _ ↦ V) u q i.succ)) = r u (q 0) * finiteWalkRatio r q
          rw [Fin.prod_univ_succ, Fin.castSucc_zero]
          have hhead : r (Fin.cons (α := fun _ ↦ V) u q 0)
              (Fin.cons (α := fun _ ↦ V) u q ((0 : Fin (k + 1)).succ)) = r u (q 0) := by
            rw [Fin.cons_zero, h1]
          have htail : (∏ i : Fin k,
              r (Fin.cons (α := fun _ ↦ V) u q i.succ.castSucc)
                (Fin.cons (α := fun _ ↦ V) u q i.succ.succ)) = finiteWalkRatio r q := by
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [Fin.castSucc_succ, Fin.cons_succ, Fin.cons_succ]
          rw [hhead, htail]
        have hlast : Fin.cons (α := fun _ ↦ V) u q (Fin.last (k + 1)) = q (Fin.last k) := by
          rw [← Fin.succ_last k, Fin.cons_succ]
        rw [hcons_rat, hlast, Real.mul_rpow (hr u (q 0) hR.1).le hrat_nn, mul_assoc]
      · exact absurd (hwalk.mp hL'.2) hR'
      · exact absurd ⟨rfl, hwalk.mpr hR'⟩ hL'
      · rfl
    have hstep' : ∀ q : Fin (k + 1) → V,
        (@ite ℝ (Fin.cons (α := fun _ ↦ V) (u, q).1 (u, q).2 0 = u ∧
          IsFiniteGDWalk E (Fin.cons (α := fun _ ↦ V) (u, q).1 (u, q).2))
          (Classical.propDecidable _)
          (finiteWalkRatio r (Fin.cons (α := fun _ ↦ V) (u, q).1 (u, q).2) ^ t *
            w (Fin.cons (α := fun _ ↦ V) (u, q).1 (u, q).2 (Fin.last (k + 1)))) 0) =
        @ite ℝ ((u, q 0) ∈ E ∧ IsFiniteGDWalk E q) (Classical.propDecidable _)
          ((r u (q 0)) ^ t * (finiteWalkRatio r q ^ t * w (q (Fin.last k)))) 0 := fun q ↦ by
      dsimp only
      rw [Fin.cons_zero]
      exact hstep q
    rw [Finset.sum_congr rfl fun q _ ↦ hstep' q]
    have hpart : (∑ q : Fin (k + 1) → V,
        @ite ℝ ((u, q 0) ∈ E ∧ IsFiniteGDWalk E q) (Classical.propDecidable _)
          ((r u (q 0)) ^ t * (finiteWalkRatio r q ^ t * w (q (Fin.last k)))) 0) =
        ∑ v : V, gdWeightMatrix E r t u v *
          ∑ q : Fin (k + 1) → V,
            @ite ℝ (q 0 = v ∧ IsFiniteGDWalk E q) (Classical.propDecidable _)
              (finiteWalkRatio r q ^ t * w (q (Fin.last k))) 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.sum_eq_single (q 0)
        (fun v _ hv ↦ by
          split_ifs with h
          · exact absurd h.1 hv.symm
          · exact mul_zero _)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      by_cases huv : (u, q 0) ∈ E <;> by_cases hq : IsFiniteGDWalk E q
      · rw [gdWeightMatrix_apply_of_mem r t huv]
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd ⟨rfl, hq⟩ h2
        · exact absurd ⟨huv, hq⟩ h1
        · exact absurd ⟨huv, hq⟩ h1
      · split_ifs with h1 h2 h2
        · exact absurd h1.2 hq
        · exact absurd h1.2 hq
        · exact absurd h2.2 hq
        · exact (mul_zero _).symm
      · rw [gdWeightMatrix_apply_of_not_mem r t huv, zero_mul]
        split_ifs with h1
        · exact absurd h1.1 huv
        · rfl
      · rw [gdWeightMatrix_apply_of_not_mem r t huv, zero_mul]
        split_ifs with h1
        · exact absurd h1.1 huv
        · rfl
    rw [hpart]
    simp_rw [sum_finiteWalkRatio_rpow_mul_eq hr hw k]
    exact congrFun hw u

private lemma finiteWalkRatio_le_pow {E : Set (V × V)} {r : V → V → ℝ} {r_max : ℝ}
    (hr : ∀ u v : V, (u, v) ∈ E → 0 ≤ r u v) (hmax : ∀ u v : V, (u, v) ∈ E → r u v ≤ r_max)
    (hrmax_nn : 0 ≤ r_max) :
    ∀ {n : ℕ} (p : Fin (n + 1) → V), IsFiniteGDWalk E p → finiteWalkRatio r p ≤ r_max ^ n
  | 0, _, _ => by simp [finiteWalkRatio]
  | n + 1, p, hp => by
    unfold finiteWalkRatio
    rw [Fin.prod_univ_succ, pow_succ']
    have htail : IsFiniteGDWalk E (fun i : Fin (n + 1) ↦ p i.succ) := fun i ↦ by
      change (p i.castSucc.succ, p i.succ.succ) ∈ E
      rw [Fin.succ_castSucc]
      exact hp i.succ
    have hnn_tail : 0 ≤ ∏ i : Fin n, r (p i.succ.castSucc) (p i.succ.succ) :=
      Finset.prod_nonneg fun i _ ↦ hr _ _ (hp i.succ)
    have hih : (∏ i : Fin n, r (p i.succ.castSucc) (p i.succ.succ)) ≤ r_max ^ n := by
      simpa only [finiteWalkRatio, Fin.succ_castSucc] using
        finiteWalkRatio_le_pow hr hmax hrmax_nn (fun i ↦ p i.succ) htail
    exact mul_le_mul (hmax _ _ (hp 0)) hih hnn_tail hrmax_nn

private lemma gdPathMap_proj_shift {E : Set (V × V)} {r a : V → V → ℝ} [Finite V]
    (h_out : ∀ u : V, ∃ v : V, (u, v) ∈ E)
    (h_ratio : ∀ u v : V, (u, v) ∈ E → 0 < r u v ∧ r u v < 1) :
    ∀ (m : ℕ) (δ : ℕ → V), IsGDPath E δ →
      gdPathMap r a δ m (gdPathProj r a (fun l ↦ δ (l + m))) = gdPathProj r a δ
  | 0, _, _ => by simp
  | m + 1, δ, hδ => by
    rw [gdPathMap_shift, gdPathProj_shift a h_out h_ratio hδ]
    congr 1
    simpa only [Nat.add_assoc, Nat.add_comm 1 m] using
      gdPathMap_proj_shift h_out h_ratio m (fun l ↦ δ (l + 1)) (fun l ↦ hδ (l + 1))

/-- Upper bound in Mauldin–Williams' Hausdorff dimension theorem: on a strongly connected
graph-directed construction with $\Phi(t_0) = 1$ ($t_0 \ge 0$), $\dim_H(K^*) \le t_0$. -/
theorem dimH_gdAttractor_le_of_isStronglyConnected [Fintype V] [Nonempty V]
    {J : V → Set ℝ} {E : Set (V × V)} {r a : V → V → ℝ}
    (hgd : IsGraphDirectedConstruction J E r a) (hsc : IsStronglyConnectedGraph E)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hphi : gdPhi E r t₀ = 1) :
    dimH (gdAttractor E r a) ≤ ENNReal.ofReal t₀ := by
  have hr_pos : ∀ u v : V, (u, v) ∈ E → 0 < r u v := fun u v h ↦ (hgd.2.2.2.1 u v h).1
  obtain ⟨r_min, r_max, hrmin_pos, hrmin_le, hrmax_lt, hbounds⟩ :=
    exists_min_max_edge_ratio hgd.2.2.1 hgd.2.2.2.1
  have hirr : (gdWeightMatrix E r t₀).IsIrreducible :=
    (isIrreducible_gdWeightMatrix_iff hr_pos t₀).mpr hsc
  obtain ⟨ρ, hρ_pos, w, hw_pos, hw_eq⟩ := hirr.exists_mulVec_eq_smul
  have hρ_one : ρ = 1 := by
    have := Matrix.perronRoot_eq_of_isIrreducible_mulVec hirr hρ_pos.le hw_pos hw_eq
    linarith [gdPhi_def E r t₀]
  rw [hρ_one, one_smul] at hw_eq
  let w_min : ℝ := Finset.univ.inf' Finset.univ_nonempty w
  have hw_min_pos : 0 < w_min := (Finset.lt_inf'_iff _).mpr fun v _ ↦ hw_pos v
  have hw_min_le : ∀ v : V, w_min ≤ w v := fun v ↦ Finset.inf'_le w (Finset.mem_univ v)
  let D : ℝ := (Finset.univ.sup' Finset.univ_nonempty fun v : V ↦
    (hgd.1 v).choose_spec.choose - (hgd.1 v).choose) + 1
  have hD_pos : 0 < D := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hv₀ := (hgd.1 v₀).choose_spec.choose_spec.1
    have hsup := le_trans (sub_nonneg.mpr hv₀)
      (Finset.le_sup' (fun v : V ↦ (hgd.1 v).choose_spec.choose - (hgd.1 v).choose)
        (Finset.mem_univ v₀))
    linarith
  have hdiam_J : ∀ v : V, ∀ x ∈ J v, ∀ y ∈ J v, |x - y| ≤ D := fun v x hx y hy ↦ by
    have hv := (hgd.1 v).choose_spec.choose_spec
    rw [hv.2] at hx hy
    have hsub : |x - y| ≤ (hgd.1 v).choose_spec.choose - (hgd.1 v).choose :=
      abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
    have hle_sup := Finset.le_sup'
      (fun u : V ↦ (hgd.1 u).choose_spec.choose - (hgd.1 u).choose) (Finset.mem_univ v)
    linarith
  let cover : ∀ n : ℕ, {p : Fin (n + 1) → V // IsFiniteGDWalk E p} → Set ℝ :=
    fun n q ↦ finiteWalkMap r a q.1 '' J (q.1 (Fin.last n))
  have hediam_le : ∀ (n : ℕ) (q : {p : Fin (n + 1) → V // IsFiniteGDWalk E p}),
      Metric.ediam (cover n q) ≤ ENNReal.ofReal (finiteWalkRatio r q.1 * D) := fun n q ↦ by
    refine Metric.ediam_le_of_forall_dist_le ?_
    rintro x ⟨x₀, hx₀, rfl⟩ y ⟨y₀, hy₀, rfl⟩
    have hrat_nn : 0 ≤ finiteWalkRatio r q.1 :=
      Finset.prod_nonneg fun i _ ↦ (hr_pos _ _ (q.2 i)).le
    rw [Real.dist_eq, finiteWalkMap_sub, abs_mul, abs_of_nonneg hrat_nn]
    exact mul_le_mul_of_nonneg_left (hdiam_J _ x₀ hx₀ y₀ hy₀) hrat_nn
  have hrad_le : ∀ (n : ℕ) (q : {p : Fin (n + 1) → V // IsFiniteGDWalk E p}),
      Metric.ediam (cover n q) ≤ ENNReal.ofReal (r_max ^ n * D) := fun n q ↦
    (hediam_le n q).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (finiteWalkRatio_le_pow (fun u v h ↦ (hr_pos u v h).le) (fun u v h ↦ (hbounds u v h).2)
        (hrmin_pos.le.trans hrmin_le) q.1 q.2) hD_pos.le))
  have hrad_tendsto : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (r_max ^ n * D)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp (by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (hrmin_pos.le.trans hrmin_le) hrmax_lt).mul_const D)
  have hcov_all : ∀ n : ℕ,
      gdAttractor E r a ⊆ ⋃ q : {p : Fin (n + 1) → V // IsFiniteGDWalk E p}, cover n q :=
    fun n x hx ↦ by
      rw [mem_gdAttractor_iff] at hx
      obtain ⟨u, γ, rfl, hγ, rfl⟩ := hx
      let q : {p : Fin (n + 1) → V // IsFiniteGDWalk E p} := ⟨fun i ↦ γ i.1, fun i ↦ hγ i.1⟩
      refine Set.mem_iUnion.mpr ⟨q, ?_⟩
      let γ_tail : ℕ → V := fun m ↦ γ (m + n)
      have hγ_tail : IsGDPath E γ_tail := fun m ↦ by
        change (γ (m + n), γ ((m + 1) + n)) ∈ E
        rw [show (m + 1) + n = (m + n) + 1 by omega]; exact hγ (m + n)
      refine ⟨gdPathProj r a γ_tail,
        gdVertexSet_subset_base hgd (γ n) ⟨γ_tail, by simp [γ_tail], hγ_tail, rfl⟩, ?_⟩
      rw [finiteWalkMap_eq_gdPathMap]
      exact gdPathMap_proj_shift hgd.2.2.1 hgd.2.2.2.1 n γ hγ
  let M_real : ℝ := D ^ t₀ / w_min * ∑ u : V, w u
  refine Dynamics.dimH_le_of_forall_ediam_le_tsum ht₀ hrad_tendsto cover
    (M := ENNReal.ofReal M_real) ENNReal.ofReal_ne_top hrad_le hcov_all fun n ↦ ?_
  classical
  rw [tsum_fintype]
  have hterm_le : ∀ q : {p : Fin (n + 1) → V // IsFiniteGDWalk E p},
      Metric.ediam (cover n q) ^ t₀ ≤
        ENNReal.ofReal (D ^ t₀ / w_min * ((finiteWalkRatio r q.1) ^ t₀ * w (q.1 (Fin.last n)))) :=
    fun q ↦ by
      have hrat_nn : 0 ≤ finiteWalkRatio r q.1 :=
        Finset.prod_nonneg fun i _ ↦ (hr_pos _ _ (q.2 i)).le
      calc Metric.ediam (cover n q) ^ t₀
          ≤ (ENNReal.ofReal (finiteWalkRatio r q.1 * D)) ^ t₀ :=
            ENNReal.rpow_le_rpow (hediam_le n q) ht₀
        _ = ENNReal.ofReal ((finiteWalkRatio r q.1 * D) ^ t₀) :=
            ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hrat_nn hD_pos.le) ht₀
        _ ≤ ENNReal.ofReal
              (D ^ t₀ / w_min * ((finiteWalkRatio r q.1) ^ t₀ * w (q.1 (Fin.last n)))) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [Real.mul_rpow hrat_nn hD_pos.le]
            have h1 : 1 ≤ w (q.1 (Fin.last n)) / w_min :=
              (one_le_div hw_min_pos).mpr (hw_min_le _)
            have hprod_nn : 0 ≤ finiteWalkRatio r q.1 ^ t₀ * D ^ t₀ :=
              mul_nonneg (Real.rpow_nonneg hrat_nn t₀) (Real.rpow_nonneg hD_pos.le t₀)
            calc finiteWalkRatio r q.1 ^ t₀ * D ^ t₀
                ≤ (finiteWalkRatio r q.1 ^ t₀ * D ^ t₀) * (w (q.1 (Fin.last n)) / w_min) :=
                  le_mul_of_one_le_right hprod_nn h1
              _ = D ^ t₀ / w_min * (finiteWalkRatio r q.1 ^ t₀ * w (q.1 (Fin.last n))) := by ring
  calc ∑ q : {p : Fin (n + 1) → V // IsFiniteGDWalk E p}, Metric.ediam (cover n q) ^ t₀
      ≤ ∑ q : {p : Fin (n + 1) → V // IsFiniteGDWalk E p},
          ENNReal.ofReal
            (D ^ t₀ / w_min * ((finiteWalkRatio r q.1) ^ t₀ * w (q.1 (Fin.last n)))) :=
        Finset.sum_le_sum fun q _ ↦ hterm_le q
    _ = ENNReal.ofReal (∑ q : {p : Fin (n + 1) → V // IsFiniteGDWalk E p},
          D ^ t₀ / w_min * ((finiteWalkRatio r q.1) ^ t₀ * w (q.1 (Fin.last n)))) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        intro q _
        exact mul_nonneg (div_nonneg (Real.rpow_nonneg hD_pos.le t₀) hw_min_pos.le)
          (mul_nonneg (Real.rpow_nonneg
            (Finset.prod_nonneg fun i _ ↦ (hr_pos _ _ (q.2 i)).le) t₀) (hw_pos _).le)
    _ = ENNReal.ofReal M_real := by
        congr 1
        have hbij : (∑ q : {p : Fin (n + 1) → V // IsFiniteGDWalk E p},
            D ^ t₀ / w_min * ((finiteWalkRatio r q.1) ^ t₀ * w (q.1 (Fin.last n)))) =
            ∑ p : Fin (n + 1) → V,
              @ite ℝ (IsFiniteGDWalk E p) (Classical.propDecidable _)
                (D ^ t₀ / w_min * ((finiteWalkRatio r p) ^ t₀ * w (p (Fin.last n)))) 0 := by
          symm
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun p hp ↦ ⟨p, (Finset.mem_filter.mp hp).2⟩)
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
            (fun q _ ↦ ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩, rfl⟩)
            (fun _ _ ↦ rfl)
        rw [hbij]
        have hfactor : (∑ p : Fin (n + 1) → V,
            @ite ℝ (IsFiniteGDWalk E p) (Classical.propDecidable _)
              (D ^ t₀ / w_min * ((finiteWalkRatio r p) ^ t₀ * w (p (Fin.last n)))) 0) =
            D ^ t₀ / w_min * ∑ u : V, ∑ p : Fin (n + 1) → V,
              @ite ℝ (p 0 = u ∧ IsFiniteGDWalk E p) (Classical.propDecidable _)
                ((finiteWalkRatio r p) ^ t₀ * w (p (Fin.last n))) 0 := by
          rw [Finset.mul_sum]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.sum_eq_single (p 0)
            (fun u _ hu ↦ by
              split_ifs with h
              · exact absurd h.1 hu.symm
              · exact mul_zero _)
            (fun h ↦ absurd (Finset.mem_univ _) h)]
          split_ifs with h1 h2 h2
          · rfl
          · exact absurd ⟨rfl, h1⟩ h2
          · exact absurd h2.2 h1
          · exact (mul_zero _).symm
        rw [hfactor]
        have hrec : ∀ u : V, (∑ p : Fin (n + 1) → V,
            @ite ℝ (p 0 = u ∧ IsFiniteGDWalk E p) (Classical.propDecidable _)
              ((finiteWalkRatio r p) ^ t₀ * w (p (Fin.last n))) 0) = w u :=
          sum_finiteWalkRatio_rpow_mul_eq hr_pos hw_eq n
        simp_rw [hrec]
        rfl

/-- Positive separation gap between any two disjoint nonempty compact subsets of $\mathbb{R}$. -/
private lemma exists_pos_gap_of_disjoint_compact {K₁ K₂ : Set ℝ}
    (hK₁ : IsCompact K₁) (hne₁ : K₁.Nonempty) (hK₂ : IsCompact K₂) (hne₂ : K₂.Nonempty)
    (hdisj : Disjoint K₁ K₂) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K₁, ∀ y ∈ K₂, δ ≤ dist x y := by
  have hcont : ContinuousOn (fun x : ℝ ↦ Metric.infDist x K₂) K₁ :=
    (Metric.continuous_infDist_pt K₂).continuousOn
  obtain ⟨x₀, hx₀, hmin⟩ := hK₁.exists_isMinOn hne₁ hcont
  refine ⟨Metric.infDist x₀ K₂,
    (hK₂.isClosed.notMem_iff_infDist_pos hne₂).mp (Set.disjoint_left.mp hdisj hx₀),
    fun x hx y hy ↦ (hmin hx).trans (Metric.infDist_le_dist_of_mem hy)⟩

/-- Uniform separation gap $\eta > 0$ for a graph-directed construction under the strong separation
condition: any two infinite $E$-paths $\gamma_1, \gamma_2$ first diverging at index $k$ have
projections separated by at least $\eta \cdot \mathrm{gdPathRatio}(r, \gamma_1, k)$. -/
private lemma exists_gd_separation_gap [Finite V] {J : V → Set ℝ} {E : Set (V × V)}
    {r a : V → V → ℝ} (hgd : IsGraphDirectedConstruction J E r a) :
    ∃ η : ℝ, 0 < η ∧ ∀ (γ₁ γ₂ : ℕ → V) (k : ℕ),
      IsGDPath E γ₁ → IsGDPath E γ₂ →
      (∀ i < k, γ₁ i = γ₂ i) → γ₁ k ≠ γ₂ k →
      η * gdPathRatio r γ₁ k ≤ dist (gdPathProj r a γ₁) (gdPathProj r a γ₂) := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have hJ_comp : ∀ u : V, IsCompact (J u) ∧ (J u).Nonempty := fun u ↦ by
    obtain ⟨c, d, hcd, hJ⟩ := hgd.1 u
    rw [hJ]; exact ⟨isCompact_Icc, Set.nonempty_Icc.mpr hcd⟩
  let P₁ : Finset (V × V) := Finset.univ.filter fun p : V × V ↦ p.1 ≠ p.2
  have hgap₁ : ∃ η₁ : ℝ, 0 < η₁ ∧ ∀ u v : V, u ≠ v → ∀ x ∈ J u, ∀ y ∈ J v, η₁ ≤ dist x y := by
    by_cases hP₁ : P₁.Nonempty
    · choose δ₁ hδ₁_pos hδ₁ using fun p : P₁ ↦
        exists_pos_gap_of_disjoint_compact (hJ_comp p.1.1).1 (hJ_comp p.1.1).2
          (hJ_comp p.1.2).1 (hJ_comp p.1.2).2 (hgd.2.1 (Finset.mem_filter.mp p.2).2)
      have _ : Nonempty P₁ := hP₁.to_subtype
      let η₁ : ℝ := Finset.univ.inf' Finset.univ_nonempty δ₁
      refine ⟨η₁, (Finset.lt_inf'_iff _).mpr fun p _ ↦ hδ₁_pos p, fun u v huv x hx y hy ↦ ?_⟩
      let p : P₁ := ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩
      exact (Finset.inf'_le δ₁ (Finset.mem_univ p)).trans (hδ₁ p x hx y hy)
    · exact ⟨1, zero_lt_one, fun u v huv _ _ _ _ ↦
        absurd ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩ hP₁⟩
  obtain ⟨η₁, hη₁_pos, hη₁⟩ := hgap₁
  let P₂ : Finset (V × V × V) := Finset.univ.filter fun q : V × V × V ↦
    (q.1, q.2.1) ∈ E ∧ (q.1, q.2.2) ∈ E ∧ q.2.1 ≠ q.2.2
  have hgap₂ : ∃ η₂ : ℝ, 0 < η₂ ∧ ∀ u v₁ v₂ : V,
      (u, v₁) ∈ E → (u, v₂) ∈ E → v₁ ≠ v₂ →
      ∀ x ∈ gdEdgeMap r a u v₁ '' J v₁, ∀ y ∈ gdEdgeMap r a u v₂ '' J v₂, η₂ ≤ dist x y := by
    by_cases hP₂ : P₂.Nonempty
    · have hex : ∀ q : P₂, ∃ δ : ℝ, 0 < δ ∧
          ∀ x ∈ gdEdgeMap r a q.1.1 q.1.2.1 '' J q.1.2.1,
            ∀ y ∈ gdEdgeMap r a q.1.1 q.1.2.2 '' J q.1.2.2, δ ≤ dist x y := fun q ↦ by
        obtain ⟨_, he₁, he₂, hne⟩ := Finset.mem_filter.mp q.2
        have hcont1 : Continuous (gdEdgeMap r a q.1.1 q.1.2.1) := by
          rw [show gdEdgeMap r a q.1.1 q.1.2.1 = fun x ↦ r q.1.1 q.1.2.1 * x + a q.1.1 q.1.2.1
            from funext (gdEdgeMap_apply r a q.1.1 q.1.2.1)]
          fun_prop
        have hcont2 : Continuous (gdEdgeMap r a q.1.1 q.1.2.2) := by
          rw [show gdEdgeMap r a q.1.1 q.1.2.2 = fun x ↦ r q.1.1 q.1.2.2 * x + a q.1.1 q.1.2.2
            from funext (gdEdgeMap_apply r a q.1.1 q.1.2.2)]
          fun_prop
        let hv₁ : {v : V // (q.1.1, v) ∈ E} := ⟨q.1.2.1, he₁⟩
        let hv₂ : {v : V // (q.1.1, v) ∈ E} := ⟨q.1.2.2, he₂⟩
        have hdisj : Disjoint (gdEdgeMap r a q.1.1 q.1.2.1 '' J q.1.2.1)
            (gdEdgeMap r a q.1.1 q.1.2.2 '' J q.1.2.2) :=
          @hgd.2.2.2.2.2 q.1.1 hv₁ hv₂ (fun h ↦ hne (congrArg Subtype.val h))
        exact exists_pos_gap_of_disjoint_compact
          ((hJ_comp q.1.2.1).1.image hcont1) ((hJ_comp q.1.2.1).2.image _)
          ((hJ_comp q.1.2.2).1.image hcont2) ((hJ_comp q.1.2.2).2.image _) hdisj
      choose δ₂ hδ₂_pos hδ₂ using hex
      have _ : Nonempty P₂ := hP₂.to_subtype
      let η₂ : ℝ := Finset.univ.inf' Finset.univ_nonempty δ₂
      refine ⟨η₂, (Finset.lt_inf'_iff _).mpr fun q _ ↦ hδ₂_pos q,
        fun u v₁ v₂ he₁ he₂ hne x hx y hy ↦ ?_⟩
      let q : P₂ := ⟨(u, v₁, v₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₁, he₂, hne⟩⟩
      exact (Finset.inf'_le δ₂ (Finset.mem_univ q)).trans (hδ₂ q x hx y hy)
    · exact ⟨1, zero_lt_one, fun u v₁ v₂ he₁ he₂ hne _ _ _ _ ↦
        absurd ⟨(u, v₁, v₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₁, he₂, hne⟩⟩ hP₂⟩
  obtain ⟨η₂, hη₂_pos, hη₂⟩ := hgap₂
  refine ⟨min η₁ η₂, lt_min hη₁_pos hη₂_pos, fun γ₁ γ₂ k hγ₁ hγ₂ hagree hne ↦ ?_⟩
  cases k with
  | zero =>
    rw [gdPathRatio_zero, mul_one]
    exact (min_le_left _ _).trans (hη₁ (γ₁ 0) (γ₂ 0) hne
      _ (gdVertexSet_subset_base hgd (γ₁ 0) ⟨γ₁, rfl, hγ₁, rfl⟩)
      _ (gdVertexSet_subset_base hgd (γ₂ 0) ⟨γ₂, rfl, hγ₂, rfl⟩))
  | succ m =>
    have hm_agree : ∀ i ≤ m, γ₁ i = γ₂ i := fun i hi ↦ hagree i (Nat.lt_succ_of_le hi)
    have hshift_path : ∀ (δ : ℕ → V) (s : ℕ), IsGDPath E δ → IsGDPath E (fun l ↦ δ (l + s)) :=
      fun δ s hδ l ↦ by
        change (δ (l + s), δ ((l + 1) + s)) ∈ E
        rw [show (l + 1) + s = (l + s) + 1 by omega]
        exact hδ (l + s)
    let y₁ := gdPathProj r a (fun l ↦ γ₁ (l + m))
    let y₂ := gdPathProj r a (fun l ↦ γ₂ (l + m))
    have hy₁_eq : y₁ = gdEdgeMap r a (γ₁ m) (γ₁ (m + 1))
        (gdPathProj r a (fun l ↦ γ₁ (l + (m + 1)))) := by
      have hsh := gdPathProj_shift a hgd.2.2.1 hgd.2.2.2.1 (hshift_path γ₁ m hγ₁)
      simpa only [zero_add, show ∀ l, l + 1 + m = l + (m + 1) by intro l; omega] using hsh
    have hy₂_eq : y₂ = gdEdgeMap r a (γ₂ m) (γ₂ (m + 1))
        (gdPathProj r a (fun l ↦ γ₂ (l + (m + 1)))) := by
      have hsh := gdPathProj_shift a hgd.2.2.1 hgd.2.2.2.1 (hshift_path γ₂ m hγ₂)
      simpa only [zero_add, show ∀ l, l + 1 + m = l + (m + 1) by intro l; omega] using hsh
    have hz₁_mem : gdPathProj r a (fun l ↦ γ₁ (l + (m + 1))) ∈ J (γ₁ (m + 1)) :=
      gdVertexSet_subset_base hgd (γ₁ (m + 1))
        ⟨fun l ↦ γ₁ (l + (m + 1)), by simp, hshift_path γ₁ (m + 1) hγ₁, rfl⟩
    have hz₂_mem : gdPathProj r a (fun l ↦ γ₂ (l + (m + 1))) ∈ J (γ₂ (m + 1)) :=
      gdVertexSet_subset_base hgd (γ₂ (m + 1))
        ⟨fun l ↦ γ₂ (l + (m + 1)), by simp, hshift_path γ₂ (m + 1) hγ₂, rfl⟩
    have hm_eq : γ₂ m = γ₁ m := (hm_agree m le_rfl).symm
    have hdist_y : min η₁ η₂ ≤ dist y₁ y₂ :=
      (min_le_right _ _).trans (hη₂ (γ₁ m) (γ₁ (m + 1)) (γ₂ (m + 1)) (hγ₁ m) (hm_eq ▸ hγ₂ m) hne
        y₁ ⟨_, hz₁_mem, hy₁_eq.symm⟩ y₂ ⟨_, hz₂_mem, hm_eq ▸ hy₂_eq.symm⟩)
    have hproj₁ : gdPathProj r a γ₁ = gdPathMap r a γ₁ m y₁ :=
      (gdPathMap_proj_shift hgd.2.2.1 hgd.2.2.2.1 m γ₁ hγ₁).symm
    have hproj₂ : gdPathProj r a γ₂ = gdPathMap r a γ₁ m y₂ := by
      rw [gdPathMap_congr hm_agree y₂]
      exact (gdPathMap_proj_shift hgd.2.2.1 hgd.2.2.2.1 m γ₂ hγ₂).symm
    have hrat_pos : 0 < gdPathRatio r γ₁ m :=
      Finset.prod_pos fun i _ ↦ (hgd.2.2.2.1 _ _ (hγ₁ i)).1
    rw [hproj₁, hproj₂, Real.dist_eq, gdPathMap_sub, abs_mul, abs_of_pos hrat_pos,
      ← Real.dist_eq, gdPathRatio_succ]
    calc min η₁ η₂ * (gdPathRatio r γ₁ m * r (γ₁ m) (γ₁ (m + 1)))
        ≤ min η₁ η₂ * (gdPathRatio r γ₁ m * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hgd.2.2.2.1 _ _ (hγ₁ m)).2.le hrat_pos.le)
            (lt_min hη₁_pos hη₂_pos).le
      _ = gdPathRatio r γ₁ m * min η₁ η₂ := by ring
      _ ≤ gdPathRatio r γ₁ m * dist y₁ y₂ :=
          mul_le_mul_of_nonneg_left hdist_y hrat_pos.le

/-- Lower bound in Mauldin–Williams' Hausdorff dimension theorem: on a strongly connected
graph-directed construction with $\Phi(t_0) = 1$ ($t_0 \ge 0$), $t_0 \le \dim_H(K^*)$. -/
theorem le_dimH_gdAttractor_of_isStronglyConnected [Fintype V] [Nonempty V]
    {J : V → Set ℝ} {E : Set (V × V)} {r a : V → V → ℝ}
    (hgd : IsGraphDirectedConstruction J E r a) (hsc : IsStronglyConnectedGraph E)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hphi : gdPhi E r t₀ = 1) :
    ENNReal.ofReal t₀ ≤ dimH (gdAttractor E r a) := by
  rcases eq_or_lt_of_le ht₀ with rfl | ht₀_pos
  · simp
  classical
  let _ : TopologicalSpace V := ⊥
  have _ : DiscreteTopology V := ⟨rfl⟩
  have _ : CompactSpace V := Finite.compactSpace
  let _ : MeasurableSpace V := ⊤
  have _ : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  have hr_pos : ∀ u v : V, (u, v) ∈ E → 0 < r u v := fun u v h ↦ (hgd.2.2.2.1 u v h).1
  obtain ⟨r_min, r_max, hrmin_pos, hrmin_le, hrmax_lt, hbounds⟩ :=
    exists_min_max_edge_ratio hgd.2.2.1 hgd.2.2.2.1
  obtain ⟨η, hη_pos, hη_sep⟩ := exists_gd_separation_gap hgd
  have hirr : (gdWeightMatrix E r t₀).IsIrreducible :=
    (isIrreducible_gdWeightMatrix_iff hr_pos t₀).mpr hsc
  obtain ⟨ρ, hρ_pos, w, hw_pos, hw_eq⟩ := hirr.exists_mulVec_eq_smul
  have hρ_one : ρ = 1 := by
    have := Matrix.perronRoot_eq_of_isIrreducible_mulVec hirr hρ_pos.le hw_pos hw_eq
    linarith [gdPhi_def E r t₀]
  rw [hρ_one, one_smul] at hw_eq
  let W : ℝ := ∑ v : V, w v
  have hW_pos : 0 < W := Finset.sum_pos (fun v _ ↦ hw_pos v) Finset.univ_nonempty
  let w_min : ℝ := Finset.univ.inf' Finset.univ_nonempty w
  let w_max : ℝ := Finset.univ.sup' Finset.univ_nonempty w
  have hw_min_pos : 0 < w_min := (Finset.lt_inf'_iff _).mpr fun v _ ↦ hw_pos v
  have hw_min_le : ∀ v : V, w_min ≤ w v := fun v ↦ Finset.inf'_le w (Finset.mem_univ v)
  have hw_le_max : ∀ v : V, w v ≤ w_max := fun v ↦ Finset.le_sup' w (Finset.mem_univ v)
  let ν₀ : Measure V :=
    (PMF.ofFintype (fun u : V ↦ ENNReal.ofReal (w u / W)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun u _ ↦ div_nonneg (hw_pos u).le hW_pos.le),
        ← Finset.sum_div, div_self hW_pos.ne', ENNReal.ofReal_one])).toMeasure
  have _ : IsProbabilityMeasure ν₀ := PMF.toMeasure.isProbabilityMeasure _
  have hν₀_singleton : ∀ u : V, ν₀ {u} = ENNReal.ofReal (w u / W) := fun u ↦ by
    simp [ν₀, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton u), PMF.ofFintype_apply]
  let P_mat : Matrix V V ℝ≥0 := Matrix.of fun u v ↦
    ⟨gdWeightMatrix E r t₀ u v * w v / w u,
      div_nonneg (mul_nonneg (gdWeightMatrix_nonneg (fun a b h ↦ (hr_pos a b h).le) t₀ u v)
        (hw_pos v).le) (hw_pos u).le⟩
  have hP_stoch : P_mat ∈ Matrix.rowStochastic ℝ≥0 V := by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun _ _ ↦ NNReal.zero_le_coe, fun u ↦ NNReal.coe_injective ?_⟩
    simp only [NNReal.coe_sum, NNReal.coe_one, P_mat]
    change (∑ v : V, gdWeightMatrix E r t₀ u v * w v / w u) = 1
    rw [← Finset.sum_div]
    have hu := congrFun hw_eq u
    simp only [Matrix.mulVec, dotProduct] at hu
    rw [hu, div_self (hw_pos u).ne']
  let κ : Kernel V V := Matrix.rowStochastic.toKernel ⟨P_mat, hP_stoch⟩
  let P_path : Measure (ℕ → V) := TauCeti.Probability.markovChainLaw ν₀ κ
  have _ : IsProbabilityMeasure P_path := inferInstance
  let prefixProj : ∀ k : ℕ, (ℕ → V) → (Fin (k + 1) → V) := fun k ω i ↦ ω i.1
  have hcyl_eq : ∀ (k : ℕ) (p : Fin (k + 1) → V),
      P_path {ω : ℕ → V | prefixProj k ω = p} =
        if IsFiniteGDWalk E p then
          ENNReal.ofReal ((finiteWalkRatio r p) ^ t₀ * w (p (Fin.last k)) / W)
        else 0 := fun k p ↦ by
    have hmeas_pre : Measurable (prefixProj k) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
    have hset : {ω : ℕ → V | prefixProj k ω = p} = prefixProj k ⁻¹' {p} := rfl
    rw [hset, ← Measure.map_apply hmeas_pre (measurableSet_singleton p),
      TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton, hν₀_singleton]
    have hκ_step : ∀ i : Fin k, κ (p i.castSucc) {p i.succ} =
        ENNReal.ofReal (gdWeightMatrix E r t₀ (p i.castSucc) (p i.succ) *
          w (p i.succ) / w (p i.castSucc)) := fun i ↦ by
      rw [Matrix.rowStochastic.toKernel_apply_singleton]
      change (P_mat (p i.castSucc) (p i.succ) : ℝ≥0∞) = _
      rw [ENNReal.ofReal_eq_coe_nnreal]
      rfl
    simp_rw [hκ_step]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ div_nonneg (mul_nonneg
      (gdWeightMatrix_nonneg (fun a b h ↦ (hr_pos a b h).le) t₀ _ _) (hw_pos _).le) (hw_pos _).le),
      ← ENNReal.ofReal_mul (div_nonneg (hw_pos _).le hW_pos.le)]
    by_cases hp : IsFiniteGDWalk E p
    · simp only [hp, ↓reduceIte]
      congr 1
      have htel : ∀ m : ℕ, ∀ q : Fin (m + 1) → V, IsFiniteGDWalk E q →
          (w (q 0) / W) * ∏ i : Fin m,
            (gdWeightMatrix E r t₀ (q i.castSucc) (q i.succ) * w (q i.succ) / w (q i.castSucc)) =
            (finiteWalkRatio r q) ^ t₀ * w (q (Fin.last m)) / W := by
        intro m
        induction m with
        | zero => intro q _; simp [finiteWalkRatio, Fin.last]
        | succ m ihm =>
          intro q hq
          let q_init : Fin (m + 1) → V := fun j ↦ q j.castSucc
          have hinit_walk : IsFiniteGDWalk E q_init := fun i ↦ by
            change (q i.castSucc.castSucc, q i.succ.castSucc) ∈ E
            rw [Fin.castSucc_succ]
            exact hq i.castSucc
          have hprod_split : (∏ i : Fin (m + 1),
              gdWeightMatrix E r t₀ (q i.castSucc) (q i.succ) * w (q i.succ) / w (q i.castSucc)) =
              (∏ i : Fin m, gdWeightMatrix E r t₀ (q_init i.castSucc) (q_init i.succ) *
                w (q_init i.succ) / w (q_init i.castSucc)) *
              (gdWeightMatrix E r t₀ (q (Fin.last m).castSucc) (q (Fin.last m).succ) *
                w (q (Fin.last m).succ) / w (q (Fin.last m).castSucc)) := by
            rw [Fin.prod_univ_castSucc]
            refine congrArg (· * _) (Finset.prod_congr rfl fun i _ ↦ ?_)
            have hidx : q i.castSucc.succ = q_init i.succ := by
              change q i.castSucc.succ = q i.succ.castSucc
              rw [Fin.castSucc_succ]
            change gdWeightMatrix E r t₀ (q_init i.castSucc) (q i.castSucc.succ) *
                w (q i.castSucc.succ) / w (q_init i.castSucc) = _
            rw [hidx]
          rw [hprod_split, ← mul_assoc]
          have hq0 : w (q 0) = w (q_init 0) := rfl
          rw [hq0, ihm q_init hinit_walk]
          have hinit_rat : finiteWalkRatio r q =
              finiteWalkRatio r q_init *
                r (q (Fin.last m).castSucc) (q (Fin.last m).succ) := by
            unfold finiteWalkRatio
            rw [Fin.prod_univ_castSucc]
            refine congrArg (· * _) (Finset.prod_congr rfl fun i _ ↦ ?_)
            have hidx : q i.castSucc.succ = q_init i.succ := by
              change q i.castSucc.succ = q i.succ.castSucc
              rw [Fin.castSucc_succ]
            change r (q_init i.castSucc) (q i.castSucc.succ) = _
            rw [hidx]
          have hmem_last : (q (Fin.last m).castSucc, q (Fin.last m).succ) ∈ E := hq (Fin.last m)
          have hinit_nn : 0 ≤ finiteWalkRatio r q_init :=
            Finset.prod_nonneg fun i _ ↦ (hr_pos _ _ (hinit_walk i)).le
          have hlast_eq : q_init (Fin.last m) = q (Fin.last m).castSucc := rfl
          have hsucc_last : (Fin.last m).succ = Fin.last (m + 1) := Fin.succ_last m
          rw [gdWeightMatrix_apply_of_mem r t₀ hmem_last, hlast_eq, hinit_rat,
            Real.mul_rpow hinit_nn (hr_pos _ _ hmem_last).le, hsucc_last]
          have hw_ne : w (q (Fin.last m).castSucc) ≠ 0 := (hw_pos _).ne'
          field_simp [hw_ne, hW_pos.ne']
      exact htel k p hp
    · simp only [hp, ↓reduceIte]
      obtain ⟨i₀, hi₀⟩ : ∃ i : Fin k, (p i.castSucc, p i.succ) ∉ E := by
        by_contra hall; push Not at hall; exact hp hall
      have hprod0 : (∏ i : Fin k,
          gdWeightMatrix E r t₀ (p i.castSucc) (p i.succ) * w (p i.succ) / w (p i.castSucc)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
      rw [hprod0, mul_zero, ENNReal.ofReal_zero]
  have hpath_ae : P_path {ω : ℕ → V | ¬ IsGDPath E ω} = 0 := by
    have hsub : {ω : ℕ → V | ¬ IsGDPath E ω} ⊆
        ⋃ (k : ℕ) (p : {p : Fin (k + 1) → V // ¬ IsFiniteGDWalk E p}),
          {ω : ℕ → V | prefixProj k ω = p.1} := by
      intro ω hω
      change ¬ IsGDPath E ω at hω
      rw [isGDPath_iff] at hω
      push Not at hω
      obtain ⟨k, hk⟩ := hω
      let p : Fin (k + 2) → V := prefixProj (k + 1) ω
      have hp_not : ¬ IsFiniteGDWalk E p := fun hp ↦ hk (hp (Fin.last k))
      exact Set.mem_iUnion₂.mpr ⟨k + 1, ⟨p, hp_not⟩, rfl⟩
    refine measure_mono_null hsub (measure_iUnion_null fun k ↦ measure_iUnion_null fun p ↦ ?_)
    rw [hcyl_eq k p.1]; simp [p.2]
  have hmeas_step : ∀ n : ℕ, Measurable (fun ω : ℕ → V ↦ gdPathMap r a ω n 0) := fun n ↦ by
    have hcomp : (fun ω : ℕ → V ↦ gdPathMap r a ω n 0) =
        (fun p : Fin (n + 1) → V ↦ finiteWalkMap r a p 0) ∘ prefixProj n :=
      funext fun ω ↦ (finiteWalkMap_eq_gdPathMap r a ω n 0).symm
    rw [hcomp]
    exact (Measurable.of_discrete).comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)
  have hae_tendsto : ∀ᵐ ω ∂P_path,
      Tendsto (fun n : ℕ ↦ gdPathMap r a ω n 0) atTop (𝓝 (gdPathProj r a ω)) :=
    (ae_iff.mpr hpath_ae).mono fun ω hω ↦ tendsto_gdPathMap a hgd.2.2.1 hgd.2.2.2.1 hω 0
  have haemeas_proj : AEMeasurable (gdPathProj r a) P_path :=
    aemeasurable_of_tendsto_metrizable_ae' (fun n ↦ (hmeas_step n).aemeasurable) hae_tendsto
  let μ : Measure ℝ := P_path.map (gdPathProj r a)
  have hμK_ne : μ (gdAttractor E r a) ≠ 0 := by
    rw [Measure.map_apply_of_aemeasurable haemeas_proj
      (isCompact_gdAttractor hgd).isClosed.measurableSet]
    have hsub_K : {ω : ℕ → V | IsGDPath E ω} ⊆ gdPathProj r a ⁻¹' gdAttractor E r a :=
      fun ω hω ↦ Set.mem_iUnion.mpr ⟨ω 0, ω, rfl, hω, rfl⟩
    have hfull : P_path {ω : ℕ → V | IsGDPath E ω} = 1 := by
      have huniv : ({ω : ℕ → V | IsGDPath E ω} : Set (ℕ → V))ᶜ = {ω | ¬ IsGDPath E ω} := rfl
      rw [← prob_compl_eq_zero_iff (by
        have hEq : {ω : ℕ → V | IsGDPath E ω} = ⋂ k : ℕ, {ω | (ω k, ω (k + 1)) ∈ E} := by
          ext ω; simp [isGDPath_iff]
        rw [hEq]
        exact MeasurableSet.iInter fun k ↦ MeasurableSet.of_discrete.preimage
          ((measurable_pi_apply k).prodMk (measurable_pi_apply (k + 1)))),
        huniv, hpath_ae]
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one (hfull ▸ measure_mono hsub_K))
  let C_real : ℝ := w_max / (W * (η * r_min) ^ t₀)
  have hC_pos : 0 < C_real :=
    div_pos (hw_min_pos.trans_le ((hw_min_le (Classical.arbitrary V)).trans (hw_le_max _)))
      (mul_pos hW_pos (Real.rpow_pos_of_pos (mul_pos hη_pos hrmin_pos) t₀))
  let C_nn : ℝ≥0 := ⟨C_real, hC_pos.le⟩
  have hC_ne : C_nn ≠ 0 := fun h0 ↦ hC_pos.ne' (congrArg NNReal.toReal h0)
  refine Dynamics.le_dimH_of_forall_ediam_le ht₀ μ hμK_ne hC_ne
    (ENNReal.ofReal_pos.mpr (mul_pos hη_pos hrmin_pos)) fun U hU_ediam ↦ ?_
  let V_cl : Set ℝ := closure U
  have hV_meas : MeasurableSet V_cl := isClosed_closure.measurableSet
  have hV_ediam : Metric.ediam V_cl = Metric.ediam U := @Metric.ediam_closure ℝ _ U
  have hμ_le_V : μ U ≤ μ V_cl := measure_mono subset_closure
  by_cases hhit : ∃ ω₀ : ℕ → V, IsGDPath E ω₀ ∧ gdPathProj r a ω₀ ∈ V_cl
  · obtain ⟨ω₀, hω₀_path, hω₀_mem⟩ := hhit
    by_cases hed0 : Metric.ediam U = 0
    · have hsub_single : {ω : ℕ → V | IsGDPath E ω ∧ gdPathProj r a ω ∈ V_cl} ⊆ {ω₀} := by
        intro ω ⟨hω_path, hω_mem⟩
        rw [Set.mem_singleton_iff]
        by_contra hne_ω
        have hex_diff : ∃ k : ℕ, ω k ≠ ω₀ k := Function.ne_iff.mp hne_ω
        let k₀ := Nat.find hex_diff
        have hk₀_ne : ω₀ k₀ ≠ ω k₀ := (Nat.find_spec hex_diff).symm
        have hk₀_eq : ∀ i < k₀, ω₀ i = ω i := fun i hi ↦ not_ne_iff.mp (fun h ↦
          Nat.find_min hex_diff hi h.symm)
        have hdist_pos : 0 < dist (gdPathProj r a ω₀) (gdPathProj r a ω) :=
          lt_of_lt_of_le (mul_pos hη_pos (Finset.prod_pos fun i _ ↦ hr_pos _ _ (hω₀_path i)))
            (hη_sep ω₀ ω k₀ hω₀_path hω_path hk₀_eq hk₀_ne)
        have hed_ge : edist (gdPathProj r a ω₀) (gdPathProj r a ω) ≤ Metric.ediam V_cl :=
          Metric.edist_le_ediam_of_mem hω₀_mem hω_mem
        rw [edist_dist, hV_ediam, hed0] at hed_ge
        exact not_le_of_gt (ENNReal.ofReal_pos.mpr hdist_pos) hed_ge
      have hsingle_zero : P_path {ω₀} = 0 := by
        have hr_t0_lt : r_max ^ t₀ < 1 :=
          Real.rpow_lt_one (hrmin_pos.le.trans hrmin_le) hrmax_lt ht₀_pos
        have hr_t0_nn : 0 ≤ r_max ^ t₀ := Real.rpow_nonneg (hrmin_pos.le.trans hrmin_le) t₀
        have hle_n : ∀ n : ℕ, P_path {ω₀} ≤
            ENNReal.ofReal ((r_max ^ t₀) ^ n * (w_max / W)) := fun n ↦ by
          let p : Fin (n + 1) → V := prefixProj n ω₀
          have hp : IsFiniteGDWalk E p := fun i ↦ hω₀_path i.1
          calc P_path {ω₀}
              ≤ P_path {ω : ℕ → V | prefixProj n ω = p} :=
                measure_mono fun ω hω ↦ by rw [Set.mem_singleton_iff.mp hω]; rfl
            _ = ENNReal.ofReal ((finiteWalkRatio r p) ^ t₀ * w (p (Fin.last n)) / W) := by
                rw [hcyl_eq n p]; simp [hp]
            _ ≤ ENNReal.ofReal ((r_max ^ t₀) ^ n * (w_max / W)) := by
                refine ENNReal.ofReal_le_ofReal ?_
                have hrat_le : finiteWalkRatio r p ≤ r_max ^ n := by
                  rw [finiteWalkRatio_eq_gdPathRatio r ω₀ n]
                  exact (gdPathRatio_pos_and_le hgd.2.2.2.1 (fun a b h ↦ (hbounds a b h).2)
                    hω₀_path n).2
                have hrat_nn : 0 ≤ finiteWalkRatio r p :=
                  Finset.prod_nonneg fun i _ ↦ (hr_pos _ _ (hp i)).le
                have hrpow_le : (finiteWalkRatio r p) ^ t₀ ≤ (r_max ^ t₀) ^ n := by
                  calc (finiteWalkRatio r p) ^ t₀
                      ≤ (r_max ^ n) ^ t₀ := Real.rpow_le_rpow hrat_nn hrat_le ht₀
                    _ = r_max ^ ((n : ℝ) * t₀) :=
                      (Real.rpow_natCast r_max n ▸
                        (Real.rpow_mul (hrmin_pos.le.trans hrmin_le) (n : ℝ) t₀).symm)
                    _ = (r_max ^ t₀) ^ n := by
                      rw [mul_comm, Real.rpow_mul (hrmin_pos.le.trans hrmin_le), Real.rpow_natCast]
                rw [mul_div_assoc]
                exact mul_le_mul hrpow_le (div_le_div_of_nonneg_right (hw_le_max _) hW_pos.le)
                  (div_nonneg (hw_pos _).le hW_pos.le) (pow_nonneg hr_t0_nn n)
        have htend_zero : Tendsto
            (fun n : ℕ ↦ ENNReal.ofReal ((r_max ^ t₀) ^ n * (w_max / W))) atTop (𝓝 0) := by
          rw [← ENNReal.ofReal_zero]
          exact (ENNReal.continuous_ofReal.tendsto 0).comp (by
            simpa only [zero_mul] using
              (tendsto_pow_atTop_nhds_zero_of_lt_one hr_t0_nn hr_t0_lt).mul_const (w_max / W))
        exact nonpos_iff_eq_zero.mp (ge_of_tendsto htend_zero (Eventually.of_forall hle_n))
      have hμV_zero : μ V_cl = 0 := by
        rw [Measure.map_apply_of_aemeasurable haemeas_proj hV_meas]
        refine measure_mono_null (fun ω hω ↦
          if h : IsGDPath E ω then Or.inl ⟨h, hω⟩ else Or.inr h)
          (measure_union_null (measure_mono_null hsub_single hsingle_zero) hpath_ae)
      have hμU_zero : μ U = 0 := nonpos_iff_eq_zero.mp (hμ_le_V.trans_eq hμV_zero)
      simp [hμU_zero]
    · have hed_pos : 0 < Metric.ediam U := pos_iff_ne_zero.mpr hed0
      have hed_ne_top : Metric.ediam U ≠ ⊤ := (hU_ediam.trans_lt ENNReal.ofReal_lt_top).ne
      let d_U : ℝ := (Metric.ediam U).toReal
      have hd_pos : 0 < d_U := ENNReal.toReal_pos hed_pos.ne' hed_ne_top
      have hd_le : d_U ≤ η * r_min := by
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hU_ediam
        rwa [ENNReal.toReal_ofReal (mul_nonneg hη_pos.le hrmin_pos.le)] at this
      have htend_rat : Tendsto (fun k : ℕ ↦ η * gdPathRatio r ω₀ k) atTop (𝓝 0) := by
        have hgeom0 : Tendsto (fun k : ℕ ↦ η * r_max ^ k) atTop (𝓝 0) := by
          simpa only [mul_zero] using
            (tendsto_pow_atTop_nhds_zero_of_lt_one (hrmin_pos.le.trans hrmin_le) hrmax_lt).const_mul
              η
        refine squeeze_zero_norm (fun k ↦ ?_) hgeom0
        have hrat := gdPathRatio_pos_and_le hgd.2.2.2.1 (fun a b h ↦ (hbounds a b h).2) hω₀_path k
        rw [Real.norm_eq_abs, abs_of_pos (mul_pos hη_pos hrat.1)]
        exact mul_le_mul_of_nonneg_left hrat.2 hη_pos.le
      have hex_le : ∃ k : ℕ, η * gdPathRatio r ω₀ k ≤ d_U := by
        obtain ⟨k, hk⟩ := (htend_rat.eventually (gt_mem_nhds hd_pos)).exists
        exact ⟨k, hk.le⟩
      let k₂ := Nat.find hex_le
      have hk₂_spec : η * gdPathRatio r ω₀ k₂ ≤ d_U := Nat.find_spec hex_le
      have hk₂_pos : 1 ≤ k₂ := by
        rcases Nat.eq_zero_or_pos k₂ with hk0 | hkpos
        · exfalso
          have h0 : η * gdPathRatio r ω₀ 0 ≤ d_U := hk0 ▸ hk₂_spec
          rw [gdPathRatio_zero, mul_one] at h0
          linarith [mul_lt_mul_of_pos_left (hrmin_le.trans_lt hrmax_lt) hη_pos]
        · exact hkpos
      obtain ⟨m, hm_eq⟩ : ∃ m : ℕ, m + 1 = k₂ := ⟨k₂ - 1, by omega⟩
      have hm_strict : ∀ i ≤ m, d_U < η * gdPathRatio r ω₀ i := fun i hi ↦
        not_le.mp (Nat.find_min hex_le (by omega))
      have hm_rat_le : gdPathRatio r ω₀ m ≤ d_U / (η * r_min) := by
        refine (le_div_iff₀' (mul_pos hη_pos hrmin_pos)).mpr ?_
        have h1 : η * gdPathRatio r ω₀ (m + 1) ≤ d_U := hm_eq ▸ hk₂_spec
        rw [gdPathRatio_succ] at h1
        have h2 : r_min ≤ r (ω₀ m) (ω₀ (m + 1)) := (hbounds _ _ (hω₀_path m)).1
        have hrat_nn : 0 ≤ gdPathRatio r ω₀ m :=
          Finset.prod_nonneg fun i _ ↦ (hr_pos _ _ (hω₀_path i)).le
        calc η * r_min * gdPathRatio r ω₀ m
            = η * (gdPathRatio r ω₀ m * r_min) := by ring
          _ ≤ η * (gdPathRatio r ω₀ m * r (ω₀ m) (ω₀ (m + 1))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hrat_nn) hη_pos.le
          _ ≤ d_U := h1
      let p₀ : Fin (m + 1) → V := prefixProj m ω₀
      have hp₀_walk : IsFiniteGDWalk E p₀ := fun i ↦ hω₀_path i.1
      have hsub_cyl : {ω : ℕ → V | IsGDPath E ω ∧ gdPathProj r a ω ∈ V_cl} ⊆
          {ω : ℕ → V | prefixProj m ω = p₀} := by
        intro ω ⟨hω_path, hω_mem⟩
        ext i
        change ω i.1 = ω₀ i.1
        by_contra hne_i
        have hex_d : ∃ j : ℕ, ω₀ j ≠ ω j := ⟨i.1, Ne.symm hne_i⟩
        let j₀ := Nat.find hex_d
        have hj₀_le : j₀ ≤ m :=
          (Nat.find_min' hex_d (Ne.symm hne_i)).trans (Nat.lt_succ_iff.mp i.2)
        have hsep_j := hη_sep ω₀ ω j₀ hω₀_path hω_path
          (fun l hl ↦ not_ne_iff.mp (Nat.find_min hex_d hl)) (Nat.find_spec hex_d)
        have hed : edist (gdPathProj r a ω₀) (gdPathProj r a ω) ≤ Metric.ediam V_cl :=
          Metric.edist_le_ediam_of_mem hω₀_mem hω_mem
        rw [hV_ediam, edist_dist] at hed
        have hdist_le_d := (ENNReal.ofReal_le_iff_le_toReal hed_ne_top).mp hed
        linarith [hm_strict j₀ hj₀_le]
      have hμV_le : μ V_cl ≤ P_path {ω : ℕ → V | prefixProj m ω = p₀} := by
        rw [Measure.map_apply_of_aemeasurable haemeas_proj hV_meas]
        calc P_path (gdPathProj r a ⁻¹' V_cl)
            ≤ P_path ({ω : ℕ → V | IsGDPath E ω ∧ gdPathProj r a ω ∈ V_cl} ∪
                {ω : ℕ → V | ¬ IsGDPath E ω}) :=
              measure_mono fun ω hω ↦ if h : IsGDPath E ω then Or.inl ⟨h, hω⟩ else Or.inr h
          _ ≤ P_path {ω : ℕ → V | IsGDPath E ω ∧ gdPathProj r a ω ∈ V_cl} +
                P_path {ω : ℕ → V | ¬ IsGDPath E ω} := measure_union_le _ _
          _ = P_path {ω : ℕ → V | IsGDPath E ω ∧ gdPathProj r a ω ∈ V_cl} := by
                rw [hpath_ae, add_zero]
          _ ≤ P_path {ω : ℕ → V | prefixProj m ω = p₀} := measure_mono hsub_cyl
      calc μ U ≤ μ V_cl := hμ_le_V
        _ ≤ P_path {ω : ℕ → V | prefixProj m ω = p₀} := hμV_le
        _ = ENNReal.ofReal ((finiteWalkRatio r p₀) ^ t₀ * w (p₀ (Fin.last m)) / W) := by
            rw [hcyl_eq m p₀]; simp [hp₀_walk]
        _ ≤ (C_nn : ℝ≥0∞) * Metric.ediam U ^ t₀ := by
            have hd_eq : Metric.ediam U = ENNReal.ofReal d_U :=
              (ENNReal.ofReal_toReal hed_ne_top).symm
            rw [hd_eq, ENNReal.ofReal_rpow_of_nonneg hd_pos.le ht₀,
              show (C_nn : ℝ≥0∞) = ENNReal.ofReal C_real from
                (ENNReal.ofReal_eq_coe_nnreal hC_pos.le).symm,
              ← ENNReal.ofReal_mul hC_pos.le]
            refine ENNReal.ofReal_le_ofReal ?_
            have hrat_nn : 0 ≤ gdPathRatio r ω₀ m :=
              Finset.prod_nonneg fun i _ ↦ (hr_pos _ _ (hω₀_path i)).le
            have hrpow_le : (finiteWalkRatio r p₀) ^ t₀ ≤ d_U ^ t₀ / (η * r_min) ^ t₀ := by
              rw [finiteWalkRatio_eq_gdPathRatio r ω₀ m,
                ← Real.div_rpow hd_pos.le (mul_nonneg hη_pos.le hrmin_pos.le)]
              exact Real.rpow_le_rpow hrat_nn hm_rat_le ht₀
            calc (finiteWalkRatio r p₀) ^ t₀ * w (p₀ (Fin.last m)) / W
                ≤ (d_U ^ t₀ / (η * r_min) ^ t₀) * w_max / W :=
                  div_le_div_of_nonneg_right
                    (mul_le_mul hrpow_le (hw_le_max _) (hw_pos _).le
                      (div_nonneg (Real.rpow_nonneg hd_pos.le t₀)
                        (Real.rpow_nonneg (mul_nonneg hη_pos.le hrmin_pos.le) t₀)))
                    hW_pos.le
              _ = C_real * d_U ^ t₀ := by dsimp [C_real]; ring
  · push Not at hhit
    have hsub_null : gdPathProj r a ⁻¹' V_cl ⊆ {ω : ℕ → V | ¬ IsGDPath E ω} :=
      fun ω hω hpath ↦ hhit ω hpath hω
    have hμV_zero : μ V_cl = 0 := by
      rw [Measure.map_apply_of_aemeasurable haemeas_proj hV_meas]
      exact measure_mono_null hsub_null hpath_ae
    have hμU_zero : μ U = 0 := nonpos_iff_eq_zero.mp (hμ_le_V.trans_eq hμV_zero)
    simp [hμU_zero]

/-- Mauldin–Williams Hausdorff dimension theorem for strongly connected graph-directed
constructions: if $(V, E)$ is strongly connected and $t_0 \ge 0$ satisfies $\Phi(t_0) = 1$, then
$\dim_H(K^*) = t_0$. -/
theorem dimH_gdAttractor_of_isStronglyConnected [Fintype V] [Nonempty V]
    {J : V → Set ℝ} {E : Set (V × V)} {r a : V → V → ℝ}
    (hgd : IsGraphDirectedConstruction J E r a) (hsc : IsStronglyConnectedGraph E)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hphi : gdPhi E r t₀ = 1) :
    dimH (gdAttractor E r a) = ENNReal.ofReal t₀ :=
  le_antisymm
    (dimH_gdAttractor_le_of_isStronglyConnected hgd hsc ht₀ hphi)
    (le_dimH_gdAttractor_of_isStronglyConnected hgd hsc ht₀ hphi)

end StronglyConnectedDimension


end Papers.arxiv_1406_3263
