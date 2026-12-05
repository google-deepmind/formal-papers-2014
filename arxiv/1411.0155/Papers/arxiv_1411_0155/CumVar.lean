module

public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Data.Finset.Sort
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Order.CompleteLattice.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Cumulative Variation of Multifunctions Along a Trajectory

Formalizes Section 2 of R. B. Vinter, *Multifunctions of Bounded Variation* (`arXiv:1411.0155`,
`CC0 1.0`):

1. Finite strictly-increasing partitions `Papers.«arxiv-1411.0155».IntervalPartition` of a
   closed interval `[S, t]`, mesh size `IntervalPartition.mesh`, concatenation, point insertion,
   splitting, common refinement, and uniform partitions with prescribed mesh bound.
2. Trajectory neighborhoods `Papers.«arxiv-1411.0155».trajectoryTube`
   (`\bar{x}([s, t]) + \delta \mathbb{B}`), partition variation sums
   `Papers.«arxiv-1411.0155».partVarSum`, `(\delta, \epsilon)`-perturbed cumulative variation
   `Papers.«arxiv-1411.0155».cumVarEpsDelta`, `\delta`-perturbed cumulative variation
   `Papers.«arxiv-1411.0155».cumVarDelta`, cumulative variation `Papers.«arxiv-1411.0155».cumVar`,
   and bounded variation along `\bar{x}` uniformly over `A`
   (`Papers.«arxiv-1411.0155».HasBoundedVariationAlong`).
3. Elementary monotonicity and increment bounds (`cumVarEpsDelta_monotoneOn`,
   `cumVarDelta_monotoneOn`, `cumVar_monotoneOn`, `cumVar_le_cumVarDelta`,
   `cumVarDelta_le_cumVarEpsDelta`, `hausdorffEDist_le_cumVarEpsDelta_sub`).

Note: Eq. (HD) in Section 1 of the preprint prints `\inf` in place of `\sup`; the standard
Hausdorff distance (`Metric.hausdorffEDist`) is used here in accordance with all proofs in the
paper.

## Main declarations

- `Papers.«arxiv-1411.0155».IntervalPartition`, `IntervalPartition.mesh`,
  `IntervalPartition.concat`, `IntervalPartition.ofFinset`, `IntervalPartition.insertPoint`,
  `IntervalPartition.commonRefinement`, `IntervalPartition.splitLeft`,
  `IntervalPartition.splitRight`
- `Papers.«arxiv-1411.0155».trajectoryTube`, `Papers.«arxiv-1411.0155».partVarSum`
- `Papers.«arxiv-1411.0155».cumVarEpsDelta`, `Papers.«arxiv-1411.0155».cumVarDelta`,
  `Papers.«arxiv-1411.0155».cumVar`
- `Papers.«arxiv-1411.0155».HasBoundedVariationAlong`, `hasBoundedVariationAlong_def`,
  `hasBoundedVariationAlong_iff`
- `cumVarEpsDelta_mono_params`, `cumVarEpsDelta_monotoneOn`, `cumVarDelta_monotoneOn`,
  `cumVar_monotoneOn`, `hausdorffEDist_le_cumVarEpsDelta_sub`

## Source correspondence

- `main.tex` (Section 2, lines 268–373):
  - Eq. (`\ref{eps-delta}`), (`\ref{mesh}`), (`\ref{elementary}`): `cumVarEpsDelta`,
    `IntervalPartition.mesh`, `cumVarEpsDelta_mono_params`.
  - Eq. (`\ref{1.1z}`), (`\ref{1.2z}`): `cumVarDelta`, `cumVar`, `tendsto_cumVarEpsDelta`,
    `tendsto_cumVarDelta`.
  - Definition (`\label{definition}`): `HasBoundedVariationAlong`.
  - Elementary properties (a)–(c) and Eq. (`\ref{basic}`): `cumVarEpsDelta_monotoneOn`,
    `cumVarDelta_monotoneOn`, `cumVar_monotoneOn`, `cumVar_le_cumVarDelta`,
    `cumVarDelta_le_cumVarEpsDelta`, `hausdorffEDist_le_cumVarEpsDelta_sub`.

## Formalization notes

Eq. (1.4) in Section 1, line 198 prints `\inf` instead of `\sup` in the Hausdorff distance
formula; standard `Metric.hausdorffEDist` matches all proofs.
-/

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_1411_0155

/-! ### 1. Finite partitions of closed real intervals -/

public section

/-- A finite strictly increasing partition `t₀ = S < t₁ < ... < tₙ = t` of a closed bounded
interval `[S, t]`. When `S = t`, the unique partition has `n = 0` and a single point `t₀ = S`. -/
@[ext]
structure IntervalPartition (S t : ℝ) where
  /-- Number of subintervals. -/
  n : ℕ
  /-- Partition grid points `t₀ < t₁ < ... < tₙ`. -/
  pts : Fin (n + 1) → ℝ
  /-- Strict monotonicity of the grid points. -/
  strictMono' : StrictMono pts
  /-- Left endpoint equals `S`. -/
  left_eq' : pts 0 = S
  /-- Right endpoint equals `t`. -/
  right_eq' : pts (Fin.last n) = t

namespace IntervalPartition

section Basic

variable {S t : ℝ}

/-- Left endpoint of `T : IntervalPartition S t`. -/
@[simp]
theorem pts_zero (T : IntervalPartition S t) : T.pts 0 = S := T.left_eq'

/-- Right endpoint of `T : IntervalPartition S t`. -/
@[simp]
theorem pts_last (T : IntervalPartition S t) : T.pts (Fin.last T.n) = t := T.right_eq'

/-- Strict monotonicity of `T.pts`. -/
theorem strictMono (T : IntervalPartition S t) : StrictMono T.pts := T.strictMono'

/-- Monotonicity of `T.pts`. -/
theorem monotone (T : IntervalPartition S t) : Monotone T.pts := T.strictMono'.monotone

/-- Every partition forces `S ≤ t`. -/
theorem le (T : IntervalPartition S t) : S ≤ t := by
  simpa only [pts_zero, pts_last] using T.monotone (Fin.zero_le (Fin.last T.n))

/-- Every partition point lies in `Icc S t`. -/
theorem pts_mem_Icc (T : IntervalPartition S t) (i : Fin (T.n + 1)) :
    T.pts i ∈ Icc S t := by
  constructor
  · simpa only [pts_zero] using T.monotone (Fin.zero_le i)
  · simpa only [pts_last] using T.monotone (Fin.le_last i)

/-- Every subinterval step `T.pts i.succ - T.pts i.castSucc` is strictly positive. -/
theorem step_pos (T : IntervalPartition S t) (i : Fin T.n) :
    0 < T.pts i.succ - T.pts i.castSucc :=
  sub_pos.mpr (T.strictMono (Fin.castSucc_lt_succ (i := i)))

/-- Left and right endpoints of the `i`-th subinterval satisfy `pts i.castSucc < pts i.succ`. -/
theorem step_lt (T : IntervalPartition S t) (i : Fin T.n) :
    T.pts i.castSucc < T.pts i.succ :=
  T.strictMono (Fin.castSucc_lt_succ (i := i))

/-- The `Finset` of grid points of `T`. -/
@[expose] def toFinset (T : IntervalPartition S t) : Finset ℝ :=
  Finset.univ.image T.pts

@[simp]
theorem mem_toFinset {T : IntervalPartition S t} {x : ℝ} :
    x ∈ T.toFinset ↔ ∃ i, T.pts i = x := by
  simp [toFinset]

theorem left_mem_toFinset (T : IntervalPartition S t) : S ∈ T.toFinset :=
  mem_toFinset.mpr ⟨0, T.pts_zero⟩

theorem right_mem_toFinset (T : IntervalPartition S t) : t ∈ T.toFinset :=
  mem_toFinset.mpr ⟨Fin.last T.n, T.pts_last⟩

theorem coe_toFinset_subset (T : IntervalPartition S t) : (T.toFinset : Set ℝ) ⊆ Icc S t := by
  intro x hx
  obtain ⟨i, rfl⟩ := mem_toFinset.mp (Finset.mem_coe.mp hx)
  exact T.pts_mem_Icc i

@[simp]
theorem card_toFinset (T : IntervalPartition S t) : T.toFinset.card = T.n + 1 := by
  rw [toFinset, Finset.card_image_of_injective _ T.strictMono.injective, Finset.card_fin]

/-- Two partitions of `[S, t]` with the same set of grid points are equal. -/
theorem eq_of_toFinset_eq {T₁ T₂ : IntervalPartition S t}
    (h : T₁.toFinset = T₂.toFinset) : T₁ = T₂ := by
  have hn : T₁.n = T₂.n := by
    have hc := congrArg Finset.card h
    rw [T₁.card_toFinset, T₂.card_toFinset] at hc
    omega
  cases T₁ with | mk n₁ pts₁ sm₁ l₁ r₁ =>
  cases T₂ with | mk n₂ pts₂ sm₂ l₂ r₂ =>
  dsimp only at hn
  subst hn
  congr 1
  have hrange : ∀ i : Fin (n₁ + 1), pts₁ i ∈ Finset.univ.image pts₂ := by
    intro i
    have hi : pts₁ i ∈ Finset.univ.image pts₁ := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have him : Finset.univ.image pts₁ = Finset.univ.image pts₂ := h
    rwa [← him]
  have hcard2 : (Finset.univ.image pts₂).card = n₁ + 1 := by
    rw [Finset.card_image_of_injective _ sm₂.injective, Finset.card_fin]
  have h₁ : pts₁ = ⇑((Finset.univ.image pts₂).orderEmbOfFin hcard2) :=
    Finset.orderEmbOfFin_unique hcard2 hrange sm₁
  have h₂ : pts₂ = ⇑((Finset.univ.image pts₂).orderEmbOfFin hcard2) :=
    Finset.orderEmbOfFin_unique hcard2 (fun i ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i)) sm₂
  exact h₁.trans h₂.symm

/-- Adjacent grid points of `T` have no element of `T.toFinset` strictly between them. -/
theorem notMem_Ioo_of_adjacent (T : IntervalPartition S t) (i : Fin T.n) {z : ℝ}
    (hz : z ∈ T.toFinset) : ¬ (T.pts i.castSucc < z ∧ z < T.pts i.succ) := by
  rintro ⟨h1, h2⟩
  obtain ⟨j, rfl⟩ := mem_toFinset.mp hz
  have hj1 : i.castSucc < j := T.strictMono.lt_iff_lt.mp h1
  have hj2 : j < i.succ := T.strictMono.lt_iff_lt.mp h2
  rw [Fin.lt_def, Fin.val_castSucc] at hj1
  rw [Fin.lt_def, Fin.val_succ] at hj2
  omega

/-- Mesh diameter `max_i (t_{i+1} - t_i)` of a partition (`0` when `n = 0`). -/
@[expose] def mesh (T : IntervalPartition S t) : ℝ :=
  if h : 0 < T.n then
    Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ fun i : Fin T.n ↦
      T.pts i.succ - T.pts i.castSucc
  else 0

theorem mesh_def (T : IntervalPartition S t) :
    T.mesh = if h : 0 < T.n then
      Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ fun i : Fin T.n ↦
        T.pts i.succ - T.pts i.castSucc
    else 0 := rfl

@[simp]
theorem mesh_eq_zero_of_zero {T : IntervalPartition S t} (hn : T.n = 0) : T.mesh = 0 := by
  simp [mesh, hn]

theorem mesh_nonneg (T : IntervalPartition S t) : 0 ≤ T.mesh := by
  by_cases h : 0 < T.n
  · rw [mesh_def, dite_eq_left h]
    exact le_trans (T.step_pos ⟨0, h⟩).le (Finset.le_sup' (f := fun i : Fin T.n ↦
      T.pts i.succ - T.pts i.castSucc) (Finset.mem_univ ⟨0, h⟩))
  · rw [mesh_def, dite_eq_right h]

theorem step_le_mesh (T : IntervalPartition S t) (i : Fin T.n) :
    T.pts i.succ - T.pts i.castSucc ≤ T.mesh := by
  have h : 0 < T.n := Fin.pos i
  rw [mesh_def, dite_eq_left h]
  exact Finset.le_sup' (f := fun j : Fin T.n ↦ T.pts j.succ - T.pts j.castSucc)
    (Finset.mem_univ i)

theorem mesh_le_iff {T : IntervalPartition S t} {ε : ℝ} (hε : 0 ≤ ε) :
    T.mesh ≤ ε ↔ ∀ i : Fin T.n, T.pts i.succ - T.pts i.castSucc ≤ ε := by
  by_cases h : 0 < T.n
  · rw [mesh_def, dite_eq_left h]
    exact ⟨fun hle i ↦ (Finset.le_sup' (f := fun j : Fin T.n ↦
      T.pts j.succ - T.pts j.castSucc) (Finset.mem_univ i)).trans hle,
      fun hi ↦ Finset.sup'_le _ _ fun i _ ↦ hi i⟩
  · rw [mesh_def, dite_eq_right h]
    exact ⟨fun _ i ↦ absurd (Fin.pos i) h, fun _ ↦ hε⟩

/-- If `T₁.toFinset ⊆ T₂.toFinset`, then `T₂.mesh ≤ T₁.mesh`. -/
theorem mesh_le_of_toFinset_subset {T₁ T₂ : IntervalPartition S t}
    (hsub : T₁.toFinset ⊆ T₂.toFinset) : T₂.mesh ≤ T₁.mesh := by
  rw [mesh_le_iff T₁.mesh_nonneg]
  intro j
  have hlt : T₂.pts j.castSucc < T₂.pts j.succ := T₂.step_lt j
  let S₁ : Finset (Fin (T₁.n + 1)) :=
    Finset.univ.filter fun m : Fin (T₁.n + 1) ↦ T₁.pts m ≤ T₂.pts j.castSucc
  have hS₁ : S₁.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by
    simpa only [pts_zero] using (T₂.pts_mem_Icc j.castSucc).1⟩⟩
  let k : Fin (T₁.n + 1) := S₁.max' hS₁
  have hk_le : T₁.pts k ≤ T₂.pts j.castSucc := (Finset.mem_filter.mp (S₁.max'_mem hS₁)).2
  have hk_lt_last : k < Fin.last T₁.n := by
    rw [← T₁.strictMono.lt_iff_lt, pts_last]
    exact hk_le.trans_lt (hlt.trans_le (T₂.pts_mem_Icc j.succ).2)
  have hk_val_lt : k.1 < T₁.n := by simpa [Fin.lt_def] using hk_lt_last
  let i : Fin T₁.n := ⟨k.1, hk_val_lt⟩
  have hik : i.castSucc = k := Fin.ext rfl
  have hnot : i.succ ∉ S₁ := fun hm ↦
    not_lt_of_ge (S₁.le_max' i.succ hm) (lt_of_eq_of_lt hik.symm (Fin.castSucc_lt_succ (i := i)))
  have hi_gt : T₂.pts j.castSucc < T₁.pts i.succ := by
    by_contra hle
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i.succ, not_lt.mp hle⟩)
  have hi_ge : T₂.pts j.succ ≤ T₁.pts i.succ := by
    by_contra hlt2
    exact T₂.notMem_Ioo_of_adjacent j (hsub (mem_toFinset.mpr ⟨i.succ, rfl⟩))
      ⟨hi_gt, not_le.mp hlt2⟩
  calc T₂.pts j.succ - T₂.pts j.castSucc
      ≤ T₁.pts i.succ - T₁.pts i.castSucc := by linarith [hik ▸ hk_le, hi_ge]
    _ ≤ T₁.mesh := T₁.step_le_mesh i

/-- The trivial zero-step partition of `[S, S]`. -/
@[expose] def trivial (S : ℝ) : IntervalPartition S S where
  n := 0
  pts := fun _ ↦ S
  strictMono' := fun i j hij ↦ absurd hij (by omega)
  left_eq' := rfl
  right_eq' := rfl

@[simp]
theorem trivial_n (S : ℝ) : (trivial S).n = 0 := rfl

@[simp]
theorem mesh_trivial (S : ℝ) : (trivial S).mesh = 0 := by simp [mesh]

/-- The single-step partition `{S, t}` when `S < t`. -/
@[expose] def single {S t : ℝ} (hst : S < t) : IntervalPartition S t where
  n := 1
  pts := ![S, t]
  strictMono' := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  left_eq' := rfl
  right_eq' := rfl

@[simp]
theorem single_n {S t : ℝ} (hst : S < t) : (single hst).n = 1 := rfl

@[simp]
theorem mesh_single {S t : ℝ} (hst : S < t) : (single hst).mesh = t - S := by
  have h1 : 0 < (single hst).n := Nat.one_pos
  rw [mesh_def, dite_eq_left h1]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    have hi0 : i = ⟨0, h1⟩ := Fin.ext (by
      have hi : i.1 < 1 := by simpa [single_n] using i.isLt
      exact Nat.lt_one_iff.mp hi)
    subst hi0
    simp [single]
  · have hmem : (⟨0, h1⟩ : Fin (single hst).n) ∈ Finset.univ := Finset.mem_univ _
    simpa [single] using Finset.le_sup' (f := fun i : Fin (single hst).n ↦
      (single hst).pts i.succ - (single hst).pts i.castSucc) hmem

/-- Uniform partition of `[S, t]` into `N > 0` equal subintervals when `S < t`. -/
@[expose] def uniform {S t : ℝ} (hst : S < t) (N : ℕ) (hN : 0 < N) : IntervalPartition S t where
  n := N
  pts := fun i ↦ if i.1 = N then t else S + (i.1 : ℝ) / N * (t - S)
  strictMono' := fun i j hij ↦ by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hts : 0 < t - S := sub_pos.mpr hst
    have hi : i.1 < N := by omega
    by_cases hj : j.1 = N
    · simp only [Fin.lt_def] at hij
      simp only [hj, ↓reduceIte, hi.ne]
      have hidiv : (i.1 : ℝ) / N < 1 := (div_lt_one hNpos).mpr (by exact_mod_cast hi)
      nlinarith
    · simp only [Fin.lt_def] at hij
      simp only [hi.ne, ↓reduceIte, hj]
      have hcast : (i.1 : ℝ) < j.1 := by exact_mod_cast hij
      gcongr
  left_eq' := by rw [Fin.val_zero, ite_eq_right hN.ne]; simp
  right_eq' := by simp

theorem mesh_uniform {S t : ℝ} (hst : S < t) {N : ℕ} (hN : 0 < N) :
    (uniform hst N hN).mesh = (t - S) / N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hstep : ∀ i : Fin (uniform hst N hN).n,
      (uniform hst N hN).pts i.succ - (uniform hst N hN).pts i.castSucc = (t - S) / N := by
    intro i
    have hi : i.1 < N := i.isLt
    have h1 : (uniform hst N hN).pts i.succ =
        if i.1 + 1 = N then t else S + ((i.1 + 1 : ℕ) : ℝ) / N * (t - S) := rfl
    have h0 : (uniform hst N hN).pts i.castSucc =
        if i.1 = N then t else S + (i.1 : ℝ) / N * (t - S) := rfl
    rw [h1, h0, ite_eq_right hi.ne]
    by_cases hsucc : i.1 + 1 = N
    · rw [ite_eq_left hsucc]
      have hN1 : (i.1 : ℝ) = N - 1 := by
        have : ((i.1 + 1 : ℕ) : ℝ) = N := by exact_mod_cast hsucc
        push_cast at this; linarith
      rw [hN1]
      field_simp
      ring
    · rw [ite_eq_right hsucc]
      push_cast
      field_simp
      ring
  have hnn : 0 ≤ (t - S) / N := div_nonneg (sub_pos.mpr hst).le hNpos.le
  refine le_antisymm ?_ ?_
  · rw [mesh_le_iff hnn]
    exact fun i ↦ (hstep i).le
  · rw [← hstep ⟨0, hN⟩]
    exact (uniform hst N hN).step_le_mesh ⟨0, hN⟩

/-- Existence of a partition of `[S, t]` with mesh at most any prescribed `ε > 0`. -/
theorem exists_mesh_le {S t ε : ℝ} (hst : S ≤ t) (hε : 0 < ε) :
    ∃ T : IntervalPartition S t, T.mesh ≤ ε := by
  rcases hst.eq_or_lt with rfl | hlt
  · exact ⟨trivial S, by simp [hε.le]⟩
  · obtain ⟨N, hN⟩ := exists_nat_gt ((t - S) / ε)
    have hNpos : 0 < N := by
      have : (0 : ℝ) < (t - S) / ε := div_pos (sub_pos.mpr hlt) hε
      exact_mod_cast this.trans hN
    refine ⟨uniform hlt N hNpos, ?_⟩
    rw [mesh_uniform hlt hNpos]
    rw [div_lt_iff₀ hε] at hN
    exact (div_le_iff₀ (Nat.cast_pos.mpr hNpos)).mpr (by linarith)

end Basic

section FinsetAndOps

/-- Build an `IntervalPartition S t` from any finite set `P ⊆ Icc S t` containing `S` and `t`. -/
@[expose] def ofFinset {S t : ℝ} (P : Finset ℝ) (hPsub : (P : Set ℝ) ⊆ Icc S t)
    (hS : S ∈ P) (ht : t ∈ P) : IntervalPartition S t where
  n := P.card - 1
  pts := fun i ↦ P.orderEmbOfFin (Nat.sub_add_cancel (Finset.card_pos.mpr ⟨S, hS⟩)).symm i
  strictMono' := fun _ _ hij ↦
    (P.orderEmbOfFin (Nat.sub_add_cancel (Finset.card_pos.mpr ⟨S, hS⟩)).symm).strictMono hij
  left_eq' := by
    have hcard : P.card = (P.card - 1) + 1 :=
      (Nat.sub_add_cancel (Finset.card_pos.mpr ⟨S, hS⟩)).symm
    have hne : P.Nonempty := ⟨S, hS⟩
    have hpos : 0 < P.card - 1 + 1 := by omega
    calc (P.orderEmbOfFin hcard) 0 = P.min' hne := P.orderEmbOfFin_zero hcard hpos
      _ = S := le_antisymm (P.min'_le S hS) (hPsub (P.min'_mem hne)).1
  right_eq' := by
    have hcard : P.card = (P.card - 1) + 1 :=
      (Nat.sub_add_cancel (Finset.card_pos.mpr ⟨S, hS⟩)).symm
    have hne : P.Nonempty := ⟨t, ht⟩
    have hpos : 0 < P.card - 1 + 1 := by omega
    calc (P.orderEmbOfFin hcard) (Fin.last (P.card - 1)) = P.max' hne :=
          P.orderEmbOfFin_last hcard hpos
      _ = t := le_antisymm (hPsub (P.max'_mem hne)).2 (P.le_max' t ht)

@[simp]
theorem toFinset_ofFinset {S t : ℝ} (P : Finset ℝ) (hPsub : (P : Set ℝ) ⊆ Icc S t)
    (hS : S ∈ P) (ht : t ∈ P) : (ofFinset P hPsub hS ht).toFinset = P := by
  have hcard : P.card = (P.card - 1) + 1 :=
    (Nat.sub_add_cancel (Finset.card_pos.mpr ⟨S, hS⟩)).symm
  ext x
  simp only [mem_toFinset, ofFinset]
  constructor
  · rintro ⟨i, rfl⟩
    exact Finset.orderEmbOfFin_mem P hcard i
  · intro hx
    have : x ∈ Set.range (P.orderEmbOfFin hcard) := by
      rw [Finset.range_orderEmbOfFin]
      exact hx
    simpa only [mem_range] using this

/-- Insert an extra grid point `c ∈ Icc S t` into `T`. -/
@[expose] def insertPoint {S t : ℝ} (T : IntervalPartition S t) {c : ℝ} (hc : c ∈ Icc S t) :
    IntervalPartition S t :=
  ofFinset (insert c T.toFinset)
    (by
      intro x hx
      simp only [Finset.coe_insert, mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact hc
      · exact T.coe_toFinset_subset hx)
    (Finset.mem_insert_of_mem T.left_mem_toFinset)
    (Finset.mem_insert_of_mem T.right_mem_toFinset)

@[simp]
theorem toFinset_insertPoint {S t : ℝ} (T : IntervalPartition S t) {c : ℝ} (hc : c ∈ Icc S t) :
    (T.insertPoint hc).toFinset = insert c T.toFinset :=
  toFinset_ofFinset _ _ _ _

theorem mesh_insertPoint_le {S t : ℝ} (T : IntervalPartition S t) {c : ℝ} (hc : c ∈ Icc S t) :
    (T.insertPoint hc).mesh ≤ T.mesh :=
  mesh_le_of_toFinset_subset (by simp)

/-- Common refinement of two partitions of `[S, t]`. -/
@[expose] def commonRefinement {S t : ℝ} (T₁ T₂ : IntervalPartition S t) : IntervalPartition S t :=
  ofFinset (T₁.toFinset ∪ T₂.toFinset)
    (by
      intro x hx
      simp only [Finset.coe_union, mem_union, Finset.mem_coe] at hx
      rcases hx with hx | hx
      · exact T₁.coe_toFinset_subset hx
      · exact T₂.coe_toFinset_subset hx)
    (Finset.mem_union_left _ T₁.left_mem_toFinset)
    (Finset.mem_union_left _ T₁.right_mem_toFinset)

@[simp]
theorem toFinset_commonRefinement {S t : ℝ} (T₁ T₂ : IntervalPartition S t) :
    (T₁.commonRefinement T₂).toFinset = T₁.toFinset ∪ T₂.toFinset :=
  toFinset_ofFinset _ _ _ _

theorem mesh_commonRefinement_le_left {S t : ℝ} (T₁ T₂ : IntervalPartition S t) :
    (T₁.commonRefinement T₂).mesh ≤ T₁.mesh :=
  mesh_le_of_toFinset_subset (by simp)

theorem mesh_commonRefinement_le_right {S t : ℝ} (T₁ T₂ : IntervalPartition S t) :
    (T₁.commonRefinement T₂).mesh ≤ T₂.mesh :=
  mesh_le_of_toFinset_subset (by simp)

/-- Concatenate `T₁ : IntervalPartition S s` and `T₂ : IntervalPartition s t`. -/
@[expose] def concat {S s t : ℝ} (T₁ : IntervalPartition S s) (T₂ : IntervalPartition s t) :
    IntervalPartition S t where
  n := T₁.n + T₂.n
  pts := fun k ↦ if h : k.1 ≤ T₁.n then T₁.pts ⟨k.1, Nat.lt_succ_of_le h⟩
    else T₂.pts ⟨k.1 - T₁.n, by omega⟩
  strictMono' := fun i j hij ↦ by
    have hij' : i.1 < j.1 := hij
    by_cases hi : i.1 ≤ T₁.n
    · by_cases hj : j.1 ≤ T₁.n
      · simp only [dite_eq_left hi, dite_eq_left hj]
        exact T₁.strictMono (Fin.mk_lt_mk.mpr hij')
      · simp only [dite_eq_left hi, dite_eq_right hj]
        have hj' : T₁.n < j.1 := Nat.lt_of_not_le hj
        have h1 : T₁.pts ⟨i.1, Nat.lt_succ_of_le hi⟩ ≤ s := by
          simpa only [pts_last] using T₁.monotone (show ⟨i.1, _⟩ ≤ Fin.last T₁.n by
            simp only [Fin.le_def, Fin.val_last]; exact hi)
        have h2 : s < T₂.pts ⟨j.1 - T₁.n, by omega⟩ := by
          simpa only [pts_zero] using T₂.strictMono (show (0 : Fin (T₂.n + 1)) <
            ⟨j.1 - T₁.n, by omega⟩ by simp only [Fin.lt_def, Fin.val_zero]; omega)
        exact lt_of_le_of_lt h1 h2
    · have hj : ¬ j.1 ≤ T₁.n := fun h ↦ hi (le_trans (le_of_lt hij') h)
      have hi' : T₁.n < i.1 := Nat.lt_of_not_le hi
      simp only [dite_eq_right hi, dite_eq_right hj]
      exact T₂.strictMono (Fin.mk_lt_mk.mpr (by omega))
  left_eq' := by simp
  right_eq' := by
    by_cases h2 : T₂.n = 0
    · have hle : T₁.n + T₂.n ≤ T₁.n := by omega
      simp only [Fin.val_last, dite_eq_left hle]
      have hlast0 : Fin.last T₂.n = 0 := Fin.ext (by simp [h2])
      have hst : s = t :=
        (T₂.pts_zero.symm.trans (congrArg T₂.pts hlast0.symm)).trans T₂.pts_last
      have hlast1 : (⟨T₁.n + T₂.n, Nat.lt_succ_of_le hle⟩ : Fin (T₁.n + 1)) = Fin.last T₁.n :=
        Fin.ext (by simp [h2])
      rw [hlast1]
      exact T₁.pts_last.trans hst
    · have hnot : ¬ T₁.n + T₂.n ≤ T₁.n := by omega
      simp only [Fin.val_last, dite_eq_right hnot]
      have hlast2 : (⟨T₁.n + T₂.n - T₁.n, by omega⟩ : Fin (T₂.n + 1)) = Fin.last T₂.n :=
        Fin.ext (by simp)
      rw [hlast2]
      exact T₂.pts_last

@[simp]
theorem concat_n {S s t : ℝ} (T₁ : IntervalPartition S s) (T₂ : IntervalPartition s t) :
    (T₁.concat T₂).n = T₁.n + T₂.n := rfl

theorem concat_pts_castAdd {S s t : ℝ} (T₁ : IntervalPartition S s) (T₂ : IntervalPartition s t)
    (i : Fin T₁.n) :
    (T₁.concat T₂).pts (Fin.castAdd T₂.n i).castSucc = T₁.pts i.castSucc ∧
      (T₁.concat T₂).pts (Fin.castAdd T₂.n i).succ = T₁.pts i.succ := by
  have h1 : i.1 ≤ T₁.n := le_of_lt i.isLt
  have h2 : i.1 + 1 ≤ T₁.n := i.isLt
  simp only [concat, Fin.val_castSucc, Fin.val_castAdd, Fin.val_succ,
    dite_eq_left h1, dite_eq_left h2]
  exact ⟨rfl, rfl⟩

theorem concat_pts_natAdd {S s t : ℝ} (T₁ : IntervalPartition S s) (T₂ : IntervalPartition s t)
    (j : Fin T₂.n) :
    (T₁.concat T₂).pts (Fin.natAdd T₁.n j).castSucc = T₂.pts j.castSucc ∧
      (T₁.concat T₂).pts (Fin.natAdd T₁.n j).succ = T₂.pts j.succ := by
  have hnot2 : ¬ T₁.n + j.1 + 1 ≤ T₁.n := by omega
  constructor
  · by_cases hj : j.1 = 0
    · have hle : T₁.n + j.1 ≤ T₁.n := by omega
      simp only [concat, Fin.val_castSucc, Fin.val_natAdd, dite_eq_left hle]
      have hlast : (⟨T₁.n + j.1, Nat.lt_succ_of_le hle⟩ : Fin (T₁.n + 1)) = Fin.last T₁.n :=
        Fin.ext (by simp [hj])
      have hj0 : j.castSucc = 0 := Fin.ext (by simp [hj])
      rw [hlast, hj0, T₁.pts_last, T₂.pts_zero]
    · have hnot1 : ¬ T₁.n + j.1 ≤ T₁.n := by omega
      simp only [concat, Fin.val_castSucc, Fin.val_natAdd, dite_eq_right hnot1]
      have hidx : (⟨T₁.n + j.1 - T₁.n, by omega⟩ : Fin (T₂.n + 1)) = j.castSucc :=
        Fin.ext (by simp)
      rw [hidx]
  · simp only [concat, Fin.val_succ, Fin.val_natAdd, dite_eq_right hnot2]
    have hidx : (⟨T₁.n + j.1 + 1 - T₁.n, by omega⟩ : Fin (T₂.n + 1)) = j.succ :=
      Fin.ext (by simp [Fin.val_succ]; omega)
    rw [hidx]

theorem mesh_concat_le {S s t : ℝ} (T₁ : IntervalPartition S s) (T₂ : IntervalPartition s t) :
    (T₁.concat T₂).mesh ≤ max T₁.mesh T₂.mesh := by
  rw [mesh_le_iff (le_max_of_le_left T₁.mesh_nonneg)]
  intro k
  let k' : Fin (T₁.n + T₂.n) := k
  change (T₁.concat T₂).pts k'.succ - (T₁.concat T₂).pts k'.castSucc ≤ max T₁.mesh T₂.mesh
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k'
  · obtain ⟨h1, h2⟩ := concat_pts_castAdd T₁ T₂ i
    rw [h1, h2]
    exact le_max_of_le_left (T₁.step_le_mesh i)
  · obtain ⟨h1, h2⟩ := concat_pts_natAdd T₁ T₂ j
    rw [h1, h2]
    exact le_max_of_le_right (T₂.step_le_mesh j)

@[simp]
theorem toFinset_concat {S s t : ℝ} (T₁ : IntervalPartition S s) (T₂ : IntervalPartition s t) :
    (T₁.concat T₂).toFinset = T₁.toFinset ∪ T₂.toFinset := by
  ext x
  simp only [mem_toFinset, Finset.mem_union]
  constructor
  · rintro ⟨k, rfl⟩
    have hk_lt : k.1 < T₁.n + T₂.n + 1 := k.isLt
    by_cases hk : k.1 ≤ T₁.n
    · left
      refine ⟨⟨k.1, Nat.lt_succ_of_le hk⟩, ?_⟩
      simp [concat, hk]
    · right
      refine ⟨⟨k.1 - T₁.n, by omega⟩, ?_⟩
      simp [concat, hk]
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · have hi_lt : i.1 < T₁.n + 1 := i.isLt
      refine ⟨⟨i.1, by change i.1 < T₁.n + T₂.n + 1; omega⟩, ?_⟩
      have hi : i.1 ≤ T₁.n := Nat.le_of_lt_succ i.isLt
      simp [concat, hi]
    · have hj_lt : j.1 < T₂.n + 1 := j.isLt
      by_cases hj : j.1 = 0
      · refine ⟨⟨T₁.n, Nat.lt_succ_of_le (Nat.le_add_right T₁.n T₂.n)⟩, ?_⟩
        simp only [concat, le_refl, ↓reduceDIte]
        have hj0 : j = 0 := Fin.ext hj
        rw [hj0, T₂.pts_zero]
        exact T₁.pts_last
      · refine ⟨⟨T₁.n + j.1, Nat.add_assoc T₁.n T₂.n 1 ▸ Nat.add_lt_add_left j.isLt T₁.n⟩, ?_⟩
        have hnot : ¬ T₁.n + j.1 ≤ T₁.n := by omega
        simp [concat, hnot]

/-- Split `T : IntervalPartition S t` at a grid point `s ∈ T.toFinset` into left and right
sub-partitions whose concatenation equals `T`. -/
@[expose] def splitLeft {S t : ℝ} (T : IntervalPartition S t) {s : ℝ} (hs : s ∈ T.toFinset) :
    IntervalPartition S s :=
  ofFinset (T.toFinset.filter (· ≤ s))
    (fun _ hx ↦ by
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx
      exact ⟨(T.coe_toFinset_subset hx.1).1, hx.2⟩)
    (Finset.mem_filter.mpr ⟨T.left_mem_toFinset, (T.coe_toFinset_subset hs).1⟩)
    (Finset.mem_filter.mpr ⟨hs, le_rfl⟩)

/-- Right half of splitting `T : IntervalPartition S t` at a grid point `s ∈ T.toFinset`. -/
@[expose] def splitRight {S t : ℝ} (T : IntervalPartition S t) {s : ℝ} (hs : s ∈ T.toFinset) :
    IntervalPartition s t :=
  ofFinset (T.toFinset.filter (s ≤ ·))
    (fun _ hx ↦ by
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx
      exact ⟨hx.2, (T.coe_toFinset_subset hx.1).2⟩)
    (Finset.mem_filter.mpr ⟨hs, le_rfl⟩)
    (Finset.mem_filter.mpr ⟨T.right_mem_toFinset, (T.coe_toFinset_subset hs).2⟩)

@[simp]
theorem toFinset_splitLeft {S t : ℝ} (T : IntervalPartition S t) {s : ℝ} (hs : s ∈ T.toFinset) :
    (T.splitLeft hs).toFinset = T.toFinset.filter (· ≤ s) :=
  toFinset_ofFinset _ _ _ _

@[simp]
theorem toFinset_splitRight {S t : ℝ} (T : IntervalPartition S t) {s : ℝ} (hs : s ∈ T.toFinset) :
    (T.splitRight hs).toFinset = T.toFinset.filter (s ≤ ·) :=
  toFinset_ofFinset _ _ _ _

theorem concat_splitLeft_splitRight {S t : ℝ} (T : IntervalPartition S t) {s : ℝ}
    (hs : s ∈ T.toFinset) :
    (T.splitLeft hs).concat (T.splitRight hs) = T := by
  apply eq_of_toFinset_eq
  rw [toFinset_concat, toFinset_splitLeft, toFinset_splitRight]
  ext x
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  · intro hx
    rcases le_total x s with h | h
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩

theorem mesh_splitLeft_le {S t : ℝ} (T : IntervalPartition S t) {s : ℝ} (hs : s ∈ T.toFinset) :
    (T.splitLeft hs).mesh ≤ T.mesh := by
  rw [mesh_le_iff T.mesh_nonneg]
  intro j
  have hj1 : (T.splitLeft hs).pts j.castSucc ∈ T.toFinset := by
    have hm : (T.splitLeft hs).pts j.castSucc ∈ (T.splitLeft hs).toFinset :=
      mem_toFinset.mpr ⟨j.castSucc, rfl⟩
    rw [toFinset_splitLeft] at hm
    exact (Finset.mem_filter.mp hm).1
  have hj2 : (T.splitLeft hs).pts j.succ ∈ T.toFinset := by
    have hm : (T.splitLeft hs).pts j.succ ∈ (T.splitLeft hs).toFinset :=
      mem_toFinset.mpr ⟨j.succ, rfl⟩
    rw [toFinset_splitLeft] at hm
    exact (Finset.mem_filter.mp hm).1
  obtain ⟨i₁, hi₁⟩ := mem_toFinset.mp hj1
  obtain ⟨i₂, hi₂⟩ := mem_toFinset.mp hj2
  have hlt : i₁ < i₂ := T.strictMono.lt_iff_lt.mp (hi₁.symm ▸ hi₂.symm ▸ (T.splitLeft hs).step_lt j)
  have hadj : i₂.1 = i₁.1 + 1 := by
    by_contra hne
    have hx_mem : T.pts ⟨i₁.1 + 1, by omega⟩ ∈ (T.splitLeft hs).toFinset := by
      rw [toFinset_splitLeft, Finset.mem_filter]
      refine ⟨mem_toFinset.mpr ⟨_, rfl⟩, ?_⟩
      have hle_j : T.pts ⟨i₁.1 + 1, by omega⟩ ≤ (T.splitLeft hs).pts j.succ := by
        rw [← hi₂]
        exact T.monotone (by simp [Fin.le_def]; omega)
      exact hle_j.trans ((T.splitLeft hs).pts_mem_Icc j.succ).2
    exact (T.splitLeft hs).notMem_Ioo_of_adjacent j hx_mem ⟨
      hi₁ ▸ T.strictMono (by simp [Fin.lt_def]),
      hi₂ ▸ T.strictMono (by simp [Fin.lt_def]; omega)⟩
  let i : Fin T.n := ⟨i₁.1, by omega⟩
  have hleft : T.pts i.castSucc = (T.splitLeft hs).pts j.castSucc := hi₁
  have hright : T.pts i.succ = (T.splitLeft hs).pts j.succ := by
    rw [← hi₂]; congr 1; ext; simp [i, hadj]
  rw [← hleft, ← hright]
  exact T.step_le_mesh i

theorem mesh_splitRight_le {S t : ℝ} (T : IntervalPartition S t) {s : ℝ} (hs : s ∈ T.toFinset) :
    (T.splitRight hs).mesh ≤ T.mesh := by
  rw [mesh_le_iff T.mesh_nonneg]
  intro j
  have hj1 : (T.splitRight hs).pts j.castSucc ∈ T.toFinset := by
    have hm : (T.splitRight hs).pts j.castSucc ∈ (T.splitRight hs).toFinset :=
      mem_toFinset.mpr ⟨j.castSucc, rfl⟩
    rw [toFinset_splitRight] at hm
    exact (Finset.mem_filter.mp hm).1
  have hj2 : (T.splitRight hs).pts j.succ ∈ T.toFinset := by
    have hm : (T.splitRight hs).pts j.succ ∈ (T.splitRight hs).toFinset :=
      mem_toFinset.mpr ⟨j.succ, rfl⟩
    rw [toFinset_splitRight] at hm
    exact (Finset.mem_filter.mp hm).1
  obtain ⟨i₁, hi₁⟩ := mem_toFinset.mp hj1
  obtain ⟨i₂, hi₂⟩ := mem_toFinset.mp hj2
  have hlt : i₁ < i₂ :=
    T.strictMono.lt_iff_lt.mp (hi₁.symm ▸ hi₂.symm ▸ (T.splitRight hs).step_lt j)
  have hadj : i₂.1 = i₁.1 + 1 := by
    by_contra hne
    have hx_mem : T.pts ⟨i₁.1 + 1, by omega⟩ ∈ (T.splitRight hs).toFinset := by
      rw [toFinset_splitRight, Finset.mem_filter]
      refine ⟨mem_toFinset.mpr ⟨_, rfl⟩, ?_⟩
      have hge_j : (T.splitRight hs).pts j.castSucc ≤ T.pts ⟨i₁.1 + 1, by omega⟩ := by
        rw [← hi₁]
        exact T.monotone (by simp [Fin.le_def])
      exact ((T.splitRight hs).pts_mem_Icc j.castSucc).1.trans hge_j
    exact (T.splitRight hs).notMem_Ioo_of_adjacent j hx_mem ⟨
      hi₁ ▸ T.strictMono (by simp [Fin.lt_def]),
      hi₂ ▸ T.strictMono (by simp [Fin.lt_def]; omega)⟩
  let i : Fin T.n := ⟨i₁.1, by omega⟩
  have hleft : T.pts i.castSucc = (T.splitRight hs).pts j.castSucc := hi₁
  have hright : T.pts i.succ = (T.splitRight hs).pts j.succ := by
    rw [← hi₂]; congr 1; ext; simp [i, hadj]
  rw [← hleft, ← hright]
  exact T.step_le_mesh i

end FinsetAndOps

end IntervalPartition

end

public section

/-! ### 2. Trajectory neighborhoods and cumulative variation functions -/

section TrajectoryTube

variable {X : Type*} [PseudoMetricSpace X]

/-- The `δ`-neighborhood `x̄([a, b]) + δ B` of the trajectory image `x̄([a, b])`. -/
def trajectoryTube (xBar : ℝ → X) (a b δ : ℝ) : Set X :=
  ⋃ s ∈ Icc a b, Metric.closedBall (xBar s) δ

theorem trajectoryTube_def (xBar : ℝ → X) (a b δ : ℝ) :
    trajectoryTube xBar a b δ = ⋃ s ∈ Icc a b, Metric.closedBall (xBar s) δ := by
  rw [trajectoryTube]

@[simp]
theorem mem_trajectoryTube {xBar : ℝ → X} {a b δ : ℝ} {x : X} :
    x ∈ trajectoryTube xBar a b δ ↔ ∃ s ∈ Icc a b, x ∈ Metric.closedBall (xBar s) δ := by
  simp [trajectoryTube]

theorem trajectoryTube_mono_interval (xBar : ℝ → X) {a₁ b₁ a₂ b₂ : ℝ} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂)
    (δ : ℝ) : trajectoryTube xBar a₁ b₁ δ ⊆ trajectoryTube xBar a₂ b₂ δ := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ := mem_trajectoryTube.mp hx
  exact mem_trajectoryTube.mpr ⟨s, Icc_subset_Icc ha hb hs, hxs⟩

theorem trajectoryTube_mono_radius (xBar : ℝ → X) (a b : ℝ) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    trajectoryTube xBar a b δ₁ ⊆ trajectoryTube xBar a b δ₂ := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ := mem_trajectoryTube.mp hx
  exact mem_trajectoryTube.mpr ⟨s, hs, Metric.closedBall_subset_closedBall hδ hxs⟩

@[simp]
theorem trajectoryTube_self (xBar : ℝ → X) (t δ : ℝ) :
    trajectoryTube xBar t t δ = Metric.closedBall (xBar t) δ := by
  ext x
  simp

theorem closedBall_subset_trajectoryTube {xBar : ℝ → X} {a b τ : ℝ} (hτ : τ ∈ Icc a b) (δ : ℝ) :
    Metric.closedBall (xBar τ) δ ⊆ trajectoryTube xBar a b δ :=
  fun _ hx ↦ mem_trajectoryTube.mpr ⟨τ, hτ, hx⟩

theorem trajectoryTube_eq_image_add_closedBall {E : Type*} [NormedAddCommGroup E]
    (xBar : ℝ → E) (a b δ : ℝ) :
    trajectoryTube xBar a b δ = (xBar '' Icc a b) + Metric.closedBall 0 δ := by
  ext x
  simp only [mem_trajectoryTube, Set.mem_add, Set.mem_image, Metric.mem_closedBall, dist_zero_right]
  constructor
  · rintro ⟨s, hs, hxs⟩
    exact ⟨xBar s, ⟨s, hs, rfl⟩, x - xBar s, by simpa [dist_eq_norm, norm_sub_rev] using hxs,
      add_sub_cancel _ _⟩
  · rintro ⟨_, ⟨s, hs, rfl⟩, v, hv, rfl⟩
    refine ⟨s, hs, ?_⟩
    simpa [dist_eq_norm, add_sub_cancel_left] using hv

end TrajectoryTube

section MonotoneLimitHelpers

private lemma tendsto_iInf_Ioi_of_monotoneOn {f : ℝ → ℝ≥0∞}
    (hf : MonotoneOn f (Ioi 0)) :
    Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (⨅ r ∈ Ioi (0 : ℝ), f r)) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact ha.trans_le (iInf₂_le r hr)
  · simp only [iInf_lt_iff, mem_Ioi, exists_prop] at hb
    obtain ⟨r₀, hr₀, hfr₀⟩ := hb
    filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
    exact (hf hr.1 hr₀ hr.2.le).trans_lt hfr₀

end MonotoneLimitHelpers

section CumVarDefs

variable {X P V : Type*} [PseudoMetricSpace X] [PseudoEMetricSpace V]

/-- For a partition `T = {t₀ = S, ..., tₙ = t}` of `[S, t]`, the variation sum
`I^δ(T) = ∑ i, sup { d_H(F(t_{i+1}, x, a), F(t_i, x, a)) | x ∈ x̄([t_i, t_{i+1}]) + δ B, a ∈ A }`.
-/
def partVarSum (F : ℝ → X → P → Set V) (xBar : ℝ → X) (A : Set P) (δ : ℝ)
    {S t : ℝ} (T : IntervalPartition S t) : ℝ≥0∞ :=
  ∑ i : Fin T.n,
    ⨆ x ∈ trajectoryTube xBar (T.pts i.castSucc) (T.pts i.succ) δ,
      ⨆ a ∈ A, Metric.hausdorffEDist (F (T.pts i.succ) x a) (F (T.pts i.castSucc) x a)

theorem partVarSum_def (F : ℝ → X → P → Set V) (xBar : ℝ → X) (A : Set P) (δ : ℝ)
    {S t : ℝ} (T : IntervalPartition S t) :
    partVarSum F xBar A δ T = ∑ i : Fin T.n,
      ⨆ x ∈ trajectoryTube xBar (T.pts i.castSucc) (T.pts i.succ) δ,
        ⨆ a ∈ A, Metric.hausdorffEDist (F (T.pts i.succ) x a) (F (T.pts i.castSucc) x a) := by
  rw [partVarSum]

@[simp]
theorem partVarSum_trivial (F : ℝ → X → P → Set V) (xBar : ℝ → X) (A : Set P) (δ S : ℝ) :
    partVarSum F xBar A δ (IntervalPartition.trivial S) = 0 := by
  simp [partVarSum]

@[simp]
theorem partVarSum_single (F : ℝ → X → P → Set V) (xBar : ℝ → X) (A : Set P) (δ : ℝ)
    {S t : ℝ} (hst : S < t) :
    partVarSum F xBar A δ (IntervalPartition.single hst) =
      ⨆ x ∈ trajectoryTube xBar S t δ, ⨆ a ∈ A, Metric.hausdorffEDist (F t x a) (F S x a) := by
  rw [partVarSum_def]
  change (∑ i : Fin 1, _) = _
  rw [Fin.sum_univ_one]
  simp only [IntervalPartition.single, Fin.castSucc_zero, Fin.succ_zero_eq_one,
    Matrix.cons_val_zero, Matrix.cons_val_one]

theorem partVarSum_mono {F : ℝ → X → P → Set V} {xBar : ℝ → X}
    {A₁ A₂ : Set P} (hA : A₁ ⊆ A₂) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂)
    {S t : ℝ} (T : IntervalPartition S t) :
    partVarSum F xBar A₁ δ₁ T ≤ partVarSum F xBar A₂ δ₂ T := by
  refine Finset.sum_le_sum fun i _ ↦ ?_
  refine iSup₂_le fun x hx ↦ ?_
  refine le_iSup₂_of_le x (trajectoryTube_mono_radius xBar _ _ hδ hx) ?_
  exact iSup₂_le fun a ha ↦ le_iSup₂_of_le a (hA ha) le_rfl

theorem partVarSum_concat (F : ℝ → X → P → Set V) (xBar : ℝ → X) (A : Set P) (δ : ℝ)
    {S s t : ℝ} (T₁ : IntervalPartition S s) (T₂ : IntervalPartition s t) :
    partVarSum F xBar A δ (T₁.concat T₂) =
      partVarSum F xBar A δ T₁ + partVarSum F xBar A δ T₂ := by
  rw [partVarSum_def, partVarSum_def, partVarSum_def]
  change (∑ i : Fin (T₁.n + T₂.n),
    ⨆ x ∈ trajectoryTube xBar ((T₁.concat T₂).pts i.castSucc) ((T₁.concat T₂).pts i.succ) δ,
      ⨆ a ∈ A, Metric.hausdorffEDist
        (F ((T₁.concat T₂).pts i.succ) x a) (F ((T₁.concat T₂).pts i.castSucc) x a)) = _
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    obtain ⟨h1, h2⟩ := IntervalPartition.concat_pts_castAdd T₁ T₂ i
    rw [h1, h2]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    obtain ⟨h1, h2⟩ := IntervalPartition.concat_pts_natAdd T₁ T₂ j
    rw [h1, h2]

theorem partVarSum_split (F : ℝ → X → P → Set V) (xBar : ℝ → X) (A : Set P) (δ : ℝ)
    {S t : ℝ} (T : IntervalPartition S t) {s : ℝ} (hs : s ∈ T.toFinset) :
    partVarSum F xBar A δ T =
      partVarSum F xBar A δ (T.splitLeft hs) + partVarSum F xBar A δ (T.splitRight hs) := by
  conv_lhs => rw [← T.concat_splitLeft_splitRight hs]
  exact partVarSum_concat F xBar A δ (T.splitLeft hs) (T.splitRight hs)

/-- The `(δ, ε)`-perturbed cumulative variation `η^δ_ε(t)` of `F` along `x̄` uniformly over `A`
on `[S, t]` (`0` if `t ≤ S`). -/
def cumVarEpsDelta (F : ℝ → X → P → Set V) (xBar : ℝ → X) (A : Set P)
    (S δ ε t : ℝ) : ℝ≥0∞ :=
  if t ≤ S then 0 else ⨆ (T : IntervalPartition S t) (_ : T.mesh ≤ ε), partVarSum F xBar A δ T

theorem cumVarEpsDelta_def (F : ℝ → X → P → Set V) (xBar : ℝ → X) (A : Set P)
    (S δ ε t : ℝ) :
    cumVarEpsDelta F xBar A S δ ε t =
      if t ≤ S then 0 else
        ⨆ (T : IntervalPartition S t) (_ : T.mesh ≤ ε), partVarSum F xBar A δ T := by
  rw [cumVarEpsDelta]

@[simp]
theorem cumVarEpsDelta_of_le (F : ℝ → X → P → Set V) (xBar : ℝ → X) (A : Set P)
    (S δ ε : ℝ) {t : ℝ} (hts : t ≤ S) :
    cumVarEpsDelta F xBar A S δ ε t = 0 := by
  simp [cumVarEpsDelta, hts]

theorem cumVarEpsDelta_self (F : ℝ → X → P → Set V) (xBar : ℝ → X) (A : Set P)
    (S δ ε : ℝ) : cumVarEpsDelta F xBar A S δ ε S = 0 :=
  cumVarEpsDelta_of_le F xBar A S δ ε le_rfl

theorem cumVarEpsDelta_eq_iSup_of_lt (F : ℝ → X → P → Set V) (xBar : ℝ → X) (A : Set P)
    {S t : ℝ} (hSt : S < t) (δ ε : ℝ) :
    cumVarEpsDelta F xBar A S δ ε t =
      ⨆ (T : IntervalPartition S t) (_ : T.mesh ≤ ε), partVarSum F xBar A δ T := by
  simp [cumVarEpsDelta, not_le_of_gt hSt]

theorem partVarSum_le_cumVarEpsDelta {F : ℝ → X → P → Set V} {xBar : ℝ → X} {A : Set P}
    {S t : ℝ} (T : IntervalPartition S t) {δ ε : ℝ} (hmesh : T.mesh ≤ ε) :
    partVarSum F xBar A δ T ≤ cumVarEpsDelta F xBar A S δ ε t := by
  rcases T.le.eq_or_lt with rfl | hlt
  · have hn : T.n = 0 := by
      by_contra hpos
      have h0 : 0 < T.n := Nat.pos_of_ne_zero hpos
      have hlt0 := T.strictMono (show (0 : Fin (T.n + 1)) < Fin.last T.n by
        simp [Fin.lt_def, h0])
      rw [T.pts_zero, T.pts_last] at hlt0
      exact lt_irrefl _ hlt0
    have htriv : T = IntervalPartition.trivial _ := by
      apply IntervalPartition.eq_of_toFinset_eq
      ext x
      simp only [IntervalPartition.mem_toFinset, IntervalPartition.trivial]
      constructor
      · rintro ⟨i, rfl⟩
        have hmem := T.pts_mem_Icc i
        have hxeq : T.pts i = T.pts 0 := by linarith [T.pts_zero, T.pts_last, hmem.1, hmem.2]
        exact ⟨0, by simpa [T.pts_zero] using hxeq.symm⟩
      · rintro ⟨i, rfl⟩
        exact ⟨0, T.pts_zero⟩
    subst htriv
    simp
  · rw [cumVarEpsDelta_eq_iSup_of_lt _ _ _ hlt]
    exact le_iSup₂_of_le T hmesh le_rfl

/-- Monotonicity of `(δ, ε)`-perturbed cumulative variation in `A`, `δ`, and `ε`. -/
theorem cumVarEpsDelta_mono_params (F : ℝ → X → P → Set V) (xBar : ℝ → X)
    {A₁ A₂ : Set P} (hA : A₁ ⊆ A₂) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂)
    (S t : ℝ) :
    cumVarEpsDelta F xBar A₁ S δ₁ ε₁ t ≤ cumVarEpsDelta F xBar A₂ S δ₂ ε₂ t := by
  by_cases ht : t ≤ S
  · simp [ht]
  · simp only [cumVarEpsDelta, ite_eq_right ht]
    refine iSup₂_le fun T hT ↦ ?_
    exact le_iSup₂_of_le T (hT.trans hε) (partVarSum_mono hA hδ T)

/-- Superadditivity of `cumVarEpsDelta` across intermediate times `S ≤ s ≤ t`. -/
theorem cumVarEpsDelta_add_le (F : ℝ → X → P → Set V) (xBar : ℝ → X) (A : Set P)
    (δ ε : ℝ) {S s t : ℝ} (hSs : S ≤ s) (hst : s ≤ t) :
    cumVarEpsDelta F xBar A S δ ε s + cumVarEpsDelta F xBar A s δ ε t ≤
      cumVarEpsDelta F xBar A S δ ε t := by
  rcases hSs.eq_or_lt with rfl | hSs_lt
  · simp
  rcases hst.eq_or_lt with rfl | hst_lt
  · simp
  have hSt_lt : S < t := hSs_lt.trans hst_lt
  rw [cumVarEpsDelta_eq_iSup_of_lt _ _ _ hSs_lt,
    cumVarEpsDelta_eq_iSup_of_lt _ _ _ hst_lt,
    cumVarEpsDelta_eq_iSup_of_lt _ _ _ hSt_lt]
  by_cases hε : 0 < ε
  · obtain ⟨T₁₀, hT₁₀⟩ := IntervalPartition.exists_mesh_le hSs_lt.le hε
    obtain ⟨T₂₀, hT₂₀⟩ := IntervalPartition.exists_mesh_le hst_lt.le hε
    have : Nonempty {T₁ : IntervalPartition S s // T₁.mesh ≤ ε} := ⟨⟨T₁₀, hT₁₀⟩⟩
    have : Nonempty {T₂ : IntervalPartition s t // T₂.mesh ≤ ε} := ⟨⟨T₂₀, hT₂₀⟩⟩
    have hr1 :
        (⨆ (T₁ : IntervalPartition S s) (_ : T₁.mesh ≤ ε), partVarSum F xBar A δ T₁) =
          ⨆ p : {T₁ : IntervalPartition S s // T₁.mesh ≤ ε}, partVarSum F xBar A δ p.1 := by
      simp [iSup_subtype]
    have hr2 :
        (⨆ (T₂ : IntervalPartition s t) (_ : T₂.mesh ≤ ε), partVarSum F xBar A δ T₂) =
          ⨆ q : {T₂ : IntervalPartition s t // T₂.mesh ≤ ε}, partVarSum F xBar A δ q.1 := by
      simp [iSup_subtype]
    rw [hr1, hr2, ENNReal.iSup_add]
    refine iSup_le fun p ↦ ?_
    rw [ENNReal.add_iSup]
    refine iSup_le fun q ↦ ?_
    rw [← partVarSum_concat]
    exact le_iSup₂_of_le (p.1.concat q.1) ((p.1.mesh_concat_le q.1).trans (max_le p.2 q.2)) le_rfl
  · have hmesh_pos : ∀ {a b : ℝ}, a < b → ∀ T : IntervalPartition a b, 0 < T.mesh := by
      intro a b hab T
      have hpos : 0 < T.n := by
        by_contra h0
        have h0' : T.n = 0 := Nat.eq_zero_of_not_pos h0
        have hlast : T.pts (Fin.last T.n) = T.pts 0 := by
          congr 1; exact Fin.ext (by simp [h0'])
        rw [T.pts_zero, T.pts_last] at hlast
        linarith
      exact (T.step_pos ⟨0, hpos⟩).trans_le (T.step_le_mesh ⟨0, hpos⟩)
    have h1 : (⨆ (T₁ : IntervalPartition S s) (_ : T₁.mesh ≤ ε), partVarSum F xBar A δ T₁) ≤ 0 :=
      iSup₂_le fun T₁ hT₁ ↦ absurd ((hmesh_pos hSs_lt T₁).trans_le hT₁) hε
    have h2 : (⨆ (T₂ : IntervalPartition s t) (_ : T₂.mesh ≤ ε), partVarSum F xBar A δ T₂) ≤ 0 :=
      iSup₂_le fun T₂ hT₂ ↦ absurd ((hmesh_pos hst_lt T₂).trans_le hT₂) hε
    exact (add_le_add h1 h2).trans (by simp)

/-- Monotonicity of `t ↦ cumVarEpsDelta F xBar A S δ ε t` on `[S, ∞)`. -/
theorem cumVarEpsDelta_monotoneOn (F : ℝ → X → P → Set V) (xBar : ℝ → X) (A : Set P)
    (S δ ε : ℝ) : MonotoneOn (cumVarEpsDelta F xBar A S δ ε) (Ici S) := by
  intro s hs t _ hst
  exact le_trans le_self_add (cumVarEpsDelta_add_le F xBar A δ ε hs hst)

/-- Single-interval Hausdorff distance bound on `[s, t]` when `t - s ≤ ε`. -/
theorem hausdorffEDist_le_cumVarEpsDelta_subinterval {F : ℝ → X → P → Set V} {xBar : ℝ → X}
    {A : Set P} {δ ε s t : ℝ} (hst : s ≤ t) (hle : t - s ≤ ε)
    {y : X} (hy : y ∈ trajectoryTube xBar s t δ) {a : P} (ha : a ∈ A) :
    Metric.hausdorffEDist (F t y a) (F s y a) ≤ cumVarEpsDelta F xBar A s δ ε t := by
  rcases hst.eq_or_lt with rfl | hlt
  · simp
  refine le_trans ?_ (partVarSum_le_cumVarEpsDelta (F := F) (xBar := xBar) (A := A)
    (IntervalPartition.single hlt) (by simpa using hle))
  rw [partVarSum_single]
  exact le_iSup₂_of_le y hy (le_iSup₂_of_le a ha le_rfl)

/-- Additive Hausdorff increment bound for `S ≤ s ≤ t` with `t - s ≤ ε`. -/
theorem cumVarEpsDelta_add_hausdorffEDist_le {F : ℝ → X → P → Set V} {xBar : ℝ → X}
    {A : Set P} {S δ ε s t : ℝ} (hSs : S ≤ s) (hst : s ≤ t) (hle : t - s ≤ ε)
    {y : X} (hy : y ∈ trajectoryTube xBar s t δ) {a : P} (ha : a ∈ A) :
    cumVarEpsDelta F xBar A S δ ε s + Metric.hausdorffEDist (F t y a) (F s y a) ≤
      cumVarEpsDelta F xBar A S δ ε t :=
  (add_le_add (le_refl (cumVarEpsDelta F xBar A S δ ε s))
    (hausdorffEDist_le_cumVarEpsDelta_subinterval hst hle hy ha)).trans
    (cumVarEpsDelta_add_le F xBar A δ ε hSs hst)

/-- Difference Hausdorff increment bound in `ℝ≥0∞` for `S ≤ s ≤ t` with `t - s ≤ ε`. -/
theorem hausdorffEDist_le_cumVarEpsDelta_sub {F : ℝ → X → P → Set V} {xBar : ℝ → X}
    {A : Set P} {S δ ε s t : ℝ} (hSs : S ≤ s) (hst : s ≤ t) (hle : t - s ≤ ε)
    (hs_fin : cumVarEpsDelta F xBar A S δ ε s < ⊤)
    {y : X} (hy : y ∈ trajectoryTube xBar s t δ) {a : P} (ha : a ∈ A) :
    Metric.hausdorffEDist (F t y a) (F s y a) ≤
      cumVarEpsDelta F xBar A S δ ε t - cumVarEpsDelta F xBar A S δ ε s := by
  have h := cumVarEpsDelta_add_hausdorffEDist_le (F := F) hSs hst hle hy ha
  exact ENNReal.le_sub_of_add_le_left hs_fin.ne h

/-- Real-valued Hausdorff increment bound when `cumVarEpsDelta F xBar A S δ ε t < ⊤`. -/
theorem toReal_hausdorffEDist_le_cumVarEpsDelta_sub {F : ℝ → X → P → Set V} {xBar : ℝ → X}
    {A : Set P} {S δ ε s t : ℝ} (hSs : S ≤ s) (hst : s ≤ t) (hle : t - s ≤ ε)
    (hfin : cumVarEpsDelta F xBar A S δ ε t < ⊤)
    {y : X} (hy : y ∈ trajectoryTube xBar s t δ) {a : P} (ha : a ∈ A) :
    (Metric.hausdorffEDist (F t y a) (F s y a)).toReal ≤
      (cumVarEpsDelta F xBar A S δ ε t).toReal - (cumVarEpsDelta F xBar A S δ ε s).toReal := by
  have hadd := cumVarEpsDelta_add_hausdorffEDist_le (F := F) hSs hst hle hy ha
  have hs_fin : cumVarEpsDelta F xBar A S δ ε s < ⊤ :=
    (cumVarEpsDelta_monotoneOn (V := V) F xBar A S δ ε hSs (hSs.trans hst) hst).trans_lt hfin
  have hd_fin : Metric.hausdorffEDist (F t y a) (F s y a) < ⊤ :=
    (le_add_self.trans hadd).trans_lt hfin
  have hreal := ENNReal.toReal_mono hfin.ne hadd
  rw [ENNReal.toReal_add hs_fin.ne hd_fin.ne] at hreal
  linarith

/-- The `δ`-perturbed cumulative variation `η^δ(t) = lim_{ε ↓ 0} η^δ_ε(t)`. -/
def cumVarDelta (F : ℝ → X → P → Set V) (xBar : ℝ → X) (A : Set P) (S δ t : ℝ) : ℝ≥0∞ :=
  ⨅ ε ∈ Ioi (0 : ℝ), cumVarEpsDelta F xBar A S δ ε t

theorem cumVarDelta_def (F : ℝ → X → P → Set V) (xBar : ℝ → X) (A : Set P) (S δ t : ℝ) :
    cumVarDelta F xBar A S δ t = ⨅ ε ∈ Ioi (0 : ℝ), cumVarEpsDelta F xBar A S δ ε t := by
  rw [cumVarDelta]

@[simp]
theorem cumVarDelta_of_le (F : ℝ → X → P → Set V) (xBar : ℝ → X) (A : Set P) (S δ : ℝ)
    {t : ℝ} (hts : t ≤ S) : cumVarDelta F xBar A S δ t = 0 := by
  simp only [cumVarDelta, cumVarEpsDelta_of_le _ _ _ _ _ _ hts]
  exact le_antisymm (iInf₂_le (1 : ℝ) one_pos) bot_le

theorem cumVarDelta_self (F : ℝ → X → P → Set V) (xBar : ℝ → X) (A : Set P) (S δ : ℝ) :
    cumVarDelta F xBar A S δ S = 0 :=
  cumVarDelta_of_le F xBar A S δ le_rfl

/-- Order comparison `η^δ(t) ≤ η^δ_ε(t)` for every `ε > 0`. -/
theorem cumVarDelta_le_cumVarEpsDelta (F : ℝ → X → P → Set V) (xBar : ℝ → X) (A : Set P)
    (S δ : ℝ) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    cumVarDelta F xBar A S δ t ≤ cumVarEpsDelta F xBar A S δ ε t :=
  iInf₂_le ε hε

theorem cumVarDelta_mono_params (F : ℝ → X → P → Set V) (xBar : ℝ → X)
    {A₁ A₂ : Set P} (hA : A₁ ⊆ A₂) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) (S t : ℝ) :
    cumVarDelta F xBar A₁ S δ₁ t ≤ cumVarDelta F xBar A₂ S δ₂ t :=
  iInf₂_mono fun _ _ ↦ cumVarEpsDelta_mono_params F xBar hA hδ le_rfl S t

theorem cumVarDelta_add_le (F : ℝ → X → P → Set V) (xBar : ℝ → X) (A : Set P)
    (δ : ℝ) {S s t : ℝ} (hSs : S ≤ s) (hst : s ≤ t) :
    cumVarDelta F xBar A S δ s + cumVarDelta F xBar A s δ t ≤ cumVarDelta F xBar A S δ t := by
  refine le_iInf₂ fun ε hε ↦ ?_
  exact (add_le_add (cumVarDelta_le_cumVarEpsDelta F xBar A S δ hε s)
    (cumVarDelta_le_cumVarEpsDelta F xBar A s δ hε t)).trans
    (cumVarEpsDelta_add_le F xBar A δ ε hSs hst)

/-- Monotonicity of `t ↦ η^δ(t)` on `[S, ∞)`. -/
theorem cumVarDelta_monotoneOn (F : ℝ → X → P → Set V) (xBar : ℝ → X) (A : Set P)
    (S δ : ℝ) : MonotoneOn (cumVarDelta F xBar A S δ) (Ici S) := by
  intro s hs t _ hst
  exact le_trans le_self_add (cumVarDelta_add_le F xBar A δ hs hst)

/-- Convergence `η^δ_ε(t) → η^δ(t)` as `ε ↓ 0`. -/
theorem tendsto_cumVarEpsDelta (F : ℝ → X → P → Set V) (xBar : ℝ → X) (A : Set P)
    (S δ t : ℝ) :
    Tendsto (fun ε ↦ cumVarEpsDelta F xBar A S δ ε t) (𝓝[>] (0 : ℝ))
      (𝓝 (cumVarDelta F xBar A S δ t)) := by
  refine tendsto_iInf_Ioi_of_monotoneOn fun ε₁ _ ε₂ _ hε ↦ ?_
  exact cumVarEpsDelta_mono_params F xBar Subset.rfl le_rfl hε S t

theorem tendsto_toReal_cumVarEpsDelta {F : ℝ → X → P → Set V} {xBar : ℝ → X} {A : Set P}
    {S δ ε₀ t : ℝ} (hε₀ : 0 < ε₀) (hfin : cumVarEpsDelta F xBar A S δ ε₀ t < ⊤) :
    Tendsto (fun ε ↦ (cumVarEpsDelta F xBar A S δ ε t).toReal) (𝓝[>] (0 : ℝ))
      (𝓝 (cumVarDelta F xBar A S δ t).toReal) := by
  have hne : cumVarDelta F xBar A S δ t ≠ ⊤ :=
    ((cumVarDelta_le_cumVarEpsDelta F xBar A S δ hε₀ t).trans_lt hfin).ne
  exact (ENNReal.tendsto_toReal hne).comp (tendsto_cumVarEpsDelta F xBar A S δ t)

/-- The cumulative variation `η(t) = lim_{δ ↓ 0} η^δ(t)` of `F` along `x̄` uniformly over `A`. -/
def cumVar (F : ℝ → X → P → Set V) (xBar : ℝ → X) (A : Set P) (S t : ℝ) : ℝ≥0∞ :=
  ⨅ δ ∈ Ioi (0 : ℝ), cumVarDelta F xBar A S δ t

theorem cumVar_def (F : ℝ → X → P → Set V) (xBar : ℝ → X) (A : Set P) (S t : ℝ) :
    cumVar F xBar A S t = ⨅ δ ∈ Ioi (0 : ℝ), cumVarDelta F xBar A S δ t := by
  rw [cumVar]

@[simp]
theorem cumVar_of_le (F : ℝ → X → P → Set V) (xBar : ℝ → X) (A : Set P) (S : ℝ)
    {t : ℝ} (hts : t ≤ S) : cumVar F xBar A S t = 0 := by
  simp only [cumVar, cumVarDelta_of_le _ _ _ _ _ hts]
  exact le_antisymm (iInf₂_le (1 : ℝ) one_pos) bot_le

theorem cumVar_self (F : ℝ → X → P → Set V) (xBar : ℝ → X) (A : Set P) (S : ℝ) :
    cumVar F xBar A S S = 0 :=
  cumVar_of_le F xBar A S le_rfl

/-- Order comparison `η(t) ≤ η^δ(t)` for every `δ > 0`. -/
theorem cumVar_le_cumVarDelta (F : ℝ → X → P → Set V) (xBar : ℝ → X) (A : Set P)
    (S : ℝ) {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    cumVar F xBar A S t ≤ cumVarDelta F xBar A S δ t :=
  iInf₂_le δ hδ

theorem cumVar_mono_set (F : ℝ → X → P → Set V) (xBar : ℝ → X)
    {A₁ A₂ : Set P} (hA : A₁ ⊆ A₂) (S t : ℝ) :
    cumVar F xBar A₁ S t ≤ cumVar F xBar A₂ S t :=
  iInf₂_mono fun _ _ ↦ cumVarDelta_mono_params F xBar hA le_rfl S t

theorem cumVar_add_le (F : ℝ → X → P → Set V) (xBar : ℝ → X) (A : Set P)
    {S s t : ℝ} (hSs : S ≤ s) (hst : s ≤ t) :
    cumVar F xBar A S s + cumVar F xBar A s t ≤ cumVar F xBar A S t := by
  refine le_iInf₂ fun δ hδ ↦ ?_
  exact (add_le_add (cumVar_le_cumVarDelta F xBar A S hδ s)
    (cumVar_le_cumVarDelta F xBar A s hδ t)).trans
    (cumVarDelta_add_le F xBar A δ hSs hst)

/-- Monotonicity of `t ↦ η(t)` on `[S, ∞)`. -/
theorem cumVar_monotoneOn (F : ℝ → X → P → Set V) (xBar : ℝ → X) (A : Set P) (S : ℝ) :
    MonotoneOn (cumVar F xBar A S) (Ici S) := by
  intro s hs t _ hst
  exact le_trans le_self_add (cumVar_add_le F xBar A hs hst)

/-- Convergence `η^δ(t) → η(t)` as `δ ↓ 0`. -/
theorem tendsto_cumVarDelta (F : ℝ → X → P → Set V) (xBar : ℝ → X) (A : Set P) (S t : ℝ) :
    Tendsto (fun δ ↦ cumVarDelta F xBar A S δ t) (𝓝[>] (0 : ℝ))
      (𝓝 (cumVar F xBar A S t)) := by
  refine tendsto_iInf_Ioi_of_monotoneOn fun δ₁ _ δ₂ _ hδ ↦ ?_
  exact cumVarDelta_mono_params F xBar Subset.rfl hδ S t

theorem tendsto_toReal_cumVarDelta {F : ℝ → X → P → Set V} {xBar : ℝ → X} {A : Set P}
    {S δ₀ t : ℝ} (hδ₀ : 0 < δ₀) (hfin : cumVarDelta F xBar A S δ₀ t < ⊤) :
    Tendsto (fun δ ↦ (cumVarDelta F xBar A S δ t).toReal) (𝓝[>] (0 : ℝ))
      (𝓝 (cumVar F xBar A S t).toReal) := by
  have hne : cumVar F xBar A S t ≠ ⊤ :=
    ((cumVar_le_cumVarDelta F xBar A S hδ₀ t).trans_lt hfin).ne
  exact (ENNReal.tendsto_toReal hne).comp (tendsto_cumVarDelta F xBar A S t)

/-- `F(·, x, a)` has bounded variation along `x̄(·)` uniformly over `A` on `[S, T]` iff
`cumVar F xBar A S T < ⊤`. -/
def HasBoundedVariationAlong (F : ℝ → X → P → Set V) (xBar : ℝ → X) (A : Set P)
    (S T : ℝ) : Prop :=
  cumVar F xBar A S T < ⊤

theorem hasBoundedVariationAlong_def (F : ℝ → X → P → Set V) (xBar : ℝ → X) (A : Set P)
    (S T : ℝ) :
    HasBoundedVariationAlong F xBar A S T = (cumVar F xBar A S T < ⊤) := by
  rw [HasBoundedVariationAlong]

@[simp, grind =]
theorem hasBoundedVariationAlong_iff (F : ℝ → X → P → Set V) (xBar : ℝ → X) (A : Set P)
    (S T : ℝ) :
    HasBoundedVariationAlong F xBar A S T ↔ cumVar F xBar A S T < ⊤ := by
  rw [hasBoundedVariationAlong_def]

theorem HasBoundedVariationAlong.exists_delta_lt_top {F : ℝ → X → P → Set V} {xBar : ℝ → X}
    {A : Set P} {S T : ℝ} (h : HasBoundedVariationAlong F xBar A S T) :
    ∃ δBar > 0, cumVarDelta F xBar A S δBar T < ⊤ := by
  simpa only [hasBoundedVariationAlong_iff, cumVar, iInf_lt_iff, mem_Ioi, exists_prop] using h

theorem HasBoundedVariationAlong.exists_delta_eps_lt_top {F : ℝ → X → P → Set V} {xBar : ℝ → X}
    {A : Set P} {S T : ℝ} (h : HasBoundedVariationAlong F xBar A S T) :
    ∃ δBar > 0, ∃ epsBar > 0, cumVarEpsDelta F xBar A S δBar epsBar T < ⊤ := by
  obtain ⟨δBar, hδBar, hfin⟩ := h.exists_delta_lt_top
  simp only [cumVarDelta, iInf_lt_iff, mem_Ioi, exists_prop] at hfin
  obtain ⟨epsBar, hepsBar, hfin'⟩ := hfin
  exact ⟨δBar, hδBar, epsBar, hepsBar, hfin'⟩

theorem HasBoundedVariationAlong.mono_set {F : ℝ → X → P → Set V} {xBar : ℝ → X}
    {A₁ A₂ : Set P} {S T : ℝ} (h : HasBoundedVariationAlong F xBar A₂ S T) (hA : A₁ ⊆ A₂) :
    HasBoundedVariationAlong F xBar A₁ S T :=
  lt_of_le_of_lt (cumVar_mono_set F xBar hA S T) h

theorem HasBoundedVariationAlong.cumVarEpsDelta_lt_top {F : ℝ → X → P → Set V} {xBar : ℝ → X}
    {A : Set P} {S T δBar epsBar δ ε t : ℝ}
    (hfin : cumVarEpsDelta F xBar A S δBar epsBar T < ⊤)
    (hδ : δ ≤ δBar) (hε : ε ≤ epsBar) (ht : t ∈ Icc S T) :
    cumVarEpsDelta F xBar A S δ ε t < ⊤ := by
  refine lt_of_le_of_lt ?_ hfin
  exact (cumVarEpsDelta_monotoneOn (V := V) F xBar A S δ ε ht.1 (ht.1.trans ht.2) ht.2).trans
    (cumVarEpsDelta_mono_params F xBar Subset.rfl hδ hε S T)

theorem HasBoundedVariationAlong.cumVarDelta_lt_top {F : ℝ → X → P → Set V} {xBar : ℝ → X}
    {A : Set P} {S T δBar δ t : ℝ}
    (hfin : cumVarDelta F xBar A S δBar T < ⊤) (hδ : δ ≤ δBar) (ht : t ∈ Icc S T) :
    cumVarDelta F xBar A S δ t < ⊤ := by
  refine lt_of_le_of_lt ?_ hfin
  exact (cumVarDelta_monotoneOn (V := V) F xBar A S δ ht.1 (ht.1.trans ht.2) ht.2).trans
    (cumVarDelta_mono_params F xBar Subset.rfl hδ S T)

theorem HasBoundedVariationAlong.cumVar_lt_top {F : ℝ → X → P → Set V} {xBar : ℝ → X}
    {A : Set P} {S T t : ℝ} (h : HasBoundedVariationAlong F xBar A S T) (ht : t ∈ Icc S T) :
    cumVar F xBar A S t < ⊤ :=
  (cumVar_monotoneOn (V := V) F xBar A S ht.1 (ht.1.trans ht.2) ht.2).trans_lt h

end CumVarDefs

end

end Papers.arxiv_1411_0155
