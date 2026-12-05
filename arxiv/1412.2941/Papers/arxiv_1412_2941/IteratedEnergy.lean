module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Moser, "Jacob's ladders and invariant
   set of constraints for the reversely iterated integrals (energies) in the theory of the
   Riemann zeta-function", arXiv:1412.2941v1, https://arxiv.org/abs/1412.2941. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1412_2941.ReverseIteration
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Reversely Iterated Integrals (Energies) and Local/Non-Local Constraint Matrices

This module formalizes the core results of Sections 1, 2, 3, and 4 of Jan Moser,
*Jacob's ladders and invariant set of constraints for the reversely iterated integrals (energies)
in the theory of the Riemann zeta-function* (`arXiv:1412.2941v1`):

1. **Iterated squared signal product and reversely iterated energy**:
   `iteratedSquaredProduct` ($\prod_{r=0}^{s-1} \tilde{Z}^2[\varphi_1^r(t)]$) and
   `reverselyIteratedEnergy`
   ($\int_{\overset{p}{T}}^{\overset{s}{\wideparen{\overset{p-s}{T}+g}}}
   \prod_{r=0}^{s-1} \tilde{Z}^2[\varphi_1^r(t)]\,\mathrm{d}t$), proved equal to $g$ for all
   $0 \le s \le p$ via the chain rule for $\varphi_1^s$ (`hasDerivAt_iterate_jacobsLadder`) and
   the fundamental theorem of calculus (`reverselyIteratedEnergy_eq`).
2. **Non-local equalities and asymptotic complementarity**:
   `nonLocalEnergy_eq` (Eq. `(1.2)`), `nonLocalEqualities_chain` (Eq. `(2.1)`), and
   `asymptoticComplementarity_of_gap` (Remarks 3–4, Eqs. `(1.6)`–`(1.7)`).
3. **Theorem on local equalities (Section 3, Eqs. `(3.8)`–`(3.10)`)**:
   `local_equalities_theorem`, showing that for every fixed $g \in (0, +\infty)$ and
   $k_0 \in \mathbb{N}$ with $k_0 \ge 2$, there exists $T_0[\varphi_1; g] > 0$ such that for all
   $T \in (T_0[\varphi_1; g], +\infty)$, every strictly subdiagonal entry ($1 \le s \le p - 1$,
   $2 \le p \le k \le k_0$) of the reversely iterated energy matrix equals $g$, and all entries
   in each fixed row $p$ are equal.
4. **Extension Corollary and Invariant Constraint Set $S(T, g)$ (Section 4, Eqs. `(4.1)`–`(4.2)`)**:
   `extended_equalities_corollary`, `invariantConstraintSet`,
   `invariantConstraintSet_holds_and_translation_invariant`, and
   `zeta_critical_line_constraint_form`.

## Main declarations

- `Papers.«arxiv-1412.2941».iteratedSquaredProduct`,
  `Papers.«arxiv-1412.2941».reverselyIteratedEnergy`
- `Papers.«arxiv-1412.2941».hasDerivAt_iterate_jacobsLadder`,
  `Papers.«arxiv-1412.2941».reverselyIteratedEnergy_eq`
- `Papers.«arxiv-1412.2941».nonLocalEnergy_eq`,
  `Papers.«arxiv-1412.2941».nonLocalEqualities_chain`,
  `Papers.«arxiv-1412.2941».asymptoticComplementarity_of_gap`
- `Papers.«arxiv-1412.2941».local_equalities_theorem`
- `Papers.«arxiv-1412.2941».extended_equalities_corollary`,
  `Papers.«arxiv-1412.2941».invariantConstraintSet`,
  `Papers.«arxiv-1412.2941».invariantConstraintSet_holds_and_translation_invariant`,
  `Papers.«arxiv-1412.2941».zeta_critical_line_constraint_form`

## Source correspondence

`main.tex` (`arXiv:1412.2941v1`):
- Eqs. `(1.1)`–`(1.2)` (`exists_threshold_littleO_log`, `nonLocalEnergy_eq`)
- Eqs. `(1.6)`–`(1.7)` (`asymptoticComplementarity_of_gap`)
- Eqs. `(2.1)`–`(2.2)` (`iteratedSquaredProduct`, `nonLocalEqualities_chain`)
- Section 3 Theorem, Eqs. `(3.8)`–`(3.10)` (`local_equalities_theorem`)
- Section 4 Corollary & Remarks 9–10, Eqs. `(4.1)`–`(4.2)` (`extended_equalities_corollary`,
  `invariantConstraintSet`, `invariantConstraintSet_holds_and_translation_invariant`,
  `zeta_critical_line_constraint_form`)

## Formalization notes

In `main.tex`, Eq. `(3.9)` prints `\overset{p-2}{T}+g` as a
typographical misprint for `\overset{p-s}{T}+g`, and row $p=3$ of Eq. `(3.10)` prints
`\overset{2}{\wideparen{\overset{2}{T}+g}}` as a misprint for
`\overset{2}{\wideparen{\overset{1}{T}+g}}` (consistent with Eq. `(3.7)`, Eq. `(4.1)`, and
Eq. `(4.2)`). `reverselyIteratedEnergy` uses the exact index $\overset{p-s}{T} + g$.
-/

@[expose] public section

open Asymptotics Filter MeasureTheory Real Set Topology
open scoped Interval

namespace Papers.arxiv_1412_2941

variable {φ₁ : ℝ → ℝ} {T₀ T₁ : ℝ}

/-! ### 1. Iterated squared signal product and chain rule -/

/-- The $s$-fold forward-iterated product $\prod_{r=0}^{s-1} \tilde{Z}^2[\varphi_1^r(t)]$
(Equation `(2.2)` in `arXiv:1412.2941v1`). -/
noncomputable def iteratedSquaredProduct (φ₁ : ℝ → ℝ) (s : ℕ) (t : ℝ) : ℝ :=
  ∏ r ∈ Finset.range s, rescaledSquaredSignal φ₁ (φ₁^[r] t)

/-- Definitional unfolding of `iteratedSquaredProduct`. -/
theorem iteratedSquaredProduct_def (φ₁ : ℝ → ℝ) (s : ℕ) (t : ℝ) :
    iteratedSquaredProduct φ₁ s t =
      ∏ r ∈ Finset.range s, rescaledSquaredSignal φ₁ (φ₁^[r] t) :=
  rfl

/-- At $s = 0$, the empty product `iteratedSquaredProduct φ₁ 0 t` equals $1$. -/
@[simp, grind =]
theorem iteratedSquaredProduct_zero (φ₁ : ℝ → ℝ) (t : ℝ) :
    iteratedSquaredProduct φ₁ 0 t = 1 := by
  simp [iteratedSquaredProduct_def]

/-- At $s = 1$, `iteratedSquaredProduct φ₁ 1 t` equals $\tilde{Z}^2(t)$. -/
theorem iteratedSquaredProduct_one (φ₁ : ℝ → ℝ) (t : ℝ) :
    iteratedSquaredProduct φ₁ 1 t = rescaledSquaredSignal φ₁ t := by
  simp [iteratedSquaredProduct_def]

/-- Step recurrence for `iteratedSquaredProduct`:
$\prod_{r=0}^{s} \tilde{Z}^2[\varphi_1^r(t)] =
\left(\prod_{r=0}^{s-1} \tilde{Z}^2[\varphi_1^r(t)]\right) \tilde{Z}^2[\varphi_1^s(t)]$. -/
@[simp, grind =]
theorem iteratedSquaredProduct_succ (φ₁ : ℝ → ℝ) (s : ℕ) (t : ℝ) :
    iteratedSquaredProduct φ₁ (s + 1) t =
      iteratedSquaredProduct φ₁ s t * rescaledSquaredSignal φ₁ (φ₁^[s] t) := by
  simp [iteratedSquaredProduct_def, Finset.prod_range_succ]

/-- For $t \ge \overset{s}{T_*}$ and $r \le s$, the forward iterate $\varphi_1^r(t)$ remains
in $[T_*, \infty)$. -/
theorem iterate_mem_Ici_of_revIter_le (hφ : IsJacobsLadder φ₁ T₀) {s r : ℕ} (hrs : r ≤ s)
    {t : ℝ} (ht : revIter φ₁ T₀ s T₀ ≤ t) :
    T₀ ≤ φ₁^[r] t := by
  have h_step : ∀ m : ℕ, m ≤ s → revIter φ₁ T₀ (s - m) T₀ ≤ φ₁^[m] t := by
    intro m hms
    induction m with
    | zero => simpa using ht
    | succ m ih =>
      have hprev := ih (Nat.le_of_succ_le hms)
      have hsm : s - m = (s - (m + 1)) + 1 := by omega
      have h_lo_mem : T₀ ≤ revIter φ₁ T₀ (s - m) T₀ :=
        mem_Ici_revIter hφ (le_refl T₀) (s - m)
      have h_m_mem : T₀ ≤ φ₁^[m] t := h_lo_mem.trans hprev
      rw [Function.iterate_succ_apply']
      have hle := hφ.strictMonoOn.monotoneOn h_lo_mem h_m_mem hprev
      rwa [hsm, apply_revIter hφ (le_refl T₀) (s - (m + 1))] at hle
  exact (mem_Ici_revIter hφ (le_refl T₀) (s - r)).trans (h_step r hrs)

/-- Continuity of $t \mapsto \varphi_1^r(t)$ on $[\overset{s}{T_*}, \infty)$ for $r \le s$. -/
theorem continuousOn_iterate_jacobsLadder (hφ : IsJacobsLadder φ₁ T₀) {s r : ℕ} (hrs : r ≤ s) :
    ContinuousOn (φ₁^[r]) (Set.Ici (revIter φ₁ T₀ s T₀)) := by
  induction r with
  | zero =>
    simpa using continuousOn_id
  | succ r ih =>
    have hrs' : r ≤ s := Nat.le_of_succ_le hrs
    have h_maps : Set.MapsTo (φ₁^[r]) (Set.Ici (revIter φ₁ T₀ s T₀)) (Set.Ici T₀) :=
      fun t ht ↦ iterate_mem_Ici_of_revIter_le hφ hrs' (Set.mem_Ici.mp ht)
    have hcomp : ContinuousOn (φ₁ ∘ φ₁^[r]) (Set.Ici (revIter φ₁ T₀ s T₀)) :=
      hφ.continuousOn.comp (ih hrs') h_maps
    have h_fn : φ₁^[r + 1] = φ₁ ∘ φ₁^[r] := by
      ext x
      simp [Function.iterate_succ_apply']
    rwa [h_fn]

/-- Continuity of `iteratedSquaredProduct φ₁ s` on $[\overset{s}{T_*}, \infty)$. -/
theorem continuousOn_iteratedSquaredProduct (hφ : IsJacobsLadder φ₁ T₀) (s : ℕ) :
    ContinuousOn (iteratedSquaredProduct φ₁ s) (Set.Ici (revIter φ₁ T₀ s T₀)) := by
  induction s with
  | zero =>
    exact continuousOn_const.congr fun t _ ↦ iteratedSquaredProduct_zero φ₁ t
  | succ s ih =>
    have hsub : Set.Ici (revIter φ₁ T₀ (s + 1) T₀) ⊆ Set.Ici (revIter φ₁ T₀ s T₀) :=
      Set.Ici_subset_Ici.mpr (revIter_lt_revIter_succ hφ (le_refl T₀) s).le
    have h_maps : Set.MapsTo (φ₁^[s]) (Set.Ici (revIter φ₁ T₀ (s + 1) T₀)) (Set.Ici T₀) :=
      fun t ht ↦ iterate_mem_Ici_of_revIter_le hφ (Nat.le_succ s) (Set.mem_Ici.mp ht)
    have h_term : ContinuousOn (fun t ↦ rescaledSquaredSignal φ₁ (φ₁^[s] t))
        (Set.Ici (revIter φ₁ T₀ (s + 1) T₀)) :=
      hφ.continuousOn_rescaledSquaredSignal.comp
        (continuousOn_iterate_jacobsLadder hφ (Nat.le_succ s)) h_maps
    have h_mul := (ih.mono hsub).mul h_term
    refine h_mul.congr fun t _ ↦ ?_
    exact iteratedSquaredProduct_succ φ₁ s t

/-- Nonnegativity of `iteratedSquaredProduct φ₁ s t` on $[\overset{s}{T_*}, \infty)$. -/
theorem iteratedSquaredProduct_nonneg (hφ : IsJacobsLadder φ₁ T₀) (s : ℕ) {t : ℝ}
    (ht : revIter φ₁ T₀ s T₀ ≤ t) :
    0 ≤ iteratedSquaredProduct φ₁ s t := by
  unfold iteratedSquaredProduct
  refine Finset.prod_nonneg fun r hr ↦ ?_
  exact hφ.rescaledSquaredSignal_nonneg
    (iterate_mem_Ici_of_revIter_le hφ (Finset.mem_range.mp hr).le ht)

/-- **Chain rule for forward iterates of a Jacob's ladder**: for every $s \in \mathbb{N}$ and
every $t \ge \overset{s}{T_*}$,
$$\frac{\mathrm{d}}{\mathrm{d}t}\bigl(\varphi_1^s(t)\bigr) =
\prod_{r=0}^{s-1} \tilde{Z}^2[\varphi_1^r(t)].$$ -/
theorem hasDerivAt_iterate_jacobsLadder (hφ : IsJacobsLadder φ₁ T₀) (s : ℕ) {t : ℝ}
    (ht : revIter φ₁ T₀ s T₀ ≤ t) :
    HasDerivAt (φ₁^[s]) (iteratedSquaredProduct φ₁ s t) t := by
  induction s with
  | zero =>
    simpa using hasDerivAt_id t
  | succ s ih =>
    have hs_le : revIter φ₁ T₀ s T₀ ≤ t :=
      (revIter_lt_revIter_succ hφ (le_refl T₀) s).le.trans ht
    have h_inner : HasDerivAt (φ₁^[s]) (iteratedSquaredProduct φ₁ s t) t := ih hs_le
    have h_mem : T₀ ≤ φ₁^[s] t :=
      iterate_mem_Ici_of_revIter_le hφ (Nat.le_succ s) ht
    have h_outer : HasDerivAt φ₁ (rescaledSquaredSignal φ₁ (φ₁^[s] t)) (φ₁^[s] t) :=
      hφ.hasDerivAt h_mem
    have h_comp : HasDerivAt (φ₁ ∘ φ₁^[s])
        (rescaledSquaredSignal φ₁ (φ₁^[s] t) * iteratedSquaredProduct φ₁ s t) t :=
      HasDerivAt.comp t h_outer h_inner
    have h_fn : (φ₁ ∘ φ₁^[s]) = (φ₁^[s + 1]) := by
      ext x
      simp [Function.iterate_succ_apply']
    rw [h_fn, mul_comm, ← iteratedSquaredProduct_succ] at h_comp
    exact h_comp

/-! ### 2. Reversely iterated energy matrix and fundamental evaluation -/

/-- The $(p, s)$-entry of Moser's reversely iterated integral (energy) matrix
$$\int_{\overset{p}{T}}^{\overset{s}{\wideparen{\overset{p-s}{T}+g}}}
\prod_{r=0}^{s-1} \tilde{Z}^2[\varphi_1^r(t)]\,\mathrm{d}t$$
(Equations `(3.9)`, `(4.1)`, and `(4.2)` in `arXiv:1412.2941v1`). -/
noncomputable def reverselyIteratedEnergy (φ₁ : ℝ → ℝ) (T₀ T g : ℝ) (p s : ℕ) : ℝ :=
  ∫ t in (revIter φ₁ T₀ p T)..(revIter φ₁ T₀ s (revIter φ₁ T₀ (p - s) T + g)),
    iteratedSquaredProduct φ₁ s t

/-- Definitional unfolding of `reverselyIteratedEnergy`. -/
theorem reverselyIteratedEnergy_def (φ₁ : ℝ → ℝ) (T₀ T g : ℝ) (p s : ℕ) :
    reverselyIteratedEnergy φ₁ T₀ T g p s =
      ∫ t in (revIter φ₁ T₀ p T)..(revIter φ₁ T₀ s (revIter φ₁ T₀ (p - s) T + g)),
        iteratedSquaredProduct φ₁ s t :=
  rfl

/-- Lower-limit bound $\overset{s}{T_*} \le \overset{p}{T}$ for $s \le p$ and $T_* \le T$. -/
theorem revIter_base_le_revIter_left (hφ : IsJacobsLadder φ₁ T₀) {T : ℝ} (hT : T₀ ≤ T)
    {s p : ℕ} (hsp : s ≤ p) :
    revIter φ₁ T₀ s T₀ ≤ revIter φ₁ T₀ p T :=
  ((revIter_strictMono_step hφ (le_refl T₀)).monotone hsp).trans
    (revIter_le_of_le hφ (le_refl T₀) hT p)

/-- Ordering of integration limits $\overset{p}{T} \le \overset{s}{\wideparen{\overset{p-s}{T}+g}}$
for $s \le p$, $T_* \le T$, and $0 \le g$. -/
theorem revIter_le_revIter_add (hφ : IsJacobsLadder φ₁ T₀) {T g : ℝ} (hT : T₀ ≤ T) (hg : 0 ≤ g)
    {s p : ℕ} (hsp : s ≤ p) :
    revIter φ₁ T₀ p T ≤ revIter φ₁ T₀ s (revIter φ₁ T₀ (p - s) T + g) := by
  have hp_split : revIter φ₁ T₀ p T = revIter φ₁ T₀ s (revIter φ₁ T₀ (p - s) T) := by
    have hp : s + (p - s) = p := Nat.add_sub_cancel' hsp
    conv_lhs => rw [← hp]
    rw [revIter_def, Function.iterate_add_apply, ← revIter_def, ← revIter_def]
  rw [hp_split]
  exact revIter_le_of_le hφ (mem_Ici_revIter hφ hT (p - s)) (by linarith) s

/-- **Fundamental reversely iterated integral evaluation**: for any Jacob's ladder $\varphi_1$
on $[T_*, \infty)$, any $T \ge T_*$, any $g \ge 0$, and any $s \le p$,
$$\int_{\overset{p}{T}}^{\overset{s}{\wideparen{\overset{p-s}{T}+g}}}
\prod_{r=0}^{s-1} \tilde{Z}^2[\varphi_1^r(t)]\,\mathrm{d}t = g.$$ -/
theorem reverselyIteratedEnergy_eq (hφ : IsJacobsLadder φ₁ T₀) {T g : ℝ} (hT : T₀ ≤ T)
    (hg : 0 ≤ g) {p s : ℕ} (hsp : s ≤ p) :
    reverselyIteratedEnergy φ₁ T₀ T g p s = g := by
  rw [reverselyIteratedEnergy_def]
  set a : ℝ := revIter φ₁ T₀ p T
  set b : ℝ := revIter φ₁ T₀ s (revIter φ₁ T₀ (p - s) T + g)
  have hab : a ≤ b := revIter_le_revIter_add hφ hT hg hsp
  have ha_ge : revIter φ₁ T₀ s T₀ ≤ a := revIter_base_le_revIter_left hφ hT hsp
  have hsub_Ici : Set.uIcc a b ⊆ Set.Ici (revIter φ₁ T₀ s T₀) := by
    rw [Set.uIcc_of_le hab]
    intro x hx
    exact Set.mem_Ici.mpr (ha_ge.trans hx.1)
  have hint : IntervalIntegrable (iteratedSquaredProduct φ₁ s) volume a b :=
    ((continuousOn_iteratedSquaredProduct hφ s).mono hsub_Ici).intervalIntegrable
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (φ₁^[s]) (iteratedSquaredProduct φ₁ s x) x :=
    fun x hx ↦ hasDerivAt_iterate_jacobsLadder hφ s (Set.mem_Ici.mp (hsub_Ici hx))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hb_eval : φ₁^[s] b = revIter φ₁ T₀ (p - s) T + g :=
    iterate_apply_revIter_self hφ (by linarith [mem_Ici_revIter hφ hT (p - s)]) s
  have ha_eval : φ₁^[s] a = revIter φ₁ T₀ (p - s) T :=
    iterate_apply_revIter hφ hT hsp
  rw [hb_eval, ha_eval, add_sub_cancel_left]

/-! ### 3. Non-local equalities (Sections 1 & 2) and asymptotic complementarity -/

/-- **Non-local energy formula** (Equation `(1.2)` in `arXiv:1412.2941v1`):
$$\int_{\overset{k}{T}}^{\overset{k}{\wideparen{T+g}}}
\prod_{r=0}^{k-1} \tilde{Z}^2[\varphi_1^r(t)]\,\mathrm{d}t = g.$$ -/
theorem nonLocalEnergy_eq (hφ : IsJacobsLadder φ₁ T₀) {T g : ℝ} (hT : T₀ ≤ T) (hg : 0 ≤ g)
    (k : ℕ) :
    ∫ t in (revIter φ₁ T₀ k T)..(revIter φ₁ T₀ k (T + g)),
      iteratedSquaredProduct φ₁ k t = g := by
  have h := reverselyIteratedEnergy_eq hφ hT hg (le_refl k)
  rw [reverselyIteratedEnergy_def] at h
  simpa using h

/-- **Chain of non-local equalities** (Equation `(2.1)` in `arXiv:1412.2941v1`): for any
$k_1, k_2 \in \mathbb{N}$, the $k_1$-fold and $k_2$-fold diagonal reversely iterated integrals
equal each other and equal $g$. -/
theorem nonLocalEqualities_chain (hφ : IsJacobsLadder φ₁ T₀) {T g : ℝ} (hT : T₀ ≤ T)
    (hg : 0 ≤ g) (k₁ k₂ : ℕ) :
    reverselyIteratedEnergy φ₁ T₀ T g k₁ k₁ = reverselyIteratedEnergy φ₁ T₀ T g k₂ k₂ ∧
      reverselyIteratedEnergy φ₁ T₀ T g k₁ k₁ = g := by
  rw [reverselyIteratedEnergy_eq hφ hT hg (le_refl k₁),
    reverselyIteratedEnergy_eq hφ hT hg (le_refl k₂)]
  exact ⟨rfl, rfl⟩

/-- **Asymptotic complementarity law** (Remarks 3–4, Equations `(1.6)`–`(1.7)` in
`arXiv:1412.2941v1`): if $T - \varphi_1(T) \sim (1 - c)\pi(T)$ as $T \to \infty$, where
$c$ is Euler's constant (`Real.eulerMascheroniConstant`) and $\pi(T)$ is the prime-counting
function (`Nat.primeCounting ⌊T⌋₊`), then:
1. $\varphi_1(T) + (1 - c)\pi(T) \sim T$ as $T \to \infty$, and
2. $T - \varphi_1(T) \to +\infty$ as $T \to \infty$. -/
theorem asymptoticComplementarity_of_gap {φ₁ : ℝ → ℝ}
    (hgap : (fun T : ℝ ↦ T - φ₁ T) ~[atTop]
      (fun T : ℝ ↦ (1 - Real.eulerMascheroniConstant) * (Nat.primeCounting ⌊T⌋₊ : ℝ))) :
    (fun T : ℝ ↦ φ₁ T + (1 - Real.eulerMascheroniConstant) * (Nat.primeCounting ⌊T⌋₊ : ℝ))
        ~[atTop] (fun T : ℝ ↦ T) ∧
      Tendsto (fun T : ℝ ↦ T - φ₁ T) atTop atTop := by
  have hc_nonneg : 0 ≤ Real.eulerMascheroniConstant := by
    have h0 := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 0
    rw [Real.eulerMascheroniSeq_zero] at h0
    exact h0.le
  have hc_pos : 0 < 1 - Real.eulerMascheroniConstant := by
    linarith [Real.eulerMascheroniConstant_lt_two_thirds]
  have hpi_tendsto : Tendsto (fun T : ℝ ↦ (Nat.primeCounting ⌊T⌋₊ : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Nat.tendsto_primeCounting.comp tendsto_nat_floor_atTop)
  have hrhs_tendsto :
      Tendsto (fun T : ℝ ↦ (1 - Real.eulerMascheroniConstant) * (Nat.primeCounting ⌊T⌋₊ : ℝ))
        atTop atTop :=
    Tendsto.const_mul_atTop hc_pos hpi_tendsto
  have hgap_tendsto : Tendsto (fun T : ℝ ↦ T - φ₁ T) atTop atTop :=
    hgap.symm.tendsto_atTop hrhs_tendsto
  refine ⟨?_, hgap_tendsto⟩
  rw [Asymptotics.isEquivalent_iff_exists_eq_mul] at hgap ⊢
  obtain ⟨u, hu_tendsto, hu_eq⟩ := hgap
  refine ⟨fun T : ℝ ↦ 1 + (1 - u T) *
      ((1 - Real.eulerMascheroniConstant) * (Nat.primeCounting ⌊T⌋₊ : ℝ) / T), ?_, ?_⟩
  · have h_ratio_bdd : ∀ᶠ T : ℝ in atTop,
        0 ≤ (1 - Real.eulerMascheroniConstant) * (Nat.primeCounting ⌊T⌋₊ : ℝ) / T ∧
        (1 - Real.eulerMascheroniConstant) * (Nat.primeCounting ⌊T⌋₊ : ℝ) / T ≤ 1 := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
      have hT_pos : 0 < T := zero_lt_one.trans_le hT
      have hpi_le : (Nat.primeCounting ⌊T⌋₊ : ℝ) ≤ T := by
        have h1 : Nat.primeCounting ⌊T⌋₊ ≤ ⌊T⌋₊ := by
          rw [← Nat.primesLE_card_eq_primeCounting]
          calc
            (Nat.primesLE ⌊T⌋₊).card ≤ (Finset.Icc 1 ⌊T⌋₊).card := by
              refine Finset.card_le_card fun p hp ↦ ?_
              have hp' := Finset.mem_filter.mp hp
              exact Finset.mem_Icc.mpr ⟨hp'.2.pos, Nat.le_of_lt_succ (Finset.mem_range.mp hp'.1)⟩
            _ = ⌊T⌋₊ := by simp
        exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))
      refine ⟨by positivity, ?_⟩
      rw [div_le_one hT_pos]
      nlinarith
    have h_diff_tendsto : Tendsto (fun T : ℝ ↦ ‖1 - u T‖) atTop (𝓝 0) := by
      have h1 : Tendsto (fun T : ℝ ↦ (1 : ℝ) - u T) atTop (𝓝 (1 - 1)) :=
        tendsto_const_nhds.sub hu_tendsto
      rw [sub_self] at h1
      simpa using h1.norm
    have h_zero : Tendsto (fun T : ℝ ↦ (1 - u T) *
        ((1 - Real.eulerMascheroniConstant) * (Nat.primeCounting ⌊T⌋₊ : ℝ) / T))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero_norm' ?_ h_diff_tendsto
      filter_upwards [h_ratio_bdd] with T hT
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs, abs_mul, abs_of_nonneg hT.1]
      exact mul_le_of_le_one_right (abs_nonneg _) hT.2
    simpa using tendsto_const_nhds.add h_zero
  · filter_upwards [eventually_ge_atTop (1 : ℝ), hu_eq] with T hT hTu
    have hT_ne : T ≠ 0 := (zero_lt_one.trans_le hT).ne'
    have h_sub : T - φ₁ T = u T * ((1 - Real.eulerMascheroniConstant) *
        (Nat.primeCounting ⌊T⌋₊ : ℝ)) := hTu
    simp only [Pi.mul_apply]
    field_simp [hT_ne]
    linarith

/-- For any fixed $g \in (0, +\infty)$, the constant $g$ is $o(T / \ln T)$ as $T \to \infty$
(Equation `(1.1)` in `arXiv:1412.2941v1`), and there exists a threshold $T_0 > 0$ such that
$T \ge T_*$ and $g < T / \ln T$ for all $T > T_0$. -/
theorem exists_threshold_littleO_log {T₀ g : ℝ} (hT₀ : 1 ≤ T₀) (hg : 0 < g) :
    (fun _ : ℝ ↦ g) =o[atTop] (fun T : ℝ ↦ T / Real.log T) ∧
      ∃ T_thresh > 0, ∀ T > T_thresh, T₀ ≤ T ∧ g < T / Real.log T := by
  have h_log_o : Real.log =o[atTop] (fun T : ℝ ↦ T ^ (1 : ℝ)) :=
    isLittleO_log_rpow_atTop zero_lt_one
  have h_tendsto : Tendsto (fun T : ℝ ↦ T / Real.log T) atTop atTop := by
    have h_inv : Tendsto (fun T : ℝ ↦ Real.log T / T) atTop (𝓝 0) := by
      simpa using h_log_o.tendsto_div_nhds_zero
    have h_pos : ∀ᶠ T : ℝ in atTop, 0 < Real.log T / T := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
      exact div_pos (Real.log_pos hT) (zero_lt_one.trans hT)
    have h_inv' := Tendsto.inv_tendsto_nhdsGT_zero
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h_inv h_pos)
    refine h_inv'.congr' ?_
    filter_upwards with T
    simp [inv_div]
  refine ⟨?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [h_tendsto.eventually_gt_atTop (g / c)] with T hT
    rw [Real.norm_of_nonneg hg.le, Real.norm_of_nonneg]
    · have h1 : g < (T / Real.log T) * c := (div_lt_iff₀ hc).mp hT
      linarith
    · have hgc : 0 ≤ g / c := div_nonneg hg.le hc.le
      exact hgc.trans hT.le
  · obtain ⟨M, hM⟩ := eventually_atTop.mp (h_tendsto.eventually_gt_atTop g)
    refine ⟨max T₀ M, lt_of_lt_of_le (zero_lt_one.trans_le hT₀) (le_max_left T₀ M), ?_⟩
    intro T hT
    exact ⟨(le_max_left T₀ M).trans hT.le, hM T ((le_max_right T₀ M).trans hT.le)⟩

/-! ### 4. Main Theorem (Section 3): Local Equalities Matrix -/

/-- **Main Theorem on a set of local equalities** (Section 3, **Theorem**,
Equations `(3.8)`–`(3.10)` in `arXiv:1412.2941v1`):
For every fixed $g \in (0, +\infty)$ and $k_0 \in \mathbb{N}$ with $k_0 \ge 2$, there exists
$T_0[\varphi_1; g] > 0$ such that for every $T \in (T_0[\varphi_1; g], +\infty)$, every $k$ with
$2 \le k \le k_0$, every $s \in \{1, \dots, k-1\}$, and every $p \in \{s+1, \dots, k\}$:
1. Every entry $(p, s)$ of the strictly subdiagonal matrix `(3.9)` equals $g$:
   $$\int_{\overset{p}{T}}^{\overset{s}{\wideparen{\overset{p-s}{T}+g}}}
   \prod_{r=0}^{s-1} \tilde{Z}^2[\varphi_1^r(t)]\,\mathrm{d}t = g,$$
2. All entries in each fixed row $p$ ($2 \le p \le k$, $1 \le s_1, s_2 \le p - 1$) are equal
   (Equation `(3.10)`). -/
theorem local_equalities_theorem (hφ : IsJacobsLadder φ₁ T₁) {g : ℝ} (hg : 0 < g)
    {k₀ : ℕ} (_hk₀ : 2 ≤ k₀) :
    ∃ T₀ > 0, ∀ T ∈ Set.Ioi T₀,
      (∀ k ∈ Set.Icc 2 k₀, ∀ s ∈ Set.Icc 1 (k - 1), ∀ p ∈ Set.Icc (s + 1) k,
        reverselyIteratedEnergy φ₁ T₁ T g p s = g) ∧
      (∀ k ∈ Set.Icc 2 k₀, ∀ p ∈ Set.Icc 2 k, ∀ s₁ ∈ Set.Icc 1 (p - 1),
        ∀ s₂ ∈ Set.Icc 1 (p - 1),
        reverselyIteratedEnergy φ₁ T₁ T g p s₁ = reverselyIteratedEnergy φ₁ T₁ T g p s₂) := by
  obtain ⟨_, T₀, hT₀_pos, hT₀⟩ := exists_threshold_littleO_log hφ.one_le_base hg
  refine ⟨T₀, hT₀_pos, fun T hT ↦ ?_⟩
  have hT_ge : T₁ ≤ T := (hT₀ T (Set.mem_Ioi.mp hT)).1
  refine ⟨?_, ?_⟩
  · intro k _ s _ p hp
    have hsp : s ≤ p := by
      have hp1 := (Set.mem_Icc.mp hp).1
      omega
    exact reverselyIteratedEnergy_eq hφ hT_ge hg.le hsp
  · intro k _ p _ s₁ hs₁ s₂ hs₂
    have hsp₁ : s₁ ≤ p := by
      have hs₁2 := (Set.mem_Icc.mp hs₁).2
      omega
    have hsp₂ : s₂ ≤ p := by
      have hs₂2 := (Set.mem_Icc.mp hs₂).2
      omega
    rw [reverselyIteratedEnergy_eq hφ hT_ge hg.le hsp₁,
      reverselyIteratedEnergy_eq hφ hT_ge hg.le hsp₂]

/-! ### 5. Extension Corollary and Invariant Constraint Set S(T, g) (Section 4) -/

/-- **Corollary extending non-local equalities by local equalities** (Section 4, **Corollary**,
Equation `(4.1)` in `arXiv:1412.2941v1`):
For every fixed $g \in (0, +\infty)$ and $k_0 \in \mathbb{N}$ with $k_0 \ge 2$, there exists
$T_0[\varphi_1; g] > 0$ such that for every $T \in (T_0[\varphi_1; g], +\infty)$, every $k$ with
$2 \le k \le k_0$, every $p \in \{1, \dots, k\}$, and every $s \in \{1, \dots, p\}$:
$$\int_{\overset{p}{T}}^{\overset{s}{\wideparen{\overset{p-s}{T}+g}}}
\prod_{r=0}^{s-1} \tilde{Z}^2[\varphi_1^r(t)]\,\mathrm{d}t = g,$$
unifying both the non-local diagonal equalities ($s = p$, Eq. `(2.1)`) and the local subdiagonal
equalities ($1 \le s \le p - 1$, Eq. `(3.10)`). -/
theorem extended_equalities_corollary (hφ : IsJacobsLadder φ₁ T₁) {g : ℝ} (hg : 0 < g)
    {k₀ : ℕ} (_hk₀ : 2 ≤ k₀) :
    ∃ T₀ > 0, ∀ T ∈ Set.Ioi T₀,
      ∀ k ∈ Set.Icc 2 k₀, ∀ p ∈ Set.Icc 1 k, ∀ s ∈ Set.Icc 1 p,
        reverselyIteratedEnergy φ₁ T₁ T g p s = g := by
  obtain ⟨_, T₀, hT₀_pos, hT₀⟩ := exists_threshold_littleO_log hφ.one_le_base hg
  refine ⟨T₀, hT₀_pos, fun T hT k _ p _ s hs ↦ ?_⟩
  have hT_ge : T₁ ≤ T := (hT₀ T (Set.mem_Ioi.mp hT)).1
  exact reverselyIteratedEnergy_eq hφ hT_ge hg.le (Set.mem_Icc.mp hs).2

/-- The system of constraints $S(T, g)$ on the lower-triangular reversely iterated energy matrix
(Remark 10 in `arXiv:1412.2941v1`). -/
def invariantConstraintSet (φ₁ : ℝ → ℝ) (T₁ T g : ℝ) (k₀ : ℕ) : Prop :=
  ∀ k ∈ Set.Icc 2 k₀, ∀ p ∈ Set.Icc 1 k, ∀ s ∈ Set.Icc 1 p,
    reverselyIteratedEnergy φ₁ T₁ T g p s = g

/-- Definitional unfolding of `invariantConstraintSet`. -/
theorem invariantConstraintSet_def (φ₁ : ℝ → ℝ) (T₁ T g : ℝ) (k₀ : ℕ) :
    invariantConstraintSet φ₁ T₁ T g k₀ ↔
      ∀ k ∈ Set.Icc 2 k₀, ∀ p ∈ Set.Icc 1 k, ∀ s ∈ Set.Icc 1 p,
        reverselyIteratedEnergy φ₁ T₁ T g p s = g :=
  Iff.rfl

/-- **Translation invariance of the constraint set $S(T, g)$** (Remark 10 in `arXiv:1412.2941v1`):
there exists $T_0[\varphi_1; g] > 0$ such that for all $T, T' \in (T_0[\varphi_1; g], +\infty)$,
both $S(T, g)$ and $S(T', g)$ hold and every matrix entry at $T$ coincides with the corresponding
matrix entry at $T'$. -/
theorem invariantConstraintSet_holds_and_translation_invariant (hφ : IsJacobsLadder φ₁ T₁)
    {g : ℝ} (hg : 0 < g) {k₀ : ℕ} (hk₀ : 2 ≤ k₀) :
    ∃ T₀ > 0, ∀ T ∈ Set.Ioi T₀, ∀ T' ∈ Set.Ioi T₀,
      invariantConstraintSet φ₁ T₁ T g k₀ ∧
      invariantConstraintSet φ₁ T₁ T' g k₀ ∧
      (∀ k ∈ Set.Icc 2 k₀, ∀ p ∈ Set.Icc 1 k, ∀ s ∈ Set.Icc 1 p,
        reverselyIteratedEnergy φ₁ T₁ T g p s = reverselyIteratedEnergy φ₁ T₁ T' g p s) := by
  obtain ⟨T₀, hT₀_pos, h_ext⟩ := extended_equalities_corollary hφ hg hk₀
  refine ⟨T₀, hT₀_pos, fun T hT T' hT' ↦ ?_⟩
  refine ⟨h_ext T hT, h_ext T' hT', fun k hk p hp s hs ↦ ?_⟩
  rw [h_ext T hT k hk p hp s hs, h_ext T' hT' k hk p hp s hs]

/-- **Critical-line $\zeta$-function form of the constraint matrix** (Remark 9, Equation `(4.2)`
in `arXiv:1412.2941v1`): when $\tilde{Z}^2(t) = |\zeta(1/2 + it)|^2 / \omega(t)$ for all
$t \ge T_*$, every entry $(p, s)$ ($1 \le s \le p \le k \le k_0$) satisfies
$$\int_{\overset{p}{T}}^{\overset{s}{\wideparen{\overset{p-s}{T}+g}}}
\prod_{r=0}^{s-1} \frac{\lVert \zeta(1/2 + i\varphi_1^r(t)) \rVert^2}{\omega(\varphi_1^r(t))}
\,\mathrm{d}t = g.$$ -/
theorem zeta_critical_line_constraint_form (hφ : IsJacobsLadder φ₁ T₁) {ω : ℝ → ℝ}
    (hω : ∀ t ≥ T₁, rescaledSquaredSignal φ₁ t =
      ‖riemannZeta (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 / ω t)
    {g : ℝ} (hg : 0 < g) {k₀ : ℕ} (_hk₀ : 2 ≤ k₀) :
    ∃ T₀ > 0, ∀ T ∈ Set.Ioi T₀, ∀ k ∈ Set.Icc 2 k₀, ∀ p ∈ Set.Icc 1 k, ∀ s ∈ Set.Icc 1 p,
      ∫ t in (revIter φ₁ T₁ p T)..(revIter φ₁ T₁ s (revIter φ₁ T₁ (p - s) T + g)),
        (∏ r ∈ Finset.range s,
          ‖riemannZeta (1 / 2 + (φ₁^[r] t : ℂ) * Complex.I)‖ ^ 2 / ω (φ₁^[r] t)) = g := by
  obtain ⟨_, T₀, hT₀_pos, hT₀⟩ := exists_threshold_littleO_log hφ.one_le_base hg
  refine ⟨T₀, hT₀_pos, fun T hT k _ p _ s hs ↦ ?_⟩
  have hT_ge : T₁ ≤ T := (hT₀ T (Set.mem_Ioi.mp hT)).1
  have hsp : s ≤ p := (Set.mem_Icc.mp hs).2
  set a : ℝ := revIter φ₁ T₁ p T
  set b : ℝ := revIter φ₁ T₁ s (revIter φ₁ T₁ (p - s) T + g)
  have hab : a ≤ b := revIter_le_revIter_add hφ hT_ge hg.le hsp
  have ha_ge : revIter φ₁ T₁ s T₁ ≤ a := revIter_base_le_revIter_left hφ hT_ge hsp
  have h_congr : ∫ t in a..b,
      (∏ r ∈ Finset.range s,
        ‖riemannZeta (1 / 2 + (φ₁^[r] t : ℂ) * Complex.I)‖ ^ 2 / ω (φ₁^[r] t)) =
      reverselyIteratedEnergy φ₁ T₁ T g p s := by
    rw [reverselyIteratedEnergy_def]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hab] at ht
    have ht_ge : revIter φ₁ T₁ s T₁ ≤ t := ha_ge.trans ht.1
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    have hr_ge : T₁ ≤ φ₁^[r] t :=
      iterate_mem_Ici_of_revIter_le hφ (Finset.mem_range.mp hr).le ht_ge
    exact (hω (φ₁^[r] t) hr_ge).symm
  rw [h_congr]
  exact reverselyIteratedEnergy_eq hφ hT_ge hg.le hsp

/-- Evaluation of the typographical misprint
$\int_{\overset{3}{T}}^{\overset{2}{\wideparen{\overset{2}{T}+g}}}
\prod_{r=0}^1 \tilde{Z}^2[\varphi_1^r(t)]\,\mathrm{d}t$ printed in row $p = 3$ of
Equation `(3.10)` in `main.tex` (line 485): it equals
$(\overset{2}{T} - \overset{1}{T}) + g$, which is strictly greater than $g$ since
$\overset{1}{T} < \overset{2}{T}$. -/
theorem reverselyIteratedEnergy_row3_col2_misprint_gt (hφ : IsJacobsLadder φ₁ T₁) {T g : ℝ}
    (hT : T₁ ≤ T) (hg : 0 ≤ g) :
    ∫ t in (revIter φ₁ T₁ 3 T)..(revIter φ₁ T₁ 2 (revIter φ₁ T₁ 2 T + g)),
      iteratedSquaredProduct φ₁ 2 t =
      (revIter φ₁ T₁ 2 T - revIter φ₁ T₁ 1 T) + g ∧
    g < ∫ t in (revIter φ₁ T₁ 3 T)..(revIter φ₁ T₁ 2 (revIter φ₁ T₁ 2 T + g)),
      iteratedSquaredProduct φ₁ 2 t := by
  set a : ℝ := revIter φ₁ T₁ 3 T
  set b : ℝ := revIter φ₁ T₁ 2 (revIter φ₁ T₁ 2 T + g)
  have h12 : revIter φ₁ T₁ 1 T < revIter φ₁ T₁ 2 T := revIter_lt_revIter_succ hφ hT 1
  have hab : a ≤ b := by
    have ha_eq : a = revIter φ₁ T₁ 2 (revIter φ₁ T₁ 1 T) := by
      dsimp only [a]
      rw [revIter_def, Function.iterate_succ_apply, ← revIter_def, revIter_one]
    rw [ha_eq]
    exact revIter_le_of_le hφ (mem_Ici_revIter hφ hT 1) (by linarith) 2
  have ha_ge : revIter φ₁ T₁ 2 T₁ ≤ a := revIter_base_le_revIter_left hφ hT (by omega)
  have hsub_Ici : Set.uIcc a b ⊆ Set.Ici (revIter φ₁ T₁ 2 T₁) := by
    rw [Set.uIcc_of_le hab]
    intro x hx
    exact Set.mem_Ici.mpr (ha_ge.trans hx.1)
  have hint : IntervalIntegrable (iteratedSquaredProduct φ₁ 2) volume a b :=
    ((continuousOn_iteratedSquaredProduct hφ 2).mono hsub_Ici).intervalIntegrable
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (φ₁^[2]) (iteratedSquaredProduct φ₁ 2 x) x :=
    fun x hx ↦ hasDerivAt_iterate_jacobsLadder hφ 2 (Set.mem_Ici.mp (hsub_Ici hx))
  have h_eval : ∫ t in a..b, iteratedSquaredProduct φ₁ 2 t =
      (revIter φ₁ T₁ 2 T - revIter φ₁ T₁ 1 T) + g := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hb_eval : φ₁^[2] b = revIter φ₁ T₁ 2 T + g :=
      iterate_apply_revIter_self hφ (by linarith [mem_Ici_revIter hφ hT 2]) 2
    have ha_eval : φ₁^[2] a = revIter φ₁ T₁ 1 T :=
      iterate_apply_revIter hφ hT (by omega)
    rw [hb_eval, ha_eval]
    ring
  exact ⟨h_eval, by linarith⟩

end Papers.arxiv_1412_2941
