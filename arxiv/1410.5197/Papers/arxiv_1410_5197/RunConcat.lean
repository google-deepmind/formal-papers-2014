module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kartzow, "The field of the Reals
   and the Random Graph are not Finite-Word Ordinal-Automatic", arXiv:1410.5197,
   https://arxiv.org/abs/1410.5197. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1410_5197.Defs

import Mathlib.Data.Finset.Max
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Ordinal.Principal

/-!
# Run Algebra and Ordinal Arithmetic Helpers for Pumping Lemmas

Provides reusable constant-word run operations (`concatConstRun`, `restrict_run_slice`,
`hasRun_repeat_loop`, `hasRun_iSup_nat`), `limSet` tail stabilization, and ordinal arithmetic
absorption lemmas used by `Pumping.lean`, `Closure.lean`, and `GrowthRate.lean`.
-/

namespace Papers.arxiv_1410_5197

open Ordinal Cardinal Set

universe u v w

public section

theorem ord_sub_pos {a b : Ordinal.{u}} (h : a < b) : 0 < b - a := by
  by_contra hle
  have h0 : b - a = 0 := le_antisymm (not_lt.mp hle) zero_le
  have hcancel := Ordinal.add_sub_cancel_of_le h.le
  rw [h0, add_zero] at hcancel
  exact h.ne hcancel

theorem exists_tail_mem_limSet {α : Ordinal.{u}} {Q : Type w} [Finite Q]
    (r : Iic α → Q) {β : Ordinal.{u}} (hβ : Order.IsSuccLimit β) :
    ∃ β₀ < β, ∀ ξ (h : ξ ≤ α), β₀ ≤ ξ → ξ < β → r ⟨ξ, mem_Iic.mpr h⟩ ∈ limSet r β := by
  have hnot : ∀ q : Q, q ∉ limSet r β →
      ∃ γ < β, ∀ ξ, γ < ξ → ξ < β → ∀ h : ξ ≤ α, r ⟨ξ, mem_Iic.mpr h⟩ ≠ q := by
    intro q hq
    rw [mem_limSet_iff] at hq
    push Not at hq
    rcases hq with ⟨γ, hγ, hrest⟩
    exact ⟨γ, hγ, hrest⟩
  let S : Set Q := {q | q ∉ limSet r β}
  have hSfin : S.Finite := Set.toFinite S
  choose f hf_lt hf_avoid using fun (q : S) => hnot q.1 q.2
  by_cases hSne : S.Nonempty
  · let F := (Set.finite_range f).toFinset
    have hFne : F.Nonempty := by
      rcases hSne with ⟨q, hq⟩
      exact ⟨f ⟨q, hq⟩, (Set.finite_range f).mem_toFinset.mpr ⟨⟨q, hq⟩, rfl⟩⟩
    let γ := F.sup' hFne id
    have hγ_lt : γ < β := by
      rw [Finset.sup'_lt_iff]
      intro x hx
      rw [Set.Finite.mem_toFinset] at hx
      rcases hx with ⟨q, rfl⟩
      exact hf_lt q
    refine ⟨γ + 1, hβ.succ_lt hγ_lt, ?_⟩
    intro ξ hle hge hlt
    by_contra hnotin
    have hmem : f ⟨r ⟨ξ, mem_Iic.mpr hle⟩, hnotin⟩ ∈ F :=
      (Set.finite_range f).mem_toFinset.mpr ⟨⟨r ⟨ξ, mem_Iic.mpr hle⟩, hnotin⟩, rfl⟩
    have hf_le : f ⟨r ⟨ξ, mem_Iic.mpr hle⟩, hnotin⟩ ≤ γ := Finset.le_sup' (f := id) hmem
    exact hf_avoid ⟨r ⟨ξ, mem_Iic.mpr hle⟩, hnotin⟩ ξ
      (lt_of_le_of_lt hf_le (lt_of_lt_of_le (Order.lt_succ γ) hge)) hlt hle rfl
  · rw [Set.not_nonempty_iff_eq_empty] at hSne
    refine ⟨0, hβ.bot_lt, ?_⟩
    intro ξ hle _ _
    by_contra hnotin
    have : r ⟨ξ, mem_Iic.mpr hle⟩ ∈ S := hnotin
    rw [hSne] at this
    exact this

theorem add_omegaPow_mul {k : ℕ} {β α : Ordinal.{u}}
    (hβ : β < Ordinal.omega0 ^ (k : Ordinal.{u})) (hα : 1 ≤ α) :
    β + Ordinal.omega0 ^ (k : Ordinal.{u}) * α = Ordinal.omega0 ^ (k : Ordinal.{u}) * α := by
  have h1 : α = 1 + (α - 1) := (Ordinal.add_sub_cancel_of_le hα).symm
  conv_lhs => rw [h1, mul_add, mul_one, ← add_assoc, Ordinal.add_omega0_opow hβ]
  conv_rhs => rw [h1, mul_add, mul_one]

theorem mul_omegaPow_eq_of_lt {k : ℕ} {δ : Ordinal.{u}}
    (hδ0 : 0 < δ) (hδ : δ < Ordinal.omega0 ^ (k : Ordinal.{u})) :
    ∃ j : ℕ, j < k ∧ δ * Ordinal.omega0 ^ ((k - j : ℕ) : Ordinal.{u}) =
      Ordinal.omega0 ^ (k : Ordinal.{u}) := by
  have hlog_lt : Ordinal.log Ordinal.omega0 δ < (k : Ordinal.{u}) :=
    (Ordinal.lt_opow_iff_log_lt Ordinal.one_lt_omega0 hδ0.ne').mp hδ
  have hlog_lt_ω : Ordinal.log Ordinal.omega0 δ < Ordinal.omega0 :=
    hlog_lt.trans (Ordinal.natCast_lt_omega0 k)
  obtain ⟨j, hj⟩ := Ordinal.lt_omega0.mp hlog_lt_ω
  have hjk : j < k := by
    have : (j : Ordinal.{u}) < (k : Ordinal.{u}) := hj ▸ hlog_lt
    exact_mod_cast this
  refine ⟨j, hjk, ?_⟩
  have hk_split : ((k - j : ℕ) : Ordinal.{u}) = 1 + ((k - j - 1 : ℕ) : Ordinal.{u}) := by
    have : k - j = 1 + (k - j - 1) := by omega
    exact_mod_cast this
  have hstep : δ * Ordinal.omega0 = Ordinal.omega0 ^ ((j + 1 : ℕ) : Ordinal.{u}) := by
    have h := Ordinal.mul_eq_opow_log_succ hδ0.ne' Ordinal.isPrincipal_mul_omega0
      (by exact_mod_cast Ordinal.natCast_lt_omega0 2)
    rw [h, hj]
    congr 1
  rw [hk_split, Ordinal.opow_add, Ordinal.opow_one, ← mul_assoc, hstep, ← Ordinal.opow_add]
  congr 1
  have : (j + 1) + (k - j - 1) = k := by omega
  exact_mod_cast this

theorem omega1_dvd_of_uncountable_cof {α : Ordinal.{u}}
    (hα : HasUncountableCofinality α) : Ordinal.omega.{u} 1 ∣ α := by
  rw [Ordinal.dvd_iff_mod_eq_zero]
  by_contra hne
  have hdiv := Ordinal.div_add_mod α (Ordinal.omega.{u} 1)
  have hcof : α.cof = (α % Ordinal.omega.{u} 1).cof := by
    conv_lhs => rw [← hdiv]
    exact Ordinal.cof_add _ hne
  have hmod_lt : α % Ordinal.omega.{u} 1 < Ordinal.omega.{u} 1 :=
    Ordinal.mod_lt α (Ordinal.omega0_pos.trans Ordinal.omega0_lt_omega_one).ne'
  have hcnt : HasCountableCofinality (α % Ordinal.omega.{u} 1) :=
    hasCountableCofinality_of_lt_omega1 hmod_lt
  rw [hasUncountableCofinality_iff, hcof] at hα
  rw [hasCountableCofinality_iff] at hcnt
  exact not_lt_of_ge hcnt hα

theorem add_eq_of_uncountable_cof {α δ : Ordinal.{u}}
    (hα : HasUncountableCofinality α) (hδ : δ < Ordinal.omega.{u} 1) :
    δ + α = α := by
  obtain ⟨q, rfl⟩ := omega1_dvd_of_uncountable_cof hα
  have hq : 1 ≤ q := by
    by_contra hlt
    have hq0 : q = 0 := le_antisymm (Order.lt_succ_iff.mp (by simpa using not_le.mp hlt)) zero_le
    subst hq0
    rw [mul_zero] at hα
    exact (hasUncountableCofinality_iff_not_countable.mp hα) hasCountableCofinality_zero
  have hq1 : q = 1 + (q - 1) := (Ordinal.add_sub_cancel_of_le hq).symm
  have hadd : δ + Ordinal.omega.{u} 1 = Ordinal.omega.{u} 1 :=
    (Ordinal.isPrincipal_add_iff_add_left_eq_self.mp (Ordinal.isPrincipal_add_omega 1)) δ hδ
  conv_lhs => rw [hq1, mul_add, mul_one, ← add_assoc, hadd]
  conv_rhs => rw [hq1, mul_add, mul_one]

theorem mul_eq_of_uncountable_cof {α δ : Ordinal.{u}}
    (hα : HasUncountableCofinality α) (hδ0 : 0 < δ) (hδ : δ < Ordinal.omega.{u} 1) :
    δ * α = α := by
  obtain ⟨q, rfl⟩ := omega1_dvd_of_uncountable_cof hα
  have hmul : δ * Ordinal.omega.{u} 1 = Ordinal.omega.{u} 1 :=
    (Ordinal.isPrincipal_mul_iff_mul_left_eq.mp (Ordinal.isPrincipal_mul_omega 1)) δ hδ0 hδ
  rw [← mul_assoc, hmul]

theorem hasCountableCofinality_mul_omegaPow {k : ℕ} {α : Ordinal.{u}}
    (hα : HasCountableCofinality α) :
    HasCountableCofinality (Ordinal.omega0 ^ (k : Ordinal.{u}) * α) := by
  rcases eq_or_ne α 0 with rfl | hne
  · simpa using hasCountableCofinality_zero
  · by_cases hlim : Order.IsSuccLimit α
    · rw [hasCountableCofinality_iff,
        Ordinal.cof_mul (Ordinal.opow_ne_zero _ Ordinal.omega0_ne_zero) hlim.isSuccPrelimit]
      exact hasCountableCofinality_iff.mp hα
    · have hnot_pre : ¬ Order.IsSuccPrelimit α := fun hpre =>
        hlim ⟨fun hmin => hne (le_antisymm (hmin zero_le) zero_le), hpre⟩
      rw [Order.not_isSuccPrelimit_iff] at hnot_pre
      rcases hnot_pre with ⟨β, hβ⟩
      have hαeq : α = β + 1 := by rw [← Order.succ_eq_add_one, hβ.succ_eq]
      rw [hαeq, mul_add, mul_one, hasCountableCofinality_iff,
        Ordinal.cof_add _ (Ordinal.opow_ne_zero _ Ordinal.omega0_ne_zero)]
      exact hasCountableCofinality_iff.mp
        (hasCountableCofinality_of_lt_omega1 (omegaPow_lt_omega1 k))

theorem hasCountableCofinality_omega_mul {α : Ordinal.{u}}
    (hα : HasCountableCofinality α) :
    HasCountableCofinality (Ordinal.omega0 * α) := by
  simpa [Ordinal.opow_one] using hasCountableCofinality_mul_omegaPow (k := 1) hα

/-- A run on `constWord α σ` whose values on the closed interval `[0, α]` all lie in `P`. -/
def HasRunIn {Q : Type w} {Γ : Type v} (A : OrdinalAutomaton Q Γ)
    (P : Set Q) (σ : Γ) (α : Ordinal.{u}) (q q' : Q) : Prop :=
  ∃ r : Iic α → Q, A.IsRun (constWord α σ) r ∧
    r ⟨0, mem_Iic.mpr zero_le⟩ = q ∧ r ⟨α, mem_Iic.mpr le_rfl⟩ = q' ∧
    ∀ β, r β ∈ P

theorem hasRunIn_iff {Q : Type w} {Γ : Type v} {A : OrdinalAutomaton Q Γ}
    {P : Set Q} {σ : Γ} {α : Ordinal.{u}} {q q' : Q} :
    HasRunIn A P σ α q q' ↔
      ∃ r : Iic α → Q, A.IsRun (constWord α σ) r ∧
        r ⟨0, mem_Iic.mpr zero_le⟩ = q ∧ r ⟨α, mem_Iic.mpr le_rfl⟩ = q' ∧
        ∀ β, r β ∈ P := by
  rfl

theorem hasRunIn_mono {Q : Type w} {Γ : Type v} {A : OrdinalAutomaton Q Γ}
    {P P' : Set Q} (hPP' : P ⊆ P') {σ : Γ} {α : Ordinal.{u}} {q q' : Q}
    (h : HasRunIn A P σ α q q') : HasRunIn A P' σ α q q' := by
  rcases h with ⟨r, hrun, h0, h1, hP⟩
  exact ⟨r, hrun, h0, h1, fun β => hPP' (hP β)⟩

theorem hasRunIn_univ_iff {Q : Type w} {Γ : Type v} {A : OrdinalAutomaton Q Γ}
    {σ : Γ} {α : Ordinal.{u}} {q q' : Q} :
    HasRunIn A Set.univ σ α q q' ↔ A.HasRun q (constWord α σ) q' := by
  rw [hasRunIn_iff, A.hasRun_iff]
  constructor
  · rintro ⟨r, hrun, h0, h1, _⟩; exact ⟨r, hrun, h0, h1⟩
  · rintro ⟨r, hrun, h0, h1⟩; exact ⟨r, hrun, h0, h1, fun _ => trivial⟩

theorem hasRunIn_zero_self {Q : Type w} {Γ : Type v} (A : OrdinalAutomaton Q Γ)
    {P : Set Q} {σ : Γ} {q : Q} (hq : q ∈ P) : HasRunIn A P σ (0 : Ordinal.{u}) q q := by
  refine ⟨fun _ => q, (A.isRun_iff).mpr ⟨?_, ?_⟩, rfl, rfl, fun _ => hq⟩
  · intro β h; exact absurd h (not_lt_of_ge zero_le)
  · intro β h hlim
    have h0 : β = 0 := le_antisymm h zero_le
    subst h0
    exact False.elim (hlim.1 (fun _ _ => zero_le))

/-- Explicit concatenation of two constant-word runs `r₁` on `α₁` and `r₂` on `α₂` meeting at
`r₁(α₁) = r₂(0)`. Returns the concatenated run together with pointwise evaluation equations on
the left prefix and shifted right suffix. -/
theorem concatConstRun {Q : Type w} {Γ : Type v} {A : OrdinalAutomaton Q Γ}
    {σ : Γ} {α₁ α₂ : Ordinal.{u}} {r₁ : Iic α₁ → Q} {r₂ : Iic α₂ → Q}
    (hrun₁ : A.IsRun (constWord α₁ σ) r₁) (hrun₂ : A.IsRun (constWord α₂ σ) r₂)
    (hjoin : r₁ ⟨α₁, mem_Iic.mpr le_rfl⟩ = r₂ ⟨0, mem_Iic.mpr zero_le⟩) :
    ∃ r : Iic (α₁ + α₂) → Q, A.IsRun (constWord (α₁ + α₂) σ) r ∧
      (∀ t (h : t ≤ α₁),
        r ⟨t, mem_Iic.mpr (h.trans (ord_le_add_right α₁ α₂))⟩ = r₁ ⟨t, mem_Iic.mpr h⟩) ∧
      (∀ ξ (h : ξ ≤ α₂),
        r ⟨α₁ + ξ, mem_Iic.mpr (add_le_add_right h α₁)⟩ = r₂ ⟨ξ, mem_Iic.mpr h⟩) := by
  obtain ⟨hstep₁, hlim₁⟩ := A.isRun_iff.mp hrun₁
  obtain ⟨hstep₂, hlim₂⟩ := A.isRun_iff.mp hrun₂
  let r : Iic (α₁ + α₂) → Q := fun β =>
    if h : β.1 ≤ α₁ then r₁ ⟨β.1, h⟩
    else r₂ ⟨β.1 - α₁, by
      have hge : α₁ ≤ β.1 := le_of_not_ge h
      have hle' : α₁ + (β.1 - α₁) ≤ α₁ + α₂ := by
        rw [Ordinal.add_sub_cancel_of_le hge]; exact β.2
      exact le_of_add_le_add_left hle'⟩
  have hr_le : ∀ β (h : β ≤ α₁),
      r ⟨β, mem_Iic.mpr (h.trans (ord_le_add_right α₁ α₂))⟩ = r₁ ⟨β, mem_Iic.mpr h⟩ := by
    intro β h; simp [r, h]
  have hr_add : ∀ ξ (h : ξ ≤ α₂),
      r ⟨α₁ + ξ, mem_Iic.mpr (add_le_add_right h α₁)⟩ = r₂ ⟨ξ, mem_Iic.mpr h⟩ := by
    intro ξ h
    by_cases h0 : ξ = 0
    · subst h0; simp [r, hjoin]
    · have hnot : ¬ (α₁ + ξ ≤ α₁) := fun hle =>
        h0 (le_antisymm (by simpa using hle) zero_le)
      simp [r, hnot, Ordinal.add_sub_cancel]
  refine ⟨r, A.isRun_iff.mpr ⟨?_, ?_⟩, hr_le, hr_add⟩
  · intro β hlt
    by_cases hlt1 : β < α₁
    · rw [constWord_apply, hr_le β hlt1.le, hr_le (β + 1) (Order.succ_le_of_lt hlt1)]
      simpa [constWord_apply] using hstep₁ β hlt1
    · have hge : α₁ ≤ β := not_lt.mp hlt1
      set ξ := β - α₁
      have hβeq : β = α₁ + ξ := (Ordinal.add_sub_cancel_of_le hge).symm
      have hξlt : ξ < α₂ := lt_of_add_lt_add_left (by rwa [← hβeq])
      have hsucc : β + 1 = α₁ + (ξ + 1) := by rw [hβeq, add_assoc]
      have heq1 : r ⟨β, mem_Iic.mpr hlt.le⟩ = r₂ ⟨ξ, mem_Iic.mpr hξlt.le⟩ := by
        convert hr_add ξ hξlt.le using 2; ext; exact hβeq
      have heq2 : r ⟨β + 1, mem_Iic.mpr (Order.succ_le_of_lt hlt)⟩ =
          r₂ ⟨ξ + 1, mem_Iic.mpr (Order.succ_le_of_lt hξlt)⟩ := by
        convert hr_add (ξ + 1) (Order.succ_le_of_lt hξlt) using 2; ext; exact hsucc
      rw [constWord_apply, heq1, heq2]
      simpa [constWord_apply] using hstep₂ ξ hξlt
  · intro β hle hβlim
    by_cases hle1 : β ≤ α₁
    · rw [hr_le β hle1]
      have hls : limSet r β = limSet r₁ β := by
        ext a; simp only [mem_limSet_iff]
        constructor <;> intro ha β' hβ'
        · obtain ⟨β'', hlt1, hlt2, _, hv⟩ := ha β' hβ'
          refine ⟨β'', hlt1, hlt2, hlt2.le.trans hle1, ?_⟩
          simpa [hr_le β'' (hlt2.le.trans hle1)] using hv
        · obtain ⟨β'', hlt1, hlt2, h3, hv⟩ := ha β' hβ'
          refine ⟨β'', hlt1, hlt2, h3.trans (ord_le_add_right α₁ α₂), ?_⟩
          simpa [hr_le β'' h3] using hv
      rw [hls]
      exact hlim₁ β hle1 hβlim
    · have hgt : α₁ < β := not_le.mp hle1
      set ξ := β - α₁
      have hβeq : β = α₁ + ξ := (Ordinal.add_sub_cancel_of_le hgt.le).symm
      have hξle : ξ ≤ α₂ := le_of_add_le_add_left (by rwa [← hβeq])
      have hξpos : 0 < ξ := ord_sub_pos hgt
      have hξlim : Order.IsSuccLimit ξ := by
        refine ⟨fun hmin => hξpos.ne' (le_antisymm (hmin zero_le) zero_le),
          Order.isSuccPrelimit_iff_succ_lt.mpr ?_⟩
        intro η hη
        have hlt' : α₁ + η < β := by rw [hβeq]; exact add_lt_add_right hη α₁
        have hsucc : (α₁ + η) + 1 < β := hβlim.succ_lt hlt'
        rw [hβeq, add_assoc] at hsucc
        exact lt_of_add_lt_add_left hsucc
      have heq_r : r ⟨β, mem_Iic.mpr hle⟩ = r₂ ⟨ξ, mem_Iic.mpr hξle⟩ := by
        convert hr_add ξ hξle using 2; ext; exact hβeq
      have hls : limSet r β = limSet r₂ ξ := by
        have h1' : limSet r β = limSet r (α₁ + ξ) := by rw [← hβeq]
        rw [h1', limSet_shift_eq r hξlim hξle]
        ext a; simp only [mem_limSet_iff]
        constructor <;> intro ha ξ' hξ'
        · obtain ⟨ξ'', hlt1, hlt2, h3, hv⟩ := ha ξ' hξ'
          exact ⟨ξ'', hlt1, hlt2, h3, by simpa [hr_add ξ'' h3] using hv⟩
        · obtain ⟨ξ'', hlt1, hlt2, h3, hv⟩ := ha ξ' hξ'
          exact ⟨ξ'', hlt1, hlt2, h3, by simpa [hr_add ξ'' h3] using hv⟩
      rw [heq_r, hls]
      exact hlim₂ ξ hξle hξlim

theorem hasRunIn_add {Q : Type w} {Γ : Type v} {A : OrdinalAutomaton Q Γ}
    {P : Set Q} {σ : Γ} {α₁ α₂ : Ordinal.{u}} {q₁ q₂ q₃ : Q}
    (h1 : HasRunIn A P σ α₁ q₁ q₂) (h2 : HasRunIn A P σ α₂ q₂ q₃) :
    HasRunIn A P σ (α₁ + α₂) q₁ q₃ := by
  rcases h1 with ⟨r₁, hr₁_run, hr₁0, hr₁end, hr₁P⟩
  rcases h2 with ⟨r₂, hr₂_run, hr₂0, hr₂end, hr₂P⟩
  obtain ⟨r, hrun, hr_le, hr_add⟩ := concatConstRun hr₁_run hr₂_run (hr₁end.trans hr₂0.symm)
  refine ⟨r, hrun, (hr_le 0 zero_le).trans hr₁0, (hr_add α₂ le_rfl).trans hr₂end, fun t => ?_⟩
  by_cases h : t.1 ≤ α₁
  · have := hr_le t.1 h
    rw [this]; exact hr₁P _
  · have hge : α₁ ≤ t.1 := le_of_not_ge h
    have hξle : t.1 - α₁ ≤ α₂ := le_of_add_le_add_left (by
      rw [Ordinal.add_sub_cancel_of_le hge]; exact t.2)
    have heq : r t = r₂ ⟨t.1 - α₁, mem_Iic.mpr hξle⟩ := by
      convert hr_add (t.1 - α₁) hξle using 2; ext; exact (Ordinal.add_sub_cancel_of_le hge).symm
    rw [heq]; exact hr₂P _

theorem restrict_run_slice {Q : Type w} {Γ : Type v} {A : OrdinalAutomaton Q Γ}
    {σ : Γ} {α γ δ : Ordinal.{u}} (hγδ : γ ≤ δ) (hδα : δ ≤ α)
    {r : Iic α → Q} (hrun : A.IsRun (constWord α σ) r) :
    A.IsRun (constWord (δ - γ) σ)
      (fun ξ : Iic (δ - γ) => r ⟨γ + ξ.1, mem_Iic.mpr (by
        calc γ + ξ.1 ≤ γ + (δ - γ) := add_le_add_right ξ.2 γ
          _ = δ := Ordinal.add_sub_cancel_of_le hγδ
          _ ≤ α := hδα)⟩) := by
  obtain ⟨hstep, hlim⟩ := A.isRun_iff.mp hrun
  refine A.isRun_iff.mpr ⟨?_, ?_⟩
  · intro ξ hξ
    have hlt : γ + ξ < α := by
      calc γ + ξ < γ + (δ - γ) := add_lt_add_right hξ γ
        _ = δ := Ordinal.add_sub_cancel_of_le hγδ
        _ ≤ α := hδα
    have h := hstep (γ + ξ) hlt
    have hadd : γ + (ξ + 1) = (γ + ξ) + 1 := (add_assoc γ ξ 1).symm
    simpa [constWord_apply, hadd] using h
  · intro ξ hξ hξlim
    have hlim' : Order.IsSuccLimit (γ + ξ) := Ordinal.isSuccLimit_add γ hξlim
    have hle : γ + ξ ≤ α := by
      calc γ + ξ ≤ γ + (δ - γ) := add_le_add_right hξ γ
        _ = δ := Ordinal.add_sub_cancel_of_le hγδ
        _ ≤ α := hδα
    have h := hlim (γ + ξ) hle hlim'
    have heq : limSet r (γ + ξ) =
        limSet (fun t : Iic (δ - γ) => r ⟨γ + t.1, mem_Iic.mpr (by
          calc γ + t.1 ≤ γ + (δ - γ) := add_le_add_right t.2 γ
            _ = δ := Ordinal.add_sub_cancel_of_le hγδ
            _ ≤ α := hδα)⟩) ξ := by
      ext a; simp only [mem_limSet_iff]
      constructor
      · intro ha ξ' hξ'
        obtain ⟨β'', h1, h2, _, hval⟩ := ha (γ + ξ') (add_lt_add_right hξ' γ)
        have hge : γ ≤ β'' := (ord_le_add_right γ ξ').trans h1.le
        have hsub1 : ξ' < β'' - γ :=
          lt_of_add_lt_add_left (by rw [Ordinal.add_sub_cancel_of_le hge]; exact h1)
        have hsub2 : β'' - γ < ξ :=
          lt_of_add_lt_add_left (by rw [Ordinal.add_sub_cancel_of_le hge]; exact h2)
        refine ⟨β'' - γ, hsub1, hsub2, hsub2.le.trans hξ, ?_⟩
        convert hval using 2; ext; exact Ordinal.add_sub_cancel_of_le hge
      · intro ha β' hβ'
        by_cases hlt : β' < γ
        · obtain ⟨ξ'', _, hξ''2, hle2, hval⟩ := ha 0 hξlim.bot_lt
          refine ⟨γ + ξ'', lt_of_lt_of_le hlt (ord_le_add_right γ ξ''),
            add_lt_add_right hξ''2 γ, ?_, hval⟩
          calc γ + ξ'' ≤ γ + (δ - γ) := add_le_add_right hle2 γ
            _ = δ := Ordinal.add_sub_cancel_of_le hγδ
            _ ≤ α := hδα
        · have hge : γ ≤ β' := not_lt.mp hlt
          have hsub_lt : β' - γ < ξ :=
            lt_of_add_lt_add_left (by rw [Ordinal.add_sub_cancel_of_le hge]; exact hβ')
          obtain ⟨ξ'', h1, h2, hle2, hval⟩ := ha (β' - γ) hsub_lt
          refine ⟨γ + ξ'', ?_, add_lt_add_right h2 γ, ?_, hval⟩
          · calc β' = γ + (β' - γ) := (Ordinal.add_sub_cancel_of_le hge).symm
              _ < γ + ξ'' := add_lt_add_right h1 γ
          · calc γ + ξ'' ≤ γ + (δ - γ) := add_le_add_right hle2 γ
              _ = δ := Ordinal.add_sub_cancel_of_le hγδ
              _ ≤ α := hδα
    rwa [← heq]

theorem hasRunIn_slice {Q : Type w} {Γ : Type v} {A : OrdinalAutomaton Q Γ}
    {P : Set Q} {σ : Γ} {α γ δ : Ordinal.{u}} (hγδ : γ ≤ δ) (hδα : δ ≤ α)
    {r : Iic α → Q} (hrun : A.IsRun (constWord α σ) r)
    (hP : ∀ ξ (h : ξ ≤ α), γ ≤ ξ → ξ ≤ δ → r ⟨ξ, mem_Iic.mpr h⟩ ∈ P) :
    HasRunIn A P σ (δ - γ) (r ⟨γ, mem_Iic.mpr (hγδ.trans hδα)⟩)
      (r ⟨δ, mem_Iic.mpr hδα⟩) := by
  refine ⟨fun ξ => r ⟨γ + ξ.1, mem_Iic.mpr (by
      calc γ + ξ.1 ≤ γ + (δ - γ) := add_le_add_right ξ.2 γ
        _ = δ := Ordinal.add_sub_cancel_of_le hγδ
        _ ≤ α := hδα)⟩,
    restrict_run_slice hγδ hδα hrun, ?_, ?_, ?_⟩
  · simp
  · have hadd : γ + (δ - γ) = δ := Ordinal.add_sub_cancel_of_le hγδ
    exact congrArg r (Subtype.ext hadd)
  · intro ξ
    have hleδ : γ + ξ.1 ≤ δ := by
      calc γ + ξ.1 ≤ γ + (δ - γ) := add_le_add_right ξ.2 γ
        _ = δ := Ordinal.add_sub_cancel_of_le hγδ
    exact hP (γ + ξ.1) (hleδ.trans hδα) (ord_le_add_right γ ξ.1) hleδ

/-- Repeating a loop run `r_loop` on `δ > 0` from `q` to `q` with exact half-open image `M`
any ordinal `η ≥ 1` times (including uncountable cofinality). -/
theorem hasRun_repeat_loop {Q : Type w} {Γ : Type v} {A : OrdinalAutomaton Q Γ}
    {M : Set Q} {σ : Γ} {δ η : Ordinal.{u}} (hδ : 0 < δ) (hη : 1 ≤ η)
    {q s₁ : Q} {r_loop : Iic δ → Q}
    (hrun : A.IsRun (constWord δ σ) r_loop)
    (hr0 : r_loop ⟨0, mem_Iic.mpr zero_le⟩ = q)
    (hrδ : r_loop ⟨δ, mem_Iic.mpr le_rfl⟩ = q)
    (himg_sub : ∀ ξ (h : ξ < δ), r_loop ⟨ξ, mem_Iic.mpr h.le⟩ ∈ M)
    (himg_cov : ∀ m ∈ M, ∃ ξ, ∃ h : ξ < δ, r_loop ⟨ξ, mem_Iic.mpr h.le⟩ = m)
    (hlim_q : A.limStep M q)
    (hlim_end : Order.IsSuccLimit η → A.limStep M s₁)
    (hsucc_end : ¬ Order.IsSuccLimit η → s₁ = q) :
    ∃ R : Iic (δ * η) → Q, A.IsRun (constWord (δ * η) σ) R ∧
      R ⟨0, mem_Iic.mpr zero_le⟩ = q ∧ R ⟨δ * η, mem_Iic.mpr le_rfl⟩ = s₁ ∧
      (∀ ξ (h : ξ < δ * η), R ⟨ξ, mem_Iic.mpr h.le⟩ ∈ M) ∧
      (∀ m ∈ M, ∃ ξ, ∃ h : ξ < δ * η, R ⟨ξ, mem_Iic.mpr h.le⟩ = m) := by
  obtain ⟨hstep, hlim⟩ := A.isRun_iff.mp hrun
  let R : Iic (δ * η) → Q := fun ξ =>
    if h : ξ.1 < δ * η then r_loop ⟨ξ.1 % δ, mem_Iic.mpr (Ordinal.mod_lt ξ.1 hδ.ne').le⟩
    else s₁
  have hR_lt : ∀ ξ (h : ξ < δ * η),
      R ⟨ξ, mem_Iic.mpr h.le⟩ = r_loop ⟨ξ % δ, mem_Iic.mpr (Ordinal.mod_lt ξ hδ.ne').le⟩ := by
    intro ξ h; simp [R, h]
  have hR_end : R ⟨δ * η, mem_Iic.mpr le_rfl⟩ = s₁ := by simp [R]
  have hδη_pos : 0 < δ * η := mul_pos hδ (lt_of_lt_of_le zero_lt_one hη)
  have hR_zero : R ⟨0, mem_Iic.mpr zero_le⟩ = q := by
    rw [hR_lt 0 hδη_pos]; simpa using hr0
  have hR_mul : ∀ a (ha : a < η), R ⟨δ * a, mem_Iic.mpr (mul_le_mul_right ha.le δ)⟩ = q := by
    intro a ha
    rw [hR_lt (δ * a) (mul_lt_mul_of_pos_left ha hδ)]
    have hmod : (δ * a) % δ = 0 := by simp
    simpa [hmod] using hr0
  have hR_block : ∀ a (ha : a < η) b (hb : b < δ),
      R ⟨δ * a + b, mem_Iic.mpr (by
        have : δ * a + b < δ * a + δ := add_lt_add_right hb (δ * a)
        have hle : δ * a + δ ≤ δ * η := by
          rw [← mul_add_one]; exact mul_le_mul_right (Order.succ_le_of_lt ha) δ
        exact (this.trans_le hle).le)⟩ = r_loop ⟨b, mem_Iic.mpr hb.le⟩ := by
    intro a ha b hb
    have hlt : δ * a + b < δ * η := by
      have h1 : δ * a + b < δ * a + δ := add_lt_add_right hb (δ * a)
      have h2 : δ * a + δ ≤ δ * η := by
        rw [← mul_add_one]; exact mul_le_mul_right (Order.succ_le_of_lt ha) δ
      exact h1.trans_le h2
    rw [hR_lt (δ * a + b) hlt]
    simp [Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt hb]
  refine ⟨R, A.isRun_iff.mpr ⟨?_, ?_⟩, hR_zero, hR_end, ?_, ?_⟩
  · intro ξ hξ
    set a := ξ / δ
    set b := ξ % δ
    have hξeq : δ * a + b = ξ := Ordinal.div_add_mod ξ δ
    have hb : b < δ := Ordinal.mod_lt ξ hδ.ne'
    have ha : a < η := (Ordinal.lt_mul_iff_div_lt hδ.ne').mp hξ
    have h1 : R ⟨ξ, mem_Iic.mpr hξ.le⟩ = r_loop ⟨b, mem_Iic.mpr hb.le⟩ := by
      rw [hR_lt ξ hξ]
    have h2 : R ⟨ξ + 1, mem_Iic.mpr (Order.succ_le_of_lt hξ)⟩ =
        r_loop ⟨b + 1, mem_Iic.mpr (Order.succ_le_of_lt hb)⟩ := by
      rcases eq_or_lt_of_le (Order.succ_le_of_lt hb) with hbeq | hblt
      · rw [Order.succ_eq_add_one] at hbeq
        have hξ1 : ξ + 1 = δ * (a + 1) := by
          rw [← hξeq, add_assoc, hbeq, ← mul_add_one]
        rcases eq_or_lt_of_le (Order.succ_le_of_lt ha) with haeq | halt
        · rw [Order.succ_eq_add_one] at haeq
          have hξend : ξ + 1 = δ * η := by rw [hξ1, haeq]
          have hη_notlim : ¬ Order.IsSuccLimit η := by
            rw [← haeq, ← Order.succ_eq_add_one]; exact Order.not_isSuccLimit_succ a
          have hs1 : s₁ = q := hsucc_end hη_notlim
          have heq_end : R ⟨ξ + 1, mem_Iic.mpr (Order.succ_le_of_lt hξ)⟩ = s₁ := by
            convert hR_end using 2; ext; exact hξend
          rw [heq_end, hs1]
          convert hrδ.symm using 2; ext; exact hbeq
        · have heq_mul : R ⟨ξ + 1, mem_Iic.mpr (Order.succ_le_of_lt hξ)⟩ = q := by
            convert hR_mul (a + 1) halt using 2; ext; exact hξ1
          rw [heq_mul]
          convert hrδ.symm using 2; ext; exact hbeq
      · have hξ1 : ξ + 1 = δ * a + (b + 1) := by rw [← hξeq, add_assoc]
        convert hR_block a ha (b + 1) hblt using 2; ext; exact hξ1
    rw [constWord_apply, h1, h2]
    simpa [constWord_apply] using hstep b hb
  · intro ξ hle hξlim
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rw [hR_end]
      by_cases hηlim : Order.IsSuccLimit η
      · have hls : limSet R (δ * η) = M := by
          ext m; rw [mem_limSet_iff]; constructor
          · intro hm
            obtain ⟨ζ, _, h2, _, hval⟩ := hm 0 (mul_pos hδ hηlim.bot_lt)
            rw [← hval, hR_lt ζ h2]
            exact himg_sub _ (Ordinal.mod_lt ζ hδ.ne')
          · intro hm β' hβ'
            obtain ⟨b, hb, hrb⟩ := himg_cov m hm
            have ha' : β' / δ < η := (Ordinal.lt_mul_iff_div_lt hδ.ne').mp hβ'
            have ha1 : β' / δ + 1 < η := hηlim.succ_lt ha'
            have hlt1 : β' < δ * (β' / δ + 1) + b := by
              have hdiv := Ordinal.div_add_mod β' δ
              have hmod := Ordinal.mod_lt β' hδ.ne'
              calc β' = δ * (β' / δ) + β' % δ := hdiv.symm
                _ < δ * (β' / δ) + δ := add_lt_add_right hmod _
                _ = δ * (β' / δ + 1) := (mul_add_one δ _).symm
                _ ≤ δ * (β' / δ + 1) + b := ord_le_add_right _ _
            have hlt2 : δ * (β' / δ + 1) + b < δ * η := by
              have h1 : δ * (β' / δ + 1) + b < δ * (β' / δ + 1) + δ := add_lt_add_right hb _
              rw [← mul_add_one] at h1
              exact h1.trans_le (mul_le_mul_right (Order.succ_le_of_lt ha1) δ)
            refine ⟨δ * (β' / δ + 1) + b, hlt1, hlt2, hlt2.le, ?_⟩
            rw [hR_block (β' / δ + 1) ha1 b hb, hrb]
        rw [hls]
        exact hlim_end hηlim
      · have hηne : η ≠ 0 := (lt_of_lt_of_le zero_lt_one hη).ne'
        have hnot_pre : ¬ Order.IsSuccPrelimit η := fun hpre =>
          hηlim ⟨fun hmin => hηne (le_antisymm (hmin zero_le) zero_le), hpre⟩
        rw [Order.not_isSuccPrelimit_iff] at hnot_pre
        rcases hnot_pre with ⟨η', hη'⟩
        have hηeq : η = η' + 1 := by rw [← Order.succ_eq_add_one, hη'.succ_eq]
        have hδlim : Order.IsSuccLimit δ := by
          refine ⟨fun hmin => hδ.ne' (le_antisymm (hmin zero_le) zero_le),
            Order.isSuccPrelimit_iff_succ_lt.mpr ?_⟩
          intro b hb
          have hlt' : δ * η' + b < δ * η := by
            rw [hηeq, mul_add_one]; exact add_lt_add_right hb _
          have hs := hξlim.succ_lt hlt'
          rw [Order.succ_eq_add_one] at hs ⊢
          rw [hηeq, mul_add_one, add_assoc] at hs
          exact lt_of_add_lt_add_left hs
        have hls : limSet R (δ * η) = limSet r_loop δ := by
          have h1 : δ * η = δ * η' + δ := by rw [hηeq, mul_add_one]
          have hη'lt : η' < η := by rw [hηeq]; exact Order.lt_succ η'
          ext m; simp only [mem_limSet_iff]
          constructor
          · intro hm b' hb'
            obtain ⟨ζ, hlt1, hlt2, _, hval⟩ := hm (δ * η' + b')
              (by rw [h1]; exact add_lt_add_right hb' _)
            have hge : δ * η' ≤ ζ := (ord_le_add_right _ _).trans hlt1.le
            have hsub1 : b' < ζ - δ * η' :=
              lt_of_add_lt_add_left (by rw [Ordinal.add_sub_cancel_of_le hge]; exact hlt1)
            have hsub2 : ζ - δ * η' < δ :=
              lt_of_add_lt_add_left (by rw [Ordinal.add_sub_cancel_of_le hge, ← h1]; exact hlt2)
            refine ⟨ζ - δ * η', hsub1, hsub2, hsub2.le, ?_⟩
            have hζeq : ζ = δ * η' + (ζ - δ * η') := (Ordinal.add_sub_cancel_of_le hge).symm
            have hEq : R ⟨ζ, mem_Iic.mpr hlt2.le⟩ =
                r_loop ⟨ζ - δ * η', mem_Iic.mpr hsub2.le⟩ := by
              convert hR_block η' hη'lt (ζ - δ * η') hsub2 using 2; ext; exact hζeq
            rwa [← hEq]
          · intro hm β' hβ'
            by_cases hlt' : β' < δ * η'
            · obtain ⟨b'', _, hb''2, _, hval⟩ := hm 0 hδlim.bot_lt
              refine ⟨δ * η' + b'', lt_of_lt_of_le hlt' (ord_le_add_right _ _),
                by rw [h1]; exact add_lt_add_right hb''2 _,
                by rw [h1]; exact (add_lt_add_right hb''2 _).le, ?_⟩
              rw [hR_block η' hη'lt b'' hb''2, hval]
            · have hge : δ * η' ≤ β' := not_lt.mp hlt'
              have hsub_lt : β' - δ * η' < δ :=
                lt_of_add_lt_add_left (by rw [Ordinal.add_sub_cancel_of_le hge, ← h1]; exact hβ')
              obtain ⟨b'', hlt1, hlt2, _, hval⟩ := hm (β' - δ * η') hsub_lt
              refine ⟨δ * η' + b'', ?_, by rw [h1]; exact add_lt_add_right hlt2 _,
                by rw [h1]; exact (add_lt_add_right hlt2 _).le, ?_⟩
              · calc β' = δ * η' + (β' - δ * η') := (Ordinal.add_sub_cancel_of_le hge).symm
                  _ < δ * η' + b'' := add_lt_add_right hlt1 _
              · rw [hR_block η' hη'lt b'' hlt2, hval]
        rw [hls, hsucc_end hηlim, ← hrδ]
        exact hlim δ le_rfl hδlim
    · set a := ξ / δ
      set b := ξ % δ
      have hξeq : δ * a + b = ξ := Ordinal.div_add_mod ξ δ
      have hb : b < δ := Ordinal.mod_lt ξ hδ.ne'
      have ha : a < η := (Ordinal.lt_mul_iff_div_lt hδ.ne').mp hlt
      by_cases hb0 : b = 0
      · have hξmul : ξ = δ * a := by rw [← hξeq, hb0, add_zero]
        have ha0 : a ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hξmul
          exact hξlim.1 (fun _ _ => by rw [hξmul]; exact zero_le)
        have hRξ : R ⟨ξ, mem_Iic.mpr hlt.le⟩ = q := by
          convert hR_mul a ha using 2; ext; exact hξmul
        rw [hRξ]
        by_cases halim : Order.IsSuccLimit a
        · have hls : limSet R ξ = M := by
            rw [hξmul]
            ext m; rw [mem_limSet_iff]; constructor
            · intro hm
              obtain ⟨ζ, _, h2, _, hval⟩ := hm 0 (mul_pos hδ halim.bot_lt)
              have hζlt : ζ < δ * η := h2.trans (mul_lt_mul_of_pos_left ha hδ)
              rw [← hval, hR_lt ζ hζlt]
              exact himg_sub _ (Ordinal.mod_lt ζ hδ.ne')
            · intro hm β' hβ'
              obtain ⟨c, hc, hrc⟩ := himg_cov m hm
              have ha' : β' / δ < a := (Ordinal.lt_mul_iff_div_lt hδ.ne').mp hβ'
              have ha1 : β' / δ + 1 < a := halim.succ_lt ha'
              have hlt1 : β' < δ * (β' / δ + 1) + c := by
                have hdiv := Ordinal.div_add_mod β' δ
                have hmod := Ordinal.mod_lt β' hδ.ne'
                calc β' = δ * (β' / δ) + β' % δ := hdiv.symm
                  _ < δ * (β' / δ) + δ := add_lt_add_right hmod _
                  _ = δ * (β' / δ + 1) := (mul_add_one δ _).symm
                  _ ≤ δ * (β' / δ + 1) + c := ord_le_add_right _ _
              have hlt2 : δ * (β' / δ + 1) + c < δ * a := by
                have h1 : δ * (β' / δ + 1) + c < δ * (β' / δ + 1) + δ := add_lt_add_right hc _
                rw [← mul_add_one] at h1
                exact h1.trans_le (mul_le_mul_right (Order.succ_le_of_lt ha1) δ)
              refine ⟨δ * (β' / δ + 1) + c, hlt1, hlt2,
                (hlt2.trans (mul_lt_mul_of_pos_left ha hδ)).le, ?_⟩
              rw [hR_block (β' / δ + 1) (ha1.trans ha) c hc, hrc]
          rw [hls]
          exact hlim_q
        · have hnot_pre : ¬ Order.IsSuccPrelimit a := fun hpre =>
            halim ⟨fun hmin => ha0 (le_antisymm (hmin zero_le) zero_le), hpre⟩
          rw [Order.not_isSuccPrelimit_iff] at hnot_pre
          rcases hnot_pre with ⟨a', ha'⟩
          have haeq : a = a' + 1 := by rw [← Order.succ_eq_add_one, ha'.succ_eq]
          have ha'lt : a' < η := (by rw [haeq]; exact Order.lt_succ a' : a' < a).trans ha
          have hδlim : Order.IsSuccLimit δ := by
            refine ⟨fun hmin => hδ.ne' (le_antisymm (hmin zero_le) zero_le),
              Order.isSuccPrelimit_iff_succ_lt.mpr ?_⟩
            intro c hc
            have hlt' : δ * a' + c < ξ := by
              rw [hξmul, haeq, mul_add_one]; exact add_lt_add_right hc _
            have hs := hξlim.succ_lt hlt'
            rw [Order.succ_eq_add_one] at hs ⊢
            rw [hξmul, haeq, mul_add_one, add_assoc] at hs
            exact lt_of_add_lt_add_left hs
          have hls : limSet R ξ = limSet r_loop δ := by
            have h1 : ξ = δ * a' + δ := by rw [hξmul, haeq, mul_add_one]
            ext m; simp only [mem_limSet_iff]
            constructor
            · intro hm c' hc'
              obtain ⟨ζ, hlt1, hlt2, _, hval⟩ := hm (δ * a' + c')
                (by rw [h1]; exact add_lt_add_right hc' _)
              have hge : δ * a' ≤ ζ := (ord_le_add_right _ _).trans hlt1.le
              have hsub1 : c' < ζ - δ * a' :=
                lt_of_add_lt_add_left (by rw [Ordinal.add_sub_cancel_of_le hge]; exact hlt1)
              have hsub2 : ζ - δ * a' < δ :=
                lt_of_add_lt_add_left (by rw [Ordinal.add_sub_cancel_of_le hge, ← h1]; exact hlt2)
              refine ⟨ζ - δ * a', hsub1, hsub2, hsub2.le, ?_⟩
              have hζeq : ζ = δ * a' + (ζ - δ * a') := (Ordinal.add_sub_cancel_of_le hge).symm
              have hEq : R ⟨ζ, mem_Iic.mpr (hlt2.trans hlt).le⟩ =
                  r_loop ⟨ζ - δ * a', mem_Iic.mpr hsub2.le⟩ := by
                convert hR_block a' ha'lt (ζ - δ * a') hsub2 using 2; ext; exact hζeq
              rwa [← hEq]
            · intro hm β' hβ'
              by_cases hlt' : β' < δ * a'
              · obtain ⟨c'', _, hc''2, _, hval⟩ := hm 0 hδlim.bot_lt
                refine ⟨δ * a' + c'', lt_of_lt_of_le hlt' (ord_le_add_right _ _),
                  by rw [h1]; exact add_lt_add_right hc''2 _,
                  (lt_trans (by rw [h1]; exact add_lt_add_right hc''2 _) hlt).le, ?_⟩
                rw [hR_block a' ha'lt c'' hc''2, hval]
              · have hge : δ * a' ≤ β' := not_lt.mp hlt'
                have hsub_lt : β' - δ * a' < δ :=
                  lt_of_add_lt_add_left (by rw [Ordinal.add_sub_cancel_of_le hge, ← h1]; exact hβ')
                obtain ⟨c'', hlt1, hlt2, _, hval⟩ := hm (β' - δ * a') hsub_lt
                refine ⟨δ * a' + c'', ?_, by rw [h1]; exact add_lt_add_right hlt2 _,
                  (lt_trans (by rw [h1]; exact add_lt_add_right hlt2 _) hlt).le, ?_⟩
                · calc β' = δ * a' + (β' - δ * a') := (Ordinal.add_sub_cancel_of_le hge).symm
                    _ < δ * a' + c'' := add_lt_add_right hlt1 _
                · rw [hR_block a' ha'lt c'' hlt2, hval]
          rw [hls, ← hrδ]
          exact hlim δ le_rfl hδlim
      · have hblim : Order.IsSuccLimit b := by
          refine ⟨fun hmin => hb0 (le_antisymm (hmin zero_le) zero_le),
            Order.isSuccPrelimit_iff_succ_lt.mpr ?_⟩
          intro c hc
          have hlt' : δ * a + c < ξ := by rw [← hξeq]; exact add_lt_add_right hc _
          have hs := hξlim.succ_lt hlt'
          rw [Order.succ_eq_add_one] at hs ⊢
          rw [← hξeq, add_assoc] at hs
          exact lt_of_add_lt_add_left hs
        have hRξ : R ⟨ξ, mem_Iic.mpr hlt.le⟩ = r_loop ⟨b, mem_Iic.mpr hb.le⟩ := by
          rw [hR_lt ξ hlt]
        have hls : limSet R ξ = limSet r_loop b := by
          ext m; simp only [mem_limSet_iff]
          constructor
          · intro hm c' hc'
            obtain ⟨ζ, hlt1, hlt2, _, hval⟩ := hm (δ * a + c')
              (by rw [← hξeq]; exact add_lt_add_right hc' _)
            have hge : δ * a ≤ ζ := (ord_le_add_right _ _).trans hlt1.le
            have hsub1 : c' < ζ - δ * a :=
              lt_of_add_lt_add_left (by rw [Ordinal.add_sub_cancel_of_le hge]; exact hlt1)
            have hsub2 : ζ - δ * a < b :=
              lt_of_add_lt_add_left (by rw [Ordinal.add_sub_cancel_of_le hge, hξeq]; exact hlt2)
            refine ⟨ζ - δ * a, hsub1, hsub2, (hsub2.trans hb).le, ?_⟩
            have hζeq : ζ = δ * a + (ζ - δ * a) := (Ordinal.add_sub_cancel_of_le hge).symm
            have hEq : R ⟨ζ, mem_Iic.mpr (hlt2.trans hlt).le⟩ =
                r_loop ⟨ζ - δ * a, mem_Iic.mpr (hsub2.trans hb).le⟩ := by
              convert hR_block a ha (ζ - δ * a) (hsub2.trans hb) using 2; ext; exact hζeq
            rwa [← hEq]
          · intro hm β' hβ'
            by_cases hlt' : β' < δ * a
            · obtain ⟨c'', _, hc''2, _, hval⟩ := hm 0 hblim.bot_lt
              refine ⟨δ * a + c'', lt_of_lt_of_le hlt' (ord_le_add_right _ _),
                by rw [← hξeq]; exact add_lt_add_right hc''2 _,
                (lt_trans (by rw [← hξeq]; exact add_lt_add_right hc''2 _) hlt).le, ?_⟩
              rw [hR_block a ha c'' (hc''2.trans hb), hval]
            · have hge : δ * a ≤ β' := not_lt.mp hlt'
              have hsub_lt : β' - δ * a < b :=
                lt_of_add_lt_add_left (by rw [Ordinal.add_sub_cancel_of_le hge, hξeq]; exact hβ')
              obtain ⟨c'', hlt1, hlt2, _, hval⟩ := hm (β' - δ * a) hsub_lt
              refine ⟨δ * a + c'', ?_, by rw [← hξeq]; exact add_lt_add_right hlt2 _,
                (lt_trans (by rw [← hξeq]; exact add_lt_add_right hlt2 _) hlt).le, ?_⟩
              · calc β' = δ * a + (β' - δ * a) := (Ordinal.add_sub_cancel_of_le hge).symm
                  _ < δ * a + c'' := add_lt_add_right hlt1 _
              · rw [hR_block a ha c'' (hlt2.trans hb), hval]
        rw [hRξ, hls]
        exact hlim b hb.le hblim
  · intro ξ hξ
    rw [hR_lt ξ hξ]
    exact himg_sub _ (Ordinal.mod_lt ξ hδ.ne')
  · intro m hm
    obtain ⟨b, hb, hrb⟩ := himg_cov m hm
    have hlt : δ * 0 + b < δ * η := by
      rw [mul_zero, zero_add]
      exact hb.trans_le (by simpa using mul_le_mul_right hη δ)
    refine ⟨δ * 0 + b, hlt, ?_⟩
    rw [hR_block 0 (lt_of_lt_of_le zero_lt_one hη) b hb, hrb]

/-- Concatenating `ω` runs on strictly increasing breakpoints `γ 0 = 0 < γ 1 < ...` with
`α = ⨆ n, γ n`. -/
theorem hasRun_iSup_nat {Q : Type w} {Γ : Type v} {A : OrdinalAutomaton Q Γ}
    {σ : Γ} {γ : ℕ → Ordinal.{u}} (hγ0 : γ 0 = 0) (hγ_mono : StrictMono γ)
    {q : ℕ → Q} {r_seg : ∀ n : ℕ, Iic (γ (n + 1) - γ n) → Q}
    (hrun : ∀ n, A.IsRun (constWord (γ (n + 1) - γ n) σ) (r_seg n))
    (hr0 : ∀ n, r_seg n ⟨0, mem_Iic.mpr zero_le⟩ = q n)
    (hr1 : ∀ n, r_seg n ⟨γ (n + 1) - γ n, mem_Iic.mpr le_rfl⟩ = q (n + 1))
    {s₁ : Q}
    (hlim_end : A.limStep
      {x | ∀ N : ℕ, ∃ n ≥ N, ∃ ξ, ∃ h : ξ < γ (n + 1) - γ n,
        r_seg n ⟨ξ, mem_Iic.mpr h.le⟩ = x} s₁) :
    ∃ R : Iic (⨆ n, γ n) → Q, A.IsRun (constWord (⨆ n, γ n) σ) R ∧
      R ⟨0, mem_Iic.mpr zero_le⟩ = q 0 ∧ R ⟨⨆ n, γ n, mem_Iic.mpr le_rfl⟩ = s₁ ∧
      (∀ ξ (h : ξ < ⨆ n, γ n), ∃ n, ∃ ζ, ∃ hζ : ζ < γ (n + 1) - γ n,
        R ⟨ξ, mem_Iic.mpr h.le⟩ = r_seg n ⟨ζ, mem_Iic.mpr hζ.le⟩) ∧
      (∀ n ζ (hζ : ζ < γ (n + 1) - γ n), ∃ ξ, ∃ h : ξ < ⨆ m, γ m,
        R ⟨ξ, mem_Iic.mpr h.le⟩ = r_seg n ⟨ζ, mem_Iic.mpr hζ.le⟩) := by
  classical
  set α := ⨆ n, γ n
  have hbdd : BddAbove (range γ) := Ordinal.bddAbove_of_small
  have hγ_lt : ∀ n, γ n < α := fun n =>
    lt_of_lt_of_le (hγ_mono (Nat.lt_succ_self n)) (le_ciSup hbdd (n + 1))
  have hex_seg : ∀ ξ < α, ∃ n : ℕ, γ n ≤ ξ ∧ ξ < γ (n + 1) := by
    intro ξ hξ
    have hex : ∃ m, ξ < γ m := by
      by_contra hnone; push Not at hnone
      exact not_lt_of_ge (ciSup_le hnone) hξ
    set m := Nat.find hex with hm_def
    have hm : ξ < γ m := Nat.find_spec hex
    have hm0 : m ≠ 0 := by
      intro h0; rw [h0, hγ0] at hm; exact not_lt_of_ge zero_le hm
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    have hlt_find : n < Nat.find hex := by rw [← hm_def, hn]; exact Nat.lt_succ_self n
    have hle : γ n ≤ ξ := not_lt.mp (Nat.find_min hex hlt_find)
    rw [hn] at hm
    exact ⟨n, hle, hm⟩
  let segIdx (ξ : Ordinal.{u}) (hξ : ξ < α) : ℕ := Classical.choose (hex_seg ξ hξ)
  have hseg_spec : ∀ ξ (hξ : ξ < α),
      γ (segIdx ξ hξ) ≤ ξ ∧ ξ < γ (segIdx ξ hξ + 1) :=
    fun ξ hξ => Classical.choose_spec (hex_seg ξ hξ)
  have hseg_uniq : ∀ ξ (hξ : ξ < α) n, γ n ≤ ξ → ξ < γ (n + 1) → segIdx ξ hξ = n := by
    intro ξ hξ n h1 h2
    obtain ⟨h3, h4⟩ := hseg_spec ξ hξ
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact not_lt_of_ge ((hγ_mono.monotone (Nat.succ_le_of_lt hlt)).trans h1) h4
    · exact not_lt_of_ge ((hγ_mono.monotone (Nat.succ_le_of_lt hgt)).trans h3) h2
  let R : Iic α → Q := fun ξ =>
    if h : ξ.1 < α then
      let n := segIdx ξ.1 h
      have hspec := hseg_spec ξ.1 h
      r_seg n ⟨ξ.1 - γ n, mem_Iic.mpr (by
        have hlt' : γ n + (ξ.1 - γ n) < γ n + (γ (n + 1) - γ n) := by
          rw [Ordinal.add_sub_cancel_of_le hspec.1,
            Ordinal.add_sub_cancel_of_le (hγ_mono (Nat.lt_succ_self n)).le]
          exact hspec.2
        exact (lt_of_add_lt_add_left hlt').le)⟩
    else s₁
  have hR_seg : ∀ n ζ (hζ : ζ < γ (n + 1) - γ n),
      R ⟨γ n + ζ, mem_Iic.mpr (by
        have hlt : γ n + ζ < γ (n + 1) := by
          have := add_lt_add_right hζ (γ n)
          rwa [Ordinal.add_sub_cancel_of_le (hγ_mono (Nat.lt_succ_self n)).le] at this
        exact (hlt.trans (hγ_lt (n + 1))).le)⟩ = r_seg n ⟨ζ, mem_Iic.mpr hζ.le⟩ := by
    intro n ζ hζ
    have hlt1 : γ n + ζ < γ (n + 1) := by
      have := add_lt_add_right hζ (γ n)
      rwa [Ordinal.add_sub_cancel_of_le (hγ_mono (Nat.lt_succ_self n)).le] at this
    have hlt : γ n + ζ < α := hlt1.trans (hγ_lt (n + 1))
    have hidx : segIdx (γ n + ζ) hlt = n := hseg_uniq _ hlt n (ord_le_add_right _ _) hlt1
    dsimp only [R]
    simp only [hlt, ↓reduceDIte]
    have hsub : γ n + ζ - γ n = ζ := Ordinal.add_sub_cancel _ _
    generalize_proofs hp1
    revert hp1
    rw [hidx, hsub]
    intro _; rfl
  have hR_at : ∀ n, R ⟨γ n, mem_Iic.mpr (hγ_lt n).le⟩ = q n := by
    intro n
    have hpos : 0 < γ (n + 1) - γ n :=
      ord_sub_pos (hγ_mono (Nat.lt_succ_self n))
    have h := hR_seg n 0 hpos
    simpa [hr0 n] using h
  refine ⟨R, A.isRun_iff.mpr ⟨?_, ?_⟩, ?_, by simp [R], ?_, ?_⟩
  · intro ξ hξ
    set n := segIdx ξ hξ
    obtain ⟨h1, h2⟩ := hseg_spec ξ hξ
    set ζ := ξ - γ n
    have hξeq : ξ = γ n + ζ := (Ordinal.add_sub_cancel_of_le h1).symm
    have hζlt : ζ < γ (n + 1) - γ n := by
      apply lt_of_add_lt_add_left (a := γ n)
      rw [← hξeq, Ordinal.add_sub_cancel_of_le (hγ_mono (Nat.lt_succ_self n)).le]
      exact h2
    have hR1 : R ⟨ξ, mem_Iic.mpr hξ.le⟩ = r_seg n ⟨ζ, mem_Iic.mpr hζlt.le⟩ := by
      convert hR_seg n ζ hζlt using 2; ext; exact hξeq
    have hR2 : R ⟨ξ + 1, mem_Iic.mpr (Order.succ_le_of_lt hξ)⟩ =
        r_seg n ⟨ζ + 1, mem_Iic.mpr (Order.succ_le_of_lt hζlt)⟩ := by
      rcases eq_or_lt_of_le (Order.succ_le_of_lt hζlt) with hζeq | hζsucc
      · rw [Order.succ_eq_add_one] at hζeq
        have hξ1 : ξ + 1 = γ (n + 1) := by
          rw [hξeq, add_assoc, hζeq,
            Ordinal.add_sub_cancel_of_le (hγ_mono (Nat.lt_succ_self n)).le]
        have hEq : R ⟨ξ + 1, mem_Iic.mpr (Order.succ_le_of_lt hξ)⟩ = q (n + 1) := by
          convert hR_at (n + 1) using 2; ext; exact hξ1
        rw [hEq]
        convert (hr1 n).symm using 2; ext; exact hζeq
      · have hξ1 : ξ + 1 = γ n + (ζ + 1) := by rw [hξeq, add_assoc]
        convert hR_seg n (ζ + 1) hζsucc using 2; ext; exact hξ1
    rw [constWord_apply, hR1, hR2]
    simpa [constWord_apply] using (A.isRun_iff.mp (hrun n)).1 ζ hζlt
  · intro ξ hle hξlim
    rcases eq_or_lt_of_le hle with rfl | hlt
    · have hRend : R ⟨α, mem_Iic.mpr le_rfl⟩ = s₁ := by simp [R]
      rw [hRend]
      have hls : limSet R α =
          {x | ∀ N : ℕ, ∃ n ≥ N, ∃ ζ, ∃ h : ζ < γ (n + 1) - γ n,
            r_seg n ⟨ζ, mem_Iic.mpr h.le⟩ = x} := by
        ext x; rw [mem_limSet_iff, mem_ofPred_eq]
        constructor
        · intro hx N
          obtain ⟨β'', h1, h2, _, hval⟩ := hx (γ N) (hγ_lt N)
          set n := segIdx β'' h2
          obtain ⟨hs1, hs2⟩ := hseg_spec β'' h2
          have hnN : N ≤ n := by
            by_contra hltN
            have hleN : n + 1 ≤ N := Nat.succ_le_of_lt (not_le.mp hltN)
            exact not_lt_of_ge ((hγ_mono.monotone hleN).trans h1.le) hs2
          have hζlt : β'' - γ n < γ (n + 1) - γ n := by
            apply lt_of_add_lt_add_left (a := γ n)
            rw [Ordinal.add_sub_cancel_of_le hs1,
              Ordinal.add_sub_cancel_of_le (hγ_mono (Nat.lt_succ_self n)).le]
            exact hs2
          refine ⟨n, hnN, β'' - γ n, hζlt, ?_⟩
          have hβeq : β'' = γ n + (β'' - γ n) := (Ordinal.add_sub_cancel_of_le hs1).symm
          have hEq : R ⟨β'', mem_Iic.mpr h2.le⟩ = r_seg n ⟨β'' - γ n, mem_Iic.mpr hζlt.le⟩ := by
            convert hR_seg n (β'' - γ n) hζlt using 2; ext; exact hβeq
          rwa [← hEq]
        · intro hx β' hβ'
          set m := segIdx β' hβ'
          obtain ⟨_, hm2⟩ := hseg_spec β' hβ'
          obtain ⟨n, hn, ζ, hζ, hval⟩ := hx (m + 1)
          have hlt1 : β' < γ n + ζ :=
            hm2.trans_le ((hγ_mono.monotone hn).trans (ord_le_add_right _ _))
          have hlt2 : γ n + ζ < α := by
            have hstep : γ n + ζ < γ (n + 1) := by
              have := add_lt_add_right hζ (γ n)
              rwa [Ordinal.add_sub_cancel_of_le (hγ_mono (Nat.lt_succ_self n)).le] at this
            exact hstep.trans (hγ_lt (n + 1))
          refine ⟨γ n + ζ, hlt1, hlt2, hlt2.le, ?_⟩
          rw [hR_seg n ζ hζ, hval]
      rw [hls]
      exact hlim_end
    · set n := segIdx ξ hlt
      obtain ⟨h1, h2⟩ := hseg_spec ξ hlt
      rcases eq_or_lt_of_le h1 with heq | hgt
      · change γ n = ξ at heq
        have hn0 : n ≠ 0 := by
          intro h0; rw [h0, hγ0] at heq
          exact hξlim.1 (fun _ _ => by rw [← heq]; exact zero_le)
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn0
        have hξeq : ξ = γ (k + 1) := by rw [← heq, hk]
        have hRk : R ⟨ξ, mem_Iic.mpr hlt.le⟩ =
            r_seg k ⟨γ (k + 1) - γ k, mem_Iic.mpr le_rfl⟩ := by
          rw [hr1 k]
          convert hR_at (k + 1) using 2; ext; exact hξeq
        have hδlim : Order.IsSuccLimit (γ (k + 1) - γ k) := by
          have hpos : 0 < γ (k + 1) - γ k := ord_sub_pos (hγ_mono (Nat.lt_succ_self k))
          refine ⟨fun hmin => hpos.ne' (le_antisymm (hmin zero_le) zero_le),
            Order.isSuccPrelimit_iff_succ_lt.mpr ?_⟩
          intro η hη
          have hlt' : γ k + η < ξ := by
            rw [hξeq]
            have := add_lt_add_right hη (γ k)
            rwa [Ordinal.add_sub_cancel_of_le (hγ_mono (Nat.lt_succ_self k)).le] at this
          have hs := hξlim.succ_lt hlt'
          rw [Order.succ_eq_add_one] at hs ⊢
          rw [hξeq, add_assoc] at hs
          apply lt_of_add_lt_add_left (a := γ k)
          rwa [Ordinal.add_sub_cancel_of_le (hγ_mono (Nat.lt_succ_self k)).le]
        have hls : limSet R ξ = limSet (r_seg k) (γ (k + 1) - γ k) := by
          have hsub_cancel : γ k + (γ (k + 1) - γ k) = ξ := by
            rw [hξeq, Ordinal.add_sub_cancel_of_le (hγ_mono (Nat.lt_succ_self k)).le]
          ext x; simp only [mem_limSet_iff]
          constructor
          · intro hx ζ' hζ'
            obtain ⟨β'', hlt1, hlt2, _, hval⟩ := hx (γ k + ζ') (by
              rw [← hsub_cancel]; exact add_lt_add_right hζ' _)
            have hge : γ k ≤ β'' := (ord_le_add_right _ _).trans hlt1.le
            have hs1 : ζ' < β'' - γ k :=
              lt_of_add_lt_add_left (by rw [Ordinal.add_sub_cancel_of_le hge]; exact hlt1)
            have hs2 : β'' - γ k < γ (k + 1) - γ k :=
              lt_of_add_lt_add_left (by
                rw [Ordinal.add_sub_cancel_of_le hge, hsub_cancel]; exact hlt2)
            refine ⟨β'' - γ k, hs1, hs2, hs2.le, ?_⟩
            have hβeq : β'' = γ k + (β'' - γ k) := (Ordinal.add_sub_cancel_of_le hge).symm
            have hEq : R ⟨β'', mem_Iic.mpr (hlt2.trans hlt).le⟩ =
                r_seg k ⟨β'' - γ k, mem_Iic.mpr hs2.le⟩ := by
              convert hR_seg k (β'' - γ k) hs2 using 2; ext; exact hβeq
            rwa [← hEq]
          · intro hx β' hβ'
            by_cases hlt' : β' < γ k
            · obtain ⟨ζ'', _, hζ''2, _, hval⟩ := hx 0 hδlim.bot_lt
              refine ⟨γ k + ζ'', lt_of_lt_of_le hlt' (ord_le_add_right _ _),
                by rw [← hsub_cancel]; exact add_lt_add_right hζ''2 _,
                (lt_trans (by rw [← hsub_cancel]; exact add_lt_add_right hζ''2 _) hlt).le, ?_⟩
              rw [hR_seg k ζ'' hζ''2, hval]
            · have hge : γ k ≤ β' := not_lt.mp hlt'
              have hs_lt : β' - γ k < γ (k + 1) - γ k :=
                lt_of_add_lt_add_left (by
                  rw [Ordinal.add_sub_cancel_of_le hge, hsub_cancel]; exact hβ')
              obtain ⟨ζ'', hlt1, hlt2, _, hval⟩ := hx (β' - γ k) hs_lt
              refine ⟨γ k + ζ'', ?_, by rw [← hsub_cancel]; exact add_lt_add_right hlt2 _,
                (lt_trans (by rw [← hsub_cancel]; exact add_lt_add_right hlt2 _) hlt).le, ?_⟩
              · calc β' = γ k + (β' - γ k) := (Ordinal.add_sub_cancel_of_le hge).symm
                  _ < γ k + ζ'' := add_lt_add_right hlt1 _
              · rw [hR_seg k ζ'' hlt2, hval]
        rw [hRk, hls]
        exact (A.isRun_iff.mp (hrun k)).2 (γ (k + 1) - γ k) le_rfl hδlim
      · set ζ := ξ - γ n
        have hξeq : ξ = γ n + ζ := (Ordinal.add_sub_cancel_of_le hgt.le).symm
        have hζpos : 0 < ζ := ord_sub_pos hgt
        have hζlt : ζ < γ (n + 1) - γ n := by
          apply lt_of_add_lt_add_left (a := γ n)
          rw [← hξeq, Ordinal.add_sub_cancel_of_le (hγ_mono (Nat.lt_succ_self n)).le]
          exact h2
        have hζlim : Order.IsSuccLimit ζ := by
          refine ⟨fun hmin => hζpos.ne' (le_antisymm (hmin zero_le) zero_le),
            Order.isSuccPrelimit_iff_succ_lt.mpr ?_⟩
          intro η hη
          have hs := hξlim.succ_lt (by rw [hξeq]; exact add_lt_add_right hη _)
          rw [Order.succ_eq_add_one] at hs ⊢
          rw [hξeq, add_assoc] at hs
          exact lt_of_add_lt_add_left hs
        have hRn : R ⟨ξ, mem_Iic.mpr hlt.le⟩ = r_seg n ⟨ζ, mem_Iic.mpr hζlt.le⟩ := by
          convert hR_seg n ζ hζlt using 2; ext; exact hξeq
        have hls : limSet R ξ = limSet (r_seg n) ζ := by
          ext x; simp only [mem_limSet_iff]
          constructor
          · intro hx ζ' hζ'
            obtain ⟨β'', hlt1, hlt2, _, hval⟩ := hx (γ n + ζ')
              (by rw [hξeq]; exact add_lt_add_right hζ' _)
            have hge : γ n ≤ β'' := (ord_le_add_right _ _).trans hlt1.le
            have hs1 : ζ' < β'' - γ n :=
              lt_of_add_lt_add_left (by rw [Ordinal.add_sub_cancel_of_le hge]; exact hlt1)
            have hs2 : β'' - γ n < ζ :=
              lt_of_add_lt_add_left (by rw [Ordinal.add_sub_cancel_of_le hge, ← hξeq]; exact hlt2)
            refine ⟨β'' - γ n, hs1, hs2, (hs2.trans hζlt).le, ?_⟩
            have hβeq : β'' = γ n + (β'' - γ n) := (Ordinal.add_sub_cancel_of_le hge).symm
            have hEq : R ⟨β'', mem_Iic.mpr (hlt2.trans hlt).le⟩ =
                r_seg n ⟨β'' - γ n, mem_Iic.mpr (hs2.trans hζlt).le⟩ := by
              convert hR_seg n (β'' - γ n) (hs2.trans hζlt) using 2; ext; exact hβeq
            rwa [← hEq]
          · intro hx β' hβ'
            by_cases hlt' : β' < γ n
            · obtain ⟨ζ'', _, hζ''2, _, hval⟩ := hx 0 hζlim.bot_lt
              refine ⟨γ n + ζ'', lt_of_lt_of_le hlt' (ord_le_add_right _ _),
                by rw [hξeq]; exact add_lt_add_right hζ''2 _,
                (lt_trans (by rw [hξeq]; exact add_lt_add_right hζ''2 _) hlt).le, ?_⟩
              rw [hR_seg n ζ'' (hζ''2.trans hζlt), hval]
            · have hge : γ n ≤ β' := not_lt.mp hlt'
              have hs_lt : β' - γ n < ζ :=
                lt_of_add_lt_add_left (by rw [Ordinal.add_sub_cancel_of_le hge, ← hξeq]; exact hβ')
              obtain ⟨ζ'', hlt1, hlt2, _, hval⟩ := hx (β' - γ n) hs_lt
              refine ⟨γ n + ζ'', ?_, by rw [hξeq]; exact add_lt_add_right hlt2 _,
                (lt_trans (by rw [hξeq]; exact add_lt_add_right hlt2 _) hlt).le, ?_⟩
              · calc β' = γ n + (β' - γ n) := (Ordinal.add_sub_cancel_of_le hge).symm
                  _ < γ n + ζ'' := add_lt_add_right hlt1 _
              · rw [hR_seg n ζ'' (hlt2.trans hζlt), hval]
        rw [hRn, hls]
        exact (A.isRun_iff.mp (hrun n)).2 ζ hζlt.le hζlim
  · convert hR_at 0 using 2; ext; exact hγ0.symm
  · intro ξ hξ
    set n := segIdx ξ hξ
    obtain ⟨h1, h2⟩ := hseg_spec ξ hξ
    have hζlt : ξ - γ n < γ (n + 1) - γ n := by
      apply lt_of_add_lt_add_left (a := γ n)
      rw [Ordinal.add_sub_cancel_of_le h1,
        Ordinal.add_sub_cancel_of_le (hγ_mono (Nat.lt_succ_self n)).le]
      exact h2
    refine ⟨n, ξ - γ n, hζlt, ?_⟩
    convert hR_seg n (ξ - γ n) hζlt using 2; ext
    exact (Ordinal.add_sub_cancel_of_le h1).symm
  · intro n ζ hζ
    have hlt1 : γ n + ζ < γ (n + 1) := by
      have := add_lt_add_right hζ (γ n)
      rwa [Ordinal.add_sub_cancel_of_le (hγ_mono (Nat.lt_succ_self n)).le] at this
    exact ⟨γ n + ζ, hlt1.trans (hγ_lt (n + 1)), hR_seg n ζ hζ⟩

end

end Papers.arxiv_1410_5197
