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

public import Papers.arxiv_1410_5197.OrdDetectors
public import Papers.arxiv_1410_5197.Pumping
public import Papers.arxiv_1410_5197.WellOrder

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.SetTheory.Ordinal.Principal

/-!
# Complementation, First-Order Closure, and Injective Presentations below `ω₁ + ω^ω`

Proves unconditionally under standard Lean axioms:
- `exists_compl_automaton_le_omega1`: complementation of `(α)`-automata on finite-support words
  for all `α ≤ ω₁` via a deterministic matrix-stack automaton using `pumpingLemma_countable`.
- `exists_compl_automaton`: complementation for all `α < ω₁ + ω^ω` (`α < omegaPlus`), splitting
  at `ω₁` via `multOmegaPowAutomaton`, `exists_exactSmallOrd_automaton`, and `concatAutomaton`.
- `exists_compl_rel_automaton`, `exists_diff_rel_automaton`, `exists_forall_proj_automaton`:
  Boolean and first-order closure for `(α)`-automatic relations below `ω₁ + ω^ω`.
- `exists_injective_presentation`: every `(α)`-automatic structure for `α < ω₁ + ω^ω` admits an
  injective `(α)`-automatic presentation (selecting the `⊑`-least representative per equivalence
  class via `exists_wellOrder_automaton`).
-/

namespace Papers.arxiv_1410_5197

open Ordinal Set

universe u v w w' m

public section

private def blankMat {Q : Type w} {Γ : Type v} [Inhabited Γ]
    (A : OrdinalAutomaton Q Γ) (τ : Ordinal.{u}) : Set (Q × Q) :=
  {p | A.HasRun p.1 (constWord τ default) p.2}

private def matComp {Q : Type w} (M₁ M₂ : Set (Q × Q)) : Set (Q × Q) :=
  {p | ∃ q : Q, (p.1, q) ∈ M₁ ∧ (q, p.2) ∈ M₂}

private def matId {Q : Type w} : Set (Q × Q) :=
  {p | p.1 = p.2}

private theorem blankMat_zero {Q : Type w} {Γ : Type v} [Inhabited Γ]
    (A : OrdinalAutomaton Q Γ) : blankMat A (0 : Ordinal.{u}) = matId := by
  ext ⟨a, b⟩
  simp only [blankMat, matId, mem_ofPred_eq, A.hasRun_iff]
  constructor
  · rintro ⟨r, _, h0, h1⟩; exact h0.symm.trans h1
  · rintro rfl
    refine ⟨fun _ => a, A.isRun_iff.mpr ⟨fun β hβ => absurd hβ (not_lt_of_ge zero_le),
      fun β hle hlim => ?_⟩, rfl, rfl⟩
    have h0 : β = 0 := le_antisymm hle zero_le
    subst h0
    exact False.elim (hlim.1 fun _ _ => zero_le)

private theorem blankMat_one {Q : Type w} {Γ : Type v} [Inhabited Γ]
    (A : OrdinalAutomaton Q Γ) :
    blankMat A (1 : Ordinal.{u}) = {p | A.step p.1 default p.2} := by
  ext ⟨a, b⟩
  simp only [blankMat, mem_ofPred_eq, A.hasRun_iff]
  constructor
  · rintro ⟨r, hr, h0, h1⟩
    have hst := (A.isRun_iff.mp hr).1 0 zero_lt_one
    rw [constWord_apply, h0] at hst
    have hr1 : r ⟨0 + 1, mem_Iic.mpr (Order.succ_le_of_lt zero_lt_one)⟩ = b := by
      simpa using h1
    rwa [hr1] at hst
  · intro hst
    refine ⟨fun t => if t.1 = 0 then a else b, A.isRun_iff.mpr ⟨?_, ?_⟩, by simp, by simp⟩
    · intro β hβ
      have hβ0 : β = 0 := le_antisymm (Order.lt_succ_iff.mp (by simpa using hβ)) zero_le
      subst hβ0; simpa [constWord_apply] using hst
    · intro β hle hlim
      have h1le : (1 : Ordinal.{u}) ≤ β := by
        have h := Order.succ_le_of_lt hlim.bot_lt; simpa [Order.succ_eq_add_one] using h
      have hβ1 : β = 1 := le_antisymm hle h1le
      rw [hβ1] at hlim
      exact False.elim (Order.not_isSuccLimit_succ (0 : Ordinal.{u})
        (by rwa [Order.succ_eq_add_one, zero_add]))

private theorem blankMat_add {Q : Type w} {Γ : Type v} [Inhabited Γ]
    (A : OrdinalAutomaton Q Γ) (τ₁ τ₂ : Ordinal.{u}) :
    blankMat A (τ₁ + τ₂) = matComp (blankMat A τ₁) (blankMat A τ₂) := by
  ext ⟨a, b⟩
  simp only [blankMat, matComp, mem_ofPred_eq]
  rw [← A.hasRun_append_iff a b (constWord τ₁ default) (constWord τ₂ default)]
  refine A.hasRun_congr rfl a b _ _ fun β h1 h2 => ?_
  rw [constWord_apply]
  by_cases hlt : β < τ₁
  · rw [appendWord_left _ _ hlt, constWord_apply]
  · have hge : τ₁ ≤ β := not_lt.mp hlt
    have hsub : β - τ₁ < τ₂ :=
      lt_of_add_lt_add_left (by rw [Ordinal.add_sub_cancel_of_le hge]; exact h2)
    have hEq : appendWord (constWord τ₁ (default : Γ)) (constWord τ₂ (default : Γ)) ⟨β, h2⟩ =
        appendWord (constWord τ₁ (default : Γ)) (constWord τ₂ (default : Γ))
          ⟨τ₁ + (β - τ₁), add_lt_add_right hsub τ₁⟩ := by
      congr 1; ext; exact (Ordinal.add_sub_cancel_of_le hge).symm
    rw [hEq, appendWord_right _ _ hsub, constWord_apply]

private theorem blankMat_omegaPow_mul {Q : Type w} {Γ : Type v} [Fintype Q] [Inhabited Γ]
    (A : OrdinalAutomaton Q Γ) {η : Ordinal.{u}} (hη1 : 1 ≤ η)
    (hη : HasCountableCofinality η) :
    blankMat A (Ordinal.omega0 ^ (Fintype.card Q : Ordinal.{u}) * η) =
      blankMat A (Ordinal.omega0 ^ (Fintype.card Q : Ordinal.{u})) := by
  ext ⟨a, b⟩
  simp only [blankMat, mem_ofPred_eq]
  exact (pumpingLemma_countable A le_rfl hη1 hη a b default).symm

private noncomputable def ordTruncPow (j : ℕ) (τ : Ordinal.{u}) : Ordinal.{u} :=
  Ordinal.omega0 ^ (j : Ordinal.{u}) * (τ / Ordinal.omega0 ^ (j : Ordinal.{u}))

private theorem ordTruncPow_zero_arg (j : ℕ) : ordTruncPow j (0 : Ordinal.{u}) = 0 := by
  simp [ordTruncPow]

private theorem ordTruncPow_zero_idx (τ : Ordinal.{u}) : ordTruncPow 0 τ = τ := by
  simp [ordTruncPow]

private theorem ordTruncPow_succ_of_pos {j : ℕ} (hj : 1 ≤ j) (τ : Ordinal.{u}) :
    ordTruncPow j (τ + 1) = ordTruncPow j τ := by
  dsimp only [ordTruncPow]
  congr 1
  have hωj_pos : 0 < Ordinal.omega0 ^ (j : Ordinal.{u}) := Ordinal.opow_pos _ Ordinal.omega0_pos
  have hωj_lim : Order.IsSuccLimit (Ordinal.omega0 ^ (j : Ordinal.{u})) := by
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hj)
    have h1 : Ordinal.omega0 ^ ((j' + 1 : ℕ) : Ordinal.{u}) =
        Ordinal.omega0 ^ (j' : Ordinal.{u}) * Ordinal.omega0 := by
      rw [Nat.cast_add, Nat.cast_one, Ordinal.opow_add, Ordinal.opow_one]
    rw [h1]
    exact Ordinal.isSuccLimit_mul_right (Ordinal.opow_pos _ Ordinal.omega0_pos)
      Ordinal.isSuccLimit_omega0
  have hr_lt : τ % Ordinal.omega0 ^ (j : Ordinal.{u}) + 1 < Ordinal.omega0 ^ (j : Ordinal.{u}) := by
    rw [← Order.succ_eq_add_one]
    exact hωj_lim.succ_lt (Ordinal.mod_lt τ hωj_pos.ne')
  have hdiv : τ + 1 =
      Ordinal.omega0 ^ (j : Ordinal.{u}) * (τ / Ordinal.omega0 ^ (j : Ordinal.{u})) +
      (τ % Ordinal.omega0 ^ (j : Ordinal.{u}) + 1) := by
    rw [← add_assoc, Ordinal.div_add_mod]
  conv_lhs =>
    rw [hdiv, Ordinal.mul_add_div _ hωj_pos.ne', Ordinal.div_eq_zero_of_lt hr_lt, add_zero]

private theorem ordTruncPow_eq_self_of_dvd {j : ℕ} {τ : Ordinal.{u}}
    (hdvd : Ordinal.omega0 ^ (j : Ordinal.{u}) ∣ τ) : ordTruncPow j τ = τ := by
  dsimp only [ordTruncPow]
  have hmod : τ % Ordinal.omega0 ^ (j : Ordinal.{u}) = 0 :=
    Ordinal.dvd_iff_mod_eq_zero.mp hdvd
  have h := Ordinal.div_add_mod τ (Ordinal.omega0 ^ (j : Ordinal.{u}))
  rwa [hmod, add_zero] at h

private theorem ordTruncPow_add_lt {k j : ℕ} (hkj : k ≤ j) {θ ρ : Ordinal.{u}}
    (hθ : Ordinal.omega0 ^ (k : Ordinal.{u}) ∣ θ) (hρ : ρ < Ordinal.omega0 ^ (k : Ordinal.{u})) :
    ordTruncPow j (θ + ρ) = ordTruncPow j θ := by
  dsimp only [ordTruncPow]
  congr 1
  have hωj_pos : 0 < Ordinal.omega0 ^ (j : Ordinal.{u}) := Ordinal.opow_pos _ Ordinal.omega0_pos
  have hωk_pos : 0 < Ordinal.omega0 ^ (k : Ordinal.{u}) := Ordinal.opow_pos _ Ordinal.omega0_pos
  rcases eq_or_lt_of_le hkj with rfl | hlt
  · obtain ⟨q, rfl⟩ := hθ
    rw [Ordinal.mul_add_div _ hωk_pos.ne', Ordinal.div_eq_zero_of_lt hρ, add_zero,
      Ordinal.mul_div_cancel _ hωk_pos.ne']
  · have hωj_eq : Ordinal.omega0 ^ (j : Ordinal.{u}) =
        Ordinal.omega0 ^ (k : Ordinal.{u}) *
          Ordinal.omega0 ^ ((j - k : ℕ) : Ordinal.{u}) := by
      rw [← Ordinal.opow_add]
      congr 1; norm_cast; omega
    have hrem_lt : θ % Ordinal.omega0 ^ (j : Ordinal.{u}) + ρ <
        Ordinal.omega0 ^ (j : Ordinal.{u}) := by
      have hrm : θ % Ordinal.omega0 ^ (j : Ordinal.{u}) < Ordinal.omega0 ^ (j : Ordinal.{u}) :=
        Ordinal.mod_lt θ hωj_pos.ne'
      have hdiv_r : (θ % Ordinal.omega0 ^ (j : Ordinal.{u})) / Ordinal.omega0 ^ (k : Ordinal.{u}) <
          Ordinal.omega0 ^ ((j - k : ℕ) : Ordinal.{u}) :=
        (Ordinal.lt_mul_iff_div_lt hωk_pos.ne').mp (hωj_eq ▸ hrm)
      have hjk_lim : Order.IsSuccLimit (Ordinal.omega0 ^ ((j - k : ℕ) : Ordinal.{u})) := by
        obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt hlt).ne'
        rw [ht]
        have h1 : Ordinal.omega0 ^ ((t + 1 : ℕ) : Ordinal.{u}) =
            Ordinal.omega0 ^ (t : Ordinal.{u}) * Ordinal.omega0 := by
          rw [Nat.cast_add, Nat.cast_one, Ordinal.opow_add, Ordinal.opow_one]
        rw [h1]
        exact Ordinal.isSuccLimit_mul_right (Ordinal.opow_pos _ Ordinal.omega0_pos)
          Ordinal.isSuccLimit_omega0
      have hsucc_lt :
          (θ % Ordinal.omega0 ^ (j : Ordinal.{u})) / Ordinal.omega0 ^ (k : Ordinal.{u}) + 1 <
            Ordinal.omega0 ^ ((j - k : ℕ) : Ordinal.{u}) := by
        rw [← Order.succ_eq_add_one]; exact hjk_lim.succ_lt hdiv_r
      have hkdvd_r : Ordinal.omega0 ^ (k : Ordinal.{u}) ∣
          θ % Ordinal.omega0 ^ (j : Ordinal.{u}) := by
        obtain ⟨a, ha⟩ := hθ
        have hdiv : Ordinal.omega0 ^ (k : Ordinal.{u}) *
            (Ordinal.omega0 ^ ((j - k : ℕ) : Ordinal.{u}) *
              (θ / Ordinal.omega0 ^ (j : Ordinal.{u}))) +
            θ % Ordinal.omega0 ^ (j : Ordinal.{u}) = θ := by
          rw [← mul_assoc, ← hωj_eq, Ordinal.div_add_mod]
        have hsub : θ % Ordinal.omega0 ^ (j : Ordinal.{u}) =
            Ordinal.omega0 ^ (k : Ordinal.{u}) *
              (a - Ordinal.omega0 ^ ((j - k : ℕ) : Ordinal.{u}) *
                (θ / Ordinal.omega0 ^ (j : Ordinal.{u}))) := by
          have hle : Ordinal.omega0 ^ ((j - k : ℕ) : Ordinal.{u}) *
              (θ / Ordinal.omega0 ^ (j : Ordinal.{u})) ≤ a := by
            by_contra hgt
            have hlt' : a < Ordinal.omega0 ^ ((j - k : ℕ) : Ordinal.{u}) *
                (θ / Ordinal.omega0 ^ (j : Ordinal.{u})) := not_le.mp hgt
            have h1 := mul_lt_mul_of_pos_left hlt' hωk_pos
            rw [← ha] at h1
            have hle_θ : Ordinal.omega0 ^ (k : Ordinal.{u}) *
                (Ordinal.omega0 ^ ((j - k : ℕ) : Ordinal.{u}) *
                  (θ / Ordinal.omega0 ^ (j : Ordinal.{u}))) ≤ θ := by
              conv_rhs => rw [← hdiv]
              exact ord_le_add_right _ _
            exact not_lt_of_ge hle_θ h1
          have hmul : Ordinal.omega0 ^ (k : Ordinal.{u}) *
              (Ordinal.omega0 ^ ((j - k : ℕ) : Ordinal.{u}) *
                (θ / Ordinal.omega0 ^ (j : Ordinal.{u}))) +
              Ordinal.omega0 ^ (k : Ordinal.{u}) *
                (a - Ordinal.omega0 ^ ((j - k : ℕ) : Ordinal.{u}) *
                  (θ / Ordinal.omega0 ^ (j : Ordinal.{u}))) = θ := by
            rw [← mul_add, Ordinal.add_sub_cancel_of_le hle, ← ha]
          have hcancel := hdiv.trans hmul.symm
          exact add_left_cancel hcancel
        exact ⟨_, hsub⟩
      have hr_eq : Ordinal.omega0 ^ (k : Ordinal.{u}) *
          ((θ % Ordinal.omega0 ^ (j : Ordinal.{u})) / Ordinal.omega0 ^ (k : Ordinal.{u})) =
          θ % Ordinal.omega0 ^ (j : Ordinal.{u}) := ordTruncPow_eq_self_of_dvd hkdvd_r
      calc θ % Ordinal.omega0 ^ (j : Ordinal.{u}) + ρ
          < θ % Ordinal.omega0 ^ (j : Ordinal.{u}) + Ordinal.omega0 ^ (k : Ordinal.{u}) :=
            add_lt_add_right hρ _
        _ = Ordinal.omega0 ^ (k : Ordinal.{u}) *
              ((θ % Ordinal.omega0 ^ (j : Ordinal.{u})) /
                Ordinal.omega0 ^ (k : Ordinal.{u}) + 1) := by
            rw [mul_add_one, hr_eq]
        _ < Ordinal.omega0 ^ (k : Ordinal.{u}) *
              Ordinal.omega0 ^ ((j - k : ℕ) : Ordinal.{u}) :=
            mul_lt_mul_of_pos_left hsucc_lt hωk_pos
        _ = Ordinal.omega0 ^ (j : Ordinal.{u}) := hωj_eq.symm
    have hsplit : θ + ρ =
        Ordinal.omega0 ^ (j : Ordinal.{u}) * (θ / Ordinal.omega0 ^ (j : Ordinal.{u})) +
          (θ % Ordinal.omega0 ^ (j : Ordinal.{u}) + ρ) := by
      rw [← add_assoc, Ordinal.div_add_mod]
    conv_lhs => rw [hsplit, Ordinal.mul_add_div _ hωj_pos.ne',
      Ordinal.div_eq_zero_of_lt hrem_lt, add_zero]

private theorem ordTruncPow_add_omegaPow_gt {k j : ℕ} (hkj : k < j) {θ : Ordinal.{u}}
    (hθ : Ordinal.omega0 ^ (k : Ordinal.{u}) ∣ θ) :
    ordTruncPow j (θ + Ordinal.omega0 ^ (k : Ordinal.{u})) = ordTruncPow j θ := by
  have hωj_pos : 0 < Ordinal.omega0 ^ (j : Ordinal.{u}) := Ordinal.opow_pos _ Ordinal.omega0_pos
  have hωk_pos : 0 < Ordinal.omega0 ^ (k : Ordinal.{u}) := Ordinal.opow_pos _ Ordinal.omega0_pos
  have hωj_eq : Ordinal.omega0 ^ (j : Ordinal.{u}) =
      Ordinal.omega0 ^ (k : Ordinal.{u}) *
        Ordinal.omega0 ^ ((j - k : ℕ) : Ordinal.{u}) := by
    rw [← Ordinal.opow_add]; congr 1; norm_cast; omega
  have hjk_lim : Order.IsSuccLimit (Ordinal.omega0 ^ ((j - k : ℕ) : Ordinal.{u})) := by
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt hkj).ne'
    rw [ht]
    have h1 : Ordinal.omega0 ^ ((t + 1 : ℕ) : Ordinal.{u}) =
        Ordinal.omega0 ^ (t : Ordinal.{u}) * Ordinal.omega0 := by
      rw [Nat.cast_add, Nat.cast_one, Ordinal.opow_add, Ordinal.opow_one]
    rw [h1]
    exact Ordinal.isSuccLimit_mul_right (Ordinal.opow_pos _ Ordinal.omega0_pos)
      Ordinal.isSuccLimit_omega0
  have hrm : θ % Ordinal.omega0 ^ (j : Ordinal.{u}) < Ordinal.omega0 ^ (j : Ordinal.{u}) :=
    Ordinal.mod_lt θ hωj_pos.ne'
  have hdiv_r : (θ % Ordinal.omega0 ^ (j : Ordinal.{u})) / Ordinal.omega0 ^ (k : Ordinal.{u}) <
      Ordinal.omega0 ^ ((j - k : ℕ) : Ordinal.{u}) :=
    (Ordinal.lt_mul_iff_div_lt hωk_pos.ne').mp (hωj_eq ▸ hrm)
  have hsucc_lt : (θ % Ordinal.omega0 ^ (j : Ordinal.{u})) / Ordinal.omega0 ^ (k : Ordinal.{u}) +
      1 < Ordinal.omega0 ^ ((j - k : ℕ) : Ordinal.{u}) := by
    rw [← Order.succ_eq_add_one]; exact hjk_lim.succ_lt hdiv_r
  have hkdvd_r : Ordinal.omega0 ^ (k : Ordinal.{u}) ∣ θ % Ordinal.omega0 ^ (j : Ordinal.{u}) := by
    obtain ⟨a, ha⟩ := hθ
    have hdiv : Ordinal.omega0 ^ (k : Ordinal.{u}) *
        (Ordinal.omega0 ^ ((j - k : ℕ) : Ordinal.{u}) *
          (θ / Ordinal.omega0 ^ (j : Ordinal.{u}))) +
        θ % Ordinal.omega0 ^ (j : Ordinal.{u}) = θ := by
      rw [← mul_assoc, ← hωj_eq, Ordinal.div_add_mod]
    have hle : Ordinal.omega0 ^ ((j - k : ℕ) : Ordinal.{u}) *
        (θ / Ordinal.omega0 ^ (j : Ordinal.{u})) ≤ a := by
      by_contra hgt
      have h1 := mul_lt_mul_of_pos_left (not_le.mp hgt) hωk_pos
      rw [← ha] at h1
      have hle_θ : Ordinal.omega0 ^ (k : Ordinal.{u}) *
          (Ordinal.omega0 ^ ((j - k : ℕ) : Ordinal.{u}) *
            (θ / Ordinal.omega0 ^ (j : Ordinal.{u}))) ≤ θ := by
        conv_rhs => rw [← hdiv]
        exact ord_le_add_right _ _
      exact not_lt_of_ge hle_θ h1
    have hmul : Ordinal.omega0 ^ (k : Ordinal.{u}) *
        (Ordinal.omega0 ^ ((j - k : ℕ) : Ordinal.{u}) *
          (θ / Ordinal.omega0 ^ (j : Ordinal.{u}))) +
        Ordinal.omega0 ^ (k : Ordinal.{u}) *
          (a - Ordinal.omega0 ^ ((j - k : ℕ) : Ordinal.{u}) *
            (θ / Ordinal.omega0 ^ (j : Ordinal.{u}))) = θ := by
      rw [← mul_add, Ordinal.add_sub_cancel_of_le hle, ← ha]
    exact ⟨_, add_left_cancel (hdiv.trans hmul.symm)⟩
  have hr_eq : Ordinal.omega0 ^ (k : Ordinal.{u}) *
      ((θ % Ordinal.omega0 ^ (j : Ordinal.{u})) / Ordinal.omega0 ^ (k : Ordinal.{u})) =
      θ % Ordinal.omega0 ^ (j : Ordinal.{u}) := ordTruncPow_eq_self_of_dvd hkdvd_r
  have hrem_lt : θ % Ordinal.omega0 ^ (j : Ordinal.{u}) + Ordinal.omega0 ^ (k : Ordinal.{u}) <
      Ordinal.omega0 ^ (j : Ordinal.{u}) := by
    calc θ % Ordinal.omega0 ^ (j : Ordinal.{u}) + Ordinal.omega0 ^ (k : Ordinal.{u})
        = Ordinal.omega0 ^ (k : Ordinal.{u}) *
            ((θ % Ordinal.omega0 ^ (j : Ordinal.{u})) /
              Ordinal.omega0 ^ (k : Ordinal.{u}) + 1) := by
          rw [mul_add_one, hr_eq]
      _ < Ordinal.omega0 ^ (k : Ordinal.{u}) * Ordinal.omega0 ^ ((j - k : ℕ) : Ordinal.{u}) :=
          mul_lt_mul_of_pos_left hsucc_lt hωk_pos
      _ = Ordinal.omega0 ^ (j : Ordinal.{u}) := hωj_eq.symm
  dsimp only [ordTruncPow]
  congr 1
  have hsplit : θ + Ordinal.omega0 ^ (k : Ordinal.{u}) =
      Ordinal.omega0 ^ (j : Ordinal.{u}) * (θ / Ordinal.omega0 ^ (j : Ordinal.{u})) +
        (θ % Ordinal.omega0 ^ (j : Ordinal.{u}) + Ordinal.omega0 ^ (k : Ordinal.{u})) := by
    rw [← add_assoc, Ordinal.div_add_mod]
  conv_lhs => rw [hsplit, Ordinal.mul_add_div _ hωj_pos.ne',
    Ordinal.div_eq_zero_of_lt hrem_lt, add_zero]

/-- Deterministic subset/matrix-stack state used to complement `(α)`-automata for `α ≤ ω₁`. -/
@[ext]
private structure DetState (Q : Type w) (m : ℕ) where
  base : Set Q
  mat : Fin (m + 1) → Set (Q × Q)
  lvl : Fin (m + 1)

private noncomputable instance {Q : Type w} [Fintype Q] (m : ℕ) : Fintype (DetState Q m) := by
  classical
  let e : DetState Q m ≃ Set Q × (Fin (m + 1) → Set (Q × Q)) × Fin (m + 1) :=
    { toFun := fun s => (s.base, s.mat, s.lvl)
      invFun := fun t => ⟨t.1, t.2.1, t.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Fintype.ofEquiv _ e.symm

/-- Deterministic complementation automaton on `Γ^{(α)}` for `α ≤ ω₁` (parameterized by `α`, which
chooses the final acceptance matrix `T(ω₁)` when `α = ω₁` vs `s.mat 0` otherwise). -/
private noncomputable def detComplAutomaton {Q : Type w} {Γ : Type v}
    [Fintype Q] [Inhabited Γ] [DecidableEq Γ]
    (A : OrdinalAutomaton Q Γ) (α : Ordinal.{u}) :
    OrdinalAutomaton (DetState Q (Fintype.card Q)) Γ :=
  let m := Fintype.card Q
  { init := {⟨A.init, fun _ => matId, ⟨0, Nat.zero_lt_succ m⟩⟩}
    accept := {s |
      if α = Ordinal.omega.{u} 1 then
        ¬ ∃ q ∈ s.base, ∃ qf ∈ A.accept, (q, qf) ∈ blankMat A (Ordinal.omega.{u} 1)
      else
        ¬ ∃ q ∈ s.base, ∃ qf ∈ A.accept, (q, qf) ∈ s.mat ⟨0, Nat.zero_lt_succ m⟩}
    step := fun s a s' =>
      if a = default then
        s' = ⟨s.base,
          fun j => if j.1 = 0 then matComp (s.mat j) (blankMat A (1 : Ordinal.{u})) else s.mat j,
          ⟨0, Nat.zero_lt_succ m⟩⟩
      else
        s' = ⟨{q' | ∃ q ∈ s.base, ∃ r, (q, r) ∈ s.mat ⟨0, Nat.zero_lt_succ m⟩ ∧ A.step r a q'},
          fun _ => matId,
          ⟨0, Nat.zero_lt_succ m⟩⟩
    limStep := fun P s' =>
      P.Nonempty ∧
      (∀ s ∈ P, s.base = s'.base) ∧
      ∃ l_max : Fin (m + 1),
        (∃ s ∈ P, s.lvl = l_max) ∧
        (∀ s ∈ P, s.lvl ≤ l_max) ∧
        let k : ℕ := min m (l_max.1 + 1)
        have hk : k < m + 1 := Nat.lt_succ_of_le (min_le_left _ _)
        s'.lvl = ⟨k, hk⟩ ∧
        ∀ s ∈ P, ∀ j : Fin (m + 1),
          s'.mat j = if j.1 ≤ k then
            matComp (s.mat ⟨k, hk⟩) (blankMat A (Ordinal.omega0 ^ (k : Ordinal.{u})))
          else s.mat j }

/-- **Complementation for `α ≤ ω₁`**: every `(α)`-automatic language of finite-support words is
closed under complementation for every `α ≤ ω₁`. -/
theorem exists_compl_automaton_le_omega1 {α : Ordinal.{u}} (hα : α ≤ Ordinal.omega.{u} 1)
    {Q : Type w} {Γ : Type v} [Finite Q] [Inhabited Γ]
    (A : OrdinalAutomaton Q Γ) :
    ∃ (Q' : Type w) (_ : Fintype Q') (B : OrdinalAutomaton Q' Γ),
      B.language α = (A.language α)ᶜ := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  by_cases hempty : IsEmpty Q
  · let B_univ : OrdinalAutomaton (ULift.{w} Unit) Γ :=
      { init := Set.univ, accept := Set.univ, step := fun _ _ _ => True,
        limStep := fun _ _ => True }
    refine ⟨ULift.{w} Unit, inferInstance, B_univ, ?_⟩
    ext w
    rw [B_univ.mem_language_iff, Set.mem_compl_iff, A.mem_language_iff]
    constructor
    · intro _ ⟨q₀, _, _, _, _⟩; exact hempty.false q₀
    · intro _
      refine ⟨⟨()⟩, trivial, ⟨()⟩, trivial,
        B_univ.hasRun_iff.mpr ⟨fun _ => ⟨()⟩,
          B_univ.isRun_iff.mpr ⟨fun _ _ => trivial, fun _ _ _ => trivial⟩, rfl, rfl⟩⟩
  · have hm_pos : 1 ≤ Fintype.card Q := Fintype.card_pos_iff.mpr (not_isEmpty_iff.mp hempty)
    set m := Fintype.card Q
    let D := detComplAutomaton A α
    refine ⟨DetState Q m, inferInstance, D, ?_⟩
    ext w
    rw [D.mem_language_iff, Set.mem_compl_iff, A.mem_language_iff]
    let lastPos (β : Ordinal.{u}) : Ordinal.{u} :=
      let S := w.supp.filter (· < β)
      if h : S.Nonempty then S.max' h + 1 else 0
    have hlast_le : ∀ β, lastPos β ≤ β := by
      intro β
      dsimp only [lastPos]
      split_ifs with hSne
      · exact Order.succ_le_of_lt (Finset.mem_filter.mp (Finset.max'_mem _ hSne)).2
      · exact zero_le
    have hlast_lt_of_lim : ∀ β, Order.IsSuccLimit β → lastPos β < β := by
      intro β hβlim
      dsimp only [lastPos]
      split_ifs with hSne
      · rw [← Order.succ_eq_add_one]
        exact hβlim.succ_lt (Finset.mem_filter.mp (Finset.max'_mem _ hSne)).2
      · exact hβlim.bot_lt
    have hlast_blank : ∀ β (hβα : β ≤ α) (ξ : Ordinal.{u}) (hξ1 : lastPos β ≤ ξ) (hξ2 : ξ < β),
        w.toFun ⟨ξ, mem_Iio.mpr (hξ2.trans_le hβα)⟩ = default := by
      intro β hβα ξ hξ1 hξ2
      by_contra hne
      have hmem : ξ ∈ w.supp.filter (· < β) :=
        Finset.mem_filter.mpr ⟨w.mem_supp_iff.mpr ⟨hξ2.trans_le hβα, hne⟩, hξ2⟩
      have hSne : (w.supp.filter (· < β)).Nonempty := ⟨ξ, hmem⟩
      dsimp only [lastPos] at hξ1
      simp only [hSne, ↓reduceDIte] at hξ1
      have hle := Finset.le_max' (w.supp.filter (· < β)) ξ hmem
      exact not_lt_of_ge hle (lt_of_lt_of_le (Order.lt_succ _) hξ1)
    have hlast_zero : lastPos 0 = 0 := by
      simp [lastPos]
    have hlast_const : ∀ β (hβα : β ≤ α) (ξ : Ordinal.{u}),
        lastPos β ≤ ξ → ξ ≤ β → lastPos ξ = lastPos β := by
      intro β hβα ξ h1 h2
      have hfilt : w.supp.filter (· < ξ) = w.supp.filter (· < β) := by
        ext x; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hx, hlt⟩; exact ⟨hx, hlt.trans_le h2⟩
        · rintro ⟨hx, hlt⟩
          refine ⟨hx, ?_⟩
          by_contra hge
          have hge' : ξ ≤ x := not_lt.mp hge
          have hdef := hlast_blank β hβα x (h1.trans hge') hlt
          exact (w.mem_supp_iff.mp hx).2 hdef
      simp only [lastPos, hfilt]
    have hlast_succ_blank : ∀ β (hβα : β < α),
        w.toFun ⟨β, mem_Iio.mpr hβα⟩ = default → lastPos (β + 1) = lastPos β := by
      intro β hβα hdef
      have hfilt : w.supp.filter (· < β + 1) = w.supp.filter (· < β) := by
        ext x; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hx, hlt⟩
          refine ⟨hx, lt_of_le_of_ne (Order.lt_succ_iff.mp hlt) fun heq => ?_⟩
          exact (w.mem_supp_iff.mp hx).2 (heq ▸ hdef)
        · rintro ⟨hx, hlt⟩; exact ⟨hx, hlt.trans (Order.lt_succ β)⟩
      simp only [lastPos, hfilt]
    have hlast_succ_nonblank : ∀ β (hβα : β < α),
        w.toFun ⟨β, mem_Iio.mpr hβα⟩ ≠ default → lastPos (β + 1) = β + 1 := by
      intro β hβα hne
      have hmem : β ∈ w.supp.filter (· < β + 1) :=
        Finset.mem_filter.mpr ⟨w.mem_supp_iff.mpr ⟨hβα, hne⟩, Order.lt_succ β⟩
      have hSne : (w.supp.filter (· < β + 1)).Nonempty := ⟨β, hmem⟩
      dsimp only [lastPos]; simp only [hSne, ↓reduceDIte]
      have hmax : (w.supp.filter (· < β + 1)).max' hSne = β := by
        apply le_antisymm
        · exact Order.lt_succ_iff.mp (Finset.mem_filter.mp (Finset.max'_mem _ hSne)).2
        · exact Finset.le_max' _ β hmem
      rw [hmax]
    let reachAt (β : Ordinal.{u}) (hβ : β ≤ α) : Set Q :=
      {q' | ∃ q₀ ∈ A.init, A.HasRun q₀ (sliceWord w.toFun 0 β zero_le hβ) q'}
    have hreach_split : ∀ β (hβ : β ≤ α),
        reachAt β hβ = {q' | ∃ q ∈ reachAt (lastPos β) ((hlast_le β).trans hβ),
          (q, q') ∈ blankMat A (β - lastPos β)} := by
      intro β hβ
      ext q'; simp only [reachAt, blankMat, mem_ofPred_eq]
      have hle_sub : lastPos β ≤ β - 0 := by rw [Ordinal.sub_zero]; exact hlast_le β
      constructor
      · rintro ⟨q₀, hq₀, hrun⟩
        obtain ⟨q, h1, h2⟩ := (A.hasRun_split_iff hle_sub q₀ q' _).mp hrun
        refine ⟨q, ⟨q₀, hq₀, ?_⟩, ?_⟩
        · refine (A.hasRun_congr rfl q₀ q _ _ fun ξ h1' h2' => ?_).mp h1
          rw [sliceWord_apply, sliceWord_apply, sliceWord_apply]
          congr 1; ext; simp
        · have hsub_eq : (β - 0) - lastPos β = β - lastPos β := by rw [Ordinal.sub_zero]
          refine (A.hasRun_congr hsub_eq q q' _ _ fun ξ h1' h2' => ?_).mp h2
          rw [sliceWord_apply, sliceWord_apply, constWord_apply]
          have hlt' : lastPos β + ξ < β := by
            have := add_lt_add_right h2' (lastPos β)
            rwa [Ordinal.add_sub_cancel_of_le (hlast_le β)] at this
          have h0eq : ∀ h, w.toFun ⟨0 + (lastPos β + ξ), h⟩ =
              w.toFun ⟨lastPos β + ξ, mem_Iio.mpr (hlt'.trans_le hβ)⟩ := fun _ => by
            congr 1; ext; simp
          rw [h0eq]
          exact hlast_blank β hβ (lastPos β + ξ) (ord_le_add_right _ _) hlt'
      · rintro ⟨q, ⟨q₀, hq₀, h1⟩, h2⟩
        refine ⟨q₀, hq₀, (A.hasRun_split_iff hle_sub q₀ q' _).mpr ⟨q, ?_, ?_⟩⟩
        · refine (A.hasRun_congr rfl q₀ q _ _ fun ξ h1' h2' => ?_).mp h1
          rw [sliceWord_apply, sliceWord_apply, sliceWord_apply]
          congr 1; ext; simp
        · have hsub_eq : β - lastPos β = (β - 0) - lastPos β := by rw [Ordinal.sub_zero]
          refine (A.hasRun_congr hsub_eq q q' _ _ fun ξ h1' h2' => ?_).mp h2
          rw [constWord_apply, sliceWord_apply, sliceWord_apply]
          have hlt' : lastPos β + ξ < β := by
            have := add_lt_add_right h1' (lastPos β)
            rwa [Ordinal.add_sub_cancel_of_le (hlast_le β)] at this
          have h0eq : ∀ h, w.toFun ⟨0 + (lastPos β + ξ), h⟩ =
              w.toFun ⟨lastPos β + ξ, mem_Iio.mpr (hlt'.trans_le hβ)⟩ := fun _ => by
            congr 1; ext; simp
          rw [h0eq]
          exact (hlast_blank β hβ (lastPos β + ξ) (ord_le_add_right _ _) hlt').symm
    have hreach_succ : ∀ β (hβα : β < α),
        reachAt (β + 1) (Order.succ_eq_add_one β ▸ Order.succ_le_of_lt hβα) =
          {q' | ∃ q ∈ reachAt β hβα.le, A.step q (w.toFun ⟨β, mem_Iio.mpr hβα⟩) q'} := by
      intro β hβα
      ext q'; simp only [reachAt, mem_ofPred_eq]
      have hle_sub : β ≤ (β + 1) - 0 := by rw [Ordinal.sub_zero]; exact Order.le_succ β
      constructor
      · rintro ⟨q₀, hq₀, hrun⟩
        obtain ⟨q, h1, h2⟩ := (A.hasRun_split_iff hle_sub q₀ q' _).mp hrun
        refine ⟨q, ⟨q₀, hq₀, ?_⟩, ?_⟩
        · refine (A.hasRun_congr rfl q₀ q _ _ fun ξ _ _ => ?_).mp h1
          rw [sliceWord_apply, sliceWord_apply, sliceWord_apply]; congr 1; ext; simp
        · have hsub1 : ((β + 1) - 0) - β = 1 := by rw [Ordinal.sub_zero, Ordinal.add_sub_cancel]
          have h2' := (A.hasRun_congr hsub1 q q' _
            (constWord (1 : Ordinal.{u}) (w.toFun ⟨β, mem_Iio.mpr hβα⟩)) fun ξ h1' h2' => ?_).mp h2
          · obtain ⟨r1, hr1, hr10, hr11⟩ := A.hasRun_iff.mp h2'
            have hst := (A.isRun_iff.mp hr1).1 0 zero_lt_one
            rw [constWord_apply, hr10] at hst
            have hr1_eq : r1 ⟨0 + 1, mem_Iic.mpr (Order.succ_le_of_lt zero_lt_one)⟩ = q' := by
              simpa using hr11
            rwa [hr1_eq] at hst
          · rw [sliceWord_apply, sliceWord_apply, constWord_apply]
            have hξ0 : ξ = 0 := le_antisymm (Order.lt_succ_iff.mp (by simpa using h2')) zero_le
            congr 1; ext; simp [hξ0]
      · rintro ⟨q, ⟨q₀, hq₀, h1⟩, hst⟩
        refine ⟨q₀, hq₀, (A.hasRun_split_iff hle_sub q₀ q' _).mpr ⟨q, ?_, ?_⟩⟩
        · refine (A.hasRun_congr rfl q₀ q _ _ fun ξ _ _ => ?_).mp h1
          rw [sliceWord_apply, sliceWord_apply, sliceWord_apply]; congr 1; ext; simp
        · have hsub1 : (1 : Ordinal.{u}) = ((β + 1) - 0) - β := by
            rw [Ordinal.sub_zero, Ordinal.add_sub_cancel]
          have hrun1 :
              A.HasRun q (constWord (1 : Ordinal.{u}) (w.toFun ⟨β, mem_Iio.mpr hβα⟩)) q' := by
            refine A.hasRun_iff.mpr ⟨fun t => if t.1 = 0 then q else q', A.isRun_iff.mpr ⟨?_, ?_⟩,
              by simp, by simp⟩
            · intro ξ hξ
              have hξ0 : ξ = 0 := le_antisymm (Order.lt_succ_iff.mp (by simpa using hξ)) zero_le
              subst hξ0; simpa [constWord_apply] using hst
            · intro ξ hle hlim
              have h1le : (1 : Ordinal.{u}) ≤ ξ := by
                have h := Order.succ_le_of_lt hlim.bot_lt; simpa [Order.succ_eq_add_one] using h
              have hξ1 : ξ = 1 := le_antisymm hle h1le
              rw [hξ1] at hlim
              exact False.elim (Order.not_isSuccLimit_succ (0 : Ordinal.{u})
                (by rwa [Order.succ_eq_add_one, zero_add]))
          refine (A.hasRun_congr hsub1 q q' _ _ fun ξ h1' h2' => ?_).mp hrun1
          rw [constWord_apply, sliceWord_apply, sliceWord_apply]
          have hξ0 : ξ = 0 := le_antisymm (Order.lt_succ_iff.mp (by simpa using h1')) zero_le
          congr 1; ext; simp [hξ0]
    let target (t : Iic α) : DetState Q m :=
      { base := reachAt (lastPos t.1) ((hlast_le t.1).trans (mem_Iic.mp t.2))
        mat := fun j =>
          if t.1 = Ordinal.omega.{u} 1 then
            blankMat A (Ordinal.omega0 ^ (m : Ordinal.{u}))
          else
            blankMat A (ordTruncPow j.1 (t.1 - lastPos t.1))
        lvl := ordLvl m (t.1 - lastPos t.1) }
    have htarget_zero : target ⟨0, mem_Iic.mpr zero_le⟩ =
        ⟨A.init, fun _ => matId, ⟨0, Nat.zero_lt_succ m⟩⟩ := by
      ext x
      · simp only [target, reachAt, mem_ofPred_eq]
        constructor
        · rintro ⟨q₀, hq₀, hrun⟩
          obtain ⟨r0, _, hr00, hr01⟩ := A.hasRun_iff.mp hrun
          have hlen : lastPos 0 - 0 = 0 := by rw [hlast_zero, Ordinal.sub_zero]
          have heq : r0 ⟨lastPos 0 - 0, mem_Iic.mpr le_rfl⟩ = r0 ⟨0, mem_Iic.mpr zero_le⟩ := by
            congr 1; ext; exact hlen
          rw [← hr01, heq, hr00]; exact hq₀
        · intro hx
          refine ⟨x, hx, A.hasRun_iff.mpr ⟨fun _ => x, A.isRun_iff.mpr ⟨?_, ?_⟩, rfl, rfl⟩⟩
          · intro β hβ
            rw [hlast_zero, Ordinal.sub_zero] at hβ; exact absurd hβ (not_lt_of_ge zero_le)
          · intro β hle hlim
            rw [hlast_zero, Ordinal.sub_zero] at hle
            have h0 : β = 0 := le_antisymm hle zero_le
            subst h0; exact False.elim (hlim.1 fun _ _ => zero_le)
      · dsimp only [target]
        have hne : (0 : Ordinal.{u}) ≠ Ordinal.omega.{u} 1 :=
          (Ordinal.omega0_pos.trans Ordinal.omega0_lt_omega_one).ne
        simp only [hne, ↓reduceIte, hlast_zero, Ordinal.sub_zero, ordTruncPow_zero_arg,
          blankMat_zero]
      · simp only [target, hlast_zero, Ordinal.sub_zero, ordLvl_zero]
    have htarget_step : ∀ β (hβ : β < α),
        D.step (target ⟨β, mem_Iic.mpr hβ.le⟩) (w.toFun ⟨β, mem_Iio.mpr hβ⟩)
          (target ⟨β + 1, mem_Iic.mpr (Order.succ_le_of_lt hβ)⟩) := by
      intro β hβ
      have hβ_lt_o1 : β < Ordinal.omega.{u} 1 := hβ.trans_le hα
      have hβ1_lt_o1 : β + 1 < Ordinal.omega.{u} 1 := by
        rw [← Order.succ_eq_add_one]
        exact (isSuccLimit_of_uncountable_cof_o1).succ_lt hβ_lt_o1
      dsimp only [D, detComplAutomaton]
      split_ifs with hdef
      · have hlp := hlast_succ_blank β hβ hdef
        have hsub_succ : (β + 1) - lastPos (β + 1) = (β - lastPos β) + 1 := by
          rw [hlp]
          have h1 : lastPos β + ((β - lastPos β) + 1) = β + 1 := by
            rw [← add_assoc, Ordinal.add_sub_cancel_of_le (hlast_le β)]
          rw [← h1, Ordinal.add_sub_cancel]
        apply DetState.ext
        · simp only [target, hlp]
        · funext j
          dsimp only [target]
          simp only [hβ_lt_o1.ne, hβ1_lt_o1.ne, ↓reduceIte, hsub_succ]
          by_cases hj0 : j.1 = 0
          · simp only [hj0, ↓reduceIte, ordTruncPow_zero_idx, blankMat_add]
          · simp only [hj0, ↓reduceIte, ordTruncPow_succ_of_pos (Nat.pos_of_ne_zero hj0)]
        · exact Fin.ext (by dsimp only [target]; rw [hsub_succ, ordLvl_succ])
      · have hlp := hlast_succ_nonblank β hβ hdef
        have hβ1 : β + 1 ≤ α := Order.succ_eq_add_one β ▸ Order.succ_le_of_lt hβ
        apply DetState.ext
        · dsimp only [target]
          have heq1 : reachAt (lastPos (β + 1)) ((hlast_le (β + 1)).trans hβ1) =
              reachAt (β + 1) hβ1 := by
            ext x; simp only [reachAt, mem_ofPred_eq]
            refine exists_congr fun q₀ => and_congr_right fun _ => ?_
            refine A.hasRun_congr (by rw [hlp]) q₀ x _ _ fun ξ _ _ => ?_
            rw [sliceWord_apply, sliceWord_apply]
          rw [heq1, hreach_succ β hβ, hreach_split β hβ.le]
          ext q'; simp only [mem_ofPred_eq, hβ_lt_o1.ne, ↓reduceIte, ordTruncPow_zero_idx]
          constructor
          · rintro ⟨r, ⟨q, hq, hqr⟩, hst⟩; exact ⟨q, hq, r, hqr, hst⟩
          · rintro ⟨q, hq, r, hqr, hst⟩; exact ⟨r, ⟨q, hq, hqr⟩, hst⟩
        · funext j
          dsimp only [target]
          simp only [hβ1_lt_o1.ne, ↓reduceIte, hlp, Ordinal.sub_self, ordTruncPow_zero_arg,
            blankMat_zero]
        · exact Fin.ext (by dsimp only [target]; rw [hlp, Ordinal.sub_self, ordLvl_zero])
    have htarget_lim : ∀ β (hβα : β ≤ α), Order.IsSuccLimit β →
        D.limStep (limSet target β) (target ⟨β, mem_Iic.mpr hβα⟩) := by
      intro β hβα hβlim
      have hlp_lt : lastPos β < β := hlast_lt_of_lim β hβlim
      set γ₀ := lastPos β
      set τ := β - γ₀
      have hβeq : γ₀ + τ = β := Ordinal.add_sub_cancel_of_le hlp_lt.le
      have hτpos : 0 < τ := ord_sub_pos hlp_lt
      have hτlim : Order.IsSuccLimit τ := by
        refine ⟨fun hmin => hτpos.ne' (le_antisymm (hmin zero_le) zero_le),
          Order.isSuccPrelimit_iff_succ_lt.mpr ?_⟩
        intro c hc
        have hs := hβlim.succ_lt (by rw [← hβeq]; exact add_lt_add_right hc γ₀)
        rw [Order.succ_eq_add_one] at hs ⊢
        rw [← hβeq, add_assoc] at hs
        exact lt_of_add_lt_add_left hs
      have htail_base : ∀ s ∈ limSet target β, s.base = (target ⟨β, mem_Iic.mpr hβα⟩).base := by
        intro s hs
        obtain ⟨ξ, h1, h2, hle, hval⟩ := mem_limSet_iff.mp hs γ₀ hlp_lt
        rw [← hval]
        dsimp only [target]
        have hlc := hlast_const β hβα ξ h1.le h2.le
        ext x; simp only [reachAt, mem_ofPred_eq]
        refine exists_congr fun q₀ => and_congr_right fun _ => ?_
        refine A.hasRun_congr (by rw [hlc]) q₀ x _ _ fun ζ _ _ => ?_
        rw [sliceWord_apply, sliceWord_apply]
      obtain ⟨l_max, hl_eq, ⟨τ₀, hτ₀, hl_ub⟩, hl_cof⟩ := ordLvl_limit_spec m hm_pos hτlim
      refine ⟨limSet_nonempty_at target hβlim hβα, htail_base, l_max, ?_, ?_, Fin.ext hl_eq, ?_⟩
      · have hl_in : l_max ∈ limSet (fun t => (target t).lvl) β := by
          rw [mem_limSet_iff]
          intro β' hβ'
          set b := max γ₀ β'
          have hb_lt : b < β := max_lt hlp_lt hβ'
          have hsub_lt : b - γ₀ < τ := lt_of_add_lt_add_left <| by
            rw [Ordinal.add_sub_cancel_of_le (le_max_left _ _), hβeq]
            exact hb_lt
          obtain ⟨c, hc1, hc2, hclvl⟩ := hl_cof (b - γ₀) hsub_lt
          have hlt1 : β' < γ₀ + c := by
            calc β' ≤ b := le_max_right _ _
              _ = γ₀ + (b - γ₀) := (Ordinal.add_sub_cancel_of_le (le_max_left _ _)).symm
              _ < γ₀ + c := add_lt_add_right hc1 γ₀
          have hlt2 : γ₀ + c < β := by rw [← hβeq]; exact add_lt_add_right hc2 γ₀
          refine ⟨γ₀ + c, hlt1, hlt2, hlt2.le.trans hβα, ?_⟩
          dsimp only [target]
          rw [hlast_const β hβα (γ₀ + c) (ord_le_add_right _ _) hlt2.le, Ordinal.add_sub_cancel]
          exact hclvl
        rw [← limSet_comp_eq DetState.lvl target hβlim] at hl_in
        exact hl_in
      · intro s hs
        have hlt_tail : γ₀ + τ₀ < β := by rw [← hβeq]; exact add_lt_add_right hτ₀ γ₀
        obtain ⟨ξ, h1, h2, _, hval⟩ := mem_limSet_iff.mp hs (γ₀ + τ₀) hlt_tail
        rw [← hval]
        dsimp only [target]
        have hge : γ₀ ≤ ξ := (ord_le_add_right γ₀ τ₀).trans h1.le
        rw [hlast_const β hβα ξ hge h2.le]
        have hsub1 : τ₀ < ξ - γ₀ :=
          lt_of_add_lt_add_left (by rw [Ordinal.add_sub_cancel_of_le hge]; exact h1)
        have hsub2 : ξ - γ₀ < τ :=
          lt_of_add_lt_add_left (by rw [Ordinal.add_sub_cancel_of_le hge, hβeq]; exact h2)
        exact hl_ub (ξ - γ₀) hsub1 hsub2
      · set k : ℕ := min m (l_max.1 + 1)
        have hk_eq : k = (ordLvl m τ).1 := hl_eq.symm
        have hk_pos : 1 ≤ k := by
          have := le_ordLvl_of_dvd m hτpos.ne' hm_pos
            (by simpa [Ordinal.opow_one] using omega0_dvd_of_isSuccLimit hτlim)
          omega
        obtain ⟨q, hq⟩ := ordLvl_dvd m hτpos.ne'
        rw [← hk_eq] at hq
        have hqne : q ≠ 0 := fun h0 => hτpos.ne' (by rw [hq, h0, mul_zero])
        have hωk_pos : 0 < Ordinal.omega0 ^ (k : Ordinal.{u}) :=
          Ordinal.opow_pos _ Ordinal.omega0_pos
        by_cases htop : k = m ∧ Order.IsSuccLimit q
        · obtain ⟨hkm, hqlim⟩ := htop
          have hωm_lt_τ : Ordinal.omega0 ^ (m : Ordinal.{u}) < τ := by
            rw [hq, hkm]
            have h1lt : (1 : Ordinal.{u}) < q := by
              have h := hqlim.succ_lt hqlim.bot_lt; simpa using h
            calc Ordinal.omega0 ^ (m : Ordinal.{u})
                = Ordinal.omega0 ^ (m : Ordinal.{u}) * 1 := (mul_one _).symm
              _ < Ordinal.omega0 ^ (m : Ordinal.{u}) * q :=
                mul_lt_mul_of_pos_left h1lt (Ordinal.opow_pos _ Ordinal.omega0_pos)
          have htail_lt : γ₀ + Ordinal.omega0 ^ (m : Ordinal.{u}) < β := by
            rw [← hβeq]; exact add_lt_add_right hωm_lt_τ γ₀
          intro s hs j
          have hjle : j.1 ≤ k := by rw [hkm]; exact Nat.le_of_lt_succ j.2
          have hjle' : j.1 ≤ min (Fintype.card Q) (l_max.1 + 1) := hjle
          simp only [hjle', ↓reduceIte]
          obtain ⟨ξ, h1, h2, _, hval⟩ := mem_limSet_iff.mp hs
            (γ₀ + Ordinal.omega0 ^ (m : Ordinal.{u})) htail_lt
          have hge : γ₀ ≤ ξ := (ord_le_add_right γ₀ _).trans h1.le
          have hξ_lt_o1 : ξ < Ordinal.omega.{u} 1 := h2.trans_le (hβα.trans hα)
          have hsub_ge : Ordinal.omega0 ^ (m : Ordinal.{u}) ≤ ξ - γ₀ :=
            le_of_add_le_add_left (by rw [Ordinal.add_sub_cancel_of_le hge]; exact h1.le)
          have hdiv_ge : (1 : Ordinal.{u}) ≤ (ξ - γ₀) / Ordinal.omega0 ^ (m : Ordinal.{u}) := by
            have hpos : 0 < (ξ - γ₀) / Ordinal.omega0 ^ (m : Ordinal.{u}) := by
              by_contra h0
              have heq0 : (ξ - γ₀) / Ordinal.omega0 ^ (m : Ordinal.{u}) = 0 :=
                le_antisymm (not_lt.mp h0) zero_le
              have hlt' : ξ - γ₀ < Ordinal.omega0 ^ (m : Ordinal.{u}) := by
                have hdiv := Ordinal.div_add_mod (ξ - γ₀) (Ordinal.omega0 ^ (m : Ordinal.{u}))
                rw [heq0, mul_zero, zero_add] at hdiv
                rw [← hdiv]; exact Ordinal.mod_lt _ (Ordinal.opow_pos _ Ordinal.omega0_pos).ne'
              exact not_lt_of_ge hsub_ge hlt'
            have h := Order.succ_le_of_lt hpos; simpa [Order.succ_eq_add_one] using h
          have hdiv_le : (ξ - γ₀) / Ordinal.omega0 ^ (m : Ordinal.{u}) ≤ ξ - γ₀ := by
            calc (ξ - γ₀) / Ordinal.omega0 ^ (m : Ordinal.{u})
                ≤ Ordinal.omega0 ^ (m : Ordinal.{u}) *
                    ((ξ - γ₀) / Ordinal.omega0 ^ (m : Ordinal.{u})) :=
                  Ordinal.le_mul_right _ (Ordinal.opow_pos _ Ordinal.omega0_pos)
              _ ≤ ξ - γ₀ := by
                  conv_rhs =>
                    rw [← Ordinal.div_add_mod (ξ - γ₀) (Ordinal.omega0 ^ (m : Ordinal.{u}))]
                  exact ord_le_add_right _ _
          have hdiv_lt_o1 : (ξ - γ₀) / Ordinal.omega0 ^ (m : Ordinal.{u}) < Ordinal.omega.{u} 1 :=
            hdiv_le.trans_lt ((Ordinal.sub_le_self ξ γ₀).trans_lt hξ_lt_o1)
          have hs_mat : s.mat ⟨k, Nat.lt_succ_of_le (min_le_left _ _)⟩ =
              blankMat A (Ordinal.omega0 ^ (m : Ordinal.{u})) := by
            rw [← hval]
            dsimp only [target]
            simp only [hξ_lt_o1.ne, ↓reduceIte, hlast_const β hβα ξ hge h2.le, hkm]
            exact blankMat_omegaPow_mul A hdiv_ge (hasCountableCofinality_of_lt_omega1 hdiv_lt_o1)
          have hkm' : min (Fintype.card Q) (l_max.1 + 1) = m := hkm
          rw [hs_mat, hkm', ← blankMat_add]
          have htwo : Ordinal.omega0 ^ (m : Ordinal.{u}) + Ordinal.omega0 ^ (m : Ordinal.{u}) =
              Ordinal.omega0 ^ (m : Ordinal.{u}) * ((2 : ℕ) : Ordinal.{u}) := by
            rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
          have h2_ge : (1 : Ordinal.{u}) ≤ ((2 : ℕ) : Ordinal.{u}) := by
            exact_mod_cast (by omega : 1 ≤ 2)
          have h2_cof : HasCountableCofinality ((2 : ℕ) : Ordinal.{u}) :=
            hasCountableCofinality_of_lt_omega1
              ((Ordinal.natCast_lt_omega0 2).trans Ordinal.omega0_lt_omega_one)
          have hbm2 : blankMat A (Ordinal.omega0 ^ (m : Ordinal.{u}) * ((2 : ℕ) : Ordinal.{u})) =
              blankMat A (Ordinal.omega0 ^ (m : Ordinal.{u})) :=
            blankMat_omegaPow_mul A h2_ge h2_cof
          rw [htwo, hbm2]
          dsimp only [target]
          split_ifs with hβo1
          · rfl
          · have hβ_lt_o1 : β < Ordinal.omega.{u} 1 := lt_of_le_of_ne (hβα.trans hα) hβo1
            have hq_lt_o1 : q < Ordinal.omega.{u} 1 := by
              have hle : q ≤ τ := by
                rw [hq]; exact Ordinal.le_mul_right q (Ordinal.opow_pos _ Ordinal.omega0_pos)
              exact hle.trans_lt ((Ordinal.sub_le_self β γ₀).trans_lt hβ_lt_o1)
            have hq1 : (1 : Ordinal.{u}) ≤ q := by
              have h := Order.succ_le_of_lt hqlim.bot_lt; simpa [Order.succ_eq_add_one] using h
            have hdvd_j : Ordinal.omega0 ^ (j.1 : Ordinal.{u}) ∣ τ :=
              dvd_of_le_ordLvl m hτpos.ne' (by rw [← hk_eq]; exact hjle)
            rw [ordTruncPow_eq_self_of_dvd hdvd_j, hq, hkm]
            exact blankMat_omegaPow_mul A hq1 (hasCountableCofinality_of_lt_omega1 hq_lt_o1)
        · have hq_notlim : ¬ Order.IsSuccLimit q := by
            intro hqlim
            have hkm : k < m := by
              rcases eq_or_lt_of_le (min_le_left m (l_max.1 + 1)) with heq | hlt
              · exact absurd ⟨heq, hqlim⟩ htop
              · exact hlt
            obtain ⟨q', hq'⟩ := omega0_dvd_of_isSuccLimit hqlim
            have hdvd : Ordinal.omega0 ^ ((k + 1 : ℕ) : Ordinal.{u}) ∣ τ := by
              refine ⟨q', ?_⟩
              rw [Nat.cast_add, Nat.cast_one, Ordinal.opow_add, Ordinal.opow_one, mul_assoc,
                ← hq', ← hq]
            have hle := le_ordLvl_of_dvd m hτpos.ne' (Nat.succ_le_of_lt hkm) hdvd
            omega
          have hnot_pre : ¬ Order.IsSuccPrelimit q := fun hpre =>
            hq_notlim ⟨fun hmin => hqne (le_antisymm (hmin zero_le) zero_le), hpre⟩
          rw [Order.not_isSuccPrelimit_iff] at hnot_pre
          rcases hnot_pre with ⟨q', hq'⟩
          have hqeq : q = q' + 1 := by rw [← Order.succ_eq_add_one, hq'.succ_eq]
          set θ := Ordinal.omega0 ^ (k : Ordinal.{u}) * q'
          have hτ_split : τ = θ + Ordinal.omega0 ^ (k : Ordinal.{u}) := by
            rw [hq, hqeq, mul_add_one]
          have hβ_lt_o1 : β < Ordinal.omega.{u} 1 := by
            apply lt_of_le_of_ne (hβα.trans hα)
            intro hβo1
            have hτo1 : τ = Ordinal.omega.{u} 1 := by
              have hγlt : γ₀ < Ordinal.omega.{u} 1 := hβo1 ▸ hlp_lt
              have hadd : γ₀ + Ordinal.omega.{u} 1 = Ordinal.omega.{u} 1 :=
                add_eq_of_uncountable_cof hasUncountableCofinality_omega1 hγlt
              have : γ₀ + τ = γ₀ + Ordinal.omega.{u} 1 := hβeq.trans (hβo1.trans hadd.symm)
              exact add_left_cancel this
            have hq_o1 : Ordinal.omega.{u} 1 ∣ τ := hτo1 ▸ dvd_rfl
            have hτ_cof : HasUncountableCofinality τ := hτo1 ▸ hasUncountableCofinality_omega1
            have hθ_lt : θ < Ordinal.omega.{u} 1 := by
              rw [← hτo1, hτ_split]; exact lt_add_of_pos_right θ hωk_pos
            have hsum_lt : θ + Ordinal.omega0 ^ (k : Ordinal.{u}) < Ordinal.omega.{u} 1 := by
              rw [← Cardinal.ord_aleph 1, Cardinal.lt_ord, Ordinal.card_add]
              have hc1 : θ.card < Cardinal.aleph 1 :=
                Cardinal.lt_ord.mp (by rw [Cardinal.ord_aleph]; exact hθ_lt)
              have hc2 : (Ordinal.omega0 ^ (k : Ordinal.{u})).card < Cardinal.aleph 1 :=
                Cardinal.lt_ord.mp (by rw [Cardinal.ord_aleph]; exact omegaPow_lt_omega1 k)
              exact Cardinal.add_lt_of_lt Cardinal.aleph0_lt_aleph_one.le hc1 hc2
            rw [← hτ_split, hτo1] at hsum_lt
            exact lt_irrefl _ hsum_lt
          have hθ_lt : θ < τ := by rw [hτ_split]; exact lt_add_of_pos_right θ hωk_pos
          have htail_lt : γ₀ + θ < β := by rw [← hβeq]; exact add_lt_add_right hθ_lt γ₀
          intro s hs j
          obtain ⟨ξ, h1, h2, _, hval⟩ := mem_limSet_iff.mp hs (γ₀ + θ) htail_lt
          have hge : γ₀ ≤ ξ := (ord_le_add_right γ₀ θ).trans h1.le
          have hξ_lt_o1 : ξ < Ordinal.omega.{u} 1 := h2.trans hβ_lt_o1
          have hρ_pos : 0 < ξ - γ₀ - θ := by
            have h1' : θ < ξ - γ₀ :=
              lt_of_add_lt_add_left (by rw [Ordinal.add_sub_cancel_of_le hge]; exact h1)
            exact ord_sub_pos h1'
          have hθle : θ ≤ ξ - γ₀ :=
            le_of_add_le_add_left (by rw [Ordinal.add_sub_cancel_of_le hge]; exact h1.le)
          have hξsub_eq : ξ - γ₀ = θ + (ξ - γ₀ - θ) := (Ordinal.add_sub_cancel_of_le hθle).symm
          have hρ_lt : ξ - γ₀ - θ < Ordinal.omega0 ^ (k : Ordinal.{u}) := by
            apply lt_of_add_lt_add_left (a := θ)
            rw [← hξsub_eq, ← hτ_split]
            exact lt_of_add_lt_add_left (by rw [Ordinal.add_sub_cancel_of_le hge, hβeq]; exact h2)
          have hθdvd : Ordinal.omega0 ^ (k : Ordinal.{u}) ∣ θ := dvd_mul_right _ _
          dsimp only [target]
          simp only [hβ_lt_o1.ne, ↓reduceIte]
          split_ifs with hjle
          · rw [← hval]
            dsimp only [target]
            simp only [hξ_lt_o1.ne, ↓reduceIte, hlast_const β hβα ξ hge h2.le]
            rw [hξsub_eq, ordTruncPow_add_lt le_rfl hθdvd hρ_lt, ordTruncPow_eq_self_of_dvd hθdvd,
              ← blankMat_add, ← hτ_split]
            have hdvd_j : Ordinal.omega0 ^ (j.1 : Ordinal.{u}) ∣ τ :=
              dvd_of_le_ordLvl m hτpos.ne' (by rw [← hk_eq]; exact hjle)
            rw [ordTruncPow_eq_self_of_dvd hdvd_j]
          · have hkj : k < j.1 := not_le.mp hjle
            rw [← hval]
            dsimp only [target]
            simp only [hξ_lt_o1.ne, ↓reduceIte, hlast_const β hβα ξ hge h2.le]
            rw [hξsub_eq, ordTruncPow_add_lt hkj.le hθdvd hρ_lt]
            change blankMat A (ordTruncPow j.1 τ) = blankMat A (ordTruncPow j.1 θ)
            rw [hτ_split, ordTruncPow_add_omegaPow_gt hkj hθdvd]
    have hrun_target : D.IsRun w.toFun target := D.isRun_iff.mpr ⟨htarget_step, htarget_lim⟩
    have hrun_uniq : ∀ r : Iic α → DetState Q m, D.IsRun w.toFun r →
        r ⟨0, mem_Iic.mpr zero_le⟩ = target ⟨0, mem_Iic.mpr zero_le⟩ →
        ∀ β (hβ : β ≤ α), r ⟨β, mem_Iic.mpr hβ⟩ = target ⟨β, mem_Iic.mpr hβ⟩ := by
      intro r hr hr0 β
      obtain ⟨hs, hl⟩ := D.isRun_iff.mp hr
      induction β using WellFoundedLT.induction with
      | ind β ih =>
        intro hβα
        rcases eq_or_ne β 0 with rfl | hne
        · exact hr0
        · by_cases hβlim : Order.IsSuccLimit β
          · have htr1 := hl β hβα hβlim
            have htr2 := htarget_lim β hβα hβlim
            have hls : limSet r β = limSet target β := by
              ext s; simp only [mem_limSet_iff]
              constructor <;> intro hs β' hβ' <;>
                obtain ⟨ξ, h1, h2, hle, hval⟩ := hs β' hβ'
              · exact ⟨ξ, h1, h2, hle, (ih ξ h2 hle).symm.trans hval⟩
              · exact ⟨ξ, h1, h2, hle, (ih ξ h2 hle).trans hval⟩
            rw [hls] at htr1
            obtain ⟨⟨s₀, hs₀⟩, hbase1, l1, ⟨s1, hs1, hl1⟩, hub1, hlv1, hmat1⟩ := htr1
            obtain ⟨_, hbase2, l2, ⟨s2, hs2, hl2⟩, hub2, hlv2, hmat2⟩ := htr2
            have hl_eq : l1 = l2 :=
              le_antisymm (hl1 ▸ hub2 s1 hs1) (hl2 ▸ hub1 s2 hs2)
            apply DetState.ext
            · exact (hbase1 s₀ hs₀).symm.trans (hbase2 s₀ hs₀)
            · funext j
              rw [hmat1 s₀ hs₀ j, hmat2 s₀ hs₀ j]
              subst hl_eq; rfl
            · rw [hlv1, hlv2, hl_eq]
          · have hnot_pre : ¬ Order.IsSuccPrelimit β := fun hpre =>
              hβlim ⟨fun hmin => hne (le_antisymm (hmin zero_le) zero_le), hpre⟩
            rw [Order.not_isSuccPrelimit_iff] at hnot_pre
            rcases hnot_pre with ⟨γ, hγ⟩
            have hβeq : β = γ + 1 := by rw [← Order.succ_eq_add_one, hγ.succ_eq]
            have hγlt : γ < β := by rw [hβeq]; exact Order.lt_succ γ
            have hst1 := hs γ (hγlt.trans_le hβα)
            have hst2 := htarget_step γ (hγlt.trans_le hβα)
            rw [ih γ hγlt (hγlt.le.trans hβα)] at hst1
            have hdet : ∀ s a s₁ s₂, D.step s a s₁ → D.step s a s₂ → s₁ = s₂ := by
              intro s a s₁ s₂ h1 h2; dsimp only [D, detComplAutomaton] at h1 h2
              split_ifs at h1 h2 <;> exact h1.trans h2.symm
            have heq1 := hdet _ _ _ _ hst1 hst2
            have hrβ : r ⟨β, mem_Iic.mpr hβα⟩ =
                r ⟨γ + 1, mem_Iic.mpr (Order.succ_le_of_lt (hγlt.trans_le hβα))⟩ := by
              congr 1; ext; exact hβeq
            have htβ : target ⟨β, mem_Iic.mpr hβα⟩ =
                target ⟨γ + 1, mem_Iic.mpr (Order.succ_le_of_lt (hγlt.trans_le hβα))⟩ := by
              congr 1; ext; exact hβeq
            rw [hrβ, htβ, heq1]
    have hacc_iff : target ⟨α, mem_Iic.mpr le_rfl⟩ ∈ D.accept ↔
        ¬ ∃ q₀ ∈ A.init, ∃ qf ∈ A.accept, A.HasRun q₀ w.toFun qf := by
      have hA_iff : (∃ q₀ ∈ A.init, ∃ qf ∈ A.accept, A.HasRun q₀ w.toFun qf) ↔
          ∃ qf ∈ A.accept, qf ∈ reachAt α le_rfl := by
        constructor
        · rintro ⟨q₀, hq₀, qf, hqf, hrun⟩
          refine ⟨qf, hqf, q₀, hq₀, (A.hasRun_congr (Ordinal.sub_zero α).symm q₀ qf _ _
            fun ξ h1 h2 => ?_).mp hrun⟩
          rw [sliceWord_apply]; congr 1; ext; simp
        · rintro ⟨qf, hqf, q₀, hq₀, hrun⟩
          refine ⟨q₀, hq₀, qf, hqf, (A.hasRun_congr (Ordinal.sub_zero α) q₀ qf _ _
            fun ξ h1 h2 => ?_).mp hrun⟩
          rw [sliceWord_apply]; congr 1; ext; simp
      rw [hA_iff, hreach_split α le_rfl]
      dsimp only [D, detComplAutomaton]
      by_cases hαo1 : α = Ordinal.omega.{u} 1
      · simp only [hαo1, ↓reduceIte, mem_ofPred_eq]
        have hlp_lt : lastPos (Ordinal.omega.{u} 1) < Ordinal.omega.{u} 1 :=
          hlast_lt_of_lim _ isSuccLimit_of_uncountable_cof_o1
        have hsub_o1 :
            Ordinal.omega.{u} 1 - lastPos (Ordinal.omega.{u} 1) = Ordinal.omega.{u} 1 := by
          have hadd := add_eq_of_uncountable_cof hasUncountableCofinality_omega1 hlp_lt
          exact add_left_cancel (by rw [Ordinal.add_sub_cancel_of_le hlp_lt.le, hadd])
        rw [hsub_o1]
        exact not_congr ⟨fun ⟨q, hq, qf, hqf, hm⟩ => ⟨qf, hqf, q, hq, hm⟩,
          fun ⟨qf, hqf, q, hq, hm⟩ => ⟨q, hq, qf, hqf, hm⟩⟩
      · have hmat0 : (target ⟨α, mem_Iic.mpr le_rfl⟩).mat ⟨0, Nat.zero_lt_succ m⟩ =
            blankMat A (α - lastPos α) := by
          dsimp only [target]
          simp only [hαo1, ↓reduceIte, ordTruncPow_zero_idx]
        simp only [hαo1, ↓reduceIte, mem_ofPred_eq]
        exact not_congr ⟨fun ⟨q, hq, qf, hqf, hm⟩ => ⟨qf, hqf, q, hq, hmat0 ▸ hm⟩,
          fun ⟨qf, hqf, q, hq, hm⟩ => ⟨q, hq, qf, hqf, hmat0.symm ▸ hm⟩⟩
    constructor
    · rintro ⟨s₀, hs₀, sf, hsf, hrun⟩
      obtain ⟨r, hr, hr0, hrα⟩ := D.hasRun_iff.mp hrun
      have hs₀' : s₀ = target ⟨0, mem_Iic.mpr zero_le⟩ :=
        (Set.mem_singleton_iff.mp hs₀).trans htarget_zero.symm
      rw [← hacc_iff, ← hrun_uniq r hr (hr0.trans hs₀') α le_rfl, hrα]
      exact hsf
    · intro hnot
      refine ⟨target ⟨0, mem_Iic.mpr zero_le⟩, Set.mem_singleton_iff.mpr htarget_zero,
        target ⟨α, mem_Iic.mpr le_rfl⟩, hacc_iff.mpr hnot,
        D.hasRun_iff.mpr ⟨target, hrun_target, rfl, rfl⟩⟩
where
  isSuccLimit_of_uncountable_cof_o1 : Order.IsSuccLimit (Ordinal.omega.{u} 1) :=
    Ordinal.one_lt_cof_iff.mp
      (Cardinal.one_lt_aleph0.trans
        (hasUncountableCofinality_iff.mp hasUncountableCofinality_omega1))

private theorem exists_inter_finset_automaton {α : Ordinal.{u}} {Γ : Type v} [Inhabited Γ]
    {ι : Type*} (L : ι → Set (FinOrdinalWord α Γ)) (s : Finset ι)
    (h : ∀ i ∈ s, ∃ (Q : Type) (_ : Fintype Q) (A : OrdinalAutomaton Q Γ),
      A.language α = L i) :
    ∃ (Q : Type) (_ : Fintype Q) (A : OrdinalAutomaton Q Γ),
      A.language α = ⋂ i ∈ s, L i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Unit, inferInstance, univAutomaton Γ, ?_⟩
    simp [univAutomaton_language]
  | insert a s ha ih =>
    obtain ⟨Q₁, hQ₁, A₁, hA₁⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨Q₂, hQ₂, A₂, hA₂⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine ⟨Q₁ × Q₂, inferInstance, interAutomaton A₁ A₂, ?_⟩
    rw [interAutomaton_language, hA₁, hA₂]
    ext w; simp

/-- **Complementation for `α < ω₁ + ω^ω`**: every `(α)`-automatic language of finite-support words
is closed under complementation for every `α < omegaPlus`. -/
theorem exists_compl_automaton {α : Ordinal.{u}} (hα : α < omegaPlus.{u})
    {Q : Type w} {Γ : Type v} [Finite Q] [Inhabited Γ]
    (A : OrdinalAutomaton Q Γ) :
    ∃ (Q' : Type) (_ : Fintype Q') (B : OrdinalAutomaton Q' Γ),
      B.language α = (A.language α)ᶜ := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  by_cases hle : α ≤ Ordinal.omega.{u} 1
  · obtain ⟨Q', hQ', B, hB⟩ := exists_compl_automaton_le_omega1 hle A
    let e := Fintype.equivFin Q'
    let B' : OrdinalAutomaton (Fin (Fintype.card Q')) Γ :=
      { init := e '' B.init
        accept := e '' B.accept
        step := fun q a q' => B.step (e.symm q) a (e.symm q')
        limStep := fun P q' => B.limStep (e.symm '' P) (e.symm q') }
    refine ⟨Fin (Fintype.card Q'), inferInstance, B', ?_⟩
    rw [← hB]
    ext w; rw [B'.mem_language_iff, B.mem_language_iff]
    constructor
    · rintro ⟨q₀, ⟨p₀, hp₀, rfl⟩, qf, ⟨pf, hpf, rfl⟩, hrun⟩
      obtain ⟨r, hr, h0, hα'⟩ := B'.hasRun_iff.mp hrun
      obtain ⟨hs, hl⟩ := B'.isRun_iff.mp hr
      refine ⟨p₀, hp₀, pf, hpf, B.hasRun_iff.mpr ⟨fun t => e.symm (r t), B.isRun_iff.mpr ⟨?_, ?_⟩,
        by dsimp; rw [h0, e.symm_apply_apply], by dsimp; rw [hα', e.symm_apply_apply]⟩⟩
      · intro β hβ; exact hs β hβ
      · intro β hβ hβlim
        rw [← limSet_comp_eq e.symm r hβlim]; exact hl β hβ hβlim
    · rintro ⟨p₀, hp₀, pf, hpf, hrun⟩
      obtain ⟨r, hr, h0, hα'⟩ := B.hasRun_iff.mp hrun
      obtain ⟨hs, hl⟩ := B.isRun_iff.mp hr
      refine ⟨e p₀, ⟨p₀, hp₀, rfl⟩, e pf, ⟨pf, hpf, rfl⟩,
        B'.hasRun_iff.mpr ⟨fun t => e (r t), B'.isRun_iff.mpr ⟨?_, ?_⟩,
          congrArg e h0, congrArg e hα'⟩⟩
      · intro β hβ; simpa [B'] using hs β hβ
      · intro β hβ hβlim
        dsimp only [B']
        rw [e.symm_apply_apply, limSet_comp_eq e.symm (fun t => e (r t)) hβlim]
        simpa using hl β hβ hβlim
  · have hgt : Ordinal.omega.{u} 1 < α := not_le.mp hle
    set ρ := α - Ordinal.omega.{u} 1
    have hα_eq : Ordinal.omega.{u} 1 + ρ = α := Ordinal.add_sub_cancel_of_le hgt.le
    have hρ0 : 0 < ρ := ord_sub_pos hgt
    have hρ_lt : ρ < Ordinal.omega0 ^ Ordinal.omega0 :=
      lt_of_add_lt_add_left (by rw [hα_eq, ← omegaPlus_eq]; exact hα)
    have hlog : Ordinal.log Ordinal.omega0 ρ < Ordinal.omega0 :=
      (Ordinal.lt_opow_iff_log_lt Ordinal.one_lt_omega0 hρ0.ne').mp hρ_lt
    obtain ⟨d₀, hd₀⟩ := Ordinal.lt_omega0.mp hlog
    set d := d₀ + 1
    have hd1 : 1 ≤ d := Nat.succ_pos d₀
    have hρ_lt_d : ρ < Ordinal.omega0 ^ (d : Ordinal.{u}) := by
      rw [Ordinal.lt_opow_iff_log_lt Ordinal.one_lt_omega0 hρ0.ne', hd₀]
      exact_mod_cast Nat.lt_succ_self d₀
    have hsplit_uniq : ∀ β : Ordinal.{u}, β ≤ α →
        (((0 < β ∧ Ordinal.omega0 ^ (d : Ordinal.{u}) ∣ β) ∧ α - β = ρ) ↔
          β = Ordinal.omega.{u} 1) := by
      intro β hβα
      have hωd_dvd_o1 : Ordinal.omega0 ^ (d : Ordinal.{u}) ∣ Ordinal.omega.{u} 1 := by
        refine ⟨Ordinal.omega.{u} 1, ?_⟩
        exact (mul_eq_of_uncountable_cof hasUncountableCofinality_omega1
          (Ordinal.opow_pos _ Ordinal.omega0_pos) (omegaPow_lt_omega1 d)).symm
      constructor
      · rintro ⟨⟨_, hdvd⟩, hsub⟩
        rcases lt_trichotomy β (Ordinal.omega.{u} 1) with hlt | heq | hgt'
        · have hsub_eq : α - β = α := by
            have hadd : β + α = α := by
              rw [← hα_eq, ← add_assoc,
                add_eq_of_uncountable_cof hasUncountableCofinality_omega1 hlt]
            conv_lhs => rw [← hadd, Ordinal.add_sub_cancel]
          rw [hsub_eq] at hsub
          have hρ_lt_α : ρ < α := (hρ_lt_d.trans (omegaPow_lt_omega1 d)).trans hgt
          exact absurd hsub hρ_lt_α.ne'
        · exact heq
        · set ξ := β - Ordinal.omega.{u} 1
          have hξpos : 0 < ξ := ord_sub_pos hgt'
          have hβeq : β = Ordinal.omega.{u} 1 + ξ := (Ordinal.add_sub_cancel_of_le hgt'.le).symm
          have hξle : ξ ≤ ρ := le_of_add_le_add_left (by rw [← hβeq, hα_eq]; exact hβα)
          have hξlt : ξ < Ordinal.omega0 ^ (d : Ordinal.{u}) := hξle.trans_lt hρ_lt_d
          obtain ⟨q₁, hq₁⟩ := hωd_dvd_o1
          have hmod : β % Ordinal.omega0 ^ (d : Ordinal.{u}) = ξ := by
            rw [hβeq, hq₁, Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt hξlt]
          have h0 := Ordinal.dvd_iff_mod_eq_zero.mp hdvd
          rw [hmod] at h0
          exact absurd h0 hξpos.ne'
      · rintro rfl
        exact ⟨⟨Ordinal.omega0_pos.trans Ordinal.omega0_lt_omega_one, hωd_dvd_o1⟩,
          by rw [← hα_eq, Ordinal.add_sub_cancel]⟩
    obtain ⟨Qρ, hQρ, Aρ, hAρ⟩ := exists_exactSmallOrd_automaton Γ hρ0 hρ_lt
    let M_d := multOmegaPowAutomaton d Γ
    have hsplit_word : ∀ w : FinOrdinalWord α Γ,
        w ∈ A.language α ↔
          ∃ q : Q,
            (∃ q₀ ∈ A.init,
              A.HasRun q₀ (w.restrict 0 (Ordinal.omega.{u} 1) zero_le hgt.le).toFun q) ∧
            (∃ qf ∈ A.accept,
              A.HasRun q (w.restrict (Ordinal.omega.{u} 1) α hgt.le le_rfl).toFun qf) := by
      intro w
      rw [A.mem_language_iff]
      constructor
      · rintro ⟨q₀, hq₀, qf, hqf, hrun⟩
        obtain ⟨q, h1, h2⟩ := (A.hasRun_split_iff hgt.le q₀ qf w.toFun).mp hrun
        refine ⟨q, ⟨q₀, hq₀, ?_⟩, ⟨qf, hqf, ?_⟩⟩
        · exact (A.hasRun_congr rfl q₀ q _ _ fun ξ _ _ =>
            (w.restrict_apply 0 _ zero_le hgt.le _).symm).mp h1
        · exact (A.hasRun_congr rfl q qf _ _ fun ξ _ _ =>
            (w.restrict_apply _ α hgt.le le_rfl _).symm).mp h2
      · rintro ⟨q, ⟨q₀, hq₀, h1⟩, ⟨qf, hqf, h2⟩⟩
        refine ⟨q₀, hq₀, qf, hqf, (A.hasRun_split_iff hgt.le q₀ qf w.toFun).mpr ⟨q, ?_, ?_⟩⟩
        · exact (A.hasRun_congr rfl q₀ q _ _ fun ξ _ _ =>
            w.restrict_apply 0 _ zero_le hgt.le _).mp h1
        · exact (A.hasRun_congr rfl q qf _ _ fun ξ _ _ =>
            w.restrict_apply _ α hgt.le le_rfl _).mp h2
    have hq_clause : ∀ q : Q,
        ∃ (Qq : Type) (_ : Fintype Qq) (Aq : OrdinalAutomaton Qq Γ),
          Aq.language α = {w : FinOrdinalWord α Γ |
            (¬ ∃ q₀ ∈ A.init,
              A.HasRun q₀ (w.restrict 0 (Ordinal.omega.{u} 1) zero_le hgt.le).toFun q) ∨
            (¬ ∃ qf ∈ A.accept,
              A.HasRun q (w.restrict (Ordinal.omega.{u} 1) α hgt.le le_rfl).toFun qf)} := by
      intro q
      let A₁ : OrdinalAutomaton Q Γ := { A with accept := {q} }
      let A₂ : OrdinalAutomaton Q Γ := { A with init := {q} }
      have hω1_le : Ordinal.omega.{u} 1 - 0 ≤ Ordinal.omega.{u} 1 := by
        rw [Ordinal.sub_zero]
      have hρ_le : ρ ≤ Ordinal.omega.{u} 1 := (hρ_lt_d.trans (omegaPow_lt_omega1 d)).le
      obtain ⟨Q₁, hQ₁, B₁, hB₁⟩ := exists_compl_automaton_le_omega1 hω1_le A₁
      obtain ⟨Q₂, hQ₂, B₂, hB₂⟩ := exists_compl_automaton_le_omega1 hρ_le A₂
      let e₁ := Fintype.equivFin Q₁
      let e₂ := Fintype.equivFin Q₂
      let B₁' : OrdinalAutomaton (Fin (Fintype.card Q₁)) Γ :=
        { init := e₁ '' B₁.init, accept := e₁ '' B₁.accept,
          step := fun s a s' => B₁.step (e₁.symm s) a (e₁.symm s'),
          limStep := fun P s' => B₁.limStep (e₁.symm '' P) (e₁.symm s') }
      let B₂' : OrdinalAutomaton (Fin (Fintype.card Q₂)) Γ :=
        { init := e₂ '' B₂.init, accept := e₂ '' B₂.accept,
          step := fun s a s' => B₂.step (e₂.symm s) a (e₂.symm s'),
          limStep := fun P s' => B₂.limStep (e₂.symm '' P) (e₂.symm s') }
      have hB₁'_eq : ∀ u : FinOrdinalWord (Ordinal.omega.{u} 1 - 0) Γ,
          (∃ s₀ ∈ B₁'.init, ∃ sf ∈ B₁'.accept, B₁'.HasRun s₀ u.toFun sf) ↔
            ¬ ∃ q₀ ∈ A.init, A.HasRun q₀ u.toFun q := by
        intro u
        have hrun_eq₁ : ∀ a b (v : Iio (Ordinal.omega.{u} 1 - 0) → Γ),
            A₁.HasRun a v b ↔ A.HasRun a v b := fun a b v => by
          rw [A₁.hasRun_iff, A.hasRun_iff]
          exact exists_congr fun r => by rw [A₁.isRun_iff, A.isRun_iff]
        have h1 : u ∈ B₁.language (Ordinal.omega.{u} 1 - 0) ↔
            ¬ ∃ q₀ ∈ A.init, A.HasRun q₀ u.toFun q := by
          rw [hB₁, Set.mem_compl_iff, A₁.mem_language_iff]
          simp only [A₁, Set.mem_singleton_iff, exists_eq_left, hrun_eq₁]
        rw [← h1, B₁.mem_language_iff]
        constructor
        · rintro ⟨s₀, ⟨p₀, hp₀, rfl⟩, sf, ⟨pf, hpf, rfl⟩, hrun⟩
          obtain ⟨r, hr, h0, hend⟩ := B₁'.hasRun_iff.mp hrun
          obtain ⟨hs, hl⟩ := B₁'.isRun_iff.mp hr
          refine ⟨p₀, hp₀, pf, hpf, B₁.hasRun_iff.mpr ⟨fun t => e₁.symm (r t),
            B₁.isRun_iff.mpr ⟨hs, fun β hβ hlim => by
              rw [← limSet_comp_eq e₁.symm r hlim]; exact hl β hβ hlim⟩,
            by dsimp; rw [h0, e₁.symm_apply_apply], by dsimp; rw [hend, e₁.symm_apply_apply]⟩⟩
        · rintro ⟨p₀, hp₀, pf, hpf, hrun⟩
          obtain ⟨r, hr, h0, hend⟩ := B₁.hasRun_iff.mp hrun
          obtain ⟨hs, hl⟩ := B₁.isRun_iff.mp hr
          refine ⟨e₁ p₀, ⟨p₀, hp₀, rfl⟩, e₁ pf, ⟨pf, hpf, rfl⟩,
            B₁'.hasRun_iff.mpr ⟨fun t => e₁ (r t), B₁'.isRun_iff.mpr ⟨by simpa [B₁'] using hs,
              fun β hβ hlim => by
                dsimp only [B₁']; rw [e₁.symm_apply_apply,
                  limSet_comp_eq e₁.symm (fun t => e₁ (r t)) hlim]
                simpa using hl β hβ hlim⟩, congrArg e₁ h0, congrArg e₁ hend⟩⟩
      have hB₂'_eq : ∀ u : FinOrdinalWord ρ Γ,
          (∃ s₀ ∈ B₂'.init, ∃ sf ∈ B₂'.accept, B₂'.HasRun s₀ u.toFun sf) ↔
            ¬ ∃ qf ∈ A.accept, A.HasRun q u.toFun qf := by
        intro u
        have hrun_eq₂ : ∀ a b (v : Iio ρ → Γ),
            A₂.HasRun a v b ↔ A.HasRun a v b := fun a b v => by
          rw [A₂.hasRun_iff, A.hasRun_iff]
          exact exists_congr fun r => by rw [A₂.isRun_iff, A.isRun_iff]
        have h2 : u ∈ B₂.language ρ ↔ ¬ ∃ qf ∈ A.accept, A.HasRun q u.toFun qf := by
          rw [hB₂, Set.mem_compl_iff, A₂.mem_language_iff]
          simp only [A₂, Set.mem_singleton_iff, exists_eq_left, hrun_eq₂]
        rw [← h2, B₂.mem_language_iff]
        constructor
        · rintro ⟨s₀, ⟨p₀, hp₀, rfl⟩, sf, ⟨pf, hpf, rfl⟩, hrun⟩
          obtain ⟨r, hr, h0, hend⟩ := B₂'.hasRun_iff.mp hrun
          obtain ⟨hs, hl⟩ := B₂'.isRun_iff.mp hr
          refine ⟨p₀, hp₀, pf, hpf, B₂.hasRun_iff.mpr ⟨fun t => e₂.symm (r t),
            B₂.isRun_iff.mpr ⟨hs, fun β hβ hlim => by
              rw [← limSet_comp_eq e₂.symm r hlim]; exact hl β hβ hlim⟩,
            by dsimp; rw [h0, e₂.symm_apply_apply], by dsimp; rw [hend, e₂.symm_apply_apply]⟩⟩
        · rintro ⟨p₀, hp₀, pf, hpf, hrun⟩
          obtain ⟨r, hr, h0, hend⟩ := B₂.hasRun_iff.mp hrun
          obtain ⟨hs, hl⟩ := B₂.isRun_iff.mp hr
          refine ⟨e₂ p₀, ⟨p₀, hp₀, rfl⟩, e₂ pf, ⟨pf, hpf, rfl⟩,
            B₂'.hasRun_iff.mpr ⟨fun t => e₂ (r t), B₂'.isRun_iff.mpr ⟨by simpa [B₂'] using hs,
              fun β hβ hlim => by
                dsimp only [B₂']; rw [e₂.symm_apply_apply,
                  limSet_comp_eq e₂.symm (fun t => e₂ (r t)) hlim]
                simpa using hl β hβ hlim⟩, congrArg e₂ h0, congrArg e₂ hend⟩⟩
      let C₁ := concatAutomaton (interAutomaton B₁' M_d) Aρ
      let C₂ := concatAutomaton M_d (interAutomaton B₂' Aρ)
      refine ⟨_, inferInstance, unionAutomaton C₁ C₂, ?_⟩
      ext w
      rw [unionAutomaton_language, Set.mem_union, C₁.mem_language_iff, C₂.mem_language_iff,
        concatAutomaton_accepts_iff, concatAutomaton_accepts_iff, mem_ofPred_eq]
      apply or_congr
      · constructor
        · rintro ⟨β, hβ0, hβα, h1, h2⟩
          rw [interAutomaton_accepts_iff] at h1
          have hmult := (multOmegaPowAutomaton_accepts_iff hd1 Γ _).mp h1.2
          rw [Ordinal.sub_zero] at hmult
          have hexact := (hAρ _ _).mp h2
          have hβ_o1 : β = Ordinal.omega.{u} 1 := (hsplit_uniq β hβα).mp ⟨hmult, hexact⟩
          subst hβ_o1
          rw [← hB₁'_eq (w.restrict 0 (Ordinal.omega.{u} 1) zero_le hgt.le)]
          obtain ⟨s₀, hs₀, sf, hsf, hrun⟩ := h1.1
          exact ⟨s₀, hs₀, sf, hsf, (B₁'.hasRun_congr rfl s₀ sf _ _ fun ξ _ _ =>
            (w.restrict_apply 0 _ zero_le hgt.le _).symm).mp hrun⟩
        · intro hnot
          have hacc := (hB₁'_eq (w.restrict 0 (Ordinal.omega.{u} 1) zero_le hgt.le)).mpr hnot
          obtain ⟨s₀, hs₀, sf, hsf, hrun⟩ := hacc
          have hmult : 0 < Ordinal.omega.{u} 1 - 0 ∧
              Ordinal.omega0 ^ (d : Ordinal.{u}) ∣ Ordinal.omega.{u} 1 - 0 := by
            rw [Ordinal.sub_zero]
            exact ((hsplit_uniq (Ordinal.omega.{u} 1) hgt.le).mpr rfl).1
          refine ⟨Ordinal.omega.{u} 1, Ordinal.omega0_pos.trans Ordinal.omega0_lt_omega_one,
            hgt.le, (interAutomaton_accepts_iff B₁' M_d _).mpr
              ⟨⟨s₀, hs₀, sf, hsf, (B₁'.hasRun_congr rfl s₀ sf _ _ fun ξ _ _ =>
                w.restrict_apply 0 _ zero_le hgt.le _).mp hrun⟩,
              (multOmegaPowAutomaton_accepts_iff hd1 Γ _).mpr hmult⟩,
            (hAρ _ _).mpr rfl⟩
      · constructor
        · rintro ⟨β, hβ0, hβα, h1, h2⟩
          rw [interAutomaton_accepts_iff] at h2
          have hmult := (multOmegaPowAutomaton_accepts_iff hd1 Γ _).mp h1
          rw [Ordinal.sub_zero] at hmult
          have hexact := (hAρ _ _).mp h2.2
          have hβ_o1 : β = Ordinal.omega.{u} 1 := (hsplit_uniq β hβα).mp ⟨hmult, hexact⟩
          subst hβ_o1
          rw [← hB₂'_eq (w.restrict (Ordinal.omega.{u} 1) α hgt.le le_rfl)]
          obtain ⟨s₀, hs₀, sf, hsf, hrun⟩ := h2.1
          exact ⟨s₀, hs₀, sf, hsf, (B₂'.hasRun_congr rfl s₀ sf _ _ fun ξ _ _ =>
            (w.restrict_apply _ α hgt.le le_rfl _).symm).mp hrun⟩
        · intro hnot
          have hacc := (hB₂'_eq (w.restrict (Ordinal.omega.{u} 1) α hgt.le le_rfl)).mpr hnot
          obtain ⟨s₀, hs₀, sf, hsf, hrun⟩ := hacc
          have hmult : 0 < Ordinal.omega.{u} 1 - 0 ∧
              Ordinal.omega0 ^ (d : Ordinal.{u}) ∣ Ordinal.omega.{u} 1 - 0 := by
            rw [Ordinal.sub_zero]
            exact ((hsplit_uniq (Ordinal.omega.{u} 1) hgt.le).mpr rfl).1
          refine ⟨Ordinal.omega.{u} 1, Ordinal.omega0_pos.trans Ordinal.omega0_lt_omega_one,
            hgt.le, (multOmegaPowAutomaton_accepts_iff hd1 Γ _).mpr hmult,
            (interAutomaton_accepts_iff B₂' Aρ _).mpr
              ⟨⟨s₀, hs₀, sf, hsf, (B₂'.hasRun_congr rfl s₀ sf _ _ fun ξ _ _ =>
                w.restrict_apply _ α hgt.le le_rfl _).mp hrun⟩,
              (hAρ _ _).mpr rfl⟩⟩
    obtain ⟨Qall, hQall, Ball, hBall⟩ := exists_inter_finset_automaton (α := α) (Γ := Γ)
      (L := fun q => {w : FinOrdinalWord α Γ |
        (¬ ∃ q₀ ∈ A.init,
          A.HasRun q₀ (w.restrict 0 (Ordinal.omega.{u} 1) zero_le hgt.le).toFun q) ∨
        (¬ ∃ qf ∈ A.accept,
          A.HasRun q (w.restrict (Ordinal.omega.{u} 1) α hgt.le le_rfl).toFun qf)})
      Finset.univ (fun q _ => hq_clause q)
    refine ⟨Qall, hQall, Ball, ?_⟩
    rw [hBall]
    ext w
    rw [Set.mem_compl_iff, hsplit_word w]
    simp only [Set.mem_iInter, Finset.mem_univ, true_implies, mem_ofPred_eq]
    constructor
    · rintro h ⟨q, h1, h2⟩
      rcases h q with h' | h'
      · exact h' h1
      · exact h' h2
    · intro h q
      by_cases h1 : ∃ q₀ ∈ A.init,
          A.HasRun q₀ (w.restrict 0 (Ordinal.omega.{u} 1) zero_le hgt.le).toFun q
      · exact Or.inr (fun h2 => h ⟨q, h1, h2⟩)
      · exact Or.inl h1

/-- Relation complementation below `ω₁ + ω^ω`. -/
theorem exists_compl_rel_automaton {α : Ordinal.{u}} (hα : α < omegaPlus.{u})
    {Q : Type w} {Γ : Type v} [Finite Q] [Inhabited Γ] {r : ℕ}
    (A : OrdinalAutomaton Q (Fin r → Γ)) :
    ∃ (Q' : Type) (_ : Fintype Q') (B : OrdinalAutomaton Q' (Fin r → Γ)),
      B.rel α = (A.rel α)ᶜ := by
  obtain ⟨Q', hQ', B, hB⟩ := exists_compl_automaton hα A
  refine ⟨Q', hQ', B, ?_⟩
  ext ws
  rw [B.mem_rel_iff, Set.mem_compl_iff, A.mem_rel_iff, hB, Set.mem_compl_iff]

/-- Set-difference closure for `(α)`-automatic relations below `ω₁ + ω^ω`. -/
theorem exists_diff_rel_automaton {α : Ordinal.{u}} (hα : α < omegaPlus.{u})
    {Q₁ : Type w} {Q₂ : Type w'} {Γ : Type v} [Finite Q₁] [Finite Q₂] [Inhabited Γ] {r : ℕ}
    (A₁ : OrdinalAutomaton Q₁ (Fin r → Γ)) (A₂ : OrdinalAutomaton Q₂ (Fin r → Γ)) :
    ∃ (Q' : Type) (_ : Fintype Q') (B : OrdinalAutomaton Q' (Fin r → Γ)),
      B.rel α = A₁.rel α \ A₂.rel α := by
  let _ : Fintype Q₁ := Fintype.ofFinite Q₁
  obtain ⟨Q₂', hQ₂', B₂, hB₂⟩ := exists_compl_rel_automaton hα A₂
  let e₁ := Fintype.equivFin Q₁
  let A₁' : OrdinalAutomaton (Fin (Fintype.card Q₁)) (Fin r → Γ) :=
    { init := e₁ '' A₁.init, accept := e₁ '' A₁.accept,
      step := fun s a s' => A₁.step (e₁.symm s) a (e₁.symm s'),
      limStep := fun P s' => A₁.limStep (e₁.symm '' P) (e₁.symm s') }
  have hA₁' : A₁'.rel α = A₁.rel α := by
    ext ws; rw [A₁'.mem_rel_iff, A₁.mem_rel_iff, A₁'.mem_language_iff, A₁.mem_language_iff]
    constructor
    · rintro ⟨s₀, ⟨p₀, hp₀, rfl⟩, sf, ⟨pf, hpf, rfl⟩, hrun⟩
      obtain ⟨r, hr, h0, hend⟩ := A₁'.hasRun_iff.mp hrun
      obtain ⟨hs, hl⟩ := A₁'.isRun_iff.mp hr
      refine ⟨p₀, hp₀, pf, hpf, A₁.hasRun_iff.mpr ⟨fun t => e₁.symm (r t),
        A₁.isRun_iff.mpr ⟨hs, fun β hβ hlim => by
          rw [← limSet_comp_eq e₁.symm r hlim]; exact hl β hβ hlim⟩,
        by dsimp; rw [h0, e₁.symm_apply_apply], by dsimp; rw [hend, e₁.symm_apply_apply]⟩⟩
    · rintro ⟨p₀, hp₀, pf, hpf, hrun⟩
      obtain ⟨r, hr, h0, hend⟩ := A₁.hasRun_iff.mp hrun
      obtain ⟨hs, hl⟩ := A₁.isRun_iff.mp hr
      refine ⟨e₁ p₀, ⟨p₀, hp₀, rfl⟩, e₁ pf, ⟨pf, hpf, rfl⟩,
        A₁'.hasRun_iff.mpr ⟨fun t => e₁ (r t), A₁'.isRun_iff.mpr ⟨by simpa [A₁'] using hs,
          fun β hβ hlim => by
            dsimp only [A₁']; rw [e₁.symm_apply_apply,
              limSet_comp_eq e₁.symm (fun t => e₁ (r t)) hlim]
            simpa using hl β hβ hlim⟩, congrArg e₁ h0, congrArg e₁ hend⟩⟩
  refine ⟨Fin (Fintype.card Q₁) × Q₂', inferInstance, interAutomaton A₁' B₂, ?_⟩
  rw [interAutomaton_rel, hA₁', hB₂]
  rfl

/-- Universal quantification closure `{ws | ∀ w, Fin.cons w ws ∈ A.rel α}` below `ω₁ + ω^ω`. -/
theorem exists_forall_proj_automaton {α : Ordinal.{u}} (hα : α < omegaPlus.{u})
    {Q : Type w} {Γ : Type v} [Finite Q] [Inhabited Γ] {r : ℕ}
    (A : OrdinalAutomaton Q (Fin (r + 1) → Γ)) :
    ∃ (Q' : Type) (_ : Fintype Q') (B : OrdinalAutomaton Q' (Fin r → Γ)),
      B.rel α = {ws : Fin r → FinOrdinalWord α Γ |
        ∀ w : FinOrdinalWord α Γ, Fin.cons w ws ∈ A.rel α} := by
  obtain ⟨Q₁, hQ₁, A_c, hA_c⟩ := exists_compl_rel_automaton hα A
  let P_c := projAutomaton A_c
  obtain ⟨Q₂, hQ₂, B, hB⟩ := exists_compl_rel_automaton hα P_c
  refine ⟨Q₂, hQ₂, B, ?_⟩
  rw [hB, projAutomaton_rel, hA_c]
  ext ws
  simp only [Set.mem_compl_iff, mem_ofPred_eq, not_exists, not_not]

/-- **Injective Presentation Theorem** (Section 2.3, `main.tex:385-410`): for every ordinal
`α < ω₁ + ω^ω`, every `(α)`-automatic structure admits an **injective** `(α)`-automatic
presentation (selecting the `⊑`-minimal representative from each congruence class). -/
theorem exists_injective_presentation {α : Ordinal.{u}} (hα : α < omegaPlus.{u})
    {L : FirstOrder.Language.{0, 0}} [L.IsRelational] {M : Type m} [L.Structure M]
    (P : AlphaAutomaticPresentation α L M) :
    ∃ P' : AlphaAutomaticPresentation α L M, P'.IsInjective := by
  classical
  obtain ⟨le, A_wo, hwo, hle_refl, hle_antisymm, _, hle_tot, hA_wo⟩ :=
    exists_wellOrder_automaton α P.Alpha
  -- Build automaton for `D_min = {x ∈ L(domAut) | ¬ ∃ y ∈ L(domAut), y ≈ x ∧ y ⊏ x}`.
  let A_dom0 : OrdinalAutomaton P.QDom (Fin 2 → P.Alpha) :=
    mapAlphabetAutomaton (fun a => a 0) P.domAut
  have hA_dom0 : A_dom0.rel α = {ws : Fin 2 → FinOrdinalWord α P.Alpha |
      ws 0 ∈ P.domAut.language α} := by
    ext ws; rw [A_dom0.mem_rel_iff, A_dom0.mem_language_iff, mem_ofPred_eq,
      P.domAut.mem_language_iff, mapAlphabetAutomaton_accepts_iff]
    have hfun : (fun β => (FinOrdinalWord.convolve ws).toFun β 0) = (ws 0).toFun := by
      funext β; exact FinOrdinalWord.convolve_apply ws β 0
    rw [hfun]
  obtain ⟨Q_neq, hQ_neq, A_neq, hA_neq⟩ := exists_compl_rel_automaton hα (eqAutomaton P.Alpha)
  let A_lt := interAutomaton A_wo A_neq
  have hA_lt : A_lt.rel α = {ws : Fin 2 → FinOrdinalWord α P.Alpha |
      le (ws 0) (ws 1) ∧ ws 0 ≠ ws 1} := by
    rw [interAutomaton_rel, hA_wo, hA_neq, eqAutomaton_rel]
    ext ws; simp
  let A_bad2 := interAutomaton (interAutomaton A_dom0 P.eqAut) A_lt
  have hA_bad2 : A_bad2.rel α = {ws : Fin 2 → FinOrdinalWord α P.Alpha |
      ws 0 ∈ P.domAut.language α ∧ ws ∈ P.eqAut.rel α ∧ (le (ws 0) (ws 1) ∧ ws 0 ≠ ws 1)} := by
    rw [interAutomaton_rel, interAutomaton_rel, hA_dom0, hA_lt]
    ext ws; simp [and_assoc]
  -- Flatten `projAutomaton A_bad2` to a 1-word automaton on `P.Alpha`.
  let A_hasSmaller1 : OrdinalAutomaton (((P.QDom × P.QEq) × (ColexState × Q_neq)) × Bool)
      P.Alpha := mapAlphabetAutomaton (fun a _ => a) (projAutomaton A_bad2)
  have hA_hasSmaller1 : A_hasSmaller1.language α = {x : FinOrdinalWord α P.Alpha |
      ∃ y ∈ P.domAut.language α, ![y, x] ∈ P.eqAut.rel α ∧ le y x ∧ y ≠ x} := by
    ext x
    rw [A_hasSmaller1.mem_language_iff, mapAlphabetAutomaton_accepts_iff, mem_ofPred_eq]
    have hfun : (fun β (_ : Fin 1) => x.toFun β) =
        (FinOrdinalWord.convolve (fun _ : Fin 1 => x)).toFun := by
      funext β i; exact (FinOrdinalWord.convolve_apply (fun _ : Fin 1 => x) β i).symm
    rw [hfun, ← (projAutomaton A_bad2).mem_language_iff, ← (projAutomaton A_bad2).mem_rel_iff,
      projAutomaton_rel, hA_bad2]
    simp only [mem_ofPred_eq]
    have hvec : ∀ y : FinOrdinalWord α P.Alpha,
        Fin.cons y (fun _ : Fin 1 => x) = ![y, x] := by
      intro y; funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    constructor
    · rintro ⟨y, hyD, hyEq, hlt⟩
      rw [hvec y] at hyD hyEq hlt
      exact ⟨y, hyD, hyEq, hlt⟩
    · rintro ⟨y, hyD, hyEq, hlt⟩
      refine ⟨y, ?_, ?_, ?_⟩ <;> rw [hvec y]
      · exact hyD
      · exact hyEq
      · exact hlt
  obtain ⟨Q_noSm, hQ_noSm, A_noSm, hA_noSm⟩ := exists_compl_automaton hα A_hasSmaller1
  let A_min := interAutomaton P.domAut A_noSm
  have hA_min : A_min.language α = {x : FinOrdinalWord α P.Alpha |
      x ∈ P.domAut.language α ∧
      ∀ y ∈ P.domAut.language α, ![y, x] ∈ P.eqAut.rel α → le x y} := by
    rw [interAutomaton_language, hA_noSm, hA_hasSmaller1]
    ext x; simp only [Set.mem_inter_iff, Set.mem_compl_iff, mem_ofPred_eq, not_exists, not_and]
    constructor
    · rintro ⟨hxD, hno⟩
      refine ⟨hxD, fun y hyD hyEq => ?_⟩
      by_cases heq : y = x
      · rw [heq]; exact hle_refl x
      · by_contra hnotle
        have hlt : le y x ∧ y ≠ x :=
          ⟨(hle_tot y x).resolve_right hnotle, heq⟩
        exact hno y hyD hyEq hlt.1 hlt.2
    · rintro ⟨hxD, hmin⟩
      refine ⟨hxD, fun y hyD hyEq hleyx hne => ?_⟩
      exact hne (hle_antisymm y x hleyx (hmin y hyD hyEq))
  have hsub_dom : A_min.language α ⊆ P.domAut.language α := fun x hx => (hA_min ▸ hx).1
  let P' : AlphaAutomaticPresentation α L M :=
    { Alpha := P.Alpha
      QDom := P.QDom × Q_noSm
      domAut := A_min
      QEq := Unit
      eqAut := eqAutomaton P.Alpha
      QRel := P.QRel
      relAut := P.relAut
      eq_equiv := by
        rw [eqAutomaton_rel]
        exact ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
      rel_congr := by
        intro n R u v huv
        rw [eqAutomaton_rel] at huv
        have heq : (fun i => (u i).1) = (fun i => (v i).1) := funext fun i => huv i
        rw [heq]
      toFun := fun u => P.toFun ⟨u.1, hsub_dom u.2⟩
      surjective := fun m => by
        let S : Set (FinOrdinalWord α P.Alpha) :=
          {x | ∃ hx : x ∈ P.domAut.language α, P.toFun ⟨x, hx⟩ = m}
        obtain ⟨⟨x₀, hx₀⟩, hm₀⟩ := P.surjective m
        have hSne : S.Nonempty := ⟨x₀, hx₀, hm₀⟩
        let x := hwo.wf.min S hSne
        obtain ⟨hxD, hxm⟩ := hwo.wf.min_mem S hSne
        have hxMin : x ∈ A_min.language α := by
          rw [hA_min]
          refine ⟨hxD, fun y hyD hyEq => ?_⟩
          have hym : P.toFun ⟨y, hyD⟩ = m := ((P.ker_iff ⟨y, hyD⟩ ⟨x, hxD⟩).mpr hyEq).trans hxm
          by_cases hxy : y = x
          · rw [hxy]; exact hle_refl x
          · by_contra hnotle
            have hlt : le y x ∧ y ≠ x := ⟨(hle_tot y x).resolve_right hnotle, hxy⟩
            exact hwo.wf.not_lt_min S ⟨hyD, hym⟩ hlt
        exact ⟨⟨x, hxMin⟩, hxm⟩
      ker_iff := fun u v => by
        rw [eqAutomaton_rel, mem_ofPred_eq, P.ker_iff]
        constructor
        · intro heq
          have hu := (Set.ext_iff.mp hA_min u.1).mp u.2
          have hv := (Set.ext_iff.mp hA_min v.1).mp v.2
          have h1 : le u.1 v.1 := hu.2 v.1 (hsub_dom v.2) (P.eq_equiv.symm heq)
          have h2 : le v.1 u.1 := hv.2 u.1 (hsub_dom u.2) heq
          exact hle_antisymm u.1 v.1 h1 h2
        · intro heq
          have heq' : (⟨u.1, hsub_dom u.2⟩ : P.domAut.language α) = ⟨v.1, hsub_dom v.2⟩ :=
            Subtype.ext heq
          rw [heq']; exact P.eq_equiv.refl _
      rel_iff := fun R u => P.rel_iff R (fun i => ⟨(u i).1, hsub_dom (u i).2⟩) }
  refine ⟨P', ?_⟩
  rw [AlphaAutomaticPresentation.isInjective_iff]
  intro u v
  rw [eqAutomaton_rel, mem_ofPred_eq]
  exact ⟨Subtype.ext, congrArg Subtype.val⟩

end

end Papers.arxiv_1410_5197
