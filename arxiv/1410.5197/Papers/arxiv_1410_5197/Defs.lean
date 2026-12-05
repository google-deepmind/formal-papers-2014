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

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card
public import Mathlib.ModelTheory.Basic
public import Mathlib.ModelTheory.Graph
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
public import Mathlib.SetTheory.Ordinal.Exponential

import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Ordinal.Principal

/-!
# Core Definitions for Finite-Word Ordinal-Automatic Structures

This module formalizes Section 2 (`sec:defs`) of Alexander Kartzow, *The field of the Reals and
the Random Graph are not Finite-Word Ordinal-Automatic* (`arXiv:1410.5197`):

- Countable and uncountable cofinality, `ω₁ + ω ^ ω`, and the truncation/coefficient decomposition
  `α = α_{\sim n} + ω^n m_n + ... + m_0` (with helper lemmas `ord_le_add_right`, `ord_le_add_left`,
  and `ordMod_add_lt`).
- Cofinal limit sets `lim_β w`, finite-support `(α)`-words `Γ^{(α)}`, restrictions `w ↾ [γ, δ)`,
  concatenation, and tuple convolution.
- Ordinal automata (`OrdinalAutomaton`), runs, accepting runs, languages, recognized relations,
  and run splitting/concatenation equivalences.
- `(α)`-automatic presentations of finite relational first-order structures (`IsAlphaAutomatic`,
  `IsInjective`) and the relational signature for rings/integral domains.
- Growth-rate invariants (`Indistinguishable`, `IsFree`, `IsMaximalFree`, `restrictCard`,
  `growthRateOn`, `growthRate`).
-/

namespace Papers.arxiv_1410_5197

open Ordinal Cardinal Set FirstOrder

universe u v w m

public section

/-! ### Section 2.1: Ordinals -/

/-- An ordinal `α` has countable cofinality (`α.cof ≤ ℵ₀`). -/
def HasCountableCofinality (α : Ordinal.{u}) : Prop :=
  α.cof ≤ Cardinal.aleph0

/-- An ordinal `α` has uncountable cofinality (`ℵ₀ < α.cof`). -/
def HasUncountableCofinality (α : Ordinal.{u}) : Prop :=
  Cardinal.aleph0 < α.cof

/-- The threshold ordinal `ω₁ + ω ^ ω` (`\OmegaPlus` in the paper). -/
noncomputable def omegaPlus : Ordinal.{u} :=
  Ordinal.omega 1 + Ordinal.omega0 ^ Ordinal.omega0

/-- The largest multiple `α_{\sim n} = ω^{n+1} · β` of `ω^{n+1}` below or equal to `α`. -/
noncomputable def ordTrunc (α : Ordinal.{u}) (n : ℕ) : Ordinal.{u} :=
  Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal) *
    (α / Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal))

private theorem ordCoeff_lt_omega0 (α : Ordinal.{u}) (i : ℕ) :
    (α % Ordinal.omega0 ^ ((i + 1 : ℕ) : Ordinal)) / Ordinal.omega0 ^ (i : Ordinal) <
      Ordinal.omega0 := by
  rw [← Ordinal.lt_mul_iff_div_lt (Ordinal.opow_ne_zero _ Ordinal.omega0_ne_zero)]
  have hexp : ((i + 1 : ℕ) : Ordinal.{u}) = (i : Ordinal.{u}) + 1 := by push_cast; rfl
  rw [← Ordinal.opow_add_one, ← hexp]
  exact Ordinal.mod_lt α (Ordinal.opow_ne_zero _ Ordinal.omega0_ne_zero)

/-- The natural-number coefficient `m_i` of `ω^i` in the base-`ω` expansion of `α`. -/
noncomputable def ordCoeff (α : Ordinal.{u}) (i : ℕ) : ℕ :=
  Classical.choose (Ordinal.lt_omega0.mp (ordCoeff_lt_omega0 α i))

/-- The polynomial tail `ω^n · c n + ω^{n-1} · c (n-1) + ... + c 0`. -/
noncomputable def ordPoly (c : ℕ → ℕ) : ℕ → Ordinal.{u}
  | 0 => (c 0 : Ordinal.{u})
  | n + 1 => Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal.{u}) * (c (n + 1) : Ordinal.{u}) +
      ordPoly c n

theorem ordPoly_zero (c : ℕ → ℕ) : ordPoly.{u} c 0 = (c 0 : Ordinal.{u}) := by rfl

theorem ordPoly_succ (c : ℕ → ℕ) (n : ℕ) :
    ordPoly.{u} c (n + 1) =
      Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal.{u}) * (c (n + 1) : Ordinal.{u}) +
        ordPoly.{u} c n := by rfl

theorem ord_le_add_right (a b : Ordinal.{u}) : a ≤ a + b := by
  simp

theorem ord_le_add_left (a b : Ordinal.{u}) : b ≤ a + b := by
  simp

theorem hasCountableCofinality_iff {α : Ordinal.{u}} :
    HasCountableCofinality α ↔ α.cof ≤ Cardinal.aleph0 := by rfl

theorem hasUncountableCofinality_iff {α : Ordinal.{u}} :
    HasUncountableCofinality α ↔ Cardinal.aleph0 < α.cof := by rfl

theorem omegaPlus_eq :
    omegaPlus.{u} = Ordinal.omega 1 + Ordinal.omega0 ^ Ordinal.omega0 := by rfl

theorem hasUncountableCofinality_iff_not_countable {α : Ordinal.{u}} :
    HasUncountableCofinality α ↔ ¬ HasCountableCofinality α :=
  not_le.symm

theorem hasCountableCofinality_zero : HasCountableCofinality (0 : Ordinal.{u}) := by
  simp [HasCountableCofinality]

theorem hasCountableCofinality_succ (α : Ordinal.{u}) : HasCountableCofinality (α + 1) := by
  rw [HasCountableCofinality, Ordinal.cof_add_one]
  exact one_le_aleph0

theorem hasCountableCofinality_of_lt_omega1 {α : Ordinal.{u}} (h : α < Ordinal.omega 1) :
    HasCountableCofinality α := by
  rw [HasCountableCofinality]
  have hcard : α.card ≤ Cardinal.aleph0 := by
    rw [← Cardinal.lt_aleph_one_iff]
    exact Cardinal.lt_ord.mp (by rw [Cardinal.ord_aleph]; exact h)
  exact (Ordinal.cof_le_card α).trans hcard

theorem hasUncountableCofinality_omega1 : HasUncountableCofinality (Ordinal.omega.{u} 1) := by
  rw [HasUncountableCofinality, Cardinal.cof_omega_one]
  exact Cardinal.aleph0_lt_aleph_one

theorem hasCountableCofinality_iff_seq {α : Ordinal.{u}} :
    HasCountableCofinality α ↔ α = 0 ∨ ∃ f : ℕ → Ordinal.{u}, α = ⨆ i, f i + 1 := by
  constructor
  · intro h
    rcases eq_or_ne α 0 with rfl | hne
    · exact Or.inl rfl
    · right
      by_cases hlim : Order.IsSuccLimit α
      · have hcof : α.cof = Cardinal.aleph0 := by
          apply le_antisymm h
          exact Ordinal.aleph0_le_cof_iff.mpr (Ordinal.one_lt_cof_iff.mpr hlim)
        obtain ⟨s, hs_cof, hs_type⟩ := Ordinal.exists_ord_cof_eq (α := Iio α)
        have hlift : Order.cof (Iio α) = Cardinal.aleph0 := by
          rw [Ordinal.cof_Iio, ← Ordinal.lift_cof, hcof, Cardinal.lift_aleph0]
        rw [hlift, Cardinal.ord_aleph0] at hs_type
        have hpos : (0 : Ordinal.{u}) < α := lt_of_le_of_ne (zero_le) hne.symm
        let e : ℕ → s := fun n =>
          Ordinal.enum ((· < ·) : s → s → Prop) ⟨(n : Ordinal.{u + 1}), by
            rw [hs_type]; exact Ordinal.natCast_lt_omega0 n⟩
        refine ⟨fun n => (e n : Iio α).1, ?_⟩
        have hbdd : BddAbove (range fun i : ℕ => (e i : Iio α).1 + 1) :=
          ⟨α, by rintro _ ⟨i, rfl⟩; exact Order.succ_le_of_lt (e i).1.2⟩
        apply le_antisymm
        · by_contra hlt
          push Not at hlt
          obtain ⟨x, hx_mem, hle⟩ := hs_cof ⟨_, hlt⟩
          have hti : Ordinal.typein ((· < ·) : s → s → Prop) ⟨x, hx_mem⟩ <
              Ordinal.omega0.{u + 1} := by
            rw [← hs_type]
            exact Ordinal.typein_lt_type _ _
          obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hti
          have hen : (e n : s) = ⟨x, hx_mem⟩ := by
            dsimp [e]
            have h1 : (⟨(n : Ordinal.{u + 1}), by rw [hs_type]; exact Ordinal.natCast_lt_omega0 n⟩ :
                Iio (Ordinal.type ((· < ·) : s → s → Prop))) =
                ⟨Ordinal.typein ((· < ·) : s → s → Prop) ⟨x, hx_mem⟩,
                  Ordinal.typein_lt_type _ _⟩ := by
              ext; exact hn.symm
            rw [h1]
            exact Ordinal.enum_typein _ _
          have h1 : (e n : Iio α).1 + 1 ≤ ⨆ i, (e i : Iio α).1 + 1 :=
            le_ciSup hbdd n
          have h2 : (⨆ i, (e i : Iio α).1 + 1) < (e n : Iio α).1 + 1 := by
            have hx_eq : (e n : Iio α).1 = x.1 :=
              congrArg (fun y : s => y.1.1) hen
            rw [hx_eq]
            exact lt_of_le_of_lt hle (Order.lt_succ x.1)
          exact not_lt_of_ge h1 h2
        · exact ciSup_le fun i => Order.succ_le_of_lt (e i).1.2
      · obtain ⟨β, rfl⟩ : ∃ β, α = β + 1 := by
          have hnot_pre : ¬ Order.IsSuccPrelimit α := fun hpre =>
            hlim ⟨fun hmin => hne (le_antisymm (hmin zero_le) zero_le), hpre⟩
          rw [Order.not_isSuccPrelimit_iff] at hnot_pre
          rcases hnot_pre with ⟨β, hβ⟩
          exact ⟨β, by rw [← Order.succ_eq_add_one, hβ.succ_eq]⟩
        exact ⟨fun _ => β, by simp⟩
  · rintro (rfl | ⟨f, rfl⟩)
    · exact hasCountableCofinality_zero
    · by_contra hunc
      rw [HasCountableCofinality, not_le] at hunc
      have hcard : Cardinal.lift.{u} #ℕ < (Ordinal.lift.{0} (⨆ i, f i + 1)).cof := by
        simpa [Cardinal.mk_nat] using hunc
      have hlt : ∀ i, f i < ⨆ j, f j + 1 := by
        intro i
        have hbdd : BddAbove (range fun j : ℕ => f j + 1) :=
          Ordinal.bddAbove_of_small
        exact lt_of_lt_of_le (Order.lt_succ (f i)) (le_ciSup hbdd i)
      exact lt_irrefl _ (Ordinal.lift_iSup_add_one_lt_of_lt_cof hcard hlt)

theorem ordTrunc_add_mod (α : Ordinal.{u}) (n : ℕ) :
    ordTrunc α n + α % Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal) = α :=
  Ordinal.div_add_mod α (Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal))

theorem ordTrunc_le (α : Ordinal.{u}) (n : ℕ) : ordTrunc α n ≤ α := by
  conv_rhs => rw [← ordTrunc_add_mod α n]
  exact ord_le_add_right _ _

theorem ordTrunc_dvd (α : Ordinal.{u}) (n : ℕ) :
    Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal) ∣ ordTrunc α n :=
  dvd_mul_right _ _

theorem lt_ordTrunc_add_omegaPow (α : Ordinal.{u}) (n : ℕ) :
    α < ordTrunc α n + Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal) := by
  have hmod : α % Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal) <
      Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal) :=
    Ordinal.mod_lt α (Ordinal.opow_ne_zero _ Ordinal.omega0_ne_zero)
  conv_lhs => rw [← ordTrunc_add_mod α n]
  exact add_lt_add_right hmod _

theorem ordTrunc_mono {α β : Ordinal.{u}} (h : α ≤ β) (n : ℕ) :
    ordTrunc α n ≤ ordTrunc β n := by
  unfold ordTrunc
  have hdiv : α / Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal) ≤
      β / Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal) := by
    have hpos : Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal.{u}) ≠ 0 :=
      Ordinal.opow_ne_zero _ Ordinal.omega0_ne_zero
    by_contra hgt
    push Not at hgt
    have hlt : β < Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal.{u}) *
        (α / Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal.{u})) :=
      (Ordinal.lt_mul_iff_div_lt hpos).mpr hgt
    exact not_lt_of_ge ((ordTrunc_le α n).trans h) hlt
  exact mul_le_mul_right hdiv _

theorem ordTrunc_zero (n : ℕ) : ordTrunc (0 : Ordinal.{u}) n = 0 := by
  simp [ordTrunc]

theorem ordTrunc_ordTrunc (α : Ordinal.{u}) (n : ℕ) :
    ordTrunc (ordTrunc α n) n = ordTrunc α n := by
  unfold ordTrunc
  rw [Ordinal.mul_div_cancel _ (Ordinal.opow_ne_zero _ Ordinal.omega0_ne_zero)]

theorem ordTrunc_of_dvd {α : Ordinal.{u}} {n : ℕ}
    (h : Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal) ∣ α) : ordTrunc α n = α := by
  rcases h with ⟨q, rfl⟩
  unfold ordTrunc
  rw [Ordinal.mul_div_cancel _ (Ordinal.opow_ne_zero _ Ordinal.omega0_ne_zero)]

theorem ordPoly_lt (c : ℕ → ℕ) (n : ℕ) :
    ordPoly c n < Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal.{u}) := by
  induction n with
  | zero =>
    simp only [ordPoly, Nat.zero_add, Nat.cast_one, Ordinal.opow_one]
    exact Ordinal.natCast_lt_omega0 (c 0)
  | succ n ih =>
    rw [ordPoly]
    have h1 : Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal.{u}) * (c (n + 1) : Ordinal.{u}) <
        Ordinal.omega0 ^ ((n + 2 : ℕ) : Ordinal.{u}) := by
      have hexp : ((n + 2 : ℕ) : Ordinal.{u}) = ((n + 1 : ℕ) : Ordinal.{u}) + 1 := by
        norm_cast
      rw [hexp, Ordinal.opow_add_one]
      exact mul_lt_mul_of_pos_left (Ordinal.natCast_lt_omega0 _)
        (Ordinal.opow_pos _ Ordinal.omega0_pos)
    have h2 : ordPoly c n < Ordinal.omega0 ^ ((n + 2 : ℕ) : Ordinal.{u}) :=
      ih.trans ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr
        (by exact_mod_cast Nat.lt_succ_self (n + 1)))
    exact Ordinal.isPrincipal_add_omega0_opow _ h1 h2

theorem ordCoeff_cast (α : Ordinal.{u}) (i : ℕ) :
    ((ordCoeff α i : ℕ) : Ordinal.{u}) =
      (α % Ordinal.omega0 ^ ((i + 1 : ℕ) : Ordinal)) / Ordinal.omega0 ^ (i : Ordinal) :=
  (Classical.choose_spec (Ordinal.lt_omega0.mp (ordCoeff_lt_omega0 α i))).symm

theorem ordPoly_ordCoeff (α : Ordinal.{u}) (n : ℕ) :
    ordPoly (ordCoeff α) n = α % Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal.{u}) := by
  induction n with
  | zero =>
    simp only [ordPoly, Nat.zero_add, Nat.cast_one, Ordinal.opow_one]
    rw [ordCoeff_cast]
    simp
  | succ n ih =>
    rw [ordPoly, ordCoeff_cast, ih]
    have hexp : ((n + 2 : ℕ) : Ordinal.{u}) = ((n + 1 : ℕ) : Ordinal.{u}) + 1 := by
      norm_cast
    have hmod_mod : (α % Ordinal.omega0 ^ ((n + 2 : ℕ) : Ordinal.{u})) %
        Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal.{u}) =
        α % Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal.{u}) := by
      have hdvd : Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal.{u}) ∣
          Ordinal.omega0 ^ ((n + 2 : ℕ) : Ordinal.{u}) := by
        rw [hexp, Ordinal.opow_add_one]
        exact dvd_mul_right _ _
      rcases hdvd with ⟨k, hk⟩
      have hdiv := Ordinal.div_add_mod α (Ordinal.omega0 ^ ((n + 2 : ℕ) : Ordinal.{u}))
      conv_rhs => rw [← hdiv, hk, mul_assoc]
      rw [Ordinal.mul_add_mod_self]
      rw [← hk]
    rw [← hmod_mod]
    exact Ordinal.div_add_mod _ _

theorem ordTrunc_add_ordPoly (α : Ordinal.{u}) (n : ℕ) :
    ordTrunc α n + ordPoly (ordCoeff α) n = α := by
  rw [ordPoly_ordCoeff, ordTrunc_add_mod]

theorem ordTrunc_add_lt {q r : Ordinal.{u}} {n : ℕ}
    (hr : r < Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal.{u})) :
    ordTrunc (Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal.{u}) * q + r) n =
      Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal.{u}) * q := by
  unfold ordTrunc
  rw [Ordinal.mul_add_div _ (Ordinal.opow_ne_zero _ Ordinal.omega0_ne_zero),
    Ordinal.div_eq_zero_of_lt hr, add_zero]

theorem ordMod_add_lt {q r : Ordinal.{u}} {n : ℕ}
    (hr : r < Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal.{u})) :
    (Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal.{u}) * q + r) %
      Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal.{u}) = r := by
  rw [Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt hr]

theorem ordCoeff_of_decomp {q : Ordinal.{u}} {c : ℕ → ℕ} {n : ℕ} :
    ∀ {i : ℕ}, i ≤ n →
      ordCoeff (Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal.{u}) * q + ordPoly c n) i = c i := by
  intro i hi
  have hsame : ordCoeff (Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal.{u}) * q + ordPoly c n) i =
      ordCoeff (ordPoly c n) i := by
    apply Nat.cast_injective (R := Ordinal.{u})
    rw [ordCoeff_cast, ordCoeff_cast]
    have hdvd : Ordinal.omega0 ^ ((i + 1 : ℕ) : Ordinal.{u}) ∣
        Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal.{u}) :=
      Ordinal.opow_dvd_opow Ordinal.omega0 (by exact_mod_cast Nat.succ_le_succ hi)
    rcases hdvd with ⟨k, hk⟩
    rw [hk, mul_assoc, Ordinal.mul_add_mod_self]
  rw [hsame]
  clear hsame q
  induction n with
  | zero =>
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
    subst hi0
    rw [ordPoly]
    apply Nat.cast_injective (R := Ordinal.{u})
    rw [ordCoeff_cast]
    simp [Ordinal.mod_eq_of_lt (Ordinal.natCast_lt_omega0 (c 0))]
  | succ n ih =>
    rw [ordPoly]
    rcases eq_or_lt_of_le hi with rfl | hlt
    · apply Nat.cast_injective (R := Ordinal.{u})
      rw [ordCoeff_cast]
      have hlt' : Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal.{u}) * (c (n + 1) : Ordinal.{u}) +
          ordPoly c n < Ordinal.omega0 ^ ((n + 2 : ℕ) : Ordinal.{u}) := ordPoly_lt c (n + 1)
      rw [Ordinal.mod_eq_of_lt hlt',
        Ordinal.mul_add_div _ (Ordinal.opow_ne_zero _ Ordinal.omega0_ne_zero),
        Ordinal.div_eq_zero_of_lt (ordPoly_lt c n), add_zero]
    · have hi' : i ≤ n := Nat.lt_succ_iff.mp hlt
      have hdvd : Ordinal.omega0 ^ ((i + 1 : ℕ) : Ordinal.{u}) ∣
          Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal.{u}) :=
        Ordinal.opow_dvd_opow Ordinal.omega0 (by exact_mod_cast Nat.succ_le_succ hi')
      rcases hdvd with ⟨k, hk⟩
      have heq : ordCoeff
          (Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal.{u}) * (c (n + 1) : Ordinal.{u}) +
            ordPoly c n) i = ordCoeff (ordPoly c n) i := by
        apply Nat.cast_injective (R := Ordinal.{u})
        rw [ordCoeff_cast, ordCoeff_cast, hk, mul_assoc, Ordinal.mul_add_mod_self]
      rw [heq, ih hi']

theorem ordPoly_eq_iff {c₁ c₂ : ℕ → ℕ} {n : ℕ} :
    ordPoly.{u} c₁ n = ordPoly.{u} c₂ n ↔ ∀ i ≤ n, c₁ i = c₂ i := by
  constructor
  · intro h i hi
    have h1 := ordCoeff_of_decomp (q := (0 : Ordinal.{u})) (c := c₁) hi
    have h2 := ordCoeff_of_decomp (q := (0 : Ordinal.{u})) (c := c₂) hi
    simp only [mul_zero, zero_add] at h1 h2
    rw [← h1, h, h2]
  · intro h
    induction n with
    | zero => simp [ordPoly, h 0 le_rfl]
    | succ n ih =>
      simp only [ordPoly, h (n + 1) le_rfl, ih (fun i hi => h i (Nat.le_succ_of_le hi))]

theorem omegaPow_lt_omega1 (n : ℕ) :
    Ordinal.omega0 ^ (n : Ordinal.{u}) < Ordinal.omega.{u} 1 := by
  rw [← Cardinal.ord_aleph 1, Cardinal.lt_ord]
  rcases eq_or_ne n 0 with rfl | hne
  · simp only [Nat.cast_zero, Ordinal.opow_zero, Ordinal.card_one]
    exact one_lt_aleph0.trans Cardinal.aleph0_lt_aleph_one
  · have hne' : (n : Ordinal.{u}) ≠ 0 := by exact_mod_cast hne
    rw [Ordinal.card_omega0_opow hne']
    exact lt_of_le_of_lt (max_le le_rfl (by simp)) Cardinal.aleph0_lt_aleph_one

theorem ordTrunc_omega1_mul (c : ℕ) (n : ℕ) :
    ordTrunc (Ordinal.omega.{u} 1 * c) n = Ordinal.omega.{u} 1 * c := by
  apply ordTrunc_of_dvd
  have hmul : Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal.{u}) * Ordinal.omega.{u} 1 =
      Ordinal.omega.{u} 1 :=
    (Ordinal.isPrincipal_mul_iff_mul_left_eq.mp (Ordinal.isPrincipal_mul_omega 1)) _
      (Ordinal.opow_pos _ Ordinal.omega0_pos) (omegaPow_lt_omega1 (n + 1))
  refine ⟨Ordinal.omega.{u} 1 * c, ?_⟩
  rw [← mul_assoc, hmul]

theorem omegaPow_dvd_omega1 (n : ℕ) :
    Ordinal.omega0 ^ (n : Ordinal.{u}) ∣ Ordinal.omega.{u} 1 :=
  ⟨Ordinal.omega.{u} 1,
    ((Ordinal.isPrincipal_mul_iff_mul_left_eq.mp (Ordinal.isPrincipal_mul_omega 1)) _
      (Ordinal.opow_pos _ Ordinal.omega0_pos) (omegaPow_lt_omega1 n)).symm⟩

theorem ordCoeff_zero (i : ℕ) : ordCoeff (0 : Ordinal.{u}) i = 0 := by
  apply Nat.cast_injective (R := Ordinal.{u})
  rw [ordCoeff_cast]
  simp

theorem ordCoeff_eq_of_eq_mod {α β : Ordinal.{u}} {n i : ℕ} (hi : i ≤ n)
    (h : α % Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal.{u}) =
      β % Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal.{u})) :
    ordCoeff α i = ordCoeff β i := by
  rw [← ordPoly_ordCoeff, ← ordPoly_ordCoeff] at h
  exact (ordPoly_eq_iff.mp h) i hi

/-! ### Section 2.2: Ordinal-Shaped Words -/

/-- The cofinal limit set `\lim_\beta w` of a map `w : Iic α → A` at an ordinal `β`. -/
def limSet {α : Ordinal.{u}} {A : Type v} (w : Iic α → A) (β : Ordinal.{u}) : Set A :=
  {a | ∀ β' < β, ∃ β'', β' < β'' ∧ β'' < β ∧ ∃ h : β'' ≤ α, w ⟨β'', h⟩ = a}

theorem mem_limSet_iff {α : Ordinal.{u}} {A : Type v} {w : Iic α → A}
    {β : Ordinal.{u}} {a : A} :
    a ∈ limSet w β ↔ ∀ β' < β, ∃ β'', β' < β'' ∧ β'' < β ∧ ∃ h : β'' ≤ α, w ⟨β'', h⟩ = a := by
  rfl

theorem limSet_nonempty {α : Ordinal.{u}} {A : Type v} [Finite A]
    (w : Iic α → A) {β : Ordinal.{u}} (hβ : Order.IsSuccLimit β) (hβα : β ≤ α) :
    (limSet w β).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hbound : ∀ a : A, ∃ γ < β, ∀ δ, γ < δ → δ < β → ∀ h : δ ≤ α, w ⟨δ, h⟩ ≠ a := by
    intro a
    have ha : a ∉ limSet w β := by rw [hempty]; exact Set.notMem_empty a
    simp only [limSet, Set.mem_ofPred_eq, not_forall, not_exists, not_and] at ha
    rcases ha with ⟨γ, hγ, hrest⟩
    exact ⟨γ, hγ, hrest⟩
  choose f hf_lt hf_avoid using hbound
  have hfin : (Set.range f).Finite := Set.finite_range f
  by_cases hA : Nonempty A
  · let γ := hfin.toFinset.sup' (by simpa using Set.range_nonempty f) id
    have hγ_lt : γ < β := by
      rw [Finset.sup'_lt_iff]
      intro x hx
      rw [Set.Finite.mem_toFinset] at hx
      rcases hx with ⟨a, rfl⟩
      exact hf_lt a
    have hγ1_lt : γ + 1 < β := hβ.succ_lt hγ_lt
    let a0 := w ⟨γ + 1, hγ1_lt.le.trans hβα⟩
    have hfa0_le : f a0 ≤ γ :=
      Finset.le_sup' (f := id) (hfin.mem_toFinset.mpr ⟨a0, rfl⟩)
    exact hf_avoid a0 (γ + 1) (lt_of_le_of_lt hfa0_le (Order.lt_succ γ)) hγ1_lt
      (hγ1_lt.le.trans hβα) rfl
  · rw [not_nonempty_iff] at hA
    exact hA.false (w ⟨0, mem_Iic.mpr zero_le⟩)

/-- An `(α)`-word (finite-support `α`-word) over an alphabet `Γ` with blank symbol `default`. -/
@[ext]
structure FinOrdinalWord (α : Ordinal.{u}) (Γ : Type v) [Inhabited Γ] where
  /-- The underlying letter function on positions `< α`. -/
  toFun : Iio α → Γ
  /-- Only finitely many positions carry a non-blank symbol. -/
  finite_support : {β : Iio α | toFun β ≠ default}.Finite

instance {α : Ordinal.{u}} {Γ : Type v} [Inhabited Γ] :
    CoeFun (FinOrdinalWord α Γ) (fun _ => Iio α → Γ) where
  coe := FinOrdinalWord.toFun

/-- The finite support `\supp(w) ⊆ α` of an `(α)`-word as a `Finset Ordinal`. -/
noncomputable def FinOrdinalWord.supp {α : Ordinal.{u}} {Γ : Type v} [Inhabited Γ]
    (w : FinOrdinalWord α Γ) : Finset Ordinal.{u} :=
  w.finite_support.toFinset.image Subtype.val

theorem FinOrdinalWord.mem_supp_iff {α : Ordinal.{u}} {Γ : Type v} [Inhabited Γ]
    (w : FinOrdinalWord α Γ) {β : Ordinal.{u}} :
    β ∈ w.supp ↔ ∃ h : β < α, w ⟨β, h⟩ ≠ default := by
  simp [FinOrdinalWord.supp]

theorem FinOrdinalWord.lt_of_mem_supp {α : Ordinal.{u}} {Γ : Type v} [Inhabited Γ]
    {w : FinOrdinalWord α Γ} {β : Ordinal.{u}} (h : β ∈ w.supp) : β < α :=
  ((w.mem_supp_iff).mp h).1

theorem FinOrdinalWord.apply_eq_default_of_not_mem_supp {α : Ordinal.{u}} {Γ : Type v}
    [Inhabited Γ] {w : FinOrdinalWord α Γ} {β : Iio α} (h : β.1 ∉ w.supp) :
    w β = default := by
  by_contra hne
  exact h (w.mem_supp_iff.mpr ⟨β.2, hne⟩)

/-- The all-blank `(α)`-word `\diamond^α`. -/
def FinOrdinalWord.blank (α : Ordinal.{u}) (Γ : Type v) [Inhabited Γ] :
    FinOrdinalWord α Γ where
  toFun := fun _ => default
  finite_support := by simp

theorem FinOrdinalWord.blank_apply {α : Ordinal.{u}} {Γ : Type v} [Inhabited Γ]
    (β : Iio α) : FinOrdinalWord.blank α Γ β = default := by
  rfl

theorem FinOrdinalWord.supp_blank (α : Ordinal.{u}) (Γ : Type v) [Inhabited Γ] :
    (FinOrdinalWord.blank α Γ).supp = ∅ := by
  ext β
  simp [FinOrdinalWord.mem_supp_iff, FinOrdinalWord.blank_apply]

instance {α : Ordinal.{u}} {Γ : Type v} [Inhabited Γ] : Inhabited (FinOrdinalWord α Γ) :=
  ⟨FinOrdinalWord.blank α Γ⟩

/-- Constant `α`-word `σ^α` (not necessarily finite-support). -/
def constWord (α : Ordinal.{u}) {Γ : Type v} (σ : Γ) : Iio α → Γ :=
  fun _ => σ

theorem constWord_apply (α : Ordinal.{u}) {Γ : Type v} (σ : Γ) (β : Iio α) :
    constWord α σ β = σ := by rfl

/-- Subword restriction `w ↾ [γ, δ)` for an arbitrary `α`-word `w : Iio α → Γ`. -/
noncomputable def sliceWord {α : Ordinal.{u}} {Γ : Type v} (w : Iio α → Γ)
    (γ δ : Ordinal.{u}) (hγδ : γ ≤ δ) (hδα : δ ≤ α) : Iio (δ - γ) → Γ :=
  fun ξ => w ⟨γ + ξ.1, by
    have hlt : γ + ξ.1 < γ + (δ - γ) := add_lt_add_right ξ.2 γ
    rw [Ordinal.add_sub_cancel_of_le hγδ] at hlt
    exact lt_of_lt_of_le hlt hδα⟩

theorem sliceWord_apply {α : Ordinal.{u}} {Γ : Type v} (w : Iio α → Γ)
    (γ δ : Ordinal.{u}) (hγδ : γ ≤ δ) (hδα : δ ≤ α) (ξ : Iio (δ - γ)) :
    sliceWord w γ δ hγδ hδα ξ =
      w ⟨γ + ξ.1, lt_of_lt_of_le (by
        have hlt : γ + ξ.1 < γ + (δ - γ) := add_lt_add_right ξ.2 γ
        rwa [Ordinal.add_sub_cancel_of_le hγδ] at hlt) hδα⟩ := by rfl

/-- Concatenation `w₁ + w₂` of an `α₁`-word and an `α₂`-word into an `(α₁ + α₂)`-word. -/
noncomputable def appendWord {α₁ α₂ : Ordinal.{u}} {Γ : Type v}
    (w₁ : Iio α₁ → Γ) (w₂ : Iio α₂ → Γ) : Iio (α₁ + α₂) → Γ :=
  fun β =>
    if h : β.1 < α₁ then w₁ ⟨β.1, h⟩
    else w₂ ⟨β.1 - α₁, by
      have hge : α₁ ≤ β.1 := not_lt.mp h
      have hlt : α₁ + (β.1 - α₁) < α₁ + α₂ := by
        rw [Ordinal.add_sub_cancel_of_le hge]; exact β.2
      exact lt_of_add_lt_add_left hlt⟩

theorem appendWord_left {α₁ α₂ : Ordinal.{u}} {Γ : Type v}
    (w₁ : Iio α₁ → Γ) (w₂ : Iio α₂ → Γ) {β : Ordinal.{u}} (h : β < α₁) :
    appendWord w₁ w₂ ⟨β, lt_of_lt_of_le h (ord_le_add_right α₁ α₂)⟩ = w₁ ⟨β, h⟩ := by
  simp [appendWord, h]

theorem appendWord_right {α₁ α₂ : Ordinal.{u}} {Γ : Type v}
    (w₁ : Iio α₁ → Γ) (w₂ : Iio α₂ → Γ) {ξ : Ordinal.{u}} (h : ξ < α₂) :
    appendWord w₁ w₂ ⟨α₁ + ξ, add_lt_add_right h α₁⟩ = w₂ ⟨ξ, h⟩ := by
  have hnot : ¬ (α₁ + ξ < α₁) := not_lt.mpr (ord_le_add_right α₁ ξ)
  simp [appendWord, hnot, Ordinal.add_sub_cancel]

/-- Subword restriction `w ↾ [γ, δ)` for a finite-support `(α)`-word. -/
noncomputable def FinOrdinalWord.restrict {α : Ordinal.{u}} {Γ : Type v} [Inhabited Γ]
    (w : FinOrdinalWord α Γ) (γ δ : Ordinal.{u}) (hγδ : γ ≤ δ) (hδα : δ ≤ α) :
    FinOrdinalWord (δ - γ) Γ where
  toFun := sliceWord w.toFun γ δ hγδ hδα
  finite_support := by
    have hinj : Function.Injective
        (fun ξ : Iio (δ - γ) => (⟨γ + ξ.1, lt_of_lt_of_le (by
          simpa [Ordinal.add_sub_cancel_of_le hγδ] using add_lt_add_right ξ.2 γ) hδα⟩ :
            Iio α)) := by
      intro x y hxy
      ext
      exact add_left_cancel (congrArg Subtype.val hxy)
    exact w.finite_support.preimage hinj.injOn

theorem FinOrdinalWord.restrict_apply {α : Ordinal.{u}} {Γ : Type v} [Inhabited Γ]
    (w : FinOrdinalWord α Γ) (γ δ : Ordinal.{u}) (hγδ : γ ≤ δ) (hδα : δ ≤ α)
    (ξ : Iio (δ - γ)) :
    (w.restrict γ δ hγδ hδα).toFun ξ = sliceWord w.toFun γ δ hγδ hδα ξ := by
  rfl

/-- Concatenation `w₁ + w₂` of finite-support ordinal words. -/
noncomputable def FinOrdinalWord.append {α₁ α₂ : Ordinal.{u}} {Γ : Type v} [Inhabited Γ]
    (w₁ : FinOrdinalWord α₁ Γ) (w₂ : FinOrdinalWord α₂ Γ) :
    FinOrdinalWord (α₁ + α₂) Γ where
  toFun := appendWord w₁.toFun w₂.toFun
  finite_support := by
    let f₁ : Iio α₁ → Iio (α₁ + α₂) :=
      fun β => ⟨β.1, lt_of_lt_of_le β.2 (ord_le_add_right α₁ α₂)⟩
    let f₂ : Iio α₂ → Iio (α₁ + α₂) :=
      fun ξ => ⟨α₁ + ξ.1, add_lt_add_right ξ.2 α₁⟩
    have hsub : {β : Iio (α₁ + α₂) | appendWord w₁.toFun w₂.toFun β ≠ default} ⊆
        (f₁ '' {β : Iio α₁ | w₁.toFun β ≠ default}) ∪
        (f₂ '' {ξ : Iio α₂ | w₂.toFun ξ ≠ default}) := by
      intro β hβ
      simp only [mem_ofPred_eq, appendWord] at hβ
      by_cases hlt : β.1 < α₁
      · left
        refine ⟨⟨β.1, hlt⟩, ?_, by ext; rfl⟩
        simpa [hlt] using hβ
      · right
        have hge : α₁ ≤ β.1 := not_lt.mp hlt
        have hξ : β.1 - α₁ < α₂ :=
          lt_of_add_lt_add_left (by rw [Ordinal.add_sub_cancel_of_le hge]; exact β.2)
        refine ⟨⟨β.1 - α₁, hξ⟩, ?_, ?_⟩
        · simpa [hlt] using hβ
        · ext; exact Ordinal.add_sub_cancel_of_le hge
    exact ((w₁.finite_support.image f₁).union (w₂.finite_support.image f₂)).subset hsub

theorem FinOrdinalWord.append_apply {α₁ α₂ : Ordinal.{u}} {Γ : Type v} [Inhabited Γ]
    (w₁ : FinOrdinalWord α₁ Γ) (w₂ : FinOrdinalWord α₂ Γ) (ξ : Iio (α₁ + α₂)) :
    (w₁.append w₂).toFun ξ = appendWord w₁.toFun w₂.toFun ξ := by
  rfl

/-- Convolution `\otimes \bar w` of a tuple of `α`-words. -/
def convolveWord {α : Ordinal.{u}} {Γ : Type v} {r : ℕ}
    (ws : Fin r → Iio α → Γ) : Iio α → (Fin r → Γ) :=
  fun β i => ws i β

/-- Convolution `\otimes \bar w` of a tuple of finite-support `(α)`-words. -/
def FinOrdinalWord.convolve {α : Ordinal.{u}} {Γ : Type v} [Inhabited Γ] {r : ℕ}
    (ws : Fin r → FinOrdinalWord α Γ) : FinOrdinalWord α (Fin r → Γ) where
  toFun := fun β i => ws i β
  finite_support := by
    have hsub : {β : Iio α | (fun i => ws i β) ≠ default} ⊆
        ⋃ i : Fin r, {β : Iio α | ws i β ≠ default} := by
      intro β hβ
      simp only [mem_ofPred_eq, ne_eq, funext_iff, not_forall] at hβ
      rcases hβ with ⟨i, hi⟩
      exact Set.mem_iUnion.mpr ⟨i, hi⟩
    exact (Set.finite_iUnion fun i => (ws i).finite_support).subset hsub

/-- Projecting the `i`-th component out of a convolved finite-support `(α)`-word. -/
def FinOrdinalWord.unconvolve {α : Ordinal.{u}} {Γ : Type v} [Inhabited Γ] {r : ℕ}
    (w : FinOrdinalWord α (Fin r → Γ)) (i : Fin r) : FinOrdinalWord α Γ where
  toFun := fun β => w β i
  finite_support := by
    refine w.finite_support.subset ?_
    intro β hβ hdef
    exact hβ (congrFun hdef i)

theorem FinOrdinalWord.convolve_apply {α : Ordinal.{u}} {Γ : Type v} [Inhabited Γ] {r : ℕ}
    (ws : Fin r → FinOrdinalWord α Γ) (β : Iio α) (i : Fin r) :
    FinOrdinalWord.convolve ws β i = ws i β := by
  rfl

theorem FinOrdinalWord.unconvolve_convolve {α : Ordinal.{u}} {Γ : Type v} [Inhabited Γ] {r : ℕ}
    (ws : Fin r → FinOrdinalWord α Γ) (i : Fin r) :
    (FinOrdinalWord.convolve ws).unconvolve i = ws i := by
  ext β; rfl

theorem FinOrdinalWord.convolve_unconvolve {α : Ordinal.{u}} {Γ : Type v} [Inhabited Γ] {r : ℕ}
    (w : FinOrdinalWord α (Fin r → Γ)) :
    FinOrdinalWord.convolve (fun i => w.unconvolve i) = w := by
  ext β i; rfl

/-- The union of supports `\supp(E) = \bigcup_{w ∈ E} \supp(w)` of a finite set of words. -/
noncomputable def wordSetSupp {α : Ordinal.{u}} {Γ : Type v} [Inhabited Γ]
    (E : Finset (FinOrdinalWord α Γ)) : Finset Ordinal.{u} :=
  E.biUnion FinOrdinalWord.supp

theorem mem_wordSetSupp_iff {α : Ordinal.{u}} {Γ : Type v} [Inhabited Γ]
    {E : Finset (FinOrdinalWord α Γ)} {β : Ordinal.{u}} :
    β ∈ wordSetSupp E ↔ ∃ w ∈ E, β ∈ w.supp :=
  Finset.mem_biUnion

/-! ### Section 2.3: Ordinal Automata and Automatic Structures -/

/-- A Büchi-style ordinal automaton `(Q, Γ, I, F, δ)` with successor and limit transitions. -/
structure OrdinalAutomaton (Q : Type w) (Γ : Type v) where
  /-- Set of initial states `I ⊆ Q`. -/
  init : Set Q
  /-- Set of final (accepting) states `F ⊆ Q`. -/
  accept : Set Q
  /-- Successor transition relation `δ_succ ⊆ Q × Γ × Q`. -/
  step : Q → Γ → Q → Prop
  /-- Limit transition relation `δ_lim ⊆ 2^Q × Q`. -/
  limStep : Set Q → Q → Prop

/-- A run of `A` on an `α`-word `w : Iio α → Γ` is a map `r : Iic α → Q` respecting successor
and limit transitions. -/
def OrdinalAutomaton.IsRun {Q : Type w} {Γ : Type v} (A : OrdinalAutomaton Q Γ)
    {α : Ordinal.{u}} (w : Iio α → Γ) (r : Iic α → Q) : Prop :=
  (∀ β (h : β < α),
    A.step (r ⟨β, mem_Iic.mpr h.le⟩) (w ⟨β, mem_Iio.mpr h⟩)
      (r ⟨β + 1, mem_Iic.mpr (Order.succ_le_of_lt h)⟩)) ∧
  (∀ β (h : β ≤ α), Order.IsSuccLimit β → A.limStep (limSet r β) (r ⟨β, mem_Iic.mpr h⟩))

/-- An accepting run of `A` on `w`: a run starting in `A.init` and ending in `A.accept`. -/
def OrdinalAutomaton.IsAcceptingRun {Q : Type w} {Γ : Type v} (A : OrdinalAutomaton Q Γ)
    {α : Ordinal.{u}} (w : Iio α → Γ) (r : Iic α → Q) : Prop :=
  A.IsRun w r ∧ r ⟨0, mem_Iic.mpr zero_le⟩ ∈ A.init ∧ r ⟨α, mem_Iic.mpr le_rfl⟩ ∈ A.accept

/-- Reachability `q \xrightarrow[A]{w} q'`: there exists a run of `A` on `w` from `q` to `q'`. -/
def OrdinalAutomaton.HasRun {Q : Type w} {Γ : Type v} (A : OrdinalAutomaton Q Γ)
    {α : Ordinal.{u}} (q : Q) (w : Iio α → Γ) (q' : Q) : Prop :=
  ∃ r : Iic α → Q, A.IsRun w r ∧ r ⟨0, mem_Iic.mpr zero_le⟩ = q ∧ r ⟨α, mem_Iic.mpr le_rfl⟩ = q'

/-- The `(α)`-language `L_{Γ^{(α)}}(A)` of finite-support `(α)`-words accepted by `A`. -/
def OrdinalAutomaton.language {Q : Type w} {Γ : Type v} [Inhabited Γ]
    (A : OrdinalAutomaton Q Γ) (α : Ordinal.{u}) : Set (FinOrdinalWord α Γ) :=
  {w | ∃ q₀ ∈ A.init, ∃ qf ∈ A.accept, A.HasRun q₀ w.toFun qf}

/-- The `r`-ary relation `R(A)` on `Γ^{(α)}` recognized by an `r`-dimensional automaton `A`. -/
def OrdinalAutomaton.rel {Q : Type w} {Γ : Type v} [Inhabited Γ] {r : ℕ}
    (A : OrdinalAutomaton Q (Fin r → Γ)) (α : Ordinal.{u}) :
    Set (Fin r → FinOrdinalWord α Γ) :=
  {ws | FinOrdinalWord.convolve ws ∈ A.language α}

theorem OrdinalAutomaton.isRun_iff {Q : Type w} {Γ : Type v} (A : OrdinalAutomaton Q Γ)
    {α : Ordinal.{u}} {w : Iio α → Γ} {r : Iic α → Q} :
    A.IsRun w r ↔
      (∀ β (h : β < α),
        A.step (r ⟨β, mem_Iic.mpr h.le⟩) (w ⟨β, mem_Iio.mpr h⟩)
          (r ⟨β + 1, mem_Iic.mpr (Order.succ_le_of_lt h)⟩)) ∧
      (∀ β (h : β ≤ α), Order.IsSuccLimit β → A.limStep (limSet r β) (r ⟨β, mem_Iic.mpr h⟩)) := by
  rfl

theorem OrdinalAutomaton.hasRun_iff {Q : Type w} {Γ : Type v} (A : OrdinalAutomaton Q Γ)
    {α : Ordinal.{u}} {q : Q} {w : Iio α → Γ} {q' : Q} :
    A.HasRun q w q' ↔
      ∃ r : Iic α → Q, A.IsRun w r ∧ r ⟨0, mem_Iic.mpr zero_le⟩ = q ∧
        r ⟨α, mem_Iic.mpr le_rfl⟩ = q' := by
  rfl

theorem OrdinalAutomaton.mem_language_iff {Q : Type w} {Γ : Type v} [Inhabited Γ]
    (A : OrdinalAutomaton Q Γ) {α : Ordinal.{u}} {w : FinOrdinalWord α Γ} :
    w ∈ A.language α ↔ ∃ q₀ ∈ A.init, ∃ qf ∈ A.accept, A.HasRun q₀ w.toFun qf := by
  rfl

theorem OrdinalAutomaton.mem_rel_iff {Q : Type w} {Γ : Type v} [Inhabited Γ] {r : ℕ}
    (A : OrdinalAutomaton Q (Fin r → Γ)) {α : Ordinal.{u}}
    {ws : Fin r → FinOrdinalWord α Γ} :
    ws ∈ A.rel α ↔ FinOrdinalWord.convolve ws ∈ A.language α := by
  rfl

theorem OrdinalAutomaton.mem_language_iff_exists_acceptingRun {Q : Type w} {Γ : Type v}
    [Inhabited Γ] (A : OrdinalAutomaton Q Γ) {α : Ordinal.{u}} (w : FinOrdinalWord α Γ) :
    w ∈ A.language α ↔ ∃ r, A.IsAcceptingRun w.toFun r := by
  constructor
  · rintro ⟨q₀, hq₀, qf, hqf, r, hrun, hr0, hrα⟩
    exact ⟨r, hrun, hr0.symm ▸ hq₀, hrα.symm ▸ hqf⟩
  · rintro ⟨r, hrun, hr0, hrα⟩
    exact ⟨r ⟨0, mem_Iic.mpr zero_le⟩, hr0, r ⟨α, mem_Iic.mpr le_rfl⟩, hrα, r, hrun, rfl, rfl⟩

theorem OrdinalAutomaton.hasRun_zero_iff {Q : Type w} {Γ : Type v} (A : OrdinalAutomaton Q Γ)
    (q q' : Q) (w : Iio (0 : Ordinal.{u}) → Γ) :
    A.HasRun q w q' ↔ q = q' := by
  constructor
  · rintro ⟨r, _, h0, h1⟩; exact h0.symm.trans h1
  · rintro rfl
    refine ⟨fun _ => q, ⟨?_, ?_⟩, rfl, rfl⟩
    · intro β h; exact absurd h (not_lt_of_ge zero_le)
    · intro β h hlim
      have h0 : β = 0 := le_antisymm h zero_le
      subst h0
      exact False.elim (hlim.1 (fun _ _ => zero_le))

theorem OrdinalAutomaton.hasRun_one_iff {Q : Type w} {Γ : Type v} (A : OrdinalAutomaton Q Γ)
    (q q' : Q) (w : Iio (1 : Ordinal.{u}) → Γ) :
    A.HasRun q w q' ↔ A.step q (w ⟨0, mem_Iio.mpr zero_lt_one⟩) q' := by
  constructor
  · rintro ⟨r, ⟨hstep, _⟩, h0, h1⟩
    have h := hstep 0 zero_lt_one
    simpa [h0, h1] using h
  · intro hs
    refine ⟨fun β => if β.1 = 0 then q else q', ⟨?_, ?_⟩, by simp, by simp⟩
    · intro β hlt
      have h0 : β = 0 := by
        have hle0 : β ≤ 0 := Order.lt_succ_iff.mp (by simpa using hlt)
        exact le_antisymm hle0 zero_le
      subst h0
      simpa using hs
    · intro β hle hlim
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact absurd hlim (by simpa using Order.not_isSuccLimit_succ (0 : Ordinal.{u}))
      · have h0 : β = 0 := le_antisymm (Order.lt_succ_iff.mp (by simpa using hlt)) zero_le
        subst h0
        exact False.elim (hlim.1 (fun _ _ => zero_le))

theorem limSet_shift_eq {α₁ α₂ : Ordinal.{u}} {A : Type v}
    (r : Iic (α₁ + α₂) → A) {ξ : Ordinal.{u}} (hξ : Order.IsSuccLimit ξ) (hξ2 : ξ ≤ α₂) :
    limSet r (α₁ + ξ) =
      limSet (fun t : Iic α₂ => r ⟨α₁ + t.1, add_le_add_right t.2 α₁⟩) ξ := by
  ext a
  simp only [limSet, mem_ofPred_eq]
  constructor
  · intro ha ξ' hξ'
    obtain ⟨β'', h1, h2, hle, hval⟩ := ha (α₁ + ξ') (add_lt_add_right hξ' α₁)
    have hge : α₁ ≤ β'' := (ord_le_add_right α₁ ξ').trans h1.le
    refine ⟨β'' - α₁, ?_, ?_, ?_, ?_⟩
    · exact lt_of_add_lt_add_left (by rw [Ordinal.add_sub_cancel_of_le hge]; exact h1)
    · exact lt_of_add_lt_add_left (by rw [Ordinal.add_sub_cancel_of_le hge]; exact h2)
    · exact (le_of_lt (lt_of_add_lt_add_left
        (by rw [Ordinal.add_sub_cancel_of_le hge]; exact h2))).trans hξ2
    · convert hval using 2; ext; exact Ordinal.add_sub_cancel_of_le hge
  · intro ha β' hβ'
    by_cases hlt : β' < α₁
    · obtain ⟨ξ'', _, hξ''2, hle, hval⟩ := ha 0 hξ.bot_lt
      refine ⟨α₁ + ξ'', lt_of_lt_of_le hlt (ord_le_add_right α₁ ξ''),
        add_lt_add_right hξ''2 α₁, add_le_add_right hle α₁, hval⟩
    · have hge : α₁ ≤ β' := not_lt.mp hlt
      have hsub_lt : β' - α₁ < ξ :=
        lt_of_add_lt_add_left (by rw [Ordinal.add_sub_cancel_of_le hge]; exact hβ')
      obtain ⟨ξ'', h1, h2, hle, hval⟩ := ha (β' - α₁) hsub_lt
      refine ⟨α₁ + ξ'', ?_, add_lt_add_right h2 α₁, add_le_add_right hle α₁, hval⟩
      calc β' = α₁ + (β' - α₁) := (Ordinal.add_sub_cancel_of_le hge).symm
        _ < α₁ + ξ'' := add_lt_add_right h1 α₁

theorem OrdinalAutomaton.hasRun_append_iff {Q : Type w} {Γ : Type v}
    (A : OrdinalAutomaton Q Γ) {α₁ α₂ : Ordinal.{u}}
    (q q'' : Q) (w₁ : Iio α₁ → Γ) (w₂ : Iio α₂ → Γ) :
    A.HasRun q (appendWord w₁ w₂) q'' ↔
      ∃ q' : Q, A.HasRun q w₁ q' ∧ A.HasRun q' w₂ q'' := by
  constructor
  · rintro ⟨r, ⟨hstep, hlim⟩, hr0, hrα⟩
    refine ⟨r ⟨α₁, ord_le_add_right α₁ α₂⟩, ?_, ?_⟩
    · refine ⟨fun β => r ⟨β.1, β.2.trans (ord_le_add_right α₁ α₂)⟩, ⟨?_, ?_⟩, hr0, rfl⟩
      · intro β hlt
        have h := hstep β (lt_of_lt_of_le hlt (ord_le_add_right α₁ α₂))
        simpa [appendWord_left w₁ w₂ hlt] using h
      · intro β hle hβlim
        have h := hlim β (hle.trans (ord_le_add_right α₁ α₂)) hβlim
        have heq : limSet r β =
            limSet (fun t : Iic α₁ => r ⟨t.1, t.2.trans (ord_le_add_right α₁ α₂)⟩) β := by
          ext a; simp only [limSet, mem_ofPred_eq]
          constructor <;> intro ha β' hβ'
          · obtain ⟨β'', h1, h2, _, hv⟩ := ha β' hβ'
            exact ⟨β'', h1, h2, h2.le.trans hle, hv⟩
          · obtain ⟨β'', h1, h2, h3, hv⟩ := ha β' hβ'
            exact ⟨β'', h1, h2, h3.trans (ord_le_add_right α₁ α₂), hv⟩
        rwa [← heq]
    · refine ⟨fun ξ => r ⟨α₁ + ξ.1, add_le_add_right ξ.2 α₁⟩, ⟨?_, ?_⟩, ?_, hrα⟩
      · intro ξ hlt
        have h := hstep (α₁ + ξ) (add_lt_add_right hlt α₁)
        have hadd : α₁ + (ξ + 1) = (α₁ + ξ) + 1 := (add_assoc α₁ ξ 1).symm
        simpa [appendWord_right w₁ w₂ hlt, hadd] using h
      · intro ξ hle hξlim
        have hlim' : Order.IsSuccLimit (α₁ + ξ) := Ordinal.isSuccLimit_add α₁ hξlim
        have h := hlim (α₁ + ξ) (add_le_add_right hle α₁) hlim'
        rwa [limSet_shift_eq r hξlim hle] at h
      · simp
  · rintro ⟨q', ⟨r₁, ⟨hstep₁, hlim₁⟩, hr₁0, hr₁α⟩, ⟨r₂, ⟨hstep₂, hlim₂⟩, hr₂0, hr₂α⟩⟩
    let r : Iic (α₁ + α₂) → Q := fun β =>
      if h : β.1 ≤ α₁ then r₁ ⟨β.1, h⟩
      else r₂ ⟨β.1 - α₁, by
        have hge : α₁ ≤ β.1 := le_of_not_ge h
        have hle' : α₁ + (β.1 - α₁) ≤ α₁ + α₂ := by
          rw [Ordinal.add_sub_cancel_of_le hge]; exact β.2
        exact le_of_add_le_add_left hle'⟩
    have hr_le : ∀ β (h : β ≤ α₁),
        r ⟨β, h.trans (ord_le_add_right α₁ α₂)⟩ = r₁ ⟨β, h⟩ := by
      intro β h; simp [r, h]
    have hr_add : ∀ ξ (h : ξ ≤ α₂),
        r ⟨α₁ + ξ, add_le_add_right h α₁⟩ = r₂ ⟨ξ, h⟩ := by
      intro ξ h
      by_cases h0 : ξ = 0
      · subst h0
        simp [r, hr₁α, hr₂0]
      · have hnot : ¬ (α₁ + ξ ≤ α₁) := by
          intro hle
          have : ξ ≤ 0 := by simpa using hle
          exact h0 (le_antisymm this zero_le)
        simp [r, hnot, Ordinal.add_sub_cancel]
    refine ⟨r, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro β hlt
      by_cases h1 : β < α₁
      · rw [appendWord_left w₁ w₂ h1, hr_le β h1.le, hr_le (β + 1) (Order.succ_le_of_lt h1)]
        exact hstep₁ β h1
      · have hge : α₁ ≤ β := not_lt.mp h1
        set ξ := β - α₁
        have hβeq : β = α₁ + ξ := (Ordinal.add_sub_cancel_of_le hge).symm
        have hξlt : ξ < α₂ := lt_of_add_lt_add_left (by rwa [← hβeq])
        have hsucc : β + 1 = α₁ + (ξ + 1) := by rw [hβeq, add_assoc]
        have heq1 : r ⟨β, hlt.le⟩ = r₂ ⟨ξ, hξlt.le⟩ := by
          convert hr_add ξ hξlt.le using 2; ext; exact hβeq
        have heq2 : r ⟨β + 1, Order.succ_le_of_lt hlt⟩ =
            r₂ ⟨ξ + 1, Order.succ_le_of_lt hξlt⟩ := by
          convert hr_add (ξ + 1) (Order.succ_le_of_lt hξlt) using 2; ext; exact hsucc
        have hw : appendWord w₁ w₂ ⟨β, hlt⟩ = w₂ ⟨ξ, hξlt⟩ := by
          convert appendWord_right w₁ w₂ hξlt using 2; ext; exact hβeq
        rw [heq1, heq2, hw]
        exact hstep₂ ξ hξlt
    · intro β hle hβlim
      by_cases h1 : β ≤ α₁
      · rw [hr_le β h1]
        have hls : limSet r β = limSet r₁ β := by
          ext a; simp only [limSet, mem_ofPred_eq]
          constructor <;> intro ha β' hβ'
          · obtain ⟨β'', hlt1, hlt2, _, hv⟩ := ha β' hβ'
            refine ⟨β'', hlt1, hlt2, hlt2.le.trans h1, ?_⟩
            simpa [hr_le β'' (hlt2.le.trans h1)] using hv
          · obtain ⟨β'', hlt1, hlt2, h3, hv⟩ := ha β' hβ'
            refine ⟨β'', hlt1, hlt2, h3.trans (ord_le_add_right α₁ α₂), ?_⟩
            simpa [hr_le β'' h3] using hv
        rw [hls]
        exact hlim₁ β h1 hβlim
      · have hgt : α₁ < β := not_le.mp h1
        set ξ := β - α₁
        have hβeq : β = α₁ + ξ := (Ordinal.add_sub_cancel_of_le hgt.le).symm
        have hξle : ξ ≤ α₂ := le_of_add_le_add_left (by rwa [← hβeq])
        have hξpos : 0 < ξ := by
          by_contra h0
          have : ξ = 0 := le_antisymm (not_lt.mp h0) zero_le
          rw [this, add_zero] at hβeq
          exact ne_of_gt hgt hβeq
        have hξlim : Order.IsSuccLimit ξ := by
          refine ⟨fun hmin => hξpos.ne' (le_antisymm (hmin zero_le) zero_le),
            Order.isSuccPrelimit_iff_succ_lt.mpr ?_⟩
          intro η hη
          have hlt' : α₁ + η < β := by rw [hβeq]; exact add_lt_add_right hη α₁
          have hsucc : (α₁ + η) + 1 < β := hβlim.succ_lt hlt'
          rw [hβeq, add_assoc] at hsucc
          exact lt_of_add_lt_add_left hsucc
        have heq_r : r ⟨β, hle⟩ = r₂ ⟨ξ, hξle⟩ := by
          convert hr_add ξ hξle using 2; ext; exact hβeq
        have hls : limSet r β = limSet r₂ ξ := by
          have h1' : limSet r β = limSet r (α₁ + ξ) := by rw [← hβeq]
          rw [h1', limSet_shift_eq r hξlim hξle]
          ext a; simp only [limSet, mem_ofPred_eq]
          constructor <;> intro ha ξ' hξ'
          · obtain ⟨ξ'', hlt1, hlt2, h3, hv⟩ := ha ξ' hξ'
            exact ⟨ξ'', hlt1, hlt2, h3, by simpa [hr_add ξ'' h3] using hv⟩
          · obtain ⟨ξ'', hlt1, hlt2, h3, hv⟩ := ha ξ' hξ'
            exact ⟨ξ'', hlt1, hlt2, h3, by simpa [hr_add ξ'' h3] using hv⟩
        rw [heq_r, hls]
        exact hlim₂ ξ hξle hξlim
    · simpa [r] using hr₁0
    · simpa using (hr_add α₂ le_rfl).trans hr₂α

theorem OrdinalAutomaton.hasRun_congr {Q : Type w} {Γ : Type v} (A : OrdinalAutomaton Q Γ)
    {α₁ α₂ : Ordinal.{u}} (hα : α₁ = α₂) (q q' : Q)
    (w₁ : Iio α₁ → Γ) (w₂ : Iio α₂ → Γ)
    (hw : ∀ β (h1 : β < α₁) (h2 : β < α₂), w₁ ⟨β, h1⟩ = w₂ ⟨β, h2⟩) :
    A.HasRun q w₁ q' ↔ A.HasRun q w₂ q' := by
  subst hα
  have hfun : w₁ = w₂ := funext fun β => hw β.1 β.2 β.2
  rw [hfun]

theorem OrdinalAutomaton.hasRun_split_iff {Q : Type w} {Γ : Type v}
    (A : OrdinalAutomaton Q Γ) {α β : Ordinal.{u}} (hβα : β ≤ α)
    (q q'' : Q) (w : Iio α → Γ) :
    A.HasRun q w q'' ↔
      ∃ q' : Q,
        A.HasRun q (sliceWord w 0 β zero_le hβα) q' ∧
        A.HasRun q' (sliceWord w β α hβα le_rfl) q'' := by
  have hlen : (β - 0) + (α - β) = α := by
    rw [Ordinal.sub_zero, Ordinal.add_sub_cancel_of_le hβα]
  rw [← A.hasRun_append_iff q q''
      (sliceWord w 0 β zero_le hβα)
      (sliceWord w β α hβα le_rfl)]
  refine A.hasRun_congr hlen.symm q q'' w _ ?_
  intro ξ h1 h2
  by_cases hlt : ξ < β - 0
  · rw [appendWord_left _ _ hlt]
    simp [sliceWord]
  · have hge : β - 0 ≤ ξ := not_lt.mp hlt
    rw [Ordinal.sub_zero] at hge
    have hξ : ξ = (β - 0) + (ξ - β) := by
      rw [Ordinal.sub_zero, Ordinal.add_sub_cancel_of_le hge]
    have hsublt : ξ - β < α - β :=
      lt_of_add_lt_add_left (by
        rw [Ordinal.add_sub_cancel_of_le hge, Ordinal.add_sub_cancel_of_le hβα]; exact h1)
    have hr := appendWord_right
      (sliceWord w 0 β zero_le hβα)
      (sliceWord w β α hβα le_rfl) hsublt
    have hEq : appendWord (sliceWord w 0 β zero_le hβα)
        (sliceWord w β α hβα le_rfl) ⟨ξ, h2⟩ =
        sliceWord w β α hβα le_rfl ⟨ξ - β, hsublt⟩ := by
      convert hr using 2; ext; exact hξ
    rw [hEq]
    simp only [sliceWord]
    congr 1; ext; exact (Ordinal.add_sub_cancel_of_le hge).symm

/-- An `(α)`-automatic presentation of a relational first-order structure `M` in a finite
relational language `L` (Definition in Section 2.3). -/
structure AlphaAutomaticPresentation (α : Ordinal.{u}) (L : FirstOrder.Language.{0, 0})
    [L.IsRelational] (M : Type m) [L.Structure M] where
  /-- Finite alphabet `Γ` with distinguished blank symbol `default`. -/
  Alpha : Type
  /-- Finiteness of the alphabet `Γ`. -/
  [instFintypeAlpha : Fintype Alpha]
  /-- Distinguished blank symbol `default ∈ Γ`. -/
  [instInhabitedAlpha : Inhabited Alpha]
  /-- State space for the domain automaton `A`. -/
  QDom : Type
  /-- Finiteness of `QDom`. -/
  [instFintypeQDom : Fintype QDom]
  /-- Domain automaton `A` recognizing `L(A) ⊆ Γ^{(α)}`. -/
  domAut : OrdinalAutomaton QDom Alpha
  /-- State space for the congruence automaton `A_≈`. -/
  QEq : Type
  /-- Finiteness of `QEq`. -/
  [instFintypeQEq : Fintype QEq]
  /-- 2-dimensional automaton `A_≈` recognizing the congruence relation. -/
  eqAut : OrdinalAutomaton QEq (Fin 2 → Alpha)
  /-- State spaces for the relation automata `A_R`. -/
  QRel : ∀ {n : ℕ}, L.Relations n → Type
  /-- Finiteness of each `QRel R`. -/
  [instFintypeQRel : ∀ {n} (R : L.Relations n), Fintype (QRel R)]
  /-- `r`-dimensional automaton `A_R` recognizing each relation `R` of `L`. -/
  relAut : ∀ {n : ℕ} (R : L.Relations n), OrdinalAutomaton (QRel R) (Fin n → Alpha)
  /-- `R(A_≈)` is an equivalence relation on `L(A)`. -/
  eq_equiv : Equivalence (fun u v : domAut.language α => ![u.1, v.1] ∈ eqAut.rel α)
  /-- `R(A_≈)` is a congruence for every relation `R(A_R)` on `L(A)`. -/
  rel_congr : ∀ {n : ℕ} (R : L.Relations n) (u v : Fin n → domAut.language α),
    (∀ i, ![(u i).1, (v i).1] ∈ eqAut.rel α) →
    ((fun i => (u i).1) ∈ (relAut R).rel α ↔ (fun i => (v i).1) ∈ (relAut R).rel α)
  /-- Surjective homomorphism `π : L(A) → M` whose kernel is `R(A_≈)` and which induces an
  isomorphism `L(A)/R(A_≈) ≅ M`. -/
  toFun : domAut.language α → M
  surjective : Function.Surjective toFun
  ker_iff : ∀ u v : domAut.language α, toFun u = toFun v ↔ ![u.1, v.1] ∈ eqAut.rel α
  rel_iff : ∀ {n : ℕ} (R : L.Relations n) (u : Fin n → domAut.language α),
    FirstOrder.Language.Structure.RelMap R (fun i => toFun (u i)) ↔
      (fun i => (u i).1) ∈ (relAut R).rel α

instance {α : Ordinal.{u}} {L : FirstOrder.Language.{0, 0}} [L.IsRelational]
    {M : Type m} [L.Structure M] (P : AlphaAutomaticPresentation α L M) :
    Fintype P.Alpha := P.instFintypeAlpha

instance {α : Ordinal.{u}} {L : FirstOrder.Language.{0, 0}} [L.IsRelational]
    {M : Type m} [L.Structure M] (P : AlphaAutomaticPresentation α L M) :
    Inhabited P.Alpha := P.instInhabitedAlpha

instance {α : Ordinal.{u}} {L : FirstOrder.Language.{0, 0}} [L.IsRelational]
    {M : Type m} [L.Structure M] (P : AlphaAutomaticPresentation α L M) :
    Fintype P.QDom := P.instFintypeQDom

instance {α : Ordinal.{u}} {L : FirstOrder.Language.{0, 0}} [L.IsRelational]
    {M : Type m} [L.Structure M] (P : AlphaAutomaticPresentation α L M) :
    Fintype P.QEq := P.instFintypeQEq

instance {α : Ordinal.{u}} {L : FirstOrder.Language.{0, 0}} [L.IsRelational]
    {M : Type m} [L.Structure M] (P : AlphaAutomaticPresentation α L M) {n : ℕ}
    (R : L.Relations n) :
    Fintype (P.QRel R) := P.instFintypeQRel R

/-- The quotient `Setoid` on `L(A)` induced by `R(A_≈)`. -/
def AlphaAutomaticPresentation.domSetoid {α : Ordinal.{u}} {L : FirstOrder.Language.{0, 0}}
    [L.IsRelational] {M : Type m} [L.Structure M]
    (P : AlphaAutomaticPresentation α L M) : Setoid (P.domAut.language α) where
  r u v := ![u.1, v.1] ∈ P.eqAut.rel α
  iseqv := P.eq_equiv

/-- The `L`-structure on the quotient `L(A) / R(A_≈)`. -/
@[instance_reducible]
def AlphaAutomaticPresentation.quotStructure {α : Ordinal.{u}} {L : FirstOrder.Language.{0, 0}}
    [hrel : L.IsRelational] {M : Type m} [L.Structure M]
    (P : AlphaAutomaticPresentation α L M) : L.Structure (Quotient P.domSetoid) where
  funMap f := IsEmpty.elim (hrel _) f
  RelMap R x :=
    let _ := P.domSetoid
    (fun i => (Quotient.out (x i)).1) ∈ (P.relAut R).rel α

/-- The canonical first-order isomorphism `L(A) / R(A_≈) ≃[L] M` induced by a presentation. -/
noncomputable def AlphaAutomaticPresentation.quotEquiv {α : Ordinal.{u}}
    {L : FirstOrder.Language.{0, 0}} [hrel : L.IsRelational] {M : Type m} [L.Structure M]
    (P : AlphaAutomaticPresentation α L M) :
    let _ := P.quotStructure
    L.Equiv (Quotient P.domSetoid) M :=
  let _ := P.domSetoid
  let _ := P.quotStructure
  let f : Quotient P.domSetoid → M :=
    Quotient.lift P.toFun (fun _ _ h => (P.ker_iff _ _).mpr h)
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      refine Quotient.inductionOn₂ x y (fun u v huv => ?_) hxy
      exact Quotient.sound ((P.ker_iff u v).mp huv)
    · intro y
      obtain ⟨u, rfl⟩ := P.surjective y
      exact ⟨Quotient.mk P.domSetoid u, rfl⟩
  { toEquiv := Equiv.ofBijective f hbij
    map_fun' := fun fn => IsEmpty.elim (hrel _) fn
    map_rel' := by
      intro n R x
      change FirstOrder.Language.Structure.RelMap R (fun i => f (x i)) ↔
        (fun i => (Quotient.out (x i)).1) ∈ (P.relAut R).rel α
      have hfeq : ∀ i, f (x i) = P.toFun (Quotient.out (x i)) := by
        intro i
        have hmk : Quotient.mk P.domSetoid (Quotient.out (x i)) = x i := Quotient.out_eq (x i)
        conv_lhs => rw [← hmk]
        rfl
      simp_rw [hfeq]
      exact P.rel_iff R (fun i => Quotient.out (x i)) }

/-- A presentation is injective if `R(A_≈)` is the identity relation on `L(A)`. -/
def AlphaAutomaticPresentation.IsInjective {α : Ordinal.{u}} {L : FirstOrder.Language.{0, 0}}
    [L.IsRelational] {M : Type m} [L.Structure M]
    (P : AlphaAutomaticPresentation α L M) : Prop :=
  ∀ u v : P.domAut.language α, ![u.1, v.1] ∈ P.eqAut.rel α ↔ u = v

theorem AlphaAutomaticPresentation.isInjective_iff {α : Ordinal.{u}}
    {L : FirstOrder.Language.{0, 0}} [L.IsRelational] {M : Type m} [L.Structure M]
    {P : AlphaAutomaticPresentation α L M} :
    P.IsInjective ↔ ∀ u v : P.domAut.language α, ![u.1, v.1] ∈ P.eqAut.rel α ↔ u = v := by
  rfl

theorem AlphaAutomaticPresentation.injective_toFun {α : Ordinal.{u}}
    {L : FirstOrder.Language.{0, 0}} [L.IsRelational] {M : Type m} [L.Structure M]
    {P : AlphaAutomaticPresentation α L M} (hinj : P.IsInjective) :
    Function.Injective P.toFun := by
  intro u v h
  exact (hinj u v).mp ((P.ker_iff u v).mp h)

/-- A relational first-order structure `M` is `(α)`-automatic if it admits an `(α)`-automatic
presentation. -/
def IsAlphaAutomatic (α : Ordinal.{u}) (L : FirstOrder.Language.{0, 0})
    [L.IsRelational] (M : Type m) [L.Structure M] : Prop :=
  Nonempty (AlphaAutomaticPresentation α L M)

theorem isAlphaAutomatic_iff {α : Ordinal.{u}} {L : FirstOrder.Language.{0, 0}}
    [L.IsRelational] {M : Type m} [L.Structure M] :
    IsAlphaAutomatic α L M ↔ Nonempty (AlphaAutomaticPresentation α L M) := by
  rfl

/-- Relation symbols for the relational signature `{+, ·, 0, 1}` of a ring/integral domain
(ternary graphs of `+` and `·`, unary predicates for `0` and `1`). -/
inductive RingRel : ℕ → Type
  | add : RingRel 3
  | mul : RingRel 3
  | zero : RingRel 1
  | one : RingRel 1

/-- The finite relational language `{+, ·, 0, 1}` for rings and integral domains. -/
@[expose] def ringRelLanguage : FirstOrder.Language.{0, 0} :=
  ⟨fun _ => Empty, RingRel⟩

instance : ringRelLanguage.IsRelational :=
  fun _ => inferInstanceAs (IsEmpty Empty)

/-- The canonical `ringRelLanguage`-structure on any ring `(D, +, ·, 0, 1)`. -/
@[instance_reducible]
def ringRelStructure (D : Type m) [Ring D] : ringRelLanguage.Structure D where
  funMap f := Empty.elim f
  RelMap
    | .add, v => v 0 + v 1 = v 2
    | .mul, v => v 0 * v 1 = v 2
    | .zero, v => v 0 = 0
    | .one, v => v 0 = 1

theorem ringRelStructure_relMap_add {D : Type m} [Ring D] (v : Fin 3 → D) :
    (ringRelStructure D).RelMap RingRel.add v ↔ v 0 + v 1 = v 2 := by rfl

theorem ringRelStructure_relMap_mul {D : Type m} [Ring D] (v : Fin 3 → D) :
    (ringRelStructure D).RelMap RingRel.mul v ↔ v 0 * v 1 = v 2 := by rfl

theorem ringRelStructure_relMap_zero {D : Type m} [Ring D] (v : Fin 1 → D) :
    (ringRelStructure D).RelMap RingRel.zero v ↔ v 0 = 0 := by rfl

theorem ringRelStructure_relMap_one {D : Type m} [Ring D] (v : Fin 1 → D) :
    (ringRelStructure D).RelMap RingRel.one v ↔ v 0 = 1 := by rfl

/-- Predicate stating that a ring `(D, +, ·, 0, 1)` is `(α)`-automatic. -/
def IsAlphaAutomaticRing (α : Ordinal.{u}) (D : Type m) [Ring D] : Prop :=
  let _ := ringRelStructure D
  IsAlphaAutomatic α ringRelLanguage D

theorem isAlphaAutomaticRing_iff {α : Ordinal.{u}} {D : Type m} [Ring D] :
    IsAlphaAutomaticRing α D ↔
      let _ := ringRelStructure D
      Nonempty (AlphaAutomaticPresentation α ringRelLanguage D) := by
  rfl

/-- Predicate stating that a simple graph `(V, E)` is `(α)`-automatic. -/
def IsAlphaAutomaticGraph (α : Ordinal.{u}) {V : Type m} (G : SimpleGraph V) : Prop :=
  let _ := G.structure
  IsAlphaAutomatic α FirstOrder.Language.graph V

theorem isAlphaAutomaticGraph_iff {α : Ordinal.{u}} {V : Type m} {G : SimpleGraph V} :
    IsAlphaAutomaticGraph α G ↔
      let _ := G.structure
      Nonempty (AlphaAutomaticPresentation α FirstOrder.Language.graph V) := by
  rfl

/-! ### Section 2.4: Definitions Concerning Growth Rates -/

/-- A specification of a `(1 + p)`-ary relation on a domain `A`. -/
structure RelSpec (A : Type m) where
  /-- Number of parameter arguments `p`. -/
  paramArity : ℕ
  /-- The `(1 + p)`-ary relation `R(a, e₁, ..., e_p)`. -/
  rel : A → (Fin paramArity → A) → Prop

/-- Two elements `a, a' ∈ A` are indistinguishable (`a \sim^\Phi_E a'`) with respect to a family
`Φ` of `(1 + p)`-ary relations and parameter set `E ⊆ A`. -/
def Indistinguishable {A : Type m} {ι : Type*} (Φ : ι → RelSpec A) (E : Set A)
    (a a' : A) : Prop :=
  ∀ (i : ι) (e : Fin (Φ i).paramArity → A), (∀ j, e j ∈ E) →
    ((Φ i).rel a e ↔ (Φ i).rel a' e)

theorem indistinguishable_refl {A : Type m} {ι : Type*} (Φ : ι → RelSpec A) (E : Set A) (a : A) :
    Indistinguishable Φ E a a :=
  fun _ _ _ => Iff.rfl

theorem indistinguishable_symm {A : Type m} {ι : Type*} {Φ : ι → RelSpec A} {E : Set A}
    {a b : A} (h : Indistinguishable Φ E a b) : Indistinguishable Φ E b a :=
  fun i e he => (h i e he).symm

theorem indistinguishable_trans {A : Type m} {ι : Type*} {Φ : ι → RelSpec A} {E : Set A}
    {a b c : A} (h1 : Indistinguishable Φ E a b) (h2 : Indistinguishable Φ E b c) :
    Indistinguishable Φ E a c :=
  fun i e he => (h1 i e he).trans (h2 i e he)

/-- The equivalence relation `\sim^\Phi_E` on `A`. -/
def indistinguishableSetoid {A : Type m} {ι : Type*} (Φ : ι → RelSpec A) (E : Set A) :
    Setoid A where
  r := Indistinguishable Φ E
  iseqv := ⟨indistinguishable_refl Φ E, indistinguishable_symm, indistinguishable_trans⟩

/-- A subset `S ⊆ A` is `E`-`Φ`-free if distinct elements of `S` are distinguishable. -/
def IsFree {A : Type m} {ι : Type*} (Φ : ι → RelSpec A) (E S : Set A) : Prop :=
  ∀ a ∈ S, ∀ a' ∈ S, a ≠ a' → ¬ Indistinguishable Φ E a a'

/-- A subset `G ⊆ A` is maximal `E`-`Φ`-free if it is `E`-`Φ`-free and admits no strict
`E`-`Φ`-free superset. -/
def IsMaximalFree {A : Type m} {ι : Type*} (Φ : ι → RelSpec A) (E G : Set A) : Prop :=
  IsFree Φ E G ∧ ∀ G', G ⊆ G' → IsFree Φ E G' → G' = G

theorem isMaximalFree_iff {A : Type m} {ι : Type*} {Φ : ι → RelSpec A} {E G : Set A} :
    IsMaximalFree Φ E G ↔
      IsFree Φ E G ∧ ∀ a : A, ∃ g ∈ G, Indistinguishable Φ E a g := by
  constructor
  · rintro ⟨hfree, hmax⟩
    refine ⟨hfree, fun a => ?_⟩
    by_contra hnone
    push Not at hnone
    have haG : a ∉ G := fun ha => hnone a ha (indistinguishable_refl Φ E a)
    have hfree' : IsFree Φ E (insert a G) := by
      intro x hx y hy hxy
      rcases mem_insert_iff.mp hx with rfl | hxG <;>
        rcases mem_insert_iff.mp hy with rfl | hyG
      · exact absurd rfl hxy
      · exact hnone y hyG
      · intro h; exact hnone x hxG (indistinguishable_symm h)
      · exact hfree x hxG y hyG hxy
    have heq := hmax (insert a G) (subset_insert a G) hfree'
    exact haG (heq ▸ mem_insert a G)
  · rintro ⟨hfree, hcov⟩
    refine ⟨hfree, fun G' hGG' hfree' => subset_antisymm ?_ hGG'⟩
    intro a haG'
    obtain ⟨g, hgG, hsim⟩ := hcov a
    by_contra haG
    have hne : a ≠ g := fun h => haG (h ▸ hgG)
    exact hfree' a haG' g (hGG' hgG) hne hsim

/-- The maximal cardinality `|S ↾ F|` of a member of `Fam` contained in `S`, valued in `ℕ∞`. -/
noncomputable def restrictCard {A : Type m} (Fam : Set (Set A)) (S : Set A) : ℕ∞ :=
  ⨆ (F : Set A) (_ : F ∈ Fam) (_ : F ⊆ S), F.encard

/-- The growth rate `\nu^\Phi_\Fam{F}(E)` at a parameter set `E`. -/
noncomputable def growthRateOn {A : Type m} {ι : Type*} (Φ : ι → RelSpec A)
    (Fam : Set (Set A)) (E : Set A) : ℕ∞ :=
  ⨅ (G : Set A) (_ : IsMaximalFree Φ E G), restrictCard Fam G

/-- The minimal growth rate `\nu^\Phi_\Fam{F}(n) ∈ ℕ ∪ {∞}` at size `n`. -/
noncomputable def growthRate {A : Type m} {ι : Type*} (Φ : ι → RelSpec A)
    (Fam : Set (Set A)) (n : ℕ) : ℕ∞ :=
  ⨅ (E : Set A) (_ : E ∈ Fam) (_ : E.encard = n), growthRateOn Φ Fam E

/-- An automaton-recognized family of `(1 + p_i)`-ary relations on `Γ^{(α)}` (all sharing a
common state space `Q`). -/
structure AutomatonRelFamily (Q : Type w) (Γ : Type v) [Inhabited Γ] (ι : Type*) where
  /-- Parameter arity `p_i` of the `i`-th automaton (which is `(p_i + 1)`-dimensional). -/
  paramArity : ι → ℕ
  /-- The `(p_i + 1)`-dimensional automaton `A_i`. -/
  aut : ∀ i : ι, OrdinalAutomaton Q (Fin (paramArity i + 1) → Γ)

/-- Convert an `AutomatonRelFamily` into a `RelSpec` family on `FinOrdinalWord α Γ`. -/
@[expose] def AutomatonRelFamily.toRelSpecs {Q : Type w} {Γ : Type v} [Inhabited Γ] {ι : Type*}
    (Φ : AutomatonRelFamily Q Γ ι) (α : Ordinal.{u}) :
    ι → RelSpec (FinOrdinalWord α Γ) :=
  fun i =>
    { paramArity := Φ.paramArity i
      rel := fun a e =>
        Fin.cons a e ∈ (Φ.aut i).rel α }

theorem Indistinguishable_iff {A : Type m} {ι : Type*} {Φ : ι → RelSpec A} {E : Set A}
    {a a' : A} :
    Indistinguishable Φ E a a' ↔
      ∀ (i : ι) (e : Fin (Φ i).paramArity → A), (∀ j, e j ∈ E) →
        ((Φ i).rel a e ↔ (Φ i).rel a' e) := by
  rfl

theorem isFree_iff {A : Type m} {ι : Type*} {Φ : ι → RelSpec A} {E S : Set A} :
    IsFree Φ E S ↔ ∀ a ∈ S, ∀ a' ∈ S, a ≠ a' → ¬ Indistinguishable Φ E a a' := by
  rfl

theorem restrictCard_eq {A : Type m} (Fam : Set (Set A)) (S : Set A) :
    restrictCard Fam S = ⨆ (F : Set A) (_ : F ∈ Fam) (_ : F ⊆ S), F.encard := by rfl

theorem growthRateOn_eq {A : Type m} {ι : Type*} (Φ : ι → RelSpec A)
    (Fam : Set (Set A)) (E : Set A) :
    growthRateOn Φ Fam E = ⨅ (G : Set A) (_ : IsMaximalFree Φ E G), restrictCard Fam G := by rfl

theorem growthRate_eq {A : Type m} {ι : Type*} (Φ : ι → RelSpec A)
    (Fam : Set (Set A)) (n : ℕ) :
    growthRate Φ Fam n = ⨅ (E : Set A) (_ : E ∈ Fam) (_ : E.encard = n), growthRateOn Φ Fam E := by
  rfl

theorem AutomatonRelFamily.toRelSpecs_paramArity {Q : Type w} {Γ : Type v} [Inhabited Γ]
    {ι : Type*} (Φ : AutomatonRelFamily Q Γ ι) (α : Ordinal.{u}) (i : ι) :
    (Φ.toRelSpecs α i).paramArity = Φ.paramArity i := by rfl

theorem AutomatonRelFamily.toRelSpecs_rel {Q : Type w} {Γ : Type v} [Inhabited Γ]
    {ι : Type*} (Φ : AutomatonRelFamily Q Γ ι) (α : Ordinal.{u}) (i : ι)
    (a : FinOrdinalWord α Γ) (e : Fin (Φ.paramArity i) → FinOrdinalWord α Γ) :
    (Φ.toRelSpecs α i).rel a e ↔ Fin.cons a e ∈ (Φ.aut i).rel α := by rfl

theorem Indistinguishable_toRelSpecs_iff {α : Ordinal.{u}} {Q : Type w} {Γ : Type v}
    {ι : Type*} [Inhabited Γ] (Φ : AutomatonRelFamily Q Γ ι)
    (E : Set (FinOrdinalWord α Γ)) (a b : FinOrdinalWord α Γ) :
    Indistinguishable (Φ.toRelSpecs α) E a b ↔
      ∀ (i : ι) (e : Fin (Φ.paramArity i) → FinOrdinalWord α Γ), (∀ j, e j ∈ E) →
        (Fin.cons a e ∈ (Φ.aut i).rel α ↔ Fin.cons b e ∈ (Φ.aut i).rel α) := by
  rw [Indistinguishable_iff]; rfl

end

end Papers.arxiv_1410_5197
