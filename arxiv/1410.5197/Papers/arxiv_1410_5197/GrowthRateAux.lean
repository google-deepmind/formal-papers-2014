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

public import Papers.arxiv_1410_5197.GrowthRateU
public import Papers.arxiv_1410_5197.Pumping

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.SetTheory.Ordinal.Principal

/-!
# Auxiliary Ordinal Arithmetic, Word Splicing, and Gap-Pumping Lemma

Provides reusable machinery for Proposition `prop:RelativeGrowthsOrdinalAutomatic`
(`main.tex:686-1038`):
- `growthK`: the constant `K = 2^{|Q|^2 · |ι|} + 1` (`main.tex:676`).
- Ordinal truncation and cofinality helpers (`ordTrunc_succ`, `ordTrunc_mono`,
  `sub_of_lt_mult_omegaPow`, `cof_sub_of_lt`, `blank_run_equiv_same_cof_mult`,
  `omega1_add_eq_of_lt`).
- `pumping_in_empty_supp_gap`: the Helper Lemma (`main.tex:694-743`, `eq:suppEMpty`) cutting out
  an `ω^n`-multiple inside an `E`-blank interval `[γ, γ + ω^{n+1})`.
- `spliceGapWord`, `spliceGapWord_supp`, `spliceGapWord_indistinguishable`: 5-piece splicing
  `v ↾ [0, a) + ◇^gap + v ↾ [b, c) + ◇^η + v ↾ [d, α)` shared by both countable and uncountable
  cofinality branches.
-/

namespace Papers.arxiv_1410_5197

open Ordinal Set

universe u v w

public section

/-! ### Growth Constant `K` -/

/-- The growth-rate constant `K = |2^{Q × Q}|^|ι| + 1` (`main.tex:676`). -/
def growthK (Q : Type w) (ι : Type*) [Fintype Q] [Fintype ι] : ℕ :=
  (2 ^ (Fintype.card Q * Fintype.card Q)) ^ (Fintype.card ι) + 1

theorem growthK_eq (Q : Type w) (ι : Type*) [Fintype Q] [Fintype ι] :
    growthK Q ι = (2 ^ (Fintype.card Q * Fintype.card Q)) ^ (Fintype.card ι) + 1 := by rfl

theorem two_le_growthK (Q : Type w) (ι : Type*) [Fintype Q] [Fintype ι] :
    2 ≤ growthK Q ι := by
  unfold growthK
  have h1 : 1 ≤ (2 ^ (Fintype.card Q * Fintype.card Q)) ^ (Fintype.card ι) :=
    Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by omega))
  omega

theorem card_le_growthK_of_nonempty (Q : Type w) (ι : Type*) [Fintype Q] [Fintype ι]
    [Nonempty ι] : Fintype.card Q ≤ growthK Q ι := by
  unfold growthK
  have hι : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hq : Fintype.card Q ≤ Fintype.card Q * Fintype.card Q :=
    Nat.le_mul_self (Fintype.card Q)
  have hlt : Fintype.card Q < 2 ^ Fintype.card Q := Nat.lt_two_pow_self
  have hpow1 : 2 ^ Fintype.card Q ≤ 2 ^ (Fintype.card Q * Fintype.card Q) :=
    Nat.pow_le_pow_right (by omega) hq
  have hpow2 : 2 ^ (Fintype.card Q * Fintype.card Q) ≤
      (2 ^ (Fintype.card Q * Fintype.card Q)) ^ Fintype.card ι :=
    Nat.le_self_pow (Nat.pos_iff_ne_zero.mp hι) _
  omega

/-! ### Ordinal Truncation, Subtraction, and Cofinality Helpers -/

theorem ordTrunc_succ (β : Ordinal.{u}) (m : ℕ) : ordTrunc (β + 1) m = ordTrunc β m := by
  have hω_pos : 0 < Ordinal.omega0 ^ ((m + 1 : ℕ) : Ordinal.{u}) :=
    Ordinal.opow_pos _ Ordinal.omega0_pos
  have hω_lim : Order.IsSuccLimit (Ordinal.omega0 ^ ((m + 1 : ℕ) : Ordinal.{u})) := by
    have h1 : Ordinal.omega0 ^ ((m + 1 : ℕ) : Ordinal.{u}) =
        Ordinal.omega0 ^ (m : Ordinal.{u}) * Ordinal.omega0 := by
      rw [Nat.cast_add, Nat.cast_one, Ordinal.opow_add, Ordinal.opow_one]
    rw [h1]
    exact Ordinal.isSuccLimit_mul_right (Ordinal.opow_pos _ Ordinal.omega0_pos)
      Ordinal.isSuccLimit_omega0
  have hr_lt : β % Ordinal.omega0 ^ ((m + 1 : ℕ) : Ordinal.{u}) + 1 <
      Ordinal.omega0 ^ ((m + 1 : ℕ) : Ordinal.{u}) := by
    rw [← Order.succ_eq_add_one]
    exact hω_lim.succ_lt (Ordinal.mod_lt β hω_pos.ne')
  obtain ⟨q, hq⟩ := ordTrunc_dvd β m
  have hdiv : β + 1 = Ordinal.omega0 ^ ((m + 1 : ℕ) : Ordinal.{u}) * q +
      (β % Ordinal.omega0 ^ ((m + 1 : ℕ) : Ordinal.{u}) + 1) := by
    rw [← add_assoc, ← hq, ordTrunc_add_mod]
  rw [hdiv, ordTrunc_add_lt hr_lt, ← hq]

theorem ordTrunc_lt_of_lt_of_dvd {β γ : Ordinal.{u}} {m : ℕ}
    (hβγ : β < γ) (hdvd : Ordinal.omega0 ^ ((m + 1 : ℕ) : Ordinal.{u}) ∣ γ) :
    ordTrunc β m + Ordinal.omega0 ^ ((m + 1 : ℕ) : Ordinal.{u}) ≤ γ := by
  obtain ⟨qγ, rfl⟩ := hdvd
  obtain ⟨qβ, hqβ⟩ := ordTrunc_dvd β m
  have hω_pos : 0 < Ordinal.omega0 ^ ((m + 1 : ℕ) : Ordinal.{u}) :=
    Ordinal.opow_pos _ Ordinal.omega0_pos
  have hqlt : qβ < qγ := by
    by_contra hge
    have hle : Ordinal.omega0 ^ ((m + 1 : ℕ) : Ordinal.{u}) * qγ ≤
        Ordinal.omega0 ^ ((m + 1 : ℕ) : Ordinal.{u}) * qβ :=
      mul_le_mul_right (not_lt.mp hge) _
    exact not_lt_of_ge (hle.trans (hqβ ▸ ordTrunc_le β m)) hβγ
  have hsucc_le : qβ + 1 ≤ qγ := Order.succ_eq_add_one qβ ▸ Order.succ_le_of_lt hqlt
  rw [hqβ, ← mul_add_one]
  exact mul_le_mul_right hsucc_le _

theorem sub_of_lt_mult_omegaPow {β γ : Ordinal.{u}} {m : ℕ}
    (hβγ : β < γ) (hdvd : Ordinal.omega0 ^ ((m + 1 : ℕ) : Ordinal.{u}) ∣ γ) :
    ∃ η : Ordinal.{u}, 1 ≤ η ∧ γ - β = Ordinal.omega0 ^ ((m + 1 : ℕ) : Ordinal.{u}) * η := by
  obtain ⟨qγ, rfl⟩ := hdvd
  set ωm := Ordinal.omega0 ^ ((m + 1 : ℕ) : Ordinal.{u})
  have hω_pos : 0 < ωm := Ordinal.opow_pos _ Ordinal.omega0_pos
  have hdiv_lt : β / ωm < qγ := (Ordinal.lt_mul_iff_div_lt hω_pos.ne').mp hβγ
  have hsucc_le : β / ωm + 1 ≤ qγ :=
    Order.succ_eq_add_one (β / ωm) ▸ Order.succ_le_of_lt hdiv_lt
  set q₁ := qγ - (β / ωm + 1)
  have hqγ : β / ωm + 1 + q₁ = qγ := Ordinal.add_sub_cancel_of_le hsucc_le
  have hmod_lt : β % ωm < ωm := Ordinal.mod_lt β hω_pos.ne'
  have hadd_mod : β % ωm + ωm = ωm :=
    (Ordinal.isPrincipal_add_iff_add_left_eq_self.mp (Ordinal.isPrincipal_add_omega0_opow _)) _
      hmod_lt
  have hsum : β + ωm * (1 + q₁) = ωm * qγ := by
    calc β + ωm * (1 + q₁)
        = (ωm * (β / ωm) + β % ωm) + (ωm + ωm * q₁) := by
          rw [Ordinal.div_add_mod, mul_add, mul_one]
      _ = ωm * (β / ωm) + (β % ωm + ωm) + ωm * q₁ := by
          simp only [add_assoc]
      _ = ωm * (β / ωm) + ωm + ωm * q₁ := by rw [hadd_mod]
      _ = ωm * (β / ωm + 1 + q₁) := by rw [mul_add, mul_add_one]
      _ = ωm * qγ := by rw [hqγ]
  refine ⟨1 + q₁, ord_le_add_right 1 q₁, ?_⟩
  exact add_left_cancel (by rw [Ordinal.add_sub_cancel_of_le hβγ.le, hsum])

theorem cof_sub_of_lt {β γ : Ordinal.{u}} (hβγ : β < γ) : (γ - β).cof = γ.cof := by
  have hpos : (0 : Ordinal.{u}) < γ - β := ord_sub_pos hβγ
  have h := Ordinal.cof_add β hpos.ne'
  rw [Ordinal.add_sub_cancel_of_le hβγ.le] at h
  exact h.symm

theorem hasCountableCofinality_of_omegaPow_mul {m : ℕ} {η : Ordinal.{u}}
    (h : HasCountableCofinality (Ordinal.omega0 ^ ((m + 1 : ℕ) : Ordinal.{u}) * η)) :
    HasCountableCofinality η := by
  by_cases hlim : Order.IsSuccLimit η
  · have hpos : (0 : Ordinal.{u}) < Ordinal.omega0 ^ ((m + 1 : ℕ) : Ordinal.{u}) :=
      Ordinal.opow_pos _ Ordinal.omega0_pos
    rw [hasCountableCofinality_iff] at h ⊢
    rwa [Ordinal.cof_mul hpos.ne' hlim.isSuccPrelimit] at h
  · by_cases h0 : η = 0
    · rw [h0]; exact hasCountableCofinality_zero
    · have hnot_pre : ¬ Order.IsSuccPrelimit η := fun hpre =>
        hlim ⟨fun hmin => h0 (le_antisymm (hmin zero_le) zero_le), hpre⟩
      rw [Order.not_isSuccPrelimit_iff] at hnot_pre
      rcases hnot_pre with ⟨η', hη'⟩
      have hηeq : η = η' + 1 := by rw [← Order.succ_eq_add_one, hη'.succ_eq]
      rw [hηeq]
      exact hasCountableCofinality_succ η'

/-- Two tail gaps `[a, c)` and `[b, c)` below a multiple `c` of `ω^{m+1}` have identical
constant-letter transition matrices in every `≤ m`-state automaton. -/
theorem blank_run_equiv_same_cof_mult {Q : Type w} {Γ : Type v} [Fintype Q]
    (A : OrdinalAutomaton Q Γ) {m : ℕ} (hm : Fintype.card Q ≤ m)
    {a b c : Ordinal.{u}} (hac : a < c) (hbc : b < c)
    (hc : Ordinal.omega0 ^ ((m + 1 : ℕ) : Ordinal.{u}) ∣ c)
    (q p : Q) (σ : Γ) :
    A.HasRun q (constWord (c - a) σ) p ↔ A.HasRun q (constWord (c - b) σ) p := by
  by_cases hunc : HasUncountableCofinality c
  · have h1 : HasUncountableCofinality (c - a) := by
      rw [hasUncountableCofinality_iff, cof_sub_of_lt hac]
      exact hasUncountableCofinality_iff.mp hunc
    have h2 : HasUncountableCofinality (c - b) := by
      rw [hasUncountableCofinality_iff, cof_sub_of_lt hbc]
      exact hasUncountableCofinality_iff.mp hunc
    exact (pumpingLemma_uncountable A h1 q p σ).symm.trans (pumpingLemma_uncountable A h2 q p σ)
  · have hcc : HasCountableCofinality c :=
      not_not.mp (hasUncountableCofinality_iff_not_countable.mpr.mt hunc)
    obtain ⟨η₁, hη₁1, hca⟩ := sub_of_lt_mult_omegaPow hac hc
    obtain ⟨η₂, hη₂1, hcb⟩ := sub_of_lt_mult_omegaPow hbc hc
    have hcc1 : HasCountableCofinality η₁ := by
      apply hasCountableCofinality_of_omegaPow_mul (m := m)
      rw [← hca, hasCountableCofinality_iff, cof_sub_of_lt hac]
      exact hasCountableCofinality_iff.mp hcc
    have hcc2 : HasCountableCofinality η₂ := by
      apply hasCountableCofinality_of_omegaPow_mul (m := m)
      rw [← hcb, hasCountableCofinality_iff, cof_sub_of_lt hbc]
      exact hasCountableCofinality_iff.mp hcc
    have hca' : c - a = Ordinal.omega0 ^ (m : Ordinal.{u}) * (Ordinal.omega0 * η₁) := by
      rw [hca, Nat.cast_add, Nat.cast_one, Ordinal.opow_add, Ordinal.opow_one, mul_assoc]
    have hcb' : c - b = Ordinal.omega0 ^ (m : Ordinal.{u}) * (Ordinal.omega0 * η₂) := by
      rw [hcb, Nat.cast_add, Nat.cast_one, Ordinal.opow_add, Ordinal.opow_one, mul_assoc]
    have h1ge : (1 : Ordinal.{u}) ≤ Ordinal.omega0 * η₁ := by
      calc (1 : Ordinal.{u}) ≤ Ordinal.omega0 := Ordinal.one_lt_omega0.le
        _ = Ordinal.omega0 * 1 := (mul_one _).symm
        _ ≤ Ordinal.omega0 * η₁ := mul_le_mul_right hη₁1 _
    have h2ge : (1 : Ordinal.{u}) ≤ Ordinal.omega0 * η₂ := by
      calc (1 : Ordinal.{u}) ≤ Ordinal.omega0 := Ordinal.one_lt_omega0.le
        _ = Ordinal.omega0 * 1 := (mul_one _).symm
        _ ≤ Ordinal.omega0 * η₂ := mul_le_mul_right hη₂1 _
    have hcongr1 := A.hasRun_congr hca' q p (constWord (c - a) σ)
      (constWord (Ordinal.omega0 ^ (m : Ordinal.{u}) * (Ordinal.omega0 * η₁)) σ)
      (fun _ _ _ => by rw [constWord_apply, constWord_apply])
    have hcongr2 := A.hasRun_congr hcb' q p (constWord (c - b) σ)
      (constWord (Ordinal.omega0 ^ (m : Ordinal.{u}) * (Ordinal.omega0 * η₂)) σ)
      (fun _ _ _ => by rw [constWord_apply, constWord_apply])
    rw [hcongr1, hcongr2]
    exact (pumpingLemma_countable A hm h1ge
      (hasCountableCofinality_omega_mul hcc1) q p σ).symm.trans
      (pumpingLemma_countable A hm h2ge (hasCountableCofinality_omega_mul hcc2) q p σ)

theorem omega1_add_eq_of_lt {r : Ordinal.{u}} (hr : r < Ordinal.omega.{u} 1) {c : ℕ}
    (hc : 1 ≤ c) : r + Ordinal.omega.{u} 1 * c = Ordinal.omega.{u} 1 * c := by
  obtain ⟨c', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hc)
  have h1 : Ordinal.omega.{u} 1 * ((c' + 1 : ℕ) : Ordinal.{u}) =
      Ordinal.omega.{u} 1 + Ordinal.omega.{u} 1 * (c' : Ordinal.{u}) := by
    have h : ((c' + 1 : ℕ) : Ordinal.{u}) = 1 + (c' : Ordinal.{u}) := by
      rw [Nat.add_comm, Nat.cast_add, Nat.cast_one]
    rw [h, mul_add, mul_one]
  rw [h1, ← add_assoc, add_eq_of_uncountable_cof hasUncountableCofinality_omega1 hr]

/-- Every ordinal `ξ ∈ [η, η + ω₁ · (m + 1))` decomposes as `ξ = η + ω₁ · c + r` with `c ≤ m`
and `r < ω₁`. -/
theorem exists_omega1_decomp {η ξ : Ordinal.{u}} {m : ℕ}
    (h1 : η ≤ ξ) (h2 : ξ < η + Ordinal.omega.{u} 1 * ((m + 1 : ℕ) : Ordinal.{u})) :
    ∃ (c : ℕ) (r : Ordinal.{u}), c ≤ m ∧ r < Ordinal.omega.{u} 1 ∧
      ξ = η + Ordinal.omega.{u} 1 * c + r := by
  have hω1_pos : (0 : Ordinal.{u}) < Ordinal.omega.{u} 1 :=
    Ordinal.omega0_pos.trans Ordinal.omega0_lt_omega_one
  have hsub_lt : ξ - η < Ordinal.omega.{u} 1 * ((m + 1 : ℕ) : Ordinal.{u}) :=
    lt_of_add_lt_add_left (by rw [Ordinal.add_sub_cancel_of_le h1]; exact h2)
  have hdiv_lt : (ξ - η) / Ordinal.omega.{u} 1 < ((m + 1 : ℕ) : Ordinal.{u}) :=
    (Ordinal.lt_mul_iff_div_lt hω1_pos.ne').mp hsub_lt
  obtain ⟨c, hc_eq⟩ := Ordinal.lt_omega0.mp (hdiv_lt.trans (Ordinal.natCast_lt_omega0 (m + 1)))
  have hcm : c ≤ m := by
    rw [hc_eq] at hdiv_lt
    exact Nat.lt_succ_iff.mp (by exact_mod_cast hdiv_lt)
  refine ⟨c, (ξ - η) % Ordinal.omega.{u} 1, hcm, Ordinal.mod_lt _ hω1_pos.ne', ?_⟩
  rw [add_assoc, ← hc_eq, Ordinal.div_add_mod, Ordinal.add_sub_cancel_of_le h1]

/-! ### Helper Lemma: Gap Pumping (`main.tex:694-743`, `eq:suppEMpty`) -/

private theorem indistinguishable_toRelSpecs_of_hasRun_iff {α : Ordinal.{u}} {Q : Type w}
    {Γ : Type v} {ι : Type*} [Inhabited Γ] (Φ : AutomatonRelFamily Q Γ ι)
    (E : Set (FinOrdinalWord α Γ)) (v w : FinOrdinalWord α Γ)
    (h : ∀ (i : ι) (e : Fin (Φ.paramArity i) → FinOrdinalWord α Γ), (∀ j, e j ∈ E) →
      ∀ q₀ qf : Q,
        (Φ.aut i).HasRun q₀ (FinOrdinalWord.convolve (Fin.cons v e)).toFun qf ↔
        (Φ.aut i).HasRun q₀ (FinOrdinalWord.convolve (Fin.cons w e)).toFun qf) :
    Indistinguishable (Φ.toRelSpecs α) E v w := by
  rw [Indistinguishable_toRelSpecs_iff]
  intro i e he
  rw [(Φ.aut i).mem_rel_iff, (Φ.aut i).mem_rel_iff,
    (Φ.aut i).mem_language_iff, (Φ.aut i).mem_language_iff]
  exact exists_congr fun q₀ => and_congr_right fun _ =>
    exists_congr fun qf => and_congr_right fun _ => h i e he q₀ qf

/-- **Helper Lemma (`main.tex:694-743`, `eq:suppEMpty`)**: given a finite family `Φ` of
`(α)`-automata on state space `Q` with `K = growthK Q ι`, a parameter set `E`, a word `v`, and an
interval `[γ, γ + ω^{n+1}) ⊆ [0, α)` disjoint from `supp(E)`, there exist `n₁ < n₂ < K` such that
excising `[γ + ω^n · n₁, γ + ω^n · n₂)` from `v` yields an `(α)`-word `w` with `v ~_E^Φ w` and
exact pointwise agreement on `[0, γ + ω^n · n₁)` and shifted `[γ + ω^n · n₂, α)`. -/
theorem pumping_in_empty_supp_gap {α : Ordinal.{u}} {Q : Type w} {Γ : Type v} {ι : Type*}
    [Fintype Q] [Fintype ι] [Inhabited Γ]
    (Φ : AutomatonRelFamily Q Γ ι) (E : Set (FinOrdinalWord α Γ))
    (v : FinOrdinalWord α Γ) (n : ℕ) {γ : Ordinal.{u}}
    (hγα : γ + Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal.{u}) ≤ α)
    (hE_empty : ∀ e ∈ E, ∀ ξ ∈ e.supp,
      ¬ (γ ≤ ξ ∧ ξ < γ + Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal.{u}))) :
    ∃ (n₁ n₂ : ℕ) (w : FinOrdinalWord α Γ),
      n₁ < n₂ ∧ n₂ < growthK Q ι ∧
      Indistinguishable (Φ.toRelSpecs α) E v w ∧
      (∀ (ξ : Ordinal.{u}) (hξ : ξ < γ + Ordinal.omega0 ^ (n : Ordinal.{u}) * n₁),
        w.toFun ⟨ξ, mem_Iio.mpr (hξ.trans_le
          ((add_le_add_right
            (by
              have hlt : Ordinal.omega0 ^ (n : Ordinal.{u}) * (n₁ : Ordinal.{u}) <
                  Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal.{u}) := by
                rw [Nat.cast_add, Nat.cast_one, Ordinal.opow_add, Ordinal.opow_one]
                exact mul_lt_mul_of_pos_left (Ordinal.natCast_lt_omega0 n₁)
                  (Ordinal.opow_pos _ Ordinal.omega0_pos)
              exact hlt.le) γ).trans hγα))⟩ =
          v.toFun ⟨ξ, mem_Iio.mpr (hξ.trans_le
            ((add_le_add_right
              (by
                have hlt : Ordinal.omega0 ^ (n : Ordinal.{u}) * (n₁ : Ordinal.{u}) <
                    Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal.{u}) := by
                  rw [Nat.cast_add, Nat.cast_one, Ordinal.opow_add, Ordinal.opow_one]
                  exact mul_lt_mul_of_pos_left (Ordinal.natCast_lt_omega0 n₁)
                    (Ordinal.opow_pos _ Ordinal.omega0_pos)
                exact hlt.le) γ).trans hγα))⟩) ∧
      (∀ (τ : Ordinal.{u}) (hτ : γ + Ordinal.omega0 ^ (n : Ordinal.{u}) * n₂ + τ < α),
        ∃ hlt : γ + Ordinal.omega0 ^ (n : Ordinal.{u}) * n₁ + τ < α,
          w.toFun ⟨γ + Ordinal.omega0 ^ (n : Ordinal.{u}) * n₁ + τ, mem_Iio.mpr hlt⟩ =
            v.toFun ⟨γ + Ordinal.omega0 ^ (n : Ordinal.{u}) * n₂ + τ, mem_Iio.mpr hτ⟩) := by
  classical
  set K := growthK Q ι
  set ωn := Ordinal.omega0 ^ (n : Ordinal.{u})
  set ωn1 := Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal.{u})
  have hlt_pow : ∀ k : ℕ, ωn * (k : Ordinal.{u}) < ωn1 := by
    intro k
    have h1 : ωn1 = ωn * Ordinal.omega0 := by
      dsimp only [ωn1, ωn]
      rw [Nat.cast_add, Nat.cast_one, Ordinal.opow_add, Ordinal.opow_one]
    rw [h1]
    exact mul_lt_mul_of_pos_left (Ordinal.natCast_lt_omega0 k)
      (Ordinal.opow_pos _ Ordinal.omega0_pos)
  have hle_α : ∀ k : ℕ, γ + ωn * (k : Ordinal.{u}) ≤ α := fun k =>
    (add_le_add_right (hlt_pow k).le γ).trans hγα
  have hadd_absorb : ∀ k : ℕ, ωn * (k : Ordinal.{u}) + ωn1 = ωn1 := fun k =>
    (Ordinal.isPrincipal_add_iff_add_left_eq_self.mp (Ordinal.isPrincipal_add_omega0_opow _)) _
      (hlt_pow k)
  have hlen_eq : ∀ k₁ k₂ : ℕ,
      (γ + ωn * (k₁ : Ordinal.{u})) + (α - (γ + ωn * (k₂ : Ordinal.{u}))) = α := by
    intro k₁ k₂
    set τ := α - (γ + ωn1)
    have hα_split : γ + ωn1 + τ = α := Ordinal.add_sub_cancel_of_le hγα
    have hsub_k2 : α - (γ + ωn * (k₂ : Ordinal.{u})) = ωn1 + τ := by
      apply add_left_cancel (a := γ + ωn * (k₂ : Ordinal.{u}))
      rw [Ordinal.add_sub_cancel_of_le (hle_α k₂), ← add_assoc, add_assoc γ, hadd_absorb k₂,
        hα_split]
    rw [hsub_k2, ← add_assoc, add_assoc γ, hadd_absorb k₁, hα_split]
  -- Define the transition-matrix signature `f : Fin K → (ι → Q × Q → Prop)`.
  let segWord (i : ι) (k : ℕ) :
      Iio (γ + ωn * (k : Ordinal.{u}) - γ) → (Fin (Φ.paramArity i + 1) → Γ) :=
    fun ξ => Fin.cons (sliceWord v.toFun γ (γ + ωn * (k : Ordinal.{u}))
      (ord_le_add_right _ _) (hle_α k) ξ) default
  let sig : Fin K → (ι → Q × Q → Bool) := fun k i p =>
    decide ((Φ.aut i).HasRun p.1 (segWord i k.1) p.2)
  have hcard_lt : Fintype.card (ι → Q × Q → Bool) < Fintype.card (Fin K) := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, K, growthK]
    exact Nat.lt_succ_self _
  obtain ⟨k₁, k₂, hne, hsig⟩ := Fintype.exists_ne_map_eq_of_card_lt sig hcard_lt
  -- Order `(k₁, k₂)` so `n₁ < n₂ < K`.
  have hex : ∃ n₁ n₂ : ℕ, n₁ < n₂ ∧ n₂ < K ∧
      ∀ (i : ι) (p : Q × Q),
        (Φ.aut i).HasRun p.1 (segWord i n₁) p.2 ↔ (Φ.aut i).HasRun p.1 (segWord i n₂) p.2 := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · refine ⟨k₁.1, k₂.1, hlt, k₂.2, fun i p => ?_⟩
      have h := congrFun (congrFun hsig i) p
      simpa [sig] using h
    · refine ⟨k₂.1, k₁.1, hgt, k₁.2, fun i p => ?_⟩
      have h := congrFun (congrFun hsig.symm i) p
      simpa [sig] using h
  obtain ⟨n₁, n₂, hn12, hn2K, hrun_eq⟩ := hex
  set a₁ := γ + ωn * (n₁ : Ordinal.{u})
  set a₂ := γ + ωn * (n₂ : Ordinal.{u})
  have ha12 : a₁ ≤ a₂ :=
    add_le_add_right (mul_le_mul_right (by exact_mod_cast hn12.le) ωn) γ
  have hlen : a₁ + (α - a₂) = α := hlen_eq n₁ n₂
  -- Define `w : FinOrdinalWord α Γ` by `v ↾ [0, a₁) + v ↾ [a₂, α)`.
  let rawW : Iio α → Γ := fun β =>
    if h : β.1 < a₁ then v.toFun ⟨β.1, mem_Iio.mpr (h.trans_le (hle_α n₁))⟩
    else
      have hge : a₁ ≤ β.1 := not_lt.mp h
      have hsub : β.1 - a₁ < α - a₂ :=
        lt_of_add_lt_add_left (by rw [Ordinal.add_sub_cancel_of_le hge, hlen]; exact β.2)
      v.toFun ⟨a₂ + (β.1 - a₁), mem_Iio.mpr
        (by
          have h1 := add_lt_add_right hsub a₂
          rwa [Ordinal.add_sub_cancel_of_le (hle_α n₂)] at h1)⟩
  have hfinW : {β : Iio α | rawW β ≠ default}.Finite := by
    let g₁ : Iio α → Iio α := id
    let g₂ : Iio α → Iio α := fun t =>
      if h : a₂ ≤ t.1 then
        ⟨a₁ + (t.1 - a₂), mem_Iio.mpr (by
          have hsub : t.1 - a₂ < α - a₂ :=
            lt_of_add_lt_add_left (by rw [Ordinal.add_sub_cancel_of_le h,
              Ordinal.add_sub_cancel_of_le (hle_α n₂)]; exact t.2)
          have h1 := add_lt_add_right hsub a₁
          rwa [hlen] at h1)⟩
      else t
    have hsub : {β : Iio α | rawW β ≠ default} ⊆
        (g₁ '' {β : Iio α | v.toFun β ≠ default}) ∪
        (g₂ '' {β : Iio α | v.toFun β ≠ default}) := by
      intro β hβ
      simp only [mem_ofPred_eq, rawW] at hβ
      by_cases hlt : β.1 < a₁
      · left; exact ⟨β, by simpa [hlt] using hβ, rfl⟩
      · right
        have hge : a₁ ≤ β.1 := not_lt.mp hlt
        have hsub' : β.1 - a₁ < α - a₂ :=
          lt_of_add_lt_add_left (by rw [Ordinal.add_sub_cancel_of_le hge, hlen]; exact β.2)
        have ht_lt : a₂ + (β.1 - a₁) < α := by
          have h1 := add_lt_add_right hsub' a₂
          rwa [Ordinal.add_sub_cancel_of_le (hle_α n₂)] at h1
        refine ⟨⟨a₂ + (β.1 - a₁), mem_Iio.mpr ht_lt⟩, by simpa [hlt] using hβ, ?_⟩
        dsimp only [g₂]
        have hge2 : a₂ ≤ a₂ + (β.1 - a₁) := ord_le_add_right _ _
        simp only [hge2, ↓reduceDIte]
        apply Subtype.ext; dsimp only
        rw [Ordinal.add_sub_cancel, Ordinal.add_sub_cancel_of_le hge]
    exact ((v.finite_support.image g₁).union (v.finite_support.image g₂)).subset hsub
  let w : FinOrdinalWord α Γ := ⟨rawW, hfinW⟩
  -- Prove `w` matches `v` on `[0, a₁)` and shifted `[a₂, α)`.
  have hw_left : ∀ (ξ : Ordinal.{u}) (hξ : ξ < a₁),
      w.toFun ⟨ξ, mem_Iio.mpr (hξ.trans_le (hle_α n₁))⟩ =
        v.toFun ⟨ξ, mem_Iio.mpr (hξ.trans_le (hle_α n₁))⟩ := by
    intro ξ hξ; simp [w, rawW, hξ]
  have hw_right : ∀ (τ : Ordinal.{u}) (hτ : a₂ + τ < α),
      ∃ hlt : a₁ + τ < α,
        w.toFun ⟨a₁ + τ, mem_Iio.mpr hlt⟩ = v.toFun ⟨a₂ + τ, mem_Iio.mpr hτ⟩ := by
    intro τ hτ
    have hτsub : τ < α - a₂ :=
      lt_of_add_lt_add_left (by rw [Ordinal.add_sub_cancel_of_le (hle_α n₂)]; exact hτ)
    have hlt : a₁ + τ < α := by
      have h1 := add_lt_add_right hτsub a₁
      rwa [hlen] at h1
    refine ⟨hlt, ?_⟩
    have hnot : ¬ (a₁ + τ < a₁) := not_lt.mpr (ord_le_add_right _ _)
    simp only [w, rawW, hnot, ↓reduceDIte]
    congr 1; apply Subtype.ext; dsimp only; rw [Ordinal.add_sub_cancel]
  -- Prove `v ~_E^Φ w` using the 3-interval split `[0, γ) + [γ, a_k) + [a_k, α)`.
  have hind : Indistinguishable (Φ.toRelSpecs α) E v w := by
    refine indistinguishable_toRelSpecs_of_hasRun_iff Φ E v w fun i e he q₀ qf => ?_
    have hγ_le_a1 : γ ≤ a₁ := ord_le_add_right _ _
    have hγ_le_a2 : γ ≤ a₂ := ord_le_add_right _ _
    have hγ_le_α : γ ≤ α := hγ_le_a1.trans (hle_α n₁)
    -- Helper: `e j` is `default` on `[γ, γ + ω^{n+1})`.
    have he_blank : ∀ (j : Fin (Φ.paramArity i)) (ξ : Ordinal.{u}) (hξ : ξ < α),
        γ ≤ ξ → ξ < γ + ωn1 → (e j).toFun ⟨ξ, mem_Iio.mpr hξ⟩ = default := by
      intro j ξ hξ h1 h2
      exact (e j).apply_eq_default_of_not_mem_supp fun hm => hE_empty (e j) (he j) ξ hm ⟨h1, h2⟩
    -- Helper: `(e j)` at `a₁ + τ` equals `(e j)` at `a₂ + τ` for all `τ < α - a₂`.
    have he_shift : ∀ (j : Fin (Φ.paramArity i)) (τ : Ordinal.{u}) (hτ1 : a₁ + τ < α)
        (hτ2 : a₂ + τ < α),
        (e j).toFun ⟨a₁ + τ, mem_Iio.mpr hτ1⟩ = (e j).toFun ⟨a₂ + τ, mem_Iio.mpr hτ2⟩ := by
      intro j τ hτ1 hτ2
      by_cases hlt : τ < ωn1
      · have h1 : a₁ + τ < γ + ωn1 := by
          dsimp only [a₁]; rw [add_assoc]
          exact add_lt_add_right
            (Ordinal.isPrincipal_add_omega0_opow _ (hlt_pow n₁) hlt) γ
        have h2 : a₂ + τ < γ + ωn1 := by
          dsimp only [a₂]; rw [add_assoc]
          exact add_lt_add_right
            (Ordinal.isPrincipal_add_omega0_opow _ (hlt_pow n₂) hlt) γ
        rw [he_blank j _ hτ1 (hγ_le_a1.trans (ord_le_add_right _ _)) h1,
          he_blank j _ hτ2 (hγ_le_a2.trans (ord_le_add_right _ _)) h2]
      · have hge : ωn1 ≤ τ := not_lt.mp hlt
        have heq_pos : a₁ + τ = a₂ + τ := by
          set σ := τ - ωn1
          have hτeq : ωn1 + σ = τ := Ordinal.add_sub_cancel_of_le hge
          dsimp only [a₁, a₂]
          rw [← hτeq, add_assoc γ, ← add_assoc (ωn * _), hadd_absorb n₁,
            add_assoc γ, ← add_assoc (ωn * _), hadd_absorb n₂]
        congr 1; ext; exact heq_pos
    -- Split `v ⊗ e` at `γ` and `a₂`, and `w ⊗ e` at `γ` and `a₁`.
    rw [(Φ.aut i).hasRun_split_iff (hle_α n₂) q₀ qf,
      (Φ.aut i).hasRun_split_iff (hle_α n₁) q₀ qf]
    refine exists_congr fun s => ?_
    have hright : (Φ.aut i).HasRun s (sliceWord (FinOrdinalWord.convolve (Fin.cons v e)).toFun
          a₂ α (hle_α n₂) le_rfl) qf ↔
        (Φ.aut i).HasRun s (sliceWord (FinOrdinalWord.convolve (Fin.cons w e)).toFun
          a₁ α (hle_α n₁) le_rfl) qf := by
      have hlen_r : α - a₂ = α - a₁ := by
        apply add_left_cancel (a := a₁)
        rw [hlen, Ordinal.add_sub_cancel_of_le (hle_α n₁)]
      refine (Φ.aut i).hasRun_congr hlen_r s qf _ _ fun τ h1 h2 => ?_
      rw [sliceWord_apply, sliceWord_apply]
      funext idx
      rw [FinOrdinalWord.convolve_apply, FinOrdinalWord.convolve_apply]
      have hτ2 : a₂ + τ < α := by
        have := add_lt_add_right h1 a₂
        rwa [Ordinal.add_sub_cancel_of_le (hle_α n₂)] at this
      have hτ1 : a₁ + τ < α := by
        have := add_lt_add_right h2 a₁
        rwa [Ordinal.add_sub_cancel_of_le (hle_α n₁)] at this
      cases idx using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero]
        obtain ⟨_, hwr⟩ := hw_right τ hτ2
        exact hwr.symm
      | succ j =>
        simp only [Fin.cons_succ]
        exact (he_shift j τ hτ1 hτ2).symm
    refine and_congr ?_ hright
    have hγ_le_a2' : γ ≤ a₂ - 0 := by rw [Ordinal.sub_zero]; exact hγ_le_a2
    have hγ_le_a1' : γ ≤ a₁ - 0 := by rw [Ordinal.sub_zero]; exact hγ_le_a1
    rw [(Φ.aut i).hasRun_split_iff hγ_le_a2' q₀ s, (Φ.aut i).hasRun_split_iff hγ_le_a1' q₀ s]
    refine exists_congr fun r => and_congr ?_ ?_
    · refine (Φ.aut i).hasRun_congr rfl q₀ r _ _ fun ξ h1 h2 => ?_
      rw [sliceWord_apply, sliceWord_apply, sliceWord_apply, sliceWord_apply]
      funext idx
      rw [FinOrdinalWord.convolve_apply, FinOrdinalWord.convolve_apply]
      have hξγ : ξ < γ := by simpa [Ordinal.sub_zero] using h1
      cases idx using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero]
        have hξa1 : ξ < a₁ := hξγ.trans_le hγ_le_a1
        have h0eq : ∀ h, v.toFun ⟨0 + (0 + ξ), h⟩ =
            v.toFun ⟨ξ, mem_Iio.mpr (hξa1.trans_le (hle_α n₁))⟩ := fun _ => by
          congr 1; ext; simp
        have h0eqw : ∀ h, w.toFun ⟨0 + (0 + ξ), h⟩ =
            w.toFun ⟨ξ, mem_Iio.mpr (hξa1.trans_le (hle_α n₁))⟩ := fun _ => by
          congr 1; ext; simp
        rw [h0eq, h0eqw, hw_left ξ hξa1]
      | succ j =>
        simp only [Fin.cons_succ]
    · have hsub2 : (a₂ - 0) - γ = a₂ - γ := by rw [Ordinal.sub_zero]
      have hsub1 : (a₁ - 0) - γ = a₁ - γ := by rw [Ordinal.sub_zero]
      have hm2 : (Φ.aut i).HasRun r
          (sliceWord (sliceWord (FinOrdinalWord.convolve (Fin.cons v e)).toFun 0 a₂ zero_le
            (hle_α n₂)) γ (a₂ - 0) hγ_le_a2' le_rfl) s ↔
          (Φ.aut i).HasRun r (segWord i n₂) s := by
        refine (Φ.aut i).hasRun_congr hsub2 r s _ _ fun ξ h1 h2 => ?_
        rw [sliceWord_apply, sliceWord_apply]
        dsimp only [segWord]
        funext idx
        rw [FinOrdinalWord.convolve_apply]
        cases idx using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero, sliceWord_apply]
          congr 1; ext; simp
        | succ j =>
          simp only [Fin.cons_succ]
          have hγξ_lt : γ + ξ < a₂ := by
            have := add_lt_add_right h2 γ
            rwa [Ordinal.add_sub_cancel_of_le hγ_le_a2] at this
          have hγξ_lt1 : γ + ξ < γ + ωn1 := hγξ_lt.trans (add_lt_add_right (hlt_pow n₂) γ)
          have h0eq : ∀ h, (e j).toFun ⟨0 + (γ + ξ), h⟩ =
              (e j).toFun ⟨γ + ξ, mem_Iio.mpr (hγξ_lt.trans_le (hle_α n₂))⟩ := fun _ => by
            congr 1; ext; simp
          rw [h0eq]
          exact he_blank j (γ + ξ) (hγξ_lt.trans_le (hle_α n₂)) (ord_le_add_right _ _) hγξ_lt1
      have hm1 : (Φ.aut i).HasRun r
          (sliceWord (sliceWord (FinOrdinalWord.convolve (Fin.cons w e)).toFun 0 a₁ zero_le
            (hle_α n₁)) γ (a₁ - 0) hγ_le_a1' le_rfl) s ↔
          (Φ.aut i).HasRun r (segWord i n₁) s := by
        refine (Φ.aut i).hasRun_congr hsub1 r s _ _ fun ξ h1 h2 => ?_
        rw [sliceWord_apply, sliceWord_apply]
        dsimp only [segWord]
        funext idx
        rw [FinOrdinalWord.convolve_apply]
        have hγξ_lt : γ + ξ < a₁ := by
          have := add_lt_add_right h2 γ
          rwa [Ordinal.add_sub_cancel_of_le hγ_le_a1] at this
        cases idx using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero, sliceWord_apply]
          have h0eqw : ∀ h, w.toFun ⟨0 + (γ + ξ), h⟩ =
              w.toFun ⟨γ + ξ, mem_Iio.mpr (hγξ_lt.trans_le (hle_α n₁))⟩ := fun _ => by
            congr 1; ext; simp
          rw [h0eqw, hw_left (γ + ξ) hγξ_lt]
        | succ j =>
          simp only [Fin.cons_succ]
          have hγξ_lt1 : γ + ξ < γ + ωn1 := hγξ_lt.trans (add_lt_add_right (hlt_pow n₁) γ)
          have h0eq : ∀ h, (e j).toFun ⟨0 + (γ + ξ), h⟩ =
              (e j).toFun ⟨γ + ξ, mem_Iio.mpr (hγξ_lt.trans_le (hle_α n₁))⟩ := fun _ => by
            congr 1; ext; simp
          rw [h0eq]
          exact he_blank j (γ + ξ) (hγξ_lt.trans_le (hle_α n₁)) (ord_le_add_right _ _) hγξ_lt1
      rw [hm2, hm1]
      exact (hrun_eq i (r, s)).symm
  exact ⟨n₁, n₂, w, hn12, hn2K, hind, hw_left, hw_right⟩

/-! ### Reusable 5-Piece Splicing Construction -/

/-- Construct the 5-piece spliced finite-support `(α)`-word
`v ↾ [0, a) + ◇^{gap} + v ↾ [b, c) + ◇^{d - (a + gap + (c - b))} + v ↾ [d, α)`. -/
noncomputable def spliceGapWord {α : Ordinal.{u}} {Γ : Type v} [Inhabited Γ]
    (v : FinOrdinalWord α Γ) {a b c d gap : Ordinal.{u}}
    (_hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hdα : d ≤ α)
    (hfit : a + gap + (c - b) ≤ d) : FinOrdinalWord α Γ where
  toFun := fun ξ =>
    if ξ.1 < a then v.toFun ξ
    else if h2 : ξ.1 < a + gap then default
    else if h3 : ξ.1 < a + gap + (c - b) then
      have hge : a + gap ≤ ξ.1 := not_lt.mp h2
      have hsub : ξ.1 - (a + gap) < c - b :=
        lt_of_add_lt_add_left (by rw [Ordinal.add_sub_cancel_of_le hge]; exact h3)
      v.toFun ⟨b + (ξ.1 - (a + gap)), mem_Iio.mpr
        (by
          have h1 := add_lt_add_right hsub b
          rw [Ordinal.add_sub_cancel_of_le hbc] at h1
          exact h1.trans_le (hcd.trans hdα))⟩
    else if ξ.1 < d then default
    else v.toFun ξ
  finite_support := by
    let g₂ : Iio α → Iio α := fun t =>
      if h : b ≤ t.1 ∧ t.1 < c then
        ⟨a + gap + (t.1 - b), mem_Iio.mpr (by
          have hsub : t.1 - b < c - b :=
            lt_of_add_lt_add_left (by rw [Ordinal.add_sub_cancel_of_le h.1,
              Ordinal.add_sub_cancel_of_le hbc]; exact h.2)
          exact (add_lt_add_right hsub (a + gap)).trans_le (hfit.trans hdα))⟩
      else t
    have hsub : {ξ : Iio α |
        (if ξ.1 < a then v.toFun ξ
         else if h2 : ξ.1 < a + gap then default
         else if h3 : ξ.1 < a + gap + (c - b) then
           v.toFun ⟨b + (ξ.1 - (a + gap)), mem_Iio.mpr (by
             have hge : a + gap ≤ ξ.1 := not_lt.mp h2
             have hsub : ξ.1 - (a + gap) < c - b :=
               lt_of_add_lt_add_left (by rw [Ordinal.add_sub_cancel_of_le hge]; exact h3)
             have h1 := add_lt_add_right hsub b
             rw [Ordinal.add_sub_cancel_of_le hbc] at h1
             exact h1.trans_le (hcd.trans hdα))⟩
         else if ξ.1 < d then default
         else v.toFun ξ) ≠ default} ⊆
        {ξ : Iio α | v.toFun ξ ≠ default} ∪ (g₂ '' {t : Iio α | v.toFun t ≠ default}) := by
      intro ξ hξ
      simp only [mem_ofPred_eq] at hξ
      by_cases h1 : ξ.1 < a
      · left; simpa [h1] using hξ
      · by_cases h2 : ξ.1 < a + gap
        · simp only [h1, h2, ↓reduceIte, ↓reduceDIte, ne_eq, not_true_eq_false] at hξ
        · by_cases h3 : ξ.1 < a + gap + (c - b)
          · right
            have hge : a + gap ≤ ξ.1 := not_lt.mp h2
            have hsub' : ξ.1 - (a + gap) < c - b :=
              lt_of_add_lt_add_left (by rw [Ordinal.add_sub_cancel_of_le hge]; exact h3)
            have ht_lt : b + (ξ.1 - (a + gap)) < c := by
              have hlt1 := add_lt_add_right hsub' b
              rwa [Ordinal.add_sub_cancel_of_le hbc] at hlt1
            refine ⟨⟨b + (ξ.1 - (a + gap)), mem_Iio.mpr (ht_lt.trans_le (hcd.trans hdα))⟩,
              by simpa [h1, h2, h3] using hξ, ?_⟩
            dsimp only [g₂]
            have hcond : b ≤ b + (ξ.1 - (a + gap)) ∧ b + (ξ.1 - (a + gap)) < c :=
              ⟨ord_le_add_right _ _, ht_lt⟩
            simp only [hcond, and_self, ↓reduceDIte]
            apply Subtype.ext
            dsimp only
            rw [Ordinal.add_sub_cancel, Ordinal.add_sub_cancel_of_le hge]
          · by_cases h4 : ξ.1 < d
            · simp only [h1, h2, h3, h4, ↓reduceIte, ↓reduceDIte, ne_eq, not_true_eq_false] at hξ
            · left; simpa [h1, h2, h3, h4] using hξ
    exact (v.finite_support.union (v.finite_support.image g₂)).subset hsub

theorem spliceGapWord_apply_lt_a {α : Ordinal.{u}} {Γ : Type v} [Inhabited Γ]
    (v : FinOrdinalWord α Γ) {a b c d gap : Ordinal.{u}}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hdα : d ≤ α)
    (hfit : a + gap + (c - b) ≤ d) {ξ : Ordinal.{u}} (hξa : ξ < a) :
    (spliceGapWord v hab hbc hcd hdα hfit).toFun
      ⟨ξ, mem_Iio.mpr (hξa.trans_le ((hab.trans hbc).trans (hcd.trans hdα)))⟩ =
    v.toFun ⟨ξ, mem_Iio.mpr (hξa.trans_le ((hab.trans hbc).trans (hcd.trans hdα)))⟩ := by
  simp [spliceGapWord, hξa]

theorem spliceGapWord_apply_gap {α : Ordinal.{u}} {Γ : Type v} [Inhabited Γ]
    (v : FinOrdinalWord α Γ) {a b c d gap : Ordinal.{u}}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hdα : d ≤ α)
    (hfit : a + gap + (c - b) ≤ d) {ξ : Ordinal.{u}} (h1 : a ≤ ξ) (h2 : ξ < a + gap) :
    (spliceGapWord v hab hbc hcd hdα hfit).toFun
      ⟨ξ, mem_Iio.mpr (h2.trans_le ((ord_le_add_right _ _).trans (hfit.trans hdα)))⟩ =
    default := by
  have hnot1 : ¬ ξ < a := not_lt.mpr h1
  simp [spliceGapWord, hnot1, h2]

theorem spliceGapWord_apply_mid {α : Ordinal.{u}} {Γ : Type v} [Inhabited Γ]
    (v : FinOrdinalWord α Γ) {a b c d gap : Ordinal.{u}}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hdα : d ≤ α)
    (hfit : a + gap + (c - b) ≤ d) {τ : Ordinal.{u}} (hτ : τ < c - b) :
    (spliceGapWord v hab hbc hcd hdα hfit).toFun
      ⟨a + gap + τ, mem_Iio.mpr ((add_lt_add_right hτ (a + gap)).trans_le (hfit.trans hdα))⟩ =
    v.toFun ⟨b + τ, mem_Iio.mpr (by
      have h1 := add_lt_add_right hτ b
      rw [Ordinal.add_sub_cancel_of_le hbc] at h1
      exact h1.trans_le (hcd.trans hdα))⟩ := by
  have hnot1 : ¬ a + gap + τ < a :=
    not_lt.mpr ((ord_le_add_right a gap).trans (ord_le_add_right _ τ))
  have hnot2 : ¬ a + gap + τ < a + gap := not_lt.mpr (ord_le_add_right _ τ)
  have h3 : a + gap + τ < a + gap + (c - b) := add_lt_add_right hτ (a + gap)
  simp only [spliceGapWord, hnot1, hnot2, h3, ↓reduceIte, ↓reduceDIte]
  congr 1; apply Subtype.ext; dsimp only; rw [Ordinal.add_sub_cancel]

theorem spliceGapWord_apply_pad {α : Ordinal.{u}} {Γ : Type v} [Inhabited Γ]
    (v : FinOrdinalWord α Γ) {a b c d gap : Ordinal.{u}}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hdα : d ≤ α)
    (hfit : a + gap + (c - b) ≤ d) {ξ : Ordinal.{u}}
    (h1 : a + gap + (c - b) ≤ ξ) (h2 : ξ < d) :
    (spliceGapWord v hab hbc hcd hdα hfit).toFun ⟨ξ, mem_Iio.mpr (h2.trans_le hdα)⟩ =
    default := by
  have hnot1 : ¬ ξ < a :=
    not_lt.mpr (((ord_le_add_right a gap).trans (ord_le_add_right _ _)).trans h1)
  have hnot2 : ¬ ξ < a + gap := not_lt.mpr ((ord_le_add_right _ _).trans h1)
  have hnot3 : ¬ ξ < a + gap + (c - b) := not_lt.mpr h1
  simp [spliceGapWord, hnot1, hnot2, hnot3, h2]

theorem spliceGapWord_apply_ge_d {α : Ordinal.{u}} {Γ : Type v} [Inhabited Γ]
    (v : FinOrdinalWord α Γ) {a b c d gap : Ordinal.{u}}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hdα : d ≤ α)
    (hfit : a + gap + (c - b) ≤ d) {ξ : Ordinal.{u}} (h1 : d ≤ ξ) (h2 : ξ < α) :
    (spliceGapWord v hab hbc hcd hdα hfit).toFun ⟨ξ, mem_Iio.mpr h2⟩ =
    v.toFun ⟨ξ, mem_Iio.mpr h2⟩ := by
  have hnot1 : ¬ ξ < a :=
    not_lt.mpr ((((ord_le_add_right a gap).trans (ord_le_add_right _ _)).trans hfit).trans h1)
  have hnot2 : ¬ ξ < a + gap := not_lt.mpr (((ord_le_add_right _ _).trans hfit).trans h1)
  have hnot3 : ¬ ξ < a + gap + (c - b) := not_lt.mpr (hfit.trans h1)
  have hnot4 : ¬ ξ < d := not_lt.mpr h1
  simp [spliceGapWord, hnot1, hnot2, hnot3, hnot4]

/-- Exact characterization of the support of `spliceGapWord`. -/
theorem mem_supp_spliceGapWord_iff {α : Ordinal.{u}} {Γ : Type v} [Inhabited Γ]
    (v : FinOrdinalWord α Γ) {a b c d gap : Ordinal.{u}}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hdα : d ≤ α)
    (hfit : a + gap + (c - b) ≤ d) {ξ : Ordinal.{u}} :
    ξ ∈ (spliceGapWord v hab hbc hcd hdα hfit).supp ↔
      (ξ < a ∧ ξ ∈ v.supp) ∨
      (∃ ζ ∈ v.supp, b ≤ ζ ∧ ζ < c ∧ ξ = a + gap + (ζ - b)) ∨
      (d ≤ ξ ∧ ξ ∈ v.supp) := by
  rw [FinOrdinalWord.mem_supp_iff]
  constructor
  · rintro ⟨hξα, hne⟩
    by_cases h1 : ξ < a
    · left
      refine ⟨h1, v.mem_supp_iff.mpr ⟨hξα, ?_⟩⟩
      rwa [spliceGapWord_apply_lt_a v hab hbc hcd hdα hfit h1] at hne
    · by_cases h2 : ξ < a + gap
      · exact absurd (spliceGapWord_apply_gap v hab hbc hcd hdα hfit (not_lt.mp h1) h2) hne
      · by_cases h3 : ξ < a + gap + (c - b)
        · right; left
          have hge : a + gap ≤ ξ := not_lt.mp h2
          set τ := ξ - (a + gap)
          have hξeq : a + gap + τ = ξ := Ordinal.add_sub_cancel_of_le hge
          have hτ : τ < c - b := lt_of_add_lt_add_left (by rw [hξeq]; exact h3)
          have hval := spliceGapWord_apply_mid v hab hbc hcd hdα hfit hτ
          have hζc : b + τ < c := by
            have := add_lt_add_right hτ b; rwa [Ordinal.add_sub_cancel_of_le hbc] at this
          refine ⟨b + τ, v.mem_supp_iff.mpr ⟨hζc.trans_le (hcd.trans hdα), ?_⟩,
            ord_le_add_right _ _, hζc, ?_⟩
          · intro hdef
            apply hne
            have heq : (spliceGapWord v hab hbc hcd hdα hfit).toFun ⟨ξ, mem_Iio.mpr hξα⟩ =
                (spliceGapWord v hab hbc hcd hdα hfit).toFun
                  ⟨a + gap + τ, mem_Iio.mpr
                    ((add_lt_add_right hτ (a + gap)).trans_le (hfit.trans hdα))⟩ := by
              congr 1; ext; exact hξeq.symm
            rw [heq, hval, hdef]
          · rw [Ordinal.add_sub_cancel, hξeq]
        · by_cases h4 : ξ < d
          · exact absurd (spliceGapWord_apply_pad v hab hbc hcd hdα hfit (not_lt.mp h3) h4) hne
          · right; right
            refine ⟨not_lt.mp h4, v.mem_supp_iff.mpr ⟨hξα, ?_⟩⟩
            rwa [spliceGapWord_apply_ge_d v hab hbc hcd hdα hfit (not_lt.mp h4) hξα] at hne
  · rintro (⟨h1, hv⟩ | ⟨ζ, hζv, hζ1, hζ2, rfl⟩ | ⟨h4, hv⟩)
    · have hξα := v.lt_of_mem_supp hv
      refine ⟨hξα, ?_⟩
      rw [spliceGapWord_apply_lt_a v hab hbc hcd hdα hfit h1]
      exact (v.mem_supp_iff.mp hv).2
    · have hτ : ζ - b < c - b :=
        lt_of_add_lt_add_left (by rw [Ordinal.add_sub_cancel_of_le hζ1,
          Ordinal.add_sub_cancel_of_le hbc]; exact hζ2)
      have hξα : a + gap + (ζ - b) < α :=
        (add_lt_add_right hτ (a + gap)).trans_le (hfit.trans hdα)
      refine ⟨hξα, ?_⟩
      rw [spliceGapWord_apply_mid v hab hbc hcd hdα hfit hτ]
      have hζeq : b + (ζ - b) = ζ := Ordinal.add_sub_cancel_of_le hζ1
      have hval : v.toFun ⟨b + (ζ - b), mem_Iio.mpr (by rw [hζeq]; exact v.lt_of_mem_supp hζv)⟩ =
          v.toFun ⟨ζ, mem_Iio.mpr (v.lt_of_mem_supp hζv)⟩ := by congr 1; ext; exact hζeq
      rw [hval]
      exact (v.mem_supp_iff.mp hζv).2
    · have hξα := v.lt_of_mem_supp hv
      refine ⟨hξα, ?_⟩
      rw [spliceGapWord_apply_ge_d v hab hbc hcd hdα hfit h4 hξα]
      exact (v.mem_supp_iff.mp hv).2

/-- Indistinguishability `v ~_E^Φ spliceGapWord v ...` whenever `E` has no support in `[a, d)`,
`v` has no support in `[a, b)` or `[c, d)`, and the two blank gaps have matching automaton
transition matrices. -/
theorem spliceGapWord_indistinguishable {α : Ordinal.{u}} {Q : Type w} {Γ : Type v} {ι : Type*}
    [Inhabited Γ] (Φ : AutomatonRelFamily Q Γ ι) (E : Set (FinOrdinalWord α Γ))
    (v : FinOrdinalWord α Γ) {a b c d gap : Ordinal.{u}}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hdα : d ≤ α)
    (hfit : a + gap + (c - b) ≤ d)
    (hE_empty : ∀ e ∈ E, ∀ ξ ∈ e.supp, ¬ (a ≤ ξ ∧ ξ < d))
    (hv_gap1 : ∀ ξ ∈ v.supp, ¬ (a ≤ ξ ∧ ξ < b))
    (hv_gap2 : ∀ ξ ∈ v.supp, ¬ (c ≤ ξ ∧ ξ < d))
    (hmat1 : ∀ (i : ι) (q p : Q),
      (Φ.aut i).HasRun q (constWord (b - a) default) p ↔
      (Φ.aut i).HasRun q (constWord gap default) p)
    (hmat2 : ∀ (i : ι) (q p : Q),
      (Φ.aut i).HasRun q (constWord (d - c) default) p ↔
      (Φ.aut i).HasRun q (constWord (d - (a + gap + (c - b))) default) p) :
    Indistinguishable (Φ.toRelSpecs α) E v (spliceGapWord v hab hbc hcd hdα hfit) := by
  let w := spliceGapWord v hab hbc hcd hdα hfit
  refine indistinguishable_toRelSpecs_of_hasRun_iff Φ E v w fun i e he q₀ qf => ?_
  have he_blank : ∀ (j : Fin (Φ.paramArity i)) (ξ : Ordinal.{u}) (hξ : ξ < α),
      a ≤ ξ → ξ < d → (e j).toFun ⟨ξ, mem_Iio.mpr hξ⟩ = default := fun j ξ hξ h1 h2 =>
    (e j).apply_eq_default_of_not_mem_supp fun hm => hE_empty (e j) (he j) ξ hm ⟨h1, h2⟩
  have hv_b1 : ∀ (ξ : Ordinal.{u}) (hξ : ξ < α),
      a ≤ ξ → ξ < b → v.toFun ⟨ξ, mem_Iio.mpr hξ⟩ = default := fun ξ hξ h1 h2 =>
    v.apply_eq_default_of_not_mem_supp fun hm => hv_gap1 ξ hm ⟨h1, h2⟩
  have hv_b2 : ∀ (ξ : Ordinal.{u}) (hξ : ξ < α),
      c ≤ ξ → ξ < d → v.toFun ⟨ξ, mem_Iio.mpr hξ⟩ = default := fun ξ hξ h1 h2 =>
    v.apply_eq_default_of_not_mem_supp fun hm => hv_gap2 ξ hm ⟨h1, h2⟩
  -- Split both runs at `d`.
  rw [(Φ.aut i).hasRun_split_iff hdα q₀ qf, (Φ.aut i).hasRun_split_iff hdα q₀ qf]
  refine exists_congr fun u => and_congr ?_ ?_
  · -- Compare `[0, d)` by splitting at `c` vs `a + gap + (c - b)`.
    have hcd' : c ≤ d - 0 := by rw [Ordinal.sub_zero]; exact hcd
    have hfit' : a + gap + (c - b) ≤ d - 0 := by rw [Ordinal.sub_zero]; exact hfit
    rw [(Φ.aut i).hasRun_split_iff hcd' q₀ u, (Φ.aut i).hasRun_split_iff hfit' q₀ u]
    refine exists_congr fun t => and_congr ?_ ?_
    · -- Compare `[0, c)` vs `[0, a + gap + (c - b))` by splitting at `b` vs `a + gap`.
      have hbc' : b ≤ c - 0 := by rw [Ordinal.sub_zero]; exact hbc
      have hag_le : a + gap ≤ (a + gap + (c - b)) - 0 := by
        rw [Ordinal.sub_zero]; exact ord_le_add_right _ _
      rw [(Φ.aut i).hasRun_split_iff hbc' q₀ t, (Φ.aut i).hasRun_split_iff hag_le q₀ t]
      refine exists_congr fun s => and_congr ?_ ?_
      · -- Compare `[0, b)` vs `[0, a + gap)` by splitting at `a`.
        have hab' : a ≤ b - 0 := by rw [Ordinal.sub_zero]; exact hab
        have ha_le : a ≤ (a + gap) - 0 := by rw [Ordinal.sub_zero]; exact ord_le_add_right _ _
        rw [(Φ.aut i).hasRun_split_iff hab' q₀ s, (Φ.aut i).hasRun_split_iff ha_le q₀ s]
        refine exists_congr fun r => and_congr ?_ ?_
        · -- Piece 1: `[0, a)` identical.
          refine (Φ.aut i).hasRun_congr rfl q₀ r _ _ fun ξ h1 h2 => ?_
          rw [sliceWord_apply, sliceWord_apply, sliceWord_apply, sliceWord_apply,
            sliceWord_apply, sliceWord_apply, sliceWord_apply, sliceWord_apply]
          funext idx
          rw [FinOrdinalWord.convolve_apply, FinOrdinalWord.convolve_apply]
          have hξa : ξ < a := by simpa [Ordinal.sub_zero] using h1
          cases idx using Fin.cases with
          | zero =>
            simp only [Fin.cons_zero]
            have h0v : ∀ h, v.toFun ⟨0 + (0 + (0 + (0 + ξ))), h⟩ =
                v.toFun ⟨ξ, mem_Iio.mpr (hξa.trans_le ((hab.trans hbc).trans (hcd.trans hdα)))⟩ :=
              fun _ => by congr 1; ext; simp
            have h0w : ∀ h, w.toFun ⟨0 + (0 + (0 + (0 + ξ))), h⟩ =
                w.toFun ⟨ξ, mem_Iio.mpr (hξa.trans_le ((hab.trans hbc).trans (hcd.trans hdα)))⟩ :=
              fun _ => by congr 1; ext; simp
            rw [h0v, h0w, spliceGapWord_apply_lt_a v hab hbc hcd hdα hfit hξa]
          | succ j =>
            simp only [Fin.cons_succ]
        · -- Piece 2: `[a, b)` vs `[a, a + gap)` both all-default.
          refine Iff.trans ?_ (Iff.trans (hmat1 i r s) (Iff.symm ?_))
          · refine (Φ.aut i).hasRun_congr (by rw [Ordinal.sub_zero]) r s _ _ fun ξ h1 h2 => ?_
            rw [sliceWord_apply, sliceWord_apply, sliceWord_apply, sliceWord_apply, constWord_apply]
            have haξ : a + ξ < b := by
              have := add_lt_add_right h2 a; rwa [Ordinal.add_sub_cancel_of_le hab] at this
            have haξα : a + ξ < α := haξ.trans_le (hbc.trans (hcd.trans hdα))
            funext idx
            rw [FinOrdinalWord.convolve_apply]
            cases idx using Fin.cases with
            | zero =>
              simp only [Fin.cons_zero]
              have h0 : ∀ h, v.toFun ⟨0 + (0 + (0 + (a + ξ))), h⟩ =
                  v.toFun ⟨a + ξ, mem_Iio.mpr haξα⟩ := fun _ => by congr 1; ext; simp
              rw [h0]; exact hv_b1 (a + ξ) haξα (ord_le_add_right _ _) haξ
            | succ j =>
              simp only [Fin.cons_succ]
              have h0 : ∀ h, (e j).toFun ⟨0 + (0 + (0 + (a + ξ))), h⟩ =
                  (e j).toFun ⟨a + ξ, mem_Iio.mpr haξα⟩ := fun _ => by congr 1; ext; simp
              rw [h0]
              exact he_blank j (a + ξ) haξα (ord_le_add_right _ _) (haξ.trans_le (hbc.trans hcd))
          · refine (Φ.aut i).hasRun_congr (by rw [Ordinal.sub_zero, Ordinal.add_sub_cancel])
              r s _ _ fun ξ h1 h2 => ?_
            rw [sliceWord_apply, sliceWord_apply, sliceWord_apply, sliceWord_apply, constWord_apply]
            have haξ : a + ξ < a + gap := add_lt_add_right h2 a
            have haξd : a + ξ < d := haξ.trans_le ((ord_le_add_right _ _).trans hfit)
            funext idx
            rw [FinOrdinalWord.convolve_apply]
            cases idx using Fin.cases with
            | zero =>
              simp only [Fin.cons_zero]
              have h0 : ∀ h, w.toFun ⟨0 + (0 + (0 + (a + ξ))), h⟩ =
                  w.toFun ⟨a + ξ, mem_Iio.mpr (haξd.trans_le hdα)⟩ := fun _ => by
                congr 1; ext; simp
              rw [h0]
              exact spliceGapWord_apply_gap v hab hbc hcd hdα hfit (ord_le_add_right _ _) haξ
            | succ j =>
              simp only [Fin.cons_succ]
              have h0 : ∀ h, (e j).toFun ⟨0 + (0 + (0 + (a + ξ))), h⟩ =
                  (e j).toFun ⟨a + ξ, mem_Iio.mpr (haξd.trans_le hdα)⟩ := fun _ => by
                congr 1; ext; simp
              rw [h0]
              exact he_blank j (a + ξ) (haξd.trans_le hdα) (ord_le_add_right _ _) haξd
      · -- Piece 3: `[b, c)` vs `[a + gap, a + gap + (c - b))` identical!
        have hlen3 : (c - 0) - b = ((a + gap + (c - b)) - 0) - (a + gap) := by
          rw [Ordinal.sub_zero, Ordinal.sub_zero, Ordinal.add_sub_cancel]
        refine (Φ.aut i).hasRun_congr hlen3 s t _ _ fun τ h1 h2 => ?_
        rw [sliceWord_apply, sliceWord_apply, sliceWord_apply,
          sliceWord_apply, sliceWord_apply, sliceWord_apply]
        have hτ : τ < c - b := by simpa [Ordinal.sub_zero] using h1
        have hbτc : b + τ < c := by
          have := add_lt_add_right hτ b; rwa [Ordinal.add_sub_cancel_of_le hbc] at this
        have hmid_d : a + gap + τ < d := (add_lt_add_right hτ (a + gap)).trans_le hfit
        funext idx
        rw [FinOrdinalWord.convolve_apply, FinOrdinalWord.convolve_apply]
        cases idx using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero]
          have h0v : ∀ h, v.toFun ⟨0 + (0 + (b + τ)), h⟩ =
              v.toFun ⟨b + τ, mem_Iio.mpr (hbτc.trans_le (hcd.trans hdα))⟩ := fun _ => by
            congr 1; ext; simp
          have h0w : ∀ h, w.toFun ⟨0 + (0 + (a + gap + τ)), h⟩ =
              w.toFun ⟨a + gap + τ, mem_Iio.mpr (hmid_d.trans_le hdα)⟩ := fun _ => by
            congr 1; ext; simp
          rw [h0v, h0w, spliceGapWord_apply_mid v hab hbc hcd hdα hfit hτ]
        | succ j =>
          simp only [Fin.cons_succ]
          have h0v : ∀ h, (e j).toFun ⟨0 + (0 + (b + τ)), h⟩ =
              (e j).toFun ⟨b + τ, mem_Iio.mpr (hbτc.trans_le (hcd.trans hdα))⟩ := fun _ => by
            congr 1; ext; simp
          have h0w : ∀ h, (e j).toFun ⟨0 + (0 + (a + gap + τ)), h⟩ =
              (e j).toFun ⟨a + gap + τ, mem_Iio.mpr (hmid_d.trans_le hdα)⟩ := fun _ => by
            congr 1; ext; simp
          rw [h0v, h0w,
            he_blank j (b + τ) (hbτc.trans_le (hcd.trans hdα))
              (hab.trans (ord_le_add_right _ _)) (hbτc.trans_le hcd),
            he_blank j (a + gap + τ) (hmid_d.trans_le hdα)
              ((ord_le_add_right a gap).trans (ord_le_add_right _ _)) hmid_d]
    · -- Piece 4: `[c, d)` vs `[a + gap + (c - b), d)` both all-default.
      refine Iff.trans ?_ (Iff.trans (hmat2 i t u) (Iff.symm ?_))
      · refine (Φ.aut i).hasRun_congr (by rw [Ordinal.sub_zero]) t u _ _ fun ξ h1 h2 => ?_
        rw [sliceWord_apply, sliceWord_apply, constWord_apply]
        have hcξd : c + ξ < d := by
          have := add_lt_add_right h2 c; rwa [Ordinal.add_sub_cancel_of_le hcd] at this
        funext idx
        rw [FinOrdinalWord.convolve_apply]
        cases idx using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero]
          have h0 : ∀ h, v.toFun ⟨0 + (c + ξ), h⟩ =
              v.toFun ⟨c + ξ, mem_Iio.mpr (hcξd.trans_le hdα)⟩ := fun _ => by congr 1; ext; simp
          rw [h0]; exact hv_b2 (c + ξ) (hcξd.trans_le hdα) (ord_le_add_right _ _) hcξd
        | succ j =>
          simp only [Fin.cons_succ]
          have h0 : ∀ h, (e j).toFun ⟨0 + (c + ξ), h⟩ =
              (e j).toFun ⟨c + ξ, mem_Iio.mpr (hcξd.trans_le hdα)⟩ := fun _ => by congr 1; ext; simp
          rw [h0]
          exact he_blank j (c + ξ) (hcξd.trans_le hdα)
            ((hab.trans hbc).trans (ord_le_add_right _ _)) hcξd
      · refine (Φ.aut i).hasRun_congr (by rw [Ordinal.sub_zero]) t u _ _ fun ξ h1 h2 => ?_
        rw [sliceWord_apply, sliceWord_apply, constWord_apply]
        have hmξd : a + gap + (c - b) + ξ < d := by
          have := add_lt_add_right h2 (a + gap + (c - b))
          rwa [Ordinal.add_sub_cancel_of_le hfit] at this
        funext idx
        rw [FinOrdinalWord.convolve_apply]
        cases idx using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero]
          have h0 : ∀ h, w.toFun ⟨0 + (a + gap + (c - b) + ξ), h⟩ =
              w.toFun ⟨a + gap + (c - b) + ξ, mem_Iio.mpr (hmξd.trans_le hdα)⟩ := fun _ => by
            congr 1; ext; simp
          rw [h0]
          exact spliceGapWord_apply_pad v hab hbc hcd hdα hfit (ord_le_add_right _ _) hmξd
        | succ j =>
          simp only [Fin.cons_succ]
          have h0 : ∀ h, (e j).toFun ⟨0 + (a + gap + (c - b) + ξ), h⟩ =
              (e j).toFun ⟨a + gap + (c - b) + ξ, mem_Iio.mpr (hmξd.trans_le hdα)⟩ := fun _ => by
            congr 1; ext; simp
          rw [h0]
          exact he_blank j (a + gap + (c - b) + ξ) (hmξd.trans_le hdα)
            (((ord_le_add_right a gap).trans (ord_le_add_right _ _)).trans (ord_le_add_right _ _))
            hmξd
  · -- Piece 5: `[d, α)` identical!
    refine (Φ.aut i).hasRun_congr rfl u qf _ _ fun ξ h1 h2 => ?_
    rw [sliceWord_apply, sliceWord_apply]
    funext idx
    rw [FinOrdinalWord.convolve_apply, FinOrdinalWord.convolve_apply]
    have hdξα : d + ξ < α := by
      have := add_lt_add_right h1 d; rwa [Ordinal.add_sub_cancel_of_le hdα] at this
    cases idx using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero]
      exact (spliceGapWord_apply_ge_d v hab hbc hcd hdα hfit (ord_le_add_right _ _) hdξα).symm
    | succ j =>
      simp only [Fin.cons_succ]

/-- Variant of `spliceGapWord_indistinguishable` for `gap = 0` where `[0, a)` and `[0, b)` have
matching transition matrices (used in the preparatory step of the uncountable-cofinality branch,
`main.tex:918-974`). -/
theorem spliceGapWord_zero_indistinguishable {α : Ordinal.{u}} {Q : Type w} {Γ : Type v}
    {ι : Type*} [Inhabited Γ] (Φ : AutomatonRelFamily Q Γ ι) (E : Set (FinOrdinalWord α Γ))
    (v : FinOrdinalWord α Γ) {γ a b c d : Ordinal.{u}}
    (hγa : γ ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hdα : d ≤ α)
    (hfit : a + 0 + (c - b) ≤ d)
    (hE_empty : ∀ e ∈ E, ∀ ξ ∈ e.supp, ¬ (γ ≤ ξ ∧ ξ < d))
    (hv_gap2 : ∀ ξ ∈ v.supp, ¬ (c ≤ ξ ∧ ξ < d))
    (hseg : ∀ (i : ι) (q p : Q),
      (Φ.aut i).HasRun q
        (fun ξ : Iio (b - γ) =>
          Fin.cons (sliceWord v.toFun γ b (hγa.trans hab) (hbc.trans (hcd.trans hdα)) ξ) default)
        p ↔
      (Φ.aut i).HasRun q
        (fun ξ : Iio (a - γ) =>
          Fin.cons (sliceWord v.toFun γ a hγa ((hab.trans hbc).trans (hcd.trans hdα)) ξ) default)
        p)
    (hmat2 : ∀ (i : ι) (q p : Q),
      (Φ.aut i).HasRun q (constWord (d - c) default) p ↔
      (Φ.aut i).HasRun q (constWord (d - (a + 0 + (c - b))) default) p) :
    Indistinguishable (Φ.toRelSpecs α) E v (spliceGapWord v hab hbc hcd hdα hfit) := by
  let w := spliceGapWord v hab hbc hcd hdα hfit
  refine indistinguishable_toRelSpecs_of_hasRun_iff Φ E v w fun i e he q₀ qf => ?_
  have he_blank : ∀ (j : Fin (Φ.paramArity i)) (ξ : Ordinal.{u}) (hξ : ξ < α),
      γ ≤ ξ → ξ < d → (e j).toFun ⟨ξ, mem_Iio.mpr hξ⟩ = default := fun j ξ hξ h1 h2 =>
    (e j).apply_eq_default_of_not_mem_supp fun hm => hE_empty (e j) (he j) ξ hm ⟨h1, h2⟩
  have hv_b2 : ∀ (ξ : Ordinal.{u}) (hξ : ξ < α),
      c ≤ ξ → ξ < d → v.toFun ⟨ξ, mem_Iio.mpr hξ⟩ = default := fun ξ hξ h1 h2 =>
    v.apply_eq_default_of_not_mem_supp fun hm => hv_gap2 ξ hm ⟨h1, h2⟩
  rw [(Φ.aut i).hasRun_split_iff hdα q₀ qf, (Φ.aut i).hasRun_split_iff hdα q₀ qf]
  refine exists_congr fun u => and_congr ?_ ?_
  · have hcd' : c ≤ d - 0 := by rw [Ordinal.sub_zero]; exact hcd
    have hfit' : a + 0 + (c - b) ≤ d - 0 := by rw [Ordinal.sub_zero]; exact hfit
    rw [(Φ.aut i).hasRun_split_iff hcd' q₀ u, (Φ.aut i).hasRun_split_iff hfit' q₀ u]
    refine exists_congr fun t => and_congr ?_ ?_
    · have hbc' : b ≤ c - 0 := by rw [Ordinal.sub_zero]; exact hbc
      have hag_le : a + 0 ≤ (a + 0 + (c - b)) - 0 := by
        rw [Ordinal.sub_zero]; exact ord_le_add_right _ _
      rw [(Φ.aut i).hasRun_split_iff hbc' q₀ t, (Φ.aut i).hasRun_split_iff hag_le q₀ t]
      refine exists_congr fun s => and_congr ?_ ?_
      · -- Compare `[0, b)` in `v ⊗ e` with `[0, a + 0)` in `w ⊗ e` by splitting at `γ`.
        have hγb' : γ ≤ b - 0 := by rw [Ordinal.sub_zero]; exact hγa.trans hab
        have hγa' : γ ≤ (a + 0) - 0 := by rw [Ordinal.sub_zero, add_zero]; exact hγa
        rw [(Φ.aut i).hasRun_split_iff hγb' q₀ s, (Φ.aut i).hasRun_split_iff hγa' q₀ s]
        refine exists_congr fun r => and_congr ?_ ?_
        · refine (Φ.aut i).hasRun_congr rfl q₀ r _ _ fun ξ h1 h2 => ?_
          rw [sliceWord_apply, sliceWord_apply, sliceWord_apply, sliceWord_apply,
            sliceWord_apply, sliceWord_apply, sliceWord_apply, sliceWord_apply]
          funext idx
          rw [FinOrdinalWord.convolve_apply, FinOrdinalWord.convolve_apply]
          have hξγ : ξ < γ := by simpa [Ordinal.sub_zero] using h1
          have hξa : ξ < a := hξγ.trans_le hγa
          cases idx using Fin.cases with
          | zero =>
            simp only [Fin.cons_zero]
            have h0v : ∀ h, v.toFun ⟨0 + (0 + (0 + (0 + ξ))), h⟩ =
                v.toFun ⟨ξ, mem_Iio.mpr (hξa.trans_le ((hab.trans hbc).trans (hcd.trans hdα)))⟩ :=
              fun _ => by congr 1; ext; simp
            have h0w : ∀ h, w.toFun ⟨0 + (0 + (0 + (0 + ξ))), h⟩ =
                w.toFun ⟨ξ, mem_Iio.mpr (hξa.trans_le ((hab.trans hbc).trans (hcd.trans hdα)))⟩ :=
              fun _ => by congr 1; ext; simp
            rw [h0v, h0w, spliceGapWord_apply_lt_a v hab hbc hcd hdα hfit hξa]
          | succ j =>
            simp only [Fin.cons_succ]
        · refine Iff.trans ?_ (Iff.trans (hseg i r s) (Iff.symm ?_))
          · refine (Φ.aut i).hasRun_congr (by rw [Ordinal.sub_zero]) r s _ _ fun ξ h1 h2 => ?_
            rw [sliceWord_apply, sliceWord_apply, sliceWord_apply, sliceWord_apply]
            have hγξb : γ + ξ < b := by
              have := add_lt_add_right h2 γ
              rwa [Ordinal.add_sub_cancel_of_le (hγa.trans hab)] at this
            funext idx
            rw [FinOrdinalWord.convolve_apply]
            cases idx using Fin.cases with
            | zero =>
              simp only [Fin.cons_zero, sliceWord_apply]
              congr 1; ext; simp
            | succ j =>
              simp only [Fin.cons_succ]
              have h0 : ∀ h, (e j).toFun ⟨0 + (0 + (0 + (γ + ξ))), h⟩ =
                  (e j).toFun ⟨γ + ξ, mem_Iio.mpr (hγξb.trans_le (hbc.trans (hcd.trans hdα)))⟩ :=
                fun _ => by congr 1; ext; simp
              rw [h0]
              exact he_blank j (γ + ξ) (hγξb.trans_le (hbc.trans (hcd.trans hdα)))
                (ord_le_add_right _ _) (hγξb.trans_le (hbc.trans hcd))
          · refine (Φ.aut i).hasRun_congr (by rw [Ordinal.sub_zero, add_zero])
              r s _ _ fun ξ h1 h2 => ?_
            rw [sliceWord_apply, sliceWord_apply, sliceWord_apply, sliceWord_apply]
            have hγξa : γ + ξ < a := by
              have := add_lt_add_right h2 γ; rwa [Ordinal.add_sub_cancel_of_le hγa] at this
            funext idx
            rw [FinOrdinalWord.convolve_apply]
            cases idx using Fin.cases with
            | zero =>
              simp only [Fin.cons_zero, sliceWord_apply]
              have h0w : ∀ h, w.toFun ⟨0 + (0 + (0 + (γ + ξ))), h⟩ =
                  w.toFun ⟨γ + ξ, mem_Iio.mpr
                    (hγξa.trans_le ((hab.trans hbc).trans (hcd.trans hdα)))⟩ := fun _ => by
                congr 1; ext; simp
              rw [h0w, spliceGapWord_apply_lt_a v hab hbc hcd hdα hfit hγξa]
            | succ j =>
              simp only [Fin.cons_succ]
              have h0 : ∀ h, (e j).toFun ⟨0 + (0 + (0 + (γ + ξ))), h⟩ =
                  (e j).toFun ⟨γ + ξ, mem_Iio.mpr
                    (hγξa.trans_le ((hab.trans hbc).trans (hcd.trans hdα)))⟩ := fun _ => by
                congr 1; ext; simp
              rw [h0]
              exact he_blank j (γ + ξ) (hγξa.trans_le ((hab.trans hbc).trans (hcd.trans hdα)))
                (ord_le_add_right _ _) (hγξa.trans_le ((hab.trans hbc).trans hcd))
      · -- Middle piece `[b, c)` vs `[a + 0, a + 0 + (c - b))` identical (and `E` is blank).
        have hlen3 : (c - 0) - b = ((a + 0 + (c - b)) - 0) - (a + 0) := by
          rw [Ordinal.sub_zero, Ordinal.sub_zero, Ordinal.add_sub_cancel]
        refine (Φ.aut i).hasRun_congr hlen3 s t _ _ fun τ h1 h2 => ?_
        rw [sliceWord_apply, sliceWord_apply, sliceWord_apply,
          sliceWord_apply, sliceWord_apply, sliceWord_apply]
        have hτ : τ < c - b := by simpa [Ordinal.sub_zero] using h1
        have hbτc : b + τ < c := by
          have := add_lt_add_right hτ b; rwa [Ordinal.add_sub_cancel_of_le hbc] at this
        have hmid_d : a + 0 + τ < d := (add_lt_add_right hτ (a + 0)).trans_le hfit
        funext idx
        rw [FinOrdinalWord.convolve_apply, FinOrdinalWord.convolve_apply]
        cases idx using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero]
          have h0v : ∀ h, v.toFun ⟨0 + (0 + (b + τ)), h⟩ =
              v.toFun ⟨b + τ, mem_Iio.mpr (hbτc.trans_le (hcd.trans hdα))⟩ := fun _ => by
            congr 1; ext; simp
          have h0w : ∀ h, w.toFun ⟨0 + (0 + (a + 0 + τ)), h⟩ =
              w.toFun ⟨a + 0 + τ, mem_Iio.mpr (hmid_d.trans_le hdα)⟩ := fun _ => by
            congr 1; ext; simp
          rw [h0v, h0w, spliceGapWord_apply_mid v hab hbc hcd hdα hfit hτ]
        | succ j =>
          simp only [Fin.cons_succ]
          have h0v : ∀ h, (e j).toFun ⟨0 + (0 + (b + τ)), h⟩ =
              (e j).toFun ⟨b + τ, mem_Iio.mpr (hbτc.trans_le (hcd.trans hdα))⟩ := fun _ => by
            congr 1; ext; simp
          have h0w : ∀ h, (e j).toFun ⟨0 + (0 + (a + 0 + τ)), h⟩ =
              (e j).toFun ⟨a + 0 + τ, mem_Iio.mpr (hmid_d.trans_le hdα)⟩ := fun _ => by
            congr 1; ext; simp
          rw [h0v, h0w,
            he_blank j (b + τ) (hbτc.trans_le (hcd.trans hdα))
              ((hγa.trans hab).trans (ord_le_add_right _ _)) (hbτc.trans_le hcd),
            he_blank j (a + 0 + τ) (hmid_d.trans_le hdα)
              ((hγa.trans (ord_le_add_right a 0)).trans (ord_le_add_right _ _)) hmid_d]
    · -- Padding piece `[c, d)` vs `[a + 0 + (c - b), d)` both all-default.
      refine Iff.trans ?_ (Iff.trans (hmat2 i t u) (Iff.symm ?_))
      · refine (Φ.aut i).hasRun_congr (by rw [Ordinal.sub_zero]) t u _ _ fun ξ h1 h2 => ?_
        rw [sliceWord_apply, sliceWord_apply, constWord_apply]
        have hcξd : c + ξ < d := by
          have := add_lt_add_right h2 c; rwa [Ordinal.add_sub_cancel_of_le hcd] at this
        funext idx
        rw [FinOrdinalWord.convolve_apply]
        cases idx using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero]
          have h0 : ∀ h, v.toFun ⟨0 + (c + ξ), h⟩ =
              v.toFun ⟨c + ξ, mem_Iio.mpr (hcξd.trans_le hdα)⟩ := fun _ => by congr 1; ext; simp
          rw [h0]; exact hv_b2 (c + ξ) (hcξd.trans_le hdα) (ord_le_add_right _ _) hcξd
        | succ j =>
          simp only [Fin.cons_succ]
          have h0 : ∀ h, (e j).toFun ⟨0 + (c + ξ), h⟩ =
              (e j).toFun ⟨c + ξ, mem_Iio.mpr (hcξd.trans_le hdα)⟩ := fun _ => by congr 1; ext; simp
          rw [h0]
          exact he_blank j (c + ξ) (hcξd.trans_le hdα)
            (((hγa.trans hab).trans hbc).trans (ord_le_add_right _ _)) hcξd
      · refine (Φ.aut i).hasRun_congr (by rw [Ordinal.sub_zero]) t u _ _ fun ξ h1 h2 => ?_
        rw [sliceWord_apply, sliceWord_apply, constWord_apply]
        have hmξd : a + 0 + (c - b) + ξ < d := by
          have := add_lt_add_right h2 (a + 0 + (c - b))
          rwa [Ordinal.add_sub_cancel_of_le hfit] at this
        funext idx
        rw [FinOrdinalWord.convolve_apply]
        cases idx using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero]
          have h0 : ∀ h, w.toFun ⟨0 + (a + 0 + (c - b) + ξ), h⟩ =
              w.toFun ⟨a + 0 + (c - b) + ξ, mem_Iio.mpr (hmξd.trans_le hdα)⟩ := fun _ => by
            congr 1; ext; simp
          rw [h0]
          exact spliceGapWord_apply_pad v hab hbc hcd hdα hfit (ord_le_add_right _ _) hmξd
        | succ j =>
          simp only [Fin.cons_succ]
          have h0 : ∀ h, (e j).toFun ⟨0 + (a + 0 + (c - b) + ξ), h⟩ =
              (e j).toFun ⟨a + 0 + (c - b) + ξ, mem_Iio.mpr (hmξd.trans_le hdα)⟩ := fun _ => by
            congr 1; ext; simp
          rw [h0]
          exact he_blank j (a + 0 + (c - b) + ξ) (hmξd.trans_le hdα)
            (((hγa.trans (ord_le_add_right a 0)).trans (ord_le_add_right _ _)).trans
              (ord_le_add_right _ _)) hmξd
  · refine (Φ.aut i).hasRun_congr rfl u qf _ _ fun ξ h1 h2 => ?_
    rw [sliceWord_apply, sliceWord_apply]
    funext idx
    rw [FinOrdinalWord.convolve_apply, FinOrdinalWord.convolve_apply]
    have hdξα : d + ξ < α := by
      have := add_lt_add_right h1 d; rwa [Ordinal.add_sub_cancel_of_le hdα] at this
    cases idx using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero]
      exact (spliceGapWord_apply_ge_d v hab hbc hcd hdα hfit (ord_le_add_right _ _) hdξα).symm
    | succ j =>
      simp only [Fin.cons_succ]

end

end Papers.arxiv_1410_5197
