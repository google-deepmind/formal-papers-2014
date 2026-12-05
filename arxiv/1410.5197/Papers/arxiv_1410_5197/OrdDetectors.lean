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

public import Papers.arxiv_1410_5197.ClosureBasic

import Mathlib.Data.Finset.Max
import Mathlib.SetTheory.Ordinal.Principal

/-!
# Ordinal Divisibility Levels and Exact-Length Detectors

Defines the capped `ω`-power divisibility level `ordLvl d β : Fin (d + 1)`, proves its limit
characterization `ordLvl_limit_spec`, and constructs deterministic automata recognizing:
- positive multiples of `ω^d` (`multOmegaPowAutomaton`),
- exact length `1` (`exactOneAutomaton`), exact length `ω^k` (`exactOmegaPowAutomaton`), and
- exact length `ρ` for every positive ordinal `ρ < ω^ω` (`exists_exactSmallOrd_automaton`).
-/

namespace Papers.arxiv_1410_5197

open Ordinal Set

universe u v

public section

/-- Ordinal divisibility level capped at `d`: the largest `k ≤ d` such that `ω^k ∣ β` (or `0` when
`β = 0`). -/
noncomputable def ordLvl (d : ℕ) (β : Ordinal.{u}) : Fin (d + 1) := by
  classical
  exact if _ : β = 0 then ⟨0, Nat.zero_lt_succ d⟩
  else
    let S : Finset ℕ :=
      (Finset.range (d + 1)).filter fun k : ℕ => Ordinal.omega0 ^ (k : Ordinal.{u}) ∣ β
    have h0 : 0 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range, Nat.zero_lt_succ, true_and,
        Nat.cast_zero, Ordinal.opow_zero, one_dvd]
    ⟨S.max' ⟨0, h0⟩, Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0⟩)).1⟩

theorem ordLvl_zero (d : ℕ) : (ordLvl d (0 : Ordinal.{u})).1 = 0 := by
  simp [ordLvl]

theorem ordLvl_dvd (d : ℕ) {β : Ordinal.{u}} (hβ : β ≠ 0) :
    Ordinal.omega0 ^ ((ordLvl d β).1 : Ordinal.{u}) ∣ β := by
  classical
  dsimp only [ordLvl]
  simp only [hβ, ↓reduceDIte]
  exact (Finset.mem_filter.mp (Finset.max'_mem
    ((Finset.range (d + 1)).filter fun k : ℕ => Ordinal.omega0 ^ (k : Ordinal.{u}) ∣ β) _)).2

theorem le_ordLvl_of_dvd (d : ℕ) {β : Ordinal.{u}} (hβ : β ≠ 0) {k : ℕ} (hk : k ≤ d)
    (hdvd : Ordinal.omega0 ^ (k : Ordinal.{u}) ∣ β) : k ≤ (ordLvl d β).1 := by
  classical
  dsimp only [ordLvl]
  simp only [hβ, ↓reduceDIte]
  exact Finset.le_max' _ k
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk), hdvd⟩)

theorem dvd_of_le_ordLvl (d : ℕ) {β : Ordinal.{u}} (hβ : β ≠ 0) {k : ℕ}
    (hk : k ≤ (ordLvl d β).1) : Ordinal.omega0 ^ (k : Ordinal.{u}) ∣ β := by
  obtain ⟨q, hq⟩ := ordLvl_dvd d hβ
  refine ⟨Ordinal.omega0 ^ (((ordLvl d β).1 - k : ℕ) : Ordinal.{u}) * q, ?_⟩
  rw [← mul_assoc, ← Ordinal.opow_add]
  have heq : (k : Ordinal.{u}) + (((ordLvl d β).1 - k : ℕ) : Ordinal.{u}) =
      ((ordLvl d β).1 : Ordinal.{u}) := by
    have : k + ((ordLvl d β).1 - k) = (ordLvl d β).1 := Nat.add_sub_of_le hk
    exact_mod_cast this
  rw [heq, ← hq]

theorem ordLvl_eq_iff_of_pos (d : ℕ) {β : Ordinal.{u}} (hβ : β ≠ 0) {k : ℕ} (hk : k ≤ d) :
    (ordLvl d β).1 = k ↔
      Ordinal.omega0 ^ (k : Ordinal.{u}) ∣ β ∧
        (k < d → ¬ Ordinal.omega0 ^ ((k + 1 : ℕ) : Ordinal.{u}) ∣ β) := by
  constructor
  · intro heq
    refine ⟨heq ▸ ordLvl_dvd d hβ, fun hklt hdvd => ?_⟩
    have hle := le_ordLvl_of_dvd d hβ (Nat.succ_le_of_lt hklt) hdvd
    omega
  · rintro ⟨hdvd, hnot⟩
    have h1 := le_ordLvl_of_dvd d hβ hk hdvd
    have h2 : (ordLvl d β).1 ≤ k := by
      by_contra hgt
      have hlt : k < (ordLvl d β).1 := not_le.mp hgt
      have hkd : k < d := lt_of_lt_of_le hlt (Nat.le_of_lt_succ (ordLvl d β).2)
      exact hnot hkd (dvd_of_le_ordLvl d hβ (Nat.succ_le_of_lt hlt))
    omega

theorem ordLvl_succ (d : ℕ) (β : Ordinal.{u}) : (ordLvl d (β + 1)).1 = 0 := by
  have hne : β + 1 ≠ 0 := (lt_of_le_of_lt zero_le (Order.lt_succ β)).ne'
  rw [ordLvl_eq_iff_of_pos d hne (Nat.zero_le d)]
  refine ⟨by simp, fun _ ⟨q, hq⟩ => ?_⟩
  rw [Nat.cast_one, Ordinal.opow_one] at hq
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [mul_zero] at hq; exact hne hq
  · have hlim : Order.IsSuccLimit (Ordinal.omega0 * q) := by
      by_cases hqlim : Order.IsSuccLimit q
      · exact Ordinal.isSuccLimit_mul_right Ordinal.omega0_pos hqlim
      · have hnot_pre : ¬ Order.IsSuccPrelimit q := fun hpre =>
          hqlim ⟨fun hmin => hq0 (le_antisymm (hmin zero_le) zero_le), hpre⟩
        rw [Order.not_isSuccPrelimit_iff] at hnot_pre
        rcases hnot_pre with ⟨q', hq'⟩
        have hqeq : q = q' + 1 := by rw [← Order.succ_eq_add_one, hq'.succ_eq]
        rw [hqeq, mul_add_one]
        exact Ordinal.isSuccLimit_add _ Ordinal.isSuccLimit_omega0
    rw [← hq] at hlim
    exact Order.not_isSuccLimit_succ β (by rwa [Order.succ_eq_add_one])

theorem omega0_dvd_of_isSuccLimit {β : Ordinal.{u}} (hβ : Order.IsSuccLimit β) :
    Ordinal.omega0 ∣ β := by
  rw [Ordinal.dvd_iff_mod_eq_zero]
  by_contra hne
  have hlt : β % Ordinal.omega0 < Ordinal.omega0 := Ordinal.mod_lt β Ordinal.omega0_ne_zero
  obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hlt
  have hn0 : n ≠ 0 := fun h0 => hne (by rw [hn, h0, Nat.cast_zero])
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hdiv := Ordinal.div_add_mod β Ordinal.omega0
  rw [hn, Nat.cast_succ, ← add_assoc] at hdiv
  rw [← hdiv] at hβ
  exact Order.not_isSuccLimit_succ (Ordinal.omega0 * (β / Ordinal.omega0) + m)
    (by rwa [Order.succ_eq_add_one])

/-- Characterization of the limit maximum of `ordLvl d` below any limit ordinal `β`. -/
theorem ordLvl_limit_spec (d : ℕ) (hd : 1 ≤ d) {β : Ordinal.{u}} (hβlim : Order.IsSuccLimit β) :
    ∃ l_max : Fin (d + 1),
      (ordLvl d β).1 = min d (l_max.1 + 1) ∧
      (∃ β₀ < β, ∀ ξ, β₀ < ξ → ξ < β → ordLvl d ξ ≤ l_max) ∧
      (∀ β' < β, ∃ ξ, β' < ξ ∧ ξ < β ∧ ordLvl d ξ = l_max) := by
  have hβne : β ≠ 0 := hβlim.bot_lt.ne'
  set k := (ordLvl d β).1
  have hk_le : k ≤ d := Nat.le_of_lt_succ (ordLvl d β).2
  have hk_pos : 1 ≤ k :=
    le_ordLvl_of_dvd d hβne hd (by simpa [Ordinal.opow_one] using omega0_dvd_of_isSuccLimit hβlim)
  obtain ⟨q, hq⟩ := ordLvl_dvd d hβne
  have hqne : q ≠ 0 := fun h0 => hβne (by rw [hq, h0, mul_zero])
  have hωk_pos : 0 < Ordinal.omega0 ^ (k : Ordinal.{u}) := Ordinal.opow_pos _ Ordinal.omega0_pos
  by_cases htop : k = d ∧ Order.IsSuccLimit q
  · obtain ⟨hkd, hqlim⟩ := htop
    refine ⟨⟨d, Nat.lt_succ_self d⟩, ?_, ⟨0, hβlim.bot_lt, fun ξ _ _ =>
        Nat.le_of_lt_succ (ordLvl d ξ).2⟩, ?_⟩
    · simp [hkd]
    · intro β' hβ'
      have hdiv : β' / Ordinal.omega0 ^ (k : Ordinal.{u}) < q :=
        (Ordinal.lt_mul_iff_div_lt hωk_pos.ne').mp (hq ▸ hβ')
      have hη : β' / Ordinal.omega0 ^ (k : Ordinal.{u}) + 1 < q := by
        rw [← Order.succ_eq_add_one]; exact hqlim.succ_lt hdiv
      set ξ := Ordinal.omega0 ^ (k : Ordinal.{u}) * (β' / Ordinal.omega0 ^ (k : Ordinal.{u}) + 1)
      have h1 : β' < ξ := by
        calc β' = Ordinal.omega0 ^ (k : Ordinal.{u}) * (β' / Ordinal.omega0 ^ (k : Ordinal.{u})) +
              β' % Ordinal.omega0 ^ (k : Ordinal.{u}) := (Ordinal.div_add_mod _ _).symm
          _ < Ordinal.omega0 ^ (k : Ordinal.{u}) * (β' / Ordinal.omega0 ^ (k : Ordinal.{u})) +
              Ordinal.omega0 ^ (k : Ordinal.{u}) :=
              add_lt_add_right (Ordinal.mod_lt _ hωk_pos.ne') _
          _ = ξ := (mul_add_one _ _).symm
      have h2 : ξ < β := by rw [hq]; exact mul_lt_mul_of_pos_left hη hωk_pos
      refine ⟨ξ, h1, h2, Fin.ext ?_⟩
      have hξne : ξ ≠ 0 := (lt_of_le_of_lt zero_le h1).ne'
      have hge := le_ordLvl_of_dvd d hξne le_rfl (hkd ▸ dvd_mul_right _ _)
      have hle := Nat.le_of_lt_succ (ordLvl d ξ).2
      dsimp only
      omega
  · have hq_notlim : ¬ Order.IsSuccLimit q := by
      intro hqlim
      have hkd : k < d := by
        rcases eq_or_lt_of_le hk_le with heq | hlt
        · exact absurd ⟨heq, hqlim⟩ htop
        · exact hlt
      obtain ⟨q', hq'⟩ := omega0_dvd_of_isSuccLimit hqlim
      have hdvd : Ordinal.omega0 ^ ((k + 1 : ℕ) : Ordinal.{u}) ∣ β := by
        refine ⟨q', ?_⟩
        rw [Nat.cast_add, Nat.cast_one, Ordinal.opow_add, Ordinal.opow_one, mul_assoc, ← hq', ← hq]
      have hle := le_ordLvl_of_dvd d hβne (Nat.succ_le_of_lt hkd) hdvd
      omega
    have hnot_pre : ¬ Order.IsSuccPrelimit q := fun hpre =>
      hq_notlim ⟨fun hmin => hqne (le_antisymm (hmin zero_le) zero_le), hpre⟩
    rw [Order.not_isSuccPrelimit_iff] at hnot_pre
    rcases hnot_pre with ⟨q', hq'⟩
    have hqeq : q = q' + 1 := by rw [← Order.succ_eq_add_one, hq'.succ_eq]
    set θ := Ordinal.omega0 ^ (k : Ordinal.{u}) * q'
    have hβ_split : β = θ + Ordinal.omega0 ^ (k : Ordinal.{u}) := by
      rw [hq, hqeq, mul_add_one]
    have hθ_lt : θ < β := by rw [hβ_split]; exact lt_add_of_pos_right θ hωk_pos
    have hkm1_lt : k - 1 < d + 1 := by omega
    refine ⟨⟨k - 1, hkm1_lt⟩, by dsimp only; omega, ⟨θ, hθ_lt, fun ξ hθξ hξβ => ?_⟩, ?_⟩
    · have hξne : ξ ≠ 0 := (lt_of_le_of_lt zero_le hθξ).ne'
      have hnot_dvd : ¬ Ordinal.omega0 ^ (k : Ordinal.{u}) ∣ ξ := by
        rw [Ordinal.dvd_iff_mod_eq_zero]
        have hρ_pos : 0 < ξ - θ := ord_sub_pos hθξ
        have hρ_lt : ξ - θ < Ordinal.omega0 ^ (k : Ordinal.{u}) :=
          lt_of_add_lt_add_left (by rw [Ordinal.add_sub_cancel_of_le hθξ.le, ← hβ_split]; exact hξβ)
        have hmod : ξ % Ordinal.omega0 ^ (k : Ordinal.{u}) = ξ - θ := by
          conv_lhs => rw [← Ordinal.add_sub_cancel_of_le hθξ.le]
          dsimp only [θ]
          rw [Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt hρ_lt]
        rw [hmod]
        exact hρ_pos.ne'
      have hlt_k : (ordLvl d ξ).1 < k := by
        by_contra hge
        exact hnot_dvd (dvd_of_le_ordLvl d hξne (not_lt.mp hge))
      change (ordLvl d ξ).1 ≤ k - 1
      omega
    · intro β' hβ'
      set b := max θ β'
      have hb_lt : b < β := max_lt hθ_lt hβ'
      have hθb : θ ≤ b := le_max_left θ β'
      set ρ := b - θ
      have hρ_lt : ρ < Ordinal.omega0 ^ (k : Ordinal.{u}) :=
        lt_of_add_lt_add_left (by rw [Ordinal.add_sub_cancel_of_le hθb, ← hβ_split]; exact hb_lt)
      have hωk_eq : Ordinal.omega0 ^ (k : Ordinal.{u}) =
          Ordinal.omega0 ^ ((k - 1 : ℕ) : Ordinal.{u}) * Ordinal.omega0 := by
        rw [← Ordinal.opow_add_one]; congr 1; norm_cast; omega
      have hωkm1_pos : 0 < Ordinal.omega0 ^ ((k - 1 : ℕ) : Ordinal.{u}) :=
        Ordinal.opow_pos _ Ordinal.omega0_pos
      have hdiv_lt : ρ / Ordinal.omega0 ^ ((k - 1 : ℕ) : Ordinal.{u}) < Ordinal.omega0 :=
        (Ordinal.lt_mul_iff_div_lt hωkm1_pos.ne').mp (hωk_eq ▸ hρ_lt)
      obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hdiv_lt
      set ξ := θ + Ordinal.omega0 ^ ((k - 1 : ℕ) : Ordinal.{u}) * ((n + 1 : ℕ) : Ordinal.{u})
      have hρ_lt_mul : ρ < Ordinal.omega0 ^ ((k - 1 : ℕ) : Ordinal.{u}) *
          ((n + 1 : ℕ) : Ordinal.{u}) := by
        calc ρ = Ordinal.omega0 ^ ((k - 1 : ℕ) : Ordinal.{u}) *
              (ρ / Ordinal.omega0 ^ ((k - 1 : ℕ) : Ordinal.{u})) +
              ρ % Ordinal.omega0 ^ ((k - 1 : ℕ) : Ordinal.{u}) := (Ordinal.div_add_mod _ _).symm
          _ < Ordinal.omega0 ^ ((k - 1 : ℕ) : Ordinal.{u}) * (n : Ordinal.{u}) +
              Ordinal.omega0 ^ ((k - 1 : ℕ) : Ordinal.{u}) := by
              rw [hn]; exact add_lt_add_right (Ordinal.mod_lt _ hωkm1_pos.ne') _
          _ = Ordinal.omega0 ^ ((k - 1 : ℕ) : Ordinal.{u}) * ((n + 1 : ℕ) : Ordinal.{u}) := by
              rw [Nat.cast_add, Nat.cast_one, mul_add_one]
      have hmul_lt : Ordinal.omega0 ^ ((k - 1 : ℕ) : Ordinal.{u}) * ((n + 1 : ℕ) : Ordinal.{u}) <
          Ordinal.omega0 ^ (k : Ordinal.{u}) := by
        rw [hωk_eq]
        exact mul_lt_mul_of_pos_left (Ordinal.natCast_lt_omega0 (n + 1)) hωkm1_pos
      have h1 : β' < ξ := by
        calc β' ≤ b := le_max_right θ β'
          _ = θ + ρ := (Ordinal.add_sub_cancel_of_le hθb).symm
          _ < ξ := add_lt_add_right hρ_lt_mul θ
      have h2 : ξ < β := by rw [hβ_split]; exact add_lt_add_right hmul_lt θ
      refine ⟨ξ, h1, h2, Fin.ext ?_⟩
      have hξne : ξ ≠ 0 := (lt_of_le_of_lt zero_le h1).ne'
      dsimp only
      rw [ordLvl_eq_iff_of_pos d hξne (by omega)]
      refine ⟨?_, fun _ hdvd => ?_⟩
      · refine ⟨Ordinal.omega0 * q' + ((n + 1 : ℕ) : Ordinal.{u}), ?_⟩
        dsimp only [ξ, θ]
        rw [mul_add, ← mul_assoc, ← hωk_eq]
      · have hnot_k : ¬ Ordinal.omega0 ^ (k : Ordinal.{u}) ∣ ξ := by
          rw [Ordinal.dvd_iff_mod_eq_zero]
          dsimp only [ξ, θ]
          rw [Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt hmul_lt]
          exact (mul_pos hωkm1_pos (by exact_mod_cast Nat.succ_pos n)).ne'
        have heq_k : ((k - 1 + 1 : ℕ) : Ordinal.{u}) = (k : Ordinal.{u}) := by
          congr 1; omega
        rw [heq_k] at hdvd
        exact hnot_k hdvd

/-- Deterministic `(d + 1)`-state automaton recognizing words of positive length divisible by `ω^d`
(`d ≥ 1`). -/
def multOmegaPowAutomaton (d : ℕ) (Γ : Type v) : OrdinalAutomaton (Fin (d + 1)) Γ where
  init := {⟨0, Nat.zero_lt_succ d⟩}
  accept := {⟨d, Nat.lt_succ_self d⟩}
  step := fun _ _ q' => q' = ⟨0, Nat.zero_lt_succ d⟩
  limStep := fun P q' =>
    P.Nonempty ∧ ∃ l_max : Fin (d + 1), l_max ∈ P ∧ (∀ p ∈ P, p ≤ l_max) ∧
      q' = ⟨min d (l_max.1 + 1), Nat.lt_succ_of_le (min_le_left _ _)⟩

theorem multOmegaPowAutomaton_accepts_iff {α : Ordinal.{u}} {d : ℕ} (hd : 1 ≤ d)
    (Γ : Type v) (w : Iio α → Γ) :
    (∃ q₀ ∈ (multOmegaPowAutomaton d Γ).init, ∃ qf ∈ (multOmegaPowAutomaton d Γ).accept,
        (multOmegaPowAutomaton d Γ).HasRun q₀ w qf) ↔
      0 < α ∧ Ordinal.omega0 ^ (d : Ordinal.{u}) ∣ α := by
  have hrun_ordLvl : (multOmegaPowAutomaton d Γ).IsRun w (fun t => ordLvl d t.1) := by
    refine (multOmegaPowAutomaton d Γ).isRun_iff.mpr ⟨fun β _ => Fin.ext (ordLvl_succ d β),
      fun β hβα hβlim => ?_⟩
    obtain ⟨l_max, hl_eq, ⟨β₀, hβ₀, hle⟩, hcof⟩ := ordLvl_limit_spec d hd hβlim
    refine ⟨limSet_nonempty_at (fun t => ordLvl d t.1) hβlim hβα, l_max, ?_, ?_, Fin.ext hl_eq⟩
    · rw [mem_limSet_iff]
      intro β' hβ'
      obtain ⟨ξ, h1, h2, hval⟩ := hcof β' hβ'
      exact ⟨ξ, h1, h2, h2.le.trans hβα, hval⟩
    · intro p hp
      obtain ⟨ξ, h1, h2, _, rfl⟩ := mem_limSet_iff.mp hp β₀ hβ₀
      exact hle ξ h1 h2
  have hrun_uniq : ∀ r : Iic α → Fin (d + 1),
      (multOmegaPowAutomaton d Γ).IsRun w r →
      r ⟨0, mem_Iic.mpr zero_le⟩ = ⟨0, Nat.zero_lt_succ d⟩ →
      ∀ β (h : β ≤ α), r ⟨β, mem_Iic.mpr h⟩ = ordLvl d β := by
    intro r hr hr0 β
    obtain ⟨hs, hl⟩ := (multOmegaPowAutomaton d Γ).isRun_iff.mp hr
    induction β using WellFoundedLT.induction with
    | ind β ih =>
      intro hβα
      rcases eq_or_ne β 0 with rfl | hne
      · exact hr0.trans (Fin.ext (ordLvl_zero d).symm)
      · by_cases hβlim : Order.IsSuccLimit β
        · obtain ⟨_, l_max, hl_in, hl_ub, hqeq⟩ := hl β hβα hβlim
          obtain ⟨l_max', hl_eq', ⟨β₀, hβ₀, hle'⟩, hcof'⟩ := ordLvl_limit_spec d hd hβlim
          have hl_eq_fin : l_max = l_max' := by
            apply le_antisymm
            · obtain ⟨ξ, h1, h2, hle, hval⟩ := mem_limSet_iff.mp hl_in β₀ hβ₀
              rw [← hval, ih ξ h2 hle]
              exact hle' ξ h1 h2
            · refine hl_ub l_max' ?_
              rw [mem_limSet_iff]
              intro β' hβ'
              obtain ⟨ξ, h1, h2, hval⟩ := hcof' β' hβ'
              exact ⟨ξ, h1, h2, h2.le.trans hβα, (ih ξ h2 (h2.le.trans hβα)).trans hval⟩
          rw [hqeq, hl_eq_fin]
          exact Fin.ext hl_eq'.symm
        · have hnot_pre : ¬ Order.IsSuccPrelimit β := fun hpre =>
            hβlim ⟨fun hmin => hne (le_antisymm (hmin zero_le) zero_le), hpre⟩
          rw [Order.not_isSuccPrelimit_iff] at hnot_pre
          rcases hnot_pre with ⟨γ, hγ⟩
          have hβeq : β = γ + 1 := by rw [← Order.succ_eq_add_one, hγ.succ_eq]
          have hγlt : γ < α := (by rw [hβeq]; exact Order.lt_succ γ : γ < β).trans_le hβα
          have hst := hs γ hγlt
          have hrβ : r ⟨β, mem_Iic.mpr hβα⟩ =
              r ⟨γ + 1, mem_Iic.mpr (Order.succ_le_of_lt hγlt)⟩ := by
            congr 1; ext; exact hβeq
          rw [hrβ, hst, hβeq]
          exact Fin.ext (ordLvl_succ d γ).symm
  constructor
  · rintro ⟨q₀, hq₀, qf, hqf, hrun⟩
    obtain ⟨r, hr, hr0, hrα⟩ := (multOmegaPowAutomaton d Γ).hasRun_iff.mp hrun
    have hq₀' : q₀ = ⟨0, Nat.zero_lt_succ d⟩ := hq₀
    have hqf' : qf = ⟨d, Nat.lt_succ_self d⟩ := hqf
    have heq : ordLvl d α = ⟨d, Nat.lt_succ_self d⟩ := by
      rw [← hrun_uniq r hr (hr0.trans hq₀') α le_rfl, hrα, hqf']
    have hαne : α ≠ 0 := by
      intro h0
      have h1 : (ordLvl d α).1 = d := congrArg Fin.val heq
      rw [h0, ordLvl_zero] at h1
      omega
    refine ⟨lt_of_le_of_ne zero_le hαne.symm, ?_⟩
    have := ordLvl_dvd d hαne
    rwa [congrArg Fin.val heq] at this
  · rintro ⟨hα0, hdvd⟩
    have hord : ordLvl d α = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext (by
      have h1 := le_ordLvl_of_dvd d hα0.ne' le_rfl hdvd
      have h2 := Nat.le_of_lt_succ (ordLvl d α).2
      dsimp only; omega)
    refine ⟨⟨0, Nat.zero_lt_succ d⟩, rfl, ⟨d, Nat.lt_succ_self d⟩, rfl,
      (multOmegaPowAutomaton d Γ).hasRun_iff.mpr ⟨fun t => ordLvl d t.1, hrun_ordLvl,
        Fin.ext (ordLvl_zero d), hord⟩⟩

/-- 2-state automaton accepting words of length exactly `1`. -/
def exactOneAutomaton (Γ : Type v) : OrdinalAutomaton (Fin 2) Γ where
  init := {0}
  accept := {1}
  step := fun q _ q' => q = 0 ∧ q' = 1
  limStep := fun _ _ => False

theorem exactOneAutomaton_accepts_iff {α : Ordinal.{u}} (Γ : Type v) (w : Iio α → Γ) :
    (∃ q₀ ∈ (exactOneAutomaton Γ).init, ∃ qf ∈ (exactOneAutomaton Γ).accept,
        (exactOneAutomaton Γ).HasRun q₀ w qf) ↔ α = 1 := by
  constructor
  · rintro ⟨q₀, hq₀, qf, hqf, hrun⟩
    obtain ⟨r, hr, hr0, hrα⟩ := (exactOneAutomaton Γ).hasRun_iff.mp hrun
    obtain ⟨hs, _⟩ := (exactOneAutomaton Γ).isRun_iff.mp hr
    have hq₀' : q₀ = 0 := hq₀
    have hqf' : qf = 1 := hqf
    rcases eq_or_ne α 0 with rfl | hne
    · have := hr0.symm.trans hrα
      rw [hq₀', hqf'] at this; exact absurd this (by decide)
    · have h1le : (1 : Ordinal.{u}) ≤ α := by
        have h : Order.succ (0 : Ordinal.{u}) ≤ α :=
          Order.succ_le_of_lt (lt_of_le_of_ne zero_le hne.symm)
        simpa [Order.succ_eq_add_one] using h
      by_contra hne1
      have h1lt : (1 : Ordinal.{u}) < α := lt_of_le_of_ne h1le (Ne.symm hne1)
      have hst0 := hs 0 (lt_of_le_of_ne zero_le hne.symm)
      have hst1 := hs 1 h1lt
      have hr1 : r ⟨1, mem_Iic.mpr h1le⟩ = 1 := by simpa using hst0.2
      rw [hr1] at hst1
      exact absurd hst1.1 (by decide)
  · rintro rfl
    refine ⟨0, rfl, 1, rfl, (exactOneAutomaton Γ).hasRun_iff.mpr
      ⟨fun t => if t.1 = 0 then 0 else 1, (exactOneAutomaton Γ).isRun_iff.mpr ⟨?_, ?_⟩,
        by simp, by simp⟩⟩
    · intro β hβ
      have hβ0 : β = 0 := le_antisymm (Order.lt_succ_iff.mp (by simpa using hβ)) zero_le
      subst hβ0; simp [exactOneAutomaton]
    · intro β hle hlim
      have h1le : (1 : Ordinal.{u}) ≤ β := by
        have h : Order.succ (0 : Ordinal.{u}) ≤ β := Order.succ_le_of_lt hlim.bot_lt
        simpa [Order.succ_eq_add_one] using h
      have hβ1 : β = 1 := le_antisymm hle h1le
      rw [hβ1] at hlim
      exact Order.not_isSuccLimit_succ (0 : Ordinal.{u}) (by rwa [Order.succ_eq_add_one, zero_add])

/-- `(k + 1)`-state deterministic automaton accepting words of length exactly `ω^k` (`k ≥ 1`). -/
def exactOmegaPowAutomaton (k : ℕ) (Γ : Type v) : OrdinalAutomaton (Fin (k + 1)) Γ where
  init := {⟨0, Nat.zero_lt_succ k⟩}
  accept := {⟨k, Nat.lt_succ_self k⟩}
  step := fun q _ q' => q.1 < k ∧ q' = ⟨0, Nat.zero_lt_succ k⟩
  limStep := fun P q' =>
    P.Nonempty ∧ (∀ p ∈ P, p.1 < k) ∧
    ∃ l_max : Fin (k + 1), l_max ∈ P ∧ (∀ p ∈ P, p ≤ l_max) ∧
      q' = ⟨min k (l_max.1 + 1), Nat.lt_succ_of_le (min_le_left _ _)⟩

theorem exactOmegaPowAutomaton_accepts_iff {α : Ordinal.{u}} {k : ℕ} (hk : 1 ≤ k)
    (Γ : Type v) (w : Iio α → Γ) :
    (∃ q₀ ∈ (exactOmegaPowAutomaton k Γ).init, ∃ qf ∈ (exactOmegaPowAutomaton k Γ).accept,
        (exactOmegaPowAutomaton k Γ).HasRun q₀ w qf) ↔
      α = Ordinal.omega0 ^ (k : Ordinal.{u}) := by
  have hlt_ordLvl : ∀ ξ < Ordinal.omega0 ^ (k : Ordinal.{u}), (ordLvl k ξ).1 < k := by
    intro ξ hξ
    rcases eq_or_ne ξ 0 with rfl | hne
    · rw [ordLvl_zero]; exact hk
    · by_contra hge
      have hdvd := dvd_of_le_ordLvl k hne (not_lt.mp hge)
      obtain ⟨q, hq⟩ := hdvd
      rcases eq_or_ne q 0 with rfl | hq0
      · rw [mul_zero] at hq; exact hne hq
      · have h1le : (1 : Ordinal.{u}) ≤ q := by
          have h := Order.succ_le_of_lt (lt_of_le_of_ne zero_le hq0.symm)
          simpa [Order.succ_eq_add_one] using h
        have hle : Ordinal.omega0 ^ (k : Ordinal.{u}) ≤ ξ := by
          rw [hq]; simpa using mul_le_mul_right h1le (Ordinal.omega0 ^ (k : Ordinal.{u}))
        exact not_lt_of_ge hle hξ
  constructor
  · rintro ⟨q₀, hq₀, qf, hqf, hrun⟩
    obtain ⟨r, hr, hr0, hrα⟩ := (exactOmegaPowAutomaton k Γ).hasRun_iff.mp hrun
    obtain ⟨hs, hl⟩ := (exactOmegaPowAutomaton k Γ).isRun_iff.mp hr
    have hq₀' : q₀ = ⟨0, Nat.zero_lt_succ k⟩ := hq₀
    have hqf' : qf = ⟨k, Nat.lt_succ_self k⟩ := hqf
    have hval_eq : ∀ β (h : β ≤ α), r ⟨β, mem_Iic.mpr h⟩ = ordLvl k β := by
      intro β
      induction β using WellFoundedLT.induction with
      | ind β ih =>
        intro hβα
        rcases eq_or_ne β 0 with rfl | hne
        · exact (hr0.trans hq₀').trans (Fin.ext (ordLvl_zero k).symm)
        · by_cases hβlim : Order.IsSuccLimit β
          · obtain ⟨_, _, l_max, hl_in, hl_ub, hqeq⟩ := hl β hβα hβlim
            obtain ⟨l_max', hl_eq', ⟨β₀, hβ₀, hle'⟩, hcof'⟩ := ordLvl_limit_spec k hk hβlim
            have hl_eq_fin : l_max = l_max' := by
              apply le_antisymm
              · obtain ⟨ξ, h1, h2, hle, hval⟩ := mem_limSet_iff.mp hl_in β₀ hβ₀
                rw [← hval, ih ξ h2 hle]
                exact hle' ξ h1 h2
              · refine hl_ub l_max' ?_
                rw [mem_limSet_iff]
                intro β' hβ'
                obtain ⟨ξ, h1, h2, hval⟩ := hcof' β' hβ'
                exact ⟨ξ, h1, h2, h2.le.trans hβα, (ih ξ h2 (h2.le.trans hβα)).trans hval⟩
            rw [hqeq, hl_eq_fin]; exact Fin.ext hl_eq'.symm
          · have hnot_pre : ¬ Order.IsSuccPrelimit β := fun hpre =>
              hβlim ⟨fun hmin => hne (le_antisymm (hmin zero_le) zero_le), hpre⟩
            rw [Order.not_isSuccPrelimit_iff] at hnot_pre
            rcases hnot_pre with ⟨γ, hγ⟩
            have hβeq : β = γ + 1 := by rw [← Order.succ_eq_add_one, hγ.succ_eq]
            have hγlt : γ < α := (by rw [hβeq]; exact Order.lt_succ γ : γ < β).trans_le hβα
            have hst := (hs γ hγlt).2
            have hrβ : r ⟨β, mem_Iic.mpr hβα⟩ =
                r ⟨γ + 1, mem_Iic.mpr (Order.succ_le_of_lt hγlt)⟩ := by
              congr 1; ext; exact hβeq
            rw [hrβ, hst, hβeq]; exact Fin.ext (ordLvl_succ k γ).symm
    rcases lt_trichotomy α (Ordinal.omega0 ^ (k : Ordinal.{u})) with hlt | heq | hgt
    · have h1 := hval_eq α le_rfl
      rw [hrα, hqf'] at h1
      have h2 := hlt_ordLvl α hlt
      rw [← h1] at h2
      exact absurd h2 (lt_irrefl k)
    · exact heq
    · have hst := (hs (Ordinal.omega0 ^ (k : Ordinal.{u})) hgt).1
      rw [hval_eq _ hgt.le] at hst
      have hord : (ordLvl k (Ordinal.omega0 ^ (k : Ordinal.{u}))).1 = k := by
        have hne : Ordinal.omega0 ^ (k : Ordinal.{u}) ≠ 0 :=
          Ordinal.opow_ne_zero _ Ordinal.omega0_ne_zero
        have h1 := le_ordLvl_of_dvd k hne le_rfl dvd_rfl
        have h2 := Nat.le_of_lt_succ (ordLvl k (Ordinal.omega0 ^ (k : Ordinal.{u}))).2
        omega
      rw [hord] at hst
      exact absurd hst (lt_irrefl k)
  · rintro rfl
    have hord_eq : ordLvl k (Ordinal.omega0 ^ (k : Ordinal.{u})) = ⟨k, Nat.lt_succ_self k⟩ :=
      Fin.ext (by
        have hne : Ordinal.omega0 ^ (k : Ordinal.{u}) ≠ 0 :=
          Ordinal.opow_ne_zero _ Ordinal.omega0_ne_zero
        have h1 := le_ordLvl_of_dvd k hne le_rfl dvd_rfl
        have h2 := Nat.le_of_lt_succ (ordLvl k (Ordinal.omega0 ^ (k : Ordinal.{u}))).2
        dsimp only; omega)
    refine ⟨⟨0, Nat.zero_lt_succ k⟩, rfl, ⟨k, Nat.lt_succ_self k⟩, rfl,
      (exactOmegaPowAutomaton k Γ).hasRun_iff.mpr ⟨fun t => ordLvl k t.1,
        (exactOmegaPowAutomaton k Γ).isRun_iff.mpr ⟨?_, ?_⟩,
        Fin.ext (ordLvl_zero k), hord_eq⟩⟩
    · intro β hβ
      exact ⟨hlt_ordLvl β hβ, Fin.ext (ordLvl_succ k β)⟩
    · intro β hβα hβlim
      obtain ⟨l_max, hl_eq, ⟨β₀, hβ₀, hle⟩, hcof⟩ := ordLvl_limit_spec k hk hβlim
      refine ⟨limSet_nonempty_at (fun t => ordLvl k t.1) hβlim hβα, ?_,
        l_max, ?_, ?_, Fin.ext hl_eq⟩
      · intro p hp
        obtain ⟨ξ, _, h2, _, rfl⟩ := mem_limSet_iff.mp hp 0 hβlim.bot_lt
        exact hlt_ordLvl ξ (h2.trans_le hβα)
      · rw [mem_limSet_iff]
        intro β' hβ'
        obtain ⟨ξ, h1, h2, hval⟩ := hcof β' hβ'
        exact ⟨ξ, h1, h2, h2.le.trans hβα, hval⟩
      · intro p hp
        obtain ⟨ξ, h1, h2, _, rfl⟩ := mem_limSet_iff.mp hp β₀ hβ₀
        exact hle ξ h1 h2

private theorem exists_exactSmallOrd_lt_omegaPow (Γ : Type v) :
    ∀ d : ℕ, ∀ ρ : Ordinal.{u}, 0 < ρ → ρ < Ordinal.omega0 ^ (d : Ordinal.{u}) →
      ∃ (Q : Type) (_ : Fintype Q) (A : OrdinalAutomaton Q Γ),
        ∀ (α : Ordinal.{u}) (w : Iio α → Γ),
          (∃ q₀ ∈ A.init, ∃ qf ∈ A.accept, A.HasRun q₀ w qf) ↔ α = ρ := by
  intro d
  induction d with
  | zero =>
    intro ρ hρ0 hρ1
    rw [Nat.cast_zero, Ordinal.opow_zero] at hρ1
    have hle : (1 : Ordinal.{u}) ≤ ρ := by
      have h := Order.succ_le_of_lt hρ0; simpa [Order.succ_eq_add_one] using h
    exact absurd (hle.trans_lt hρ1) (lt_irrefl _)
  | succ d ih =>
    have hmul_atom : ∀ (m : ℕ), 1 ≤ m →
        ∃ (Q : Type) (_ : Fintype Q) (A : OrdinalAutomaton Q Γ),
          ∀ (α : Ordinal.{u}) (w : Iio α → Γ),
            (∃ q₀ ∈ A.init, ∃ qf ∈ A.accept, A.HasRun q₀ w qf) ↔
              α = Ordinal.omega0 ^ (d : Ordinal.{u}) * (m : Ordinal.{u}) := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ihm =>
        have hatom : ∃ (Q : Type) (_ : Fintype Q) (A : OrdinalAutomaton Q Γ),
            ∀ (α : Ordinal.{u}) (w : Iio α → Γ),
              (∃ q₀ ∈ A.init, ∃ qf ∈ A.accept, A.HasRun q₀ w qf) ↔
                α = Ordinal.omega0 ^ (d : Ordinal.{u}) := by
          cases d with
          | zero =>
            exact ⟨Fin 2, inferInstance, exactOneAutomaton Γ, fun α w => by
              simpa using exactOneAutomaton_accepts_iff Γ w⟩
          | succ d' =>
            exact ⟨Fin (d' + 2), inferInstance, exactOmegaPowAutomaton (d' + 1) Γ, fun α w =>
              exactOmegaPowAutomaton_accepts_iff (Nat.succ_pos d') Γ w⟩
        cases m with
        | zero =>
          obtain ⟨Q, hQ, A, hA⟩ := hatom
          exact ⟨Q, hQ, A, fun α w => by simpa using hA α w⟩
        | succ m' =>
          obtain ⟨Q₁, hQ₁, A₁, hA₁⟩ := ihm (Nat.succ_pos m')
          obtain ⟨Q₂, hQ₂, A₂, hA₂⟩ := hatom
          refine ⟨Q₁ ⊕ Q₂, inferInstance, concatAutomaton A₁ A₂, fun α w => ?_⟩
          rw [concatAutomaton_accepts_iff A₁ A₂ w]
          constructor
          · rintro ⟨β, _, hβα, h1, h2⟩
            have hβ_eq : β = Ordinal.omega0 ^ (d : Ordinal.{u}) * ((m' + 1 : ℕ) : Ordinal.{u}) := by
              have := (hA₁ (β - 0) _).mp h1
              rwa [Ordinal.sub_zero] at this
            have hsub_eq : α - β = Ordinal.omega0 ^ (d : Ordinal.{u}) := (hA₂ (α - β) _).mp h2
            calc α = β + (α - β) := (Ordinal.add_sub_cancel_of_le hβα).symm
              _ = Ordinal.omega0 ^ (d : Ordinal.{u}) * ((m' + 1 : ℕ) : Ordinal.{u}) +
                    Ordinal.omega0 ^ (d : Ordinal.{u}) := by rw [hsub_eq, hβ_eq]
              _ = Ordinal.omega0 ^ (d : Ordinal.{u}) * ((m' + 2 : ℕ) : Ordinal.{u}) := by
                  rw [show ((m' + 2 : ℕ) : Ordinal.{u}) = ((m' + 1 : ℕ) : Ordinal.{u}) + 1 by
                    norm_cast, mul_add_one]
          · intro hαeq; subst hαeq
            set β := Ordinal.omega0 ^ (d : Ordinal.{u}) * ((m' + 1 : ℕ) : Ordinal.{u})
            have hβ0 : 0 < β := mul_pos (Ordinal.opow_pos _ Ordinal.omega0_pos)
              (by exact_mod_cast Nat.succ_pos m')
            have hsplit : Ordinal.omega0 ^ (d : Ordinal.{u}) * ((m' + 2 : ℕ) : Ordinal.{u}) =
                β + Ordinal.omega0 ^ (d : Ordinal.{u}) := by
              rw [show ((m' + 2 : ℕ) : Ordinal.{u}) = ((m' + 1 : ℕ) : Ordinal.{u}) + 1 by
                norm_cast, mul_add_one]
            have hβα : β ≤ Ordinal.omega0 ^ (d : Ordinal.{u}) * ((m' + 2 : ℕ) : Ordinal.{u}) := by
              rw [hsplit]; exact ord_le_add_right _ _
            refine ⟨β, hβ0, hβα, (hA₁ (β - 0) _).mpr (by rw [Ordinal.sub_zero]),
              (hA₂ _ _).mpr (by rw [hsplit, Ordinal.add_sub_cancel])⟩
    intro ρ hρ0 hρlt
    have hωd_pos : 0 < Ordinal.omega0 ^ (d : Ordinal.{u}) := Ordinal.opow_pos _ Ordinal.omega0_pos
    have hωsucc : Ordinal.omega0 ^ ((d + 1 : ℕ) : Ordinal.{u}) =
        Ordinal.omega0 ^ (d : Ordinal.{u}) * Ordinal.omega0 := by
      rw [Nat.cast_add, Nat.cast_one, Ordinal.opow_add, Ordinal.opow_one]
    have hdiv_lt : ρ / Ordinal.omega0 ^ (d : Ordinal.{u}) < Ordinal.omega0 :=
      (Ordinal.lt_mul_iff_div_lt hωd_pos.ne').mp (hωsucc ▸ hρlt)
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hdiv_lt
    set r := ρ % Ordinal.omega0 ^ (d : Ordinal.{u})
    have hr_lt : r < Ordinal.omega0 ^ (d : Ordinal.{u}) := Ordinal.mod_lt ρ hωd_pos.ne'
    have hρ_eq : Ordinal.omega0 ^ (d : Ordinal.{u}) * (n : Ordinal.{u}) + r = ρ := by
      rw [← hn]; exact Ordinal.div_add_mod ρ (Ordinal.omega0 ^ (d : Ordinal.{u}))
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [Nat.cast_zero, mul_zero, zero_add] at hρ_eq
      exact ih ρ hρ0 (hρ_eq ▸ hr_lt)
    · rcases eq_or_ne r 0 with hr0 | hrne
      · rw [hr0, add_zero] at hρ_eq
        obtain ⟨Q, hQ, A, hA⟩ := hmul_atom n (Nat.pos_of_ne_zero hn0)
        exact ⟨Q, hQ, A, fun α w => by rw [← hρ_eq]; exact hA α w⟩
      · obtain ⟨Q₁, hQ₁, A₁, hA₁⟩ := hmul_atom n (Nat.pos_of_ne_zero hn0)
        obtain ⟨Q₂, hQ₂, A₂, hA₂⟩ := ih r (lt_of_le_of_ne zero_le hrne.symm) hr_lt
        refine ⟨Q₁ ⊕ Q₂, inferInstance, concatAutomaton A₁ A₂, fun α w => ?_⟩
        rw [concatAutomaton_accepts_iff A₁ A₂ w]
        constructor
        · rintro ⟨β, _, hβα, h1, h2⟩
          have hβ_eq : β = Ordinal.omega0 ^ (d : Ordinal.{u}) * (n : Ordinal.{u}) := by
            have := (hA₁ (β - 0) _).mp h1; rwa [Ordinal.sub_zero] at this
          have hsub_eq : α - β = r := (hA₂ (α - β) _).mp h2
          calc α = β + (α - β) := (Ordinal.add_sub_cancel_of_le hβα).symm
            _ = Ordinal.omega0 ^ (d : Ordinal.{u}) * (n : Ordinal.{u}) + r := by rw [hsub_eq, hβ_eq]
            _ = ρ := hρ_eq
        · intro hαeq
          set β := Ordinal.omega0 ^ (d : Ordinal.{u}) * (n : Ordinal.{u})
          have hβ0 : 0 < β := mul_pos hωd_pos (by exact_mod_cast Nat.pos_of_ne_zero hn0)
          have hβα : β ≤ α := by rw [hαeq, ← hρ_eq]; exact ord_le_add_right β r
          refine ⟨β, hβ0, hβα, (hA₁ (β - 0) _).mpr (by rw [Ordinal.sub_zero]),
            (hA₂ _ _).mpr (by rw [hαeq, ← hρ_eq, Ordinal.add_sub_cancel])⟩

/-- Every positive ordinal `ρ < ω^ω` has a finite-state automaton accepting a word of length `α`
if and only if `α = ρ`. -/
theorem exists_exactSmallOrd_automaton (Γ : Type v) {ρ : Ordinal.{u}}
    (hρ0 : 0 < ρ) (hρ : ρ < Ordinal.omega0 ^ Ordinal.omega0) :
    ∃ (Q : Type) (_ : Fintype Q) (A : OrdinalAutomaton Q Γ),
      ∀ (α : Ordinal.{u}) (w : Iio α → Γ),
        (∃ q₀ ∈ A.init, ∃ qf ∈ A.accept, A.HasRun q₀ w qf) ↔ α = ρ := by
  have hlog : Ordinal.log Ordinal.omega0 ρ < Ordinal.omega0 :=
    (Ordinal.lt_opow_iff_log_lt Ordinal.one_lt_omega0 hρ0.ne').mp hρ
  obtain ⟨d, hd⟩ := Ordinal.lt_omega0.mp hlog
  have hρ_lt : ρ < Ordinal.omega0 ^ ((d + 1 : ℕ) : Ordinal.{u}) := by
    rw [Ordinal.lt_opow_iff_log_lt Ordinal.one_lt_omega0 hρ0.ne', hd]
    exact_mod_cast Nat.lt_succ_self d
  exact exists_exactSmallOrd_lt_omegaPow Γ (d + 1) ρ hρ0 hρ_lt

end

end Papers.arxiv_1410_5197
