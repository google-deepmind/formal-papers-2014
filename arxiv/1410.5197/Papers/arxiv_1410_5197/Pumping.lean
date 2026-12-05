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

public import Papers.arxiv_1410_5197.RunConcat

import Mathlib.Data.Finset.Max
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.Ordinal.Principal

/-!
# Pumping Lemmas for Ordinal Automata (Propositions 3.6 and 3.7 of [HuKaSchl14])

Unconditional proofs under standard Lean axioms of the two constant-word pumping lemmas cited in
Section 3 (`prop:PumpingLemma` and `prop:PumpingLemmaUnc`, `main.tex:560-579`):

- `pumpingLemma_countable`: for `α ≥ 1` of countable cofinality and `|Q| ≤ m`,
  `A.HasRun s₀ (constWord (ω^m) σ) s₁ ↔ A.HasRun s₀ (constWord (ω^m * α) σ) s₁`.
- `pumpingLemma_uncountable`: for `α` of uncountable cofinality and finite `Q`,
  `A.HasRun s₀ (constWord ω₁ σ) s₁ ↔ A.HasRun s₀ (constWord α σ) s₁`.
-/

namespace Papers.arxiv_1410_5197

open Ordinal Cardinal Set

universe u v w

public section

private theorem isSuccLimit_omegaPow_succ (k : ℕ) :
    Order.IsSuccLimit (Ordinal.omega0 ^ ((k + 1 : ℕ) : Ordinal.{u})) := by
  have h1 : Ordinal.omega0 ^ ((k + 1 : ℕ) : Ordinal.{u}) =
      Ordinal.omega0 ^ (k : Ordinal.{u}) * Ordinal.omega0 := by
    rw [Nat.cast_add, Nat.cast_one, Ordinal.opow_add, Ordinal.opow_one]
  rw [h1]
  exact Ordinal.isSuccLimit_mul_right (Ordinal.opow_pos _ Ordinal.omega0_pos)
    Ordinal.isSuccLimit_omega0

private theorem isSuccLimit_omegaPow_of_pos {k : ℕ} (hk : 0 < k) :
    Order.IsSuccLimit (Ordinal.omega0 ^ (k : Ordinal.{u})) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact isSuccLimit_omegaPow_succ j

private theorem isSuccLimit_mul_left_of_pos {a b : Ordinal.{u}}
    (ha : Order.IsSuccLimit a) (hb : 0 < b) : Order.IsSuccLimit (a * b) := by
  by_cases hblim : Order.IsSuccLimit b
  · exact Ordinal.isSuccLimit_mul_right ha.bot_lt hblim
  · have hnot_pre : ¬ Order.IsSuccPrelimit b := fun hpre =>
      hblim ⟨fun hmin => hb.ne' (le_antisymm (hmin zero_le) zero_le), hpre⟩
    rw [Order.not_isSuccPrelimit_iff] at hnot_pre
    rcases hnot_pre with ⟨b', hb'⟩
    have hbeq : b = b' + 1 := by rw [← Order.succ_eq_add_one, hb'.succ_eq]
    rw [hbeq, mul_add_one]
    exact Ordinal.isSuccLimit_add _ ha

private theorem add_lt_omegaPow {k : ℕ} {a b : Ordinal.{u}}
    (ha : a < Ordinal.omega0 ^ (k : Ordinal.{u}))
    (hb : b < Ordinal.omega0 ^ (k : Ordinal.{u})) :
    a + b < Ordinal.omega0 ^ (k : Ordinal.{u}) :=
  Ordinal.isPrincipal_add_omega0_opow (k : Ordinal.{u}) ha hb

private theorem one_le_of_pos {a : Ordinal.{u}} (h : 0 < a) : (1 : Ordinal.{u}) ≤ a := by
  have h1 : Order.succ (0 : Ordinal.{u}) ≤ a := Order.succ_le_of_lt h
  simpa [Order.succ_eq_add_one] using h1

private theorem isSuccLimit_of_uncountable_cof {α : Ordinal.{u}}
    (hα : HasUncountableCofinality α) : Order.IsSuccLimit α :=
  Ordinal.one_lt_cof_iff.mp (Cardinal.one_lt_aleph0.trans (hasUncountableCofinality_iff.mp hα))

private theorem omegaPow_add_omegaPow_lt_succ (k : ℕ) :
    Ordinal.omega0 ^ (k : Ordinal.{u}) + Ordinal.omega0 ^ (k : Ordinal.{u}) <
      Ordinal.omega0 ^ ((k + 1 : ℕ) : Ordinal.{u}) := by
  have h1 : Ordinal.omega0 ^ (k : Ordinal.{u}) + Ordinal.omega0 ^ (k : Ordinal.{u}) =
      Ordinal.omega0 ^ (k : Ordinal.{u}) * (2 : Ordinal.{u}) := by
    have h2 : (2 : Ordinal.{u}) = 1 + 1 := by
      rw [← Nat.cast_two, show (2 : ℕ) = 1 + 1 from rfl, Nat.cast_add, Nat.cast_one]
    rw [h2, mul_add, mul_one]
  have h2 : Ordinal.omega0 ^ ((k + 1 : ℕ) : Ordinal.{u}) =
      Ordinal.omega0 ^ (k : Ordinal.{u}) * Ordinal.omega0 := by
    rw [Nat.cast_add, Nat.cast_one, Ordinal.opow_add, Ordinal.opow_one]
  rw [h1, h2]
  exact mul_lt_mul_of_pos_left (by exact_mod_cast Ordinal.natCast_lt_omega0 2)
    (Ordinal.opow_pos _ Ordinal.omega0_pos)

private theorem limSet_nonempty_of_finite {α : Ordinal.{u}} {Q : Type w} [Finite Q]
    (r : Iic α → Q) {β : Ordinal.{u}} (hβ : Order.IsSuccLimit β) (hβα : β ≤ α) :
    (limSet r β).Nonempty := by
  obtain ⟨β₀, hβ₀, htail⟩ := exists_tail_mem_limSet r hβ
  exact ⟨r ⟨β₀, mem_Iic.mpr (hβ₀.le.trans hβα)⟩,
    htail β₀ (hβ₀.le.trans hβα) le_rfl hβ₀⟩

private theorem limSet_subset_of_tail {α : Ordinal.{u}} {Q : Type w}
    (r : Iic α → Q) {β : Ordinal.{u}} (P : Set Q) {γ : Ordinal.{u}} (hγ : γ < β)
    (htail : ∀ ξ (h : ξ ≤ α), γ ≤ ξ → ξ < β → r ⟨ξ, mem_Iic.mpr h⟩ ∈ P) :
    limSet r β ⊆ P := by
  intro q hq
  obtain ⟨ξ, h1, h2, hle, rfl⟩ := mem_limSet_iff.mp hq γ hγ
  exact htail ξ hle h1.le h2

private theorem mul_iSup_eq {c : Ordinal.{u}} (hc : 0 < c) {η : ℕ → Ordinal.{u}} :
    (⨆ n : ℕ, c * η n) = c * (⨆ n : ℕ, η n) := by
  have hbdd1 : BddAbove (range fun n => c * η n) := Ordinal.bddAbove_of_small
  have hbdd2 : BddAbove (range η) := Ordinal.bddAbove_of_small
  apply le_antisymm
  · exact ciSup_le fun n => mul_le_mul_right (le_ciSup hbdd2 n) c
  · refine le_of_forall_lt fun ξ hξ => ?_
    have hdiv : ξ / c < ⨆ n : ℕ, η n := (Ordinal.lt_mul_iff_div_lt hc.ne').mp hξ
    have hex : ∃ n : ℕ, ξ / c < η n := by
      by_contra hnone; push Not at hnone
      exact not_lt_of_ge (ciSup_le hnone) hdiv
    rcases hex with ⟨n, hn⟩
    have h1 : ξ < c * η n := by
      have hdiv_eq := Ordinal.div_add_mod ξ c
      have hmod := Ordinal.mod_lt ξ hc.ne'
      calc ξ = c * (ξ / c) + ξ % c := hdiv_eq.symm
        _ < c * (ξ / c) + c := add_lt_add_right hmod _
        _ = c * (ξ / c + 1) := (mul_add_one c _).symm
        _ ≤ c * η n := mul_le_mul_right (Order.succ_le_of_lt hn) c
    exact h1.trans_le (le_ciSup hbdd1 n)

private theorem iSup_mul_nat_eq (δ : Ordinal.{u}) (hδ : 0 < δ) :
    (⨆ n : ℕ, δ * (n : Ordinal.{u})) = δ * Ordinal.omega0 := by
  have hsup : (⨆ n : ℕ, (n : Ordinal.{u})) = Ordinal.omega0 := by
    apply le_antisymm
    · exact ciSup_le fun n => (Ordinal.natCast_lt_omega0 n).le
    · refine le_of_forall_lt fun ξ hξ => ?_
      obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hξ
      exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self n)
        (le_ciSup (Ordinal.bddAbove_of_small (s := range (fun k : ℕ => (k : Ordinal.{u})))) (n + 1))
  rw [← hsup]
  exact mul_iSup_eq hδ

private theorem exists_cofinal_nat_seq {α : Ordinal.{u}}
    (hlim : Order.IsSuccLimit α) (hcnt : HasCountableCofinality α) :
    ∃ η : ℕ → Ordinal.{u}, η 0 = 0 ∧ StrictMono η ∧ (⨆ n : ℕ, η n) = α := by
  classical
  have hcof_eq : α.cof = ℵ₀ := by
    apply le_antisymm (hasCountableCofinality_iff.mp hcnt)
    exact Ordinal.aleph0_le_cof_iff.mpr (Ordinal.one_lt_cof_iff.mpr hlim)
  obtain ⟨s, hs_cof, hs_type⟩ := Ordinal.exists_ord_cof_eq (α := α.ToType)
  rw [Ordinal.cof_toType, hcof_eq, Cardinal.ord_aleph0] at hs_type
  have hs_card : #s = ℵ₀ := by
    have h := Ordinal.card_type ((· < ·) : s → s → Prop)
    have htype : Ordinal.type ((· < ·) : s → s → Prop) = Ordinal.omega0 := hs_type
    rw [htype, Ordinal.card_omega0] at h
    exact h.symm
  have : Countable s := Cardinal.mk_le_aleph0_iff.mp hs_card.le
  have : Nonempty s := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have : #s = 0 := Cardinal.mk_eq_zero s
    rw [hs_card] at this
    exact Cardinal.aleph0_ne_zero this
  obtain ⟨g, hg⟩ := exists_surjective_nat s
  let f : ℕ → Ordinal.{u} := fun n => ((g n).1.toOrd).1
  have hf_lt : ∀ n, f n < α := fun n => ((g n).1.toOrd).2
  have hf_cof : ∀ β < α, ∃ n, β ≤ f n := by
    intro β hβ
    let x : α.ToType := Ordinal.ToType.mk ⟨β, hβ⟩
    obtain ⟨y, hys, hxy⟩ := hs_cof x
    obtain ⟨n, hn⟩ := hg ⟨y, hys⟩
    refine ⟨n, ?_⟩
    have hgy : (g n).1 = y := congrArg Subtype.val hn
    have hle : x.toOrd ≤ (g n).1.toOrd := by
      rw [hgy]
      exact Ordinal.ToType.mk.symm.monotone hxy
    have hx : x.toOrd = ⟨β, hβ⟩ := Ordinal.ToType.mk.symm_apply_apply ⟨β, hβ⟩
    rw [hx] at hle
    exact hle
  let η : ℕ → Ordinal.{u} := Nat.rec 0 (fun n prev => max (prev + 1) (f n))
  have hη_step : ∀ n, η (n + 1) = max (η n + 1) (f n) := fun _ => rfl
  have hη_lt : ∀ n, η n < α := by
    intro n
    induction n with
    | zero => exact hlim.bot_lt
    | succ n ih =>
      rw [hη_step]
      exact max_lt (by rw [← Order.succ_eq_add_one]; exact hlim.succ_lt ih) (hf_lt n)
  have hη_mono : StrictMono η := strictMono_nat_of_lt_succ fun n => by
    rw [hη_step]
    exact lt_of_lt_of_le (Order.lt_succ (η n)) (le_max_left _ _)
  have hη_sup : (⨆ n : ℕ, η n) = α := by
    have hbdd : BddAbove (range η) := ⟨α, by rintro _ ⟨n, rfl⟩; exact (hη_lt n).le⟩
    apply le_antisymm
    · exact ciSup_le fun n => (hη_lt n).le
    · refine le_of_forall_lt fun β hβ => ?_
      obtain ⟨n, hn⟩ := hf_cof β hβ
      have h1 : β < η (n + 2) :=
        lt_of_le_of_lt (hn.trans (le_max_right _ _)) (hη_mono (Nat.lt_succ_self (n + 1)))
      exact h1.trans_le (le_ciSup hbdd (n + 2))
  exact ⟨η, rfl, hη_mono, hη_sup⟩

private theorem restrict_run_add_right {Q : Type w} {Γ : Type v} {A : OrdinalAutomaton Q Γ}
    {σ : Γ} {α β₀ δ : Ordinal.{u}} (hle : β₀ + δ ≤ α)
    {r : Iic α → Q} (hrun : A.IsRun (constWord α σ) r) :
    A.IsRun (constWord δ σ)
      (fun ξ : Iic δ => r ⟨β₀ + ξ.1, mem_Iic.mpr ((add_le_add_right ξ.2 β₀).trans hle)⟩) := by
  obtain ⟨hstep, hlim⟩ := A.isRun_iff.mp hrun
  refine A.isRun_iff.mpr ⟨?_, ?_⟩
  · intro ξ hξ
    have hlt : β₀ + ξ < α := (add_lt_add_right hξ β₀).trans_le hle
    have h := hstep (β₀ + ξ) hlt
    have hadd : β₀ + (ξ + 1) = (β₀ + ξ) + 1 := (add_assoc β₀ ξ 1).symm
    simpa [constWord_apply, hadd] using h
  · intro ξ hξ hξlim
    have hlim' : Order.IsSuccLimit (β₀ + ξ) := Ordinal.isSuccLimit_add β₀ hξlim
    have hle' : β₀ + ξ ≤ α := (add_le_add_right hξ β₀).trans hle
    have h := hlim (β₀ + ξ) hle' hlim'
    have heq : limSet r (β₀ + ξ) =
        limSet (fun t : Iic δ => r ⟨β₀ + t.1, mem_Iic.mpr ((add_le_add_right t.2 β₀).trans hle)⟩)
          ξ := by
      ext a; simp only [mem_limSet_iff]
      constructor
      · intro ha ξ' hξ'
        obtain ⟨β'', h1, h2, _, hval⟩ := ha (β₀ + ξ') (add_lt_add_right hξ' β₀)
        have hge : β₀ ≤ β'' := (ord_le_add_right β₀ ξ').trans h1.le
        have hsub1 : ξ' < β'' - β₀ :=
          lt_of_add_lt_add_left (by rw [Ordinal.add_sub_cancel_of_le hge]; exact h1)
        have hsub2 : β'' - β₀ < ξ :=
          lt_of_add_lt_add_left (by rw [Ordinal.add_sub_cancel_of_le hge]; exact h2)
        refine ⟨β'' - β₀, hsub1, hsub2, hsub2.le.trans hξ, ?_⟩
        convert hval using 2; ext; exact Ordinal.add_sub_cancel_of_le hge
      · intro ha β' hβ'
        by_cases hlt : β' < β₀
        · obtain ⟨ξ'', _, hξ''2, hle2, hval⟩ := ha 0 hξlim.bot_lt
          exact ⟨β₀ + ξ'', lt_of_lt_of_le hlt (ord_le_add_right β₀ ξ''),
            add_lt_add_right hξ''2 β₀, (add_le_add_right hle2 β₀).trans hle, hval⟩
        · have hge : β₀ ≤ β' := not_lt.mp hlt
          have hsub_lt : β' - β₀ < ξ :=
            lt_of_add_lt_add_left (by rw [Ordinal.add_sub_cancel_of_le hge]; exact hβ')
          obtain ⟨ξ'', h1, h2, hle2, hval⟩ := ha (β' - β₀) hsub_lt
          refine ⟨β₀ + ξ'', ?_, add_lt_add_right h2 β₀, (add_le_add_right hle2 β₀).trans hle, hval⟩
          calc β' = β₀ + (β' - β₀) := (Ordinal.add_sub_cancel_of_le hge).symm
            _ < β₀ + ξ'' := add_lt_add_right h1 β₀
    rwa [← heq]

/-- Builds a covering loop `q →^δ q` (`0 < δ < ω^k`) in `M = limSet r α` using any shrinking oracle
for sub-runs on `[β₀, α)`. -/
private theorem exists_covering_loop_of_limSet {Q : Type w} {Γ : Type v}
    {A : OrdinalAutomaton Q Γ} {σ : Γ} {α : Ordinal.{u}}
    (r : Iic α → Q)
    {M : Finset Q} (hM_eq : limSet r α = (M : Set Q))
    {β₀ : Ordinal.{u}} (hβ₀ : β₀ < α) {q : Q} (hqM : q ∈ M)
    {k : ℕ}
    (hshrink : ∀ γ₁ γ₂ (_ : β₀ ≤ γ₁) (h12 : γ₁ < γ₂) (h2 : γ₂ < α),
      ∃ δ : Ordinal.{u}, 0 < δ ∧ δ < Ordinal.omega0 ^ (k : Ordinal.{u}) ∧
        HasRunIn A (M : Set Q) σ δ (r ⟨γ₁, mem_Iic.mpr (h12.trans h2).le⟩)
          (r ⟨γ₂, mem_Iic.mpr h2.le⟩)) :
    ∃ (δ : Ordinal.{u}) (r_loop : Iic δ → Q),
      0 < δ ∧ δ < Ordinal.omega0 ^ (k : Ordinal.{u}) ∧
      A.IsRun (constWord δ σ) r_loop ∧
      r_loop ⟨0, mem_Iic.mpr zero_le⟩ = q ∧
      r_loop ⟨δ, mem_Iic.mpr le_rfl⟩ = q ∧
      (∀ ξ (h : ξ < δ), r_loop ⟨ξ, mem_Iic.mpr h.le⟩ ∈ (M : Set Q)) ∧
      (∀ m ∈ M, ∃ ξ, ∃ h : ξ < δ, r_loop ⟨ξ, mem_Iic.mpr h.le⟩ = m) := by
  have haux : ∀ (l : List Q), (∀ x ∈ l, x ∈ M) →
      ∀ γ₀ (_ : β₀ ≤ γ₀) (hγ₀_lt : γ₀ < α),
      ∃ (δ : Ordinal.{u}) (r_seg : Iic δ → Q),
        0 < δ ∧ δ < Ordinal.omega0 ^ (k : Ordinal.{u}) ∧
        A.IsRun (constWord δ σ) r_seg ∧
        r_seg ⟨0, mem_Iic.mpr zero_le⟩ = r ⟨γ₀, mem_Iic.mpr hγ₀_lt.le⟩ ∧
        r_seg ⟨δ, mem_Iic.mpr le_rfl⟩ = q ∧
        (∀ ξ, r_seg ξ ∈ (M : Set Q)) ∧
        (∀ x ∈ l, ∃ ξ, ∃ h : ξ < δ, r_seg ⟨ξ, mem_Iic.mpr h.le⟩ = x) := by
    intro l
    induction l with
    | nil =>
      intro _ γ₀ hγ₀_ge hγ₀_lt
      have hq_lim : q ∈ limSet r α := by rw [hM_eq]; exact hqM
      obtain ⟨γ₁, h1, h2, _, hr1⟩ := mem_limSet_iff.mp hq_lim γ₀ hγ₀_lt
      obtain ⟨δ, hδ0, hδlt, hrun_in⟩ := hshrink γ₀ γ₁ hγ₀_ge h1 h2
      obtain ⟨r_seg, hrun, h0, hend, hM⟩ := hasRunIn_iff.mp hrun_in
      exact ⟨δ, r_seg, hδ0, hδlt, hrun, h0, hend.trans hr1, hM, fun _ hx => by simp at hx⟩
    | cons x xs ih =>
      intro hl γ₀ hγ₀_ge hγ₀_lt
      have hxM : x ∈ M := hl x List.mem_cons_self
      have hx_lim : x ∈ limSet r α := by rw [hM_eq]; exact hxM
      obtain ⟨γ₁, h1, h2, _, hr1⟩ := mem_limSet_iff.mp hx_lim γ₀ hγ₀_lt
      obtain ⟨δ₁, hδ₁0, hδ₁lt, hrun_in₁⟩ := hshrink γ₀ γ₁ hγ₀_ge h1 h2
      obtain ⟨r₁, hrun₁, h0₁, hend₁, hM₁⟩ := hasRunIn_iff.mp hrun_in₁
      obtain ⟨δ₂, r₂, hδ₂0, hδ₂lt, hrun₂, h0₂, hend₂, hM₂, hcov₂⟩ :=
        ih (fun y hy => hl y (List.mem_cons_of_mem x hy)) γ₁ (hγ₀_ge.trans h1.le) h2
      obtain ⟨r_cat, hrun_cat, hcat_le, hcat_add⟩ :=
        concatConstRun hrun₁ hrun₂ (hend₁.trans h0₂.symm)
      refine ⟨δ₁ + δ₂, r_cat, lt_of_lt_of_le hδ₁0 (ord_le_add_right _ _),
        add_lt_omegaPow hδ₁lt hδ₂lt, hrun_cat,
        (hcat_le 0 zero_le).trans h0₁, (hcat_add δ₂ le_rfl).trans hend₂, ?_, ?_⟩
      · intro t
        by_cases hle : t.1 ≤ δ₁
        · have heq : r_cat t = r₁ ⟨t.1, hle⟩ := by convert hcat_le t.1 hle using 2
          rw [heq]; exact hM₁ _
        · have hgt : δ₁ < t.1 := not_le.mp hle
          have hsub : t.1 - δ₁ ≤ δ₂ := le_of_add_le_add_left
            (by rw [Ordinal.add_sub_cancel_of_le hgt.le]; exact t.2)
          have heq : r_cat t = r₂ ⟨t.1 - δ₁, hsub⟩ := by
            convert hcat_add (t.1 - δ₁) hsub using 2; ext
            exact (Ordinal.add_sub_cancel_of_le hgt.le).symm
          rw [heq]; exact hM₂ _
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hys
        · refine ⟨δ₁, lt_add_of_pos_right δ₁ hδ₂0, ?_⟩
          rw [hcat_le δ₁ le_rfl, hend₁, hr1]
        · obtain ⟨ξ, hξ, hval⟩ := hcov₂ y hys
          refine ⟨δ₁ + ξ, add_lt_add_right hξ δ₁, ?_⟩
          rw [hcat_add ξ hξ.le, hval]
  have hq_lim : q ∈ limSet r α := by rw [hM_eq]; exact hqM
  obtain ⟨γ₀, h01, h02, _, hr0⟩ := mem_limSet_iff.mp hq_lim β₀ hβ₀
  obtain ⟨δ, r_loop, hδ0, hδlt, hrun, h0, hend, hM, hcov⟩ :=
    haux M.toList (fun x hx => Finset.mem_toList.mp hx) γ₀ h01.le h02
  exact ⟨δ, r_loop, hδ0, hδlt, hrun, h0.trans hr0, hend,
    fun ξ h => hM ⟨ξ, mem_Iic.mpr h.le⟩,
    fun m hm => hcov m (Finset.mem_toList.mpr hm)⟩

/-- Repeating a covering loop `q →^δ q` in `M` `ω` times to close at `s₁` via `A.limStep M s₁`. -/
private theorem hasRunIn_repeat_omega_of_loop {Q : Type w} {Γ : Type v}
    {A : OrdinalAutomaton Q Γ} {σ : Γ} {P M : Set Q} (hMP : M ⊆ P)
    {δ : Ordinal.{u}} (hδ : 0 < δ) {q s₁ : Q} (hs₁P : s₁ ∈ P)
    {r_loop : Iic δ → Q} (hrun : A.IsRun (constWord δ σ) r_loop)
    (hr0 : r_loop ⟨0, mem_Iic.mpr zero_le⟩ = q)
    (hrδ : r_loop ⟨δ, mem_Iic.mpr le_rfl⟩ = q)
    (himg_sub : ∀ ξ (h : ξ < δ), r_loop ⟨ξ, mem_Iic.mpr h.le⟩ ∈ M)
    (himg_cov : ∀ m ∈ M, ∃ ξ, ∃ h : ξ < δ, r_loop ⟨ξ, mem_Iic.mpr h.le⟩ = m)
    (hlim_end : A.limStep M s₁) :
    HasRunIn A P σ (δ * Ordinal.omega0) q s₁ := by
  let γ : ℕ → Ordinal.{u} := fun n => δ * (n : Ordinal.{u})
  have hγ0 : γ 0 = 0 := by simp [γ]
  have hγ_mono : StrictMono γ := fun a b hab =>
    mul_lt_mul_of_pos_left (by exact_mod_cast hab) hδ
  have hγ_diff : ∀ n : ℕ, γ (n + 1) - γ n = δ := fun n => by
    dsimp [γ]
    rw [Nat.cast_add, Nat.cast_one, mul_add_one, Ordinal.add_sub_cancel]
  let r_seg : ∀ n : ℕ, Iic (γ (n + 1) - γ n) → Q := fun n ξ =>
    r_loop ⟨ξ.1, mem_Iic.mpr (by rw [← hγ_diff n]; exact ξ.2)⟩
  have hrun_seg : ∀ n, A.IsRun (constWord (γ (n + 1) - γ n) σ) (r_seg n) := fun n => by
    rw [A.isRun_iff]
    obtain ⟨hs, hl⟩ := A.isRun_iff.mp hrun
    refine ⟨fun β hβ => ?_, fun β hβ hβlim => ?_⟩
    · have hβ' : β < δ := by rwa [← hγ_diff n]
      simpa [r_seg, constWord_apply] using hs β hβ'
    · have hβ' : β ≤ δ := by rwa [← hγ_diff n]
      have hls : limSet (r_seg n) β = limSet r_loop β := by
        ext x; simp only [mem_limSet_iff]
        constructor <;> intro hx β' hβ' <;>
          obtain ⟨ζ, h1, h2, h3, hval⟩ := hx β' hβ'
        · exact ⟨ζ, h1, h2, by rwa [← hγ_diff n], hval⟩
        · exact ⟨ζ, h1, h2, by rwa [hγ_diff n], hval⟩
      rw [hls]; exact hl β hβ' hβlim
  have hlim_set :
      {x | ∀ N : ℕ, ∃ n ≥ N, ∃ ξ, ∃ h : ξ < γ (n + 1) - γ n,
        r_seg n ⟨ξ, mem_Iic.mpr h.le⟩ = x} = M := by
    ext x; rw [mem_ofPred_eq]; constructor
    · intro hx
      obtain ⟨n, _, ξ, hξ, rfl⟩ := hx 0
      exact himg_sub ξ (by rwa [← hγ_diff n])
    · intro hx N
      obtain ⟨ξ, hξ, rfl⟩ := himg_cov x hx
      exact ⟨N, le_rfl, ξ, by rwa [hγ_diff N], rfl⟩
  obtain ⟨R, hRrun, hR0, hRend, hRimg, _⟩ := hasRun_iSup_nat (q := fun _ => q)
    hγ0 hγ_mono hrun_seg (fun n => by simpa [r_seg] using hr0)
    (fun n => by
      change r_loop ⟨γ (n + 1) - γ n, _⟩ = q
      convert hrδ using 2; ext; exact hγ_diff n)
    (by rw [hlim_set]; exact hlim_end)
  have hres : HasRunIn A P σ (⨆ n : ℕ, γ n) q s₁ := hasRunIn_iff.mpr ⟨R, hRrun, hR0, hRend,
    fun t => by
      rcases eq_or_lt_of_le (mem_Iic.mp t.2) with heq | hlt
      · have : R t = s₁ := by convert hRend using 2; ext; exact heq
        rw [this]; exact hs₁P
      · obtain ⟨n, ζ, hζ, hval⟩ := hRimg t.1 hlt
        have heq : R t = r_seg n ⟨ζ, mem_Iic.mpr hζ.le⟩ := hval
        rw [heq]
        exact hMP (himg_sub ζ (by rwa [← hγ_diff n]))⟩
  rwa [iSup_mul_nat_eq δ hδ] at hres

/-- **Short Run Theorem**: every positive-length constant-word run inside a state set `P` of size
at most `k` can be compressed to a positive-length run inside `P` of length `< ω^k`. -/
theorem exists_short_run_lt_omegaPow {Q : Type w} {Γ : Type v} [Finite Q]
    (A : OrdinalAutomaton Q Γ) (σ : Γ) :
    ∀ (k : ℕ) (P : Finset Q), P.card ≤ k →
      ∀ {β : Ordinal.{u}}, 0 < β → ∀ {s₀ s₁ : Q},
        HasRunIn A (P : Set Q) σ β s₀ s₁ →
          ∃ δ : Ordinal.{u}, 0 < δ ∧ δ < Ordinal.omega0 ^ (k : Ordinal.{u}) ∧
            HasRunIn A (P : Set Q) σ δ s₀ s₁ := by
  classical
  intro k
  induction k with
  | zero =>
    intro P hP β _ s₀ s₁ hrun_β
    obtain ⟨r, _, _, _, hrP⟩ := hasRunIn_iff.mp hrun_β
    have hP0 : P = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hP)
    have h0 := hrP ⟨0, mem_Iic.mpr zero_le⟩
    rw [hP0, Finset.coe_empty] at h0
    exact False.elim h0
  | succ k ih =>
    intro P hP β hβ0 s₀ s₁ hrun_β
    cases k with
    | zero =>
      obtain ⟨r, hrun, hr0, hrβ, hrP⟩ := hasRunIn_iff.mp hrun_β
      have h1le : (1 : Ordinal.{u}) ≤ β := one_le_of_pos hβ0
      have hs0P : s₀ ∈ P := hr0 ▸ hrP ⟨0, mem_Iic.mpr zero_le⟩
      have hcard1 : ∀ x ∈ P, x = s₀ := fun x hx => by
        by_contra hne
        have hsub : ({x, s₀} : Finset Q) ⊆ P := by
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl <;> assumption
        have h2 : 2 ≤ P.card := by
          have := Finset.card_le_card hsub
          rw [Finset.card_pair hne] at this; exact this
        omega
      have hs1_eq : s₁ = s₀ := hcard1 s₁ (hrβ ▸ hrP ⟨β, mem_Iic.mpr le_rfl⟩)
      have hr1_eq : r ⟨1, mem_Iic.mpr h1le⟩ = s₀ := hcard1 _ (hrP ⟨1, mem_Iic.mpr h1le⟩)
      have hstep0 : A.step s₀ σ s₀ := by
        have h := (A.isRun_iff.mp hrun).1 0 hβ0
        rw [constWord_apply, hr0] at h
        have heq : r ⟨0 + 1, mem_Iic.mpr (Order.succ_le_of_lt hβ0)⟩ = s₀ := by
          simpa using hr1_eq
        rwa [heq] at h
      refine ⟨1, zero_lt_one, by simp,
        hasRunIn_iff.mpr ⟨fun _ => s₀, A.isRun_iff.mpr ⟨?_, ?_⟩, rfl, hs1_eq.symm, fun _ => hs0P⟩⟩
      · intro ξ _; rw [constWord_apply]; exact hstep0
      · intro ξ hle hlim
        have hlt1 : 0 < ξ := hlim.bot_lt
        have hle1 : (1 : Ordinal.{u}) ≤ ξ := one_le_of_pos hlt1
        have hξ1 : ξ = 1 := le_antisymm hle hle1
        rw [hξ1] at hlim
        exact False.elim (Order.not_isSuccLimit_succ (0 : Ordinal.{u})
          (by rwa [Order.succ_eq_add_one, zero_add]))
    | succ k' =>
      set m := k' + 1
      have hm_pos : 0 < m := Nat.succ_pos k'
      let S : Set Ordinal.{u} := {γ | 0 < γ ∧ HasRunIn A (P : Set Q) σ γ s₀ s₁}
      have hSne : S.Nonempty := ⟨β, hβ0, hrun_β⟩
      let β_min := WellFoundedLT.min S hSne
      have hmin_mem : β_min ∈ S := wellFounded_lt.min_mem S hSne
      have hmin_le : ∀ γ ∈ S, β_min ≤ γ := fun _ hγ => WellFoundedLT.min_le hγ
      obtain ⟨hβmin_pos, hmin_run⟩ := hmin_mem
      obtain ⟨r, hrun, hr0, hr_end, hrP⟩ := hasRunIn_iff.mp hmin_run
      have hlt_bound : β_min < Ordinal.omega0 ^ ((m + 1 : ℕ) : Ordinal.{u}) := by
        have hs1P : s₁ ∈ P := hr_end ▸ hrP ⟨β_min, mem_Iic.mpr le_rfl⟩
        let P' := P.erase s₁
        have hP'_card : P'.card ≤ m := by
          have h1 : P'.card = P.card - 1 := Finset.card_erase_of_mem hs1P
          omega
        have havoid : ∀ ξ (h0 : 0 < ξ) (hlt : ξ < β_min),
            r ⟨ξ, mem_Iic.mpr hlt.le⟩ ∈ (P' : Set Q) := by
          intro ξ h0 hlt
          rw [Finset.coe_erase, Set.mem_sdiff, Set.mem_singleton_iff]
          refine ⟨hrP _, fun heq => ?_⟩
          have hsub : HasRunIn A (P : Set Q) σ ξ s₀ s₁ := by
            have h := hasRunIn_slice zero_le hlt.le hrun (fun _ _ _ _ => hrP _)
            rw [Ordinal.sub_zero, hr0, heq] at h
            exact h
          exact not_lt_of_ge (hmin_le ξ ⟨h0, hsub⟩) hlt
        have h1_lt_ω : (1 : Ordinal.{u}) < Ordinal.omega0 ^ (m : Ordinal.{u}) := by
          calc (1 : Ordinal.{u}) < Ordinal.omega0 := by exact_mod_cast Ordinal.natCast_lt_omega0 1
            _ = Ordinal.omega0 ^ (1 : Ordinal.{u}) := (Ordinal.opow_one _).symm
            _ ≤ Ordinal.omega0 ^ (m : Ordinal.{u}) :=
              Ordinal.opow_le_opow_right Ordinal.omega0_pos (by exact_mod_cast hm_pos)
        have hωm_lt : Ordinal.omega0 ^ (m : Ordinal.{u}) <
            Ordinal.omega0 ^ ((m + 1 : ℕ) : Ordinal.{u}) :=
          (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr
            (by exact_mod_cast Nat.lt_succ_self m)
        have hstep_run : ∀ γ (hγ : γ < β_min),
            HasRunIn A (P : Set Q) σ (1 : Ordinal.{u}) (r ⟨γ, mem_Iic.mpr hγ.le⟩)
              (r ⟨γ + 1, mem_Iic.mpr (Order.succ_le_of_lt hγ)⟩) := fun γ hγ => by
          have h := hasRunIn_slice (ord_le_add_right γ 1)
            (by rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt hγ) hrun
            (fun _ _ _ _ => hrP _)
          rwa [Ordinal.add_sub_cancel] at h
        by_cases hlim : Order.IsSuccLimit β_min
        · have h1lt : (1 : Ordinal.{u}) < β_min := by
            have := hlim.succ_lt hlim.bot_lt; simpa using this
          let Mset := limSet r β_min
          have hMsub : Mset ⊆ (P' : Set Q) :=
            limSet_subset_of_tail r (P' : Set Q) h1lt fun ξ _ hge hlt =>
              havoid ξ (lt_of_lt_of_le zero_lt_one hge) hlt
          let M : Finset Q := (Set.toFinite Mset).toFinset
          have hM_eq : limSet r β_min = (M : Set Q) := by ext x; simp [M, Mset]
          have hM_sub_P' : M ⊆ P' := fun x hx => hMsub (by simpa [M] using hx)
          have hM_sub_P : (M : Set Q) ⊆ (P : Set Q) := fun x hx =>
            Finset.mem_of_mem_erase (hM_sub_P' hx)
          have hM_card : M.card ≤ m := (Finset.card_le_card hM_sub_P').trans hP'_card
          have hM_ne : M.Nonempty := by
            obtain ⟨q, hq⟩ := limSet_nonempty_of_finite r hlim le_rfl
            exact ⟨q, by simpa [M, Mset] using hq⟩
          obtain ⟨q, hqM⟩ := hM_ne
          obtain ⟨β₀', hβ₀', htail'⟩ := exists_tail_mem_limSet r hlim
          let β₀ := max (1 : Ordinal.{u}) β₀'
          have hβ₀_lt : β₀ < β_min := max_lt h1lt hβ₀'
          have htail : ∀ ξ (h : ξ < β_min), β₀ ≤ ξ → r ⟨ξ, mem_Iic.mpr h.le⟩ ∈ (M : Set Q) :=
            fun ξ h hge => by
              rw [← hM_eq]
              exact htail' ξ h.le ((le_max_right _ _).trans hge) h
          have hshrink_M : ∀ γ₁ γ₂ (_ : β₀ ≤ γ₁) (h12 : γ₁ < γ₂) (h2 : γ₂ < β_min),
              ∃ δ : Ordinal.{u}, 0 < δ ∧ δ < Ordinal.omega0 ^ (m : Ordinal.{u}) ∧
                HasRunIn A (M : Set Q) σ δ (r ⟨γ₁, mem_Iic.mpr (h12.trans h2).le⟩)
                  (r ⟨γ₂, mem_Iic.mpr h2.le⟩) := by
            intro γ₁ γ₂ h1 h12 h2
            exact ih M hM_card (ord_sub_pos h12) (hasRunIn_slice h12.le h2.le hrun
              fun ξ _ hge hle => htail ξ (hle.trans_lt h2) (h1.trans hge))
          obtain ⟨δ_loop, r_loop, hδl0, hδllt, hrun_l, h0_l, hend_l, hsub_l, hcov_l⟩ :=
            exists_covering_loop_of_limSet r hM_eq hβ₀_lt hqM hshrink_M
          have hlim_s1 : A.limStep (M : Set Q) s₁ := by
            rw [← hM_eq, ← hr_end]
            exact (A.isRun_iff.mp hrun).2 β_min le_rfl hlim
          have hrep : HasRunIn A (P : Set Q) σ (δ_loop * Ordinal.omega0) q s₁ :=
            hasRunIn_repeat_omega_of_loop hM_sub_P hδl0 hs1P hrun_l h0_l hend_l hsub_l hcov_l
              hlim_s1
          have hq_lim : q ∈ limSet r β_min := by rw [hM_eq]; exact hqM
          obtain ⟨γ₁, hγ₁_gt, hγ₁_lt, _, hrγ₁⟩ := mem_limSet_iff.mp hq_lim 1 h1lt
          have hrun_pre_1 : HasRunIn A (P' : Set Q) σ (γ₁ - 1)
              (r ⟨1, mem_Iic.mpr h1lt.le⟩) q := by
            rw [← hrγ₁]
            exact hasRunIn_slice hγ₁_gt.le hγ₁_lt.le hrun fun ξ _ hge hle =>
              havoid ξ (lt_of_lt_of_le zero_lt_one hge) (hle.trans_lt hγ₁_lt)
          obtain ⟨δ_pre, _, hδplt, hrun_pre'⟩ :=
            ih P' hP'_card (ord_sub_pos hγ₁_gt) hrun_pre_1
          have hrun_step0 : HasRunIn A (P : Set Q) σ (1 : Ordinal.{u}) s₀
              (r ⟨1, mem_Iic.mpr h1lt.le⟩) := by
            simpa [hr0] using hstep_run 0 hβmin_pos
          have hrun_full : HasRunIn A (P : Set Q) σ
              (1 + δ_pre + δ_loop * Ordinal.omega0) s₀ s₁ :=
            hasRunIn_add (hasRunIn_add hrun_step0
              (hasRunIn_mono (fun x hx => Finset.mem_of_mem_erase hx) hrun_pre')) hrep
          have hδlω_le : δ_loop * Ordinal.omega0 ≤ Ordinal.omega0 ^ (m : Ordinal.{u}) := by
            obtain ⟨j, hjm, hj_eq⟩ := mul_omegaPow_eq_of_lt hδl0 hδllt
            have h1_le_mj : (1 : Ordinal.{u}) ≤ ((m - j : ℕ) : Ordinal.{u}) := by
              have : 1 ≤ m - j := by omega
              exact_mod_cast this
            calc δ_loop * Ordinal.omega0
                = δ_loop * Ordinal.omega0 ^ (1 : Ordinal.{u}) := by rw [Ordinal.opow_one]
              _ ≤ δ_loop * Ordinal.omega0 ^ ((m - j : ℕ) : Ordinal.{u}) :=
                  mul_le_mul_right (Ordinal.opow_le_opow_right Ordinal.omega0_pos h1_le_mj) _
              _ = Ordinal.omega0 ^ (m : Ordinal.{u}) := hj_eq
          have htot_lt : 1 + δ_pre + δ_loop * Ordinal.omega0 <
              Ordinal.omega0 ^ ((m + 1 : ℕ) : Ordinal.{u}) := by
            have h1p : (1 : Ordinal.{u}) + δ_pre < Ordinal.omega0 ^ (m : Ordinal.{u}) :=
              add_lt_omegaPow h1_lt_ω hδplt
            calc (1 : Ordinal.{u}) + δ_pre + δ_loop * Ordinal.omega0
                ≤ Ordinal.omega0 ^ (m : Ordinal.{u}) + Ordinal.omega0 ^ (m : Ordinal.{u}) :=
                  add_le_add h1p.le hδlω_le
              _ < Ordinal.omega0 ^ ((m + 1 : ℕ) : Ordinal.{u}) := omegaPow_add_omegaPow_lt_succ m
          have htot_pos : 0 < (1 : Ordinal.{u}) + δ_pre + δ_loop * Ordinal.omega0 :=
            lt_of_lt_of_le zero_lt_one ((ord_le_add_right 1 δ_pre).trans (ord_le_add_right _ _))
          exact (hmin_le _ ⟨htot_pos, hrun_full⟩).trans_lt htot_lt
        · have hnot_pre : ¬ Order.IsSuccPrelimit β_min := fun hpre =>
            hlim ⟨fun hmin => hβmin_pos.ne' (le_antisymm (hmin zero_le) zero_le), hpre⟩
          rw [Order.not_isSuccPrelimit_iff] at hnot_pre
          rcases hnot_pre with ⟨β', hβ'⟩
          have hβeq : β_min = β' + 1 := by rw [← Order.succ_eq_add_one, hβ'.succ_eq]
          rcases eq_or_ne β' 0 with rfl | hβ'ne
          · rw [hβeq, zero_add]; exact h1_lt_ω.trans hωm_lt
          · have hβ'pos : 0 < β' := lt_of_le_of_ne zero_le (Ne.symm hβ'ne)
            have hβ'lt : β' < β_min := by rw [hβeq]; exact Order.lt_succ β'
            rcases eq_or_lt_of_le (Order.succ_le_of_lt hβ'pos) with h1eq | h1lt
            · rw [Order.succ_eq_add_one, zero_add] at h1eq
              rw [hβeq, ← h1eq]
              exact (add_lt_omegaPow h1_lt_ω h1_lt_ω).trans hωm_lt
            · rw [Order.succ_eq_add_one, zero_add] at h1lt
              have hrun_mid : HasRunIn A (P' : Set Q) σ (β' - 1)
                  (r ⟨1, mem_Iic.mpr (h1lt.trans hβ'lt).le⟩)
                  (r ⟨β', mem_Iic.mpr hβ'lt.le⟩) :=
                hasRunIn_slice h1lt.le hβ'lt.le hrun fun ξ _ hge hle =>
                  havoid ξ (lt_of_lt_of_le zero_lt_one hge) (hle.trans_lt hβ'lt)
              obtain ⟨δ_mid, _, hδmlt, hrun_mid'⟩ :=
                ih P' hP'_card (ord_sub_pos h1lt) hrun_mid
              have hrun_step0 : HasRunIn A (P : Set Q) σ (1 : Ordinal.{u}) s₀
                  (r ⟨1, mem_Iic.mpr (h1lt.trans hβ'lt).le⟩) := by
                simpa [hr0] using hstep_run 0 hβmin_pos
              have hrun_step1 : HasRunIn A (P : Set Q) σ (1 : Ordinal.{u})
                  (r ⟨β', mem_Iic.mpr hβ'lt.le⟩) s₁ := by
                have h := hstep_run β' hβ'lt
                convert h using 2
                rw [← hr_end]; congr 1; ext; exact hβeq
              have hrun_full : HasRunIn A (P : Set Q) σ (1 + δ_mid + 1) s₀ s₁ :=
                hasRunIn_add (hasRunIn_add hrun_step0
                  (hasRunIn_mono (fun x hx => Finset.mem_of_mem_erase hx) hrun_mid')) hrun_step1
              have htot_lt : (1 : Ordinal.{u}) + δ_mid + 1 <
                  Ordinal.omega0 ^ ((m + 1 : ℕ) : Ordinal.{u}) :=
                (add_lt_omegaPow (add_lt_omegaPow h1_lt_ω hδmlt) h1_lt_ω).trans hωm_lt
              have htot_pos : 0 < (1 : Ordinal.{u}) + δ_mid + 1 :=
                lt_of_lt_of_le zero_lt_one ((ord_le_add_right 1 δ_mid).trans (ord_le_add_right _ _))
              exact (hmin_le _ ⟨htot_pos, hrun_full⟩).trans_lt htot_lt
      exact ⟨β_min, hβmin_pos, hlt_bound, hasRunIn_iff.mpr ⟨r, hrun, hr0, hr_end, hrP⟩⟩

private theorem exists_short_run_le_zero {Q : Type w} {Γ : Type v} [Finite Q]
    (A : OrdinalAutomaton Q Γ) (σ : Γ) {k : ℕ} (P : Finset Q) (hP : P.card ≤ k)
    {β : Ordinal.{u}} {s₀ s₁ : Q} (h : HasRunIn A (P : Set Q) σ β s₀ s₁) :
    ∃ δ : Ordinal.{u}, δ < Ordinal.omega0 ^ (k : Ordinal.{u}) ∧
      HasRunIn A (P : Set Q) σ δ s₀ s₁ := by
  rcases eq_or_ne β 0 with rfl | hne
  · exact ⟨0, Ordinal.opow_pos _ Ordinal.omega0_pos, h⟩
  · obtain ⟨δ, _, hlt, hrun⟩ := exists_short_run_lt_omegaPow A σ k P hP
      (lt_of_le_of_ne zero_le (Ne.symm hne)) h
    exact ⟨δ, hlt, hrun⟩

/-- Every run of length `ω^k` (`k ≥ 1`) inside a state set `P` of size at most `k` visits some
position `γ < ω^k` carrying a strong loop (`r_loop : r γ →^δ r γ` covering `L ⊆ P` with
`A.limStep L (r γ)` and `0 < δ < ω^k`). -/
private theorem exists_strong_loop {Q : Type w} {Γ : Type v} [Finite Q]
    (A : OrdinalAutomaton Q Γ) (σ : Γ) :
    ∀ (k : ℕ), 1 ≤ k → ∀ (P : Finset Q), P.card ≤ k →
      ∀ (r : Iic (Ordinal.omega0 ^ (k : Ordinal.{u})) → Q),
        A.IsRun (constWord (Ordinal.omega0 ^ (k : Ordinal.{u})) σ) r →
        (∀ t, r t ∈ (P : Set Q)) →
        ∃ (γ : Ordinal.{u}) (hγ : γ < Ordinal.omega0 ^ (k : Ordinal.{u}))
          (L : Set Q) (δ : Ordinal.{u}) (r_loop : Iic δ → Q),
          L ⊆ (P : Set Q) ∧ 0 < δ ∧ δ < Ordinal.omega0 ^ (k : Ordinal.{u}) ∧
          A.IsRun (constWord δ σ) r_loop ∧
          r_loop ⟨0, mem_Iic.mpr zero_le⟩ = r ⟨γ, mem_Iic.mpr hγ.le⟩ ∧
          r_loop ⟨δ, mem_Iic.mpr le_rfl⟩ = r ⟨γ, mem_Iic.mpr hγ.le⟩ ∧
          (∀ ξ (h : ξ < δ), r_loop ⟨ξ, mem_Iic.mpr h.le⟩ ∈ L) ∧
          (∀ m ∈ L, ∃ ξ, ∃ h : ξ < δ, r_loop ⟨ξ, mem_Iic.mpr h.le⟩ = m) ∧
          A.limStep L (r ⟨γ, mem_Iic.mpr hγ.le⟩) := by
  classical
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro _ P hP r hrun hrP
    have hlim : Order.IsSuccLimit (Ordinal.omega0 ^ ((k + 1 : ℕ) : Ordinal.{u})) :=
      isSuccLimit_omegaPow_succ k
    let Mset := limSet r (Ordinal.omega0 ^ ((k + 1 : ℕ) : Ordinal.{u}))
    let M : Finset Q := (Set.toFinite Mset).toFinset
    have hM_eq : limSet r (Ordinal.omega0 ^ ((k + 1 : ℕ) : Ordinal.{u})) = (M : Set Q) := by
      ext x; simp [M, Mset]
    have hM_sub : (M : Set Q) ⊆ (P : Set Q) :=
      hM_eq ▸ limSet_subset_of_tail r (P : Set Q) hlim.bot_lt (fun ξ _ _ _ => hrP _)
    set q_end := r ⟨Ordinal.omega0 ^ ((k + 1 : ℕ) : Ordinal.{u}), mem_Iic.mpr le_rfl⟩
    have hlim_end : A.limStep (M : Set Q) q_end := by
      rw [← hM_eq]
      exact (A.isRun_iff.mp hrun).2 _ le_rfl hlim
    obtain ⟨β₀, hβ₀, htail⟩ := exists_tail_mem_limSet r hlim
    by_cases hqM : q_end ∈ M
    · have hq_lim : q_end ∈ limSet r (Ordinal.omega0 ^ ((k + 1 : ℕ) : Ordinal.{u})) := by
        rw [hM_eq]; exact hqM
      obtain ⟨γ, _, hγ2, _, hrγ⟩ := mem_limSet_iff.mp hq_lim β₀ hβ₀
      have hshrink_id : ∀ γ₁ γ₂ (_ : β₀ ≤ γ₁) (h12 : γ₁ < γ₂)
          (h2 : γ₂ < Ordinal.omega0 ^ ((k + 1 : ℕ) : Ordinal.{u})),
          ∃ δ : Ordinal.{u}, 0 < δ ∧ δ < Ordinal.omega0 ^ ((k + 1 : ℕ) : Ordinal.{u}) ∧
            HasRunIn A (M : Set Q) σ δ (r ⟨γ₁, mem_Iic.mpr (h12.trans h2).le⟩)
              (r ⟨γ₂, mem_Iic.mpr h2.le⟩) := by
        intro γ₁ γ₂ h1 h12 h2
        refine ⟨γ₂ - γ₁, ord_sub_pos h12, (Ordinal.sub_le_self γ₂ γ₁).trans_lt h2,
          hasRunIn_slice h12.le h2.le hrun fun ξ _ hge hle => ?_⟩
        rw [← hM_eq]
        exact htail ξ (hle.trans_lt h2).le (h1.trans hge) (hle.trans_lt h2)
      obtain ⟨δ, r_loop, hδ0, hδlt, hrun_l, h0_l, hend_l, hsub_l, hcov_l⟩ :=
        exists_covering_loop_of_limSet r hM_eq hβ₀ hqM hshrink_id
      exact ⟨γ, hγ2, (M : Set Q), δ, r_loop, hM_sub, hδ0, hδlt, hrun_l,
        h0_l.trans hrγ.symm, hend_l.trans hrγ.symm, hsub_l, hcov_l, hrγ.symm ▸ hlim_end⟩
    · have hM_ne : M.Nonempty := by
        obtain ⟨x, hx⟩ := limSet_nonempty_of_finite r hlim le_rfl
        exact ⟨x, by simpa [M, Mset] using hx⟩
      have hM_sub_er : M ⊆ P.erase q_end := fun x hx =>
        Finset.mem_erase.mpr ⟨fun heq => hqM (heq ▸ hx), hM_sub hx⟩
      have hqP : q_end ∈ P := hrP _
      have hM_card : M.card ≤ k := by
        have h1 := Finset.card_le_card hM_sub_er
        have h2 := Finset.card_erase_of_mem hqP
        omega
      have hk1 : 1 ≤ k := (Finset.one_le_card.mpr hM_ne).trans hM_card
      have hωk_lt : Ordinal.omega0 ^ (k : Ordinal.{u}) <
          Ordinal.omega0 ^ ((k + 1 : ℕ) : Ordinal.{u}) :=
        (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr
          (by exact_mod_cast Nat.lt_succ_self k)
      have hsum_lt : β₀ + Ordinal.omega0 ^ (k : Ordinal.{u}) <
          Ordinal.omega0 ^ ((k + 1 : ℕ) : Ordinal.{u}) :=
        add_lt_omegaPow hβ₀ hωk_lt
      let r_sl : Iic (Ordinal.omega0 ^ (k : Ordinal.{u})) → Q := fun ξ =>
        r ⟨β₀ + ξ.1, mem_Iic.mpr ((add_le_add_right ξ.2 β₀).trans hsum_lt.le)⟩
      have hrun_sl : A.IsRun (constWord (Ordinal.omega0 ^ (k : Ordinal.{u})) σ) r_sl :=
        restrict_run_add_right hsum_lt.le hrun
      have hr_sl_M : ∀ t, r_sl t ∈ (M : Set Q) := fun t => by
        dsimp only [r_sl]
        rw [← hM_eq]
        have hlt' : β₀ + t.1 < Ordinal.omega0 ^ ((k + 1 : ℕ) : Ordinal.{u}) :=
          (add_le_add_right t.2 β₀).trans_lt hsum_lt
        exact htail (β₀ + t.1) hlt'.le (ord_le_add_right _ _) hlt'
      obtain ⟨γ', hγ', L, δ, r_loop, hLM, hδ0, hδlt, hrun_l, h0_l, hend_l, hsub_l, hcov_l,
        hlim_l⟩ := ih hk1 M hM_card r_sl hrun_sl hr_sl_M
      have hγ_lt : β₀ + γ' < Ordinal.omega0 ^ ((k + 1 : ℕ) : Ordinal.{u}) :=
        (add_lt_add_right hγ' β₀).trans hsum_lt
      exact ⟨β₀ + γ', hγ_lt, L, δ, r_loop, hLM.trans hM_sub, hδ0, hδlt.trans hωk_lt, hrun_l,
        h0_l, hend_l, hsub_l, hcov_l, hlim_l⟩

/-- Repeating a strong loop `(r_loop : q →^δ q, 0 < δ < ω^m, A.limStep L q)` to any length
`ω^m * β` (`β ≥ 1`). -/
private theorem hasRunIn_strong_loop_mul {Q : Type w} {Γ : Type v}
    {A : OrdinalAutomaton Q Γ} {σ : Γ} {L : Set Q} {m : ℕ}
    {δ β : Ordinal.{u}} (hδ0 : 0 < δ) (hδlt : δ < Ordinal.omega0 ^ (m : Ordinal.{u}))
    (hβ1 : 1 ≤ β) {q : Q} {r_loop : Iic δ → Q}
    (hrun : A.IsRun (constWord δ σ) r_loop)
    (hr0 : r_loop ⟨0, mem_Iic.mpr zero_le⟩ = q)
    (hrδ : r_loop ⟨δ, mem_Iic.mpr le_rfl⟩ = q)
    (himg_sub : ∀ ξ (h : ξ < δ), r_loop ⟨ξ, mem_Iic.mpr h.le⟩ ∈ L)
    (himg_cov : ∀ x ∈ L, ∃ ξ, ∃ h : ξ < δ, r_loop ⟨ξ, mem_Iic.mpr h.le⟩ = x)
    (hlim_q : A.limStep L q) (hqL : q ∈ L) :
    HasRunIn A L σ (Ordinal.omega0 ^ (m : Ordinal.{u}) * β) q q := by
  obtain ⟨j, hjm, hj_eq⟩ := mul_omegaPow_eq_of_lt hδ0 hδlt
  have hmj_pos : 0 < m - j := Nat.sub_pos_of_lt hjm
  let η : Ordinal.{u} := Ordinal.omega0 ^ ((m - j : ℕ) : Ordinal.{u}) * β
  have hηlim : Order.IsSuccLimit η :=
    isSuccLimit_mul_left_of_pos (isSuccLimit_omegaPow_of_pos hmj_pos)
      (lt_of_lt_of_le zero_lt_one hβ1)
  have hη1 : 1 ≤ η := one_le_of_pos hηlim.bot_lt
  have hlen : δ * η = Ordinal.omega0 ^ (m : Ordinal.{u}) * β := by
    dsimp [η]; rw [← mul_assoc, hj_eq]
  obtain ⟨R, hRrun, hR0, hRend, hRsub, _⟩ := hasRun_repeat_loop hδ0 hη1 hrun hr0 hrδ
    himg_sub himg_cov hlim_q (fun _ => hlim_q) (fun h => absurd hηlim h)
  have hres : HasRunIn A L σ (δ * η) q q := hasRunIn_iff.mpr ⟨R, hRrun, hR0, hRend, fun t => by
    rcases eq_or_lt_of_le (mem_Iic.mp t.2) with heq | hlt
    · have : R t = q := by convert hRend using 2; ext; exact heq
      rw [this]; exact hqL
    · exact hRsub t.1 hlt⟩
  rwa [hlen] at hres

/-- **Proposition 3.6 of [HuKaSchl14]** (`prop:PumpingLemma`, `main.tex:560-568`):
For any automaton `A` with `|Q| ≤ m` and any ordinal `α ≥ 1` of countable cofinality,
`s₀ →^{σ^{ω^m}} s₁ ↔ s₀ →^{σ^{ω^m α}} s₁`. -/
theorem pumpingLemma_countable {Q : Type w} {Γ : Type v} [Fintype Q]
    (A : OrdinalAutomaton Q Γ) {m : ℕ} (hm : Fintype.card Q ≤ m)
    {α : Ordinal.{u}} (hα1 : 1 ≤ α) (hα : HasCountableCofinality α)
    (s₀ s₁ : Q) (σ : Γ) :
    A.HasRun s₀ (constWord (Ordinal.omega0 ^ (m : Ordinal.{u})) σ) s₁ ↔
      A.HasRun s₀ (constWord (Ordinal.omega0 ^ (m : Ordinal.{u}) * α) σ) s₁ := by
  classical
  have hm_pos : 1 ≤ m := by
    have : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨s₀⟩
    omega
  have hlim_ωm : Order.IsSuccLimit (Ordinal.omega0 ^ (m : Ordinal.{u})) :=
    isSuccLimit_omegaPow_of_pos hm_pos
  constructor
  · intro hrun_ωm
    obtain ⟨r, hrun, hr0, hr_end⟩ := A.hasRun_iff.mp hrun_ωm
    let Mset := limSet r (Ordinal.omega0 ^ (m : Ordinal.{u}))
    let M : Finset Q := (Set.toFinite Mset).toFinset
    have hM_eq : limSet r (Ordinal.omega0 ^ (m : Ordinal.{u})) = (M : Set Q) := by
      ext x; simp [M, Mset]
    have hlim_s1 : A.limStep (M : Set Q) s₁ := by
      rw [← hM_eq, ← hr_end]; exact (A.isRun_iff.mp hrun).2 _ le_rfl hlim_ωm
    obtain ⟨β₀, hβ₀, htail⟩ := exists_tail_mem_limSet r hlim_ωm
    have hshrink_id : ∀ γ₁ γ₂ (_ : β₀ ≤ γ₁) (h12 : γ₁ < γ₂)
        (h2 : γ₂ < Ordinal.omega0 ^ (m : Ordinal.{u})),
        ∃ δ : Ordinal.{u}, 0 < δ ∧ δ < Ordinal.omega0 ^ (m : Ordinal.{u}) ∧
          HasRunIn A (M : Set Q) σ δ (r ⟨γ₁, mem_Iic.mpr (h12.trans h2).le⟩)
            (r ⟨γ₂, mem_Iic.mpr h2.le⟩) := by
      intro γ₁ γ₂ h1 h12 h2
      refine ⟨γ₂ - γ₁, ord_sub_pos h12, (Ordinal.sub_le_self γ₂ γ₁).trans_lt h2,
        hasRunIn_slice h12.le h2.le hrun fun ξ _ hge hle => ?_⟩
      rw [← hM_eq]
      exact htail ξ (hle.trans_lt h2).le (h1.trans hge) (hle.trans_lt h2)
    by_cases hs1M : s₁ ∈ M
    · obtain ⟨δ, r_loop, hδ0, hδlt, hrun_l, h0_l, hend_l, hsub_l, hcov_l⟩ :=
        exists_covering_loop_of_limSet r hM_eq hβ₀ hs1M hshrink_id
      have hrep := hasRunIn_strong_loop_mul hδ0 hδlt hα1 hrun_l h0_l hend_l hsub_l hcov_l
        hlim_s1 hs1M
      have hs1_lim : s₁ ∈ limSet r (Ordinal.omega0 ^ (m : Ordinal.{u})) := by rw [hM_eq]; exact hs1M
      obtain ⟨γ₁, _, hγ₁lt, _, hrγ₁⟩ := mem_limSet_iff.mp hs1_lim β₀ hβ₀
      have hpre : HasRunIn A Set.univ σ γ₁ s₀ s₁ := by
        have h := hasRunIn_slice (P := Set.univ) zero_le hγ₁lt.le hrun (fun _ _ _ _ => trivial)
        rwa [Ordinal.sub_zero, hr0, hrγ₁] at h
      have hcat := hasRunIn_add hpre (hasRunIn_mono (fun _ _ => trivial) hrep)
      rw [add_omegaPow_mul hγ₁lt hα1] at hcat
      exact hasRunIn_univ_iff.mp hcat
    · have hM_ne : M.Nonempty := by
        obtain ⟨x, hx⟩ := limSet_nonempty_of_finite r hlim_ωm le_rfl
        exact ⟨x, by simpa [M, Mset] using hx⟩
      have hM_sub_er : M ⊆ Finset.univ.erase s₁ := fun x hx =>
        Finset.mem_erase.mpr ⟨fun heq => hs1M (heq ▸ hx), Finset.mem_univ x⟩
      have hM_card : M.card ≤ m - 1 := by
        have h1 := Finset.card_le_card hM_sub_er
        have h2 := Finset.card_erase_of_mem (Finset.mem_univ s₁)
        have h3 : (Finset.univ : Finset Q).card = Fintype.card Q := Finset.card_univ
        omega
      have hm1_pos : 1 ≤ m - 1 := (Finset.one_le_card.mpr hM_ne).trans hM_card
      have hωm1_lt : Ordinal.omega0 ^ ((m - 1 : ℕ) : Ordinal.{u}) <
          Ordinal.omega0 ^ (m : Ordinal.{u}) :=
        (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr (by
          have : m - 1 < m := by omega
          exact_mod_cast this)
      have hsum_lt : β₀ + Ordinal.omega0 ^ ((m - 1 : ℕ) : Ordinal.{u}) <
          Ordinal.omega0 ^ (m : Ordinal.{u}) := add_lt_omegaPow hβ₀ hωm1_lt
      let r_sl : Iic (Ordinal.omega0 ^ ((m - 1 : ℕ) : Ordinal.{u})) → Q := fun ξ =>
        r ⟨β₀ + ξ.1, mem_Iic.mpr ((add_le_add_right ξ.2 β₀).trans hsum_lt.le)⟩
      have hrun_sl : A.IsRun (constWord (Ordinal.omega0 ^ ((m - 1 : ℕ) : Ordinal.{u})) σ) r_sl :=
        restrict_run_add_right hsum_lt.le hrun
      have hr_sl_M : ∀ t, r_sl t ∈ (M : Set Q) := fun t => by
        dsimp only [r_sl]; rw [← hM_eq]
        have hlt' : β₀ + t.1 < Ordinal.omega0 ^ (m : Ordinal.{u}) :=
          (add_le_add_right t.2 β₀).trans_lt hsum_lt
        exact htail (β₀ + t.1) hlt'.le (ord_le_add_right _ _) hlt'
      obtain ⟨γ', hγ', L, δ, r_loop, hLM, hδ0, hδlt, hrun_l, h0_l, hend_l, hsub_l, hcov_l,
        hlim_l⟩ := exists_strong_loop A σ (m - 1) hm1_pos M hM_card r_sl hrun_sl hr_sl_M
      set γ := β₀ + γ'
      have hγ_lt : γ < Ordinal.omega0 ^ (m : Ordinal.{u}) :=
        (add_lt_add_right hγ' β₀).trans hsum_lt
      set q := r ⟨γ, mem_Iic.mpr hγ_lt.le⟩
      have hq_eq : r_sl ⟨γ', mem_Iic.mpr hγ'.le⟩ = q := rfl
      have h0_l' : r_loop ⟨0, mem_Iic.mpr zero_le⟩ = q := h0_l.trans hq_eq
      have hend_l' : r_loop ⟨δ, mem_Iic.mpr le_rfl⟩ = q := hend_l.trans hq_eq
      have hlim_l' : A.limStep L q := hq_eq ▸ hlim_l
      have hqL : q ∈ L := by rw [← h0_l']; exact hsub_l 0 hδ0
      have hqM : q ∈ M := hLM hqL
      have hmid : ∀ β : Ordinal.{u}, 1 ≤ β →
          HasRunIn A (M : Set Q) σ (Ordinal.omega0 ^ (m : Ordinal.{u}) * β) q q := fun β hβ1 =>
        hasRunIn_mono hLM (hasRunIn_strong_loop_mul hδ0 (hδlt.trans hωm1_lt) hβ1 hrun_l
          h0_l' hend_l' hsub_l hcov_l hlim_l' hqL)
      by_cases hαlim : Order.IsSuccLimit α
      · obtain ⟨η, hη0, hη_mono, hη_sup⟩ := exists_cofinal_nat_seq hαlim hα
        obtain ⟨θ, r_cov, hθ0, hθlt, hrun_cov, h0_cov, hend_cov, hsub_cov, hcov_cov⟩ :=
          exists_covering_loop_of_limSet r hM_eq hβ₀ hqM hshrink_id
        let γ_seq : ℕ → Ordinal.{u} := fun n => Ordinal.omega0 ^ (m : Ordinal.{u}) * η n
        have hγseq0 : γ_seq 0 = 0 := by simp [γ_seq, hη0]
        have hγseq_mono : StrictMono γ_seq := fun a b hab =>
          mul_lt_mul_of_pos_left (hη_mono hab) (Ordinal.opow_pos _ Ordinal.omega0_pos)
        have hγseq_sup : (⨆ n : ℕ, γ_seq n) = Ordinal.omega0 ^ (m : Ordinal.{u}) * α := by
          rw [mul_iSup_eq (Ordinal.opow_pos _ Ordinal.omega0_pos), hη_sup]
        have hγseq_diff : ∀ n : ℕ,
            γ_seq (n + 1) - γ_seq n = Ordinal.omega0 ^ (m : Ordinal.{u}) * (η (n + 1) - η n) := by
          intro n
          have h1 : η (n + 1) = η n + (η (n + 1) - η n) :=
            (Ordinal.add_sub_cancel_of_le (hη_mono (Nat.lt_succ_self n)).le).symm
          dsimp [γ_seq]
          conv_lhs => rw [h1, mul_add, Ordinal.add_sub_cancel]
        have hseg_exists : ∀ n : ℕ,
            ∃ r_seg : Iic (γ_seq (n + 1) - γ_seq n) → Q,
              A.IsRun (constWord (γ_seq (n + 1) - γ_seq n) σ) r_seg ∧
              r_seg ⟨0, mem_Iic.mpr zero_le⟩ = (if n = 0 then s₀ else q) ∧
              r_seg ⟨γ_seq (n + 1) - γ_seq n, mem_Iic.mpr le_rfl⟩ = q ∧
              (n ≥ 1 → ∀ ξ (h : ξ < γ_seq (n + 1) - γ_seq n),
                r_seg ⟨ξ, mem_Iic.mpr h.le⟩ ∈ (M : Set Q)) ∧
              (∀ x ∈ M, ∃ ξ, ∃ h : ξ < γ_seq (n + 1) - γ_seq n,
                r_seg ⟨ξ, mem_Iic.mpr h.le⟩ = x) := by
          intro n
          have hβn1 : 1 ≤ η (n + 1) - η n :=
            one_le_of_pos (ord_sub_pos (hη_mono (Nat.lt_succ_self n)))
          obtain ⟨r_m, hrm_run, hrm0, hrm_end, hrm_M⟩ :=
            hasRunIn_iff.mp (hmid (η (n + 1) - η n) hβn1)
          obtain ⟨r_cm, hrcm_run, hrcm_le, hrcm_add⟩ :=
            concatConstRun hrun_cov hrm_run (hend_cov.trans hrm0.symm)
          have hlen_cm : θ + Ordinal.omega0 ^ (m : Ordinal.{u}) * (η (n + 1) - η n) =
              γ_seq (n + 1) - γ_seq n := by
            rw [add_omegaPow_mul hθlt hβn1, hγseq_diff n]
          by_cases hn0 : n = 0
          · subst hn0
            let r_pre : Iic γ → Q := fun ξ =>
              r ⟨0 + ξ.1, mem_Iic.mpr (by simpa using ξ.2.trans hγ_lt.le)⟩
            have hpre_run : A.IsRun (constWord γ σ) r_pre :=
              restrict_run_add_right (by simpa using hγ_lt.le) hrun
            have hpre0 : r_pre ⟨0, mem_Iic.mpr zero_le⟩ = s₀ := by
              simpa [r_pre] using hr0
            have hpre_end : r_pre ⟨γ, mem_Iic.mpr le_rfl⟩ = q := by
              dsimp [r_pre]; congr 1; ext; simp
            obtain ⟨r_0, hr0_run, hr0_le, hr0_add⟩ := concatConstRun hpre_run hrcm_run
              (hpre_end.trans ((hrcm_le 0 zero_le).trans h0_cov).symm)
            have hlen0 : γ + (θ + Ordinal.omega0 ^ (m : Ordinal.{u}) * (η 1 - η 0)) =
                γ_seq 1 - γ_seq 0 := by
              rw [add_omegaPow_mul hθlt hβn1, add_omegaPow_mul hγ_lt hβn1, hγseq_diff 0]
            have hex0 : ∃ r' : Iic (γ_seq 1 - γ_seq 0) → Q,
                A.IsRun (constWord (γ_seq 1 - γ_seq 0) σ) r' ∧
                r' ⟨0, mem_Iic.mpr zero_le⟩ = s₀ ∧
                r' ⟨γ_seq 1 - γ_seq 0, mem_Iic.mpr le_rfl⟩ = q ∧
                (∀ x ∈ M, ∃ ξ, ∃ h : ξ < γ_seq 1 - γ_seq 0, r' ⟨ξ, mem_Iic.mpr h.le⟩ = x) := by
              rw [← hlen0]
              refine ⟨r_0, hr0_run, (hr0_le 0 zero_le).trans hpre0,
                (hr0_add _ le_rfl).trans ((hrcm_add _ le_rfl).trans hrm_end), ?_⟩
              intro x hx
              obtain ⟨ξ, hξ, hval⟩ := hcov_cov x hx
              have hlt1 : ξ < θ + Ordinal.omega0 ^ (m : Ordinal.{u}) * (η 1 - η 0) :=
                lt_of_lt_of_le hξ (ord_le_add_right _ _)
              refine ⟨γ + ξ, add_lt_add_right hlt1 γ, ?_⟩
              rw [hr0_add ξ hlt1.le, hrcm_le ξ hξ.le, hval]
            obtain ⟨r', hr'1, hr'2, hr'3, hr'4⟩ := hex0
            exact ⟨r', hr'1, hr'2, hr'3, fun h => absurd h (by omega), hr'4⟩
          · have hexn : ∃ r' : Iic (γ_seq (n + 1) - γ_seq n) → Q,
                A.IsRun (constWord (γ_seq (n + 1) - γ_seq n) σ) r' ∧
                r' ⟨0, mem_Iic.mpr zero_le⟩ = (if n = 0 then s₀ else q) ∧
                r' ⟨γ_seq (n + 1) - γ_seq n, mem_Iic.mpr le_rfl⟩ = q ∧
                (n ≥ 1 → ∀ ξ (h : ξ < γ_seq (n + 1) - γ_seq n),
                  r' ⟨ξ, mem_Iic.mpr h.le⟩ ∈ (M : Set Q)) ∧
                (∀ x ∈ M, ∃ ξ, ∃ h : ξ < γ_seq (n + 1) - γ_seq n,
                  r' ⟨ξ, mem_Iic.mpr h.le⟩ = x) := by
              rw [← hlen_cm]
              refine ⟨r_cm, hrcm_run, ?_, (hrcm_add _ le_rfl).trans hrm_end, ?_, ?_⟩
              · simp only [hn0, ↓reduceIte]
                exact (hrcm_le 0 zero_le).trans h0_cov
              · intro _ ξ hξ
                by_cases hle : ξ < θ
                · rw [hrcm_le ξ hle.le]; exact hsub_cov ξ hle
                · have hge : θ ≤ ξ := not_lt.mp hle
                  have hsub_le : ξ - θ ≤ Ordinal.omega0 ^ (m : Ordinal.{u}) * (η (n + 1) - η n) :=
                    le_of_add_le_add_left (by rw [Ordinal.add_sub_cancel_of_le hge]; exact hξ.le)
                  have heq : r_cm ⟨ξ, mem_Iic.mpr hξ.le⟩ = r_m ⟨ξ - θ, mem_Iic.mpr hsub_le⟩ := by
                    convert hrcm_add (ξ - θ) hsub_le using 2; ext
                    exact (Ordinal.add_sub_cancel_of_le hge).symm
                  rw [heq]; exact hrm_M _
              · intro x hx
                obtain ⟨ξ, hξ, hval⟩ := hcov_cov x hx
                have hlt1 : ξ < θ + Ordinal.omega0 ^ (m : Ordinal.{u}) * (η (n + 1) - η n) :=
                  lt_of_lt_of_le hξ (ord_le_add_right _ _)
                refine ⟨ξ, hlt1, ?_⟩
                rw [hrcm_le ξ hξ.le, hval]
            exact hexn
        choose r_seg hrun_s hr0_s hr1_s hM_s hcov_s using hseg_exists
        have hlim_set :
            {x | ∀ N : ℕ, ∃ n ≥ N, ∃ ξ, ∃ h : ξ < γ_seq (n + 1) - γ_seq n,
              r_seg n ⟨ξ, mem_Iic.mpr h.le⟩ = x} = (M : Set Q) := by
          ext x; rw [mem_ofPred_eq]; constructor
          · intro hx
            obtain ⟨n, hn1, ξ, hξ, rfl⟩ := hx 1
            exact hM_s n hn1 ξ hξ
          · intro hx N
            obtain ⟨ξ, hξ, hval⟩ := hcov_s N x hx
            exact ⟨N, le_rfl, ξ, hξ, hval⟩
        let qseq : ℕ → Q := fun n => if n = 0 then s₀ else q
        obtain ⟨R, hRrun, hR0, hRend, _, _⟩ := hasRun_iSup_nat (q := qseq)
          hγseq0 hγseq_mono hrun_s hr0_s
          (fun n => by simp [qseq, hr1_s n])
          (by rw [hlim_set]; exact hlim_s1)
        have hres : A.HasRun s₀ (constWord (⨆ n : ℕ, γ_seq n) σ) s₁ :=
          A.hasRun_iff.mpr ⟨R, hRrun, hR0, hRend⟩
        rwa [hγseq_sup] at hres
      · have hαne : α ≠ 0 := (lt_of_lt_of_le zero_lt_one hα1).ne'
        have hnot_pre : ¬ Order.IsSuccPrelimit α := fun hpre =>
          hαlim ⟨fun hmin => hαne (le_antisymm (hmin zero_le) zero_le), hpre⟩
        rw [Order.not_isSuccPrelimit_iff] at hnot_pre
        rcases hnot_pre with ⟨β', hβ'⟩
        have hαeq : α = β' + 1 := by rw [← Order.succ_eq_add_one, hβ'.succ_eq]
        rcases eq_or_ne β' 0 with rfl | hβ'ne
        · rw [hαeq, zero_add, mul_one]; exact hrun_ωm
        · have hβ'1 : 1 ≤ β' := one_le_of_pos (lt_of_le_of_ne zero_le (Ne.symm hβ'ne))
          have hpre : HasRunIn A Set.univ σ γ s₀ q := by
            have h := hasRunIn_slice (P := Set.univ) zero_le hγ_lt.le hrun (fun _ _ _ _ => trivial)
            rwa [Ordinal.sub_zero, hr0] at h
          have hsuf : HasRunIn A Set.univ σ (Ordinal.omega0 ^ (m : Ordinal.{u}) - γ) q s₁ := by
            have h := hasRunIn_slice (P := Set.univ) hγ_lt.le le_rfl hrun (fun _ _ _ _ => trivial)
            rwa [hr_end] at h
          have hsuf_len : Ordinal.omega0 ^ (m : Ordinal.{u}) - γ =
              Ordinal.omega0 ^ (m : Ordinal.{u}) := by
            have h1 := add_omegaPow_mul (k := m) hγ_lt (le_refl (1 : Ordinal.{u}))
            rw [mul_one] at h1
            conv_lhs => rw [← h1, Ordinal.add_sub_cancel]
          rw [hsuf_len] at hsuf
          have hcat := hasRunIn_add (hasRunIn_add hpre
            (hasRunIn_mono (fun _ _ => trivial) (hmid β' hβ'1))) hsuf
          have hlen : γ + Ordinal.omega0 ^ (m : Ordinal.{u}) * β' +
              Ordinal.omega0 ^ (m : Ordinal.{u}) = Ordinal.omega0 ^ (m : Ordinal.{u}) * α := by
            rw [add_omegaPow_mul hγ_lt hβ'1, hαeq, mul_add_one]
          rw [hlen] at hcat
          exact hasRunIn_univ_iff.mp hcat
  · intro hrun_α
    obtain ⟨r, hrun, hr0, hr_end⟩ := A.hasRun_iff.mp hrun_α
    have hlim_α : Order.IsSuccLimit (Ordinal.omega0 ^ (m : Ordinal.{u}) * α) :=
      isSuccLimit_mul_left_of_pos hlim_ωm (lt_of_lt_of_le zero_lt_one hα1)
    let Mset := limSet r (Ordinal.omega0 ^ (m : Ordinal.{u}) * α)
    let M : Finset Q := (Set.toFinite Mset).toFinset
    have hM_eq : limSet r (Ordinal.omega0 ^ (m : Ordinal.{u}) * α) = (M : Set Q) := by
      ext x; simp [M, Mset]
    have hlim_s1 : A.limStep (M : Set Q) s₁ := by
      rw [← hM_eq, ← hr_end]; exact (A.isRun_iff.mp hrun).2 _ le_rfl hlim_α
    obtain ⟨β₀, hβ₀, htail⟩ := exists_tail_mem_limSet r hlim_α
    have hcard_univ : (Finset.univ : Finset Q).card ≤ m := by rwa [Finset.card_univ]
    by_cases hs1M : s₁ ∈ M
    · have hM_card : M.card ≤ m := (Finset.card_le_univ M).trans hm
      have hshrink_M : ∀ γ₁ γ₂ (_ : β₀ ≤ γ₁) (h12 : γ₁ < γ₂)
          (h2 : γ₂ < Ordinal.omega0 ^ (m : Ordinal.{u}) * α),
          ∃ δ : Ordinal.{u}, 0 < δ ∧ δ < Ordinal.omega0 ^ (m : Ordinal.{u}) ∧
            HasRunIn A (M : Set Q) σ δ (r ⟨γ₁, mem_Iic.mpr (h12.trans h2).le⟩)
              (r ⟨γ₂, mem_Iic.mpr h2.le⟩) := by
        intro γ₁ γ₂ h1 h12 h2
        exact exists_short_run_lt_omegaPow A σ m M hM_card (ord_sub_pos h12)
          (hasRunIn_slice h12.le h2.le hrun fun ξ _ hge hle => by
            rw [← hM_eq]; exact htail ξ (hle.trans_lt h2).le (h1.trans hge) (hle.trans_lt h2))
      obtain ⟨δ, r_loop, hδ0, hδlt, hrun_l, h0_l, hend_l, hsub_l, hcov_l⟩ :=
        exists_covering_loop_of_limSet r hM_eq hβ₀ hs1M hshrink_M
      have hrep := hasRunIn_strong_loop_mul hδ0 hδlt (le_refl (1 : Ordinal.{u}))
        hrun_l h0_l hend_l hsub_l hcov_l hlim_s1 hs1M
      rw [mul_one] at hrep
      have hs1_lim : s₁ ∈ limSet r (Ordinal.omega0 ^ (m : Ordinal.{u}) * α) := by
        rw [hM_eq]; exact hs1M
      obtain ⟨γ₁, _, hγ₁lt, _, hrγ₁⟩ := mem_limSet_iff.mp hs1_lim β₀ hβ₀
      have hpre_full : HasRunIn A ((Finset.univ : Finset Q) : Set Q) σ γ₁ s₀ s₁ := by
        have h := hasRunIn_slice (P := ((Finset.univ : Finset Q) : Set Q)) zero_le hγ₁lt.le hrun
          (fun _ _ _ _ => Finset.mem_univ _)
        rwa [Ordinal.sub_zero, hr0, hrγ₁] at h
      obtain ⟨δ_pre, hδp_lt, hpre⟩ :=
        exists_short_run_le_zero A σ Finset.univ hcard_univ hpre_full
      have hcat := hasRunIn_add (hasRunIn_mono (P' := Set.univ) (fun _ _ => trivial) hpre)
        (hasRunIn_mono (P' := Set.univ) (fun _ _ => trivial) hrep)
      have hlen : δ_pre + Ordinal.omega0 ^ (m : Ordinal.{u}) =
          Ordinal.omega0 ^ (m : Ordinal.{u}) := by
        simpa using add_omegaPow_mul hδp_lt (le_refl (1 : Ordinal.{u}))
      rw [hlen] at hcat
      exact hasRunIn_univ_iff.mp hcat
    · have hM_ne : M.Nonempty := by
        obtain ⟨x, hx⟩ := limSet_nonempty_of_finite r hlim_α le_rfl
        exact ⟨x, by simpa [M, Mset] using hx⟩
      have hM_sub_er : M ⊆ Finset.univ.erase s₁ := fun x hx =>
        Finset.mem_erase.mpr ⟨fun heq => hs1M (heq ▸ hx), Finset.mem_univ x⟩
      have hM_card : M.card ≤ m - 1 := by
        have h1 := Finset.card_le_card hM_sub_er
        have h2 := Finset.card_erase_of_mem (Finset.mem_univ s₁)
        have h3 : (Finset.univ : Finset Q).card = Fintype.card Q := Finset.card_univ
        omega
      have hm1_pos : 1 ≤ m - 1 := (Finset.one_le_card.mpr hM_ne).trans hM_card
      have hωm1_lt : Ordinal.omega0 ^ ((m - 1 : ℕ) : Ordinal.{u}) <
          Ordinal.omega0 ^ (m : Ordinal.{u}) :=
        (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr (by
          have : m - 1 < m := by omega
          exact_mod_cast this)
      have hsum_lt : β₀ + Ordinal.omega0 ^ ((m - 1 : ℕ) : Ordinal.{u}) <
          Ordinal.omega0 ^ (m : Ordinal.{u}) * α := by
        have hdiv : β₀ / Ordinal.omega0 ^ (m : Ordinal.{u}) < α :=
          (Ordinal.lt_mul_iff_div_lt (Ordinal.opow_ne_zero _ Ordinal.omega0_ne_zero)).mp hβ₀
        have hmod : β₀ % Ordinal.omega0 ^ (m : Ordinal.{u}) <
            Ordinal.omega0 ^ (m : Ordinal.{u}) :=
          Ordinal.mod_lt β₀ (Ordinal.opow_ne_zero _ Ordinal.omega0_ne_zero)
        calc β₀ + Ordinal.omega0 ^ ((m - 1 : ℕ) : Ordinal.{u})
            = Ordinal.omega0 ^ (m : Ordinal.{u}) * (β₀ / Ordinal.omega0 ^ (m : Ordinal.{u})) +
                (β₀ % Ordinal.omega0 ^ (m : Ordinal.{u}) +
                  Ordinal.omega0 ^ ((m - 1 : ℕ) : Ordinal.{u})) := by
              rw [← add_assoc, Ordinal.div_add_mod]
          _ < Ordinal.omega0 ^ (m : Ordinal.{u}) * (β₀ / Ordinal.omega0 ^ (m : Ordinal.{u})) +
                Ordinal.omega0 ^ (m : Ordinal.{u}) :=
              add_lt_add_right (add_lt_omegaPow hmod hωm1_lt) _
          _ = Ordinal.omega0 ^ (m : Ordinal.{u}) *
                (β₀ / Ordinal.omega0 ^ (m : Ordinal.{u}) + 1) := (mul_add_one _ _).symm
          _ ≤ Ordinal.omega0 ^ (m : Ordinal.{u}) * α :=
              mul_le_mul_right (Order.succ_le_of_lt hdiv) _
      let r_sl : Iic (Ordinal.omega0 ^ ((m - 1 : ℕ) : Ordinal.{u})) → Q := fun ξ =>
        r ⟨β₀ + ξ.1, mem_Iic.mpr ((add_le_add_right ξ.2 β₀).trans hsum_lt.le)⟩
      have hrun_sl : A.IsRun (constWord (Ordinal.omega0 ^ ((m - 1 : ℕ) : Ordinal.{u})) σ) r_sl :=
        restrict_run_add_right hsum_lt.le hrun
      have hr_sl_M : ∀ t, r_sl t ∈ (M : Set Q) := fun t => by
        dsimp only [r_sl]; rw [← hM_eq]
        have hlt' : β₀ + t.1 < Ordinal.omega0 ^ (m : Ordinal.{u}) * α :=
          (add_le_add_right t.2 β₀).trans_lt hsum_lt
        exact htail (β₀ + t.1) hlt'.le (ord_le_add_right _ _) hlt'
      obtain ⟨γ', hγ', L, δ, r_loop, hLM, hδ0, hδlt, hrun_l, h0_l, hend_l, hsub_l, hcov_l,
        hlim_l⟩ := exists_strong_loop A σ (m - 1) hm1_pos M hM_card r_sl hrun_sl hr_sl_M
      set γ := β₀ + γ'
      have hγ_lt : γ < Ordinal.omega0 ^ (m : Ordinal.{u}) * α :=
        (add_lt_add_right hγ' β₀).trans hsum_lt
      set q := r ⟨γ, mem_Iic.mpr hγ_lt.le⟩
      have hq_eq : r_sl ⟨γ', mem_Iic.mpr hγ'.le⟩ = q := rfl
      have h0_l' : r_loop ⟨0, mem_Iic.mpr zero_le⟩ = q := h0_l.trans hq_eq
      have hend_l' : r_loop ⟨δ, mem_Iic.mpr le_rfl⟩ = q := hend_l.trans hq_eq
      have hlim_l' : A.limStep L q := hq_eq ▸ hlim_l
      have hqL : q ∈ L := by rw [← h0_l']; exact hsub_l 0 hδ0
      have hqM : q ∈ M := hLM hqL
      have hpad := hasRunIn_mono hLM (hasRunIn_strong_loop_mul hδ0 hδlt
        (le_refl (1 : Ordinal.{u})) hrun_l h0_l' hend_l' hsub_l hcov_l hlim_l' hqL)
      rw [mul_one] at hpad
      have hshrink_M : ∀ γ₁ γ₂ (_ : β₀ ≤ γ₁) (h12 : γ₁ < γ₂)
          (h2 : γ₂ < Ordinal.omega0 ^ (m : Ordinal.{u}) * α),
          ∃ δ : Ordinal.{u}, 0 < δ ∧ δ < Ordinal.omega0 ^ ((m - 1 : ℕ) : Ordinal.{u}) ∧
            HasRunIn A (M : Set Q) σ δ (r ⟨γ₁, mem_Iic.mpr (h12.trans h2).le⟩)
              (r ⟨γ₂, mem_Iic.mpr h2.le⟩) := by
        intro γ₁ γ₂ h1 h12 h2
        exact exists_short_run_lt_omegaPow A σ (m - 1) M hM_card (ord_sub_pos h12)
          (hasRunIn_slice h12.le h2.le hrun fun ξ _ hge hle => by
            rw [← hM_eq]; exact htail ξ (hle.trans_lt h2).le (h1.trans hge) (hle.trans_lt h2))
      obtain ⟨θ, r_cov, _, hθlt, hrun_cov, h0_cov, hend_cov, hsub_cov, hcov_cov⟩ :=
        exists_covering_loop_of_limSet r hM_eq hβ₀ hqM hshrink_M
      obtain ⟨r_p, hrp_run, hrp0, hrp_end, hrp_M⟩ := hasRunIn_iff.mp hpad
      obtain ⟨r_big, hbig_run, hbig_le, hbig_add⟩ :=
        concatConstRun hrun_cov hrp_run (hend_cov.trans hrp0.symm)
      have hbig_len : θ + Ordinal.omega0 ^ ((m - 1 : ℕ) : Ordinal.{u}) =
          Ordinal.omega0 ^ ((m - 1 : ℕ) : Ordinal.{u}) := by
        simpa using add_omegaPow_mul hθlt (le_refl (1 : Ordinal.{u}))
      have hrep_raw := hasRunIn_repeat_omega_of_loop (P := Set.univ) (fun _ _ => trivial)
        (lt_of_lt_of_le (Ordinal.opow_pos _ Ordinal.omega0_pos) (ord_le_add_left θ _))
        trivial hbig_run ((hbig_le 0 zero_le).trans h0_cov)
        ((hbig_add _ le_rfl).trans hrp_end)
        (fun ξ hξ => by
          by_cases hle : ξ < θ
          · rw [hbig_le ξ hle.le]; exact hsub_cov ξ hle
          · have hge : θ ≤ ξ := not_lt.mp hle
            have hsub_le : ξ - θ ≤ Ordinal.omega0 ^ ((m - 1 : ℕ) : Ordinal.{u}) :=
              le_of_add_le_add_left (by rw [Ordinal.add_sub_cancel_of_le hge]; exact hξ.le)
            have heq : r_big ⟨ξ, mem_Iic.mpr hξ.le⟩ = r_p ⟨ξ - θ, mem_Iic.mpr hsub_le⟩ := by
              convert hbig_add (ξ - θ) hsub_le using 2; ext
              exact (Ordinal.add_sub_cancel_of_le hge).symm
            rw [heq]; exact hrp_M _)
        (fun x hx => by
          obtain ⟨ξ, hξ, hval⟩ := hcov_cov x hx
          have hlt1 : ξ < θ + Ordinal.omega0 ^ ((m - 1 : ℕ) : Ordinal.{u}) :=
            lt_of_lt_of_le hξ (ord_le_add_right _ _)
          refine ⟨ξ, hlt1, ?_⟩
          rw [hbig_le ξ hξ.le, hval])
        hlim_s1
      have hω_eq : (θ + Ordinal.omega0 ^ ((m - 1 : ℕ) : Ordinal.{u})) * Ordinal.omega0 =
          Ordinal.omega0 ^ (m : Ordinal.{u}) := by
        rw [hbig_len, ← Ordinal.opow_add_one]
        congr 1; norm_cast; omega
      rw [hω_eq] at hrep_raw
      have hpre_full : HasRunIn A ((Finset.univ : Finset Q) : Set Q) σ γ s₀ q := by
        have h := hasRunIn_slice (P := ((Finset.univ : Finset Q) : Set Q)) zero_le hγ_lt.le hrun
          (fun _ _ _ _ => Finset.mem_univ _)
        rwa [Ordinal.sub_zero, hr0] at h
      obtain ⟨δ_pre, hδp_lt, hpre⟩ :=
        exists_short_run_le_zero A σ Finset.univ hcard_univ hpre_full
      have hcat := hasRunIn_add (hasRunIn_mono (fun _ _ => trivial) hpre) hrep_raw
      have hlen : δ_pre + Ordinal.omega0 ^ (m : Ordinal.{u}) =
          Ordinal.omega0 ^ (m : Ordinal.{u}) := by
        simpa using add_omegaPow_mul hδp_lt (le_refl (1 : Ordinal.{u}))
      rw [hlen] at hcat
      exact hasRunIn_univ_iff.mp hcat

/-- On any ordinal `β` of uncountable cofinality, the limit set `M = limSet r β` of a finite-state
run contains a state `q ∈ M` itself reachable by `A.limStep M q`. -/
private theorem exists_limStep_mem_of_uncountable_cof {Q : Type w} {Γ : Type v} [Finite Q]
    {A : OrdinalAutomaton Q Γ} {σ : Γ} {β : Ordinal.{u}}
    (hβ : HasUncountableCofinality β) {r : Iic β → Q} (hrun : A.IsRun (constWord β σ) r) :
    ∃ q ∈ limSet r β, A.limStep (limSet r β) q := by
  classical
  have hβlim : Order.IsSuccLimit β := isSuccLimit_of_uncountable_cof hβ
  let M : Finset Q := (Set.toFinite (limSet r β)).toFinset
  have hM_eq : limSet r β = (M : Set Q) := by ext x; simp [M]
  obtain ⟨β₀, hβ₀, htail⟩ := exists_tail_mem_limSet r hβlim
  have hstep_cov : ∀ ξ < β, ∃ ξ' < β, ξ < ξ' ∧
      ∀ x ∈ M, ∃ ζ, ∃ h : ζ < β, ξ < ζ ∧ ζ < ξ' ∧ r ⟨ζ, mem_Iic.mpr h.le⟩ = x := by
    intro ξ hξ
    have hex : ∀ x : M, ∃ ζ, ∃ h : ζ < β, ξ < ζ ∧ r ⟨ζ, mem_Iic.mpr h.le⟩ = x.1 := fun x => by
      have hx : x.1 ∈ limSet r β := by rw [hM_eq]; exact x.2
      obtain ⟨ζ, h1, h2, _, hval⟩ := mem_limSet_iff.mp hx ξ hξ
      exact ⟨ζ, h2, h1, hval⟩
    choose f hf_lt hf_gt hf_val using hex
    let S : Finset Ordinal.{u} := insert ξ (Finset.univ.image f)
    have hSne : S.Nonempty := Finset.insert_nonempty _ _
    let m := S.max' hSne
    have hm_lt : m < β := by
      rw [Finset.max'_lt_iff]
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact hξ
      · rcases Finset.mem_image.mp hy' with ⟨x, _, rfl⟩
        exact hf_lt x
    refine ⟨m + 1, by rw [← Order.succ_eq_add_one]; exact hβlim.succ_lt hm_lt,
      lt_of_le_of_lt (Finset.le_max' S ξ (Finset.mem_insert_self _ _)) (Order.lt_succ m), ?_⟩
    intro x hx
    refine ⟨f ⟨x, hx⟩, hf_lt ⟨x, hx⟩, hf_gt ⟨x, hx⟩,
      lt_of_le_of_lt (Finset.le_max' S _ (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem f (Finset.mem_univ _)))) (Order.lt_succ m),
      hf_val ⟨x, hx⟩⟩
  choose next hnext_lt hnext_gt hnext_cov using hstep_cov
  let γ : ℕ → {ξ : Ordinal.{u} // ξ < β} :=
    Nat.rec ⟨β₀, hβ₀⟩ (fun _ prev => ⟨next prev.1 prev.2, hnext_lt prev.1 prev.2⟩)
  have hγ0 : (γ 0).1 = β₀ := rfl
  have hγ_mono : StrictMono (fun n => (γ n).1) :=
    strictMono_nat_of_lt_succ fun n => hnext_gt (γ n).1 (γ n).2
  set lam := ⨆ n : ℕ, (γ n).1
  have hlam_lt : lam < β := by
    apply Ordinal.lift_iSup_lt_of_lt_cof (β := ℕ) (a := β)
    · have hc : Cardinal.lift.{u} (#ℕ) = ℵ₀ := by simp
      have hlift : (Ordinal.lift.{0} β).cof = β.cof := by simp
      rw [hc, hlift]
      exact hasUncountableCofinality_iff.mp hβ
    · exact fun n => (γ n).2
  have hβ₀_lt_lam : β₀ < lam := by
    have h1 : β₀ < (γ 1).1 := hγ0 ▸ hγ_mono (Nat.lt_succ_self 0)
    exact h1.trans_le (le_ciSup Ordinal.bddAbove_of_small 1)
  have hlam_lim : Order.IsSuccLimit lam := by
    refine ⟨fun hmin => (lt_of_le_of_lt zero_le hβ₀_lt_lam).ne'
        (le_antisymm (hmin zero_le) zero_le),
      Order.isSuccPrelimit_iff_succ_lt.mpr ?_⟩
    intro ξ hξ
    have hex : ∃ n, ξ < (γ n).1 := by
      by_contra hnone; push Not at hnone
      exact not_lt_of_ge (ciSup_le hnone) hξ
    rcases hex with ⟨n, hn⟩
    have h1 : Order.succ ξ ≤ (γ n).1 := Order.succ_le_of_lt hn
    have h2 : (γ n).1 < (γ (n + 1)).1 := hγ_mono (Nat.lt_succ_self n)
    exact (h1.trans_lt h2).trans_le (le_ciSup Ordinal.bddAbove_of_small (n + 1))
  have hls : limSet r lam = limSet r β := by
    ext x
    constructor
    · intro hx
      obtain ⟨ξ, h1, h2, hle, rfl⟩ := mem_limSet_iff.mp hx β₀ hβ₀_lt_lam
      exact htail ξ hle h1.le (h2.trans hlam_lt)
    · intro hx
      have hxM : x ∈ M := by rw [← Finset.mem_coe, ← hM_eq]; exact hx
      rw [mem_limSet_iff]
      intro ξ hξ
      have hex : ∃ n, ξ < (γ n).1 := by
        by_contra hnone; push Not at hnone
        exact not_lt_of_ge (ciSup_le hnone) hξ
      rcases hex with ⟨n, hn⟩
      obtain ⟨ζ, hζβ, hζ1, hζ2, hval⟩ := hnext_cov (γ n).1 (γ n).2 x hxM
      have hζ_lt_lam : ζ < lam :=
        hζ2.trans_le (le_ciSup Ordinal.bddAbove_of_small (n + 1))
      exact ⟨ζ, hn.trans hζ1, hζ_lt_lam, hζβ.le, hval⟩
  refine ⟨r ⟨lam, mem_Iic.mpr hlam_lt.le⟩,
    htail lam hlam_lt.le hβ₀_lt_lam.le hlam_lt, ?_⟩
  rw [← hls]
  exact (A.isRun_iff.mp hrun).2 lam hlam_lt.le hlam_lim

private theorem hasRun_of_uncountable_cof_transfer {Q : Type w} {Γ : Type v} [Finite Q]
    (A : OrdinalAutomaton Q Γ) {β₁ β₂ : Ordinal.{u}}
    (hβ₁ : HasUncountableCofinality β₁) (hβ₂ : HasUncountableCofinality β₂)
    (s₀ s₁ : Q) (σ : Γ)
    (hrun₁ : A.HasRun s₀ (constWord β₁ σ) s₁) :
    A.HasRun s₀ (constWord β₂ σ) s₁ := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  set m := Fintype.card Q
  have hm_pos : 1 ≤ m := Fintype.card_pos_iff.mpr ⟨s₀⟩
  obtain ⟨r, hrun, hr0, hr_end⟩ := A.hasRun_iff.mp hrun₁
  have hβ₁lim : Order.IsSuccLimit β₁ := isSuccLimit_of_uncountable_cof hβ₁
  have hβ₂lim : Order.IsSuccLimit β₂ := isSuccLimit_of_uncountable_cof hβ₂
  obtain ⟨q, hq_lim, hlim_q⟩ := exists_limStep_mem_of_uncountable_cof hβ₁ hrun
  let M : Finset Q := (Set.toFinite (limSet r β₁)).toFinset
  have hM_eq : limSet r β₁ = (M : Set Q) := by ext x; simp [M]
  have hqM : q ∈ M := by rw [← Finset.mem_coe, ← hM_eq]; exact hq_lim
  have hlim_s1 : A.limStep (M : Set Q) s₁ := by
    rw [← hM_eq, ← hr_end]; exact (A.isRun_iff.mp hrun).2 β₁ le_rfl hβ₁lim
  have hlim_q' : A.limStep (M : Set Q) q := by rwa [← hM_eq]
  obtain ⟨β₀, hβ₀, htail⟩ := exists_tail_mem_limSet r hβ₁lim
  have hM_card : M.card ≤ m := Finset.card_le_univ M
  have hshrink_M : ∀ γ₁ γ₂ (_ : β₀ ≤ γ₁) (h12 : γ₁ < γ₂) (h2 : γ₂ < β₁),
      ∃ δ : Ordinal.{u}, 0 < δ ∧ δ < Ordinal.omega0 ^ (m : Ordinal.{u}) ∧
        HasRunIn A (M : Set Q) σ δ (r ⟨γ₁, mem_Iic.mpr (h12.trans h2).le⟩)
          (r ⟨γ₂, mem_Iic.mpr h2.le⟩) := by
    intro γ₁ γ₂ h1 h12 h2
    exact exists_short_run_lt_omegaPow A σ m M hM_card (ord_sub_pos h12)
      (hasRunIn_slice h12.le h2.le hrun fun ξ _ hge hle => by
        rw [← hM_eq]; exact htail ξ (hle.trans_lt h2).le (h1.trans hge) (hle.trans_lt h2))
  obtain ⟨δ, r_loop, hδ0, hδlt, hrun_l, h0_l, hend_l, hsub_l, hcov_l⟩ :=
    exists_covering_loop_of_limSet r hM_eq hβ₀ hqM hshrink_M
  have hβ₂1 : 1 ≤ β₂ := one_le_of_pos hβ₂lim.bot_lt
  obtain ⟨R, hRrun, hR0, hRend, _, _⟩ := hasRun_repeat_loop hδ0 hβ₂1 hrun_l h0_l hend_l
    hsub_l hcov_l hlim_q' (fun _ => hlim_s1) (fun h => absurd hβ₂lim h)
  have hmul_eq : δ * β₂ = β₂ :=
    mul_eq_of_uncountable_cof hβ₂ hδ0 (hδlt.trans (omegaPow_lt_omega1 m))
  have hR_univ : HasRunIn A Set.univ σ β₂ q s₁ := by
    have h : HasRunIn A Set.univ σ (δ * β₂) q s₁ :=
      hasRunIn_iff.mpr ⟨R, hRrun, hR0, hRend, fun _ => trivial⟩
    rwa [hmul_eq] at h
  obtain ⟨γ₁, _, hγ₁lt, _, hrγ₁⟩ := mem_limSet_iff.mp hq_lim β₀ hβ₀
  have hpre_full : HasRunIn A ((Finset.univ : Finset Q) : Set Q) σ γ₁ s₀ q := by
    have h := hasRunIn_slice (P := ((Finset.univ : Finset Q) : Set Q)) zero_le hγ₁lt.le hrun
      (fun _ _ _ _ => Finset.mem_univ _)
    rwa [Ordinal.sub_zero, hr0, hrγ₁] at h
  obtain ⟨δ_pre, hδp_lt, hpre⟩ :=
    exists_short_run_le_zero A σ Finset.univ (by rw [Finset.card_univ]) hpre_full
  have hcat := hasRunIn_add (hasRunIn_mono (fun _ _ => trivial) hpre) hR_univ
  have hadd_eq : δ_pre + β₂ = β₂ :=
    add_eq_of_uncountable_cof hβ₂ (hδp_lt.trans (omegaPow_lt_omega1 m))
  rw [hadd_eq] at hcat
  exact hasRunIn_univ_iff.mp hcat

/-- **Proposition 3.7 of [HuKaSchl14]** (`prop:PumpingLemmaUnc`, `main.tex:571-579`):
For any finite-state automaton `A` and any ordinal `α` of uncountable cofinality,
`s₀ →^{σ^{ω₁}} s₁ ↔ s₀ →^{σ^α} s₁`. -/
theorem pumpingLemma_uncountable {Q : Type w} {Γ : Type v} [Finite Q]
    (A : OrdinalAutomaton Q Γ) {α : Ordinal.{u}} (hα : HasUncountableCofinality α)
    (s₀ s₁ : Q) (σ : Γ) :
    A.HasRun s₀ (constWord (Ordinal.omega.{u} 1) σ) s₁ ↔
      A.HasRun s₀ (constWord α σ) s₁ :=
  ⟨hasRun_of_uncountable_cof_transfer A hasUncountableCofinality_omega1 hα s₀ s₁ σ,
   hasRun_of_uncountable_cof_transfer A hα hasUncountableCofinality_omega1 s₀ s₁ σ⟩

end

end Papers.arxiv_1410_5197
