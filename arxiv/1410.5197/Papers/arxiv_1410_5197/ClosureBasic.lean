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

import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Finset.Max

/-!
# Basic Automaton Closure and Positive Concatenation

Constructs elementary `(α)`-automaton closure operations on finite-support ordinal words:
- `univAutomaton`, `emptyAutomaton`, `eqAutomaton`
- `interAutomaton` (product), `unionAutomaton` (disjoint sum)
- `mapAlphabetAutomaton` and `reindexAutomaton` (coordinate pullback)
- `projAutomaton` (finite-support existential projection enforced via a 1-bit limit flag)
- `concatAutomaton` (ε-free positive ordinal concatenation)
-/

namespace Papers.arxiv_1410_5197

open Ordinal Set

universe u v w w'

public section

/-- Mapping a finite-state run through `f` commutes with `limSet`. -/
theorem limSet_comp_eq {α : Ordinal.{u}} {Q : Type w} {R : Type w'} [Finite Q]
    (f : Q → R) (r : Iic α → Q) {β : Ordinal.{u}} (hβ : Order.IsSuccLimit β) :
    f '' limSet r β = limSet (fun t => f (r t)) β := by
  classical
  ext y
  rw [Set.mem_image, mem_limSet_iff]
  constructor
  · rintro ⟨q, hq, rfl⟩ β' hβ'
    obtain ⟨ξ, h1, h2, hle, hval⟩ := mem_limSet_iff.mp hq β' hβ'
    exact ⟨ξ, h1, h2, hle, congrArg f hval⟩
  · intro hy
    obtain ⟨β₀, hβ₀, htail⟩ := exists_tail_mem_limSet r hβ
    obtain ⟨ξ, h1, h2, hle, hval⟩ := hy β₀ hβ₀
    exact ⟨r ⟨ξ, mem_Iic.mpr hle⟩, htail ξ hle h1.le h2, hval⟩

/-- `limSet r β` is nonempty at any limit ordinal `β ≤ α` when the state space is finite. -/
theorem limSet_nonempty_at {α : Ordinal.{u}} {Q : Type w} [Finite Q]
    (r : Iic α → Q) {β : Ordinal.{u}} (hβ : Order.IsSuccLimit β) (hβα : β ≤ α) :
    (limSet r β).Nonempty := by
  obtain ⟨β₀, hβ₀, htail⟩ := exists_tail_mem_limSet r hβ
  exact ⟨r ⟨β₀, mem_Iic.mpr (hβ₀.le.trans hβα)⟩, htail β₀ (hβ₀.le.trans hβα) le_rfl hβ₀⟩

/-- Universal 1-state automaton accepting every word of every length. -/
def univAutomaton (Γ : Type v) : OrdinalAutomaton Unit Γ where
  init := Set.univ
  accept := Set.univ
  step := fun _ _ _ => True
  limStep := fun _ _ => True

theorem univAutomaton_accepts (α : Ordinal.{u}) (Γ : Type v) (w : Iio α → Γ) :
    ∃ q₀ ∈ (univAutomaton Γ).init, ∃ qf ∈ (univAutomaton Γ).accept,
      (univAutomaton Γ).HasRun q₀ w qf := by
  refine ⟨(), trivial, (), trivial, (univAutomaton Γ).hasRun_iff.mpr ⟨fun _ => (), ?_, rfl, rfl⟩⟩
  exact (univAutomaton Γ).isRun_iff.mpr ⟨fun _ _ => trivial, fun _ _ _ => trivial⟩

theorem univAutomaton_language (α : Ordinal.{u}) (Γ : Type v) [Inhabited Γ] :
    (univAutomaton Γ).language α = Set.univ := by
  ext w
  rw [(univAutomaton Γ).mem_language_iff]
  simp only [Set.mem_univ, iff_true]
  exact univAutomaton_accepts α Γ w.toFun

/-- Empty automaton (empty state space) accepting no words. -/
def emptyAutomaton (Γ : Type v) : OrdinalAutomaton PEmpty Γ where
  init := ∅
  accept := ∅
  step := fun _ _ _ => False
  limStep := fun _ _ => False

theorem emptyAutomaton_language (α : Ordinal.{u}) (Γ : Type v) [Inhabited Γ] :
    (emptyAutomaton Γ).language α = ∅ := by
  ext w
  rw [(emptyAutomaton Γ).mem_language_iff]
  simp only [Set.mem_empty_iff_false, iff_false, not_exists]
  intro q; exact q.elim

/-- Product automaton recognizing the intersection of two languages. -/
def interAutomaton {Q₁ : Type w} {Q₂ : Type w'} {Γ : Type v}
    (A₁ : OrdinalAutomaton Q₁ Γ) (A₂ : OrdinalAutomaton Q₂ Γ) :
    OrdinalAutomaton (Q₁ × Q₂) Γ where
  init := {p | p.1 ∈ A₁.init ∧ p.2 ∈ A₂.init}
  accept := {p | p.1 ∈ A₁.accept ∧ p.2 ∈ A₂.accept}
  step := fun p a p' => A₁.step p.1 a p'.1 ∧ A₂.step p.2 a p'.2
  limStep := fun P p' => A₁.limStep (Prod.fst '' P) p'.1 ∧ A₂.limStep (Prod.snd '' P) p'.2

theorem interAutomaton_accepts_iff {α : Ordinal.{u}} {Q₁ : Type w} {Q₂ : Type w'} {Γ : Type v}
    [Finite Q₁] [Finite Q₂] (A₁ : OrdinalAutomaton Q₁ Γ) (A₂ : OrdinalAutomaton Q₂ Γ)
    (w : Iio α → Γ) :
    (∃ q₀ ∈ (interAutomaton A₁ A₂).init, ∃ qf ∈ (interAutomaton A₁ A₂).accept,
        (interAutomaton A₁ A₂).HasRun q₀ w qf) ↔
      (∃ q₀ ∈ A₁.init, ∃ qf ∈ A₁.accept, A₁.HasRun q₀ w qf) ∧
      (∃ q₀ ∈ A₂.init, ∃ qf ∈ A₂.accept, A₂.HasRun q₀ w qf) := by
  constructor
  · rintro ⟨⟨a₀, b₀⟩, ⟨ha₀, hb₀⟩, ⟨af, bf⟩, ⟨haf, hbf⟩, hrun⟩
    obtain ⟨r, hr, hr0, hrα⟩ := (interAutomaton A₁ A₂).hasRun_iff.mp hrun
    obtain ⟨hs, hl⟩ := (interAutomaton A₁ A₂).isRun_iff.mp hr
    refine ⟨⟨a₀, ha₀, af, haf, A₁.hasRun_iff.mpr ⟨fun t => (r t).1, A₁.isRun_iff.mpr ⟨?_, ?_⟩,
        congrArg Prod.fst hr0, congrArg Prod.fst hrα⟩⟩,
      ⟨b₀, hb₀, bf, hbf, A₂.hasRun_iff.mpr ⟨fun t => (r t).2, A₂.isRun_iff.mpr ⟨?_, ?_⟩,
        congrArg Prod.snd hr0, congrArg Prod.snd hrα⟩⟩⟩
    · intro β hβ; exact (hs β hβ).1
    · intro β hβ hβlim
      rw [← limSet_comp_eq Prod.fst r hβlim]
      exact (hl β hβ hβlim).1
    · intro β hβ; exact (hs β hβ).2
    · intro β hβ hβlim
      rw [← limSet_comp_eq Prod.snd r hβlim]
      exact (hl β hβ hβlim).2
  · rintro ⟨⟨a₀, ha₀, af, haf, hrun₁⟩, ⟨b₀, hb₀, bf, hbf, hrun₂⟩⟩
    obtain ⟨r₁, hr₁, h0₁, hα₁⟩ := A₁.hasRun_iff.mp hrun₁
    obtain ⟨r₂, hr₂, h0₂, hα₂⟩ := A₂.hasRun_iff.mp hrun₂
    obtain ⟨hs₁, hl₁⟩ := A₁.isRun_iff.mp hr₁
    obtain ⟨hs₂, hl₂⟩ := A₂.isRun_iff.mp hr₂
    refine ⟨(a₀, b₀), ⟨ha₀, hb₀⟩, (af, bf), ⟨haf, hbf⟩,
      (interAutomaton A₁ A₂).hasRun_iff.mpr ⟨fun t => (r₁ t, r₂ t),
        (interAutomaton A₁ A₂).isRun_iff.mpr ⟨?_, ?_⟩, Prod.ext h0₁ h0₂, Prod.ext hα₁ hα₂⟩⟩
    · intro β hβ; exact ⟨hs₁ β hβ, hs₂ β hβ⟩
    · intro β hβ hβlim
      have h1 : Prod.fst '' limSet (fun t => (r₁ t, r₂ t)) β = limSet r₁ β :=
        limSet_comp_eq Prod.fst (fun t => (r₁ t, r₂ t)) hβlim
      have h2 : Prod.snd '' limSet (fun t => (r₁ t, r₂ t)) β = limSet r₂ β :=
        limSet_comp_eq Prod.snd (fun t => (r₁ t, r₂ t)) hβlim
      exact ⟨h1 ▸ hl₁ β hβ hβlim, h2 ▸ hl₂ β hβ hβlim⟩

theorem interAutomaton_language {α : Ordinal.{u}} {Q₁ : Type w} {Q₂ : Type w'} {Γ : Type v}
    [Finite Q₁] [Finite Q₂] [Inhabited Γ]
    (A₁ : OrdinalAutomaton Q₁ Γ) (A₂ : OrdinalAutomaton Q₂ Γ) :
    (interAutomaton A₁ A₂).language α = A₁.language α ∩ A₂.language α := by
  ext w
  rw [Set.mem_inter_iff, (interAutomaton A₁ A₂).mem_language_iff,
    A₁.mem_language_iff, A₂.mem_language_iff]
  exact interAutomaton_accepts_iff A₁ A₂ w.toFun

theorem interAutomaton_rel {α : Ordinal.{u}} {Q₁ : Type w} {Q₂ : Type w'} {Γ : Type v}
    [Finite Q₁] [Finite Q₂] [Inhabited Γ] {r : ℕ}
    (A₁ : OrdinalAutomaton Q₁ (Fin r → Γ)) (A₂ : OrdinalAutomaton Q₂ (Fin r → Γ)) :
    (interAutomaton A₁ A₂).rel α = A₁.rel α ∩ A₂.rel α := by
  ext ws
  rw [Set.mem_inter_iff, (interAutomaton A₁ A₂).mem_rel_iff, A₁.mem_rel_iff, A₂.mem_rel_iff,
    interAutomaton_language]
  rfl

/-- Disjoint-sum automaton recognizing the union of two languages. -/
def unionAutomaton {Q₁ : Type w} {Q₂ : Type w'} {Γ : Type v}
    (A₁ : OrdinalAutomaton Q₁ Γ) (A₂ : OrdinalAutomaton Q₂ Γ) :
    OrdinalAutomaton (Q₁ ⊕ Q₂) Γ where
  init := (Sum.inl '' A₁.init) ∪ (Sum.inr '' A₂.init)
  accept := (Sum.inl '' A₁.accept) ∪ (Sum.inr '' A₂.accept)
  step := fun q a q' =>
    match q, q' with
    | .inl s, .inl s' => A₁.step s a s'
    | .inr s, .inr s' => A₂.step s a s'
    | _, _ => False
  limStep := fun P q' =>
    P.Nonempty ∧
    match q' with
    | .inl s' => (∀ p ∈ P, p.isLeft) ∧ A₁.limStep (Sum.inl ⁻¹' P) s'
    | .inr s' => (∀ p ∈ P, p.isRight) ∧ A₂.limStep (Sum.inr ⁻¹' P) s'

theorem unionAutomaton_accepts_iff {α : Ordinal.{u}} {Q₁ : Type w} {Q₂ : Type w'} {Γ : Type v}
    [Finite Q₁] [Finite Q₂] (A₁ : OrdinalAutomaton Q₁ Γ) (A₂ : OrdinalAutomaton Q₂ Γ)
    (w : Iio α → Γ) :
    (∃ q₀ ∈ (unionAutomaton A₁ A₂).init, ∃ qf ∈ (unionAutomaton A₁ A₂).accept,
        (unionAutomaton A₁ A₂).HasRun q₀ w qf) ↔
      (∃ q₀ ∈ A₁.init, ∃ qf ∈ A₁.accept, A₁.HasRun q₀ w qf) ∨
      (∃ q₀ ∈ A₂.init, ∃ qf ∈ A₂.accept, A₂.HasRun q₀ w qf) := by
  constructor
  · rintro ⟨q₀, hq₀, qf, hqf, hrun⟩
    obtain ⟨r, hr, hr0, hrα⟩ := (unionAutomaton A₁ A₂).hasRun_iff.mp hrun
    obtain ⟨hs, hl⟩ := (unionAutomaton A₁ A₂).isRun_iff.mp hr
    rcases hq₀ with ⟨a₀, ha₀, rfl⟩ | ⟨b₀, hb₀, rfl⟩
    · have hall : ∀ β (h : β ≤ α), ∃ a : Q₁, r ⟨β, mem_Iic.mpr h⟩ = .inl a := by
        intro β
        induction β using WellFoundedLT.induction with
        | ind β ih =>
          intro hβ
          rcases eq_or_ne β 0 with rfl | hne
          · exact ⟨a₀, hr0⟩
          · by_cases hlim : Order.IsSuccLimit β
            · have htr := hl β hβ hlim
              cases hval : r ⟨β, mem_Iic.mpr hβ⟩ with
              | inl a => exact ⟨a, rfl⟩
              | inr b =>
                rw [hval] at htr
                obtain ⟨p, hp⟩ := htr.1
                obtain ⟨ξ, _, h2, hle, rfl⟩ := mem_limSet_iff.mp hp 0 hlim.bot_lt
                obtain ⟨a, ha⟩ := ih ξ h2 hle
                have hR : (r ⟨ξ, mem_Iic.mpr hle⟩).isRight := htr.2.1 _ hp
                rw [ha] at hR; simp at hR
            · have hnot_pre : ¬ Order.IsSuccPrelimit β := fun hpre =>
                hlim ⟨fun hmin => hne (le_antisymm (hmin zero_le) zero_le), hpre⟩
              rw [Order.not_isSuccPrelimit_iff] at hnot_pre
              rcases hnot_pre with ⟨γ, hγ⟩
              have hβeq : β = γ + 1 := by rw [← Order.succ_eq_add_one, hγ.succ_eq]
              have hγlt : γ < β := by rw [hβeq]; exact Order.lt_succ γ
              obtain ⟨a, ha⟩ := ih γ hγlt (hγlt.le.trans hβ)
              have hst := hs γ (hγlt.trans_le hβ)
              have hreq : r ⟨β, mem_Iic.mpr hβ⟩ =
                  r ⟨γ + 1, mem_Iic.mpr (Order.succ_le_of_lt (hγlt.trans_le hβ))⟩ := by
                congr 1; ext; exact hβeq
              rw [ha] at hst
              cases hval : r ⟨γ + 1, mem_Iic.mpr (Order.succ_le_of_lt (hγlt.trans_le hβ))⟩ with
              | inl a' => exact ⟨a', hreq.trans hval⟩
              | inr b' => rw [hval] at hst; exact False.elim hst
      choose r₁ hr₁ using fun t : Iic α => hall t.1 (mem_Iic.mp t.2)
      left
      obtain ⟨af, haf, hqfeq⟩ : ∃ af ∈ A₁.accept, qf = .inl af := by
        rcases hqf with ⟨af, haf, rfl⟩ | ⟨bf, _, rfl⟩
        · exact ⟨af, haf, rfl⟩
        · have h := hr₁ ⟨α, mem_Iic.mpr le_rfl⟩
          rw [hrα] at h; exact absurd h (by simp)
      refine ⟨a₀, ha₀, af, haf, A₁.hasRun_iff.mpr ⟨r₁, A₁.isRun_iff.mpr ⟨?_, ?_⟩, ?_, ?_⟩⟩
      · intro β hβ
        have hst := hs β hβ
        rw [hr₁ ⟨β, mem_Iic.mpr hβ.le⟩,
          hr₁ ⟨β + 1, mem_Iic.mpr (Order.succ_le_of_lt hβ)⟩] at hst
        exact hst
      · intro β hβ hβlim
        have htr := hl β hβ hβlim
        rw [hr₁ ⟨β, mem_Iic.mpr hβ⟩] at htr
        have hpre : Sum.inl ⁻¹' limSet r β = limSet r₁ β := by
          ext a; rw [Set.mem_preimage, mem_limSet_iff, mem_limSet_iff]
          constructor <;> intro ha β' hβ' <;> obtain ⟨ξ, h1, h2, hle, hval⟩ := ha β' hβ'
          · exact ⟨ξ, h1, h2, hle, Sum.inl.inj ((hr₁ ⟨ξ, mem_Iic.mpr hle⟩).symm.trans hval)⟩
          · exact ⟨ξ, h1, h2, hle, (hr₁ ⟨ξ, mem_Iic.mpr hle⟩).trans (congrArg Sum.inl hval)⟩
        rw [← hpre]; exact htr.2.2
      · exact Sum.inl.inj ((hr₁ ⟨0, mem_Iic.mpr zero_le⟩).symm.trans hr0)
      · exact Sum.inl.inj ((hr₁ ⟨α, mem_Iic.mpr le_rfl⟩).symm.trans (hrα.trans hqfeq))
    · have hall : ∀ β (h : β ≤ α), ∃ b : Q₂, r ⟨β, mem_Iic.mpr h⟩ = .inr b := by
        intro β
        induction β using WellFoundedLT.induction with
        | ind β ih =>
          intro hβ
          rcases eq_or_ne β 0 with rfl | hne
          · exact ⟨b₀, hr0⟩
          · by_cases hlim : Order.IsSuccLimit β
            · have htr := hl β hβ hlim
              cases hval : r ⟨β, mem_Iic.mpr hβ⟩ with
              | inr b => exact ⟨b, rfl⟩
              | inl a =>
                rw [hval] at htr
                obtain ⟨p, hp⟩ := htr.1
                obtain ⟨ξ, _, h2, hle, rfl⟩ := mem_limSet_iff.mp hp 0 hlim.bot_lt
                obtain ⟨b, hb⟩ := ih ξ h2 hle
                have hL : (r ⟨ξ, mem_Iic.mpr hle⟩).isLeft := htr.2.1 _ hp
                rw [hb] at hL; simp at hL
            · have hnot_pre : ¬ Order.IsSuccPrelimit β := fun hpre =>
                hlim ⟨fun hmin => hne (le_antisymm (hmin zero_le) zero_le), hpre⟩
              rw [Order.not_isSuccPrelimit_iff] at hnot_pre
              rcases hnot_pre with ⟨γ, hγ⟩
              have hβeq : β = γ + 1 := by rw [← Order.succ_eq_add_one, hγ.succ_eq]
              have hγlt : γ < β := by rw [hβeq]; exact Order.lt_succ γ
              obtain ⟨b, hb⟩ := ih γ hγlt (hγlt.le.trans hβ)
              have hst := hs γ (hγlt.trans_le hβ)
              have hreq : r ⟨β, mem_Iic.mpr hβ⟩ =
                  r ⟨γ + 1, mem_Iic.mpr (Order.succ_le_of_lt (hγlt.trans_le hβ))⟩ := by
                congr 1; ext; exact hβeq
              rw [hb] at hst
              cases hval : r ⟨γ + 1, mem_Iic.mpr (Order.succ_le_of_lt (hγlt.trans_le hβ))⟩ with
              | inr b' => exact ⟨b', hreq.trans hval⟩
              | inl a' => rw [hval] at hst; exact False.elim hst
      choose r₂ hr₂ using fun t : Iic α => hall t.1 (mem_Iic.mp t.2)
      right
      obtain ⟨bf, hbf, hqfeq⟩ : ∃ bf ∈ A₂.accept, qf = .inr bf := by
        rcases hqf with ⟨af, _, rfl⟩ | ⟨bf, hbf, rfl⟩
        · have h := hr₂ ⟨α, mem_Iic.mpr le_rfl⟩
          rw [hrα] at h; exact absurd h (by simp)
        · exact ⟨bf, hbf, rfl⟩
      refine ⟨b₀, hb₀, bf, hbf, A₂.hasRun_iff.mpr ⟨r₂, A₂.isRun_iff.mpr ⟨?_, ?_⟩, ?_, ?_⟩⟩
      · intro β hβ
        have hst := hs β hβ
        rw [hr₂ ⟨β, mem_Iic.mpr hβ.le⟩,
          hr₂ ⟨β + 1, mem_Iic.mpr (Order.succ_le_of_lt hβ)⟩] at hst
        exact hst
      · intro β hβ hβlim
        have htr := hl β hβ hβlim
        rw [hr₂ ⟨β, mem_Iic.mpr hβ⟩] at htr
        have hpre : Sum.inr ⁻¹' limSet r β = limSet r₂ β := by
          ext b; rw [Set.mem_preimage, mem_limSet_iff, mem_limSet_iff]
          constructor <;> intro hb β' hβ' <;> obtain ⟨ξ, h1, h2, hle, hval⟩ := hb β' hβ'
          · exact ⟨ξ, h1, h2, hle, Sum.inr.inj ((hr₂ ⟨ξ, mem_Iic.mpr hle⟩).symm.trans hval)⟩
          · exact ⟨ξ, h1, h2, hle, (hr₂ ⟨ξ, mem_Iic.mpr hle⟩).trans (congrArg Sum.inr hval)⟩
        rw [← hpre]; exact htr.2.2
      · exact Sum.inr.inj ((hr₂ ⟨0, mem_Iic.mpr zero_le⟩).symm.trans hr0)
      · exact Sum.inr.inj ((hr₂ ⟨α, mem_Iic.mpr le_rfl⟩).symm.trans (hrα.trans hqfeq))
  · rintro (⟨a₀, ha₀, af, haf, hrun₁⟩ | ⟨b₀, hb₀, bf, hbf, hrun₂⟩)
    · obtain ⟨r₁, hr₁, h0₁, hα₁⟩ := A₁.hasRun_iff.mp hrun₁
      obtain ⟨hs₁, hl₁⟩ := A₁.isRun_iff.mp hr₁
      refine ⟨.inl a₀, Or.inl ⟨a₀, ha₀, rfl⟩, .inl af, Or.inl ⟨af, haf, rfl⟩,
        (unionAutomaton A₁ A₂).hasRun_iff.mpr ⟨fun t => .inl (r₁ t),
          (unionAutomaton A₁ A₂).isRun_iff.mpr ⟨?_, ?_⟩, congrArg Sum.inl h0₁,
          congrArg Sum.inl hα₁⟩⟩
      · intro β hβ; exact hs₁ β hβ
      · intro β hβ hβlim
        refine ⟨limSet_nonempty_at (fun t => Sum.inl (r₁ t)) hβlim hβ, ?_, ?_⟩
        · intro p hp
          obtain ⟨ξ, _, _, _, rfl⟩ := mem_limSet_iff.mp hp 0 hβlim.bot_lt; rfl
        · have hpre : (Sum.inl (β := Q₂)) ⁻¹' limSet (fun t => Sum.inl (r₁ t)) β = limSet r₁ β := by
            ext a; rw [Set.mem_preimage, mem_limSet_iff, mem_limSet_iff]
            constructor <;> intro ha β' hβ' <;> obtain ⟨ξ, h1, h2, hle, hval⟩ := ha β' hβ'
            · exact ⟨ξ, h1, h2, hle, Sum.inl.inj hval⟩
            · exact ⟨ξ, h1, h2, hle, congrArg Sum.inl hval⟩
          rw [hpre]; exact hl₁ β hβ hβlim
    · obtain ⟨r₂, hr₂, h0₂, hα₂⟩ := A₂.hasRun_iff.mp hrun₂
      obtain ⟨hs₂, hl₂⟩ := A₂.isRun_iff.mp hr₂
      refine ⟨.inr b₀, Or.inr ⟨b₀, hb₀, rfl⟩, .inr bf, Or.inr ⟨bf, hbf, rfl⟩,
        (unionAutomaton A₁ A₂).hasRun_iff.mpr ⟨fun t => .inr (r₂ t),
          (unionAutomaton A₁ A₂).isRun_iff.mpr ⟨?_, ?_⟩, congrArg Sum.inr h0₂,
          congrArg Sum.inr hα₂⟩⟩
      · intro β hβ; exact hs₂ β hβ
      · intro β hβ hβlim
        refine ⟨limSet_nonempty_at (fun t => Sum.inr (r₂ t)) hβlim hβ, ?_, ?_⟩
        · intro p hp
          obtain ⟨ξ, _, _, _, rfl⟩ := mem_limSet_iff.mp hp 0 hβlim.bot_lt; rfl
        · have hpre : (Sum.inr (α := Q₁)) ⁻¹' limSet (fun t => Sum.inr (r₂ t)) β = limSet r₂ β := by
            ext b; rw [Set.mem_preimage, mem_limSet_iff, mem_limSet_iff]
            constructor <;> intro hb β' hβ' <;> obtain ⟨ξ, h1, h2, hle, hval⟩ := hb β' hβ'
            · exact ⟨ξ, h1, h2, hle, Sum.inr.inj hval⟩
            · exact ⟨ξ, h1, h2, hle, congrArg Sum.inr hval⟩
          rw [hpre]; exact hl₂ β hβ hβlim

theorem unionAutomaton_language {α : Ordinal.{u}} {Q₁ : Type w} {Q₂ : Type w'} {Γ : Type v}
    [Finite Q₁] [Finite Q₂] [Inhabited Γ]
    (A₁ : OrdinalAutomaton Q₁ Γ) (A₂ : OrdinalAutomaton Q₂ Γ) :
    (unionAutomaton A₁ A₂).language α = A₁.language α ∪ A₂.language α := by
  ext w
  rw [Set.mem_union, (unionAutomaton A₁ A₂).mem_language_iff,
    A₁.mem_language_iff, A₂.mem_language_iff]
  exact unionAutomaton_accepts_iff A₁ A₂ w.toFun

theorem unionAutomaton_rel {α : Ordinal.{u}} {Q₁ : Type w} {Q₂ : Type w'} {Γ : Type v}
    [Finite Q₁] [Finite Q₂] [Inhabited Γ] {r : ℕ}
    (A₁ : OrdinalAutomaton Q₁ (Fin r → Γ)) (A₂ : OrdinalAutomaton Q₂ (Fin r → Γ)) :
    (unionAutomaton A₁ A₂).rel α = A₁.rel α ∪ A₂.rel α := by
  ext ws
  rw [Set.mem_union, (unionAutomaton A₁ A₂).mem_rel_iff, A₁.mem_rel_iff, A₂.mem_rel_iff,
    unionAutomaton_language]
  rfl

/-- Pullback of an automaton along a letter-relabeling map `f : Γ' → Γ`. -/
def mapAlphabetAutomaton {Q : Type w} {Γ Γ' : Type v}
    (f : Γ' → Γ) (A : OrdinalAutomaton Q Γ) : OrdinalAutomaton Q Γ' where
  init := A.init
  accept := A.accept
  step := fun q a q' => A.step q (f a) q'
  limStep := A.limStep

theorem mapAlphabetAutomaton_accepts_iff {α : Ordinal.{u}} {Q : Type w} {Γ Γ' : Type v}
    (f : Γ' → Γ) (A : OrdinalAutomaton Q Γ) (w : Iio α → Γ') :
    (∃ q₀ ∈ (mapAlphabetAutomaton f A).init, ∃ qf ∈ (mapAlphabetAutomaton f A).accept,
        (mapAlphabetAutomaton f A).HasRun q₀ w qf) ↔
      ∃ q₀ ∈ A.init, ∃ qf ∈ A.accept, A.HasRun q₀ (fun β => f (w β)) qf := by
  constructor <;> rintro ⟨q₀, hq₀, qf, hqf, hrun⟩
  · obtain ⟨r, hr, h0, hα⟩ := (mapAlphabetAutomaton f A).hasRun_iff.mp hrun
    obtain ⟨hs, hl⟩ := (mapAlphabetAutomaton f A).isRun_iff.mp hr
    exact ⟨q₀, hq₀, qf, hqf, A.hasRun_iff.mpr ⟨r, A.isRun_iff.mpr ⟨hs, hl⟩, h0, hα⟩⟩
  · obtain ⟨r, hr, h0, hα⟩ := A.hasRun_iff.mp hrun
    obtain ⟨hs, hl⟩ := A.isRun_iff.mp hr
    exact ⟨q₀, hq₀, qf, hqf, (mapAlphabetAutomaton f A).hasRun_iff.mpr
      ⟨r, (mapAlphabetAutomaton f A).isRun_iff.mpr ⟨hs, hl⟩, h0, hα⟩⟩

/-- Coordinate reindexing of an `s`-ary relation automaton along `g : Fin s → Fin r`. -/
def reindexAutomaton {Q : Type w} {Γ : Type v} {r s : ℕ}
    (g : Fin s → Fin r) (A : OrdinalAutomaton Q (Fin s → Γ)) :
    OrdinalAutomaton Q (Fin r → Γ) :=
  mapAlphabetAutomaton (fun a i => a (g i)) A

theorem reindexAutomaton_rel {α : Ordinal.{u}} {Q : Type w} {Γ : Type v} [Inhabited Γ]
    {r s : ℕ} (g : Fin s → Fin r) (A : OrdinalAutomaton Q (Fin s → Γ)) :
    (reindexAutomaton g A).rel α = {ws : Fin r → FinOrdinalWord α Γ | (ws ∘ g) ∈ A.rel α} := by
  ext ws
  rw [(reindexAutomaton g A).mem_rel_iff, (reindexAutomaton g A).mem_language_iff,
    mem_ofPred_eq, A.mem_rel_iff, A.mem_language_iff, reindexAutomaton,
    mapAlphabetAutomaton_accepts_iff]
  have hfun : (fun β i => (FinOrdinalWord.convolve ws).toFun β (g i)) =
      (FinOrdinalWord.convolve (ws ∘ g)).toFun := by
    funext β i
    exact (FinOrdinalWord.convolve_apply ws β (g i)).trans
      (FinOrdinalWord.convolve_apply (ws ∘ g) β i).symm
  rw [hfun]

/-- 1-state equality automaton recognizing `ws 0 = ws 1`. -/
def eqAutomaton (Γ : Type v) : OrdinalAutomaton Unit (Fin 2 → Γ) where
  init := Set.univ
  accept := Set.univ
  step := fun _ a _ => a 0 = a 1
  limStep := fun _ _ => True

theorem eqAutomaton_rel (α : Ordinal.{u}) (Γ : Type v) [Inhabited Γ] :
    (eqAutomaton Γ).rel α = {ws : Fin 2 → FinOrdinalWord α Γ | ws 0 = ws 1} := by
  ext ws
  rw [(eqAutomaton Γ).mem_rel_iff, (eqAutomaton Γ).mem_language_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨_, _, _, _, hrun⟩
    obtain ⟨r, hr, _, _⟩ := (eqAutomaton Γ).hasRun_iff.mp hrun
    obtain ⟨hs, _⟩ := (eqAutomaton Γ).isRun_iff.mp hr
    ext ⟨β, hβ⟩
    have h := hs β hβ
    dsimp only [eqAutomaton] at h
    rwa [FinOrdinalWord.convolve_apply, FinOrdinalWord.convolve_apply] at h
  · intro heq
    refine ⟨(), trivial, (), trivial, (eqAutomaton Γ).hasRun_iff.mpr
      ⟨fun _ => (), (eqAutomaton Γ).isRun_iff.mpr ⟨?_, fun _ _ _ => trivial⟩, rfl, rfl⟩⟩
    intro β hβ
    dsimp only [eqAutomaton]
    rw [FinOrdinalWord.convolve_apply, FinOrdinalWord.convolve_apply, heq]

/-- Finite-support existential projection eliminating coordinate `0` of an `(r + 1)`-ary relation
automaton. The Boolean flag records whether the last guessed letter was non-blank and is forbidden
from being `true` in any limit set, enforcing finite support on every ordinal `α`. -/
def projAutomaton {Q : Type w} {Γ : Type v} [Inhabited Γ] {r : ℕ}
    (A : OrdinalAutomaton Q (Fin (r + 1) → Γ)) :
    OrdinalAutomaton (Q × Bool) (Fin r → Γ) where
  init := {p | p.1 ∈ A.init ∧ p.2 = false}
  accept := {p | p.1 ∈ A.accept}
  step := fun p a p' =>
    ∃ c : Γ, A.step p.1 (Fin.cons c a) p'.1 ∧ (p'.2 = true ↔ c ≠ default)
  limStep := fun P p' =>
    (∀ x ∈ P, x.2 = false) ∧ p'.2 = false ∧ A.limStep (Prod.fst '' P) p'.1

private theorem exists_strictMono_nat_of_infinite {S : Set Ordinal.{u}} (hinf : S.Infinite) :
    ∃ ξ : ℕ → Ordinal.{u}, StrictMono ξ ∧ ∀ n, ξ n ∈ S := by
  classical
  have hne : ∀ F : Finset Ordinal.{u}, ({x | x ∈ S ∧ x ∉ F} : Set Ordinal.{u}).Nonempty := fun F =>
    (Set.Infinite.sdiff hinf F.finite_toSet).nonempty
  let pick (F : Finset Ordinal.{u}) : Ordinal.{u} :=
    WellFoundedLT.min {x | x ∈ S ∧ x ∉ F} (hne F)
  have hpick_mem : ∀ F, pick F ∈ S ∧ pick F ∉ F := fun F =>
    wellFounded_lt.min_mem {x | x ∈ S ∧ x ∉ F} (hne F)
  have hpick_le : ∀ F x, x ∈ S → x ∉ F → pick F ≤ x := fun F x hxS hxF =>
    WellFoundedLT.min_le (s := {y | y ∈ S ∧ y ∉ F}) ⟨hxS, hxF⟩
  let stepF : ℕ → Finset Ordinal.{u} := Nat.rec ∅ (fun _ F => insert (pick F) F)
  let seq : ℕ → Ordinal.{u} := fun n => pick (stepF n)
  have hstep_succ : ∀ n, stepF (n + 1) = insert (seq n) (stepF n) := fun _ => rfl
  have hstep_mono : Monotone stepF := monotone_nat_of_le_succ fun n => by
    rw [hstep_succ]; exact Finset.subset_insert _ _
  have hseq_mem_S : ∀ n, seq n ∈ S := fun n => (hpick_mem (stepF n)).1
  have hseq_not_mem : ∀ n, seq n ∉ stepF n := fun n => (hpick_mem (stepF n)).2
  have hseq_mem_succ : ∀ {i n : ℕ}, i < n → seq i ∈ stepF n := fun {i n} hin =>
    hstep_mono (Nat.succ_le_of_lt hin) (by rw [hstep_succ]; exact Finset.mem_insert_self _ _)
  have hseq_ne : ∀ {i n : ℕ}, i < n → seq n ≠ seq i := fun hin heq =>
    hseq_not_mem _ (heq.symm ▸ hseq_mem_succ hin)
  have hseq_le : ∀ {i n : ℕ}, i < n → seq i ≤ seq n := fun hin =>
    hpick_le (stepF _) (seq _) (hseq_mem_S _) (fun hmem => hseq_not_mem _ (hstep_mono hin.le hmem))
  exact ⟨seq, fun _ _ hin => lt_of_le_of_ne (hseq_le hin) (hseq_ne hin).symm, hseq_mem_S⟩

theorem projAutomaton_rel {α : Ordinal.{u}} {Q : Type w} {Γ : Type v} [Finite Q] [Inhabited Γ]
    {r : ℕ} (A : OrdinalAutomaton Q (Fin (r + 1) → Γ)) :
    (projAutomaton A).rel α =
      {ws : Fin r → FinOrdinalWord α Γ | ∃ w : FinOrdinalWord α Γ, Fin.cons w ws ∈ A.rel α} := by
  classical
  ext ws
  rw [(projAutomaton A).mem_rel_iff, (projAutomaton A).mem_language_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨q₀, b₀⟩, ⟨hq₀, _⟩, ⟨qf, bf⟩, hqf, hrun⟩
    obtain ⟨R, hR, hR0, hRα⟩ := (projAutomaton A).hasRun_iff.mp hrun
    obtain ⟨hs, hl⟩ := (projAutomaton A).isRun_iff.mp hR
    have hex_c : ∀ β : Iio α, ∃ c : Γ,
        A.step (R ⟨β.1, mem_Iic.mpr (mem_Iio.mp β.2).le⟩).1
          (Fin.cons c ((FinOrdinalWord.convolve ws).toFun β))
          (R ⟨β.1 + 1, mem_Iic.mpr (Order.succ_le_of_lt (mem_Iio.mp β.2))⟩).1 ∧
        ((R ⟨β.1 + 1, mem_Iic.mpr (Order.succ_le_of_lt (mem_Iio.mp β.2))⟩).2 = true ↔
          c ≠ default) := fun β => hs β.1 (mem_Iio.mp β.2)
    choose wfun hw_step hw_flag using hex_c
    have hfin_supp : {β : Iio α | wfun β ≠ default}.Finite := by
      by_contra hinf
      let S : Set Ordinal.{u} := Subtype.val '' {β : Iio α | wfun β ≠ default}
      have hS_inf : S.Infinite := Set.Infinite.image Subtype.val_injective.injOn hinf
      obtain ⟨ξ, hξ_mono, hξ_mem⟩ := exists_strictMono_nat_of_infinite hS_inf
      have hξ_lt : ∀ n, ξ n < α := fun n => by
        obtain ⟨β, _, hval⟩ := hξ_mem n; exact hval ▸ β.2
      have hξ_ne : ∀ n, wfun ⟨ξ n, hξ_lt n⟩ ≠ default := fun n => by
        obtain ⟨β, hβne, hval⟩ := hξ_mem n
        have : β = ⟨ξ n, hξ_lt n⟩ := Subtype.ext hval
        exact this ▸ hβne
      set lam := ⨆ n : ℕ, ξ n
      have hlam_le : lam ≤ α := ciSup_le fun n => (hξ_lt n).le
      have hbdd : BddAbove (range ξ) := ⟨α, by rintro _ ⟨n, rfl⟩; exact (hξ_lt n).le⟩
      have hlam_lim : Order.IsSuccLimit lam := by
        refine ⟨fun hmin => ?_, Order.isSuccPrelimit_iff_succ_lt.mpr ?_⟩
        · have h0lt : ξ 0 < ξ 1 := hξ_mono (Nat.lt_succ_self 0)
          have hle1 : ξ 1 ≤ lam := le_ciSup hbdd 1
          exact not_lt_of_ge (hmin zero_le) (lt_of_le_of_lt zero_le (h0lt.trans_le hle1))
        · intro γ hγ
          have hex : ∃ n, γ < ξ n := by
            by_contra hnone; push Not at hnone
            exact not_lt_of_ge (ciSup_le hnone) hγ
          rcases hex with ⟨n, hn⟩
          exact (Order.succ_le_of_lt hn).trans_lt
            ((hξ_mono (Nat.lt_succ_self n)).trans_le (le_ciSup hbdd (n + 1)))
      have htr := hl lam hlam_le hlam_lim
      have htrue_lim : true ∈ limSet (fun t => (R t).2) lam := by
        rw [mem_limSet_iff]
        intro β' hβ'
        have hex : ∃ n, β' < ξ n := by
          by_contra hnone; push Not at hnone
          exact not_lt_of_ge (ciSup_le hnone) hβ'
        rcases hex with ⟨n, hn⟩
        have hlt1 : β' < ξ n + 1 := hn.trans (Order.lt_succ _)
        have hlt2 : ξ n + 1 < lam :=
          (Order.succ_le_of_lt (hξ_mono (Nat.lt_succ_self n))).trans_lt
            ((hξ_mono (Nat.lt_succ_self (n + 1))).trans_le (le_ciSup hbdd (n + 2)))
        refine ⟨ξ n + 1, hlt1, hlt2, hlt2.le.trans hlam_le, ?_⟩
        exact (hw_flag ⟨ξ n, hξ_lt n⟩).mpr (hξ_ne n)
      rw [← limSet_comp_eq Prod.snd R hlam_lim] at htrue_lim
      rcases htrue_lim with ⟨p, hp_mem, hp_snd⟩
      have hfalse := htr.1 p hp_mem
      rw [hp_snd] at hfalse
      exact Bool.noConfusion hfalse
    let w : FinOrdinalWord α Γ := ⟨wfun, hfin_supp⟩
    refine ⟨w, ?_⟩
    rw [A.mem_rel_iff, A.mem_language_iff]
    refine ⟨q₀, hq₀, qf, hqf, A.hasRun_iff.mpr ⟨fun t => (R t).1, A.isRun_iff.mpr ⟨?_, ?_⟩,
      congrArg Prod.fst hR0, congrArg Prod.fst hRα⟩⟩
    · intro β hβ
      have hconv : (FinOrdinalWord.convolve (Fin.cons w ws)).toFun ⟨β, mem_Iio.mpr hβ⟩ =
          Fin.cons (wfun ⟨β, mem_Iio.mpr hβ⟩)
            ((FinOrdinalWord.convolve ws).toFun ⟨β, mem_Iio.mpr hβ⟩) := by
        funext i
        refine Fin.cases ?_ ?_ i
        · exact FinOrdinalWord.convolve_apply (Fin.cons w ws) ⟨β, mem_Iio.mpr hβ⟩ 0
        · intro j
          exact (FinOrdinalWord.convolve_apply (Fin.cons w ws) ⟨β, mem_Iio.mpr hβ⟩ j.succ).trans
            (FinOrdinalWord.convolve_apply ws ⟨β, mem_Iio.mpr hβ⟩ j).symm
      rw [hconv]
      exact hw_step ⟨β, mem_Iio.mpr hβ⟩
    · intro β hβ hβlim
      rw [← limSet_comp_eq Prod.fst R hβlim]
      exact (hl β hβ hβlim).2.2
  · rintro ⟨w, hw⟩
    rw [A.mem_rel_iff, A.mem_language_iff] at hw
    obtain ⟨q₀, hq₀, qf, hqf, hrun⟩ := hw
    obtain ⟨rA, hrA, h0A, hαA⟩ := A.hasRun_iff.mp hrun
    obtain ⟨hsA, hlA⟩ := A.isRun_iff.mp hrA
    let flag (β : Ordinal.{u}) : Bool :=
      if h : ∃ γ : Ordinal.{u}, γ < α ∧ β = γ + 1 then
        decide (w.toFun ⟨Classical.choose h, mem_Iio.mpr (Classical.choose_spec h).1⟩ ≠ default)
      else false
    have hflag0 : flag 0 = false := by
      have hnot : ¬ ∃ γ : Ordinal.{u}, γ < α ∧ (0 : Ordinal.{u}) = γ + 1 := by
        rintro ⟨γ, _, h0⟩
        have hlt : γ < 0 := by rw [h0, ← Order.succ_eq_add_one]; exact Order.lt_succ γ
        exact not_lt_of_ge zero_le hlt
      simp [flag, hnot]
    have hflag_succ : ∀ γ (hγ : γ < α),
        flag (γ + 1) = decide (w.toFun ⟨γ, mem_Iio.mpr hγ⟩ ≠ default) := by
      intro γ hγ
      have hex : ∃ γ' : Ordinal.{u}, γ' < α ∧ γ + 1 = γ' + 1 := ⟨γ, hγ, rfl⟩
      dsimp [flag]
      simp only [hex, ↓reduceDIte]
      have heq : Classical.choose hex = γ := Order.succ_injective
        (by simpa only [Order.succ_eq_add_one] using (Classical.choose_spec hex).2.symm)
      have hval : w.toFun ⟨Classical.choose hex, mem_Iio.mpr (Classical.choose_spec hex).1⟩ =
          w.toFun ⟨γ, mem_Iio.mpr hγ⟩ := by
        congr 1; ext; exact heq
      rw [hval]
    have hflag_lim : ∀ β, Order.IsSuccLimit β → flag β = false := by
      intro β hβlim
      have hnot : ¬ ∃ γ : Ordinal.{u}, γ < α ∧ β = γ + 1 := by
        rintro ⟨γ, _, rfl⟩
        exact Order.not_isSuccLimit_succ γ (by rwa [Order.succ_eq_add_one])
      simp [flag, hnot]
    refine ⟨(q₀, false), ⟨hq₀, rfl⟩, (qf, flag α), hqf,
      (projAutomaton A).hasRun_iff.mpr ⟨fun t => (rA t, flag t.1),
        (projAutomaton A).isRun_iff.mpr ⟨?_, ?_⟩, Prod.ext h0A hflag0, Prod.ext hαA rfl⟩⟩
    · intro β hβ
      refine ⟨w.toFun ⟨β, mem_Iio.mpr hβ⟩, ?_, by rw [hflag_succ β hβ]; simp⟩
      have hconv : Fin.cons (w.toFun ⟨β, mem_Iio.mpr hβ⟩)
          ((FinOrdinalWord.convolve ws).toFun ⟨β, mem_Iio.mpr hβ⟩) =
          (FinOrdinalWord.convolve (Fin.cons w ws)).toFun ⟨β, mem_Iio.mpr hβ⟩ := by
        funext i
        refine Fin.cases ?_ ?_ i
        · exact (FinOrdinalWord.convolve_apply (Fin.cons w ws) ⟨β, mem_Iio.mpr hβ⟩ 0).symm
        · intro j
          exact (FinOrdinalWord.convolve_apply ws ⟨β, mem_Iio.mpr hβ⟩ j).trans
            (FinOrdinalWord.convolve_apply (Fin.cons w ws) ⟨β, mem_Iio.mpr hβ⟩ j.succ).symm
      rw [hconv]
      exact hsA β hβ
    · intro β hβ hβlim
      refine ⟨?_, hflag_lim β hβlim, ?_⟩
      · intro p hp
        let S := w.supp.filter (· < β)
        have htail_false : ∃ β₀ < β, ∀ ξ, β₀ < ξ → ξ < β → flag ξ = false := by
          by_cases hSne : S.Nonempty
          · let m := S.max' hSne
            have hm_lt : m < β := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
            refine ⟨m + 1, by rw [← Order.succ_eq_add_one]; exact hβlim.succ_lt hm_lt,
              fun ξ hgt hξβ => ?_⟩
            by_cases hξlim : Order.IsSuccLimit ξ
            · exact hflag_lim ξ hξlim
            · have hξne : ξ ≠ 0 := (lt_of_le_of_lt zero_le hgt).ne'
              have hnot_pre : ¬ Order.IsSuccPrelimit ξ := fun hpre =>
                hξlim ⟨fun hmin => hξne (le_antisymm (hmin zero_le) zero_le), hpre⟩
              rw [Order.not_isSuccPrelimit_iff] at hnot_pre
              rcases hnot_pre with ⟨γ, hγ⟩
              have hξeq : ξ = γ + 1 := by rw [← Order.succ_eq_add_one, hγ.succ_eq]
              have hγlt : γ < β := (by rw [hξeq]; exact Order.lt_succ γ : γ < ξ).trans hξβ
              have hγ_gt_m : m < γ := by
                rw [hξeq] at hgt
                exact lt_of_not_ge fun hle => not_lt_of_ge (add_le_add_left hle 1) hgt
              have hnot_supp : γ ∉ w.supp := fun hmem =>
                not_lt_of_ge (Finset.le_max' S γ (Finset.mem_filter.mpr ⟨hmem, hγlt⟩)) hγ_gt_m
              rw [hξeq, hflag_succ γ (hγlt.trans_le hβ)]
              have hwdef : w.toFun ⟨γ, mem_Iio.mpr (hγlt.trans_le hβ)⟩ = default := by
                by_contra hne'; exact hnot_supp (w.mem_supp_iff.mpr ⟨hγlt.trans_le hβ, hne'⟩)
              simp [hwdef]
          · rw [Finset.not_nonempty_iff_eq_empty] at hSne
            refine ⟨0, hβlim.bot_lt, fun ξ hgt hξβ => ?_⟩
            by_cases hξlim : Order.IsSuccLimit ξ
            · exact hflag_lim ξ hξlim
            · have hnot_pre : ¬ Order.IsSuccPrelimit ξ := fun hpre =>
                hξlim ⟨fun hmin => hgt.ne' (le_antisymm (hmin zero_le) zero_le), hpre⟩
              rw [Order.not_isSuccPrelimit_iff] at hnot_pre
              rcases hnot_pre with ⟨γ, hγ⟩
              have hξeq : ξ = γ + 1 := by rw [← Order.succ_eq_add_one, hγ.succ_eq]
              have hγlt : γ < β := (by rw [hξeq]; exact Order.lt_succ γ : γ < ξ).trans hξβ
              have hnot_supp : γ ∉ w.supp := fun hmem => by
                have : γ ∈ S := Finset.mem_filter.mpr ⟨hmem, hγlt⟩
                rw [hSne] at this; exact Finset.notMem_empty _ this
              rw [hξeq, hflag_succ γ (hγlt.trans_le hβ)]
              have hwdef : w.toFun ⟨γ, mem_Iio.mpr (hγlt.trans_le hβ)⟩ = default := by
                by_contra hne'; exact hnot_supp (w.mem_supp_iff.mpr ⟨hγlt.trans_le hβ, hne'⟩)
              simp [hwdef]
        obtain ⟨β₀, hβ₀, hfalse⟩ := htail_false
        obtain ⟨ξ, h1, h2, _, hval⟩ := mem_limSet_iff.mp hp β₀ hβ₀
        rw [← congrArg Prod.snd hval]
        exact hfalse ξ h1 h2
      · rw [limSet_comp_eq Prod.fst (fun t => (rA t, flag t.1)) hβlim]
        exact hlA β hβ hβlim

/-- ε-free positive concatenation automaton `concatAutomaton A₁ A₂`, accepting `w` of length `α`
iff there is a split point `0 < β ≤ α` with `A₁` accepting `w ↾ [0, β)` and `A₂` accepting
`w ↾ [β, α)`. -/
def concatAutomaton {Q₁ : Type w} {Q₂ : Type w'} {Γ : Type v}
    (A₁ : OrdinalAutomaton Q₁ Γ) (A₂ : OrdinalAutomaton Q₂ Γ) :
    OrdinalAutomaton (Q₁ ⊕ Q₂) Γ where
  init := Sum.inl '' A₁.init
  accept := Sum.inr '' A₂.accept
  step := fun q a q' =>
    match q, q' with
    | .inl s, .inl s' => A₁.step s a s'
    | .inl s, .inr t => (∃ s' ∈ A₁.accept, A₁.step s a s') ∧ t ∈ A₂.init
    | .inr t, .inr t' => A₂.step t a t'
    | .inr _, .inl _ => False
  limStep := fun P q' =>
    P.Nonempty ∧
    match q' with
    | .inl s' => (∀ p ∈ P, p.isLeft) ∧ A₁.limStep (Sum.inl ⁻¹' P) s'
    | .inr t =>
        ((∀ p ∈ P, p.isLeft) ∧ (∃ s' ∈ A₁.accept, A₁.limStep (Sum.inl ⁻¹' P) s') ∧ t ∈ A₂.init) ∨
        ((∀ p ∈ P, p.isRight) ∧ A₂.limStep (Sum.inr ⁻¹' P) t)

theorem concatAutomaton_accepts_iff {α : Ordinal.{u}} {Q₁ : Type w} {Q₂ : Type w'} {Γ : Type v}
    [Finite Q₁] [Finite Q₂] (A₁ : OrdinalAutomaton Q₁ Γ) (A₂ : OrdinalAutomaton Q₂ Γ)
    (w : Iio α → Γ) :
    (∃ q₀ ∈ (concatAutomaton A₁ A₂).init, ∃ qf ∈ (concatAutomaton A₁ A₂).accept,
        (concatAutomaton A₁ A₂).HasRun q₀ w qf) ↔
      ∃ β : Ordinal.{u}, ∃ _ : 0 < β, ∃ hβα : β ≤ α,
        (∃ q₀ ∈ A₁.init, ∃ qf ∈ A₁.accept, A₁.HasRun q₀ (sliceWord w 0 β zero_le hβα) qf) ∧
        (∃ q₀ ∈ A₂.init, ∃ qf ∈ A₂.accept, A₂.HasRun q₀ (sliceWord w β α hβα le_rfl) qf) := by
  classical
  constructor
  · rintro ⟨q₀, ⟨a₀, ha₀, rfl⟩, qf, ⟨bf, hbf, rfl⟩, hrun⟩
    obtain ⟨R, hR, hR0, hRα⟩ := (concatAutomaton A₁ A₂).hasRun_iff.mp hrun
    obtain ⟨hs, hl⟩ := (concatAutomaton A₁ A₂).isRun_iff.mp hR
    let S : Set Ordinal.{u} := {ξ | ∃ h : ξ ≤ α, (R ⟨ξ, mem_Iic.mpr h⟩).isRight}
    have hSne : S.Nonempty := ⟨α, le_rfl, by rw [hRα]; rfl⟩
    let β := WellFoundedLT.min S hSne
    obtain ⟨hβα, hβR⟩ := wellFounded_lt.min_mem S hSne
    have hβ_lt_left : ∀ ξ (h : ξ < β), ∃ a : Q₁, R ⟨ξ, mem_Iic.mpr (h.le.trans hβα)⟩ = .inl a := by
      intro ξ hξ
      cases hval : R ⟨ξ, mem_Iic.mpr (hξ.le.trans hβα)⟩ with
      | inl a => exact ⟨a, rfl⟩
      | inr b =>
        have hmem : ξ ∈ S := ⟨hξ.le.trans hβα, by rw [hval]; rfl⟩
        exact absurd (WellFoundedLT.min_le hmem) (not_le.mpr hξ)
    have hβ0 : 0 < β := by
      by_contra hle
      have h0 : β = 0 := le_antisymm (not_lt.mp hle) zero_le
      have heq : R ⟨β, mem_Iic.mpr hβα⟩ = .inl a₀ := by
        rw [← hR0]; congr 1; ext; exact h0
      rw [heq] at hβR; simp at hβR
    have hge_right : ∀ ξ (h : ξ ≤ α), β ≤ ξ → ∃ b : Q₂, R ⟨ξ, mem_Iic.mpr h⟩ = .inr b := by
      intro ξ
      induction ξ using WellFoundedLT.induction with
      | ind ξ ih =>
        intro hξα hβξ
        rcases eq_or_lt_of_le hβξ with rfl | hβlt
        · cases hval : R ⟨β, mem_Iic.mpr hξα⟩ with
          | inl a => rw [hval] at hβR; simp at hβR
          | inr b => exact ⟨b, rfl⟩
        · by_cases hlim : Order.IsSuccLimit ξ
          · have htr := hl ξ hξα hlim
            cases hval : R ⟨ξ, mem_Iic.mpr hξα⟩ with
            | inr b => exact ⟨b, rfl⟩
            | inl a =>
              rw [hval] at htr
              obtain ⟨p, hp⟩ := htr.1
              obtain ⟨ζ, h1, h2, hle, rfl⟩ := mem_limSet_iff.mp hp β hβlt
              obtain ⟨b, hb⟩ := ih ζ h2 hle h1.le
              have hL := htr.2.1 _ hp
              rw [hb] at hL; simp at hL
          · have hnot_pre : ¬ Order.IsSuccPrelimit ξ := fun hpre =>
              hlim ⟨fun hmin => (hβ0.trans hβlt).ne' (le_antisymm (hmin zero_le) zero_le), hpre⟩
            rw [Order.not_isSuccPrelimit_iff] at hnot_pre
            rcases hnot_pre with ⟨γ, hγ⟩
            have hξeq : ξ = γ + 1 := by rw [← Order.succ_eq_add_one, hγ.succ_eq]
            have hγlt : γ < ξ := by rw [hξeq]; exact Order.lt_succ γ
            have hβγ : β ≤ γ := Order.lt_succ_iff.mp
              (by rw [Order.succ_eq_add_one, ← hξeq]; exact hβlt)
            obtain ⟨b, hb⟩ := ih γ hγlt (hγlt.le.trans hξα) hβγ
            have hst := hs γ (hγlt.trans_le hξα)
            rw [hb] at hst
            have hreq : R ⟨ξ, mem_Iic.mpr hξα⟩ =
                R ⟨γ + 1, mem_Iic.mpr (Order.succ_le_of_lt (hγlt.trans_le hξα))⟩ := by
              congr 1; ext; exact hξeq
            cases hval : R ⟨γ + 1, mem_Iic.mpr (Order.succ_le_of_lt (hγlt.trans_le hξα))⟩ with
            | inr b' => exact ⟨b', hreq.trans hval⟩
            | inl a' => rw [hval] at hst; exact False.elim hst
    obtain ⟨b₀, hb₀_eq⟩ := hge_right β hβα le_rfl
    have hsplit : (∃ af ∈ A₁.accept, A₁.HasRun a₀ (sliceWord w 0 β zero_le hβα) af) ∧
        b₀ ∈ A₂.init := by
      let hleft_val : ∀ ξ (h : ξ < β), Q₁ := fun ξ h => Classical.choose (hβ_lt_left ξ h)
      have hleft_eq : ∀ ξ (h : ξ < β),
          R ⟨ξ, mem_Iic.mpr (h.le.trans hβα)⟩ = .inl (hleft_val ξ h) :=
        fun ξ h => Classical.choose_spec (hβ_lt_left ξ h)
      have hstep_below : ∀ γ (hγ : γ + 1 < β),
          A₁.step (hleft_val γ ((Order.lt_succ γ).trans hγ))
            (w ⟨γ, mem_Iio.mpr (((Order.lt_succ γ).trans hγ).trans_le hβα)⟩)
            (hleft_val (γ + 1) hγ) := by
        intro γ hγ
        have hst := hs γ (((Order.lt_succ γ).trans hγ).trans_le hβα)
        rw [hleft_eq γ ((Order.lt_succ γ).trans hγ), hleft_eq (γ + 1) hγ] at hst
        exact hst
      have hlim_below : ∀ ξ (hξ : ξ < β) (hξlim : Order.IsSuccLimit ξ),
          A₁.limStep (Sum.inl ⁻¹' limSet R ξ) (hleft_val ξ hξ) := by
        intro ξ hξ hξlim
        have htr := hl ξ (hξ.le.trans hβα) hξlim
        rw [hleft_eq ξ hξ] at htr
        exact htr.2.2
      by_cases hβlim : Order.IsSuccLimit β
      · have htr := hl β hβα hβlim
        rw [hb₀_eq] at htr
        rcases htr.2 with ⟨_, ⟨af, haf, hlim_af⟩, hb₀_in⟩ | ⟨hRall, _⟩
        · refine ⟨⟨af, haf, ?_⟩, hb₀_in⟩
          let r₁ : Iic (β - 0) → Q₁ := fun t =>
            if h : t.1 < β then hleft_val t.1 h else af
          refine A₁.hasRun_iff.mpr ⟨r₁, A₁.isRun_iff.mpr ⟨?_, ?_⟩, ?_, ?_⟩
          · intro γ hγ
            rw [sliceWord_apply]
            rw [Ordinal.sub_zero] at hγ
            have hγ1 : γ + 1 < β := by rw [← Order.succ_eq_add_one]; exact hβlim.succ_lt hγ
            simp only [r₁, hγ, hγ1, ↓reduceDIte]
            simpa using hstep_below γ hγ1
          · intro ξ hξ hξlim
            rw [Ordinal.sub_zero] at hξ
            have hpre : limSet r₁ ξ = Sum.inl ⁻¹' limSet R ξ := by
              ext a; rw [Set.mem_preimage, mem_limSet_iff, mem_limSet_iff]
              constructor <;> intro ha β' hβ' <;> obtain ⟨ζ, h1, h2, _, hval⟩ := ha β' hβ'
              · have hζβ : ζ < β := h2.trans_le hξ
                refine ⟨ζ, h1, h2, hζβ.le.trans hβα, ?_⟩
                simp only [r₁, hζβ, ↓reduceDIte] at hval
                rw [hleft_eq ζ hζβ, hval]
              · have hζβ : ζ < β := h2.trans_le hξ
                refine ⟨ζ, h1, h2, by rw [Ordinal.sub_zero]; exact h2.le.trans hξ, ?_⟩
                simp only [r₁, hζβ, ↓reduceDIte]
                exact Sum.inl.inj ((hleft_eq ζ hζβ).symm.trans hval)
            rw [hpre]
            rcases eq_or_lt_of_le hξ with rfl | hξlt
            · simp only [r₁, lt_irrefl, ↓reduceDIte]; exact hlim_af
            · simp only [r₁, hξlt, ↓reduceDIte]; exact hlim_below ξ hξlt hξlim
          · simp only [r₁, hβ0, ↓reduceDIte]
            exact Sum.inl.inj ((hleft_eq 0 hβ0).symm.trans hR0)
          · simp only [r₁, Ordinal.sub_zero, lt_irrefl, ↓reduceDIte]
        · obtain ⟨p, hp⟩ := htr.1
          obtain ⟨ζ, _, h2, _, rfl⟩ := mem_limSet_iff.mp hp 0 hβlim.bot_lt
          have hR' := hRall _ hp
          rw [hleft_eq ζ h2] at hR'; simp at hR'
      · have hnot_pre : ¬ Order.IsSuccPrelimit β := fun hpre =>
          hβlim ⟨fun hmin => hβ0.ne' (le_antisymm (hmin zero_le) zero_le), hpre⟩
        rw [Order.not_isSuccPrelimit_iff] at hnot_pre
        rcases hnot_pre with ⟨γ, hγ⟩
        have hβeq : β = γ + 1 := by rw [← Order.succ_eq_add_one, hγ.succ_eq]
        have hγlt : γ < β := by rw [hβeq]; exact Order.lt_succ γ
        have hst := hs γ (hγlt.trans_le hβα)
        rw [hleft_eq γ hγlt] at hst
        have hrγ1 : R ⟨γ + 1, mem_Iic.mpr (Order.succ_le_of_lt (hγlt.trans_le hβα))⟩ = .inr b₀ := by
          rw [← hb₀_eq]; congr 1; ext; exact hβeq.symm
        rw [hrγ1] at hst
        obtain ⟨⟨af, haf, hstep_af⟩, hb₀_in⟩ := hst
        refine ⟨⟨af, haf, ?_⟩, hb₀_in⟩
        let r₁ : Iic (β - 0) → Q₁ := fun t =>
          if h : t.1 < β then hleft_val t.1 h else af
        refine A₁.hasRun_iff.mpr ⟨r₁, A₁.isRun_iff.mpr ⟨?_, ?_⟩, ?_, ?_⟩
        · intro ξ hξ
          rw [sliceWord_apply]
          rw [Ordinal.sub_zero] at hξ
          have hξle : ξ ≤ γ := Order.lt_succ_iff.mp
            (by rw [Order.succ_eq_add_one, ← hβeq]; exact hξ)
          rcases eq_or_lt_of_le hξle with rfl | hξlt
          · have hnot : ¬ ξ + 1 < β := by rw [hβeq]; exact lt_irrefl _
            simp only [r₁, hγlt, hnot, ↓reduceDIte]
            simpa using hstep_af
          · have hξ1 : ξ + 1 < β := by
              rw [hβeq, ← Order.succ_eq_add_one, ← Order.succ_eq_add_one]
              exact Order.succ_lt_succ_iff.mpr hξlt
            simp only [r₁, hξ, hξ1, ↓reduceDIte]
            simpa using hstep_below ξ hξ1
        · intro ξ hξ hξlim
          rw [Ordinal.sub_zero] at hξ
          have hξlt : ξ < β := lt_of_le_of_ne hξ (fun h => hβlim (h ▸ hξlim))
          have hpre : limSet r₁ ξ = Sum.inl ⁻¹' limSet R ξ := by
            ext a; rw [Set.mem_preimage, mem_limSet_iff, mem_limSet_iff]
            constructor <;> intro ha β' hβ' <;> obtain ⟨ζ, h1, h2, _, hval⟩ := ha β' hβ'
            · have hζβ : ζ < β := h2.trans hξlt
              refine ⟨ζ, h1, h2, hζβ.le.trans hβα, ?_⟩
              simp only [r₁, hζβ, ↓reduceDIte] at hval
              rw [hleft_eq ζ hζβ, hval]
            · have hζβ : ζ < β := h2.trans hξlt
              refine ⟨ζ, h1, h2, by rw [Ordinal.sub_zero]; exact h2.le.trans hξ, ?_⟩
              simp only [r₁, hζβ, ↓reduceDIte]
              exact Sum.inl.inj ((hleft_eq ζ hζβ).symm.trans hval)
          rw [hpre]; simp only [r₁, hξlt, ↓reduceDIte]
          exact hlim_below ξ hξlt hξlim
        · simp only [r₁, hβ0, ↓reduceDIte]
          exact Sum.inl.inj ((hleft_eq 0 hβ0).symm.trans hR0)
        · simp only [r₁, Ordinal.sub_zero, lt_irrefl, ↓reduceDIte]
    obtain ⟨⟨af, haf, hrun₁⟩, hb₀_in⟩ := hsplit
    refine ⟨β, hβ0, hβα, ⟨a₀, ha₀, af, haf, hrun₁⟩, ⟨b₀, hb₀_in, bf, hbf, ?_⟩⟩
    let hright_val : ∀ ξ (h : ξ ≤ α - β), Q₂ := fun ξ h =>
      Classical.choose (hge_right (β + ξ)
        (by calc β + ξ ≤ β + (α - β) := add_le_add_right h β
            _ = α := Ordinal.add_sub_cancel_of_le hβα)
        (ord_le_add_right β ξ))
    have hright_eq : ∀ ξ (h : ξ ≤ α - β),
        R ⟨β + ξ, mem_Iic.mpr (by
          calc β + ξ ≤ β + (α - β) := add_le_add_right h β
            _ = α := Ordinal.add_sub_cancel_of_le hβα)⟩ = .inr (hright_val ξ h) :=
      fun ξ h => Classical.choose_spec (hge_right (β + ξ)
        (by calc β + ξ ≤ β + (α - β) := add_le_add_right h β
            _ = α := Ordinal.add_sub_cancel_of_le hβα)
        (ord_le_add_right β ξ))
    refine A₂.hasRun_iff.mpr ⟨fun t => hright_val t.1 (mem_Iic.mp t.2),
      A₂.isRun_iff.mpr ⟨?_, ?_⟩, ?_, ?_⟩
    · intro ξ hξ
      rw [sliceWord_apply]
      have hlt : β + ξ < α := by
        calc β + ξ < β + (α - β) := add_lt_add_right hξ β
          _ = α := Ordinal.add_sub_cancel_of_le hβα
      have hst := hs (β + ξ) hlt
      rw [hright_eq ξ hξ.le] at hst
      have hadd : β + (ξ + 1) = (β + ξ) + 1 := (add_assoc β ξ 1).symm
      have hr2 : R ⟨(β + ξ) + 1, mem_Iic.mpr (Order.succ_le_of_lt hlt)⟩ =
          .inr (hright_val (ξ + 1) (Order.succ_le_of_lt hξ)) := by
        rw [← hright_eq (ξ + 1) (Order.succ_le_of_lt hξ)]
        congr 1; ext; exact hadd.symm
      rw [hr2] at hst
      exact hst
    · intro ξ hξ hξlim
      have hlim' : Order.IsSuccLimit (β + ξ) := Ordinal.isSuccLimit_add β hξlim
      have hle' : β + ξ ≤ α := by
        calc β + ξ ≤ β + (α - β) := add_le_add_right hξ β
          _ = α := Ordinal.add_sub_cancel_of_le hβα
      have htr := hl (β + ξ) hle' hlim'
      rw [hright_eq ξ hξ] at htr
      have hβlt : β < β + ξ := lt_add_of_pos_right β hξlim.bot_lt
      rcases htr.2 with ⟨hLall, _, _⟩ | ⟨_, hlim₂⟩
      · obtain ⟨p, hp⟩ := htr.1
        obtain ⟨ζ, h1, h2, hle, rfl⟩ := mem_limSet_iff.mp hp β hβlt
        obtain ⟨b, hb⟩ := hge_right ζ hle h1.le
        have hL := hLall _ hp
        rw [hb] at hL; simp at hL
      · have hpre : Sum.inr ⁻¹' limSet R (β + ξ) =
            limSet (fun t : Iic (α - β) => hright_val t.1 (mem_Iic.mp t.2)) ξ := by
          ext b; rw [Set.mem_preimage, mem_limSet_iff, mem_limSet_iff]
          constructor
          · intro hb ξ' hξ'
            obtain ⟨ζ, h1, h2, hle, hval⟩ := hb (β + ξ') (add_lt_add_right hξ' β)
            have hge : β ≤ ζ := (ord_le_add_right β ξ').trans h1.le
            have hs1 : ξ' < ζ - β :=
              lt_of_add_lt_add_left (by rw [Ordinal.add_sub_cancel_of_le hge]; exact h1)
            have hs2 : ζ - β < ξ :=
              lt_of_add_lt_add_left (by rw [Ordinal.add_sub_cancel_of_le hge]; exact h2)
            refine ⟨ζ - β, hs1, hs2, hs2.le.trans hξ, ?_⟩
            have hreq := hright_eq (ζ - β) (hs2.le.trans hξ)
            have hζeq : β + (ζ - β) = ζ := Ordinal.add_sub_cancel_of_le hge
            have hR' : R ⟨ζ, mem_Iic.mpr hle⟩ = .inr (hright_val (ζ - β) (hs2.le.trans hξ)) := by
              rw [← hreq]; congr 1; ext; exact hζeq.symm
            exact Sum.inr.inj (hR'.symm.trans hval)
          · intro hb β' hβ'
            by_cases hlt' : β' < β
            · obtain ⟨ζ, _, h2, hle, hval⟩ := hb 0 hξlim.bot_lt
              refine ⟨β + ζ, lt_of_lt_of_le hlt' (ord_le_add_right β ζ),
                add_lt_add_right h2 β, ?_, ?_⟩
              · calc β + ζ ≤ β + (α - β) := add_le_add_right hle β
                  _ = α := Ordinal.add_sub_cancel_of_le hβα
              · rw [hright_eq ζ hle, hval]
            · have hge : β ≤ β' := not_lt.mp hlt'
              have hs : β' - β < ξ :=
                lt_of_add_lt_add_left (by rw [Ordinal.add_sub_cancel_of_le hge]; exact hβ')
              obtain ⟨ζ, h1, h2, hle, hval⟩ := hb (β' - β) hs
              refine ⟨β + ζ, ?_, add_lt_add_right h2 β, ?_, ?_⟩
              · calc β' = β + (β' - β) := (Ordinal.add_sub_cancel_of_le hge).symm
                  _ < β + ζ := add_lt_add_right h1 β
              · calc β + ζ ≤ β + (α - β) := add_le_add_right hle β
                  _ = α := Ordinal.add_sub_cancel_of_le hβα
              · rw [hright_eq ζ hle, hval]
        rwa [← hpre]
    · have h0 := hright_eq 0 zero_le
      have heq : R ⟨β + 0, mem_Iic.mpr (by simpa using hβα)⟩ = .inr b₀ := by
        rw [← hb₀_eq]; congr 1; ext; simp
      exact Sum.inr.inj (h0.symm.trans heq)
    · have hα := hright_eq (α - β) le_rfl
      have heq : R ⟨β + (α - β), mem_Iic.mpr (Ordinal.add_sub_cancel_of_le hβα).le⟩ = .inr bf := by
        rw [← hRα]; congr 1; ext; exact Ordinal.add_sub_cancel_of_le hβα
      exact Sum.inr.inj (hα.symm.trans heq)
  · rintro ⟨β, hβ0, hβα, ⟨a₀, ha₀, af, haf, hrun₁⟩, ⟨b₀, hb₀, bf, hbf, hrun₂⟩⟩
    obtain ⟨r₁, hr₁, h0₁, hβ₁⟩ := A₁.hasRun_iff.mp hrun₁
    obtain ⟨r₂, hr₂, h0₂, hα₂⟩ := A₂.hasRun_iff.mp hrun₂
    obtain ⟨hs₁, hl₁⟩ := A₁.isRun_iff.mp hr₁
    obtain ⟨hs₂, hl₂⟩ := A₂.isRun_iff.mp hr₂
    let R : Iic α → Q₁ ⊕ Q₂ := fun t =>
      if h : t.1 < β then .inl (r₁ ⟨t.1, mem_Iic.mpr (by rw [Ordinal.sub_zero]; exact h.le)⟩)
      else .inr (r₂ ⟨t.1 - β, mem_Iic.mpr (le_of_add_le_add_left (by
        rw [Ordinal.add_sub_cancel_of_le (not_lt.mp h), Ordinal.add_sub_cancel_of_le hβα]
        exact mem_Iic.mp t.2))⟩)
    refine ⟨.inl a₀, ⟨a₀, ha₀, rfl⟩, .inr bf, ⟨bf, hbf, rfl⟩,
      (concatAutomaton A₁ A₂).hasRun_iff.mpr ⟨R, (concatAutomaton A₁ A₂).isRun_iff.mpr ⟨?_, ?_⟩,
        ?_, ?_⟩⟩
    · intro γ hγ
      by_cases hlt : γ < β
      · rcases eq_or_lt_of_le (Order.succ_le_of_lt hlt) with heq | h1lt
        · rw [Order.succ_eq_add_one] at heq
          have hnot : ¬ γ + 1 < β := by rw [heq]; exact lt_irrefl _
          dsimp only [concatAutomaton, R]
          simp only [hlt, hnot, ↓reduceDIte]
          refine ⟨⟨af, haf, ?_⟩, ?_⟩
          · have hst := hs₁ γ (by rw [Ordinal.sub_zero]; exact hlt)
            rw [sliceWord_apply] at hst
            have h1 : r₁ ⟨γ + 1, mem_Iic.mpr (by rw [Ordinal.sub_zero, heq])⟩ = af := by
              rw [← hβ₁]; congr 1; ext; change γ + 1 = β - 0; rw [heq, Ordinal.sub_zero]
            have hw0 : w ⟨0 + γ, mem_Iio.mpr (by simpa using hlt.trans_le hβα)⟩ =
                w ⟨γ, mem_Iio.mpr hγ⟩ := by congr 1; ext; simp
            rwa [h1, hw0] at hst
          · have hsub : γ + 1 - β = 0 := by rw [heq, Ordinal.sub_self]
            have h2 : r₂ ⟨γ + 1 - β, mem_Iic.mpr (by rw [hsub]; exact zero_le)⟩ = b₀ := by
              rw [← h0₂]; congr 1; ext; exact hsub
            rwa [h2]
        · rw [Order.succ_eq_add_one] at h1lt
          dsimp only [concatAutomaton, R]
          simp only [hlt, h1lt, ↓reduceDIte]
          have hst := hs₁ γ (by rw [Ordinal.sub_zero]; exact hlt)
          rw [sliceWord_apply] at hst
          have hw0 : w ⟨0 + γ, mem_Iio.mpr (by simpa using hlt.trans_le hβα)⟩ =
              w ⟨γ, mem_Iio.mpr hγ⟩ := by congr 1; ext; simp
          rwa [hw0] at hst
      · have hge : β ≤ γ := not_lt.mp hlt
        have hnot1 : ¬ γ + 1 < β := not_lt.mpr (hge.trans (ord_le_add_right γ 1))
        dsimp only [concatAutomaton, R]
        simp only [hlt, hnot1, ↓reduceDIte]
        have hξlt : γ - β < α - β := by
          apply lt_of_add_lt_add_left (a := β)
          rw [Ordinal.add_sub_cancel_of_le hge, Ordinal.add_sub_cancel_of_le hβα]; exact hγ
        have hst := hs₂ (γ - β) hξlt
        rw [sliceWord_apply] at hst
        have hsub1 : (γ + 1) - β = (γ - β) + 1 := by
          have h1 : β + ((γ - β) + 1) = γ + 1 := by
            rw [← add_assoc, Ordinal.add_sub_cancel_of_le hge]
          rw [← h1, Ordinal.add_sub_cancel]
        have hw_eq : w ⟨β + (γ - β), mem_Iio.mpr (by
              rw [Ordinal.add_sub_cancel_of_le hge]; exact hγ)⟩ =
            w ⟨γ, mem_Iio.mpr hγ⟩ := by
          congr 1; ext; exact Ordinal.add_sub_cancel_of_le hge
        rw [hw_eq] at hst
        convert hst using 2; ext; exact hsub1
    · intro ξ hξ hξlim
      by_cases hlt : ξ < β
      · dsimp only [concatAutomaton, R]
        simp only [hlt, ↓reduceDIte]
        refine ⟨limSet_nonempty_at R hξlim hξ, ?_, ?_⟩
        · intro p hp
          obtain ⟨ζ, _, h2, _, rfl⟩ := mem_limSet_iff.mp hp 0 hξlim.bot_lt
          simp [h2.trans hlt]
        · have hpre : Sum.inl ⁻¹' limSet R ξ = limSet r₁ ξ := by
            ext a; rw [Set.mem_preimage, mem_limSet_iff, mem_limSet_iff]
            constructor <;> intro ha β' hβ' <;> obtain ⟨ζ, h1, h2, _, hval⟩ := ha β' hβ'
            · refine ⟨ζ, h1, h2, by rw [Ordinal.sub_zero]; exact (h2.trans hlt).le, ?_⟩
              simp only [R, h2.trans hlt, ↓reduceDIte] at hval
              exact Sum.inl.inj hval
            · refine ⟨ζ, h1, h2, (h2.trans hlt).le.trans hβα, ?_⟩
              simp only [R, h2.trans hlt, ↓reduceDIte]; exact congrArg Sum.inl hval
          rw [hpre]
          exact hl₁ ξ (by rw [Ordinal.sub_zero]; exact hlt.le) hξlim
      · rcases eq_or_lt_of_le (not_lt.mp hlt) with rfl | hβlt
        · dsimp only [concatAutomaton, R]
          simp only [lt_irrefl, ↓reduceDIte]
          refine ⟨limSet_nonempty_at R hξlim hξ, Or.inl ⟨?_, ⟨af, haf, ?_⟩, ?_⟩⟩
          · intro p hp
            obtain ⟨ζ, _, h2, _, rfl⟩ := mem_limSet_iff.mp hp 0 hξlim.bot_lt
            simp [h2]
          · have hpre : Sum.inl ⁻¹' limSet R β = limSet r₁ (β - 0) := by
              ext a; rw [Set.mem_preimage, mem_limSet_iff, mem_limSet_iff]
              constructor
              · intro ha β' hβ'
                rw [Ordinal.sub_zero] at hβ'
                obtain ⟨ζ, h1, h2, _, hval⟩ := ha β' hβ'
                refine ⟨ζ, h1, by rw [Ordinal.sub_zero]; exact h2,
                  by rw [Ordinal.sub_zero]; exact h2.le, ?_⟩
                simp only [R, h2, ↓reduceDIte] at hval
                exact Sum.inl.inj hval
              · intro ha β' hβ'
                obtain ⟨ζ, h1, h2, _, hval⟩ := ha β' (by rw [Ordinal.sub_zero]; exact hβ')
                rw [Ordinal.sub_zero] at h2
                refine ⟨ζ, h1, h2, h2.le.trans hβα, ?_⟩
                simp only [R, h2, ↓reduceDIte]; exact congrArg Sum.inl hval
            rw [hpre, ← hβ₁]
            exact hl₁ (β - 0) le_rfl (by rwa [Ordinal.sub_zero])
          · have h2 : r₂ ⟨β - β, mem_Iic.mpr (by rw [Ordinal.sub_self]; exact zero_le)⟩ = b₀ := by
              rw [← h0₂]; congr 1; ext; exact Ordinal.sub_self β
            rwa [h2]
        · dsimp only [concatAutomaton, R]
          simp only [hlt, ↓reduceDIte]
          refine ⟨limSet_nonempty_at R hξlim hξ, Or.inr ⟨?_, ?_⟩⟩
          · intro p hp
            obtain ⟨ζ, h1, _, _, rfl⟩ := mem_limSet_iff.mp hp β hβlt
            simp [not_lt.mpr h1.le]
          · set η := ξ - β
            have hξeq : β + η = ξ := Ordinal.add_sub_cancel_of_le hβlt.le
            have hηpos : 0 < η := ord_sub_pos hβlt
            have hηle : η ≤ α - β := le_of_add_le_add_left (by
              rw [hξeq, Ordinal.add_sub_cancel_of_le hβα]; exact hξ)
            have hηlim : Order.IsSuccLimit η := by
              refine ⟨fun hmin => hηpos.ne' (le_antisymm (hmin zero_le) zero_le),
                Order.isSuccPrelimit_iff_succ_lt.mpr ?_⟩
              intro c hc
              have hs := hξlim.succ_lt (by rw [← hξeq]; exact add_lt_add_right hc β)
              rw [Order.succ_eq_add_one] at hs ⊢
              rw [← hξeq, add_assoc] at hs
              exact lt_of_add_lt_add_left hs
            have hpre : Sum.inr ⁻¹' limSet R ξ = limSet r₂ η := by
              ext b; rw [Set.mem_preimage, mem_limSet_iff, mem_limSet_iff]
              constructor
              · intro hb c hc
                obtain ⟨ζ, h1, h2, _, hval⟩ := hb (β + c)
                  (by rw [← hξeq]; exact add_lt_add_right hc β)
                have hge : β ≤ ζ := (ord_le_add_right β c).trans h1.le
                have hs1 : c < ζ - β :=
                  lt_of_add_lt_add_left (by rw [Ordinal.add_sub_cancel_of_le hge]; exact h1)
                have hs2 : ζ - β < η :=
                  lt_of_add_lt_add_left (by rw [Ordinal.add_sub_cancel_of_le hge, hξeq]; exact h2)
                refine ⟨ζ - β, hs1, hs2, hs2.le.trans hηle, ?_⟩
                simp only [R, not_lt.mpr hge, ↓reduceDIte] at hval
                exact Sum.inr.inj hval
              · intro hb β' hβ'
                by_cases hlt' : β' < β
                · obtain ⟨c, _, hc2, hcle, hval⟩ := hb 0 hηlim.bot_lt
                  have hlt2 : β + c < ξ := by rw [← hξeq]; exact add_lt_add_right hc2 β
                  refine ⟨β + c, lt_of_lt_of_le hlt' (ord_le_add_right β c), hlt2, hlt2.le.trans hξ,
                    ?_⟩
                  simp only [R, not_lt.mpr (ord_le_add_right β c), ↓reduceDIte]
                  have hsub : β + c - β = c := Ordinal.add_sub_cancel β c
                  congr 1; rw [← hval]; congr 1; ext; exact hsub
                · have hge : β ≤ β' := not_lt.mp hlt'
                  have hs : β' - β < η := lt_of_add_lt_add_left
                    (by rw [Ordinal.add_sub_cancel_of_le hge, hξeq]; exact hβ')
                  obtain ⟨c, h1, h2, hcle, hval⟩ := hb (β' - β) hs
                  have hlt2 : β + c < ξ := by rw [← hξeq]; exact add_lt_add_right h2 β
                  refine ⟨β + c, ?_, hlt2, hlt2.le.trans hξ, ?_⟩
                  · calc β' = β + (β' - β) := (Ordinal.add_sub_cancel_of_le hge).symm
                      _ < β + c := add_lt_add_right h1 β
                  · simp only [R, not_lt.mpr (ord_le_add_right β c), ↓reduceDIte]
                    have hsub : β + c - β = c := Ordinal.add_sub_cancel β c
                    congr 1; rw [← hval]; congr 1; ext; exact hsub
            rw [hpre]
            exact hl₂ η hηle hηlim
    · simp only [R, hβ0, ↓reduceDIte]; exact congrArg Sum.inl h0₁
    · simp only [R, not_lt.mpr hβα, ↓reduceDIte]; exact congrArg Sum.inr hα₂

end

end Papers.arxiv_1410_5197
