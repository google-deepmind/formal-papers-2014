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
import Mathlib.Order.Prod.Lex.Basic

/-!
# Automatic Well-Order and Support Inclusion (Lemma 3.19 of [HuKaSchl14])

Formalizes Lemma `lem:WellOrder` (`main.tex:582-589`) unconditionally under standard Lean axioms:

- `exists_suppSubset_automaton`: a 1-state `(α)`-automaton recognizing `w ⊆_supp v`
  (`supp w ⊆ supp v`).
- `exists_wellOrder_automaton`: a 3-state `(α)`-automaton recognizing the colexicographic
  (right-lexicographic) well-order `⊑` on `Γ^{(α)}`.
-/

namespace Papers.arxiv_1410_5197

open Ordinal Set

universe u v

public section

/-- Support-inclusion relation `w ⊆_supp v` (`\supp(w) ⊆ \supp(v)`). -/
def suppSubsetRel (α : Ordinal.{u}) (Γ : Type v) [Inhabited Γ] :
    Set (Fin 2 → FinOrdinalWord α Γ) :=
  {ws | (ws 0).supp ⊆ (ws 1).supp}

theorem mem_suppSubsetRel_iff {α : Ordinal.{u}} {Γ : Type v} [Inhabited Γ]
    {ws : Fin 2 → FinOrdinalWord α Γ} :
    ws ∈ suppSubsetRel α Γ ↔ (ws 0).supp ⊆ (ws 1).supp := by
  rfl

/-- **Lemma 3.19 (part 2) of [HuKaSchl14]** (`lem:WellOrder`, `main.tex:586-588`):
The support-inclusion relation `⊆_supp` is `(α)`-automatic (recognized by a 1-state automaton). -/
theorem exists_suppSubset_automaton (α : Ordinal.{u}) (Γ : Type v) [Inhabited Γ] :
    ∃ A : OrdinalAutomaton Unit (Fin 2 → Γ), A.rel α = suppSubsetRel α Γ := by
  let A : OrdinalAutomaton Unit (Fin 2 → Γ) :=
    { init := Set.univ
      accept := Set.univ
      step := fun _ a _ => a 0 ≠ default → a 1 ≠ default
      limStep := fun _ _ => True }
  refine ⟨A, ?_⟩
  ext ws
  rw [A.mem_rel_iff, A.mem_language_iff, mem_suppSubsetRel_iff]
  constructor
  · rintro ⟨_, _, _, _, hrun⟩ β hβ
    obtain ⟨r, hr, _, _⟩ := A.hasRun_iff.mp hrun
    obtain ⟨hstep, _⟩ := A.isRun_iff.mp hr
    obtain ⟨hβα, hne0⟩ := (ws 0).mem_supp_iff.mp hβ
    have hne1 : ws 1 ⟨β, mem_Iio.mpr hβα⟩ ≠ default := by
      have hs := hstep β hβα
      dsimp only [A] at hs
      rw [FinOrdinalWord.convolve_apply, FinOrdinalWord.convolve_apply] at hs
      exact hs hne0
    exact (ws 1).mem_supp_iff.mpr ⟨hβα, hne1⟩
  · intro hsub
    refine ⟨(), trivial, (), trivial, A.hasRun_iff.mpr ⟨fun _ => (), A.isRun_iff.mpr ⟨?_, ?_⟩,
      rfl, rfl⟩⟩
    · intro β hβα hne0
      rw [FinOrdinalWord.convolve_apply] at hne0
      rw [FinOrdinalWord.convolve_apply]
      have hmem0 : β ∈ (ws 0).supp := (ws 0).mem_supp_iff.mpr ⟨hβα, hne0⟩
      have hmem1 : β ∈ (ws 1).supp := hsub hmem0
      exact ((ws 1).mem_supp_iff.mp hmem1).2
    · intro _ _ _; trivial

/-- 3-state comparison automaton state for right-lexicographic (colex) order. -/
inductive ColexState : Type
  | eq | lt | gt
  deriving DecidableEq

instance : Fintype ColexState where
  elems := {.eq, .lt, .gt}
  complete := by rintro (_ | _ | _) <;> decide

/-- Right-lexicographic (colexicographic) strict order on `FinOrdinalWord α Γ` induced by a
ranking `rank : Γ → ℕ` with `rank default = 0` and `rank` injective. -/
def colexLt {α : Ordinal.{u}} {Γ : Type v} [Inhabited Γ] (rank : Γ → ℕ)
    (w v : FinOrdinalWord α Γ) : Prop :=
  ∃ β : Ordinal.{u}, ∃ h : β < α,
    rank (w ⟨β, mem_Iio.mpr h⟩) < rank (v ⟨β, mem_Iio.mpr h⟩) ∧
    ∀ γ (hγ : γ < α), β < γ → w ⟨γ, mem_Iio.mpr hγ⟩ = v ⟨γ, mem_Iio.mpr hγ⟩

/-- Right-lexicographic non-strict order `w ⊑ v`. -/
def colexLe {α : Ordinal.{u}} {Γ : Type v} [Inhabited Γ] (rank : Γ → ℕ)
    (w v : FinOrdinalWord α Γ) : Prop :=
  w = v ∨ colexLt rank w v

private theorem colexLt_irrefl {α : Ordinal.{u}} {Γ : Type v} [Inhabited Γ]
    (rank : Γ → ℕ) (w : FinOrdinalWord α Γ) : ¬ colexLt rank w w := by
  rintro ⟨_, _, hlt, _⟩
  exact lt_irrefl _ hlt

private theorem colexLt_trans {α : Ordinal.{u}} {Γ : Type v} [Inhabited Γ]
    (rank : Γ → ℕ) {w₁ w₂ w₃ : FinOrdinalWord α Γ}
    (h12 : colexLt rank w₁ w₂) (h23 : colexLt rank w₂ w₃) :
    colexLt rank w₁ w₃ := by
  rcases h12 with ⟨β₁, hβ₁, hlt₁, heq₁⟩
  rcases h23 with ⟨β₂, hβ₂, hlt₂, heq₂⟩
  rcases lt_trichotomy β₁ β₂ with hlt | rfl | hgt
  · refine ⟨β₂, hβ₂, ?_, fun γ hγ hγgt => (heq₁ γ hγ (hlt.trans hγgt)).trans (heq₂ γ hγ hγgt)⟩
    rw [heq₁ β₂ hβ₂ hlt]; exact hlt₂
  · refine ⟨β₁, hβ₁, hlt₁.trans hlt₂, fun γ hγ hγgt => (heq₁ γ hγ hγgt).trans (heq₂ γ hγ hγgt)⟩
  · refine ⟨β₁, hβ₁, ?_, fun γ hγ hγgt => (heq₁ γ hγ hγgt).trans (heq₂ γ hγ (hgt.trans hγgt))⟩
    rw [← heq₂ β₁ hβ₁ hgt]; exact hlt₁

private theorem colexLt_trichotomous {α : Ordinal.{u}} {Γ : Type v} [Inhabited Γ]
    {rank : Γ → ℕ} (hinj : Function.Injective rank)
    (w v : FinOrdinalWord α Γ) :
    colexLt rank w v ∨ w = v ∨ colexLt rank v w := by
  classical
  by_cases heq : w = v
  · exact Or.inr (Or.inl heq)
  · have hdiff_sub :
        {β : Ordinal.{u} | ∃ h : β < α, w ⟨β, mem_Iio.mpr h⟩ ≠ v ⟨β, mem_Iio.mpr h⟩} ⊆
        (w.supp ∪ v.supp : Finset Ordinal.{u}) := by
      intro β ⟨h, hne⟩
      rw [Finset.mem_coe, Finset.mem_union, w.mem_supp_iff, v.mem_supp_iff]
      by_cases hw : w ⟨β, mem_Iio.mpr h⟩ = default
      · right; exact ⟨h, fun hv => hne (hw.trans hv.symm)⟩
      · left; exact ⟨h, hw⟩
    have hfin :
        {β : Ordinal.{u} | ∃ h : β < α, w ⟨β, mem_Iio.mpr h⟩ ≠ v ⟨β, mem_Iio.mpr h⟩}.Finite :=
      (w.supp ∪ v.supp).finite_toSet.subset hdiff_sub
    have hne_set : hfin.toFinset.Nonempty := by
      have hex : ∃ β : Iio α, w β ≠ v β := by
        by_contra hall; push Not at hall; exact heq (FinOrdinalWord.ext (funext hall))
      rcases hex with ⟨⟨β, hβ⟩, hne'⟩
      exact ⟨β, hfin.mem_toFinset.mpr ⟨hβ, hne'⟩⟩
    let β₀ := hfin.toFinset.max' hne_set
    have hβ₀_mem := hfin.mem_toFinset.mp (Finset.max'_mem hfin.toFinset hne_set)
    rcases hβ₀_mem with ⟨hβ₀, hne_β₀⟩
    have hag : ∀ γ (hγ : γ < α), β₀ < γ → w ⟨γ, mem_Iio.mpr hγ⟩ = v ⟨γ, mem_Iio.mpr hγ⟩ := by
      intro γ hγ hgt
      by_contra hne'
      have hmem : γ ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨hγ, hne'⟩
      exact not_lt_of_ge (Finset.le_max' hfin.toFinset γ hmem) hgt
    have hrank_ne : rank (w ⟨β₀, mem_Iio.mpr hβ₀⟩) ≠ rank (v ⟨β₀, mem_Iio.mpr hβ₀⟩) :=
      fun h => hne_β₀ (hinj h)
    rcases lt_or_gt_of_ne hrank_ne with hlt | hgt
    · exact Or.inl ⟨β₀, hβ₀, hlt, hag⟩
    · exact Or.inr (Or.inr ⟨β₀, hβ₀, hgt, fun γ hγ hγgt => (hag γ hγ hγgt).symm⟩)

private theorem colexLt_wellFounded {α : Ordinal.{u}} {Γ : Type v} [Inhabited Γ]
    {rank : Γ → ℕ} (hdef0 : rank default = 0) :
    WellFounded (colexLt (α := α) rank) := by
  classical
  let toFinset (w : FinOrdinalWord α Γ) : Finset (Ordinal.{u} ×ₗ ℕ) :=
    w.supp.attach.image fun ⟨β, hβ⟩ =>
      toLex (β, rank (w ⟨β, mem_Iio.mpr (w.lt_of_mem_supp hβ)⟩))
  let rel := fun A B : Finset (Ordinal.{u} ×ₗ ℕ) =>
    ∃ k ∈ B, k ∉ A ∧ ∀ x, k < x → (x ∈ A ↔ x ∈ B)
  have hwf_colex : ∀ S : Finset (Ordinal.{u} ×ₗ ℕ), Acc rel S := by
    intro S
    have haux : ∀ b : Ordinal.{u} ×ₗ ℕ, ∀ A : Finset (Ordinal.{u} ×ₗ ℕ),
        (∀ x ∈ A, x < b) → Acc rel A := by
      intro b
      induction b using WellFoundedLT.induction with
      | ind b ih =>
        have hstep : ∀ m : Ordinal.{u} ×ₗ ℕ, m < b →
            ∀ A : Finset (Ordinal.{u} ×ₗ ℕ), (∀ x ∈ A, x ≤ m) → Acc rel A := by
          intro m hm
          have hlt_m : ∀ B : Finset (Ordinal.{u} ×ₗ ℕ), (∀ x ∈ B, x < m) → Acc rel B :=
            fun B hB => ih m hm B hB
          have hwith_m : ∀ B : Finset (Ordinal.{u} ×ₗ ℕ), (∀ x ∈ B, x < m) →
              Acc rel (insert m B) := by
            intro B hB
            have hAccB := hlt_m B hB
            induction hAccB with
            | intro B _ ihB =>
              refine Acc.intro (insert m B) fun C hC => ?_
              rcases hC with ⟨k, hk_in, hk_not, hag⟩
              have hk_le : k ≤ m := by
                rcases Finset.mem_insert.mp hk_in with rfl | hkB
                · exact le_rfl
                · exact (hB k hkB).le
              rcases eq_or_lt_of_le hk_le with rfl | hk_lt
              · apply hlt_m C
                intro x hxC
                by_contra hge
                have hgt : k < x := lt_of_le_of_ne (not_lt.mp hge) (fun h => hk_not (h ▸ hxC))
                have hx_in := (hag x hgt).mp hxC
                rcases Finset.mem_insert.mp hx_in with rfl | hxB
                · exact lt_irrefl _ hgt
                · exact not_lt_of_ge hgt.le (hB x hxB)
              · have hmC : m ∈ C := (hag m hk_lt).mpr (Finset.mem_insert_self m B)
                have hC_eq : C = insert m (C.erase m) := (Finset.insert_erase hmC).symm
                rw [hC_eq]
                apply ihB (C.erase m)
                · refine ⟨k, ?_, ?_, ?_⟩
                  · rcases Finset.mem_insert.mp hk_in with rfl | hkB
                    · exact absurd hk_lt (lt_irrefl _)
                    · exact hkB
                  · intro hk'; exact hk_not (Finset.mem_of_mem_erase hk')
                  · intro x hxk
                    by_cases hxm : x = m
                    · subst hxm
                      simp only [Finset.notMem_erase, false_iff]
                      intro hxB; exact lt_irrefl x (hB x hxB)
                    · simp only [Finset.mem_erase, ne_eq, hxm, not_false_eq_true, true_and]
                      rw [hag x hxk, Finset.mem_insert]
                      simp [hxm]
                · intro x hx
                  have hxne : x ≠ m := (Finset.mem_erase.mp hx).1
                  have hxC : x ∈ C := Finset.mem_of_mem_erase hx
                  by_contra hge
                  have hgt : m < x := lt_of_le_of_ne (not_lt.mp hge) hxne.symm
                  have hx_in := (hag x (hk_lt.trans hgt)).mp hxC
                  rcases Finset.mem_insert.mp hx_in with rfl | hxB
                  · exact lt_irrefl _ hgt
                  · exact not_lt_of_ge hgt.le (hB x hxB)
          intro A hA
          by_cases hmA : m ∈ A
          · rw [← Finset.insert_erase hmA]
            exact hwith_m (A.erase m) fun x hx =>
              lt_of_le_of_ne (hA x (Finset.mem_of_mem_erase hx)) (Finset.mem_erase.mp hx).1
          · exact hlt_m A fun x hx =>
              lt_of_le_of_ne (hA x hx) (fun h => hmA (h ▸ hx))
        intro A hA
        by_cases hAne : A.Nonempty
        · exact hstep (A.max' hAne) (hA _ (Finset.max'_mem A hAne)) A
            (fun x hx => Finset.le_max' A x hx)
        · rw [Finset.not_nonempty_iff_eq_empty] at hAne
          subst hAne
          exact Acc.intro ∅ fun _ ⟨_, hm, _, _⟩ => absurd hm (Finset.notMem_empty _)
    by_cases hSne : S.Nonempty
    · let m := S.max' hSne
      let b : Ordinal.{u} ×ₗ ℕ := toLex ((ofLex m).1 + 1, 0)
      apply haux b S
      intro x hx
      have hle : x ≤ m := Finset.le_max' S x hx
      have h1 : (ofLex x).1 ≤ (ofLex m).1 := by
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact le_rfl
        · rcases Prod.Lex.lt_iff.mp hlt with h | ⟨heq, _⟩
          · exact h.le
          · exact heq.le
      exact Prod.Lex.lt_iff.mpr (Or.inl (lt_of_le_of_lt h1 (Order.lt_succ _)))
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne
      subst hSne
      exact Acc.intro ∅ fun _ ⟨_, hm, _, _⟩ => absurd hm (Finset.notMem_empty _)
  have hmap : ∀ w v : FinOrdinalWord α Γ, colexLt rank w v → rel (toFinset w) (toFinset v) := by
    intro w v ⟨β, hβ, hlt, hag⟩
    have hv_ne : v ⟨β, mem_Iio.mpr hβ⟩ ≠ default := by
      intro hv0; rw [hv0, hdef0] at hlt; exact Nat.not_lt_zero _ hlt
    have hβ_mem : β ∈ v.supp := v.mem_supp_iff.mpr ⟨hβ, hv_ne⟩
    let m : Ordinal.{u} ×ₗ ℕ := toLex (β, rank (v ⟨β, mem_Iio.mpr hβ⟩))
    refine ⟨m, ?_, ?_, ?_⟩
    · simp only [toFinset, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨β, hβ_mem, rfl⟩
    · simp only [toFinset, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
        not_exists]
      intro γ hγ heq
      have h1 : γ = β := congrArg (fun p => (ofLex p).1) heq
      have h2 : rank (w ⟨γ, mem_Iio.mpr (w.lt_of_mem_supp hγ)⟩) =
          rank (v ⟨β, mem_Iio.mpr hβ⟩) := congrArg (fun p => (ofLex p).2) heq
      subst h1
      exact ne_of_lt hlt h2
    · intro x hmx
      have hmx' : β < (ofLex x).1 ∨
          β = (ofLex x).1 ∧ rank (v ⟨β, mem_Iio.mpr hβ⟩) < (ofLex x).2 :=
        Prod.Lex.lt_iff.mp hmx
      rcases hmx' with hγ_gt | ⟨hγ_eq, hk_gt⟩
      · simp only [toFinset, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨δ, hδ, heq⟩
          have h1 : δ = (ofLex x).1 := congrArg (fun p => (ofLex p).1) heq
          have hδα : δ < α := w.lt_of_mem_supp hδ
          have hδgt : β < δ := h1 ▸ hγ_gt
          have heq_wv := hag δ hδα hδgt
          have hδv : δ ∈ v.supp := v.mem_supp_iff.mpr ⟨hδα, heq_wv ▸ (w.mem_supp_iff.mp hδ).2⟩
          refine ⟨δ, hδv, ?_⟩
          rw [← heq_wv]; exact heq
        · rintro ⟨δ, hδ, heq⟩
          have h1 : δ = (ofLex x).1 := congrArg (fun p => (ofLex p).1) heq
          have hδα : δ < α := v.lt_of_mem_supp hδ
          have hδgt : β < δ := h1 ▸ hγ_gt
          have heq_wv := hag δ hδα hδgt
          have hδw : δ ∈ w.supp := w.mem_supp_iff.mpr ⟨hδα, heq_wv.symm ▸ (v.mem_supp_iff.mp hδ).2⟩
          refine ⟨δ, hδw, ?_⟩
          rw [heq_wv]; exact heq
      · simp only [toFinset, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨δ, hδ, heq⟩
          have h1 : δ = β := (congrArg (fun p => (ofLex p).1) heq).trans hγ_eq.symm
          have h2 : rank (w ⟨δ, mem_Iio.mpr (w.lt_of_mem_supp hδ)⟩) = (ofLex x).2 :=
            congrArg (fun p => (ofLex p).2) heq
          subst h1
          exact absurd (hlt.trans hk_gt) (not_lt_of_ge h2.ge)
        · rintro ⟨δ, hδ, heq⟩
          have h1 : δ = β := (congrArg (fun p => (ofLex p).1) heq).trans hγ_eq.symm
          have h2 : rank (v ⟨δ, mem_Iio.mpr (v.lt_of_mem_supp hδ)⟩) = (ofLex x).2 :=
            congrArg (fun p => (ofLex p).2) heq
          subst h1
          exact absurd hk_gt (not_lt_of_ge h2.ge)
  exact Subrelation.wf (fun h => hmap _ _ h) (InvImage.wf toFinset ⟨hwf_colex⟩)

/-- **Lemma 3.19 (part 1) of [HuKaSchl14]** (`lem:WellOrder`, `main.tex:582-586`):
For every finite alphabet `Γ`, there is a 3-state `(α)`-automaton recognizing a well-order `⊑`
on `Γ^{(α)}`. -/
theorem exists_wellOrder_automaton (α : Ordinal.{u}) (Γ : Type v) [Finite Γ] [Inhabited Γ] :
    ∃ (le : FinOrdinalWord α Γ → FinOrdinalWord α Γ → Prop)
      (A : OrdinalAutomaton ColexState (Fin 2 → Γ)),
      IsWellOrder (FinOrdinalWord α Γ) (fun w v => le w v ∧ w ≠ v) ∧
      (∀ w, le w w) ∧
      (∀ w v, le w v → le v w → w = v) ∧
      (∀ w₁ w₂ w₃, le w₁ w₂ → le w₂ w₃ → le w₁ w₃) ∧
      (∀ w v, le w v ∨ le v w) ∧
      A.rel α = {ws | le (ws 0) (ws 1)} := by
  classical
  let _ : Fintype Γ := Fintype.ofFinite Γ
  let e := Fintype.equivFin Γ
  let rank : Γ → ℕ := fun a =>
    if a = default then 0 else (e a).1 + 1
  have hdef0 : rank default = 0 := by simp [rank]
  have hinj : Function.Injective rank := by
    intro a b hab
    dsimp [rank] at hab
    by_cases ha : a = default <;> by_cases hb : b = default
    · exact ha.trans hb.symm
    · simp only [ha, hb, ↓reduceIte] at hab
      exact absurd hab (Nat.succ_ne_zero _).symm
    · simp only [ha, hb, ↓reduceIte] at hab
      exact absurd hab (Nat.succ_ne_zero _)
    · simp only [ha, hb, ↓reduceIte] at hab
      exact e.injective (Fin.ext (Nat.succ.inj hab))
  let lt := colexLt (α := α) rank
  let le := colexLe (α := α) rank
  let A : OrdinalAutomaton ColexState (Fin 2 → Γ) :=
    { init := {.eq}
      accept := {.eq, .lt}
      step := fun q a q' =>
        if a 0 = a 1 then q' = q
        else if rank (a 0) < rank (a 1) then q' = .lt
        else q' = .gt
      limStep := fun P q' => P = {q'} }
  have hlt_eq : (fun w v => le w v ∧ w ≠ v) = lt := by
    funext w v
    apply propext
    constructor
    · rintro ⟨rfl | hlt, hne⟩
      · exact absurd rfl hne
      · exact hlt
    · intro hlt
      exact ⟨Or.inr hlt, fun h => colexLt_irrefl rank w (h ▸ hlt)⟩
  have : Std.Trichotomous lt := ⟨fun a b h1 h2 => by
    rcases colexLt_trichotomous hinj a b with h | rfl | h
    · exact absurd h h1
    · rfl
    · exact absurd h h2⟩
  have : IsTrans (FinOrdinalWord α Γ) lt := ⟨fun _ _ _ => colexLt_trans rank⟩
  have hwo : IsWellOrder (FinOrdinalWord α Γ) (fun w v => le w v ∧ w ≠ v) := by
    rw [hlt_eq]
    exact { wf := colexLt_wellFounded hdef0 }
  refine ⟨le, A, hwo, fun _ => Or.inl rfl, ?_, ?_, ?_, ?_⟩
  · intro w v h1 h2
    rcases h1 with rfl | h1
    · rfl
    · rcases h2 with rfl | h2
      · rfl
      · exact absurd (colexLt_trans rank h1 h2) (colexLt_irrefl rank w)
  · intro w₁ w₂ w₃ h12 h23
    rcases h12 with rfl | h12
    · exact h23
    · rcases h23 with rfl | h23
      · exact Or.inr h12
      · exact Or.inr (colexLt_trans rank h12 h23)
  · intro w v
    rcases colexLt_trichotomous hinj w v with h | rfl | h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr (Or.inr h)
  · ext ws
    rw [A.mem_rel_iff, A.mem_language_iff, mem_ofPred_eq]
    set w := ws 0
    set v := ws 1
    let target (β : Ordinal.{u}) : ColexState :=
      if ∀ γ (hγ : γ < α), γ < β → w ⟨γ, mem_Iio.mpr hγ⟩ = v ⟨γ, mem_Iio.mpr hγ⟩ then .eq
      else if ∃ γ, ∃ hγ : γ < α, γ < β ∧
          rank (w ⟨γ, mem_Iio.mpr hγ⟩) < rank (v ⟨γ, mem_Iio.mpr hγ⟩) ∧
          ∀ δ (hδ : δ < α), γ < δ → δ < β → w ⟨δ, mem_Iio.mpr hδ⟩ = v ⟨δ, mem_Iio.mpr hδ⟩
        then .lt
      else .gt
    have htail_const : ∀ β ≤ α, Order.IsSuccLimit β →
        ∃ β₀ < β, ∀ ξ, β₀ ≤ ξ → ξ < β → target ξ = target β := by
      intro β _ hβlim
      have htail_eq : ∃ β₀ < β, ∀ γ (hγ : γ < α), β₀ ≤ γ → γ < β →
          w ⟨γ, mem_Iio.mpr hγ⟩ = v ⟨γ, mem_Iio.mpr hγ⟩ := by
        let S := (w.supp ∪ v.supp).filter (· < β)
        by_cases hSne : S.Nonempty
        · let m := S.max' hSne
          have hm : m < β := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
          refine ⟨m + 1, hβlim.succ_lt hm, fun γ hγ hge hγβ => ?_⟩
          have hnotw : γ ∉ w.supp := fun hw =>
            not_lt_of_ge (Finset.le_max' S γ (Finset.mem_filter.mpr
              ⟨Finset.mem_union_left _ hw, hγβ⟩)) (lt_of_lt_of_le (Order.lt_succ m) hge)
          have hnotv : γ ∉ v.supp := fun hv =>
            not_lt_of_ge (Finset.le_max' S γ (Finset.mem_filter.mpr
              ⟨Finset.mem_union_right _ hv, hγβ⟩)) (lt_of_lt_of_le (Order.lt_succ m) hge)
          rw [w.apply_eq_default_of_not_mem_supp hnotw, v.apply_eq_default_of_not_mem_supp hnotv]
        · rw [Finset.not_nonempty_iff_eq_empty] at hSne
          refine ⟨0, hβlim.bot_lt, fun γ hγ _ hγβ => ?_⟩
          have hnotw : γ ∉ w.supp := fun hw => by
            have : γ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hw, hγβ⟩
            rw [hSne] at this; exact Finset.notMem_empty _ this
          have hnotv : γ ∉ v.supp := fun hv => by
            have : γ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hv, hγβ⟩
            rw [hSne] at this; exact Finset.notMem_empty _ this
          rw [w.apply_eq_default_of_not_mem_supp hnotw, v.apply_eq_default_of_not_mem_supp hnotv]
      obtain ⟨β₀, hβ₀, htail⟩ := htail_eq
      refine ⟨β₀, hβ₀, fun ξ hge hξβ => ?_⟩
      have hag_iff :
          (∀ γ (hγ : γ < α), γ < ξ → w ⟨γ, mem_Iio.mpr hγ⟩ = v ⟨γ, mem_Iio.mpr hγ⟩) ↔
          (∀ γ (hγ : γ < α), γ < β → w ⟨γ, mem_Iio.mpr hγ⟩ = v ⟨γ, mem_Iio.mpr hγ⟩) := by
        constructor
        · intro h γ hγ hγβ
          by_cases h1 : γ < ξ
          · exact h γ hγ h1
          · exact htail γ hγ (hge.trans (not_lt.mp h1)) hγβ
        · intro h γ hγ hγξ; exact h γ hγ (hγξ.trans hξβ)
      have hlt_iff :
          (∃ γ, ∃ hγ : γ < α, γ < ξ ∧
            rank (w ⟨γ, mem_Iio.mpr hγ⟩) < rank (v ⟨γ, mem_Iio.mpr hγ⟩) ∧
            ∀ δ (hδ : δ < α), γ < δ → δ < ξ → w ⟨δ, mem_Iio.mpr hδ⟩ = v ⟨δ, mem_Iio.mpr hδ⟩) ↔
          (∃ γ, ∃ hγ : γ < α, γ < β ∧
            rank (w ⟨γ, mem_Iio.mpr hγ⟩) < rank (v ⟨γ, mem_Iio.mpr hγ⟩) ∧
            ∀ δ (hδ : δ < α), γ < δ → δ < β → w ⟨δ, mem_Iio.mpr hδ⟩ = v ⟨δ, mem_Iio.mpr hδ⟩) := by
        constructor
        · rintro ⟨γ, hγ, hγξ, hlt', hag'⟩
          refine ⟨γ, hγ, hγξ.trans hξβ, hlt', fun δ hδ hγδ hδβ => ?_⟩
          by_cases h1 : δ < ξ
          · exact hag' δ hδ hγδ h1
          · exact htail δ hδ (hge.trans (not_lt.mp h1)) hδβ
        · rintro ⟨γ, hγ, hγβ, hlt', hag'⟩
          have hγξ : γ < ξ := by
            by_contra hge'
            have heq := htail γ hγ (hge.trans (not_lt.mp hge')) hγβ
            rw [heq] at hlt'; exact lt_irrefl _ hlt'
          exact ⟨γ, hγ, hγξ, hlt', fun δ hδ hγδ hδξ => hag' δ hδ hγδ (hδξ.trans hξβ)⟩
      simp only [target, hag_iff, hlt_iff]
    have hstep_target : ∀ γ (hγ : γ < α),
        A.step (target γ) ((FinOrdinalWord.convolve ws).toFun ⟨γ, mem_Iio.mpr hγ⟩)
          (target (γ + 1)) := by
      intro γ hγ
      dsimp only [A]
      rw [FinOrdinalWord.convolve_apply, FinOrdinalWord.convolve_apply]
      split_ifs with heq_γ hlt_γ
      · have hag_iff :
            (∀ δ (hδ : δ < α), δ < γ → w ⟨δ, mem_Iio.mpr hδ⟩ = v ⟨δ, mem_Iio.mpr hδ⟩) ↔
            (∀ δ (hδ : δ < α), δ < γ + 1 → w ⟨δ, mem_Iio.mpr hδ⟩ = v ⟨δ, mem_Iio.mpr hδ⟩) := by
          constructor
          · intro h δ hδ hδβ
            rcases eq_or_lt_of_le (Order.lt_succ_iff.mp hδβ) with rfl | hδlt
            · exact heq_γ
            · exact h δ hδ hδlt
          · intro h δ hδ hδγ; exact h δ hδ (hδγ.trans (Order.lt_succ γ))
        have hlt_iff :
            (∃ δ, ∃ hδ : δ < α, δ < γ ∧
              rank (w ⟨δ, mem_Iio.mpr hδ⟩) < rank (v ⟨δ, mem_Iio.mpr hδ⟩) ∧
              ∀ ζ (hζ : ζ < α), δ < ζ → ζ < γ → w ⟨ζ, mem_Iio.mpr hζ⟩ = v ⟨ζ, mem_Iio.mpr hζ⟩) ↔
            (∃ δ, ∃ hδ : δ < α, δ < γ + 1 ∧
              rank (w ⟨δ, mem_Iio.mpr hδ⟩) < rank (v ⟨δ, mem_Iio.mpr hδ⟩) ∧
              ∀ ζ (hζ : ζ < α), δ < ζ → ζ < γ + 1 →
                w ⟨ζ, mem_Iio.mpr hζ⟩ = v ⟨ζ, mem_Iio.mpr hζ⟩) := by
          constructor
          · rintro ⟨δ, hδ, hδγ, hlt', hag'⟩
            refine ⟨δ, hδ, hδγ.trans (Order.lt_succ γ), hlt', fun ζ hζ hδζ hζβ => ?_⟩
            rcases eq_or_lt_of_le (Order.lt_succ_iff.mp hζβ) with rfl | hζlt
            · exact heq_γ
            · exact hag' ζ hζ hδζ hζlt
          · rintro ⟨δ, hδ, hδβ, hlt', hag'⟩
            rcases eq_or_lt_of_le (Order.lt_succ_iff.mp hδβ) with rfl | hδlt
            · rw [heq_γ] at hlt'; exact absurd hlt' (lt_irrefl _)
            · exact ⟨δ, hδ, hδlt, hlt', fun ζ hζ hδζ hζγ =>
                hag' ζ hζ hδζ (hζγ.trans (Order.lt_succ γ))⟩
        simp only [target, hag_iff, hlt_iff]
      · have hnot_eq : ¬ ∀ δ (hδ : δ < α), δ < γ + 1 →
            w ⟨δ, mem_Iio.mpr hδ⟩ = v ⟨δ, mem_Iio.mpr hδ⟩ :=
          fun h => heq_γ (h γ hγ (Order.lt_succ γ))
        have hex_lt : ∃ δ, ∃ hδ : δ < α, δ < γ + 1 ∧
            rank (w ⟨δ, mem_Iio.mpr hδ⟩) < rank (v ⟨δ, mem_Iio.mpr hδ⟩) ∧
            ∀ ζ (hζ : ζ < α), δ < ζ → ζ < γ + 1 →
              w ⟨ζ, mem_Iio.mpr hζ⟩ = v ⟨ζ, mem_Iio.mpr hζ⟩ :=
          ⟨γ, hγ, Order.lt_succ γ, hlt_γ, fun ζ _ hγζ hζβ =>
            absurd (Order.lt_succ_iff.mp hζβ) (not_le.mpr hγζ)⟩
        dsimp only [target]
        simp only [hnot_eq, ↓reduceIte, hex_lt]
      · have hnot_eq : ¬ ∀ δ (hδ : δ < α), δ < γ + 1 →
            w ⟨δ, mem_Iio.mpr hδ⟩ = v ⟨δ, mem_Iio.mpr hδ⟩ :=
          fun h => heq_γ (h γ hγ (Order.lt_succ γ))
        have hnot_lt : ¬ ∃ δ, ∃ hδ : δ < α, δ < γ + 1 ∧
            rank (w ⟨δ, mem_Iio.mpr hδ⟩) < rank (v ⟨δ, mem_Iio.mpr hδ⟩) ∧
            ∀ ζ (hζ : ζ < α), δ < ζ → ζ < γ + 1 →
              w ⟨ζ, mem_Iio.mpr hζ⟩ = v ⟨ζ, mem_Iio.mpr hζ⟩ := by
          rintro ⟨δ, hδ, hδβ, hlt', hag'⟩
          rcases eq_or_lt_of_le (Order.lt_succ_iff.mp hδβ) with rfl | hδlt
          · exact hlt_γ hlt'
          · exact heq_γ (hag' γ hγ hδlt (Order.lt_succ γ))
        dsimp only [target]
        simp only [hnot_eq, ↓reduceIte, hnot_lt]
    have hstep_det : ∀ q a q₁ q₂, A.step q a q₁ → A.step q a q₂ → q₁ = q₂ := by
      intro q a q₁ q₂ h1 h2
      dsimp [A] at h1 h2
      split_ifs at h1 h2 <;> exact h1.trans h2.symm
    have hrun_uniq : ∀ r : Iic α → ColexState,
        A.IsRun (FinOrdinalWord.convolve ws).toFun r →
        r ⟨0, mem_Iic.mpr zero_le⟩ = .eq →
        ∀ β (h : β ≤ α), r ⟨β, mem_Iic.mpr h⟩ = target β := by
      intro r hr hr0 β
      obtain ⟨hstep, hlim⟩ := A.isRun_iff.mp hr
      induction β using WellFoundedLT.induction with
      | ind β ih =>
        intro hβα
        rcases eq_or_ne β 0 with rfl | hne
        · rw [hr0]; simp [target]
        · by_cases hβlim : Order.IsSuccLimit β
          · obtain ⟨β₀, hβ₀, hconst⟩ := htail_const β hβα hβlim
            have hls : limSet r β = {target β} := by
              ext q; rw [mem_limSet_iff, Set.mem_singleton_iff]
              constructor
              · intro hq
                obtain ⟨ξ, h1, h2, hle, rfl⟩ := hq β₀ hβ₀
                rw [ih ξ h2 hle, hconst ξ h1.le h2]
              · rintro rfl β' hβ'
                have hlt_s : max β' β₀ + 1 < β := by
                  rw [← Order.succ_eq_add_one]; exact hβlim.succ_lt (max_lt hβ' hβ₀)
                refine ⟨max β' β₀ + 1, lt_of_le_of_lt (le_max_left _ _) (Order.lt_succ _),
                  hlt_s, hlt_s.le.trans hβα, ?_⟩
                rw [ih _ hlt_s (hlt_s.le.trans hβα), hconst _
                  ((le_max_right β' β₀).trans (ord_le_add_right _ 1)) hlt_s]
            have htrans := hlim β hβα hβlim
            dsimp [A] at htrans
            rw [hls] at htrans
            exact (Set.singleton_eq_singleton_iff.mp htrans).symm
          · have hnot_pre : ¬ Order.IsSuccPrelimit β := fun hpre =>
              hβlim ⟨fun hmin => hne (le_antisymm (hmin zero_le) zero_le), hpre⟩
            rw [Order.not_isSuccPrelimit_iff] at hnot_pre
            rcases hnot_pre with ⟨γ, hγ⟩
            have hβeq : β = γ + 1 := by rw [← Order.succ_eq_add_one, hγ.succ_eq]
            have hγ_lt_β : γ < β := by rw [hβeq]; exact Order.lt_succ γ
            have hγ_lt : γ < α := hγ_lt_β.trans_le hβα
            have hst := hstep γ hγ_lt
            have hrγ : r ⟨γ, mem_Iic.mpr hγ_lt.le⟩ = target γ := ih γ hγ_lt_β hγ_lt.le
            rw [hrγ] at hst
            have hrβ : r ⟨β, mem_Iic.mpr hβα⟩ =
                r ⟨γ + 1, mem_Iic.mpr (Order.succ_le_of_lt hγ_lt)⟩ := by
              congr 1; ext; exact hβeq
            rw [hrβ, hβeq]
            exact hstep_det _ _ _ _ hst (hstep_target γ hγ_lt)
    have htarget_run : A.IsRun (FinOrdinalWord.convolve ws).toFun (fun β => target β.1) := by
      refine A.isRun_iff.mpr ⟨hstep_target, fun β hβα hβlim => ?_⟩
      obtain ⟨β₀, hβ₀, hconst⟩ := htail_const β hβα hβlim
      dsimp [A]
      ext q; rw [mem_limSet_iff, Set.mem_singleton_iff]
      constructor
      · intro hq
        obtain ⟨ξ, h1, h2, _, rfl⟩ := hq β₀ hβ₀
        exact hconst ξ h1.le h2
      · rintro rfl β' hβ'
        refine ⟨max β' β₀ + 1, lt_of_le_of_lt (le_max_left _ _) (Order.lt_succ _),
          hβlim.succ_lt (max_lt hβ' hβ₀), (hβlim.succ_lt (max_lt hβ' hβ₀)).le.trans hβα, ?_⟩
        exact hconst _ ((le_max_right β' β₀).trans (Order.le_succ _))
          (hβlim.succ_lt (max_lt hβ' hβ₀))
    have htarget_α : target α ∈ A.accept ↔ le w v := by
      dsimp only [A, target, le, colexLe, colexLt]
      split_ifs with heq hlt
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, true_iff]
        left; ext ⟨γ, hγ⟩; exact heq γ hγ hγ
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_true, true_iff]
        right
        rcases hlt with ⟨γ, hγ, _, hlt', hag'⟩
        exact ⟨γ, hγ, hlt', fun δ hδ hγδ => hag' δ hδ hγδ hδ⟩
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, or_self, false_iff]
        rintro (heqw | ⟨γ, hγ, hlt', hag'⟩)
        · exact heq fun γ hγ _ => by rw [heqw]
        · exact hlt ⟨γ, hγ, hγ, hlt', fun δ hδ hγδ _ => hag' δ hδ hγδ⟩
    constructor
    · rintro ⟨q₀, hq₀, qf, hqf, hrun⟩
      obtain ⟨r, hr, hr0, hrα⟩ := A.hasRun_iff.mp hrun
      have hq₀' : q₀ = .eq := hq₀
      rw [← htarget_α, ← hrun_uniq r hr (hr0.trans hq₀') α le_rfl, hrα]
      exact hqf
    · intro hle
      refine ⟨.eq, rfl, target α, htarget_α.mpr hle,
        A.hasRun_iff.mpr ⟨fun β => target β.1, htarget_run, by simp [target], rfl⟩⟩

end

end Papers.arxiv_1410_5197
