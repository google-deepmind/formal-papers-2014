module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thi-Minh-Tam Nguyen, Viet-Trung Vu,
   The-Vinh Doan, Duc-Khanh Tran, "Resolution in Linguistic First Order Logic based on Linear
   Symmetrical Hedge Algebra", arXiv:1403.6237, https://arxiv.org/abs/1403.6237. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1403_6237.HedgeAlgebra

import Mathlib.Tactic.Cases

/-!
# Concrete Free Linear Symmetrical Hedge Algebras

This module constructs a genuine infinite free linear symmetrical hedge algebra `FreeLinTerm`
for arbitrary linearly ordered positive and negative hedge types `HPos` (`H⁺`) and `HNeg` (`H⁻`),
giving a non-degenerate intended-domain witness of `FreeLinSymHedgeAlgebra` and
`LinguisticTruthDomain`, as well as the specific four-hedge algebra `{V, M} ∪ {P, L}` used in
Example `eg:RT` (`main.tex:550-615`) of `arXiv:1403.6237`.

## Main definitions

- `FreeLinTerm`: terms `(pos, hedges)` generated freely from `{c⁻, c⁺}` by `HPos ⊕ HNeg`.
- `FreeLinTerm.freeLinSymHedgeAlgebra`: proves `FreeLinTerm` satisfies every axiom of
  `FreeLinSymHedgeAlgebra`.
- `ExampleHPos`, `ExampleHNeg`, `ExampleTruthDomain`: the concrete 4-hedge algebra
  `H⁺ = {M < V}`, `H⁻ = {P < L}` of Example `eg:RT` (`main.tex:552-554`).
-/

public section

namespace Papers.arxiv_1403_6237

universe u v

/-- A term in the concrete free `lin-HA` generated from `{c⁻, c⁺}` by linearly ordered hedge
sets `HPos` (`H⁺`) and `HNeg` (`H⁻`). Here `pos = true` represents `c⁺`, `pos = false` represents
`c⁻`, and `hedges` lists hedges in bottom-up order `[h₁, ..., hₙ]`. -/
@[ext]
structure FreeLinTerm (HPos : Type u) (HNeg : Type v) : Type max u v where
  /-- Primary generator sign: `true` for `c⁺`, `false` for `c⁻`. -/
  pos : Bool
  /-- Bottom-up list of hedges applied to the primary generator. -/
  hedges : List (HPos ⊕ HNeg)
  deriving DecidableEq

namespace FreeLinTerm

/-- Hedge action on `FreeLinTerm`: append hedge `h` to the bottom-up hedge string. -/
def actHedge {HPos : Type u} {HNeg : Type v} (h : HPos ⊕ HNeg)
    (x : FreeLinTerm HPos HNeg) : FreeLinTerm HPos HNeg :=
  ⟨x.pos, x.hedges ++ [h]⟩

/-- Direction step: applying a hedge in `H⁺` preserves direction while `H⁻` reverses it. -/
def stepDir {HPos : Type u} {HNeg : Type v} (h : HPos ⊕ HNeg) (dir : Bool) : Bool :=
  match h with
  | .inl _ => dir
  | .inr _ => !dir

/-- Semantic direction after applying a bottom-up list of hedges starting at `dir`. -/
def dirAfter {HPos : Type u} {HNeg : Type v} : Bool → List (HPos ⊕ HNeg) → Bool
  | dir, [] => dir
  | dir, h :: hs => dirAfter (stepDir h dir) hs

theorem dirAfter_append {HPos : Type u} {HNeg : Type v} (dir : Bool)
    (hs ks : List (HPos ⊕ HNeg)) :
    dirAfter dir (hs ++ ks) = dirAfter (dirAfter dir hs) ks := by
  induction hs generalizing dir with
  | nil => rfl
  | cons h t ih => exact ih (stepDir h dir)

theorem applyHedges_actHedge {HPos : Type u} {HNeg : Type v} (hs : List (HPos ⊕ HNeg))
    (x : FreeLinTerm HPos HNeg) :
    applyHedges actHedge hs x = ⟨x.pos, x.hedges ++ hs⟩ := by
  induction hs generalizing x with
  | nil => simp [applyHedges_nil]
  | cons h t ih =>
    simp [applyHedges_cons, actHedge, ih, List.append_assoc]

section Order

variable {HPos : Type u} {HNeg : Type v} [LinearOrder HPos] [LinearOrder HNeg]

/-- Elementary three-way comparison from a linear order. -/
private def cmpLin {α : Type*} [LinearOrder α] (a b : α) : Ordering :=
  if a < b then .lt else if a = b then .eq else .gt

private theorem cmpLin_refl {α : Type*} [LinearOrder α] (a : α) : cmpLin a a = .eq := by
  simp [cmpLin]

private theorem cmpLin_swap {α : Type*} [LinearOrder α] (a b : α) :
    (cmpLin a b).swap = cmpLin b a := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have h1 : ¬ b < a := not_lt_of_gt hlt
    have h2 : b ≠ a := ne_of_gt hlt
    simp [cmpLin, hlt, h1, h2, Ordering.swap]
  · simp [cmpLin, Ordering.swap]
  · have h1 : ¬ a < b := not_lt_of_gt hgt
    have h2 : a ≠ b := ne_of_gt hgt
    simp [cmpLin, hgt, h1, h2, Ordering.swap]

private theorem cmpLin_eq_iff {α : Type*} [LinearOrder α] (a b : α) :
    cmpLin a b = .eq ↔ a = b := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · simp [cmpLin, hlt, ne_of_lt hlt]
  · simp [cmpLin]
  · simp [cmpLin, not_lt_of_gt hgt, ne_of_gt hgt]

private theorem cmpLin_lt_iff {α : Type*} [LinearOrder α] (a b : α) :
    cmpLin a b = .lt ↔ a < b := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · simp [cmpLin, hlt]
  · simp [cmpLin]
  · simp [cmpLin, not_lt_of_gt hgt, ne_of_gt hgt]

private theorem cmpLin_gt_iff {α : Type*} [LinearOrder α] (a b : α) :
    cmpLin a b = .gt ↔ b < a := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · simp [cmpLin, hlt, not_lt_of_gt hlt]
  · simp [cmpLin]
  · simp [cmpLin, hgt, not_lt_of_gt hgt, ne_of_gt hgt]

/-- Compare two optional hedges under current semantic direction `dir` (`true` = increasing). -/
def cmpOpt (dir : Bool) : Option (HPos ⊕ HNeg) → Option (HPos ⊕ HNeg) → Ordering
  | none, none => .eq
  | none, some (.inl _) => if dir then .lt else .gt
  | none, some (.inr _) => if dir then .gt else .lt
  | some (.inl _), none => if dir then .gt else .lt
  | some (.inr _), none => if dir then .lt else .gt
  | some (.inl a), some (.inl b) => if dir then cmpLin a b else cmpLin b a
  | some (.inr a), some (.inr b) => if dir then cmpLin b a else cmpLin a b
  | some (.inl _), some (.inr _) => if dir then .gt else .lt
  | some (.inr _), some (.inl _) => if dir then .lt else .gt

/-- Lexicographic comparison of hedge lists starting from direction `dir`. -/
def cmpHedges (dir : Bool) : List (HPos ⊕ HNeg) → List (HPos ⊕ HNeg) → Ordering
  | [], [] => .eq
  | [], k :: _ => cmpOpt dir none (some k)
  | h :: _, [] => cmpOpt dir (some h) none
  | h :: hs, k :: ks =>
    match cmpOpt dir (some h) (some k) with
    | .eq => cmpHedges (stepDir h dir) hs ks
    | o => o

/-- Total three-way comparison on `FreeLinTerm HPos HNeg`. -/
def cmp (x y : FreeLinTerm HPos HNeg) : Ordering :=
  match x.pos, y.pos with
  | false, true => .lt
  | true, false => .gt
  | b, _ => cmpHedges b x.hedges y.hedges

private theorem cmpOpt_refl (dir : Bool) (o : Option (HPos ⊕ HNeg)) :
    cmpOpt dir o o = .eq := by
  cases o with
  | none => rfl
  | some h => cases h <;> cases dir <;> simp [cmpOpt, cmpLin_refl]

private theorem cmpOpt_swap (dir : Bool) (o₁ o₂ : Option (HPos ⊕ HNeg)) :
    (cmpOpt dir o₁ o₂).swap = cmpOpt dir o₂ o₁ := by
  cases o₁ with
  | none =>
    cases o₂ with
    | none => rfl
    | some h => cases h <;> cases dir <;> rfl
  | some h =>
    cases o₂ with
    | none => cases h <;> cases dir <;> rfl
    | some k =>
      cases h <;> cases k <;> cases dir <;>
        simp [cmpOpt, cmpLin_swap]

private theorem cmpOpt_eq_iff (dir : Bool) (o₁ o₂ : Option (HPos ⊕ HNeg)) :
    cmpOpt dir o₁ o₂ = .eq ↔ o₁ = o₂ := by
  cases o₁ with
  | none =>
    cases o₂ with
    | none => simp [cmpOpt]
    | some h => cases h <;> cases dir <;> simp [cmpOpt]
  | some h =>
    cases o₂ with
    | none => cases h <;> cases dir <;> simp [cmpOpt]
    | some k =>
      cases h <;> cases k <;> cases dir <;>
        simp only [cmpOpt, Bool.false_eq_true, ↓reduceIte, cmpLin_eq_iff,
          Option.some.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] <;>
        exact eq_comm

private theorem cmpOpt_trans (dir : Bool) {o₁ o₂ o₃ : Option (HPos ⊕ HNeg)}
    (h₁ : cmpOpt dir o₁ o₂ = .lt) (h₂ : cmpOpt dir o₂ o₃ = .lt) :
    cmpOpt dir o₁ o₃ = .lt := by
  cases o₁ with
  | none =>
    cases o₂ with
    | none => simp [cmpOpt] at h₁
    | some b =>
      cases o₃ with
      | none => cases b <;> cases dir <;> simp [cmpOpt] at h₁ h₂
      | some c => cases b <;> cases c <;> cases dir <;> simp [cmpOpt] at h₁ h₂ ⊢
  | some a =>
    cases o₂ with
    | none =>
      cases o₃ with
      | none => cases a <;> cases dir <;> simp [cmpOpt] at h₂
      | some c => cases a <;> cases c <;> cases dir <;> simp [cmpOpt] at h₁ h₂ ⊢
    | some b =>
      cases o₃ with
      | none => cases a <;> cases b <;> cases dir <;> simp [cmpOpt] at h₁ h₂ ⊢
      | some c =>
        cases a <;> cases b <;> cases c <;> cases dir <;>
          simp only [cmpOpt, Bool.false_eq_true, ↓reduceIte, cmpLin_lt_iff,
            reduceCtorEq] at h₁ h₂ ⊢
        · exact lt_trans h₂ h₁
        · exact lt_trans h₁ h₂
        · exact lt_trans h₁ h₂
        · exact lt_trans h₂ h₁

private theorem cmpHedges_refl (dir : Bool) (hs : List (HPos ⊕ HNeg)) :
    cmpHedges dir hs hs = .eq := by
  induction hs generalizing dir with
  | nil => rfl
  | cons h t ih => simp [cmpHedges, cmpOpt_refl, ih]

private theorem cmpHedges_swap (dir : Bool) (hs ks : List (HPos ⊕ HNeg)) :
    (cmpHedges dir hs ks).swap = cmpHedges dir ks hs := by
  induction hs generalizing ks dir with
  | nil =>
    cases ks with
    | nil => rfl
    | cons k r => exact cmpOpt_swap dir none (some k)
  | cons h t ih =>
    cases ks with
    | nil => exact cmpOpt_swap dir (some h) none
    | cons k r =>
      unfold cmpHedges
      have hsw := cmpOpt_swap dir (some h) (some k)
      cases hcmp : cmpOpt dir (some h) (some k)
      · rw [hcmp] at hsw; rw [← hsw]; rfl
      · have heq : h = k := Option.some.inj ((cmpOpt_eq_iff dir _ _).mp hcmp)
        subst heq; rw [cmpOpt_refl]; exact ih (stepDir h dir) r
      · rw [hcmp] at hsw; rw [← hsw]; rfl

private theorem cmpHedges_eq_iff (dir : Bool) (hs ks : List (HPos ⊕ HNeg)) :
    cmpHedges dir hs ks = .eq ↔ hs = ks := by
  induction hs generalizing ks dir with
  | nil =>
    cases ks with
    | nil => simp [cmpHedges]
    | cons k r => simp only [cmpHedges, cmpOpt_eq_iff, reduceCtorEq]
  | cons h t ih =>
    cases ks with
    | nil => simp only [cmpHedges, cmpOpt_eq_iff, reduceCtorEq]
    | cons k r =>
      unfold cmpHedges
      cases hcmp : cmpOpt dir (some h) (some k)
      · have hne : h ≠ k := fun heq => by rw [heq, cmpOpt_refl] at hcmp; cases hcmp
        simp [hne]
      · have heq : h = k := Option.some.inj ((cmpOpt_eq_iff dir _ _).mp hcmp)
        subst heq; simp [ih]
      · have hne : h ≠ k := fun heq => by rw [heq, cmpOpt_refl] at hcmp; cases hcmp
        simp [hne]

private theorem cmpHedges_trans (dir : Bool) {hs ks ms : List (HPos ⊕ HNeg)}
    (h₁ : cmpHedges dir hs ks = .lt) (h₂ : cmpHedges dir ks ms = .lt) :
    cmpHedges dir hs ms = .lt := by
  induction hs generalizing ks ms dir with
  | nil =>
    cases ks with
    | nil => simp [cmpHedges] at h₁
    | cons k r =>
      cases ms with
      | nil =>
        have h' := cmpOpt_trans dir h₁ h₂
        simp [cmpOpt] at h'
      | cons m s =>
        unfold cmpHedges at h₂
        cases hcmp : cmpOpt dir (some k) (some m)
        · exact cmpOpt_trans dir h₁ hcmp
        · have heq : k = m := Option.some.inj ((cmpOpt_eq_iff dir _ _).mp hcmp)
          subst heq; exact h₁
        · rw [hcmp] at h₂; cases h₂
  | cons h t ih =>
    cases ks with
    | nil =>
      cases ms with
      | nil => simp [cmpHedges] at h₂
      | cons m s =>
        unfold cmpHedges
        have hlt := cmpOpt_trans dir h₁ h₂
        rw [hlt]
    | cons k r =>
      cases ms with
      | nil =>
        unfold cmpHedges at h₁
        cases hcmp : cmpOpt dir (some h) (some k)
        · exact cmpOpt_trans dir hcmp h₂
        · have heq : h = k := Option.some.inj ((cmpOpt_eq_iff dir _ _).mp hcmp)
          subst heq; exact h₂
        · rw [hcmp] at h₁; cases h₁
      | cons m s =>
        unfold cmpHedges at h₁ h₂ ⊢
        cases hcmp₁ : cmpOpt dir (some h) (some k) <;>
          cases hcmp₂ : cmpOpt dir (some k) (some m)
        · rw [cmpOpt_trans dir hcmp₁ hcmp₂]
        · have heq : k = m := Option.some.inj ((cmpOpt_eq_iff dir _ _).mp hcmp₂)
          subst heq; rw [hcmp₁]
        · rw [hcmp₂] at h₂; cases h₂
        · have heq : h = k := Option.some.inj ((cmpOpt_eq_iff dir _ _).mp hcmp₁)
          subst heq; rw [hcmp₂]
        · have heq₁ : h = k := Option.some.inj ((cmpOpt_eq_iff dir _ _).mp hcmp₁)
          have heq₂ : k = m := Option.some.inj ((cmpOpt_eq_iff dir _ _).mp hcmp₂)
          subst heq₁; subst heq₂
          rw [cmpOpt_refl]
          rw [hcmp₁] at h₁; rw [hcmp₂] at h₂
          exact ih (stepDir h dir) h₁ h₂
        · rw [hcmp₂] at h₂; cases h₂
        · rw [hcmp₁] at h₁; cases h₁
        · rw [hcmp₁] at h₁; cases h₁
        · rw [hcmp₁] at h₁; cases h₁

private theorem cmp_refl (x : FreeLinTerm HPos HNeg) : cmp x x = .eq := by
  cases x with | mk b hs => cases b <;> simp [cmp, cmpHedges_refl]

private theorem cmp_swap (x y : FreeLinTerm HPos HNeg) : (cmp x y).swap = cmp y x := by
  cases x with | mk bx hx =>
  cases y with | mk by_ hy =>
  cases bx <;> cases by_ <;> simp [cmp, cmpHedges_swap]

private theorem cmp_eq_iff (x y : FreeLinTerm HPos HNeg) : cmp x y = .eq ↔ x = y := by
  cases x with | mk bx hx =>
  cases y with | mk by_ hy =>
  cases bx <;> cases by_ <;> simp [cmp, cmpHedges_eq_iff]

private theorem cmp_trans {x y z : FreeLinTerm HPos HNeg}
    (h₁ : cmp x y = .lt) (h₂ : cmp y z = .lt) : cmp x z = .lt := by
  cases x with | mk bx hx =>
  cases y with | mk by_ hy =>
  cases z with | mk bz hz =>
  cases bx <;> cases by_ <;> cases bz <;> simp only [cmp, reduceCtorEq] at h₁ h₂ ⊢
  · exact cmpHedges_trans false h₁ h₂
  · exact cmpHedges_trans true h₁ h₂

/-- Linear order on `FreeLinTerm HPos HNeg`. -/
instance instLinearOrder : LinearOrder (FreeLinTerm HPos HNeg) where
  le x y := cmp x y ≠ .gt
  lt x y := cmp x y = .lt
  le_refl x := by simp [cmp_refl]
  le_trans a b c hab hbc := by
    cases h1 : cmp a b
    · cases h2 : cmp b c
      · rw [cmp_trans h1 h2]; decide
      · rw [(cmp_eq_iff b c).mp h2] at h1; rw [h1]; decide
      · exact absurd h2 hbc
    · rw [(cmp_eq_iff a b).mp h1]; exact hbc
    · exact absurd h1 hab
  lt_iff_le_not_ge a b := by
    have hsw := cmp_swap a b
    cases h : cmp a b
    · rw [h] at hsw; simp [← hsw]
    · rw [h] at hsw; simp [← hsw]
    · rw [h] at hsw; simp [← hsw]
  le_antisymm a b hab hba := by
    have hsw := cmp_swap a b
    cases h : cmp a b
    · rw [h] at hsw; exact absurd hsw.symm hba
    · exact (cmp_eq_iff a b).mp h
    · exact absurd h hab
  le_total a b := by
    have hsw := cmp_swap a b
    cases h : cmp a b
    · left; decide
    · left; decide
    · right; rw [← hsw, h]; decide
  toDecidableLE a b := inferInstanceAs (Decidable (cmp a b ≠ .gt))
  toDecidableEq := inferInstance
  toDecidableLT a b := inferInstanceAs (Decidable (cmp a b = .lt))

theorem cmpHedges_append_prefix (dir : Bool) (p hs ks : List (HPos ⊕ HNeg)) :
    cmpHedges dir (p ++ hs) (p ++ ks) = cmpHedges (dirAfter dir p) hs ks := by
  induction p generalizing dir with
  | nil => rfl
  | cons h t ih => simp [cmpHedges, cmpOpt_refl, dirAfter, ih]

theorem cmp_lt_iff {x y : FreeLinTerm HPos HNeg} : x < y ↔ cmp x y = .lt := Iff.rfl

theorem cmp_le_iff {x y : FreeLinTerm HPos HNeg} : x ≤ y ↔ cmp x y ≠ .gt := Iff.rfl

private theorem cmpHedges_ne_head (dir : Bool) {h k : HPos ⊕ HNeg}
    (hs ks : List (HPos ⊕ HNeg)) (hne : h ≠ k) :
    cmpHedges dir (h :: hs) (k :: ks) = cmpOpt dir (some h) (some k) := by
  unfold cmpHedges
  cases hcmp : cmpOpt dir (some h) (some k)
  · rfl
  · exact absurd (Option.some.inj ((cmpOpt_eq_iff dir _ _).mp hcmp)) hne
  · rfl

private theorem cmp_actHedge_right (h : HPos ⊕ HNeg) (x : FreeLinTerm HPos HNeg) :
    cmp x (actHedge h x) = cmpOpt (dirAfter x.pos x.hedges) none (some h) := by
  cases x with | mk b hs =>
  cases b <;> simpa [cmp, actHedge, cmpHedges] using cmpHedges_append_prefix _ hs [] [h]

private theorem cmp_actHedge_left (h : HPos ⊕ HNeg) (x : FreeLinTerm HPos HNeg) :
    cmp (actHedge h x) x = cmpOpt (dirAfter x.pos x.hedges) (some h) none := by
  cases x with | mk b hs =>
  cases b <;> simpa [cmp, actHedge, cmpHedges] using cmpHedges_append_prefix _ hs [h] []

private theorem cmp_actHedge_actHedge (h k : HPos ⊕ HNeg) (x : FreeLinTerm HPos HNeg) :
    cmp (actHedge h x) (actHedge k x) = cmpOpt (dirAfter x.pos x.hedges) (some h) (some k) := by
  by_cases heq : h = k
  · subst heq; rw [cmp_refl, cmpOpt_refl]
  · cases x with | mk b hs =>
    cases b <;>
      simpa [cmp, actHedge, cmpHedges_ne_head _ _ _ heq] using
        cmpHedges_append_prefix _ hs [h] [k]

private theorem cmpHedges_append_singleton_right (dir : Bool) (h : HPos ⊕ HNeg)
    (us vs : List (HPos ⊕ HNeg)) (hnp : ¬ vs <+: us) :
    cmpHedges dir us (vs ++ [h]) = cmpHedges dir us vs := by
  induction us generalizing vs dir with
  | nil =>
    cases vs with
    | nil => exact absurd ⟨[], rfl⟩ hnp
    | cons _ _ => rfl
  | cons u0 ut ih =>
    cases vs with
    | nil => exact absurd ⟨u0 :: ut, rfl⟩ hnp
    | cons v0 vt =>
      simp only [List.cons_append, cmpHedges]
      cases hopt : cmpOpt dir (some u0) (some v0)
      · rfl
      · have heq : u0 = v0 := Option.some.inj ((cmpOpt_eq_iff dir _ _).mp hopt)
        subst heq
        exact ih (stepDir u0 dir) vt (fun ⟨ts, hts⟩ => hnp ⟨ts, by simp [hts]⟩)
      · rfl

private theorem cmpHedges_append_singleton_left (dir : Bool) (h : HPos ⊕ HNeg)
    (vs us : List (HPos ⊕ HNeg)) (hnp : ¬ vs <+: us) :
    cmpHedges dir (vs ++ [h]) us = cmpHedges dir vs us := by
  induction vs generalizing us dir with
  | nil => exact absurd ⟨us, rfl⟩ hnp
  | cons v0 vt ih =>
    cases us with
    | nil => rfl
    | cons u0 ut =>
      simp only [List.cons_append, cmpHedges]
      cases hopt : cmpOpt dir (some v0) (some u0)
      · rfl
      · have heq : v0 = u0 := Option.some.inj ((cmpOpt_eq_iff dir _ _).mp hopt)
        subst heq
        exact ih (stepDir v0 dir) ut (fun ⟨ts, hts⟩ => hnp ⟨ts, by simp [hts]⟩)
      · rfl

private theorem cmp_le_not_mem_right {u v : FreeLinTerm HPos HNeg}
    (hnot : u ∉ GeneratedFrom actHedge v) (huv : u ≤ v) (h : HPos ⊕ HNeg) :
    u ≤ actHedge h v := by
  cases u with | mk bu us =>
  cases v with | mk bv vs =>
  cases bu <;> cases bv
  · have hnp : ¬ vs <+: us := fun ⟨ts, hts⟩ =>
      hnot ((mem_generatedFrom_iff).mpr
        ⟨ts, by rw [applyHedges_actHedge]; exact FreeLinTerm.ext rfl hts⟩)
    rw [cmp_le_iff] at huv ⊢
    simpa [cmp, actHedge, cmpHedges_append_singleton_right false h us vs hnp] using huv
  · rw [cmp_le_iff]; simp [cmp, actHedge]
  · rw [cmp_le_iff] at huv; simp [cmp] at huv
  · have hnp : ¬ vs <+: us := fun ⟨ts, hts⟩ =>
      hnot ((mem_generatedFrom_iff).mpr
        ⟨ts, by rw [applyHedges_actHedge]; exact FreeLinTerm.ext rfl hts⟩)
    rw [cmp_le_iff] at huv ⊢
    simpa [cmp, actHedge, cmpHedges_append_singleton_right true h us vs hnp] using huv

private theorem cmp_le_not_mem_left {u v : FreeLinTerm HPos HNeg}
    (hnot : u ∉ GeneratedFrom actHedge v) (hvu : v ≤ u) (h : HPos ⊕ HNeg) :
    actHedge h v ≤ u := by
  cases u with | mk bu us =>
  cases v with | mk bv vs =>
  cases bu <;> cases bv
  · have hnp : ¬ vs <+: us := fun ⟨ts, hts⟩ =>
      hnot ((mem_generatedFrom_iff).mpr
        ⟨ts, by rw [applyHedges_actHedge]; exact FreeLinTerm.ext rfl hts⟩)
    rw [cmp_le_iff] at hvu ⊢
    simpa [cmp, actHedge, cmpHedges_append_singleton_left false h vs us hnp] using hvu
  · rw [cmp_le_iff] at hvu; simp [cmp] at hvu
  · rw [cmp_le_iff]; simp [cmp, actHedge]
  · have hnp : ¬ vs <+: us := fun ⟨ts, hts⟩ =>
      hnot ((mem_generatedFrom_iff).mpr
        ⟨ts, by rw [applyHedges_actHedge]; exact FreeLinTerm.ext rfl hts⟩)
    rw [cmp_le_iff] at hvu ⊢
    simpa [cmp, actHedge, cmpHedges_append_singleton_left true h vs us hnp] using hvu

private theorem modifiesStronger_inl {a b : HPos} (hba : b ≤ a) :
    ModifiesStronger (X := FreeLinTerm HPos HNeg) actHedge (.inl a) (.inl b) := by
  rw [modifiesStronger_iff]
  intro x
  cases hd : dirAfter x.pos x.hedges
  · right
    refine ⟨?_, ?_⟩
    · rw [cmp_le_iff, cmp_actHedge_actHedge, hd]
      simp [cmpOpt, cmpLin_gt_iff, not_lt.mpr hba]
    · rw [cmp_le_iff, cmp_actHedge_left, hd]; simp [cmpOpt]
  · left
    refine ⟨?_, ?_⟩
    · rw [cmp_le_iff, cmp_actHedge_right, hd]; simp [cmpOpt]
    · rw [cmp_le_iff, cmp_actHedge_actHedge, hd]
      simp [cmpOpt, cmpLin_gt_iff, not_lt.mpr hba]

private theorem modifiesStronger_inr {a b : HNeg} (hba : b ≤ a) :
    ModifiesStronger (X := FreeLinTerm HPos HNeg) actHedge (.inr a) (.inr b) := by
  rw [modifiesStronger_iff]
  intro x
  cases hd : dirAfter x.pos x.hedges
  · left
    refine ⟨?_, ?_⟩
    · rw [cmp_le_iff, cmp_actHedge_right, hd]; simp [cmpOpt]
    · rw [cmp_le_iff, cmp_actHedge_actHedge, hd]
      simp [cmpOpt, cmpLin_gt_iff, not_lt.mpr hba]
  · right
    refine ⟨?_, ?_⟩
    · rw [cmp_le_iff, cmp_actHedge_actHedge, hd]
      simp [cmpOpt, cmpLin_gt_iff, not_lt.mpr hba]
    · rw [cmp_le_iff, cmp_actHedge_left, hd]; simp [cmpOpt]

/-- The concrete `FreeLinTerm HPos HNeg` satisfies all axioms of `FreeLinSymHedgeAlgebra`. -/
def freeLinSymHedgeAlgebra : FreeLinSymHedgeAlgebra (FreeLinTerm HPos HNeg) (HPos ⊕ HNeg) where
  gen := {⟨false, []⟩, ⟨true, []⟩}
  act := actHedge
  generated := fun x => by
    cases x with | mk b hs =>
    cases b
    · exact ⟨⟨false, []⟩, Or.inl rfl, (mem_generatedFrom_iff).mpr
        ⟨hs, by simp [applyHedges_actHedge]⟩⟩
    · exact ⟨⟨true, []⟩, Or.inr rfl, (mem_generatedFrom_iff).mpr
        ⟨hs, by simp [applyHedges_actHedge]⟩⟩
  act_comparable := fun _ _ => le_total _ _
  pos_or_neg := fun k h => by
    cases k with
    | inl kp =>
      left; rw [isPositiveWrt_iff]; intro x
      have h1 := cmp_actHedge_right h x
      have h2 := cmp_actHedge_right (.inl kp) (actHedge h x)
      have hd : dirAfter (actHedge h x).pos (actHedge h x).hedges =
          stepDir h (dirAfter x.pos x.hedges) := by
        simp [actHedge, dirAfter_append, dirAfter]
      rw [hd] at h2
      constructor
      · intro hle
        rw [cmp_le_iff, h2]
        rw [cmp_le_iff, h1] at hle
        cases h <;> cases hdir : dirAfter x.pos x.hedges <;>
          simp [hdir, cmpOpt, stepDir] at hle ⊢
      · intro hle
        rw [cmp_le_iff, ← cmp_swap, h2]
        rw [cmp_le_iff, ← cmp_swap, h1] at hle
        cases h <;> cases hdir : dirAfter x.pos x.hedges <;>
          simp [hdir, cmpOpt, stepDir, Ordering.swap] at hle ⊢
    | inr kn =>
      right; rw [isNegativeWrt_iff]; intro x
      have h1 := cmp_actHedge_right h x
      have h2 := cmp_actHedge_right (.inr kn) (actHedge h x)
      have hd : dirAfter (actHedge h x).pos (actHedge h x).hedges =
          stepDir h (dirAfter x.pos x.hedges) := by
        simp [actHedge, dirAfter_append, dirAfter]
      rw [hd] at h2
      constructor
      · intro hle
        rw [cmp_le_iff, ← cmp_swap, h2]
        rw [cmp_le_iff, h1] at hle
        cases h <;> cases hdir : dirAfter x.pos x.hedges <;>
          simp [hdir, cmpOpt, stepDir, Ordering.swap] at hle ⊢
      · intro hle
        rw [cmp_le_iff, h2]
        rw [cmp_le_iff, ← cmp_swap, h1] at hle
        cases h <;> cases hdir : dirAfter x.pos x.hedges <;>
          simp [hdir, cmpOpt, stepDir, Ordering.swap] at hle ⊢
  indep_disjoint := fun {u v x} hind hx hv => by
    rw [independent_iff] at hind
    rw [mem_generatedFrom_iff] at hx hv
    rcases hx with ⟨hs, rfl⟩
    rcases hv with ⟨ks, heq⟩
    simp only [applyHedges_actHedge, FreeLinTerm.mk.injEq] at heq
    rcases heq with ⟨hb, hlist⟩
    rcases List.append_eq_append_iff.mp hlist with ⟨ms, h1, _⟩ | ⟨ms, h1, _⟩
    · exact hind.1 ((mem_generatedFrom_iff).mpr
        ⟨ms, by rw [applyHedges_actHedge]; exact FreeLinTerm.ext hb h1.symm⟩)
    · exact hind.2 ((mem_generatedFrom_iff).mpr
        ⟨ms, by rw [applyHedges_actHedge]; exact FreeLinTerm.ext hb.symm h1.symm⟩)
  indep_incomp := fun _ hincomp => by
    rw [incomparable_iff] at hincomp
    exact absurd (le_total _ _) (fun h => h.elim hincomp.1 hincomp.2)
  not_mem_of_ne := fun {h x} _ hmem => by
    rw [mem_generatedFrom_iff] at hmem
    rcases hmem with ⟨hs, heq⟩
    rw [applyHedges_actHedge] at heq
    have hlen := congrArg (fun t : FreeLinTerm HPos HNeg => t.hedges.length) heq
    simp [actHedge] at hlen
  fixed_all := fun {h x} hfix => by
    have hlen := congrArg (fun t : FreeLinTerm HPos HNeg => t.hedges.length) hfix
    simp [actHedge] at hlen
  mono_of_ne_hedge := fun {h k x} hne hle h' k' => by
    rw [cmp_le_iff, cmp_actHedge_actHedge] at hle
    rw [cmp_le_iff]
    cases x with | mk b hs =>
    cases h' <;> cases k' <;> cases b <;>
      simpa [applyOptHedge_none, applyOptHedge_some, cmp, actHedge, List.append_assoc,
        cmpHedges_append_prefix, cmpHedges_ne_head _ _ _ hne] using hle
  indep_of_ne_act := fun {h k x} hne => by
    have hne_hk : h ≠ k := fun heq => hne (by rw [heq])
    rw [independent_iff]
    constructor
    · intro hm
      rw [mem_generatedFrom_iff] at hm
      rcases hm with ⟨hs, heq⟩
      rw [applyHedges_actHedge] at heq
      have hl := congrArg FreeLinTerm.hedges heq
      simp only [actHedge, List.append_assoc, List.append_cancel_left_eq] at hl
      cases hs with
      | nil =>
        simp only [List.append_nil, List.cons.injEq, and_true] at hl
        exact hne_hk hl.symm
      | cons _ _ => have hlen := congrArg List.length hl; simp at hlen
    · intro hm
      rw [mem_generatedFrom_iff] at hm
      rcases hm with ⟨hs, heq⟩
      rw [applyHedges_actHedge] at heq
      have hl := congrArg FreeLinTerm.hedges heq
      simp only [actHedge, List.append_assoc, List.append_cancel_left_eq] at hl
      cases hs with
      | nil =>
        simp only [List.append_nil, List.cons.injEq, and_true] at hl
        exact hne_hk hl
      | cons _ _ => have hlen := congrArg List.length hl; simp at hlen
  le_act_of_not_mem := cmp_le_not_mem_right
  act_le_of_not_mem := cmp_le_not_mem_left
  cNeg := ⟨false, []⟩
  cPos := ⟨true, []⟩
  gen_eq := rfl
  cNeg_lt_cPos := rfl
  c_indep := by
    rw [independent_iff]
    exact ⟨fun hm => by
        rcases (mem_generatedFrom_iff).mp hm with ⟨hs, heq⟩
        simp [applyHedges_actHedge] at heq,
      fun hm => by
        rcases (mem_generatedFrom_iff).mp hm with ⟨hs, heq⟩
        simp [applyHedges_actHedge] at heq⟩
  hedge_split := fun h => by
    cases h with
    | inl _ => left; rfl
    | inr _ => right; rfl
  converse_pos_neg := fun {h k} hp kn => by
    rw [isConverse_iff]
    intro x
    cases h with
    | inr _ => rw [cmp_lt_iff] at hp; simp [cmp, actHedge, cmpHedges, cmpOpt] at hp
    | inl _ =>
      cases k with
      | inl _ => rw [cmp_lt_iff] at kn; simp [cmp, actHedge, cmpHedges, cmpOpt] at kn
      | inr _ =>
        rw [cmp_le_iff, cmp_le_iff, cmp_actHedge_left, cmp_actHedge_right]
        cases dirAfter x.pos x.hedges <;> simp [cmpOpt]
  pos_linear := fun {h k} hp kp => by
    cases h with
    | inr _ => rw [cmp_lt_iff] at hp; simp [cmp, actHedge, cmpHedges, cmpOpt] at hp
    | inl a =>
      cases k with
      | inr _ => rw [cmp_lt_iff] at kp; simp [cmp, actHedge, cmpHedges, cmpOpt] at kp
      | inl b =>
        rcases le_total b a with hba | hab
        · exact Or.inl (modifiesStronger_inl hba)
        · exact Or.inr (modifiesStronger_inl hab)
  neg_linear := fun {h k} hn kn => by
    cases h with
    | inl _ => rw [cmp_lt_iff] at hn; simp [cmp, actHedge, cmpHedges, cmpOpt] at hn
    | inr a =>
      cases k with
      | inl _ => rw [cmp_lt_iff] at kn; simp [cmp, actHedge, cmpHedges, cmpOpt] at kn
      | inr b =>
        rcases le_total b a with hba | hab
        · exact Or.inl (modifiesStronger_inr hba)
        · exact Or.inr (modifiesStronger_inr hab)
  free := fun h x heq => by
    have hlen := congrArg (fun t : FreeLinTerm HPos HNeg => t.hedges.length) heq
    simp [actHedge] at hlen
  act_inj_hedge := fun {h k x} heq => by
    have hl := congrArg FreeLinTerm.hedges heq
    simp only [actHedge, List.append_cancel_left_eq, List.cons.injEq, and_true] at hl
    exact hl
  cNeg_pos_hedge := fun {h} hp => by
    cases h with
    | inl _ => rfl
    | inr _ => rw [cmp_lt_iff] at hp; simp [cmp, actHedge, cmpHedges, cmpOpt] at hp
  cNeg_neg_hedge := fun {h} hn => by
    cases h with
    | inl _ => rw [cmp_lt_iff] at hn; simp [cmp, actHedge, cmpHedges, cmpOpt] at hn
    | inr _ => rfl

/-- Concrete `LinguisticTruthDomain` instance on `TruthDomain (FreeLinTerm HPos HNeg)`. -/
noncomputable instance instLinguisticTruthDomain :
    LinguisticTruthDomain (TruthDomain (FreeLinTerm HPos HNeg)) :=
  (freeLinSymHedgeAlgebra (HPos := HPos) (HNeg := HNeg)).toLinguisticTruthDomain

/-- Evaluates linguistic negation on a `FreeLinTerm` by flipping its primary generator sign. -/
theorem lneg_val (b : Bool) (hs : List (HPos ⊕ HNeg)) :
    LinguisticTruthDomain.lneg (TruthDomain.val (⟨b, hs⟩ : FreeLinTerm HPos HNeg)) =
      TruthDomain.val ⟨!b, hs⟩ := by
  change TruthDomain.val ((freeLinSymHedgeAlgebra (HPos := HPos) (HNeg := HNeg)).contra ⟨b, hs⟩) = _
  cases b
  · have h := (freeLinSymHedgeAlgebra (HPos := HPos) (HNeg := HNeg)).contra_applyHedges_cNeg hs
    simpa [freeLinSymHedgeAlgebra, applyHedges_actHedge] using congrArg TruthDomain.val h
  · have h := (freeLinSymHedgeAlgebra (HPos := HPos) (HNeg := HNeg)).contra_applyHedges_cPos hs
    simpa [freeLinSymHedgeAlgebra, applyHedges_actHedge] using congrArg TruthDomain.val h

theorem val_le_val_iff (x y : FreeLinTerm HPos HNeg) :
    (TruthDomain.val x : TruthDomain (FreeLinTerm HPos HNeg)) ≤ TruthDomain.val y ↔ x ≤ y :=
  Iff.rfl

theorem val_lt_val_iff (x y : FreeLinTerm HPos HNeg) :
    (TruthDomain.val x : TruthDomain (FreeLinTerm HPos HNeg)) < TruthDomain.val y ↔ x < y := by
  simp only [lt_iff_le_not_ge, val_le_val_iff]

theorem val_lt_neutral_of_false (hs : List (HPos ⊕ HNeg)) :
    (TruthDomain.val ⟨false, hs⟩ : TruthDomain (FreeLinTerm HPos HNeg)) <
      LinguisticTruthDomain.neutral := by
  refine lt_of_le_of_ne ?_ (by intro h; cases h)
  change (⟨false, hs⟩ : FreeLinTerm HPos HNeg) ∈
    GeneratedFrom (freeLinSymHedgeAlgebra (HPos := HPos) (HNeg := HNeg)).act
      (freeLinSymHedgeAlgebra (HPos := HPos) (HNeg := HNeg)).cNeg
  rw [mem_generatedFrom_iff]
  exact ⟨hs, by simp [freeLinSymHedgeAlgebra, applyHedges_actHedge]⟩

theorem neutral_lt_val_of_true (hs : List (HPos ⊕ HNeg)) :
    LinguisticTruthDomain.neutral <
      (TruthDomain.val ⟨true, hs⟩ : TruthDomain (FreeLinTerm HPos HNeg)) := by
  refine lt_of_le_of_ne ?_ (by intro h; cases h)
  change (⟨true, hs⟩ : FreeLinTerm HPos HNeg) ∈
    GeneratedFrom (freeLinSymHedgeAlgebra (HPos := HPos) (HNeg := HNeg)).act
      (freeLinSymHedgeAlgebra (HPos := HPos) (HNeg := HNeg)).cPos
  rw [mem_generatedFrom_iff]
  exact ⟨hs, by simp [freeLinSymHedgeAlgebra, applyHedges_actHedge]⟩

end Order

end FreeLinTerm

/-! ### Concrete Four-Hedge Algebra for Example `eg:RT` (`main.tex:550-615`) -/

/-- Positive hedges `H⁺ = {M < V}` (`More < Very`) from Example `eg:RT` (`main.tex:554`). -/
inductive ExampleHPos : Type
  /-- Hedge `More` (`M`). -/
  | M : ExampleHPos
  /-- Hedge `Very` (`V`). -/
  | V : ExampleHPos
  deriving DecidableEq

/-- Negative hedges `H⁻ = {P < L}` (`Possible < Less`) from Example `eg:RT` (`main.tex:69, 554`). -/
inductive ExampleHNeg : Type
  /-- Hedge `Possible` (`P`). -/
  | P : ExampleHNeg
  /-- Hedge `Less` (`L`). -/
  | L : ExampleHNeg
  deriving DecidableEq

instance : LinearOrder ExampleHPos where
  le a b := match a, b with | .V, .M => False | _, _ => True
  le_refl a := by cases a <;> trivial
  le_trans a b c hab hbc := by cases a <;> cases b <;> cases c <;> simp at hab hbc ⊢
  le_antisymm a b hab hba := by cases a <;> cases b <;> simp at hab hba ⊢
  le_total a b := by cases a <;> cases b <;> simp
  toDecidableLE a b := match a, b with
    | .V, .M => isFalse id
    | .M, _ => isTrue trivial
    | .V, .V => isTrue trivial

instance : LinearOrder ExampleHNeg where
  le a b := match a, b with | .L, .P => False | _, _ => True
  le_refl a := by cases a <;> trivial
  le_trans a b c hab hbc := by cases a <;> cases b <;> cases c <;> simp at hab hbc ⊢
  le_antisymm a b hab hba := by cases a <;> cases b <;> simp at hab hba ⊢
  le_total a b := by cases a <;> cases b <;> simp
  toDecidableLE a b := match a, b with
    | .L, .P => isFalse id
    | .P, _ => isTrue trivial
    | .L, .L => isTrue trivial

/-- Concrete infinite linguistic truth domain for Example `eg:RT` (`main.tex:550-615`). -/
abbrev ExampleTruthDomain : Type := TruthDomain (FreeLinTerm ExampleHPos ExampleHNeg)

namespace ExampleTruthDomain

/-- Linguistic truth value `False`. -/
def vFalse : ExampleTruthDomain := .val ⟨false, []⟩

/-- Linguistic truth value `True`. -/
def vTrue : ExampleTruthDomain := .val ⟨true, []⟩

/-- Linguistic truth value `MFalse` (`MoreFalse`). -/
def vMFalse : ExampleTruthDomain := .val ⟨false, [.inl .M]⟩

/-- Linguistic truth value `MTrue` (`MoreTrue`). -/
def vMTrue : ExampleTruthDomain := .val ⟨true, [.inl .M]⟩

/-- Linguistic truth value `VTrue` (`VeryTrue`). -/
def vVTrue : ExampleTruthDomain := .val ⟨true, [.inl .V]⟩

/-- Linguistic truth value `LTrue` (`LessTrue`). -/
def vLTrue : ExampleTruthDomain := .val ⟨true, [.inr .L]⟩

/-- Linguistic truth value `PTrue` (`PossibleTrue`). -/
def vPTrue : ExampleTruthDomain := .val ⟨true, [.inr .P]⟩

/-- Linguistic truth value `VMTrue` (`VeryMoreTrue`). -/
def vVMTrue : ExampleTruthDomain := .val ⟨true, [.inl .M, .inl .V]⟩

/-- Linguistic truth value `VVTrue` (`VeryVeryTrue`). -/
def vVVTrue : ExampleTruthDomain := .val ⟨true, [.inl .V, .inl .V]⟩

theorem ordering_chain :
    vMFalse < LinguisticTruthDomain.neutral ∧
    LinguisticTruthDomain.neutral < vLTrue ∧
    vLTrue < vPTrue ∧
    vPTrue < vTrue ∧
    vTrue < vMTrue ∧
    vMTrue < vVTrue ∧
    vMTrue < vVMTrue ∧
    vMTrue < vVVTrue := by
  refine ⟨FreeLinTerm.val_lt_neutral_of_false _, FreeLinTerm.neutral_lt_val_of_true _,
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [vLTrue, vPTrue, vTrue, vMTrue, vVTrue, vVMTrue, vVVTrue, FreeLinTerm.val_lt_val_iff]
    decide

theorem lneg_vMFalse : LinguisticTruthDomain.lneg vMFalse = vMTrue := by
  unfold vMFalse vMTrue
  exact FreeLinTerm.lneg_val false [Sum.inl ExampleHPos.M]

theorem lneg_vFalse : LinguisticTruthDomain.lneg vFalse = vTrue := by
  unfold vFalse vTrue
  exact FreeLinTerm.lneg_val false []

end ExampleTruthDomain

end Papers.arxiv_1403_6237
