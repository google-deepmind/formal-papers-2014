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

public import Papers.arxiv_1403_6237.SyntaxSemantics

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Cases

/-!
# First-Order Unification, Most General Unifiers, and Clause Variants

This module develops first-order term/atom/literal-set unification (Martelli–Montanari elimination
yielding idempotent most general unifiers with tight variable support) and variable-disjoint clause
variants for Section 4 (`defi:variant`, `defi:factor`, `defi:luathopgiai`, `lemma:Lifting`,
`main.tex:452-519`) of Nguyen, Vu, Doan, and Tran, *Resolution in Linguistic First Order Logic
based on Linear Symmetrical Hedge Algebra* (`arXiv:1403.6237`).

## Main definitions

- `UnifiesTermEqs`, `IsUnifierAtom`, `IsMGUAtom`, `IsUnifierLiteralFinset`, `IsMGULiteralFinset`:
  unifiers and most general unifiers of term equation lists, atoms, and literal finsets.
- `unifyAtoms`, `unifyLiteralFinset`: noncomputable idempotent MGU constructors.
- `Clause.IsVariant`: bijective variable-renaming equivalence of clauses (`defi:variant`).

## Main results

- `unifyAtoms_sound`, `unifyAtoms_complete`, `unifyAtoms_isMGU`: existence and idempotent
  universality of MGUs for unifiable atoms.
- `unifyLiteralFinset_sound`, `unifyLiteralFinset_complete`, `unifyLiteralFinset_isMGU`,
  `unifyLiteralFinset_vars_subset`: existence, idempotent universality, and variable-support
  preservation of MGUs for nonempty unifiable literal finsets.
- `exists_disjoint_variant`: standardizing two clauses apart over an infinite variable type.
-/

public section

namespace Papers.arxiv_1403_6237

open FirstOrder

universe u v w w' w'' t

/-! ### Term Size, Substitution Helpers, and Occurs-Check -/

section TermHelpers

variable {L : Language.{u, v}} {V : Type w} {W : Type w'} {U : Type w''}

/-- Composition of substitutions `θ ∘ σ`: applies `σ` then `θ`. -/
def compSubst (θ : W → L.Term U) (σ : V → L.Term W) : V → L.Term U :=
  fun v => (σ v).subst θ

theorem compSubst_apply (θ : W → L.Term U) (σ : V → L.Term W) (v : V) :
    compSubst θ σ v = (σ v).subst θ := by
  unfold compSubst; rfl

theorem term_subst_var (t : L.Term V) : t.subst Language.Term.var = t := by
  induction t with
  | var _ => rfl
  | func f ts ih => simp only [Language.Term.subst, ih]

theorem term_subst_subst (t : L.Term V) (σ : V → L.Term W) (θ : W → L.Term U) :
    (t.subst σ).subst θ = t.subst (fun v => (σ v).subst θ) := by
  induction t with
  | var _ => rfl
  | func f ts ih => simp only [Language.Term.subst, ih]

theorem term_relabel_eq_subst (g : V → W) (t : L.Term V) :
    t.relabel g = t.subst (fun v => Language.Term.var (g v)) := by
  induction t with
  | var _ => rfl
  | func f ts ih => simp only [Language.Term.relabel, Language.Term.subst, ih]

theorem term_subst_congr [DecidableEq V] {σ₁ σ₂ : V → L.Term W} {t : L.Term V}
    (h : ∀ x ∈ t.varFinset, σ₁ x = σ₂ x) : t.subst σ₁ = t.subst σ₂ := by
  induction t with
  | var v => exact h v (by simp)
  | func f ts ih =>
    simp only [Language.Term.subst]
    congr 1
    funext j
    exact ih j (fun x hx => h x (by
      simp only [Language.Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨j, hx⟩))

theorem mem_varFinset_subst_iff [DecidableEq V] [DecidableEq W]
    {t : L.Term V} {σ : V → L.Term W} {y : W} :
    y ∈ (t.subst σ).varFinset ↔ ∃ x ∈ t.varFinset, y ∈ (σ x).varFinset := by
  induction t with
  | var v =>
    simp only [Language.Term.subst, Language.Term.varFinset, Finset.mem_singleton,
      exists_eq_left]
  | func f ts ih =>
    simp only [Language.Term.subst, Language.Term.varFinset, Finset.mem_biUnion, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨i, hi⟩
      rcases (ih i).mp hi with ⟨x, hx, hy⟩
      exact ⟨x, ⟨i, hx⟩, hy⟩
    · rintro ⟨x, ⟨i, hx⟩, hy⟩
      exact ⟨i, (ih i).mpr ⟨x, hx, hy⟩⟩

theorem varFinset_relabel [DecidableEq V] [DecidableEq W] (g : V → W) (t : L.Term V) :
    (t.relabel g).varFinset = t.varFinset.image g := by
  ext y
  rw [term_relabel_eq_subst, mem_varFinset_subst_iff, Finset.mem_image]
  simp only [Language.Term.varFinset, Finset.mem_singleton, eq_comm]

/-- Syntactic size of a first-order term (`≥ 1`). -/
def termSize : L.Term V → ℕ
  | .var _ => 1
  | @Language.Term.func _ _ _ _ ts => 1 + ∑ i, termSize (ts i)

theorem termSize_var (v : V) : termSize (Language.Term.var (L := L) v) = 1 := by
  unfold termSize; rfl

theorem termSize_func {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term V) :
    termSize (Language.Term.func f ts) = 1 + ∑ i, termSize (ts i) := by
  conv_lhs => unfold termSize

theorem termSize_pos (t : L.Term V) : 0 < termSize t := by
  cases t with
  | var _ => unfold termSize; exact Nat.zero_lt_one
  | func _ _ => unfold termSize; omega

private theorem termSize_le_subst_of_mem_varFinset [DecidableEq V] {t : L.Term V} {x : V}
    (hx : x ∈ t.varFinset) (σ : V → L.Term W) :
    termSize (σ x) ≤ termSize (t.subst σ) := by
  induction t with
  | var v =>
    simp only [Language.Term.varFinset, Finset.mem_singleton] at hx
    subst hx
    exact le_refl _
  | @func n f ts ih =>
    simp only [Language.Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨i, hi⟩
    have h1 := ih i hi
    have h2 : termSize ((ts i).subst σ) ≤ ∑ j : Fin n, termSize ((ts j).subst σ) :=
      Finset.single_le_sum (f := fun j => termSize ((ts j).subst σ))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    simp only [Language.Term.subst, termSize]
    omega

/-- Occurs-check size strict inequality: if `x` occurs properly in `t`, then `σ x` is strictly
smaller than `t.subst σ`. -/
theorem termSize_lt_subst_of_mem_varFinset [DecidableEq V] {t : L.Term V} {x : V}
    (hx : x ∈ t.varFinset) (hne : t ≠ Language.Term.var x) (σ : V → L.Term W) :
    termSize (σ x) < termSize (t.subst σ) := by
  cases t with
  | var v =>
    simp only [Language.Term.varFinset, Finset.mem_singleton] at hx
    subst hx
    exact absurd rfl hne
  | @func n f ts =>
    simp only [Language.Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨i, hi⟩
    have h1 := termSize_le_subst_of_mem_varFinset hi σ
    have h2 : termSize ((ts i).subst σ) ≤ ∑ j : Fin n, termSize ((ts j).subst σ) :=
      Finset.single_le_sum (f := fun j => termSize ((ts j).subst σ))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    simp only [Language.Term.subst, termSize]
    omega

/-- Single-variable replacement substitution `[x ↦ t]`. -/
private def singleSubst [DecidableEq V] (x : V) (t : L.Term V) : V → L.Term V :=
  fun v => if v = x then t else Language.Term.var v

private theorem term_subst_singleSubst_of_not_mem [DecidableEq V] {x : V} {t s : L.Term V}
    (hx : x ∉ s.varFinset) : s.subst (singleSubst x t) = s := by
  conv_rhs => rw [← term_subst_var s]
  refine term_subst_congr fun v hv => ?_
  have hne : v ≠ x := fun h => hx (h ▸ hv)
  simp only [singleSubst, hne, ↓reduceIte]

private theorem singleSubst_subst_eq_of_eq [DecidableEq V] {x : V} {t : L.Term V}
    {σ : V → L.Term W} (heq : σ x = t.subst σ) (v : V) :
    (singleSubst x t v).subst σ = σ v := by
  unfold singleSubst
  split_ifs with hv
  · subst hv; exact heq.symm
  · rfl

private theorem varFinset_subst_singleSubst_subset [DecidableEq V] {x : V} {t s : L.Term V}
    (hx : x ∉ t.varFinset) :
    (s.subst (singleSubst x t)).varFinset ⊆ (s.varFinset ∪ t.varFinset).erase x := by
  intro y hy
  rw [mem_varFinset_subst_iff] at hy
  rcases hy with ⟨v, hv, hy⟩
  unfold singleSubst at hy
  split_ifs at hy with hvx
  · rw [Finset.mem_erase]
    exact ⟨fun h => hx (h ▸ hy), Finset.mem_union_right _ hy⟩
  · simp only [Language.Term.varFinset, Finset.mem_singleton] at hy
    subst hy
    rw [Finset.mem_erase]
    exact ⟨hvx, Finset.mem_union_left _ hv⟩

end TermHelpers

/-! ### Martelli–Montanari Unification on Term Equation Lists -/

section TermEqsUnification

variable {L : Language.{u, v}} {V : Type w} {W : Type w'}

/-- Substitution `σ` unifies a list of term equations `eqs`. -/
def UnifiesTermEqs (σ : V → L.Term W) (eqs : List (L.Term V × L.Term V)) : Prop :=
  ∀ p ∈ eqs, p.1.subst σ = p.2.subst σ

private def eqsSize : List (L.Term V × L.Term V) → ℕ
  | [] => 0
  | (t₁, t₂) :: rest => termSize t₁ + termSize t₂ + eqsSize rest

private def eqsVars [DecidableEq V] : List (L.Term V × L.Term V) → Finset V
  | [] => ∅
  | (t₁, t₂) :: rest => t₁.varFinset ∪ t₂.varFinset ∪ eqsVars rest

private def substEqs (ρ : V → L.Term V) (eqs : List (L.Term V × L.Term V)) :
    List (L.Term V × L.Term V) :=
  eqs.map fun p => (p.1.subst ρ, p.2.subst ρ)

private theorem eqsSize_append (eqs₁ eqs₂ : List (L.Term V × L.Term V)) :
    eqsSize (eqs₁ ++ eqs₂) = eqsSize eqs₁ + eqsSize eqs₂ := by
  induction eqs₁ with
  | nil => simp only [List.nil_append, eqsSize, Nat.zero_add]
  | cons p rest ih =>
    rcases p with ⟨t₁, t₂⟩
    simp only [List.cons_append, eqsSize, ih]
    omega

private theorem eqsSize_ofFn {n : ℕ} (ts us : Fin n → L.Term V) :
    eqsSize (List.ofFn fun i : Fin n => (ts i, us i)) =
      (∑ i : Fin n, termSize (ts i)) + ∑ i : Fin n, termSize (us i) := by
  induction n with
  | zero => simp [eqsSize]
  | succ k ih =>
    rw [List.ofFn_succ, eqsSize, ih, Fin.sum_univ_succ, Fin.sum_univ_succ]
    omega

private theorem eqsVars_append [DecidableEq V] (eqs₁ eqs₂ : List (L.Term V × L.Term V)) :
    eqsVars (eqs₁ ++ eqs₂) = eqsVars eqs₁ ∪ eqsVars eqs₂ := by
  induction eqs₁ with
  | nil => simp [eqsVars]
  | cons p rest ih =>
    rcases p with ⟨t₁, t₂⟩
    simp only [List.cons_append, eqsVars, ih, Finset.union_assoc]

private theorem eqsVars_ofFn [DecidableEq V] {n : ℕ} (ts us : Fin n → L.Term V) :
    eqsVars (List.ofFn fun i : Fin n => (ts i, us i)) =
      (Finset.univ.biUnion fun i => (ts i).varFinset) ∪
        Finset.univ.biUnion fun i => (us i).varFinset := by
  induction n with
  | zero => simp [eqsVars]
  | succ k ih =>
    rw [List.ofFn_succ, eqsVars, ih]
    ext v
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_succ]
    tauto

private theorem eqsVars_substEqs_singleSubst [DecidableEq V] {x : V} {t : L.Term V}
    (hx : x ∉ t.varFinset) (rest : List (L.Term V × L.Term V)) :
    eqsVars (substEqs (singleSubst x t) rest) ⊆ (eqsVars rest ∪ t.varFinset).erase x := by
  induction rest with
  | nil => simp [substEqs, eqsVars]
  | cons p rest' ih =>
    rcases p with ⟨s₁, s₂⟩
    simp only [substEqs, List.map_cons, eqsVars] at ih ⊢
    intro y hy
    simp only [Finset.mem_union] at hy
    rcases hy with (h1 | h2) | h3
    · have h := varFinset_subst_singleSubst_subset hx h1
      rw [Finset.mem_erase] at h ⊢
      refine ⟨h.1, ?_⟩
      simp only [Finset.mem_union] at h ⊢
      tauto
    · have h := varFinset_subst_singleSubst_subset hx h2
      rw [Finset.mem_erase] at h ⊢
      refine ⟨h.1, ?_⟩
      simp only [Finset.mem_union] at h ⊢
      tauto
    · have h := ih h3
      rw [Finset.mem_erase] at h ⊢
      refine ⟨h.1, ?_⟩
      simp only [Finset.mem_union] at h ⊢
      tauto

private theorem card_eqsVars_elim_left [DecidableEq V] {x : V} {t : L.Term V}
    (hx : x ∉ t.varFinset) (rest : List (L.Term V × L.Term V)) :
    (eqsVars (substEqs (singleSubst x t) rest)).card <
      (eqsVars ((Language.Term.var x, t) :: rest)).card := by
  have hsub : eqsVars (substEqs (singleSubst x t) rest) ⊆
      (eqsVars ((Language.Term.var x, t) :: rest)).erase x := by
    refine Finset.Subset.trans (eqsVars_substEqs_singleSubst hx rest) ?_
    intro y hy
    rw [Finset.mem_erase] at hy ⊢
    refine ⟨hy.1, ?_⟩
    simp only [eqsVars, Language.Term.varFinset, Finset.mem_union] at hy ⊢
    tauto
  have hx_mem : x ∈ eqsVars ((Language.Term.var x, t) :: rest) := by
    simp [eqsVars, Language.Term.varFinset]
  exact lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem hx_mem)

private theorem card_eqsVars_elim_right [DecidableEq V] {x : V} {t : L.Term V}
    (hx : x ∉ t.varFinset) (rest : List (L.Term V × L.Term V)) :
    (eqsVars (substEqs (singleSubst x t) rest)).card <
      (eqsVars ((t, Language.Term.var x) :: rest)).card := by
  have hsub : eqsVars (substEqs (singleSubst x t) rest) ⊆
      (eqsVars ((t, Language.Term.var x) :: rest)).erase x := by
    refine Finset.Subset.trans (eqsVars_substEqs_singleSubst hx rest) ?_
    intro y hy
    rw [Finset.mem_erase] at hy ⊢
    refine ⟨hy.1, ?_⟩
    simp only [eqsVars, Language.Term.varFinset, Finset.mem_union] at hy ⊢
    tauto
  have hx_mem : x ∈ eqsVars ((t, Language.Term.var x) :: rest) := by
    simp [eqsVars, Language.Term.varFinset]
  exact lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem hx_mem)

private theorem card_eqsVars_tail_le [DecidableEq V] (p : L.Term V × L.Term V)
    (rest : List (L.Term V × L.Term V)) :
    (eqsVars rest).card ≤ (eqsVars (p :: rest)).card := by
  rcases p with ⟨t₁, t₂⟩
  exact Finset.card_le_card (fun x hx => by simp [eqsVars, hx])

private theorem eqsSize_tail_lt (t₁ t₂ : L.Term V) (rest : List (L.Term V × L.Term V)) :
    eqsSize rest < eqsSize ((t₁, t₂) :: rest) := by
  have h1 := termSize_pos t₁
  have h2 := termSize_pos t₂
  simp only [eqsSize]
  omega

private theorem eqsVars_func_decomp [DecidableEq V] {n : ℕ} (f g : L.Functions n)
    (ts us : Fin n → L.Term V) (rest : List (L.Term V × L.Term V)) :
    eqsVars ((List.ofFn fun i : Fin n => (ts i, us i)) ++ rest) =
      eqsVars ((Language.Term.func f ts, Language.Term.func g us) :: rest) := by
  rw [eqsVars_append, eqsVars_ofFn]
  simp only [eqsVars, Language.Term.varFinset]

private theorem eqsSize_func_decomp {n : ℕ} (f g : L.Functions n)
    (ts us : Fin n → L.Term V) (rest : List (L.Term V × L.Term V)) :
    eqsSize ((List.ofFn fun i : Fin n => (ts i, us i)) ++ rest) <
      eqsSize ((Language.Term.func f ts, Language.Term.func g us) :: rest) := by
  rw [eqsSize_append, eqsSize_ofFn]
  simp only [eqsSize, termSize]
  omega

/-- Martelli–Montanari unification on lists of term equations (noncomputable, requires no
decidable equality on `L.Functions`). -/
private noncomputable def unifyEqsAux [DecidableEq V] :
    List (L.Term V × L.Term V) → Option (V → L.Term V)
  | [] => some Language.Term.var
  | (Language.Term.var x, Language.Term.var y) :: rest =>
    if x = y then
      unifyEqsAux rest
    else
      let ρ := singleSubst x (Language.Term.var y)
      (unifyEqsAux (substEqs ρ rest)).map fun θ' => compSubst θ' ρ
  | (Language.Term.var x, Language.Term.func f ts) :: rest =>
    if x ∈ (Language.Term.func f ts).varFinset then
      none
    else
      let ρ := singleSubst x (Language.Term.func f ts)
      (unifyEqsAux (substEqs ρ rest)).map fun θ' => compSubst θ' ρ
  | (Language.Term.func f ts, Language.Term.var x) :: rest =>
    if x ∈ (Language.Term.func f ts).varFinset then
      none
    else
      let ρ := singleSubst x (Language.Term.func f ts)
      (unifyEqsAux (substEqs ρ rest)).map fun θ' => compSubst θ' ρ
  | (@Language.Term.func _ _ n f ts, @Language.Term.func _ _ m g us) :: rest =>
    if hnm : n = m then
      have : Decidable (hnm ▸ f = g) := Classical.propDecidable _
      if hnm ▸ f = g then
        unifyEqsAux ((List.ofFn fun i : Fin n => (ts i, us (Fin.cast hnm i))) ++ rest)
      else
        none
    else
      none
termination_by eqs => ((eqsVars eqs).card, eqsSize eqs)
decreasing_by
  · rcases lt_or_eq_of_le
      (card_eqsVars_tail_le (Language.Term.var x, Language.Term.var y) rest) with h | h
    · exact Prod.Lex.left _ _ h
    · rw [h]; exact Prod.Lex.right _ (eqsSize_tail_lt _ _ _)
  · exact Prod.Lex.left _ _
      (card_eqsVars_elim_left
        (by simp only [Language.Term.varFinset, Finset.mem_singleton]; exact ‹x ≠ y›) rest)
  · exact Prod.Lex.left _ _ (card_eqsVars_elim_left ‹_› rest)
  · exact Prod.Lex.left _ _ (card_eqsVars_elim_right ‹_› rest)
  · subst hnm
    simp only [Fin.cast_refl, id_eq]
    have hvars := congrArg Finset.card (eqsVars_func_decomp f g ts us rest)
    have hsize := eqsSize_func_decomp f g ts us rest
    rw [hvars]
    exact Prod.Lex.right _ hsize

private theorem unifyEqsAux_sound [DecidableEq V] :
    ∀ (n m : ℕ) (eqs : List (L.Term V × L.Term V)),
      (eqsVars eqs).card = n → eqsSize eqs = m →
      ∀ {θ : V → L.Term V}, unifyEqsAux eqs = some θ → UnifiesTermEqs θ eqs := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ihn =>
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ihm =>
      intro eqs hcard hsize θ hθ
      match eqs with
      | [] => intro p hp; exact absurd hp (List.not_mem_nil)
      | (Language.Term.var x, Language.Term.var y) :: rest =>
        unfold unifyEqsAux at hθ
        split_ifs at hθ with hxy
        · subst hxy
          have h1 : (eqsVars rest).card ≤ n := hcard ▸ card_eqsVars_tail_le _ _
          have h2 : eqsSize rest < m := hsize ▸ eqsSize_tail_lt _ _ _
          have hrest : UnifiesTermEqs θ rest := by
            rcases lt_or_eq_of_le h1 with hlt | heq
            · exact ihn _ hlt _ rest rfl rfl hθ
            · exact ihm _ h2 rest heq rfl hθ
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hpr
          · rfl
          · exact hrest p hpr
        · simp only [Option.map_eq_some_iff] at hθ
          rcases hθ with ⟨θ', hθ', rfl⟩
          have hx : x ∉ (Language.Term.var (L := L) y).varFinset := by
            simp [Language.Term.varFinset, hxy]
          have hlt : (eqsVars (substEqs (singleSubst x (Language.Term.var y)) rest)).card < n :=
            hcard ▸ card_eqsVars_elim_left hx rest
          have hrest := ihn _ hlt _ _ rfl rfl hθ'
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hpr
          · simp only [Language.Term.subst, compSubst_apply, singleSubst, ↓reduceIte,
              Ne.symm hxy]
          · have hp' := hrest (p.1.subst (singleSubst x (Language.Term.var y)),
                p.2.subst (singleSubst x (Language.Term.var y)))
              (List.mem_map.mpr ⟨p, hpr, rfl⟩)
            rw [term_subst_subst, term_subst_subst] at hp'
            exact hp'
      | (Language.Term.var x, Language.Term.func f ts) :: rest =>
        unfold unifyEqsAux at hθ
        split_ifs at hθ with hx
        simp only [Option.map_eq_some_iff] at hθ
        rcases hθ with ⟨θ', hθ', rfl⟩
        have hlt : (eqsVars (substEqs (singleSubst x (Language.Term.func f ts)) rest)).card < n :=
          hcard ▸ card_eqsVars_elim_left hx rest
        have hrest := ihn _ hlt _ _ rfl rfl hθ'
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hpr
        · have hfix := term_subst_singleSubst_of_not_mem (t := Language.Term.func f ts) hx
          calc
            (Language.Term.var x).subst (compSubst θ' (singleSubst x (Language.Term.func f ts)))
                = (Language.Term.func f ts).subst θ' := by
                  simp [Language.Term.subst, compSubst_apply, singleSubst]
            _ = ((Language.Term.func f ts).subst
                  (singleSubst x (Language.Term.func f ts))).subst θ' := by
                  rw [hfix]
            _ = (Language.Term.func f ts).subst
                  (compSubst θ' (singleSubst x (Language.Term.func f ts))) := by
                  rw [term_subst_subst]; rfl
        · have hp' := hrest (p.1.subst (singleSubst x (Language.Term.func f ts)),
              p.2.subst (singleSubst x (Language.Term.func f ts)))
            (List.mem_map.mpr ⟨p, hpr, rfl⟩)
          rw [term_subst_subst, term_subst_subst] at hp'
          exact hp'
      | (Language.Term.func f ts, Language.Term.var x) :: rest =>
        unfold unifyEqsAux at hθ
        split_ifs at hθ with hx
        simp only [Option.map_eq_some_iff] at hθ
        rcases hθ with ⟨θ', hθ', rfl⟩
        have hlt : (eqsVars (substEqs (singleSubst x (Language.Term.func f ts)) rest)).card < n :=
          hcard ▸ card_eqsVars_elim_right hx rest
        have hrest := ihn _ hlt _ _ rfl rfl hθ'
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hpr
        · have hfix := term_subst_singleSubst_of_not_mem (t := Language.Term.func f ts) hx
          symm
          calc
            (Language.Term.var x).subst (compSubst θ' (singleSubst x (Language.Term.func f ts)))
                = (Language.Term.func f ts).subst θ' := by
                  simp [Language.Term.subst, compSubst_apply, singleSubst]
            _ = ((Language.Term.func f ts).subst
                  (singleSubst x (Language.Term.func f ts))).subst θ' := by
                  rw [hfix]
            _ = (Language.Term.func f ts).subst
                  (compSubst θ' (singleSubst x (Language.Term.func f ts))) := by
                  rw [term_subst_subst]; rfl
        · have hp' := hrest (p.1.subst (singleSubst x (Language.Term.func f ts)),
              p.2.subst (singleSubst x (Language.Term.func f ts)))
            (List.mem_map.mpr ⟨p, hpr, rfl⟩)
          rw [term_subst_subst, term_subst_subst] at hp'
          exact hp'
      | (@Language.Term.func _ _ k f ts, @Language.Term.func _ _ l g us) :: rest =>
        unfold unifyEqsAux at hθ
        split_ifs at hθ with hkl hfg
        subst hkl
        simp only [Fin.cast_refl, id_eq] at hfg hθ
        subst hfg
        have hvars := eqsVars_func_decomp f f ts us rest
        have hsize' := eqsSize_func_decomp f f ts us rest
        have hrest := ihm _ (hsize ▸ hsize') _ (by rw [hvars, hcard]) rfl hθ
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hpr
        · simp only [Language.Term.subst]
          congr 1
          funext i
          exact hrest (ts i, us i) (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
        · exact hrest p (List.mem_append_right _ hpr)

private theorem unifyEqsAux_complete [DecidableEq V] :
    ∀ (n m : ℕ) (eqs : List (L.Term V × L.Term V)),
      (eqsVars eqs).card = n → eqsSize eqs = m →
      ∀ (σ : V → L.Term W), UnifiesTermEqs σ eqs →
        ∃ θ : V → L.Term V, unifyEqsAux eqs = some θ ∧ ∀ v : V, (θ v).subst σ = σ v := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ihn =>
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ihm =>
      intro eqs hcard hsize σ hσ
      match eqs with
      | [] => exact ⟨Language.Term.var, by unfold unifyEqsAux; rfl, fun _ => rfl⟩
      | (Language.Term.var x, Language.Term.var y) :: rest =>
        have hhead : σ x = σ y := hσ (Language.Term.var x, Language.Term.var y) (List.mem_cons_self)
        have hrest : UnifiesTermEqs σ rest := fun p hp => hσ p (List.mem_cons_of_mem _ hp)
        by_cases hxy : x = y
        · subst hxy
          have h1 : (eqsVars rest).card ≤ n := hcard ▸ card_eqsVars_tail_le _ _
          have h2 : eqsSize rest < m := hsize ▸ eqsSize_tail_lt _ _ _
          obtain ⟨θ, hθ, hσθ⟩ : ∃ θ, unifyEqsAux rest = some θ ∧ ∀ v, (θ v).subst σ = σ v := by
            rcases lt_or_eq_of_le h1 with hlt | heq
            · exact ihn _ hlt _ rest rfl rfl σ hrest
            · exact ihm _ h2 rest heq rfl σ hrest
          refine ⟨θ, ?_, hσθ⟩
          unfold unifyEqsAux
          simp only [↓reduceIte, hθ]
        · have hx : x ∉ (Language.Term.var (L := L) y).varFinset := by
            simp [Language.Term.varFinset, hxy]
          let ρ := singleSubst x (Language.Term.var (L := L) y)
          have hρσ : ∀ v, (ρ v).subst σ = σ v := singleSubst_subst_eq_of_eq hhead
          have hrest' : UnifiesTermEqs σ (substEqs ρ rest) := by
            intro p hp
            rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
            simp only [term_subst_subst, hρσ]
            exact hrest q hq
          have hlt : (eqsVars (substEqs ρ rest)).card < n :=
            hcard ▸ card_eqsVars_elim_left hx rest
          obtain ⟨θ', hθ', hσθ'⟩ := ihn _ hlt _ _ rfl rfl σ hrest'
          refine ⟨compSubst θ' ρ, ?_, fun v => ?_⟩
          · unfold unifyEqsAux
            dsimp only [ρ] at hθ' ⊢
            simp only [hxy, ↓reduceIte, hθ', Option.map_some]
          · rw [compSubst_apply, term_subst_subst]
            simp only [hσθ']
            exact hρσ v
      | (Language.Term.var x, Language.Term.func f ts) :: rest =>
        have hhead : σ x = (Language.Term.func f ts).subst σ :=
          hσ (Language.Term.var x, Language.Term.func f ts) List.mem_cons_self
        have hrest : UnifiesTermEqs σ rest := fun p hp => hσ p (List.mem_cons_of_mem _ hp)
        have hx : x ∉ (Language.Term.func f ts).varFinset := by
          intro hmem
          have hlt := termSize_lt_subst_of_mem_varFinset hmem (by intro h; cases h) σ
          rw [← hhead] at hlt
          exact Nat.lt_irrefl _ hlt
        let ρ := singleSubst x (Language.Term.func f ts)
        have hρσ : ∀ v, (ρ v).subst σ = σ v := singleSubst_subst_eq_of_eq hhead
        have hrest' : UnifiesTermEqs σ (substEqs ρ rest) := by
          intro p hp
          rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
          simp only [term_subst_subst, hρσ]
          exact hrest q hq
        have hlt : (eqsVars (substEqs ρ rest)).card < n :=
          hcard ▸ card_eqsVars_elim_left hx rest
        obtain ⟨θ', hθ', hσθ'⟩ := ihn _ hlt _ _ rfl rfl σ hrest'
        refine ⟨compSubst θ' ρ, ?_, fun v => ?_⟩
        · unfold unifyEqsAux
          dsimp only [ρ] at hθ' ⊢
          simp only [hx, ↓reduceIte, hθ', Option.map_some]
        · rw [compSubst_apply, term_subst_subst]
          simp only [hσθ']
          exact hρσ v
      | (Language.Term.func f ts, Language.Term.var x) :: rest =>
        have hhead : σ x = (Language.Term.func f ts).subst σ :=
          (hσ (Language.Term.func f ts, Language.Term.var x) List.mem_cons_self).symm
        have hrest : UnifiesTermEqs σ rest := fun p hp => hσ p (List.mem_cons_of_mem _ hp)
        have hx : x ∉ (Language.Term.func f ts).varFinset := by
          intro hmem
          have hlt := termSize_lt_subst_of_mem_varFinset hmem (by intro h; cases h) σ
          rw [← hhead] at hlt
          exact Nat.lt_irrefl _ hlt
        let ρ := singleSubst x (Language.Term.func f ts)
        have hρσ : ∀ v, (ρ v).subst σ = σ v := singleSubst_subst_eq_of_eq hhead
        have hrest' : UnifiesTermEqs σ (substEqs ρ rest) := by
          intro p hp
          rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
          simp only [term_subst_subst, hρσ]
          exact hrest q hq
        have hlt : (eqsVars (substEqs ρ rest)).card < n :=
          hcard ▸ card_eqsVars_elim_right hx rest
        obtain ⟨θ', hθ', hσθ'⟩ := ihn _ hlt _ _ rfl rfl σ hrest'
        refine ⟨compSubst θ' ρ, ?_, fun v => ?_⟩
        · unfold unifyEqsAux
          dsimp only [ρ] at hθ' ⊢
          simp only [hx, ↓reduceIte, hθ', Option.map_some]
        · rw [compSubst_apply, term_subst_subst]
          simp only [hσθ']
          exact hρσ v
      | (@Language.Term.func _ _ k f ts, @Language.Term.func _ _ l g us) :: rest =>
        have hhead := hσ (Language.Term.func f ts, Language.Term.func g us) List.mem_cons_self
        simp only [Language.Term.subst, Language.Term.func.injEq] at hhead
        rcases hhead with ⟨rfl, hfg_heq, hts_heq⟩
        have hfg : f = g := eq_of_heq hfg_heq
        subst hfg
        have hts : (fun i => (ts i).subst σ) = (fun i => (us i).subst σ) := eq_of_heq hts_heq
        have hrest' : UnifiesTermEqs σ ((List.ofFn fun i : Fin k => (ts i, us i)) ++ rest) := by
          intro p hp
          rcases List.mem_append.mp hp with h1 | h2
          · rcases List.mem_ofFn.mp h1 with ⟨i, rfl⟩
            exact congrFun hts i
          · exact hσ p (List.mem_cons_of_mem _ h2)
        have hvars := eqsVars_func_decomp f f ts us rest
        have hsize' := eqsSize_func_decomp f f ts us rest
        obtain ⟨θ, hθ, hσθ⟩ := ihm _ (hsize ▸ hsize') _ (by rw [hvars, hcard]) rfl σ hrest'
        refine ⟨θ, ?_, hσθ⟩
        unfold unifyEqsAux
        simp only [↓reduceDIte, ↓reduceIte, Fin.cast_refl]
        exact hθ

private theorem unifyEqsAux_support [DecidableEq V] :
    ∀ (n m : ℕ) (eqs : List (L.Term V × L.Term V)),
      (eqsVars eqs).card = n → eqsSize eqs = m →
      ∀ {θ : V → L.Term V}, unifyEqsAux eqs = some θ →
        (∀ v ∉ eqsVars eqs, θ v = Language.Term.var v) ∧
        (∀ v, (θ v).varFinset ⊆ insert v (eqsVars eqs)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ihn =>
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ihm =>
      intro eqs hcard hsize θ hθ
      match eqs with
      | [] =>
        unfold unifyEqsAux at hθ
        cases hθ
        exact ⟨fun _ _ => rfl, fun v => by simp [Language.Term.varFinset]⟩
      | (Language.Term.var x, Language.Term.var y) :: rest =>
        unfold unifyEqsAux at hθ
        split_ifs at hθ with hxy
        · subst hxy
          have h1 : (eqsVars rest).card ≤ n := hcard ▸ card_eqsVars_tail_le _ _
          have h2 : eqsSize rest < m := hsize ▸ eqsSize_tail_lt _ _ _
          have hsup : (∀ v ∉ eqsVars rest, θ v = Language.Term.var v) ∧
              (∀ v, (θ v).varFinset ⊆ insert v (eqsVars rest)) := by
            rcases lt_or_eq_of_le h1 with hlt | heq
            · exact ihn _ hlt _ rest rfl rfl hθ
            · exact ihm _ h2 rest heq rfl hθ
          have hsub : eqsVars rest ⊆ eqsVars ((Language.Term.var x, Language.Term.var x) :: rest) :=
            by simp [eqsVars]
          exact ⟨fun v hv => hsup.1 v fun h => hv (hsub h),
            fun v => Finset.Subset.trans (hsup.2 v) (Finset.insert_subset_insert v hsub)⟩
        · simp only [Option.map_eq_some_iff] at hθ
          rcases hθ with ⟨θ', hθ', rfl⟩
          have hx : x ∉ (Language.Term.var (L := L) y).varFinset := by
            simp [Language.Term.varFinset, hxy]
          let ρ := singleSubst x (Language.Term.var (L := L) y)
          have hsub_vars : eqsVars (substEqs ρ rest) ⊆
              eqsVars ((Language.Term.var x, Language.Term.var y) :: rest) := by
            refine Finset.Subset.trans (eqsVars_substEqs_singleSubst hx rest) ?_
            intro z hz
            rw [Finset.mem_erase] at hz
            simp only [eqsVars, Language.Term.varFinset, Finset.mem_union] at hz ⊢
            tauto
          have hlt : (eqsVars (substEqs ρ rest)).card < n :=
            hcard ▸ card_eqsVars_elim_left hx rest
          have hsup := ihn _ hlt _ _ rfl rfl hθ'
          refine ⟨fun v hv => ?_, fun v z hz => ?_⟩
          · have hvx : v ≠ x := fun h => hv (by subst h; simp [eqsVars, Language.Term.varFinset])
            have hvr : v ∉ eqsVars (substEqs ρ rest) := fun h => hv (hsub_vars h)
            simp only [compSubst_apply, singleSubst, hvx, ↓reduceIte, Language.Term.subst,
              hsup.1 v hvr]
          · rw [compSubst_apply, mem_varFinset_subst_iff] at hz
            rcases hz with ⟨u, hu, hz⟩
            have hz' := hsup.2 u hz
            simp only [Finset.mem_insert] at hz' ⊢
            rcases hz' with rfl | hzr
            · unfold singleSubst at hu
              split_ifs at hu with hvx
              · right
                simp only [Language.Term.varFinset, Finset.mem_singleton] at hu
                subst hu
                simp [eqsVars, Language.Term.varFinset]
              · left
                simpa [Language.Term.varFinset] using hu
            · exact Or.inr (hsub_vars hzr)
      | (Language.Term.var x, Language.Term.func f ts) :: rest =>
        unfold unifyEqsAux at hθ
        split_ifs at hθ with hx
        simp only [Option.map_eq_some_iff] at hθ
        rcases hθ with ⟨θ', hθ', rfl⟩
        let ρ := singleSubst x (Language.Term.func f ts)
        have hsub_vars : eqsVars (substEqs ρ rest) ⊆
            eqsVars ((Language.Term.var x, Language.Term.func f ts) :: rest) := by
          refine Finset.Subset.trans (eqsVars_substEqs_singleSubst hx rest) ?_
          intro z hz
          rw [Finset.mem_erase] at hz
          simp only [eqsVars, Language.Term.varFinset, Finset.mem_union] at hz ⊢
          tauto
        have hlt : (eqsVars (substEqs ρ rest)).card < n :=
          hcard ▸ card_eqsVars_elim_left hx rest
        have hsup := ihn _ hlt _ _ rfl rfl hθ'
        refine ⟨fun v hv => ?_, fun v z hz => ?_⟩
        · have hvx : v ≠ x := fun h => hv (by subst h; simp [eqsVars, Language.Term.varFinset])
          have hvr : v ∉ eqsVars (substEqs ρ rest) := fun h => hv (hsub_vars h)
          simp only [compSubst_apply, singleSubst, hvx, ↓reduceIte, Language.Term.subst,
            hsup.1 v hvr]
        · rw [compSubst_apply, mem_varFinset_subst_iff] at hz
          rcases hz with ⟨u, hu, hz⟩
          have hz' := hsup.2 u hz
          simp only [Finset.mem_insert] at hz' ⊢
          rcases hz' with rfl | hzr
          · unfold singleSubst at hu
            split_ifs at hu with hvx
            · right; simp only [eqsVars, Finset.mem_union]; exact Or.inl (Or.inr hu)
            · left; simpa [Language.Term.varFinset] using hu
          · exact Or.inr (hsub_vars hzr)
      | (Language.Term.func f ts, Language.Term.var x) :: rest =>
        unfold unifyEqsAux at hθ
        split_ifs at hθ with hx
        simp only [Option.map_eq_some_iff] at hθ
        rcases hθ with ⟨θ', hθ', rfl⟩
        let ρ := singleSubst x (Language.Term.func f ts)
        have hsub_vars : eqsVars (substEqs ρ rest) ⊆
            eqsVars ((Language.Term.func f ts, Language.Term.var x) :: rest) := by
          refine Finset.Subset.trans (eqsVars_substEqs_singleSubst hx rest) ?_
          intro z hz
          rw [Finset.mem_erase] at hz
          simp only [eqsVars, Language.Term.varFinset, Finset.mem_union] at hz ⊢
          tauto
        have hlt : (eqsVars (substEqs ρ rest)).card < n :=
          hcard ▸ card_eqsVars_elim_right hx rest
        have hsup := ihn _ hlt _ _ rfl rfl hθ'
        refine ⟨fun v hv => ?_, fun v z hz => ?_⟩
        · have hvx : v ≠ x := fun h => hv (by subst h; simp [eqsVars, Language.Term.varFinset])
          have hvr : v ∉ eqsVars (substEqs ρ rest) := fun h => hv (hsub_vars h)
          simp only [compSubst_apply, singleSubst, hvx, ↓reduceIte, Language.Term.subst,
            hsup.1 v hvr]
        · rw [compSubst_apply, mem_varFinset_subst_iff] at hz
          rcases hz with ⟨u, hu, hz⟩
          have hz' := hsup.2 u hz
          simp only [Finset.mem_insert] at hz' ⊢
          rcases hz' with rfl | hzr
          · unfold singleSubst at hu
            split_ifs at hu with hvx
            · right; simp only [eqsVars, Finset.mem_union]; exact Or.inl (Or.inl hu)
            · left; simpa [Language.Term.varFinset] using hu
          · exact Or.inr (hsub_vars hzr)
      | (@Language.Term.func _ _ k f ts, @Language.Term.func _ _ l g us) :: rest =>
        unfold unifyEqsAux at hθ
        split_ifs at hθ with hkl hfg
        subst hkl
        simp only [Fin.cast_refl, id_eq] at hfg hθ
        subst hfg
        have hvars := eqsVars_func_decomp f f ts us rest
        have hsize' := eqsSize_func_decomp f f ts us rest
        have hsup := ihm _ (hsize ▸ hsize') _ (by rw [hvars, hcard]) rfl hθ
        rw [hvars] at hsup
        exact hsup

/-- Noncomputable Martelli–Montanari unification on a list of term equations. -/
noncomputable def unifyEqs (eqs : List (L.Term V × L.Term V)) : Option (V → L.Term V) := by
  classical
  exact unifyEqsAux eqs

theorem unifyEqs_sound {eqs : List (L.Term V × L.Term V)} {θ : V → L.Term V}
    (h : unifyEqs eqs = some θ) : UnifiesTermEqs θ eqs := by
  classical
  unfold unifyEqs at h
  exact unifyEqsAux_sound _ _ eqs rfl rfl h

theorem unifyEqs_complete {eqs : List (L.Term V × L.Term V)} {σ : V → L.Term W}
    (hσ : UnifiesTermEqs σ eqs) :
    ∃ θ : V → L.Term V, unifyEqs eqs = some θ ∧ ∀ v : V, (θ v).subst σ = σ v := by
  classical
  unfold unifyEqs
  exact unifyEqsAux_complete _ _ eqs rfl rfl σ hσ

end TermEqsUnification

/-! ### Unification and MGUs for Atoms and Literal Finsets -/

section AtomAndLiteralMGU

variable {L : Language.{u, v}} {V : Type w} {W : Type w'} {τ : Type t}

/-- Substitution `σ` unifies atoms `A` and `B`. -/
def IsUnifierAtom (σ : V → L.Term W) (A B : Atom L V) : Prop :=
  A.subst σ = B.subst σ

theorem isUnifierAtom_iff {σ : V → L.Term W} {A B : Atom L V} :
    IsUnifierAtom σ A B ↔ A.subst σ = B.subst σ := Iff.rfl

/-- Substitution `γ` is a most general unifier (m.g.u.) of atoms `A` and `B`
(`defi:luathopgiai`, `main.tex:472`). -/
def IsMGUAtom (γ : V → L.Term V) (A B : Atom L V) : Prop :=
  IsUnifierAtom γ A B ∧
    ∀ σ : V → L.Term V, IsUnifierAtom σ A B → ∃ τ : V → L.Term V, ∀ v : V, (γ v).subst τ = σ v

theorem isMGUAtom_iff {γ : V → L.Term V} {A B : Atom L V} :
    IsMGUAtom γ A B ↔
      IsUnifierAtom γ A B ∧
        ∀ σ : V → L.Term V, IsUnifierAtom σ A B →
          ∃ τ : V → L.Term V, ∀ v : V, (γ v).subst τ = σ v := Iff.rfl

/-- Extract term equations for unifying two atoms `A` and `B`, or `none` if their predicate symbols
differ. -/
private noncomputable def atomEqs (A B : Atom L V) : Option (List (L.Term V × L.Term V)) :=
  if h : A.arity = B.arity then
    have : Decidable (h ▸ A.rel = B.rel) := Classical.propDecidable _
    if h ▸ A.rel = B.rel then
      some (List.ofFn fun i : Fin A.arity => (A.args i, B.args (Fin.cast h i)))
    else
      none
  else
    none

private theorem isUnifierAtom_iff_atomEqs {σ : V → L.Term W} {A B : Atom L V} :
    IsUnifierAtom σ A B ↔ ∃ eqs, atomEqs A B = some eqs ∧ UnifiesTermEqs σ eqs := by
  cases A with | mk n₁ r₁ args₁ =>
  cases B with | mk n₂ r₂ args₂ =>
  unfold IsUnifierAtom atomEqs
  rw [Atom.subst_mk, Atom.subst_mk]
  simp only [Atom.mk.injEq]
  constructor
  · rintro ⟨rfl, hr, hargs⟩
    have hr' : r₁ = r₂ := eq_of_heq hr
    subst hr'
    have hargs' : (fun i => (args₁ i).subst σ) = (fun i => (args₂ i).subst σ) := eq_of_heq hargs
    refine ⟨List.ofFn fun i : Fin n₁ => (args₁ i, args₂ i), ?_, ?_⟩
    · simp only [↓reduceDIte, ↓reduceIte, Fin.cast_refl, id_eq]
    · intro p hp
      rcases List.mem_ofFn.mp hp with ⟨i, rfl⟩
      exact congrFun hargs' i
  · rintro ⟨eqs, heqs, hunif⟩
    split_ifs at heqs with h1 h2
    subst h1
    simp only [Fin.cast_refl, id_eq] at h2 heqs
    subst h2
    cases heqs
    refine ⟨rfl, HEq.rfl, heq_of_eq (funext fun i => ?_)⟩
    exact hunif (args₁ i, args₂ i) (List.mem_ofFn.mpr ⟨i, rfl⟩)

/-- Canonical idempotent MGU of two atoms `A` and `B` (returns `none` iff not unifiable). -/
noncomputable def unifyAtoms (A B : Atom L V) : Option (V → L.Term V) :=
  (atomEqs A B).bind unifyEqs

theorem unifyAtoms_sound {A B : Atom L V} {θ : V → L.Term V}
    (h : unifyAtoms A B = some θ) : IsUnifierAtom θ A B := by
  unfold unifyAtoms at h
  simp only [Option.bind_eq_some_iff] at h
  rcases h with ⟨eqs, heqs, hθ⟩
  exact isUnifierAtom_iff_atomEqs.mpr ⟨eqs, heqs, unifyEqs_sound hθ⟩

theorem unifyAtoms_complete {A B : Atom L V} {σ : V → L.Term W}
    (hσ : IsUnifierAtom σ A B) :
    ∃ θ : V → L.Term V, unifyAtoms A B = some θ ∧ ∀ v : V, (θ v).subst σ = σ v := by
  rcases isUnifierAtom_iff_atomEqs.mp hσ with ⟨eqs, heqs, hunif⟩
  rcases unifyEqs_complete hunif with ⟨θ, hθ, hσθ⟩
  exact ⟨θ, by unfold unifyAtoms; rw [heqs, Option.bind_some, hθ], hσθ⟩

theorem unifyAtoms_isMGU {A B : Atom L V} {θ : V → L.Term V}
    (h : unifyAtoms A B = some θ) : IsMGUAtom θ A B := by
  refine ⟨unifyAtoms_sound h, fun σ hσ => ?_⟩
  rcases unifyAtoms_complete hσ with ⟨θ', hθ', hσθ'⟩
  have heq : θ' = θ := Option.some.inj (hθ'.symm.trans h)
  subst heq
  exact ⟨σ, hσθ'⟩

theorem unifyAtoms_subst_eq {A B : Atom L V} {θ : V → L.Term V}
    (h : unifyAtoms A B = some θ) {σ : V → L.Term W} (hσ : IsUnifierAtom σ A B) (v : V) :
    (θ v).subst σ = σ v := by
  rcases unifyAtoms_complete hσ with ⟨θ', hθ', hσθ'⟩
  have heq : θ' = θ := Option.some.inj (hθ'.symm.trans h)
  subst heq
  exact hσθ' v

/-- Substitution `σ` unifies a finite set of literals `M` (mapping all literals in `M` to the same
literal). -/
def IsUnifierLiteralFinset (σ : V → L.Term W) (M : Finset (Literal L V τ)) : Prop :=
  ∀ lit₁ ∈ M, ∀ lit₂ ∈ M, lit₁.subst σ = lit₂.subst σ

theorem isUnifierLiteralFinset_iff {σ : V → L.Term W} {M : Finset (Literal L V τ)} :
    IsUnifierLiteralFinset σ M ↔ ∀ lit₁ ∈ M, ∀ lit₂ ∈ M, lit₁.subst σ = lit₂.subst σ := Iff.rfl

/-- Substitution `γ` is a most general unifier (m.g.u.) of a finite set of literals `M`
(`defi:factor`, `main.tex:459`). -/
def IsMGULiteralFinset (γ : V → L.Term V) (M : Finset (Literal L V τ)) : Prop :=
  IsUnifierLiteralFinset γ M ∧
    ∀ σ : V → L.Term V, IsUnifierLiteralFinset σ M →
      ∃ τ : V → L.Term V, ∀ v : V, (γ v).subst τ = σ v

theorem isMGULiteralFinset_iff {γ : V → L.Term V} {M : Finset (Literal L V τ)} :
    IsMGULiteralFinset γ M ↔
      IsUnifierLiteralFinset γ M ∧
        ∀ σ : V → L.Term V, IsUnifierLiteralFinset σ M →
          ∃ τ : V → L.Term V, ∀ v : V, (γ v).subst τ = σ v := Iff.rfl

/-- Collect term equations equating a base literal `l₀` with every literal in `ls`. -/
private noncomputable def literalListEqs (l₀ : Literal L V τ) :
    List (Literal L V τ) → Option (List (L.Term V × L.Term V))
  | [] => some []
  | l :: rest =>
    have : Decidable (l₀.val = l.val) := Classical.propDecidable _
    if l₀.val = l.val then
      (atomEqs l₀.atom l.atom).bind fun eqs₁ =>
        (literalListEqs l₀ rest).map fun eqs₂ => eqs₁ ++ eqs₂
    else
      none

private theorem literalListEqs_unifies_iff {σ : V → L.Term W} {l₀ : Literal L V τ}
    (ls : List (Literal L V τ)) :
    (∀ l ∈ ls, l₀.subst σ = l.subst σ) ↔
      ∃ eqs, literalListEqs l₀ ls = some eqs ∧ UnifiesTermEqs σ eqs := by
  induction ls with
  | nil =>
    exact ⟨fun _ => ⟨[], rfl, fun _ h => absurd h List.not_mem_nil⟩,
      fun _ _ h => absurd h List.not_mem_nil⟩
  | cons l rest ih =>
    constructor
    · intro hall
      have hhead : l₀.subst σ = l.subst σ := hall l List.mem_cons_self
      have hval : l₀.val = l.val := by
        have := congrArg Literal.val hhead
        simpa [Literal.subst_val] using this
      have hatom : IsUnifierAtom σ l₀.atom l.atom := by
        have := congrArg Literal.atom hhead
        simpa [IsUnifierAtom, Literal.subst_atom] using this
      rcases isUnifierAtom_iff_atomEqs.mp hatom with ⟨eqs₁, heqs₁, hunif₁⟩
      rcases ih.mp (fun l' hl' => hall l' (List.mem_cons_of_mem _ hl')) with ⟨eqs₂, heqs₂, hunif₂⟩
      refine ⟨eqs₁ ++ eqs₂, ?_, ?_⟩
      · unfold literalListEqs
        simp only [hval, ↓reduceIte, heqs₁, Option.bind_some, heqs₂, Option.map_some]
      · intro p hp
        rcases List.mem_append.mp hp with h1 | h2
        · exact hunif₁ p h1
        · exact hunif₂ p h2
    · rintro ⟨eqs, heqs, hunif⟩
      unfold literalListEqs at heqs
      split_ifs at heqs with hval
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at heqs
      rcases heqs with ⟨eqs₁, heqs₁, eqs₂, heqs₂, rfl⟩
      have hunif₁ : UnifiesTermEqs σ eqs₁ := fun p hp => hunif p (List.mem_append_left _ hp)
      have hunif₂ : UnifiesTermEqs σ eqs₂ := fun p hp => hunif p (List.mem_append_right _ hp)
      have hatom : IsUnifierAtom σ l₀.atom l.atom :=
        isUnifierAtom_iff_atomEqs.mpr ⟨eqs₁, heqs₁, hunif₁⟩
      have hrest := ih.mpr ⟨eqs₂, heqs₂, hunif₂⟩
      intro l' hl'
      rcases List.mem_cons.mp hl' with rfl | hlr
      · ext
        · unfold IsUnifierAtom at hatom
          simpa [Literal.subst_atom] using hatom
        · simpa [Literal.subst_val] using hval
      · exact hrest l' hlr

private theorem atomEqs_vars_subset [DecidableEq V] {A B : Atom L V}
    {eqs : List (L.Term V × L.Term V)} (h : atomEqs A B = some eqs) :
    eqsVars eqs ⊆ A.vars ∪ B.vars := by
  cases A with | mk n₁ r₁ args₁ =>
  cases B with | mk n₂ r₂ args₂ =>
  unfold atomEqs at h
  split_ifs at h with h1 h2
  clear h2
  dsimp only at h1 h
  subst h1
  simp only [Fin.cast_refl, id_eq] at h
  cases h
  rw [eqsVars_ofFn]
  intro x hx
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Atom.mem_vars_iff] at hx ⊢
  rcases hx with ⟨i, hi⟩ | ⟨i, hi⟩
  · exact Or.inl ⟨i, hi⟩
  · exact Or.inr ⟨i, hi⟩

private theorem literalListEqs_vars_subset [DecidableEq V] {l₀ : Literal L V τ}
    {ls : List (Literal L V τ)} {eqs : List (L.Term V × L.Term V)}
    (h : literalListEqs l₀ ls = some eqs) :
    eqsVars eqs ⊆ l₀.vars ∪ ls.foldr (fun l acc => l.vars ∪ acc) ∅ := by
  induction ls generalizing eqs with
  | nil =>
    unfold literalListEqs at h
    cases h
    simp [eqsVars]
  | cons l rest ih =>
    unfold literalListEqs at h
    split_ifs at h with hval
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    rcases h with ⟨eqs₁, heqs₁, eqs₂, heqs₂, rfl⟩
    rw [eqsVars_append]
    have h1 := atomEqs_vars_subset heqs₁
    have h2 := ih heqs₂
    intro x hx
    simp only [Finset.mem_union, List.foldr_cons] at hx ⊢
    rcases hx with hx1 | hx2
    · have hx' := h1 hx1
      simp only [Finset.mem_union, ← Literal.vars_eq_atom_vars] at hx'
      rcases hx' with ha | hb
      · exact Or.inl ha
      · exact Or.inr (Or.inl hb)
    · have hx' := h2 hx2
      simp only [Finset.mem_union] at hx'
      rcases hx' with ha | hb
      · exact Or.inl ha
      · exact Or.inr (Or.inr hb)

/-- Canonical idempotent MGU of a finite set of literals `M`. -/
noncomputable def unifyLiteralFinset (M : Finset (Literal L V τ)) : Option (V → L.Term V) :=
  match M.toList with
  | [] => some Language.Term.var
  | l₀ :: rest => (literalListEqs l₀ rest).bind unifyEqs

private theorem unifyLiteralFinset_eqs_iff {M : Finset (Literal L V τ)}
    {l₀ : Literal L V τ} {rest : List (Literal L V τ)} (hlist : M.toList = l₀ :: rest)
    {σ : V → L.Term W} :
    IsUnifierLiteralFinset σ M ↔ ∀ l ∈ rest, l₀.subst σ = l.subst σ := by
  constructor
  · intro hunif l hl
    have hl₀ : l₀ ∈ M := Finset.mem_toList.mp (hlist ▸ List.mem_cons_self)
    have hlM : l ∈ M := Finset.mem_toList.mp (hlist ▸ List.mem_cons_of_mem _ hl)
    exact hunif l₀ hl₀ l hlM
  · intro hall l₁ hl₁ l₂ hl₂
    have h1 : l₁ ∈ l₀ :: rest := hlist ▸ Finset.mem_toList.mpr hl₁
    have h2 : l₂ ∈ l₀ :: rest := hlist ▸ Finset.mem_toList.mpr hl₂
    have heq₁ : l₀.subst σ = l₁.subst σ := by
      rcases List.mem_cons.mp h1 with rfl | hr
      · rfl
      · exact hall l₁ hr
    have heq₂ : l₀.subst σ = l₂.subst σ := by
      rcases List.mem_cons.mp h2 with rfl | hr
      · rfl
      · exact hall l₂ hr
    exact heq₁.symm.trans heq₂

theorem unifyLiteralFinset_sound {M : Finset (Literal L V τ)} {θ : V → L.Term V}
    (h : unifyLiteralFinset M = some θ) : IsUnifierLiteralFinset θ M := by
  unfold unifyLiteralFinset at h
  cases hlist : M.toList with
  | nil =>
    have hM : M = ∅ := Finset.toList_eq_nil.mp hlist
    subst hM
    intro l₁ hl₁; exact absurd hl₁ (Finset.notMem_empty l₁)
  | cons l₀ rest =>
    rw [hlist] at h
    simp only [Option.bind_eq_some_iff] at h
    rcases h with ⟨eqs, heqs, hθ⟩
    exact (unifyLiteralFinset_eqs_iff hlist).mpr
      ((literalListEqs_unifies_iff rest).mpr ⟨eqs, heqs, unifyEqs_sound hθ⟩)

theorem unifyLiteralFinset_complete {M : Finset (Literal L V τ)} {σ : V → L.Term W}
    (hσ : IsUnifierLiteralFinset σ M) :
    ∃ θ : V → L.Term V, unifyLiteralFinset M = some θ ∧ ∀ v : V, (θ v).subst σ = σ v := by
  unfold unifyLiteralFinset
  cases hlist : M.toList with
  | nil => exact ⟨Language.Term.var, rfl, fun _ => rfl⟩
  | cons l₀ rest =>
    have hall := (unifyLiteralFinset_eqs_iff hlist).mp hσ
    rcases (literalListEqs_unifies_iff rest).mp hall with ⟨eqs, heqs, hunif⟩
    rcases unifyEqs_complete hunif with ⟨θ, hθ, hσθ⟩
    refine ⟨θ, ?_, hσθ⟩
    dsimp only
    rw [heqs, Option.bind_some, hθ]

theorem unifyLiteralFinset_isMGU {M : Finset (Literal L V τ)} {θ : V → L.Term V}
    (h : unifyLiteralFinset M = some θ) : IsMGULiteralFinset θ M := by
  refine ⟨unifyLiteralFinset_sound h, fun σ hσ => ?_⟩
  rcases unifyLiteralFinset_complete hσ with ⟨θ', hθ', hσθ'⟩
  have heq : θ' = θ := Option.some.inj (hθ'.symm.trans h)
  subst heq
  exact ⟨σ, hσθ'⟩

theorem unifyLiteralFinset_subst_eq {M : Finset (Literal L V τ)} {θ : V → L.Term V}
    (h : unifyLiteralFinset M = some θ) {σ : V → L.Term W}
    (hσ : IsUnifierLiteralFinset σ M) (v : V) :
    (θ v).subst σ = σ v := by
  rcases unifyLiteralFinset_complete hσ with ⟨θ', hθ', hσθ'⟩
  have heq : θ' = θ := Option.some.inj (hθ'.symm.trans h)
  subst heq
  exact hσθ' v

/-- Variable-support preservation: applying the MGU of `M ⊆ C` to `C` introduces no variables
outside `Clause.vars C`. -/
theorem unifyLiteralFinset_vars_subset {M C : Clause L V τ} (hMC : M ⊆ C) {θ : V → L.Term V}
    (h : unifyLiteralFinset M = some θ) :
    Clause.vars (Clause.subst θ C) ⊆ Clause.vars C := by
  classical
  have hsup : ∀ v, (θ v).varFinset ⊆ insert v (Clause.vars M) := by
    unfold unifyLiteralFinset at h
    cases hlist : M.toList with
    | nil =>
      rw [hlist] at h
      cases h
      intro v; simp [Language.Term.varFinset]
    | cons l₀ rest =>
      rw [hlist] at h
      simp only [Option.bind_eq_some_iff] at h
      rcases h with ⟨eqs, heqs, hθ⟩
      unfold unifyEqs at hθ
      have hsupp := (unifyEqsAux_support _ _ eqs rfl rfl hθ).2
      have hsub_M : eqsVars eqs ⊆ Clause.vars M := by
        refine Finset.Subset.trans (literalListEqs_vars_subset heqs) ?_
        intro x hx
        rw [Clause.mem_vars_iff]
        simp only [Finset.mem_union] at hx
        rcases hx with hx0 | hxr
        · exact ⟨l₀, Finset.mem_toList.mp (hlist ▸ List.mem_cons_self), hx0⟩
        · have hfold : ∀ (ls : List (Literal L V τ)),
              x ∈ ls.foldr (fun l acc => l.vars ∪ acc) ∅ → ∃ l ∈ ls, x ∈ l.vars := by
            intro ls
            induction ls with
            | nil => simp
            | cons a t ih =>
              simp only [List.foldr_cons, Finset.mem_union]
              rintro (h1 | h2)
              · exact ⟨a, List.mem_cons_self, h1⟩
              · rcases ih h2 with ⟨b, hb, hbx⟩
                exact ⟨b, List.mem_cons_of_mem _ hb, hbx⟩
          rcases hfold rest hxr with ⟨l, hl, hxl⟩
          exact ⟨l, Finset.mem_toList.mp (hlist ▸ List.mem_cons_of_mem _ hl), hxl⟩
      intro v
      exact Finset.Subset.trans (hsupp v) (Finset.insert_subset_insert v hsub_M)
  have hMC_vars : Clause.vars M ⊆ Clause.vars C := by
    intro x hx
    rw [Clause.mem_vars_iff] at hx ⊢
    rcases hx with ⟨lit, hlit, hx⟩
    exact ⟨lit, hMC hlit, hx⟩
  intro y hy
  rw [Clause.mem_vars_iff] at hy ⊢
  rcases hy with ⟨lit', hlit', hy⟩
  rcases Clause.mem_subst_iff.mp hlit' with ⟨lit, hlit, rfl⟩
  rw [Literal.vars_eq_atom_vars, Literal.subst_atom] at hy
  cases hA : lit.atom with | mk n r args =>
  rw [hA, Atom.subst_mk, Atom.mem_vars_iff] at hy
  rcases hy with ⟨i, hi⟩
  rw [mem_varFinset_subst_iff] at hi
  rcases hi with ⟨v, hv, hyv⟩
  have hyv' := hsup v hyv
  simp only [Finset.mem_insert] at hyv'
  rcases hyv' with rfl | hvM
  · exact ⟨lit, hlit, by rw [Literal.vars_eq_atom_vars, hA, Atom.mem_vars_iff]; exact ⟨i, hv⟩⟩
  · exact Clause.mem_vars_iff.mp (hMC_vars hvM)

end AtomAndLiteralMGU

/-! ### Clause Variants and Standardizing Apart (`defi:variant`, `main.tex:452-453`) -/

section Variants

variable {L : Language.{u, v}} {V : Type w} {τ : Type t}

/-- Clause `C₂` is a variable-renaming variant of `C₁` (`defi:variant`, `main.tex:452-453`). -/
def Clause.IsVariant (C₂ C₁ : Clause L V τ) : Prop :=
  ∃ e : Equiv.Perm V, Clause.relabel e C₁ = C₂

theorem Clause.isVariant_iff {C₂ C₁ : Clause L V τ} :
    Clause.IsVariant C₂ C₁ ↔ ∃ e : Equiv.Perm V, Clause.relabel e C₁ = C₂ := Iff.rfl

theorem Clause.isVariant_refl (C : Clause L V τ) : Clause.IsVariant C C :=
  ⟨Equiv.refl V, by
    ext lit
    simp only [Clause.mem_relabel_iff]
    constructor
    · rintro ⟨lit₀, h, rfl⟩; simpa [Literal.relabel_id] using h
    · intro h; exact ⟨lit, h, Literal.relabel_id lit⟩⟩

theorem Clause.isVariant_symm {C₁ C₂ : Clause L V τ} (h : Clause.IsVariant C₂ C₁) :
    Clause.IsVariant C₁ C₂ := by
  rcases h with ⟨e, rfl⟩
  refine ⟨e.symm, ?_⟩
  ext lit
  simp only [Clause.mem_relabel_iff]
  constructor
  · rintro ⟨_, ⟨lit₀, h0, rfl⟩, rfl⟩
    rw [Literal.relabel_relabel]
    have hcomp : (e.symm : V → V) ∘ (e : V → V) = id := funext fun x => e.symm_apply_apply x
    rw [hcomp, Literal.relabel_id]
    exact h0
  · intro h0
    refine ⟨lit.relabel e, ⟨lit, h0, rfl⟩, ?_⟩
    rw [Literal.relabel_relabel]
    have hcomp : (e.symm : V → V) ∘ (e : V → V) = id := funext fun x => e.symm_apply_apply x
    rw [hcomp, Literal.relabel_id]

theorem Clause.vars_relabel [DecidableEq V] (g : V → V) (C : Clause L V τ) :
    Clause.vars (Clause.relabel g C) = (Clause.vars C).image g := by
  ext y
  rw [Clause.mem_vars_iff, Finset.mem_image]
  constructor
  · rintro ⟨lit', hlit', hy⟩
    rcases Clause.mem_relabel_iff.mp hlit' with ⟨lit, hlit, rfl⟩
    rw [Literal.vars_eq_atom_vars, Literal.relabel_atom] at hy
    cases hA : lit.atom with | mk n r args =>
    rw [hA, Atom.relabel_mk, Atom.mem_vars_iff] at hy
    rcases hy with ⟨i, hi⟩
    rw [varFinset_relabel, Finset.mem_image] at hi
    rcases hi with ⟨x, hx, rfl⟩
    exact ⟨x, Clause.mem_vars_iff.mpr
      ⟨lit, hlit, by rw [Literal.vars_eq_atom_vars, hA, Atom.mem_vars_iff]; exact ⟨i, hx⟩⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    rcases Clause.mem_vars_iff.mp hx with ⟨lit, hlit, hxl⟩
    refine ⟨lit.relabel g, Clause.mem_relabel_iff.mpr ⟨lit, hlit, rfl⟩, ?_⟩
    rw [Literal.vars_eq_atom_vars] at hxl ⊢
    rw [Literal.relabel_atom]
    cases hA : lit.atom with | mk n r args =>
    rw [hA, Atom.mem_vars_iff] at hxl
    rw [Atom.relabel_mk, Atom.mem_vars_iff]
    rcases hxl with ⟨i, hi⟩
    exact ⟨i, by rw [varFinset_relabel, Finset.mem_image]; exact ⟨x, hi, rfl⟩⟩

/-- **Standardizing apart**: over an infinite variable type `V`, any clause `C₂` has a bijective
variable-renaming variant `Clause.relabel e C₂` sharing no variables with `C₁`. -/
theorem exists_disjoint_variant [Infinite V] (C₁ C₂ : Clause L V τ) :
    ∃ e : Equiv.Perm V, Disjoint (Clause.vars C₁) (Clause.vars (Clause.relabel e C₂)) := by
  classical
  let A : Finset V := Clause.vars C₁
  let B : Finset V := Clause.vars C₂
  have hinf : ((A ∪ B : Finset V) : Set V)ᶜ.Infinite := (A ∪ B).finite_toSet.infinite_compl
  obtain ⟨F, hFsub, hFcard⟩ := hinf.exists_subset_card_eq B.card
  have hdisjF : Disjoint F (A ∪ B) := by
    rw [Finset.disjoint_left]
    intro x hxF hxAB
    exact hFsub hxF hxAB
  have hdisjBF : Disjoint B F := by
    rw [Finset.disjoint_left]
    intro x hxB hxF
    exact Finset.disjoint_left.mp hdisjF hxF (Finset.mem_union_right _ hxB)
  have hdisjAF : Disjoint A F := by
    rw [Finset.disjoint_left]
    intro x hxA hxF
    exact Finset.disjoint_left.mp hdisjF hxF (Finset.mem_union_left _ hxA)
  have hcard_eq : Fintype.card B = Fintype.card F := by
    simp [Fintype.card_coe, hFcard]
  let φ : B ≃ F := Fintype.equivOfCardEq hcard_eq
  let fn : V → V := fun v =>
    if hB : v ∈ B then (φ ⟨v, hB⟩).val
    else if hF : v ∈ F then (φ.symm ⟨v, hF⟩).val
    else v
  have hfn_inv : Function.Involutive fn := by
    intro v
    dsimp only [fn]
    by_cases hB : v ∈ B
    · simp only [hB, ↓reduceDIte]
      have hφF : (φ ⟨v, hB⟩).val ∈ F := (φ ⟨v, hB⟩).property
      have hφnB : (φ ⟨v, hB⟩).val ∉ B := fun h => Finset.disjoint_left.mp hdisjBF h hφF
      simp only [hφnB, ↓reduceDIte, hφF, Subtype.coe_eta, Equiv.symm_apply_apply]
    · by_cases hF : v ∈ F
      · simp only [hB, ↓reduceDIte, hF]
        have hφB : (φ.symm ⟨v, hF⟩).val ∈ B := (φ.symm ⟨v, hF⟩).property
        simp only [hφB, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
      · simp only [hB, ↓reduceDIte, hF]
  let e : Equiv.Perm V := hfn_inv.toPerm fn
  refine ⟨e, ?_⟩
  rw [Clause.vars_relabel, Finset.disjoint_left]
  intro x hxA hxIm
  rcases Finset.mem_image.mp hxIm with ⟨v, hvB, rfl⟩
  have hev : e v ∈ F := by
    have hvB' : v ∈ B := hvB
    change fn v ∈ F
    simp only [fn, hvB', ↓reduceDIte]
    exact (φ ⟨v, hvB'⟩).property
  exact Finset.disjoint_left.mp hdisjAF hxA hev

end Variants

end Papers.arxiv_1403_6237
