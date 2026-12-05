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

import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Cases

/-!
# Herbrand Universe, Herbrand Base, and Herbrand Interpretations

This module formalizes Herbrand universes, Herbrand bases, Herbrand interpretations, and
Herbrand's theorem (`lemma:Hsatis`, `theo:Hunsatis`, `main.tex:299-345`) from Section 3.2 of
Nguyen, Vu, Doan, and Tran, *Resolution in Linguistic First Order Logic based on Linear Symmetrical
Hedge Algebra* (`arXiv:1403.6237`).

## Main definitions

- `HerbrandLang`, `HerbrandUniverse`, `HerbrandLevel`: the `i`-level constant sets `H_i` and
  Herbrand universe `H(S) = H_∞` of a clause set `S` (`label:HUniver`, `main.tex:303-304`).
- `HerbrandAtom`: the Herbrand base `A(S)` (`defi:Hbase`, `main.tex:306-307`).
- `herbrandInstance`: ground instances of a clause over `H(S)` (`main.tex:309`).
- `IsHerbrandInterpretation`, `correspondingHerbrandInterp`: H-interpretations of `S` and the
  canonical H-interpretation corresponding to an interpretation `I` (`defi:Hinter`,
  `main.tex:313-327`).

## Main results

- `herbrand_satisfies_of_satisfies` and `herbrand_satisfies_of_satisfies_nonNeutral`:
  Lemma `lemma:Hsatis` (`main.tex:328-336`).
- `unsatisfiable_iff_all_herbrand_falsify` and `unsatisfiableNonNeutral_iff_all_herbrand_falsify`:
  Theorem `theo:Hunsatis` (`main.tex:337-345`).
- `countable_herbrandAtom_of_countable_clauseSet`, `countable_herbrandAtom_of_countable_lang`:
  countability of the Herbrand base `A(S)`.
-/

public section

namespace Papers.arxiv_1403_6237

open FirstOrder

universe u v w t d

/-! ### Symbols Occurring in a Clause Set, Herbrand Universe, and Herbrand Base -/

section HerbrandDefs

variable {L : Language.{u, v}} {V : Type w} {τ : Type t}

/-- Whether function symbol `f` of arity `n` occurs in term `t`. -/
def TermOccursFunc {n : ℕ} (f : L.Functions n) : L.Term V → Prop
  | .var _ => False
  | @Language.Term.func _ _ m g ts =>
    (∃ h : m = n, h ▸ g = f) ∨ ∃ i : Fin m, TermOccursFunc f (ts i)

/-- Whether function symbol `f` of arity `n` occurs in clause set `S`. -/
def OccursFunc (S : ClauseSet L V τ) (n : ℕ) (f : L.Functions n) : Prop :=
  ∃ C ∈ S, ∃ lit ∈ C, ∃ i : Fin lit.atom.arity, TermOccursFunc f (lit.atom.args i)

/-- Whether predicate symbol `r` of arity `n` occurs in clause set `S`. -/
def OccursRel (S : ClauseSet L V τ) (n : ℕ) (r : L.Relations n) : Prop :=
  ∃ C ∈ S, ∃ lit ∈ C, ∃ h : lit.atom.arity = n, h ▸ lit.atom.rel = r

theorem occursRel_of_mem_clause {S : ClauseSet L V τ} {C : Clause L V τ} (hC : C ∈ S)
    {lit : Literal L V τ} (hlit : lit ∈ C) :
    OccursRel S lit.atom.arity lit.atom.rel :=
  ⟨C, hC, lit, hlit, rfl, rfl⟩

/-- Whether at least one constant symbol (`0`-ary function) occurs in clause set `S`. -/
def HasConst (S : ClauseSet L V τ) : Prop :=
  ∃ c : L.Constants, OccursFunc S 0 c

/-- Constant symbols of the Herbrand universe of `S`: all constants occurring in `S`, or a single
fresh constant `none` if no constant occurs in `S` (`main.tex:304`). -/
@[expose]
def HerbrandConst (S : ClauseSet L V τ) : Type u :=
  { c : Option L.Constants // match c with | some c₀ => OccursFunc S 0 c₀ | none => ¬ HasConst S }

instance instNonemptyHerbrandConst (S : ClauseSet L V τ) : Nonempty (HerbrandConst S) := by
  by_cases h : HasConst S
  · rcases h with ⟨c₀, hc₀⟩
    exact ⟨⟨some c₀, hc₀⟩⟩
  · exact ⟨⟨none, h⟩⟩

/-- Sublanguage of function and relation symbols occurring in `S` (with a fresh constant if `S` has
no constants). -/
@[expose]
def HerbrandLang (S : ClauseSet L V τ) : Language.{u, v} where
  Functions
    | 0 => HerbrandConst S
    | n + 1 => { f : L.Functions (n + 1) // OccursFunc S (n + 1) f }
  Relations n := { r : L.Relations n // OccursRel S n r }

/-- The Herbrand universe `H(S)` of clause set `S` (`label:HUniver`, `main.tex:303-304`):
ground terms over `HerbrandLang S`. -/
abbrev HerbrandUniverse (S : ClauseSet L V τ) : Type u :=
  (HerbrandLang S).Term Empty

instance instNonemptyHerbrandUniverse (S : ClauseSet L V τ) : Nonempty (HerbrandUniverse S) := by
  obtain ⟨c⟩ := instNonemptyHerbrandConst S
  exact ⟨Language.Term.func (L := HerbrandLang S) (l := 0) c Fin.elim0⟩

/-- Depth of a ground term in `HerbrandUniverse S` (constants have depth `0`). -/
def termDepth {L' : Language.{u, v}} : L'.Term Empty → ℕ
  | .var e => Empty.elim e
  | @Language.Term.func _ _ 0 _ _ => 0
  | @Language.Term.func _ _ (_ + 1) _ ts => 1 + Finset.univ.sup fun i => termDepth (ts i)

/-- The `i`-level constant set `H_i` of `S` (`main.tex:304`). -/
def HerbrandLevel (S : ClauseSet L V τ) (i : ℕ) : Set (HerbrandUniverse S) :=
  { h | termDepth h ≤ i }

theorem mem_herbrandLevel_zero_iff (S : ClauseSet L V τ) (h : HerbrandUniverse S) :
    h ∈ HerbrandLevel S 0 ↔
      ∃ c : HerbrandConst S, h = Language.Term.func (L := HerbrandLang S) (l := 0) c Fin.elim0 := by
  cases h with
  | var e => exact Empty.elim e
  | @func n f ts =>
    cases n with
    | zero =>
      have hts : ts = Fin.elim0 := funext fun i => Fin.elim0 i
      subst hts
      exact ⟨fun _ => ⟨f, rfl⟩, fun _ => Nat.le_refl 0⟩
    | succ m =>
      unfold HerbrandLevel termDepth
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro hle; omega
      · rintro ⟨c, heq⟩; cases heq

theorem mem_herbrandLevel_succ_iff (S : ClauseSet L V τ) (i : ℕ) (h : HerbrandUniverse S) :
    h ∈ HerbrandLevel S (i + 1) ↔
      h ∈ HerbrandLevel S i ∨
        ∃ (n : ℕ) (f : (HerbrandLang S).Functions (n + 1))
          (ts : Fin (n + 1) → HerbrandUniverse S),
          (∀ j, ts j ∈ HerbrandLevel S i) ∧ h = Language.Term.func f ts := by
  cases h with
  | var e => exact Empty.elim e
  | @func m f ts =>
    cases m with
    | zero =>
      unfold HerbrandLevel termDepth
      simp only [Set.mem_ofPred_eq, Nat.zero_le, true_or]
    | succ k =>
      unfold HerbrandLevel
      simp only [Set.mem_ofPred_eq, termDepth]
      constructor
      · intro hle
        right
        refine ⟨k, f, ts, fun j => ?_, rfl⟩
        have hj : termDepth (ts j) ≤ Finset.univ.sup fun idx => termDepth (ts idx) :=
          Finset.le_sup (f := fun idx => termDepth (ts idx)) (Finset.mem_univ j)
        omega
      · rintro (hle | ⟨n, g, us, hus, heq⟩)
        · omega
        · cases heq
          have hsup : (Finset.univ.sup fun idx => termDepth (ts idx)) ≤ i :=
            Finset.sup_le fun j _ => hus j
          omega

/-- `H_∞ = ⋃ i, H_i` covers the entire Herbrand universe `H(S)` (`main.tex:304`). -/
theorem herbrandUniverse_eq_iUnion_levels (S : ClauseSet L V τ) :
    (⋃ i : ℕ, HerbrandLevel S i) = Set.univ := by
  ext h
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨termDepth h, show termDepth h ≤ termDepth h from le_refl _⟩

/-- Embed a Herbrand universe term into `L.Term Unit`, mapping the fresh constant `none` (when
`S` has no constants) to `Term.var ()`. -/
def HerbrandUniverse.toTerm {S : ClauseSet L V τ} : HerbrandUniverse S → L.Term Unit
  | .var e => Empty.elim e
  | @Language.Term.func _ _ 0 c _ =>
    match c.val with
    | some c₀ => Language.Term.func (l := 0) c₀ Fin.elim0
    | none => Language.Term.var ()
  | @Language.Term.func _ _ (_ + 1) f ts =>
    Language.Term.func f.val fun i => HerbrandUniverse.toTerm (ts i)

theorem HerbrandUniverse.toTerm_injective {S : ClauseSet L V τ} :
    Function.Injective (HerbrandUniverse.toTerm (S := S)) := by
  intro h₁
  induction h₁ with
  | var e => exact Empty.elim e
  | @func n f ts ih =>
    intro h₂ heq
    cases h₂ with
    | var e => exact Empty.elim e
    | @func m g us =>
      cases n with
      | zero =>
        cases m with
        | zero =>
          have hts : ts = Fin.elim0 := funext fun i => Fin.elim0 i
          have hus : us = Fin.elim0 := funext fun i => Fin.elim0 i
          subst hts; subst hus
          unfold toTerm at heq
          rcases f with ⟨fc, hfc⟩
          rcases g with ⟨gc, hgc⟩
          cases fc <;> cases gc <;> simp only at heq
          · rfl
          · cases heq
          · cases heq
          · simp only [Language.Term.func.injEq, heq_eq_eq, true_and] at heq
            rcases heq with ⟨rfl, _⟩
            rfl
        | succ k =>
          unfold toTerm at heq
          rcases f with ⟨fc, hfc⟩
          cases fc <;> simp only at heq <;> cases heq
      | succ n' =>
        cases m with
        | zero =>
          unfold toTerm at heq
          rcases g with ⟨gc, hgc⟩
          cases gc <;> simp only at heq <;> cases heq
        | succ m' =>
          unfold toTerm at heq
          simp only [Language.Term.func.injEq] at heq
          rcases heq with ⟨hnm, hfg_heq, hts_heq⟩
          injection hnm with hnm
          subst hnm
          have hfg : f = g := Subtype.ext (eq_of_heq hfg_heq)
          subst hfg
          congr 1
          funext i
          have hts_eq : (fun j => HerbrandUniverse.toTerm (ts j)) =
              (fun j => HerbrandUniverse.toTerm (us j)) := eq_of_heq hts_heq
          exact ih i (congrFun hts_eq i)

/-- An element of the Herbrand base `A(S)` (`defi:Hbase`, `main.tex:306-307`): a ground atom
`P(h₁, ..., hₙ)` with `P` occurring in `S` and `hᵢ ∈ H(S)`. -/
structure HerbrandAtom (S : ClauseSet L V τ) : Type max u v where
  /-- Predicate arity `n`. -/
  arity : ℕ
  /-- Predicate symbol `P` occurring in `S`. -/
  rel : (HerbrandLang S).Relations arity
  /-- Herbrand universe arguments `h₁, ..., hₙ ∈ H(S)`. -/
  args : Fin arity → HerbrandUniverse S

/-- Embed a Herbrand atom into `Atom L Unit`. -/
def HerbrandAtom.toAtom {S : ClauseSet L V τ} (A : HerbrandAtom S) : Atom L Unit :=
  ⟨A.arity, A.rel.val, fun i => (A.args i).toTerm⟩

theorem HerbrandAtom.toAtom_mk {S : ClauseSet L V τ} (n : ℕ)
    (r : (HerbrandLang S).Relations n) (args : Fin n → HerbrandUniverse S) :
    (HerbrandAtom.mk n r args).toAtom = ⟨n, r.val, fun i => (args i).toTerm⟩ := by
  unfold HerbrandAtom.toAtom; rfl

theorem HerbrandAtom.toAtom_injective {S : ClauseSet L V τ} :
    Function.Injective (HerbrandAtom.toAtom (S := S)) := by
  rintro ⟨n₁, ⟨r₁, hr₁⟩, args₁⟩ ⟨n₂, ⟨r₂, hr₂⟩, args₂⟩ heq
  unfold toAtom at heq
  simp only [Atom.mk.injEq] at heq
  rcases heq with ⟨rfl, hr_heq, hargs_heq⟩
  have hr : r₁ = r₂ := eq_of_heq hr_heq
  subst hr
  have hargs : (fun i => (args₁ i).toTerm) = (fun i => (args₂ i).toTerm) := eq_of_heq hargs_heq
  congr 1
  funext i
  exact HerbrandUniverse.toTerm_injective (congrFun hargs i)

/-- A ground instance of a clause `C` obtained by replacing variables in `C` with elements of `H(S)`
(`main.tex:309`). -/
noncomputable def herbrandInstance {S : ClauseSet L V τ} (σ : V → HerbrandUniverse S)
    (C : Clause L V τ) : Clause L Unit τ :=
  Clause.subst (fun v => (σ v).toTerm) C

theorem herbrandInstance_eq_subst {S : ClauseSet L V τ} (σ : V → HerbrandUniverse S)
    (C : Clause L V τ) :
    herbrandInstance σ C = Clause.subst (fun v => (σ v).toTerm) C := by
  unfold herbrandInstance; rfl

theorem mem_herbrandInstance_iff {S : ClauseSet L V τ} {σ : V → HerbrandUniverse S}
    {C : Clause L V τ} {lit' : Literal L Unit τ} :
    lit' ∈ herbrandInstance σ C ↔ ∃ lit ∈ C, lit.subst (fun v => (σ v).toTerm) = lit' :=
  Clause.mem_subst_iff

theorem herbrandInstance_empty {S : ClauseSet L V τ} (σ : V → HerbrandUniverse S) :
    herbrandInstance σ (emptyClause : Clause L V τ) = emptyClause :=
  Clause.subst_empty _

/-- A clause `C' : Clause L Unit τ` is a Herbrand ground instance of `C` over `H(S)`. -/
def IsHerbrandInstance (S : ClauseSet L V τ) (C' : Clause L Unit τ) (C : Clause L V τ) : Prop :=
  ∃ σ : V → HerbrandUniverse S, herbrandInstance σ C = C'

/-! ### Herbrand Interpretations and Herbrand's Theorem (`main.tex:311-345`) -/

/-- Predicate characterizing an H-interpretation of `S` (`defi:Hinter`, `main.tex:313-322`):
domain is `H(S)`, constants occurring in `S` map to themselves, and functions occurring in `S`
map tuples to term applications in `H(S)`. -/
def IsHerbrandInterpretation (S : ClauseSet L V τ)
    (I : Interpretation L τ (HerbrandUniverse S)) : Prop :=
  (∀ (c : L.Constants) (hc : OccursFunc S 0 c) (xs : Fin 0 → HerbrandUniverse S),
    I.funMap c xs = Language.Term.func (L := HerbrandLang S) (l := 0) ⟨some c, hc⟩ Fin.elim0) ∧
  (∀ {n : ℕ} (f : L.Functions (n + 1)) (hf : OccursFunc S (n + 1) f)
      (xs : Fin (n + 1) → HerbrandUniverse S),
    I.funMap f xs = Language.Term.func (L := HerbrandLang S) (l := n + 1) ⟨f, hf⟩ xs)

theorem isHerbrandInterpretation_of_funMap {S : ClauseSet L V τ}
    (I : Interpretation L τ (HerbrandUniverse S))
    (h0 : ∀ (c : L.Constants) (hc : OccursFunc S 0 c) (xs : Fin 0 → HerbrandUniverse S),
      I.funMap c xs = Language.Term.func (L := HerbrandLang S) (l := 0) ⟨some c, hc⟩ Fin.elim0)
    (h1 : ∀ {n : ℕ} (f : L.Functions (n + 1)) (hf : OccursFunc S (n + 1) f)
        (xs : Fin (n + 1) → HerbrandUniverse S),
      I.funMap f xs = Language.Term.func (L := HerbrandLang S) (l := n + 1) ⟨f, hf⟩ xs) :
    IsHerbrandInterpretation S I :=
  ⟨h0, h1⟩

/-- Canonical homomorphism `m : H(S) → D` evaluating Herbrand universe terms in `I = ⟨D, A⟩`
(mapping the fresh constant `none` to `d₀ : D` when `S` has no constants, `main.tex:325`). -/
def evalHerbrandTerm {S : ClauseSet L V τ} {D : Type d} (I : Interpretation L τ D) (d₀ : D) :
    HerbrandUniverse S → D
  | .var e => Empty.elim e
  | @Language.Term.func _ _ 0 c _ =>
    match c.val with
    | some c₀ => I.funMap c₀ Fin.elim0
    | none => d₀
  | @Language.Term.func _ _ (_ + 1) f ts =>
    I.funMap f.val fun i => evalHerbrandTerm I d₀ (ts i)

/-- Canonical Herbrand function-symbol interpretation on `HerbrandUniverse S`. -/
noncomputable def herbrandFunMap (S : ClauseSet L V τ) :
    {n : ℕ} → L.Functions n → (Fin n → HerbrandUniverse S) → HerbrandUniverse S
  | 0, f, _ => by
    classical
    exact if hc : OccursFunc S 0 f then
      Language.Term.func (L := HerbrandLang S) (l := 0) ⟨some f, hc⟩ Fin.elim0
    else
      Classical.choice (instNonemptyHerbrandUniverse S)
  | n + 1, f, xs => by
    classical
    exact if hf : OccursFunc S (n + 1) f then
      Language.Term.func (L := HerbrandLang S) (l := n + 1) ⟨f, hf⟩ xs
    else
      Classical.choice (instNonemptyHerbrandUniverse S)

theorem herbrandFunMap_zero (S : ClauseSet L V τ) (c : L.Constants)
    (hc : OccursFunc S 0 c) (xs : Fin 0 → HerbrandUniverse S) :
    herbrandFunMap S c xs =
      Language.Term.func (L := HerbrandLang S) (l := 0) ⟨some c, hc⟩ Fin.elim0 := by
  classical
  simp only [herbrandFunMap, hc, ↓reduceDIte]

theorem herbrandFunMap_succ (S : ClauseSet L V τ) {n : ℕ} (f : L.Functions (n + 1))
    (hf : OccursFunc S (n + 1) f) (xs : Fin (n + 1) → HerbrandUniverse S) :
    herbrandFunMap S f xs =
      Language.Term.func (L := HerbrandLang S) (l := n + 1) ⟨f, hf⟩ xs := by
  classical
  simp only [herbrandFunMap, hf, ↓reduceDIte]

/-- The canonical H-interpretation corresponding to an interpretation `I` over `D` with witness
`d₀ : D` (`main.tex:323-327`). -/
noncomputable def correspondingHerbrandInterp (S : ClauseSet L V τ) {D : Type d}
    (I : Interpretation L τ D) (d₀ : D) : Interpretation L τ (HerbrandUniverse S) where
  funMap := herbrandFunMap S
  relVal r xs := I.relVal r fun i => evalHerbrandTerm I d₀ (xs i)

theorem isHerbrandInterpretation_corresponding (S : ClauseSet L V τ) {D : Type d}
    (I : Interpretation L τ D) (d₀ : D) :
    IsHerbrandInterpretation S (correspondingHerbrandInterp S I d₀) :=
  ⟨fun c hc xs => herbrandFunMap_zero S c hc xs, fun f hf xs => herbrandFunMap_succ S f hf xs⟩

theorem isNonNeutral_corresponding [LinguisticTruthDomain τ] (S : ClauseSet L V τ) {D : Type d}
    {I : Interpretation L τ D} (hnn : I.IsNonNeutral) (d₀ : D) :
    (correspondingHerbrandInterp S I d₀).IsNonNeutral := by
  rw [Interpretation.isNonNeutral_iff] at hnn ⊢
  intro n r xs
  exact hnn r _

/-- Predicate saying all function symbols in term `t` occur in `S`. -/
def TermFuncsIn (S : ClauseSet L V τ) : L.Term V → Prop
  | .var _ => True
  | @Language.Term.func _ _ n f ts => OccursFunc S n f ∧ ∀ i, TermFuncsIn S (ts i)

theorem termFuncsIn_of_mem_clause {S : ClauseSet L V τ} {C : Clause L V τ} (hC : C ∈ S)
    {lit : Literal L V τ} (hlit : lit ∈ C) (i : Fin lit.atom.arity) :
    TermFuncsIn S (lit.atom.args i) := by
  have haux : ∀ (t : L.Term V),
      (∀ (n : ℕ) (f : L.Functions n), TermOccursFunc f t → OccursFunc S n f) →
      TermFuncsIn S t := by
    intro t ht
    induction t with
    | var _ => trivial
    | @func m g ts ih =>
      refine ⟨ht m g (Or.inl ⟨rfl, rfl⟩), fun j => ih j (fun n f hf => ht n f (Or.inr ⟨j, hf⟩))⟩
  exact haux (lit.atom.args i) (fun n f hf => ⟨C, hC, lit, hlit, i, hf⟩)

theorem toTerm_evalTerm_of_termFuncsIn {S : ClauseSet L V τ}
    {HI : Interpretation L τ (HerbrandUniverse S)}
    (hHI : IsHerbrandInterpretation S HI) (σ : V → HerbrandUniverse S)
    {t : L.Term V} (ht : TermFuncsIn S t) :
    (HI.evalTerm σ t).toTerm = t.subst (fun v => (σ v).toTerm) := by
  induction t with
  | var v => simp
  | @func n f ts ih =>
    rcases ht with ⟨hf, hts⟩
    cases n with
    | zero =>
      simp only [Interpretation.evalTerm_func, Language.Term.subst]
      rw [hHI.1 f hf]
      conv_lhs => unfold HerbrandUniverse.toTerm
      dsimp only
      congr 1; funext i; exact Fin.elim0 i
    | succ k =>
      simp only [Interpretation.evalTerm_func, Language.Term.subst]
      rw [hHI.2 f hf]
      conv_lhs => unfold HerbrandUniverse.toTerm
      congr 1; funext i; exact ih i (hts i)

private theorem evalHerbrandTerm_evalTerm {S : ClauseSet L V τ} {D : Type d}
    (I : Interpretation L τ D) (d₀ : D)
    {HI : Interpretation L τ (HerbrandUniverse S)} (hHI : IsHerbrandInterpretation S HI)
    (σ : V → HerbrandUniverse S) {t : L.Term V} (ht : TermFuncsIn S t) :
    evalHerbrandTerm I d₀ (HI.evalTerm σ t) =
      I.evalTerm (fun v => evalHerbrandTerm I d₀ (σ v)) t := by
  induction t with
  | var v => simp
  | @func n f ts ih =>
    rcases ht with ⟨hf, hts⟩
    cases n with
    | zero =>
      simp only [Interpretation.evalTerm_func]
      rw [hHI.1 f hf]
      conv_lhs => unfold evalHerbrandTerm
      have hts0 : (fun i : Fin 0 => I.evalTerm (fun v => evalHerbrandTerm I d₀ (σ v)) (ts i)) =
          Fin.elim0 := funext fun i => Fin.elim0 i
      rw [hts0]
    | succ k =>
      simp only [Interpretation.evalTerm_func]
      rw [hHI.2 f hf]
      conv_lhs => unfold evalHerbrandTerm
      congr 1
      funext i
      exact ih i (hts i)

theorem evalHerbrandTerm_toTerm {S : ClauseSet L V τ} {D : Type d}
    (I : Interpretation L τ D) (d₀ : D) (h : HerbrandUniverse S) :
    I.evalTerm (fun _ => d₀) h.toTerm = evalHerbrandTerm I d₀ h := by
  induction h with
  | var e => exact Empty.elim e
  | @func n f ts ih =>
    cases n with
    | zero =>
      unfold HerbrandUniverse.toTerm evalHerbrandTerm
      rcases f with ⟨fc, hfc⟩
      cases fc with
      | none => simp
      | some c₀ =>
        simp only [Interpretation.evalTerm_func]
        congr 1
        funext i
        exact Fin.elim0 i
    | succ k =>
      conv_lhs => unfold HerbrandUniverse.toTerm
      conv_rhs => unfold evalHerbrandTerm
      simp only [Interpretation.evalTerm_func]
      congr 1
      funext i
      exact ih i

theorem herbrand_evalTerm_toTerm {S : ClauseSet L V τ}
    {HI : Interpretation L τ (HerbrandUniverse S)} (hHI : IsHerbrandInterpretation S HI)
    (h₀ : HerbrandUniverse S) (h : HerbrandUniverse S)
    (hh₀ : ∀ hn : ¬ HasConst S,
      h₀ = Language.Term.func (L := HerbrandLang S) (l := 0) ⟨none, hn⟩ Fin.elim0) :
    HI.evalTerm (fun _ => h₀) h.toTerm = h := by
  induction h with
  | var e => exact Empty.elim e
  | @func n f ts ih =>
    cases n with
    | zero =>
      have hts : ts = Fin.elim0 := funext fun i => Fin.elim0 i
      subst hts
      conv_lhs => unfold HerbrandUniverse.toTerm
      rcases f with ⟨fc, hfc⟩
      cases fc with
      | none => simp [hh₀ hfc]
      | some c₀ =>
        simp only [Interpretation.evalTerm_func]
        exact hHI.1 c₀ hfc _
    | succ k =>
      conv_lhs => unfold HerbrandUniverse.toTerm
      simp only [Interpretation.evalTerm_func]
      rw [hHI.2 f.val f.property]
      congr 1
      funext i
      exact ih i

/-- **Lemma (`lemma:Hsatis`, `main.tex:328-336`)**:
If an interpretation `I` over some domain `D` satisfies a clause set `S`, then any H-interpretation
`HI` corresponding to `I` (via `m = evalHerbrandTerm I d₀`) also satisfies `S`. -/
theorem herbrand_satisfies_of_satisfies [LinguisticTruthDomain τ] {S : ClauseSet L V τ}
    {D : Type d} {I : Interpretation L τ D} (hI : SatisfiesClauseSet I S) (d₀ : D)
    {HI : Interpretation L τ (HerbrandUniverse S)} (hHI : IsHerbrandInterpretation S HI)
    (hcorr : ∀ {n : ℕ} (r : L.Relations n) (xs : Fin n → HerbrandUniverse S),
      HI.relVal r xs = I.relVal r fun i => evalHerbrandTerm I d₀ (xs i)) :
    SatisfiesClauseSet HI S := by
  rw [satisfiesClauseSet_iff] at hI ⊢
  intro C hC
  rw [satisfiesClause_iff]
  intro σ
  have heq : HI.evalClause σ C = I.evalClause (fun v => evalHerbrandTerm I d₀ (σ v)) C := by
    rw [evalClause_eq_sup, evalClause_eq_sup]
    refine Finset.sup_congr rfl fun lit hlit => ?_
    rw [evalLiteral_eq, evalLiteral_eq, evalAtom_eq, evalAtom_eq, hcorr]
    congr 2
    funext i
    exact evalHerbrandTerm_evalTerm I d₀ hHI σ (termFuncsIn_of_mem_clause hC hlit i)
  rw [heq]
  exact (satisfiesClause_iff.mp (hI C hC)) _

/-- Non-neutral variant of Lemma `lemma:Hsatis` (`main.tex:328-336`): preserves `IsNonNeutral`. -/
theorem herbrand_satisfies_of_satisfies_nonNeutral [LinguisticTruthDomain τ] {S : ClauseSet L V τ}
    {D : Type d} {I : Interpretation L τ D} (hnn : I.IsNonNeutral) (hI : SatisfiesClauseSet I S)
    (d₀ : D) :
    let HI := correspondingHerbrandInterp S I d₀
    IsHerbrandInterpretation S HI ∧ HI.IsNonNeutral ∧ SatisfiesClauseSet HI S :=
  ⟨isHerbrandInterpretation_corresponding S I d₀,
    isNonNeutral_corresponding S hnn d₀,
    herbrand_satisfies_of_satisfies hI d₀ (isHerbrandInterpretation_corresponding S I d₀)
      (fun _ _ => rfl)⟩

/-- Lift a Herbrand interpretation on `HerbrandUniverse S` to `ULift (HerbrandUniverse S)`. -/
private def liftHerbrandInterp {S : ClauseSet L V τ}
    (HI : Interpretation L τ (HerbrandUniverse S)) :
    Interpretation L τ (ULift.{max v w, u} (HerbrandUniverse S)) where
  funMap f xs := ULift.up (HI.funMap f fun i => (xs i).down)
  relVal r xs := HI.relVal r fun i => (xs i).down

private theorem liftHerbrandInterp_satisfies [LinguisticTruthDomain τ] {S : ClauseSet L V τ}
    {HI : Interpretation L τ (HerbrandUniverse S)} (hHI : SatisfiesClauseSet HI S) :
    SatisfiesClauseSet (liftHerbrandInterp HI) S := by
  rw [satisfiesClauseSet_iff] at hHI ⊢
  intro C hC
  rw [satisfiesClause_iff]
  intro ρ
  have hterm : ∀ t : L.Term V,
      ((liftHerbrandInterp HI).evalTerm ρ t).down = HI.evalTerm (fun v => (ρ v).down) t := by
    intro t
    induction t with
    | var v => simp
    | func f ts ih =>
      simp only [Interpretation.evalTerm_func]
      change HI.funMap f (fun i => ((liftHerbrandInterp HI).evalTerm ρ (ts i)).down) = _
      congr 1; funext i; exact ih i
  have hcl : (liftHerbrandInterp HI).evalClause ρ C = HI.evalClause (fun v => (ρ v).down) C := by
    rw [evalClause_eq_sup, evalClause_eq_sup]
    refine Finset.sup_congr rfl fun lit _ => ?_
    rw [evalLiteral_eq, evalLiteral_eq, evalAtom_eq, evalAtom_eq]
    change evalLitVal (HI.relVal lit.atom.rel
      (fun i => ((liftHerbrandInterp HI).evalTerm ρ (lit.atom.args i)).down)) lit.val = _
    congr 2; funext i; exact hterm (lit.atom.args i)
  rw [hcl]
  exact (satisfiesClause_iff.mp (hHI C hC)) _

/-- **Theorem (`theo:Hunsatis`, `main.tex:337-345`)**:
A clause set `S` is unsatisfiable iff `S` is falsified by every H-interpretation of `S`. -/
theorem unsatisfiable_iff_all_herbrand_falsify [LinguisticTruthDomain τ] (S : ClauseSet L V τ) :
    UnsatisfiableClauseSet S ↔
      ∀ HI : Interpretation L τ (HerbrandUniverse S),
        IsHerbrandInterpretation S HI → ¬ SatisfiesClauseSet HI S := by
  rw [unsatisfiableClauseSet_iff, satisfiableClauseSet_iff]
  constructor
  · intro hunsat HI _ hsat
    exact hunsat ⟨ULift.{max v w, u} (HerbrandUniverse S),
      ⟨ULift.up (Classical.choice (instNonemptyHerbrandUniverse S))⟩,
      liftHerbrandInterp HI, liftHerbrandInterp_satisfies hsat⟩
  · rintro hall ⟨D, ⟨d₀⟩, I, hsat⟩
    exact hall (correspondingHerbrandInterp S I d₀)
      (isHerbrandInterpretation_corresponding S I d₀)
      (herbrand_satisfies_of_satisfies hsat d₀ (isHerbrandInterpretation_corresponding S I d₀)
        (fun _ _ => rfl))

/-- Non-neutral version of **Theorem `theo:Hunsatis`** (`main.tex:337-345`). -/
theorem unsatisfiableNonNeutral_iff_all_herbrand_falsify [LinguisticTruthDomain τ]
    (S : ClauseSet L V τ) :
    UnsatisfiableClauseSetNonNeutral S ↔
      ∀ HI : Interpretation L τ (HerbrandUniverse S),
        IsHerbrandInterpretation S HI → HI.IsNonNeutral → ¬ SatisfiesClauseSet HI S := by
  rw [unsatisfiableClauseSetNonNeutral_iff, satisfiableClauseSetNonNeutral_iff]
  constructor
  · intro hunsat HI _ hnn hsat
    have hnn' : (liftHerbrandInterp HI).IsNonNeutral := by
      rw [Interpretation.isNonNeutral_iff] at hnn ⊢
      intro n r xs; exact hnn r _
    exact hunsat ⟨ULift.{max v w, u} (HerbrandUniverse S),
      ⟨ULift.up (Classical.choice (instNonemptyHerbrandUniverse S))⟩,
      liftHerbrandInterp HI, hnn', liftHerbrandInterp_satisfies hsat⟩
  · rintro hall ⟨D, ⟨d₀⟩, I, hnn, hsat⟩
    rcases herbrand_satisfies_of_satisfies_nonNeutral hnn hsat d₀ with ⟨hH, hHnn, hHsat⟩
    exact hall _ hH hHnn hHsat

end HerbrandDefs

/-! ### Countability of the Herbrand Universe and Herbrand Base -/

section Countability

variable {L : Language.{u, v}} {V : Type w} {τ : Type t}

private def termFuncList : L.Term V → List (Σ n, L.Functions n)
  | .var _ => []
  | @Language.Term.func _ _ n f ts =>
    ⟨n, f⟩ :: (List.finRange n).flatMap (fun i => termFuncList (ts i))

private theorem mem_termFuncList_iff {n : ℕ} {f : L.Functions n} {t : L.Term V} :
    (⟨n, f⟩ : Σ m, L.Functions m) ∈ termFuncList t ↔ TermOccursFunc f t := by
  induction t with
  | var _ => simp [termFuncList, TermOccursFunc]
  | @func m g ts ih =>
    simp only [termFuncList, List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and,
      TermOccursFunc, ih]
    constructor
    · rintro (heq | h)
      · cases heq; exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr h
    · rintro (⟨rfl, rfl⟩ | h)
      · exact Or.inl rfl
      · exact Or.inr h

private theorem countable_herbrandLevel {S : ClauseSet L V τ}
    (hF : ∀ n, Countable ((HerbrandLang S).Functions n)) :
    ∀ i : ℕ, Countable (HerbrandLevel S i) := by
  intro i
  induction i with
  | zero =>
    have : Countable (HerbrandConst S) := hF 0
    refine Function.Injective.countable (f := fun (x : HerbrandLevel S 0) =>
      match x.val with
      | .var e => Empty.elim e
      | @Language.Term.func _ _ 0 c _ => c
      | @Language.Term.func _ _ (_ + 1) _ _ => Classical.choice (instNonemptyHerbrandConst S)) ?_
    rintro ⟨a, ha⟩ ⟨b, hb⟩ heq
    rcases (mem_herbrandLevel_zero_iff S a).mp ha with ⟨ca, rfl⟩
    rcases (mem_herbrandLevel_zero_iff S b).mp hb with ⟨cb, rfl⟩
    simp only at heq
    subst heq
    rfl
  | succ i ih =>
    have : Countable (HerbrandLevel S i) := ih
    have : ∀ n, Countable ((HerbrandLang S).Functions (n + 1)) := fun n => hF (n + 1)
    let g : HerbrandLevel S i ⊕
        (Σ n : ℕ, (HerbrandLang S).Functions (n + 1) × (Fin (n + 1) → HerbrandLevel S i)) →
        HerbrandLevel S (i + 1) :=
      fun s => match s with
      | .inl x => ⟨x.val, (mem_herbrandLevel_succ_iff S i x.val).mpr (Or.inl x.property)⟩
      | .inr ⟨n, f, ts⟩ =>
        ⟨Language.Term.func f (fun j => (ts j).val),
          (mem_herbrandLevel_succ_iff S i _).mpr (Or.inr ⟨n, f, fun j => (ts j).val,
            fun j => (ts j).property, rfl⟩)⟩
    have hsurj : Function.Surjective g := by
      rintro ⟨h, hh⟩
      rcases (mem_herbrandLevel_succ_iff S i h).mp hh with h1 | ⟨n, f, ts, hts, rfl⟩
      · exact ⟨.inl ⟨h, h1⟩, rfl⟩
      · exact ⟨.inr ⟨n, f, fun j => ⟨ts j, hts j⟩⟩, rfl⟩
    exact hsurj.countable

private theorem countable_herbrandAtom_of_countable_symbols {S : ClauseSet L V τ}
    (hF : ∀ n, Countable ((HerbrandLang S).Functions n))
    (hR : ∀ n, Countable ((HerbrandLang S).Relations n)) :
    Countable (HerbrandAtom S) := by
  have : Countable (HerbrandUniverse S) := by
    have : ∀ i, Countable (HerbrandLevel S i) := countable_herbrandLevel hF
    exact (show Function.Surjective (fun x : Σ i : ℕ, HerbrandLevel S i => x.2.val) from
      fun h => ⟨⟨termDepth h, h, show termDepth h ≤ termDepth h from le_refl _⟩, rfl⟩).countable
  have : Countable (Σ n, (HerbrandLang S).Relations n × (Fin n → HerbrandUniverse S)) :=
    inferInstance
  exact Function.Injective.countable
    (f := fun A : HerbrandAtom S =>
      (⟨A.arity, A.rel, A.args⟩ :
        Σ n, (HerbrandLang S).Relations n × (Fin n → HerbrandUniverse S)))
    (by
      rintro ⟨n₁, r₁, a₁⟩ ⟨n₂, r₂, a₂⟩ heq
      simp only [Sigma.mk.inj_iff] at heq
      rcases heq with ⟨rfl, hp⟩
      have hp' := eq_of_heq hp
      cases hp'
      rfl)

/-- If the clause set `S` is countable (in particular, if `S` is finite), then its Herbrand base
`A(S)` is countable. -/
theorem countable_herbrandAtom_of_countable_clauseSet {S : ClauseSet L V τ} [Countable S] :
    Countable (HerbrandAtom S) := by
  classical
  have hF_sigma : Countable { p : Σ n, L.Functions n // OccursFunc S p.1 p.2 } := by
    have hset : { p : Σ n, L.Functions n | OccursFunc S p.1 p.2 } =
        ⋃ (C : S), ⋃ (lit : C.val), ⋃ (i : Fin lit.val.atom.arity),
          { p | p ∈ termFuncList (lit.val.atom.args i) } := by
      ext ⟨n, f⟩
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists, mem_termFuncList_iff,
        OccursFunc]
      exact ⟨fun ⟨C, hC, lit, hlit, i, hi⟩ => ⟨C, hC, lit, hlit, i, hi⟩,
        fun ⟨C, hC, lit, hlit, i, hi⟩ => ⟨C, hC, lit, hlit, i, hi⟩⟩
    have hc : Set.Countable { p : Σ n, L.Functions n | OccursFunc S p.1 p.2 } := by
      rw [hset]
      refine Set.countable_iUnion fun C => Set.countable_iUnion fun lit =>
        Set.countable_iUnion fun i => (List.finite_toSet _).countable
    exact hc.to_subtype
  have hR_sigma : Countable { p : Σ n, L.Relations n // OccursRel S p.1 p.2 } := by
    have hset : { p : Σ n, L.Relations n | OccursRel S p.1 p.2 } =
        ⋃ (C : S), ⋃ (lit : C.val), { ⟨lit.val.atom.arity, lit.val.atom.rel⟩ } := by
      ext ⟨n, r⟩
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists, Set.mem_singleton_iff,
        OccursRel]
      constructor
      · rintro ⟨C, hC, lit, hlit, h1, h2⟩
        cases h1; simp only at h2; subst h2; exact ⟨C, hC, lit, hlit, rfl⟩
      · rintro ⟨C, hC, lit, hlit, heq⟩
        simp only [Sigma.mk.inj_iff] at heq
        rcases heq with ⟨h1, h2⟩
        cases h1; exact ⟨C, hC, lit, hlit, rfl, (eq_of_heq h2).symm⟩
    have hc : Set.Countable { p : Σ n, L.Relations n | OccursRel S p.1 p.2 } := by
      rw [hset]
      refine Set.countable_iUnion fun C => Set.countable_iUnion fun lit =>
        (Set.finite_singleton _).countable
    exact hc.to_subtype
  have hF : ∀ n, Countable ((HerbrandLang S).Functions n) := by
    intro n
    cases n with
    | zero =>
      refine Function.Injective.countable
        (f := fun (c : HerbrandConst S) =>
          match c with
          | ⟨none, _⟩ => (none : Option { p : Σ m, L.Functions m // OccursFunc S p.1 p.2 })
          | ⟨some c₀, hc₀⟩ => some ⟨⟨0, c₀⟩, hc₀⟩) ?_
      rintro ⟨a, ha⟩ ⟨b, hb⟩ heq
      cases a <;> cases b <;> simp only at heq
      · rfl
      · cases heq
      · cases heq
      · simp only [Option.some.injEq, Subtype.mk.injEq, Sigma.mk.inj_iff, heq_eq_eq,
          true_and] at heq
        subst heq; rfl
    | succ k =>
      exact Function.Injective.countable
        (f := fun (f : { f : L.Functions (k + 1) // OccursFunc S (k + 1) f }) =>
          (⟨⟨k + 1, f.val⟩, f.property⟩ : { p : Σ m, L.Functions m // OccursFunc S p.1 p.2 }))
        (by
          rintro ⟨a, _⟩ ⟨b, _⟩ heq
          simp only [Subtype.mk.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at heq
          subst heq; rfl)
  have hR : ∀ n, Countable ((HerbrandLang S).Relations n) := fun n =>
    Function.Injective.countable
      (f := fun (r : (HerbrandLang S).Relations n) =>
        (⟨⟨n, r.val⟩, r.property⟩ : { p : Σ m, L.Relations m // OccursRel S p.1 p.2 }))
      (by
        rintro ⟨a, _⟩ ⟨b, _⟩ heq
        simp only [Subtype.mk.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at heq
        subst heq; rfl)
  exact countable_herbrandAtom_of_countable_symbols hF hR

/-- If the ambient language `L` has countable symbols, then `HerbrandAtom S` is countable for any
clause set `S`. -/
theorem countable_herbrandAtom_of_countable_lang (S : ClauseSet L V τ)
    [Countable L.Symbols] : Countable (HerbrandAtom S) := by
  have hFn : ∀ n, Countable (L.Functions n) := fun n =>
    Function.Injective.countable
      (f := fun f : L.Functions n => (Sum.inl ⟨n, f⟩ : L.Symbols))
      (fun a b h => by
        simp only [Sum.inl.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at h
        exact h)
  have hRn : ∀ n, Countable (L.Relations n) := fun n =>
    Function.Injective.countable
      (f := fun r : L.Relations n => (Sum.inr ⟨n, r⟩ : L.Symbols))
      (fun a b h => by
        simp only [Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at h
        exact h)
  have hF : ∀ n, Countable ((HerbrandLang S).Functions n) := by
    intro n
    cases n with
    | zero => have := hFn 0; exact Subtype.countable
    | succ k => have := hFn (k + 1); exact Subtype.countable
  have hR : ∀ n, Countable ((HerbrandLang S).Relations n) := fun n => by
    have := hRn n; exact Subtype.countable
  exact countable_herbrandAtom_of_countable_symbols hF hR

end Countability

end Papers.arxiv_1403_6237
