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

public import Mathlib.Order.BooleanAlgebra.Set
public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.Disjoint
public import Mathlib.Order.Lattice

import Mathlib.Data.List.Induction
import Mathlib.Data.Set.Disjoint
import Mathlib.Tactic.Cases

/-!
# Linear Symmetrical Hedge Algebras and Linguistic Truth Domains

This module formalizes Section 2 (`sec:HA`, `main.tex:57-175`) of Nguyen, Vu, Doan, and Tran,
*Resolution in Linguistic First Order Logic based on Linear Symmetrical Hedge Algebra*
(`arXiv:1403.6237`):

## Main definitions

- `HedgeAlgebra`: abstract Ho–Wechler hedge algebra `AX = (X, G, H, ≤)` (`main.tex:60-100`).
- `LinSymHedgeAlgebra`: linear symmetrical hedge algebra (`main.tex:112-114`) with primary
  generators `c⁻ < c⁺` and linearly ordered hedge subsets `H⁺`, `H⁻`.
- `FreeLinSymHedgeAlgebra`: free linear symmetrical hedge algebra (`main.tex:115-118`) with
  unique canonical representations and an order-reversing contradictory map `x ↦ x̄`.
- `TruthDomain`: extended linguistic truth domain `X̄ = X ∪ {⊥, W, ⊤}` (`defi:truth_domain`,
  `main.tex:119-122`).
- `LinguisticTruthDomain`: linguistic truth domain equipped with Gödel conjunction (`⊓`),
  disjunction (`⊔`), involutive order-reversing negation (`lneg`), and implication (`limp`)
  (`logical_connections`, `main.tex:144-152`).

## Main results

- `HedgeAlgebra.canonical_rep_compare`: Ho–Wechler comparison theorem for canonical representations
  (Proposition at `main.tex:101-108`).
- `LinSymHedgeAlgebra.truthDomainLinearOrder`: linear ordering of the extended truth domain
  `X̄` (Proposition at `main.tex:124-126`).
- `LinguisticTruthDomain.connective_properties`, `LinguisticTruthDomain.lneg_lt_lneg_iff`,
  `LinguisticTruthDomain.lneg_top`: order-reversing negation and Gödel connective properties
  (`pros:property_connection`, `main.tex:154-174`).
-/

public section

namespace Papers.arxiv_1403_6237

universe u v

/-! ### Hedge Algebras and Canonical Representations -/

/-- Apply an optional hedge to a term (`none` acts as the identity hedge `I`). -/
def applyOptHedge {X : Type u} {H : Type v} (act : H → X → X) : Option H → X → X
  | none, x => x
  | some h, x => act h x

@[simp]
theorem applyOptHedge_none {X : Type u} {H : Type v} (act : H → X → X) (x : X) :
    applyOptHedge act none x = x := by
  unfold applyOptHedge; rfl

@[simp]
theorem applyOptHedge_some {X : Type u} {H : Type v} (act : H → X → X) (h : H) (x : X) :
    applyOptHedge act (some h) x = act h x := by
  unfold applyOptHedge; rfl

/-- Apply a bottom-up list of hedges `[h₁, ..., hₙ]` to `u`, computing `hₙ (... (h₁ u))`. -/
def applyHedges {X : Type u} {H : Type v} (act : H → X → X) : List H → X → X
  | [], u => u
  | h :: hs, u => applyHedges act hs (act h u)

@[simp]
theorem applyHedges_nil {X : Type u} {H : Type v} (act : H → X → X) (u : X) :
    applyHedges act [] u = u := by
  unfold applyHedges; rfl

@[simp]
theorem applyHedges_cons {X : Type u} {H : Type v} (act : H → X → X) (h : H) (hs : List H)
    (u : X) : applyHedges act (h :: hs) u = applyHedges act hs (act h u) := by
  conv_lhs => unfold applyHedges

/-- The set `H*(u)` of terms generated from `u` by applying finite strings of hedges. -/
def GeneratedFrom {X : Type u} {H : Type v} (act : H → X → X) (u : X) : Set X :=
  { x | ∃ hs : List H, applyHedges act hs u = x }

theorem mem_generatedFrom_iff {X : Type u} {H : Type v} {act : H → X → X} {u x : X} :
    x ∈ GeneratedFrom act u ↔ ∃ hs : List H, applyHedges act hs u = x := Iff.rfl

/-- Two terms `u` and `v` are independent iff neither is generated from the other. -/
def Independent {X : Type u} {H : Type v} (act : H → X → X) (u v : X) : Prop :=
  u ∉ GeneratedFrom act v ∧ v ∉ GeneratedFrom act u

theorem independent_iff {X : Type u} {H : Type v} {act : H → X → X} {u v : X} :
    Independent act u v ↔ u ∉ GeneratedFrom act v ∧ v ∉ GeneratedFrom act u := Iff.rfl

/-- Two elements of a partial order are incomparable iff neither is `≤` the other. -/
def Incomparable {X : Type u} [LE X] (u v : X) : Prop :=
  ¬ u ≤ v ∧ ¬ v ≤ u

theorem incomparable_iff {X : Type u} [LE X] {u v : X} :
    Incomparable u v ↔ ¬ u ≤ v ∧ ¬ v ≤ u := Iff.rfl

/-- Hedge `k` is positive with respect to `h` (`main.tex:71`). -/
def IsPositiveWrt {X : Type u} {H : Type v} [LE X] (act : H → X → X) (k h : H) : Prop :=
  ∀ x : X, (x ≤ act h x → act h x ≤ act k (act h x)) ∧
    (act h x ≤ x → act k (act h x) ≤ act h x)

theorem isPositiveWrt_iff {X : Type u} {H : Type v} [LE X] {act : H → X → X} {k h : H} :
    IsPositiveWrt act k h ↔
      ∀ x : X, (x ≤ act h x → act h x ≤ act k (act h x)) ∧
        (act h x ≤ x → act k (act h x) ≤ act h x) := Iff.rfl

/-- Hedge `k` is negative with respect to `h` (`main.tex:71`). -/
def IsNegativeWrt {X : Type u} {H : Type v} [LE X] (act : H → X → X) (k h : H) : Prop :=
  ∀ x : X, (x ≤ act h x → act k (act h x) ≤ act h x) ∧
    (act h x ≤ x → act h x ≤ act k (act h x))

theorem isNegativeWrt_iff {X : Type u} {H : Type v} [LE X] {act : H → X → X} {k h : H} :
    IsNegativeWrt act k h ↔
      ∀ x : X, (x ≤ act h x → act k (act h x) ≤ act h x) ∧
        (act h x ≤ x → act h x ≤ act k (act h x)) := Iff.rfl

/-- Hedges `h` and `k` are converse (`main.tex:72`). -/
def IsConverse {X : Type u} {H : Type v} [LE X] (act : H → X → X) (h k : H) : Prop :=
  ∀ x : X, act h x ≤ x ↔ x ≤ act k x

theorem isConverse_iff {X : Type u} {H : Type v} [LE X] {act : H → X → X} {h k : H} :
    IsConverse act h k ↔ ∀ x : X, act h x ≤ x ↔ x ≤ act k x := Iff.rfl

/-- Hedges `h` and `k` are compatible (`main.tex:72`). -/
def IsCompatible {X : Type u} {H : Type v} [LE X] (act : H → X → X) (h k : H) : Prop :=
  ∀ x : X, x ≤ act h x ↔ x ≤ act k x

/-- Hedge `h` modifies terms at least as strongly as `k` (`main.tex:72`). -/
def ModifiesStronger {X : Type u} {H : Type v} [LE X] (act : H → X → X) (h k : H) : Prop :=
  ∀ x : X, (x ≤ act k x ∧ act k x ≤ act h x) ∨ (act h x ≤ act k x ∧ act k x ≤ x)

theorem modifiesStronger_iff {X : Type u} {H : Type v} [LE X] {act : H → X → X} {h k : H} :
    ModifiesStronger act h k ↔
      ∀ x : X, (x ≤ act k x ∧ act k x ≤ act h x) ∨ (act h x ≤ act k x ∧ act k x ≤ x) := Iff.rfl

/-- An abstract Ho–Wechler hedge algebra `AX = (X, G, H, ≤)` (`main.tex:60-100`). -/
structure HedgeAlgebra (X : Type u) (H : Type v) [PartialOrder X] where
  /-- Set of primary generator terms `G ⊆ X`. -/
  gen : Set X
  /-- Unary hedge action `H → X → X`. -/
  act : H → X → X
  /-- Every term in `X` is generated from some generator in `G` by a finite string of hedges. -/
  generated : ∀ x : X, ∃ c ∈ gen, x ∈ GeneratedFrom act c
  /-- Every hedge either strengthens or weakens each term (`main.tex:64`). -/
  act_comparable : ∀ (h : H) (x : X), act h x ≤ x ∨ x ≤ act h x
  /-- Every hedge is either positive or negative with respect to any hedge (`main.tex:71`). -/
  pos_or_neg : ∀ k h : H, IsPositiveWrt act k h ∨ IsNegativeWrt act k h
  /-- Independent terms have disjoint hedge orbits. -/
  indep_disjoint : ∀ {u v x : X}, Independent act u v →
    x ∈ GeneratedFrom act u → x ∉ GeneratedFrom act v
  /-- Independent incomparable terms have pairwise incomparable orbits. -/
  indep_incomp : ∀ {u v x y : X}, Independent act u v → Incomparable u v →
    x ∈ GeneratedFrom act u → y ∈ GeneratedFrom act v → Incomparable x y
  /-- A non-fixed term `x` cannot be regenerated from `h x`. -/
  not_mem_of_ne : ∀ {h : H} {x : X}, act h x ≠ x → x ∉ GeneratedFrom act (act h x)
  /-- Fixed points of one hedge are fixed by all hedges. -/
  fixed_all : ∀ {h : H} {x : X}, act h x = x → ∀ k : H, act k x = x
  /-- Distinct hedges preserve ordering under optional further hedge application. -/
  mono_of_ne_hedge : ∀ {h k : H} {x : X}, h ≠ k → act h x ≤ act k x →
    ∀ h' k' : Option H, applyOptHedge act h' (act h x) ≤ applyOptHedge act k' (act k x)
  /-- Distinct hedge images of the same term are independent. -/
  indep_of_ne_act : ∀ {h k : H} {x : X}, act h x ≠ act k x → Independent act (act h x) (act k x)
  /-- Semantic inheritance from below. -/
  le_act_of_not_mem : ∀ {u v : X}, u ∉ GeneratedFrom act v → u ≤ v → ∀ h : H, u ≤ act h v
  /-- Semantic inheritance from above. -/
  act_le_of_not_mem : ∀ {u v : X}, u ∉ GeneratedFrom act v → v ≤ u → ∀ h : H, act h v ≤ u

namespace HedgeAlgebra

variable {X : Type u} {H : Type v} [PartialOrder X] (AX : HedgeAlgebra X H)

/-- The suffix `x_{u|j}` of length `j` of a hedge representation `hs` over `u` (`main.tex:100`). -/
def suffix (hs : List H) (u : X) (j : ℕ) : X :=
  applyHedges AX.act (hs.take j) u

/-- A hedge string `hs` is a canonical representation of `x` w.r.t. `u` (`main.tex:100`). -/
def IsCanonicalRep (hs : List H) (u x : X) : Prop :=
  applyHedges AX.act hs u = x ∧
    ∀ (i : ℕ) (hi : i < hs.length), AX.act hs[i] (AX.suffix hs u i) ≠ AX.suffix hs u i

theorem applyHedges_append (hs₁ hs₂ : List H) (u : X) :
    applyHedges AX.act (hs₁ ++ hs₂) u = applyHedges AX.act hs₂ (applyHedges AX.act hs₁ u) := by
  induction hs₁ generalizing u with
  | nil => rfl
  | cons h t ih => exact ih (AX.act h u)

theorem mem_generatedFrom_self (u : X) : u ∈ GeneratedFrom AX.act u :=
  ⟨[], rfl⟩

theorem mem_generatedFrom_trans {u v w : X}
    (hv : v ∈ GeneratedFrom AX.act u) (hw : w ∈ GeneratedFrom AX.act v) :
    w ∈ GeneratedFrom AX.act u := by
  rcases hv with ⟨hs₁, rfl⟩
  rcases hw with ⟨hs₂, rfl⟩
  exact ⟨hs₁ ++ hs₂, AX.applyHedges_append hs₁ hs₂ u⟩

theorem suffix_zero (hs : List H) (u : X) : AX.suffix hs u 0 = u := by
  unfold suffix
  rfl

theorem suffix_of_ge {hs : List H} {u : X} {j : ℕ} (hj : hs.length ≤ j) :
    AX.suffix hs u j = applyHedges AX.act hs u := by
  unfold suffix
  rw [List.take_of_length_le hj]

theorem suffix_succ {hs : List H} {u : X} {i : ℕ} (hi : i < hs.length) :
    AX.suffix hs u (i + 1) = AX.act hs[i] (AX.suffix hs u i) := by
  unfold suffix
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    AX.applyHedges_append]
  rfl

theorem applyHedges_eq_suffix_drop (hs : List H) (u : X) (j : ℕ) :
    applyHedges AX.act hs u = applyHedges AX.act (hs.drop j) (AX.suffix hs u j) := by
  unfold suffix
  rw [← AX.applyHedges_append, List.take_append_drop]

theorem suffix_mem_generatedFrom_drop (hs : List H) (u : X) (j : ℕ) :
    applyHedges AX.act hs u ∈ GeneratedFrom AX.act (AX.suffix hs u j) :=
  ⟨hs.drop j, (AX.applyHedges_eq_suffix_drop hs u j).symm⟩

/-- Checking only the outermost step suffices for canonicity (`main.tex:100`). -/
theorem isCanonicalRep_iff_outermost {hs : List H} {u x : X} :
    AX.IsCanonicalRep hs u x ↔
      applyHedges AX.act hs u = x ∧
        (∀ (_ : 0 < hs.length),
          AX.act hs[hs.length - 1] (AX.suffix hs u (hs.length - 1)) ≠
            AX.suffix hs u (hs.length - 1)) := by
  constructor
  · rintro ⟨hx, hcan⟩
    exact ⟨hx, fun hpos => hcan (hs.length - 1) (Nat.sub_lt hpos Nat.zero_lt_one)⟩
  · rintro ⟨hx, hlast⟩
    refine ⟨hx, fun i hi hfix => ?_⟩
    have hpos : 0 < hs.length := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
    have hconst : ∀ k, i ≤ k → k ≤ hs.length → AX.suffix hs u k = AX.suffix hs u i := by
      intro k hik hk
      induction k, hik using Nat.le_induction with
      | base => rfl
      | succ m him ih =>
        have hm : m < hs.length := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hk
        rw [AX.suffix_succ hm, ih (Nat.le_of_lt hm)]
        exact AX.fixed_all hfix hs[m]
    have hsub : hs.length - 1 < hs.length := Nat.sub_lt hpos Nat.zero_lt_one
    have hle : i ≤ hs.length - 1 := Nat.le_sub_one_of_lt hi
    have h1 := hconst (hs.length - 1) hle (Nat.le_of_lt hsub)
    have h2 := hconst hs.length (Nat.le_of_lt hi) (le_refl _)
    have h3 : AX.suffix hs u hs.length =
        AX.act hs[hs.length - 1] (AX.suffix hs u (hs.length - 1)) := by
      have hlen : hs.length - 1 + 1 = hs.length := Nat.sub_add_cancel hpos
      conv_lhs => rw [← hlen]
      exact AX.suffix_succ hsub
    exact hlast hpos (by rw [← h3, h2, h1])

/-- Every generated term admits a canonical representation with respect to its generator. -/
theorem exists_canonicalRep {u x : X} (hx : x ∈ GeneratedFrom AX.act u) :
    ∃ hs : List H, AX.IsCanonicalRep hs u x := by
  rcases hx with ⟨hs, rfl⟩
  classical
  have haux : ∀ n (ks : List H), ks.length = n →
      ∃ hs' : List H, AX.IsCanonicalRep hs' u (applyHedges AX.act ks u) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro ks hlen
      by_cases hcan : ∀ (i : ℕ) (hi : i < ks.length),
          AX.act ks[i] (AX.suffix ks u i) ≠ AX.suffix ks u i
      · exact ⟨ks, rfl, hcan⟩
      · push Not at hcan
        rcases hcan with ⟨i, hi, hfix⟩
        have hconst : ∀ k, i ≤ k → k ≤ ks.length → AX.suffix ks u k = AX.suffix ks u i := by
          intro k hik hk
          induction k, hik using Nat.le_induction with
          | base => rfl
          | succ m him ihk =>
            have hm : m < ks.length := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hk
            rw [AX.suffix_succ hm, ihk (Nat.le_of_lt hm)]
            exact AX.fixed_all hfix ks[m]
        have heq : applyHedges AX.act (ks.take i) u = applyHedges AX.act ks u := by
          rw [← AX.suffix_of_ge (le_refl ks.length)]
          exact (hconst ks.length (Nat.le_of_lt hi) (le_refl _)).symm
        rw [← heq]
        have hlt : (ks.take i).length < n := by
          rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi), ← hlen]
          exact hi
        exact ih _ hlt (ks.take i) rfl
  exact haux hs.length hs rfl

theorem le_of_not_mem_generatedFrom {u v x : X}
    (hnot : u ∉ GeneratedFrom AX.act v) (huv : u ≤ v) (hx : x ∈ GeneratedFrom AX.act v) :
    u ≤ x := by
  rcases hx with ⟨hs, rfl⟩
  induction hs generalizing v with
  | nil => exact huv
  | cons h t ih =>
    have hnot' : u ∉ GeneratedFrom AX.act (AX.act h v) := fun hu =>
      hnot (AX.mem_generatedFrom_trans ⟨[h], rfl⟩ hu)
    exact ih hnot' (AX.le_act_of_not_mem hnot huv h)

theorem ge_of_not_mem_generatedFrom {u v x : X}
    (hnot : u ∉ GeneratedFrom AX.act v) (hvu : v ≤ u) (hx : x ∈ GeneratedFrom AX.act v) :
    x ≤ u := by
  rcases hx with ⟨hs, rfl⟩
  induction hs generalizing v with
  | nil => exact hvu
  | cons h t ih =>
    have hnot' : u ∉ GeneratedFrom AX.act (AX.act h v) := fun hu =>
      hnot (AX.mem_generatedFrom_trans ⟨[h], rfl⟩ hu)
    exact ih hnot' (AX.act_le_of_not_mem hnot hvu h)

theorem lt_of_indep_lt {u v x y : X}
    (hind : Independent AX.act u v) (huv : u < v)
    (hx : x ∈ GeneratedFrom AX.act u) (hy : y ∈ GeneratedFrom AX.act v) :
    x < y := by
  have huy : u ≤ y := AX.le_of_not_mem_generatedFrom hind.1 (le_of_lt huv) hy
  have hy_not : y ∉ GeneratedFrom AX.act u :=
    AX.indep_disjoint ⟨hind.2, hind.1⟩ hy
  have hxy : x ≤ y := AX.ge_of_not_mem_generatedFrom hy_not huy hx
  have hne : x ≠ y := by
    intro heq
    subst heq
    exact hy_not hx
  exact lt_of_le_of_ne hxy hne

/-- First index where two hedge lists differ (at most `min hs.length ks.length`). -/
private def firstDiffIdx [DecidableEq H] : List H → List H → ℕ
  | [], _ => 0
  | _, [] => 0
  | h :: hs, k :: ks => if h = k then firstDiffIdx hs ks + 1 else 0

private theorem firstDiffIdx_le_left [DecidableEq H] (hs ks : List H) :
    firstDiffIdx hs ks ≤ hs.length := by
  induction hs generalizing ks with
  | nil => simp [firstDiffIdx]
  | cons h t ih =>
    cases ks with
    | nil => simp [firstDiffIdx]
    | cons k r =>
      unfold firstDiffIdx
      split
      · exact Nat.succ_le_succ (ih r)
      · exact Nat.zero_le _

private theorem firstDiffIdx_le_right [DecidableEq H] (hs ks : List H) :
    firstDiffIdx hs ks ≤ ks.length := by
  induction hs generalizing ks with
  | nil => simp [firstDiffIdx]
  | cons h t ih =>
    cases ks with
    | nil => simp [firstDiffIdx]
    | cons k r =>
      unfold firstDiffIdx
      split
      · exact Nat.succ_le_succ (ih r)
      · exact Nat.zero_le _

private theorem firstDiffIdx_eq_prefix [DecidableEq H] (hs ks : List H) {i : ℕ}
    (hi : i < firstDiffIdx hs ks) : hs[i]? = ks[i]? := by
  induction hs generalizing ks i with
  | nil => simp [firstDiffIdx] at hi
  | cons h t ih =>
    cases ks with
    | nil => simp [firstDiffIdx] at hi
    | cons k r =>
      unfold firstDiffIdx at hi
      split at hi
      · rename_i heq
        cases i with
        | zero => simp [heq]
        | succ i' => exact ih r (Nat.lt_of_succ_lt_succ hi)
      · exact absurd hi (Nat.not_lt_zero _)

private theorem firstDiffIdx_ne_at [DecidableEq H] (hs ks : List H)
    (hl : firstDiffIdx hs ks < hs.length) (hr : firstDiffIdx hs ks < ks.length) :
    hs[firstDiffIdx hs ks] ≠ ks[firstDiffIdx hs ks] := by
  induction hs generalizing ks with
  | nil => simp at hl
  | cons h t ih =>
    cases ks with
    | nil => simp at hr
    | cons k r =>
      unfold firstDiffIdx at hl hr ⊢
      split
      · rename_i heq
        simp only [heq, ↓reduceIte] at hl hr
        exact ih r (Nat.lt_of_succ_lt_succ hl) (Nat.lt_of_succ_lt_succ hr)
      · rename_i hne
        exact hne

private theorem firstDiffIdx_maximal [DecidableEq H] (hs ks : List H) {j' : ℕ}
    (hj' : j' ≤ min hs.length ks.length) (heq : ∀ i < j', hs[i]? = ks[i]?) :
    j' ≤ firstDiffIdx hs ks := by
  by_contra hlt
  have hgt : firstDiffIdx hs ks < j' := Nat.lt_of_not_ge hlt
  have hl : firstDiffIdx hs ks < hs.length :=
    Nat.lt_of_lt_of_le hgt (Nat.le_trans hj' (Nat.min_le_left _ _))
  have hr : firstDiffIdx hs ks < ks.length :=
    Nat.lt_of_lt_of_le hgt (Nat.le_trans hj' (Nat.min_le_right _ _))
  have hsame := heq (firstDiffIdx hs ks) hgt
  rw [List.getElem?_eq_getElem hl, List.getElem?_eq_getElem hr] at hsame
  exact firstDiffIdx_ne_at hs ks hl hr (Option.some.inj hsame)

private theorem take_eq_of_prefix_eq {hs ks : List H} {j : ℕ}
    (hpre : ∀ i < j, hs[i]? = ks[i]?) : hs.take j = ks.take j := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_take, List.getElem?_take]
  split
  · rename_i hi
    exact hpre i hi
  · rfl

/-- Helper: if distinct hedges `h ≠ k` agree on `w`, then `act h w` is fixed by every hedge. -/
private theorem fixed_of_ne_hedge_eq {h k : H} {w : X} (hne : h ≠ k)
    (hab : AX.act h w = AX.act k w) (h' : H) :
    AX.act h' (AX.act h w) = AX.act h w := by
  have hle1 : AX.act h' (AX.act h w) ≤ AX.act h w := by
    have h1 := AX.mono_of_ne_hedge hne (le_of_eq hab) (some h') none
    simpa only [applyOptHedge, ← hab] using h1
  have hle2 : AX.act h w ≤ AX.act h' (AX.act h w) := by
    have h2 := AX.mono_of_ne_hedge hne.symm (le_of_eq hab.symm) none (some h')
    simpa only [applyOptHedge, ← hab] using h2
  exact le_antisymm hle1 hle2

private theorem eq_of_fixed_generated {a x : X} (hfix : ∀ h' : H, AX.act h' a = a)
    (hx : x ∈ GeneratedFrom AX.act a) : x = a := by
  rcases hx with ⟨ts, rfl⟩
  induction ts with
  | nil => rfl
  | cons h' t' ih => simpa only [applyHedges, hfix h'] using ih

private theorem order_iff_of_indep {a b x y : X}
    (hind : Independent AX.act a b) (hab : a ≠ b)
    (hx : x ∈ GeneratedFrom AX.act a) (hy : y ∈ GeneratedFrom AX.act b) :
    (x < y ↔ a < b) ∧ (Incomparable x y ↔ Incomparable a b) := by
  refine ⟨⟨?_, fun h => AX.lt_of_indep_lt hind h hx hy⟩,
    ⟨?_, fun h => AX.indep_incomp hind h hx hy⟩⟩
  · intro hxy
    by_contra hnot_lt
    by_cases hba : b < a
    · exact lt_asymm hxy (AX.lt_of_indep_lt ⟨hind.2, hind.1⟩ hba hy hx)
    · have hincomp : Incomparable a b :=
        ⟨fun h => hnot_lt (lt_of_le_of_ne h hab), fun h => hba (lt_of_le_of_ne h (Ne.symm hab))⟩
      exact (AX.indep_incomp hind hincomp hx hy).1 (le_of_lt hxy)
  · intro hxy
    refine ⟨fun hle => ?_, fun hge => ?_⟩
    · exact hxy.1 (le_of_lt (AX.lt_of_indep_lt hind (lt_of_le_of_ne hle hab) hx hy))
    · exact hxy.2 (le_of_lt
        (AX.lt_of_indep_lt ⟨hind.2, hind.1⟩ (lt_of_le_of_ne hge (Ne.symm hab)) hy hx))

private theorem order_iff_of_not_mem_left {a w x : X}
    (hnot : w ∉ GeneratedFrom AX.act a) (hne : a ≠ w) (hcomp : a ≤ w ∨ w ≤ a)
    (hx : x ∈ GeneratedFrom AX.act a) :
    (x < w ↔ a < w) ∧ (Incomparable x w ↔ Incomparable a w) := by
  have hne_xw : x ≠ w := fun h => hnot (h ▸ hx)
  rcases hcomp with hle | hge
  · have halt : a < w := lt_of_le_of_ne hle hne
    have hxlt : x < w :=
      lt_of_le_of_ne (AX.ge_of_not_mem_generatedFrom hnot hle hx) hne_xw
    exact ⟨⟨fun _ => halt, fun _ => hxlt⟩,
      ⟨fun h => absurd (le_of_lt hxlt) h.1, fun h => absurd hle h.1⟩⟩
  · have hwlt : w < a := lt_of_le_of_ne hge hne.symm
    have hwlt_x : w < x :=
      lt_of_le_of_ne (AX.le_of_not_mem_generatedFrom hnot hge hx) hne_xw.symm
    exact ⟨⟨fun h => absurd h (lt_asymm hwlt_x), fun h => absurd h (lt_asymm hwlt)⟩,
      ⟨fun h => absurd (le_of_lt hwlt_x) h.2, fun h => absurd hge h.2⟩⟩

private theorem order_iff_of_not_mem_right {b w y : X}
    (hnot : w ∉ GeneratedFrom AX.act b) (hne : b ≠ w) (hcomp : b ≤ w ∨ w ≤ b)
    (hy : y ∈ GeneratedFrom AX.act b) :
    (w < y ↔ w < b) ∧ (Incomparable w y ↔ Incomparable w b) := by
  have hne_yw : y ≠ w := fun h => hnot (h ▸ hy)
  rcases hcomp with hle | hge
  · have hblt : b < w := lt_of_le_of_ne hle hne
    have hylt : y < w :=
      lt_of_le_of_ne (AX.ge_of_not_mem_generatedFrom hnot hle hy) hne_yw
    exact ⟨⟨fun h => absurd h (lt_asymm hylt), fun h => absurd h (lt_asymm hblt)⟩,
      ⟨fun h => absurd (le_of_lt hylt) h.2, fun h => absurd hle h.2⟩⟩
  · have hwlt : w < b := lt_of_le_of_ne hge hne.symm
    have hwlt_y : w < y :=
      lt_of_le_of_ne (AX.le_of_not_mem_generatedFrom hnot hge hy) hne_yw.symm
    exact ⟨⟨fun _ => hwlt, fun _ => hwlt_y⟩,
      ⟨fun h => absurd (le_of_lt hwlt_y) h.1, fun h => absurd hge h.1⟩⟩

/-- **Proposition (`main.tex:101-108`, Ho–Wechler comparison theorem)**:
For two canonical representations `hs`, `ks` of `x`, `y` with respect to `u`, there is a largest
common-prefix length `j ≤ min hs.length ks.length` such that equality, strict inequality, and
incomparability of `x` and `y` are completely determined at step `j`. -/
theorem canonical_rep_compare {hs ks : List H} {u x y : X}
    (hx : AX.IsCanonicalRep hs u x) (hy : AX.IsCanonicalRep ks u y) :
    ∃ j ≤ min hs.length ks.length,
      (∀ i < j, hs[i]? = ks[i]?) ∧
      (∀ j' ≤ min hs.length ks.length, (∀ i < j', hs[i]? = ks[i]?) → j' ≤ j) ∧
      (x = y ↔ hs.length = ks.length ∧
        ∀ i < hs.length,
          applyOptHedge AX.act hs[i]? (AX.suffix hs u i) =
            applyOptHedge AX.act ks[i]? (AX.suffix hs u i)) ∧
      (x < y ↔
        applyOptHedge AX.act hs[j]? (AX.suffix hs u j) <
          applyOptHedge AX.act ks[j]? (AX.suffix hs u j)) ∧
      (Incomparable x y ↔
        Incomparable (applyOptHedge AX.act hs[j]? (AX.suffix hs u j))
          (applyOptHedge AX.act ks[j]? (AX.suffix hs u j))) := by
  classical
  let j := firstDiffIdx hs ks
  let w := AX.suffix hs u j
  let a := applyOptHedge AX.act hs[j]? w
  let b := applyOptHedge AX.act ks[j]? w
  have hj_l : j ≤ hs.length := firstDiffIdx_le_left hs ks
  have hj_r : j ≤ ks.length := firstDiffIdx_le_right hs ks
  have hw_eq : AX.suffix ks u j = w := by
    change AX.suffix ks u j = AX.suffix hs u j
    unfold suffix
    rw [take_eq_of_prefix_eq (fun i hi => (firstDiffIdx_eq_prefix hs ks hi).symm)]
  have hmem_x : x ∈ GeneratedFrom AX.act a := by
    by_cases hlt : j < hs.length
    · have ha : a = AX.suffix hs u (j + 1) := by
        change applyOptHedge AX.act hs[j]? w = AX.suffix hs u (j + 1)
        rw [List.getElem?_eq_getElem hlt]
        exact (AX.suffix_succ hlt).symm
      rw [ha, ← hx.1]
      exact AX.suffix_mem_generatedFrom_drop hs u (j + 1)
    · have heq : j = hs.length := Nat.le_antisymm hj_l (Nat.le_of_not_lt hlt)
      have ha : a = x := by
        change applyOptHedge AX.act hs[j]? w = x
        rw [List.getElem?_eq_none (Nat.le_of_eq heq.symm)]
        change AX.suffix hs u j = x
        rw [heq, AX.suffix_of_ge (le_refl _), hx.1]
      rw [ha]
      exact AX.mem_generatedFrom_self x
  have hmem_y : y ∈ GeneratedFrom AX.act b := by
    by_cases hlt : j < ks.length
    · have hb : b = AX.suffix ks u (j + 1) := by
        change applyOptHedge AX.act ks[j]? w = AX.suffix ks u (j + 1)
        rw [List.getElem?_eq_getElem hlt, ← hw_eq]
        exact (AX.suffix_succ hlt).symm
      rw [hb, ← hy.1]
      exact AX.suffix_mem_generatedFrom_drop ks u (j + 1)
    · have heq : j = ks.length := Nat.le_antisymm hj_r (Nat.le_of_not_lt hlt)
      have hb : b = y := by
        change applyOptHedge AX.act ks[j]? w = y
        rw [List.getElem?_eq_none (Nat.le_of_eq heq.symm), ← hw_eq]
        change AX.suffix ks u j = y
        rw [heq, AX.suffix_of_ge (le_refl _), hy.1]
      rw [hb]
      exact AX.mem_generatedFrom_self y
  have horder : (x < y ↔ a < b) ∧ (Incomparable x y ↔ Incomparable a b) := by
    by_cases hjl : j < hs.length
    · by_cases hjr : j < ks.length
      · have hne_hk : hs[j] ≠ ks[j] := firstDiffIdx_ne_at hs ks hjl hjr
        have ha_eq : a = AX.act hs[j] w := by
          change applyOptHedge AX.act hs[j]? w = _; rw [List.getElem?_eq_getElem hjl]; rfl
        have hb_eq : b = AX.act ks[j] w := by
          change applyOptHedge AX.act ks[j]? w = _; rw [List.getElem?_eq_getElem hjr]; rfl
        by_cases hab : a = b
        · have hfix_a : ∀ h' : H, AX.act h' a = a := fun h' => by
            rw [ha_eq]
            exact AX.fixed_of_ne_hedge_eq hne_hk (ha_eq.symm.trans (hab.trans hb_eq)) h'
          rw [AX.eq_of_fixed_generated hfix_a hmem_x,
            AX.eq_of_fixed_generated (hab ▸ hfix_a) hmem_y]
          exact ⟨Iff.rfl, Iff.rfl⟩
        · have hind : Independent AX.act a b := by
            rw [ha_eq, hb_eq] at hab ⊢; exact AX.indep_of_ne_act hab
          exact AX.order_iff_of_indep hind hab hmem_x hmem_y
      · have heq_r : j = ks.length := Nat.le_antisymm hj_r (Nat.le_of_not_lt hjr)
        have hb_eq : b = w := by
          change applyOptHedge AX.act ks[j]? w = w
          rw [List.getElem?_eq_none (Nat.le_of_eq heq_r.symm)]; rfl
        have hy_eq : y = w := by rw [← hy.1, ← AX.suffix_of_ge (le_refl ks.length), ← heq_r, hw_eq]
        have ha_eq : a = AX.act hs[j] w := by
          change applyOptHedge AX.act hs[j]? w = _; rw [List.getElem?_eq_getElem hjl]; rfl
        rw [hy_eq, hb_eq]
        exact AX.order_iff_of_not_mem_left (ha_eq ▸ AX.not_mem_of_ne (hx.2 j hjl))
          (ha_eq ▸ hx.2 j hjl) (ha_eq ▸ AX.act_comparable hs[j] w) hmem_x
    · by_cases hjr : j < ks.length
      · have heq_l : j = hs.length := Nat.le_antisymm hj_l (Nat.le_of_not_lt hjl)
        have ha_eq : a = w := by
          change applyOptHedge AX.act hs[j]? w = w
          rw [List.getElem?_eq_none (Nat.le_of_eq heq_l.symm)]; rfl
        have hx_eq : x = w := by rw [← hx.1, ← AX.suffix_of_ge (le_refl hs.length), ← heq_l]
        have hb_eq : b = AX.act ks[j] w := by
          change applyOptHedge AX.act ks[j]? w = _; rw [List.getElem?_eq_getElem hjr]; rfl
        have hne_bw : AX.act ks[j] w ≠ w := by rw [← hw_eq]; exact hy.2 j hjr
        rw [hx_eq, ha_eq]
        exact AX.order_iff_of_not_mem_right (hb_eq ▸ AX.not_mem_of_ne hne_bw)
          (hb_eq ▸ hne_bw) (hb_eq ▸ AX.act_comparable ks[j] w) hmem_y
      · have heq_l : j = hs.length := Nat.le_antisymm hj_l (Nat.le_of_not_lt hjl)
        have heq_r : j = ks.length := Nat.le_antisymm hj_r (Nat.le_of_not_lt hjr)
        have hx_eq : x = w := by rw [← hx.1, ← AX.suffix_of_ge (le_refl hs.length), ← heq_l]
        have hy_eq : y = w := by rw [← hy.1, ← AX.suffix_of_ge (le_refl ks.length), ← heq_r, hw_eq]
        have ha_eq : a = w := by
          change applyOptHedge AX.act hs[j]? w = w
          rw [List.getElem?_eq_none (Nat.le_of_eq heq_l.symm)]; rfl
        have hb_eq : b = w := by
          change applyOptHedge AX.act ks[j]? w = w
          rw [List.getElem?_eq_none (Nat.le_of_eq heq_r.symm)]; rfl
        rw [hx_eq, hy_eq, ha_eq, hb_eq]
        exact ⟨Iff.rfl, Iff.rfl⟩
  refine ⟨j, le_min hj_l hj_r, fun i hi => firstDiffIdx_eq_prefix hs ks hi,
    fun j' hj' hpre => firstDiffIdx_maximal hs ks hj' hpre, ?_, horder.1, horder.2⟩
  · constructor
    · intro hxy
      by_cases hjl : j < hs.length
      · by_cases hjr : j < ks.length
        · have hne_hk : hs[j] ≠ ks[j] := firstDiffIdx_ne_at hs ks hjl hjr
          have ha_eq : a = AX.act hs[j] w := by
            change applyOptHedge AX.act hs[j]? w = _; rw [List.getElem?_eq_getElem hjl]; rfl
          have hb_eq : b = AX.act ks[j] w := by
            change applyOptHedge AX.act ks[j]? w = _; rw [List.getElem?_eq_getElem hjr]; rfl
          have hab : a = b := by
            by_contra hne_ab
            have hind : Independent AX.act a b := by
              rw [ha_eq, hb_eq] at hne_ab ⊢; exact AX.indep_of_ne_act hne_ab
            exact AX.indep_disjoint hind hmem_x (hxy ▸ hmem_y)
          have hfix_a : ∀ h' : H, AX.act h' a = a := fun h' => by
            rw [ha_eq]
            exact AX.fixed_of_ne_hedge_eq hne_hk (ha_eq.symm.trans (hab.trans hb_eq)) h'
          have hlen_l : hs.length = j + 1 := by
            by_contra hne_len
            have hlt' : j + 1 < hs.length := Nat.lt_of_le_of_ne hjl (Ne.symm hne_len)
            have hsuf : AX.suffix hs u (j + 1) = a := by rw [AX.suffix_succ hjl, ha_eq]
            exact hx.2 (j + 1) hlt' (by rw [hsuf]; exact hfix_a hs[j + 1])
          have hlen_r : ks.length = j + 1 := by
            by_contra hne_len
            have hlt' : j + 1 < ks.length := Nat.lt_of_le_of_ne hjr (Ne.symm hne_len)
            have hsuf : AX.suffix ks u (j + 1) = a := by
              rw [AX.suffix_succ hjr, hw_eq, ← hb_eq, ← hab]
            exact hy.2 (j + 1) hlt' (by rw [hsuf]; exact hfix_a ks[j + 1])
          refine ⟨by rw [hlen_l, hlen_r], fun i hi => ?_⟩
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (hlen_l ▸ hi)) with hlt_i | rfl
          · rw [firstDiffIdx_eq_prefix hs ks hlt_i]
          · exact hab
        · exfalso
          have heq_r : j = ks.length := Nat.le_antisymm hj_r (Nat.le_of_not_lt hjr)
          have hy_eq : y = w := by
            rw [← hy.1, ← AX.suffix_of_ge (le_refl ks.length), ← heq_r, hw_eq]
          have ha_eq : a = AX.act hs[j] w := by
            change applyOptHedge AX.act hs[j]? w = _; rw [List.getElem?_eq_getElem hjl]; rfl
          have hnot : w ∉ GeneratedFrom AX.act a := by
            rw [ha_eq]; exact AX.not_mem_of_ne (hx.2 j hjl)
          exact hnot (hy_eq ▸ hxy ▸ hmem_x)
      · by_cases hjr : j < ks.length
        · exfalso
          have heq_l : j = hs.length := Nat.le_antisymm hj_l (Nat.le_of_not_lt hjl)
          have hx_eq : x = w := by
            rw [← hx.1, ← AX.suffix_of_ge (le_refl hs.length), ← heq_l]
          have hb_eq : b = AX.act ks[j] w := by
            change applyOptHedge AX.act ks[j]? w = _; rw [List.getElem?_eq_getElem hjr]; rfl
          have hnot : w ∉ GeneratedFrom AX.act b := by
            rw [hb_eq]; exact AX.not_mem_of_ne (by rw [← hw_eq]; exact hy.2 j hjr)
          exact hnot (hx_eq ▸ hxy.symm ▸ hmem_y)
        · have heq_l : j = hs.length := Nat.le_antisymm hj_l (Nat.le_of_not_lt hjl)
          have heq_r : j = ks.length := Nat.le_antisymm hj_r (Nat.le_of_not_lt hjr)
          refine ⟨by rw [← heq_l, heq_r], fun i hi => ?_⟩
          have hi' : i < firstDiffIdx hs ks := by change i < j; rw [heq_l]; exact hi
          rw [firstDiffIdx_eq_prefix hs ks hi']
    · rintro ⟨hlen, hstep⟩
      have hsuf : ∀ k ≤ hs.length, AX.suffix hs u k = AX.suffix ks u k := by
        intro k hk
        induction k with
        | zero => rw [AX.suffix_zero, AX.suffix_zero]
        | succ k' ih =>
          have hk' : k' < hs.length := Nat.lt_of_succ_le hk
          have hk'_r : k' < ks.length := hlen ▸ hk'
          rw [AX.suffix_succ hk', AX.suffix_succ hk'_r, ← ih (Nat.le_of_lt hk')]
          have hst := hstep k' hk'
          rw [List.getElem?_eq_getElem hk', List.getElem?_eq_getElem hk'_r] at hst
          exact hst
      rw [← hx.1, ← hy.1, ← AX.suffix_of_ge (le_refl hs.length),
        ← AX.suffix_of_ge (le_refl ks.length), ← hlen]
      exact hsuf hs.length (le_refl _)

end HedgeAlgebra

/-! ### Linear Symmetrical Hedge Algebras and Extended Truth Domain -/

/-- A linear symmetrical hedge algebra (`lin-HA`, `main.tex:112-114`). -/
structure LinSymHedgeAlgebra (X : Type u) (H : Type v) [PartialOrder X]
    extends HedgeAlgebra X H where
  /-- Negative primary generator `c⁻` (`False`). -/
  cNeg : X
  /-- Positive primary generator `c⁺` (`True`). -/
  cPos : X
  /-- Generators are exactly `{c⁻, c⁺}`. -/
  gen_eq : gen = {cNeg, cPos}
  /-- Primary generator ordering `c⁻ < c⁺`. -/
  cNeg_lt_cPos : cNeg < cPos
  /-- Primary generators are independent. -/
  c_indep : Independent act cNeg cPos
  /-- Every hedge either strengthens (`H⁺`) or weakens (`H⁻`) `c⁺`. -/
  hedge_split : ∀ h : H, cPos < act h cPos ∨ act h cPos < cPos
  /-- Hedges in `H⁺` and `H⁻` are converse (`main.tex:72, 110`). -/
  converse_pos_neg : ∀ {h k : H}, cPos < act h cPos → act k cPos < cPos → IsConverse act h k
  /-- `H⁺` is linearly ordered by modification strength (`main.tex:113`). -/
  pos_linear : ∀ {h k : H}, cPos < act h cPos → cPos < act k cPos →
    ModifiesStronger act h k ∨ ModifiesStronger act k h
  /-- `H⁻` is linearly ordered by modification strength (`main.tex:113`). -/
  neg_linear : ∀ {h k : H}, act h cPos < cPos → act k cPos < cPos →
    ModifiesStronger act h k ∨ ModifiesStronger act k h

namespace LinSymHedgeAlgebra

variable {X : Type u} {H : Type v} [PartialOrder X] (AX : LinSymHedgeAlgebra X H)

/-- Positive hedge subset `H⁺ = {h ∈ H | h c⁺ > c⁺}` (`main.tex:113`). -/
def hPos : Set H := { h | AX.cPos < AX.act h AX.cPos }

/-- Negative hedge subset `H⁻ = {h ∈ H | h c⁺ < c⁺}` (`main.tex:113`). -/
def hNeg : Set H := { h | AX.act h AX.cPos < AX.cPos }

theorem hPos_hNeg_disjoint : Disjoint AX.hPos AX.hNeg := by
  rw [Set.disjoint_left]
  intro h hp hn
  exact lt_asymm hp hn

theorem mem_generated_cNeg_or_cPos (x : X) :
    x ∈ GeneratedFrom AX.act AX.cNeg ∨ x ∈ GeneratedFrom AX.act AX.cPos := by
  rcases AX.generated x with ⟨c, hc, hgen⟩
  rw [AX.gen_eq] at hc
  rcases hc with rfl | rfl
  · exact Or.inl hgen
  · exact Or.inr hgen

theorem generated_cNeg_disjoint_cPos {x : X}
    (hn : x ∈ GeneratedFrom AX.act AX.cNeg) : x ∉ GeneratedFrom AX.act AX.cPos :=
  AX.indep_disjoint AX.c_indep hn

theorem lt_of_cNeg_of_cPos {x y : X}
    (hx : x ∈ GeneratedFrom AX.act AX.cNeg) (hy : y ∈ GeneratedFrom AX.act AX.cPos) :
    x < y :=
  AX.toHedgeAlgebra.lt_of_indep_lt AX.c_indep AX.cNeg_lt_cPos hx hy

private theorem comparable_of_modifiesStronger {h k : H} {w : X}
    (hlin : ModifiesStronger AX.act h k ∨ ModifiesStronger AX.act k h) :
    AX.act h w ≤ AX.act k w ∨ AX.act k w ≤ AX.act h w := by
  rcases hlin with hhk | hkh
  · rcases hhk w with ⟨_, hle⟩ | ⟨hle, _⟩
    · exact Or.inr hle
    · exact Or.inl hle
  · rcases hkh w with ⟨_, hle⟩ | ⟨hle, _⟩
    · exact Or.inl hle
    · exact Or.inr hle

private theorem comparable_of_isConverse {h k : H} {w : X}
    (hconv : IsConverse AX.act h k) :
    AX.act h w ≤ AX.act k w ∨ AX.act k w ≤ AX.act h w := by
  rcases AX.act_comparable h w with hle | hge
  · exact Or.inl (le_trans hle ((hconv w).mp hle))
  · by_cases hle' : AX.act h w ≤ w
    · exact Or.inl (le_trans hle' ((hconv w).mp hle'))
    · rcases AX.act_comparable k w with kle | kge
      · exact Or.inr (le_trans kle hge)
      · exact absurd ((hconv w).mpr kge) hle'

/-- Every pair of optional hedge images of a term `w` in a `lin-HA` is comparable. -/
theorem applyOptHedge_comparable (o₁ o₂ : Option H) (w : X) :
    applyOptHedge AX.act o₁ w ≤ applyOptHedge AX.act o₂ w ∨
      applyOptHedge AX.act o₂ w ≤ applyOptHedge AX.act o₁ w := by
  cases o₁ with
  | none =>
    cases o₂ with
    | none => exact Or.inl (le_refl w)
    | some k => exact (AX.act_comparable k w).symm
  | some h =>
    cases o₂ with
    | none => exact AX.act_comparable h w
    | some k =>
      rcases AX.hedge_split h with hp | hn
      · rcases AX.hedge_split k with kp | kn
        · exact AX.comparable_of_modifiesStronger (AX.pos_linear hp kp)
        · exact AX.comparable_of_isConverse (AX.converse_pos_neg hp kn)
      · rcases AX.hedge_split k with kp | kn
        · exact (AX.comparable_of_isConverse (AX.converse_pos_neg kp hn)).symm
        · exact AX.comparable_of_modifiesStronger (AX.neg_linear hn kn)

include AX in
/-- Every linear symmetrical hedge algebra `X` is totally ordered (`main.tex:124-126`). -/
theorem total_order (x y : X) : x ≤ y ∨ y ≤ x := by
  rcases AX.mem_generated_cNeg_or_cPos x with hx | hx <;>
    rcases AX.mem_generated_cNeg_or_cPos y with hy | hy
  · rcases AX.toHedgeAlgebra.exists_canonicalRep hx with ⟨hs, hcan_x⟩
    rcases AX.toHedgeAlgebra.exists_canonicalRep hy with ⟨ks, hcan_y⟩
    rcases AX.toHedgeAlgebra.canonical_rep_compare hcan_x hcan_y with
      ⟨j, _, _, _, _, _, hincomp⟩
    by_contra hnot
    push Not at hnot
    have hab := hincomp.mp hnot
    rcases AX.applyOptHedge_comparable hs[j]? ks[j]? (AX.toHedgeAlgebra.suffix hs AX.cNeg j)
      with h1 | h2
    · exact hab.1 h1
    · exact hab.2 h2
  · exact Or.inl (le_of_lt (AX.lt_of_cNeg_of_cPos hx hy))
  · exact Or.inr (le_of_lt (AX.lt_of_cNeg_of_cPos hy hx))
  · rcases AX.toHedgeAlgebra.exists_canonicalRep hx with ⟨hs, hcan_x⟩
    rcases AX.toHedgeAlgebra.exists_canonicalRep hy with ⟨ks, hcan_y⟩
    rcases AX.toHedgeAlgebra.canonical_rep_compare hcan_x hcan_y with
      ⟨j, _, _, _, _, _, hincomp⟩
    by_contra hnot
    push Not at hnot
    have hab := hincomp.mp hnot
    rcases AX.applyOptHedge_comparable hs[j]? ks[j]? (AX.toHedgeAlgebra.suffix hs AX.cPos j)
      with h1 | h2
    · exact hab.1 h1
    · exact hab.2 h2

end LinSymHedgeAlgebra

/-- Extended linguistic truth domain `X̄ = X ∪ {⊥, W, ⊤}` (`defi:truth_domain`,
`main.tex:119-122`). -/
inductive TruthDomain (X : Type u) : Type u
  /-- Least truth value `⊥` (AbsolutelyFalse). -/
  | bot : TruthDomain X
  /-- Term `x ∈ X` from the hedge algebra. -/
  | val : X → TruthDomain X
  /-- Neutral / middle truth value `W`. -/
  | neutral : TruthDomain X
  /-- Greatest truth value `⊤` (AbsolutelyTrue). -/
  | top : TruthDomain X
  deriving DecidableEq

/-- Semantic ordering relation `≤` on `TruthDomain X` induced by a `lin-HA` (`main.tex:119-126`). -/
@[expose]
def TruthDomain.le {X : Type u} {H : Type v} [PartialOrder X] (AX : LinSymHedgeAlgebra X H) :
    TruthDomain X → TruthDomain X → Prop
  | .bot, _ => True
  | _, .top => True
  | .val x, .val y => x ≤ y
  | .val x, .neutral => x ∈ GeneratedFrom AX.act AX.cNeg
  | .neutral, .val y => y ∈ GeneratedFrom AX.act AX.cPos
  | .neutral, .neutral => True
  | _, _ => False

/-- **Proposition (`main.tex:124-126`, Ho 1992)**:
For any linear symmetrical hedge algebra `AX`, the extended linguistic truth domain `X̄` is
linearly ordered with `⊥ < c⁻ < W < c⁺ < ⊤`. -/
@[expose, instance_reducible]
noncomputable def LinSymHedgeAlgebra.truthDomainLinearOrder {X : Type u} {H : Type v}
    [PartialOrder X] (AX : LinSymHedgeAlgebra X H) : LinearOrder (TruthDomain X) where
  le := TruthDomain.le AX
  le_refl a := by cases a <;> simp only [TruthDomain.le, le_refl]
  le_trans a b c hab hbc := by
    cases a <;> cases b <;> cases c <;> try exact trivial
    all_goals try exact False.elim hab
    all_goals try exact False.elim hbc
    · exact le_trans hab hbc
    · by_contra hnot
      rcases AX.mem_generated_cNeg_or_cPos _ with h1 | h1
      · exact hnot h1
      · exact not_le_of_gt (AX.lt_of_cNeg_of_cPos hbc h1) hab
    · exact le_of_lt (AX.lt_of_cNeg_of_cPos hab hbc)
    · exact hab
    · by_contra hnot
      rcases AX.mem_generated_cNeg_or_cPos _ with h1 | h1
      · exact not_le_of_gt (AX.lt_of_cNeg_of_cPos h1 hab) hbc
      · exact hnot h1
    · exact hbc
  le_antisymm a b hab hba := by
    cases a <;> cases b <;> try rfl
    all_goals try exact False.elim hab
    all_goals try exact False.elim hba
    · exact congrArg TruthDomain.val (le_antisymm hab hba)
    · exact absurd hba (AX.generated_cNeg_disjoint_cPos hab)
    · exact absurd hab (AX.generated_cNeg_disjoint_cPos hba)
  le_total a b := by
    cases a <;> cases b <;> try exact Or.inl trivial
    all_goals try exact Or.inr trivial
    · exact AX.total_order _ _
    · exact AX.mem_generated_cNeg_or_cPos _
    · exact (AX.mem_generated_cNeg_or_cPos _).symm
  toDecidableLE := Classical.decRel _

theorem LinSymHedgeAlgebra.truthDomain_val_le_val_iff {X : Type u} {H : Type v}
    [PartialOrder X] (AX : LinSymHedgeAlgebra X H) (x y : X) :
    let _ := AX.truthDomainLinearOrder
    (TruthDomain.val x : TruthDomain X) ≤ TruthDomain.val y ↔ x ≤ y := by
  let _ := AX.truthDomainLinearOrder
  unfold truthDomainLinearOrder TruthDomain.le
  exact Iff.rfl

theorem LinSymHedgeAlgebra.truthDomain_val_le_neutral_iff {X : Type u} {H : Type v}
    [PartialOrder X] (AX : LinSymHedgeAlgebra X H) (x : X) :
    let _ := AX.truthDomainLinearOrder
    (TruthDomain.val x : TruthDomain X) ≤ TruthDomain.neutral ↔ x ∈ GeneratedFrom AX.act AX.cNeg :=
  by
  let _ := AX.truthDomainLinearOrder
  unfold truthDomainLinearOrder TruthDomain.le
  exact Iff.rfl

theorem LinSymHedgeAlgebra.truthDomain_neutral_le_val_iff {X : Type u} {H : Type v}
    [PartialOrder X] (AX : LinSymHedgeAlgebra X H) (x : X) :
    let _ := AX.truthDomainLinearOrder
    (TruthDomain.neutral : TruthDomain X) ≤ TruthDomain.val x ↔ x ∈ GeneratedFrom AX.act AX.cPos :=
  by
  let _ := AX.truthDomainLinearOrder
  unfold truthDomainLinearOrder TruthDomain.le
  exact Iff.rfl

/-- `⊥ < c⁻ < W < c⁺ < ⊤` holds in `TruthDomain X` (`main.tex:117`). -/
theorem LinSymHedgeAlgebra.truthDomain_chain {X : Type u} {H : Type v}
    [PartialOrder X] (AX : LinSymHedgeAlgebra X H) :
    let _ := AX.truthDomainLinearOrder
    (TruthDomain.bot : TruthDomain X) < TruthDomain.val AX.cNeg ∧
      TruthDomain.val AX.cNeg < TruthDomain.neutral ∧
      TruthDomain.neutral < TruthDomain.val AX.cPos ∧
      TruthDomain.val AX.cPos < TruthDomain.top := by
  let _ := AX.truthDomainLinearOrder
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact lt_of_le_of_ne (show TruthDomain.le AX .bot (.val AX.cNeg) from by
      unfold TruthDomain.le; trivial) (by intro h; cases h)
  · exact lt_of_le_of_ne ((AX.truthDomain_val_le_neutral_iff AX.cNeg).mpr
      (AX.toHedgeAlgebra.mem_generatedFrom_self AX.cNeg)) (by intro h; cases h)
  · exact lt_of_le_of_ne ((AX.truthDomain_neutral_le_val_iff AX.cPos).mpr
      (AX.toHedgeAlgebra.mem_generatedFrom_self AX.cPos)) (by intro h; cases h)
  · exact lt_of_le_of_ne (show TruthDomain.le AX (.val AX.cPos) .top from by
      unfold TruthDomain.le; trivial) (by intro h; cases h)

/-! ### Free Linear Symmetrical Hedge Algebras and Contradictory Elements -/

/-- A free linear symmetrical hedge algebra (`main.tex:115-118`), where every term has a unique
canonical representation and a unique order-reversing contradictory element `x̄`. -/
structure FreeLinSymHedgeAlgebra (X : Type u) (H : Type v) [PartialOrder X]
    extends LinSymHedgeAlgebra X H where
  /-- Freeness: no hedge fixes any term (`main.tex:117`). -/
  free : ∀ (h : H) (x : X), act h x ≠ x
  /-- Distinct hedges act distinctly on every term. -/
  act_inj_hedge : ∀ {h k : H} {x : X}, act h x = act k x → h = k
  /-- Positive hedges strengthen `c⁻` downwards (`h c⁻ < c⁻`). -/
  cNeg_pos_hedge : ∀ {h : H}, cPos < act h cPos → act h cNeg < cNeg
  /-- Negative hedges weaken `c⁻` upwards (`c⁻ < h c⁻`). -/
  cNeg_neg_hedge : ∀ {h : H}, act h cPos < cPos → cNeg < act h cNeg

namespace FreeLinSymHedgeAlgebra

variable {X : Type u} {H : Type v} [PartialOrder X] (AX : FreeLinSymHedgeAlgebra X H)

theorem isCanonicalRep_all (hs : List H) (u : X) :
    AX.toHedgeAlgebra.IsCanonicalRep hs u (applyHedges AX.act hs u) :=
  ⟨rfl, fun _ _ => AX.free _ _⟩

theorem rep_unique {hs ks : List H} {u : X}
    (heq : applyHedges AX.act hs u = applyHedges AX.act ks u) : hs = ks := by
  rcases AX.toHedgeAlgebra.canonical_rep_compare (AX.isCanonicalRep_all hs u)
    (AX.isCanonicalRep_all ks u) with ⟨_, _, _, _, hiff, _, _⟩
  rcases hiff.mp heq with ⟨hlen, hstep⟩
  apply List.ext_getElem hlen
  intro i hi₁ hi₂
  have hst := hstep i hi₁
  rw [List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂] at hst
  exact AX.act_inj_hedge hst

/-- Contradictory predicate: `y` is the contradictory element `x̄` of `x` (`main.tex:115`). -/
def IsContradictory (x y : X) : Prop :=
  ∃ (b : Bool) (hs : List H),
    x = applyHedges AX.act hs (if b then AX.cPos else AX.cNeg) ∧
    y = applyHedges AX.act hs (if b then AX.cNeg else AX.cPos)

/-- Every element of a free `lin-HA` has a unique contradictory element (`main.tex:115-116`). -/
theorem existsUnique_contradictory (x : X) : ∃! y : X, AX.IsContradictory x y := by
  rcases AX.toLinSymHedgeAlgebra.mem_generated_cNeg_or_cPos x with ⟨hs, rfl⟩ | ⟨hs, rfl⟩
  · refine ⟨applyHedges AX.act hs AX.cPos, ⟨false, hs, rfl, rfl⟩, ?_⟩
    rintro y ⟨b, ks, hx, rfl⟩
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at hx ⊢
      rw [AX.rep_unique hx]
    · simp only [↓reduceIte] at hx
      exact absurd ⟨ks, hx.symm⟩ (AX.toLinSymHedgeAlgebra.generated_cNeg_disjoint_cPos ⟨hs, rfl⟩)
  · refine ⟨applyHedges AX.act hs AX.cNeg, ⟨true, hs, rfl, rfl⟩, ?_⟩
    rintro y ⟨b, ks, hx, rfl⟩
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at hx
      exact absurd ⟨ks, hx.symm⟩ (fun h =>
        AX.toLinSymHedgeAlgebra.generated_cNeg_disjoint_cPos h ⟨hs, rfl⟩)
    · simp only [↓reduceIte] at hx ⊢
      rw [AX.rep_unique hx]

/-- The unique contradictory element `x̄` in a free `lin-HA` (`main.tex:115`). -/
noncomputable def contra (x : X) : X :=
  (AX.existsUnique_contradictory x).choose

theorem isContradictory_contra (x : X) : AX.IsContradictory x (AX.contra x) :=
  (AX.existsUnique_contradictory x).choose_spec.1

theorem contra_eq_of_isContradictory {x y : X} (h : AX.IsContradictory x y) :
    AX.contra x = y :=
  ((AX.existsUnique_contradictory x).choose_spec.2 y h).symm

theorem contra_applyHedges_cPos (hs : List H) :
    AX.contra (applyHedges AX.act hs AX.cPos) = applyHedges AX.act hs AX.cNeg :=
  AX.contra_eq_of_isContradictory ⟨true, hs, rfl, rfl⟩

theorem contra_applyHedges_cNeg (hs : List H) :
    AX.contra (applyHedges AX.act hs AX.cNeg) = applyHedges AX.act hs AX.cPos :=
  AX.contra_eq_of_isContradictory ⟨false, hs, rfl, rfl⟩

theorem contra_contra (x : X) : AX.contra (AX.contra x) = x := by
  rcases AX.isContradictory_contra x with ⟨b, hs, hx, hy⟩
  rw [hy]
  cases b
  · simpa using hx ▸ AX.contra_applyHedges_cPos hs
  · simpa using hx ▸ AX.contra_applyHedges_cNeg hs

private theorem step_sign_contra (hs : List H) (h : H) :
    (applyHedges AX.act hs AX.cPos < AX.act h (applyHedges AX.act hs AX.cPos)) ↔
      (AX.act h (applyHedges AX.act hs AX.cNeg) < applyHedges AX.act hs AX.cNeg) := by
  induction hs using List.reverseRecOn generalizing h with
  | nil =>
    rcases AX.hedge_split h with kp | kn
    · exact ⟨fun _ => AX.cNeg_pos_hedge kp, fun _ => kp⟩
    · exact ⟨fun hlt => absurd hlt (lt_asymm kn),
        fun hlt => absurd hlt (lt_asymm (AX.cNeg_neg_hedge kn))⟩
  | append_singleton ts h0 ih =>
    have hp_eq : applyHedges AX.act (ts ++ [h0]) AX.cPos =
        AX.act h0 (applyHedges AX.act ts AX.cPos) := by
      rw [AX.toHedgeAlgebra.applyHedges_append]; rfl
    have hn_eq : applyHedges AX.act (ts ++ [h0]) AX.cNeg =
        AX.act h0 (applyHedges AX.act ts AX.cNeg) := by
      rw [AX.toHedgeAlgebra.applyHedges_append]; rfl
    rw [hp_eq, hn_eq]
    let xp := applyHedges AX.act ts AX.cPos
    let xn := applyHedges AX.act ts AX.cNeg
    change (AX.act h0 xp < AX.act h (AX.act h0 xp)) ↔ (AX.act h (AX.act h0 xn) < AX.act h0 xn)
    have h0_iff : (xp < AX.act h0 xp) ↔ (AX.act h0 xn < xn) := ih h0
    have hne_p : AX.act h (AX.act h0 xp) ≠ AX.act h0 xp := AX.free h _
    have hne_n : AX.act h (AX.act h0 xn) ≠ AX.act h0 xn := AX.free h _
    rcases AX.act_comparable h0 xp with hle | hge
    · have hlt_p : AX.act h0 xp < xp := lt_of_le_of_ne hle (AX.free h0 xp)
      have hgt_n : xn < AX.act h0 xn := by
        rcases AX.act_comparable h0 xn with hle' | hge'
        · exact absurd (h0_iff.mpr (lt_of_le_of_ne hle' (AX.free h0 xn))) (lt_asymm hlt_p)
        · exact lt_of_le_of_ne hge' (AX.free h0 xn).symm
      rcases AX.pos_or_neg h h0 with hpos | hneg
      · have h1 : AX.act h (AX.act h0 xp) < AX.act h0 xp :=
          lt_of_le_of_ne ((hpos xp).2 hle) hne_p
        have h2 : AX.act h0 xn < AX.act h (AX.act h0 xn) :=
          lt_of_le_of_ne ((hpos xn).1 (le_of_lt hgt_n)) hne_n.symm
        exact ⟨fun h' => absurd h' (lt_asymm h1), fun h' => absurd h' (lt_asymm h2)⟩
      · have h1 : AX.act h0 xp < AX.act h (AX.act h0 xp) :=
          lt_of_le_of_ne ((hneg xp).2 hle) hne_p.symm
        have h2 : AX.act h (AX.act h0 xn) < AX.act h0 xn :=
          lt_of_le_of_ne ((hneg xn).1 (le_of_lt hgt_n)) hne_n
        exact ⟨fun _ => h2, fun _ => h1⟩
    · have hgt_p : xp < AX.act h0 xp := lt_of_le_of_ne hge (AX.free h0 xp).symm
      have hlt_n : AX.act h0 xn < xn := h0_iff.mp hgt_p
      rcases AX.pos_or_neg h h0 with hpos | hneg
      · have h1 : AX.act h0 xp < AX.act h (AX.act h0 xp) :=
          lt_of_le_of_ne ((hpos xp).1 hge) hne_p.symm
        have h2 : AX.act h (AX.act h0 xn) < AX.act h0 xn :=
          lt_of_le_of_ne ((hpos xn).2 (le_of_lt hlt_n)) hne_n
        exact ⟨fun _ => h2, fun _ => h1⟩
      · have h1 : AX.act h (AX.act h0 xp) < AX.act h0 xp :=
          lt_of_le_of_ne ((hneg xp).1 hge) hne_p
        have h2 : AX.act h0 xn < AX.act h (AX.act h0 xn) :=
          lt_of_le_of_ne ((hneg xn).2 (le_of_lt hlt_n)) hne_n.symm
        exact ⟨fun h' => absurd h' (lt_asymm h1), fun h' => absurd h' (lt_asymm h2)⟩

private theorem step_lt_contra_of_stronger {hs : List H} {h k : H} (hne : h ≠ k)
    (hstr : ModifiesStronger AX.act h k) :
    AX.act h (applyHedges AX.act hs AX.cPos) < AX.act k (applyHedges AX.act hs AX.cPos) ↔
      AX.act k (applyHedges AX.act hs AX.cNeg) < AX.act h (applyHedges AX.act hs AX.cNeg) := by
  let xp := applyHedges AX.act hs AX.cPos
  let xn := applyHedges AX.act hs AX.cNeg
  change AX.act h xp < AX.act k xp ↔ AX.act k xn < AX.act h xn
  have hne_p : AX.act h xp ≠ AX.act k xp := fun heq => hne (AX.act_inj_hedge heq)
  have hne_n : AX.act k xn ≠ AX.act h xn := fun heq => hne (AX.act_inj_hedge heq.symm)
  have hsign_k : (xp < AX.act k xp) ↔ (AX.act k xn < xn) := AX.step_sign_contra hs k
  rcases hstr xp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hkp : xp < AX.act k xp := lt_of_le_of_ne h1 (AX.free k xp).symm
    have hkn : AX.act k xn < xn := hsign_k.mp hkp
    have hlt_p : AX.act k xp < AX.act h xp := lt_of_le_of_ne h2 hne_p.symm
    rcases hstr xn with ⟨h3, _⟩ | ⟨h3, _⟩
    · exact absurd h3 (not_le_of_gt hkn)
    · have hlt_n : AX.act h xn < AX.act k xn := lt_of_le_of_ne h3 hne_n.symm
      exact ⟨fun h' => absurd h' (lt_asymm hlt_p), fun h' => absurd h' (lt_asymm hlt_n)⟩
  · have hkp : AX.act k xp < xp := lt_of_le_of_ne h2 (AX.free k xp)
    have hkn : xn < AX.act k xn := by
      rcases AX.act_comparable k xn with h3 | h3
      · exact absurd (hsign_k.mpr (lt_of_le_of_ne h3 (AX.free k xn))) (lt_asymm hkp)
      · exact lt_of_le_of_ne h3 (AX.free k xn).symm
    have hlt_p : AX.act h xp < AX.act k xp := lt_of_le_of_ne h1 hne_p
    rcases hstr xn with ⟨_, h4⟩ | ⟨_, h4⟩
    · have hlt_n : AX.act k xn < AX.act h xn := lt_of_le_of_ne h4 hne_n
      exact ⟨fun _ => hlt_n, fun _ => hlt_p⟩
    · exact absurd h4 (not_le_of_gt hkn)

private theorem step_lt_contra_of_converse {hs : List H} {h k : H}
    (hconv : IsConverse AX.act h k) :
    AX.act h (applyHedges AX.act hs AX.cPos) < AX.act k (applyHedges AX.act hs AX.cPos) ↔
      AX.act k (applyHedges AX.act hs AX.cNeg) < AX.act h (applyHedges AX.act hs AX.cNeg) := by
  let xp := applyHedges AX.act hs AX.cPos
  let xn := applyHedges AX.act hs AX.cNeg
  change AX.act h xp < AX.act k xp ↔ AX.act k xn < AX.act h xn
  have hsign_h : (xp < AX.act h xp) ↔ (AX.act h xn < xn) := AX.step_sign_contra hs h
  have hsign_k : (xp < AX.act k xp) ↔ (AX.act k xn < xn) := AX.step_sign_contra hs k
  rcases AX.act_comparable h xp with hle | hge
  · have hlt_hp : AX.act h xp < xp := lt_of_le_of_ne hle (AX.free h xp)
    have hgt_kp : xp < AX.act k xp := lt_of_le_of_ne ((hconv xp).mp hle) (AX.free k xp).symm
    have hlt_kn : AX.act k xn < xn := hsign_k.mp hgt_kp
    have hgt_hn : xn < AX.act h xn := by
      rcases AX.act_comparable h xn with h3 | h3
      · exact absurd (hsign_h.mpr (lt_of_le_of_ne h3 (AX.free h xn))) (lt_asymm hlt_hp)
      · exact lt_of_le_of_ne h3 (AX.free h xn).symm
    exact ⟨fun _ => lt_trans hlt_kn hgt_hn, fun _ => lt_trans hlt_hp hgt_kp⟩
  · have hgt_hp : xp < AX.act h xp := lt_of_le_of_ne hge (AX.free h xp).symm
    have hlt_hn : AX.act h xn < xn := hsign_h.mp hgt_hp
    have hgt_kn : xn < AX.act k xn :=
      lt_of_le_of_ne ((hconv xn).mp (le_of_lt hlt_hn)) (AX.free k xn).symm
    have hlt_kp : AX.act k xp < xp := by
      rcases AX.act_comparable k xp with h3 | h3
      · exact lt_of_le_of_ne h3 (AX.free k xp)
      · exact absurd ((hconv xp).mpr h3) (not_le_of_gt hgt_hp)
    exact ⟨fun h' => absurd h' (lt_asymm (lt_trans hlt_kp hgt_hp)),
      fun h' => absurd h' (lt_asymm (lt_trans hlt_hn hgt_kn))⟩

private theorem lt_flip_of_iff {a₁ b₁ a₂ b₂ : X} (hne₁ : a₁ ≠ b₁) (hne₂ : a₂ ≠ b₂)
    (htot₁ : a₁ ≤ b₁ ∨ b₁ ≤ a₁) (htot₂ : a₂ ≤ b₂ ∨ b₂ ≤ a₂)
    (h : b₁ < a₁ ↔ a₂ < b₂) : a₁ < b₁ ↔ b₂ < a₂ := by
  have h1 : a₁ < b₁ ↔ ¬ b₁ < a₁ :=
    ⟨lt_asymm, fun hnot => htot₁.elim (fun hle => lt_of_le_of_ne hle hne₁)
      (fun hge => absurd (lt_of_le_of_ne hge hne₁.symm) hnot)⟩
  have h2 : b₂ < a₂ ↔ ¬ a₂ < b₂ :=
    ⟨lt_asymm, fun hnot => htot₂.elim (fun hle => absurd (lt_of_le_of_ne hle hne₂) hnot)
      (fun hge => lt_of_le_of_ne hge hne₂.symm)⟩
  rw [h1, h2, h]

private theorem opt_lt_contra (hs : List H) (o₁ o₂ : Option H) :
    applyOptHedge AX.act o₁ (applyHedges AX.act hs AX.cPos) <
      applyOptHedge AX.act o₂ (applyHedges AX.act hs AX.cPos) ↔
    applyOptHedge AX.act o₂ (applyHedges AX.act hs AX.cNeg) <
      applyOptHedge AX.act o₁ (applyHedges AX.act hs AX.cNeg) := by
  let xp := applyHedges AX.act hs AX.cPos
  let xn := applyHedges AX.act hs AX.cNeg
  cases o₁ with
  | none =>
    cases o₂ with
    | none => simp [applyOptHedge]
    | some k => exact AX.step_sign_contra hs k
  | some h =>
    cases o₂ with
    | none =>
      have hiff : (xp < AX.act h xp) ↔ (AX.act h xn < xn) := AX.step_sign_contra hs h
      change AX.act h xp < xp ↔ xn < AX.act h xn
      constructor
      · intro hlt
        rcases AX.act_comparable h xn with hle | hge
        · exact absurd (hiff.mpr (lt_of_le_of_ne hle (AX.free h xn))) (lt_asymm hlt)
        · exact lt_of_le_of_ne hge (AX.free h xn).symm
      · intro hlt
        rcases AX.act_comparable h xp with hle | hge
        · exact lt_of_le_of_ne hle (AX.free h xp)
        · exact absurd (hiff.mp (lt_of_le_of_ne hge (AX.free h xp).symm)) (lt_asymm hlt)
    | some k =>
      by_cases hhk : h = k
      · subst hhk; simp [applyOptHedge]
      · have hne_p : AX.act h xp ≠ AX.act k xp := fun heq => hhk (AX.act_inj_hedge heq)
        have hne_n : AX.act h xn ≠ AX.act k xn := fun heq => hhk (AX.act_inj_hedge heq)
        have htot_p := AX.toLinSymHedgeAlgebra.total_order (AX.act h xp) (AX.act k xp)
        have htot_n := AX.toLinSymHedgeAlgebra.total_order (AX.act h xn) (AX.act k xn)
        rcases AX.hedge_split h with hp | hn
        · rcases AX.hedge_split k with kp | kn
          · rcases AX.pos_linear hp kp with hstr | hstr
            · exact AX.step_lt_contra_of_stronger hhk hstr
            · exact lt_flip_of_iff hne_p hne_n htot_p htot_n
                (AX.step_lt_contra_of_stronger (Ne.symm hhk) hstr)
          · exact AX.step_lt_contra_of_converse (AX.converse_pos_neg hp kn)
        · rcases AX.hedge_split k with kp | kn
          · exact lt_flip_of_iff hne_p hne_n htot_p htot_n
              (AX.step_lt_contra_of_converse (AX.converse_pos_neg kp hn))
          · rcases AX.neg_linear hn kn with hstr | hstr
            · exact AX.step_lt_contra_of_stronger hhk hstr
            · exact lt_flip_of_iff hne_p hne_n htot_p htot_n
                (AX.step_lt_contra_of_stronger (Ne.symm hhk) hstr)

/-- The contradictory map `x ↦ x̄` is strictly order-reversing on a free `lin-HA`. -/
theorem contra_lt_contra_iff (x y : X) : AX.contra y < AX.contra x ↔ x < y := by
  rcases AX.toLinSymHedgeAlgebra.mem_generated_cNeg_or_cPos x with ⟨hs, rfl⟩ | ⟨hs, rfl⟩ <;>
    rcases AX.toLinSymHedgeAlgebra.mem_generated_cNeg_or_cPos y with ⟨ks, rfl⟩ | ⟨ks, rfl⟩
  · rw [AX.contra_applyHedges_cNeg hs, AX.contra_applyHedges_cNeg ks]
    rcases AX.toHedgeAlgebra.canonical_rep_compare (AX.isCanonicalRep_all hs AX.cNeg)
      (AX.isCanonicalRep_all ks AX.cNeg) with ⟨j₁, hj₁, hpre₁, hmax₁, _, hlt₁, _⟩
    rcases AX.toHedgeAlgebra.canonical_rep_compare (AX.isCanonicalRep_all ks AX.cPos)
      (AX.isCanonicalRep_all hs AX.cPos) with ⟨j₂, hj₂, hpre₂, hmax₂, _, hlt₂, _⟩
    have hj_eq : j₁ = j₂ := le_antisymm
      (hmax₂ j₁ (by rw [min_comm]; exact hj₁) fun i hi => (hpre₁ i hi).symm)
      (hmax₁ j₂ (by rw [min_comm]; exact hj₂) fun i hi => (hpre₂ i hi).symm)
    subst hj_eq
    have htake : hs.take j₁ = ks.take j₁ := by
      apply List.ext_getElem?
      intro i
      rw [List.getElem?_take, List.getElem?_take]
      split
      · rename_i hi; exact hpre₁ i hi
      · rfl
    rw [hlt₂, hlt₁]
    unfold HedgeAlgebra.suffix
    rw [← htake]
    exact AX.opt_lt_contra (hs.take j₁) ks[j₁]? hs[j₁]?
  · rw [AX.contra_applyHedges_cNeg hs, AX.contra_applyHedges_cPos ks]
    have h1 := AX.toLinSymHedgeAlgebra.lt_of_cNeg_of_cPos ⟨hs, rfl⟩ ⟨ks, rfl⟩
    have h2 := AX.toLinSymHedgeAlgebra.lt_of_cNeg_of_cPos ⟨ks, rfl⟩ ⟨hs, rfl⟩
    exact ⟨fun _ => h1, fun _ => h2⟩
  · rw [AX.contra_applyHedges_cPos hs, AX.contra_applyHedges_cNeg ks]
    have h1 := AX.toLinSymHedgeAlgebra.lt_of_cNeg_of_cPos ⟨ks, rfl⟩ ⟨hs, rfl⟩
    have h2 := AX.toLinSymHedgeAlgebra.lt_of_cNeg_of_cPos ⟨hs, rfl⟩ ⟨ks, rfl⟩
    exact ⟨fun h => absurd h (lt_asymm h2), fun h => absurd h (lt_asymm h1)⟩
  · rw [AX.contra_applyHedges_cPos hs, AX.contra_applyHedges_cPos ks]
    rcases AX.toHedgeAlgebra.canonical_rep_compare (AX.isCanonicalRep_all hs AX.cPos)
      (AX.isCanonicalRep_all ks AX.cPos) with ⟨j₁, hj₁, hpre₁, hmax₁, _, hlt₁, _⟩
    rcases AX.toHedgeAlgebra.canonical_rep_compare (AX.isCanonicalRep_all ks AX.cNeg)
      (AX.isCanonicalRep_all hs AX.cNeg) with ⟨j₂, hj₂, hpre₂, hmax₂, _, hlt₂, _⟩
    have hj_eq : j₁ = j₂ := le_antisymm
      (hmax₂ j₁ (by rw [min_comm]; exact hj₁) fun i hi => (hpre₁ i hi).symm)
      (hmax₁ j₂ (by rw [min_comm]; exact hj₂) fun i hi => (hpre₂ i hi).symm)
    subst hj_eq
    have htake : hs.take j₁ = ks.take j₁ := by
      apply List.ext_getElem?
      intro i
      rw [List.getElem?_take, List.getElem?_take]
      split
      · rename_i hi; exact hpre₁ i hi
      · rfl
    rw [hlt₂, hlt₁]
    unfold HedgeAlgebra.suffix
    rw [← htake]
    exact (AX.opt_lt_contra (hs.take j₁) hs[j₁]? ks[j₁]?).symm

theorem contra_le_contra_iff (x y : X) : AX.contra y ≤ AX.contra x ↔ x ≤ y := by
  have htot := AX.toLinSymHedgeAlgebra.total_order
  constructor
  · intro hle
    rcases htot x y with hxy | hyx
    · exact hxy
    · rcases eq_or_lt_of_le hyx with rfl | hlt
      · exact le_refl _
      · exact absurd hle (not_le_of_gt ((AX.contra_lt_contra_iff y x).mpr hlt))
  · intro hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_refl _
    · exact le_of_lt ((AX.contra_lt_contra_iff x y).mpr hlt)

/-- Extended negation on `TruthDomain X` (`¬⊥ = ⊤`, `¬⊤ = ⊥`, `¬W = W`, `¬x = x̄`). -/
@[expose]
noncomputable def truthDomainNeg : TruthDomain X → TruthDomain X
  | .bot => .top
  | .val x => .val (AX.contra x)
  | .neutral => .neutral
  | .top => .bot

end FreeLinSymHedgeAlgebra

/-! ### Linguistic Truth Domains and Gödel Logical Connectives (`main.tex:144-174`) -/

/-- A linguistic truth domain (`logical_connections`, `main.tex:144-152`) equipped with a linear
order, bounds `⊥ < W < ⊤`, neutral truth value `W`, and involutive order-reversing negation. -/
class LinguisticTruthDomain (τ : Type u) extends LinearOrder τ, BoundedOrder τ where
  /-- Neutral (middle) truth value `W`. -/
  neutral : τ
  /-- Linguistic negation `¬α = ᾱ`. -/
  lneg : τ → τ
  /-- `⊥ < W`. -/
  bot_lt_neutral : (⊥ : τ) < neutral
  /-- `W < ⊤`. -/
  neutral_lt_top : neutral < (⊤ : τ)
  /-- Double negation `¬(¬α) = α`. -/
  lneg_lneg : ∀ a : τ, lneg (lneg a) = a
  /-- Order-reversing property of negation. -/
  lneg_le_lneg_iff : ∀ a b : τ, lneg b ≤ lneg a ↔ a ≤ b
  /-- Fixed-point property `¬W = W`. -/
  lneg_neutral : lneg neutral = neutral

namespace LinguisticTruthDomain

variable {τ : Type u} [LinguisticTruthDomain τ]

/-- Gödel conjunction (t-norm) `α ∧ β = min(α, β)` (`main.tex:137, 148`). -/
def land (a b : τ) : τ := a ⊓ b

/-- Gödel disjunction (t-conorm) `α ∨ β = max(α, β)` (`main.tex:138, 148`). -/
def lor (a b : τ) : τ := a ⊔ b

/-- Linguistic implication `α → β = (¬α) ∨ β` (`main.tex:150`). -/
def limp (a b : τ) : τ := lor (lneg a) b

/-- Linguistic biconditional `α ↔ β = (α → β) ∧ (β → α)` (`main.tex:275`). -/
def liff (a b : τ) : τ := land (limp a b) (limp b a)

theorem land_eq_inf (a b : τ) : land a b = a ⊓ b := by unfold land; rfl

theorem lor_eq_sup (a b : τ) : lor a b = a ⊔ b := by unfold lor; rfl

theorem limp_eq_lor_lneg (a b : τ) : limp a b = lor (lneg a) b := by unfold limp; rfl

theorem liff_eq_land_limp (a b : τ) : liff a b = land (limp a b) (limp b a) := by unfold liff; rfl

theorem lneg_lt_lneg_iff (a b : τ) : lneg b < lneg a ↔ a < b := by
  simp only [lt_iff_le_not_ge, lneg_le_lneg_iff]

theorem lneg_lt_neutral_iff (a : τ) : lneg a < neutral ↔ neutral < a := by
  have h := lneg_lt_lneg_iff neutral a
  rwa [lneg_neutral] at h

theorem neutral_lt_lneg_iff (a : τ) : neutral < lneg a ↔ a < neutral := by
  have h := lneg_lt_lneg_iff a neutral
  rwa [lneg_neutral] at h

theorem lneg_le_neutral_iff (a : τ) : lneg a ≤ neutral ↔ neutral ≤ a := by
  have h := lneg_le_lneg_iff neutral a
  rwa [lneg_neutral] at h

theorem neutral_le_lneg_iff (a : τ) : neutral ≤ lneg a ↔ a ≤ neutral := by
  have h := lneg_le_lneg_iff a neutral
  rwa [lneg_neutral] at h

theorem lneg_bot : lneg (⊥ : τ) = ⊤ := by
  apply le_antisymm le_top
  rw [← lneg_lneg (⊤ : τ), lneg_le_lneg_iff]
  exact bot_le

theorem lneg_top : lneg (⊤ : τ) = ⊥ := by
  rw [← lneg_bot, lneg_lneg]

theorem lneg_land (a b : τ) : lneg (land a b) = lor (lneg a) (lneg b) := by
  unfold land lor
  rcases le_total a b with h | h
  · rw [inf_eq_left.mpr h, sup_eq_left.mpr ((lneg_le_lneg_iff a b).mpr h)]
  · rw [inf_eq_right.mpr h, sup_eq_right.mpr ((lneg_le_lneg_iff b a).mpr h)]

theorem lneg_lor (a b : τ) : lneg (lor a b) = land (lneg a) (lneg b) := by
  unfold land lor
  rcases le_total a b with h | h
  · rw [sup_eq_right.mpr h, inf_eq_right.mpr ((lneg_le_lneg_iff a b).mpr h)]
  · rw [sup_eq_left.mpr h, inf_eq_left.mpr ((lneg_le_lneg_iff b a).mpr h)]

/-- **Proposition (`pros:property_connection`, `main.tex:154-174`)**:
Double negation, commutativity, associativity, and distributivity of linguistic connectives on
any linguistic truth domain. -/
theorem connective_properties (a b c : τ) :
    lneg (lneg a) = a ∧
    land a b = land b a ∧
    lor a b = lor b a ∧
    land (land a b) c = land a (land b c) ∧
    lor (lor a b) c = lor a (lor b c) ∧
    land a (lor b c) = lor (land a b) (land a c) ∧
    lor a (land b c) = land (lor a b) (lor a c) :=
  ⟨lneg_lneg a, inf_comm a b, sup_comm a b, inf_assoc a b c, sup_assoc a b c,
    inf_sup_left a b c, sup_inf_left a b c⟩

end LinguisticTruthDomain

/-- Every free linear symmetrical hedge algebra yields a `LinguisticTruthDomain` on its extended
truth domain `TruthDomain X` (`main.tex:119-152`). -/
@[expose, instance_reducible]
noncomputable def FreeLinSymHedgeAlgebra.toLinguisticTruthDomain {X : Type u} {H : Type v}
    [PartialOrder X] (AX : FreeLinSymHedgeAlgebra X H) :
    LinguisticTruthDomain (TruthDomain X) :=
  let _ := AX.toLinSymHedgeAlgebra.truthDomainLinearOrder
  { toLinearOrder := AX.toLinSymHedgeAlgebra.truthDomainLinearOrder
    bot := .bot
    bot_le := fun a => show TruthDomain.le AX.toLinSymHedgeAlgebra .bot a from by
      unfold TruthDomain.le; trivial
    top := .top
    le_top := fun a => show TruthDomain.le AX.toLinSymHedgeAlgebra a .top from by
      cases a <;> unfold TruthDomain.le <;> trivial
    neutral := .neutral
    lneg := AX.truthDomainNeg
    bot_lt_neutral := lt_of_le_of_ne
      (show TruthDomain.le AX.toLinSymHedgeAlgebra .bot .neutral from by
        unfold TruthDomain.le; trivial)
      (by intro h; cases h)
    neutral_lt_top := lt_of_le_of_ne
      (show TruthDomain.le AX.toLinSymHedgeAlgebra .neutral .top from by
        unfold TruthDomain.le; trivial)
      (by intro h; cases h)
    lneg_lneg := fun a => by
      cases a with
      | bot => rfl
      | val x => simp [truthDomainNeg, AX.contra_contra]
      | neutral => rfl
      | top => rfl
    lneg_le_lneg_iff := fun a b => by
      change TruthDomain.le AX.toLinSymHedgeAlgebra (AX.truthDomainNeg b) (AX.truthDomainNeg a) ↔
        TruthDomain.le AX.toLinSymHedgeAlgebra a b
      cases a <;> cases b <;>
        simp only [truthDomainNeg, TruthDomain.le, AX.contra_le_contra_iff]
      · rename_i x
        constructor
        · intro h
          rcases AX.toLinSymHedgeAlgebra.mem_generated_cNeg_or_cPos x with h1 | h1
          · exact h1
          · rcases h1 with ⟨hs, rfl⟩
            rw [AX.contra_applyHedges_cPos] at h
            exact absurd h (AX.toLinSymHedgeAlgebra.generated_cNeg_disjoint_cPos ⟨hs, rfl⟩)
        · rintro ⟨hs, rfl⟩
          rw [AX.contra_applyHedges_cNeg]
          exact ⟨hs, rfl⟩
      · rename_i y
        constructor
        · intro h
          rcases AX.toLinSymHedgeAlgebra.mem_generated_cNeg_or_cPos y with h1 | h1
          · rcases h1 with ⟨hs, rfl⟩
            rw [AX.contra_applyHedges_cNeg] at h
            exact absurd ⟨hs, rfl⟩ (AX.toLinSymHedgeAlgebra.generated_cNeg_disjoint_cPos h)
          · exact h1
        · rintro ⟨hs, rfl⟩
          rw [AX.contra_applyHedges_cPos]
          exact ⟨hs, rfl⟩
    lneg_neutral := rfl }

theorem FreeLinSymHedgeAlgebra.toLinguisticTruthDomain_lneg_val {X : Type u} {H : Type v}
    [PartialOrder X] (AX : FreeLinSymHedgeAlgebra X H) (x : X) :
    let _ := AX.toLinguisticTruthDomain
    LinguisticTruthDomain.lneg (TruthDomain.val x) = TruthDomain.val (AX.contra x) := by
  let _ := AX.toLinguisticTruthDomain
  unfold toLinguisticTruthDomain LinguisticTruthDomain.lneg truthDomainNeg
  rfl

theorem FreeLinSymHedgeAlgebra.toLinguisticTruthDomain_val_le_val_iff {X : Type u} {H : Type v}
    [PartialOrder X] (AX : FreeLinSymHedgeAlgebra X H) (x y : X) :
    let _ := AX.toLinguisticTruthDomain
    (TruthDomain.val x : TruthDomain X) ≤ TruthDomain.val y ↔ x ≤ y :=
  AX.toLinSymHedgeAlgebra.truthDomain_val_le_val_iff x y

theorem FreeLinSymHedgeAlgebra.toLinguisticTruthDomain_val_le_neutral_iff {X : Type u} {H : Type v}
    [PartialOrder X] (AX : FreeLinSymHedgeAlgebra X H) (x : X) :
    let _ := AX.toLinguisticTruthDomain
    (TruthDomain.val x : TruthDomain X) ≤ LinguisticTruthDomain.neutral ↔
      x ∈ GeneratedFrom AX.act AX.cNeg := by
  let _ := AX.toLinguisticTruthDomain
  exact AX.toLinSymHedgeAlgebra.truthDomain_val_le_neutral_iff x

theorem FreeLinSymHedgeAlgebra.toLinguisticTruthDomain_neutral_le_val_iff {X : Type u} {H : Type v}
    [PartialOrder X] (AX : FreeLinSymHedgeAlgebra X H) (x : X) :
    let _ := AX.toLinguisticTruthDomain
    (LinguisticTruthDomain.neutral : TruthDomain X) ≤ TruthDomain.val x ↔
      x ∈ GeneratedFrom AX.act AX.cPos := by
  let _ := AX.toLinguisticTruthDomain
  exact AX.toLinSymHedgeAlgebra.truthDomain_neutral_le_val_iff x

end Papers.arxiv_1403_6237
