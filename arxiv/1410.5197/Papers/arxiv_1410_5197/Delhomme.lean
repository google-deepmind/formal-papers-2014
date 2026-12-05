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

public import Papers.arxiv_1410_5197.GrowthRate

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Delhommé's Growth Rate Bounds for Word- and Tree-Automatic Relations

Formalizes Section 4 Proposition (`main.tex:598-606`, Delhommé 2004):
1. For every finite family `Φ` of word-automatic relations over a finite alphabet `Γ`, there exists
   a constant `k : ℕ` such that for any family `Fam` containing arbitrarily large finite sets,
   `ν_Fam^Φ(n) ≤ k · n` for infinitely many `n : ℕ`.
2. For every finite family `Φ` of tree-automatic relations over a finite alphabet `Γ`, there exists
   a constant `k : ℕ` such that for any family `Fam` containing arbitrarily large finite sets,
   `ν_Fam^Φ(n) ≤ n ^ k` for infinitely many `n : ℕ`.

Also provides `WordAutomaticPresentation` and `IsWordAutomatic` used in Section 6 to prove that the
`(ω^2)`-automatic structure `(FinOrdinalWord (ω^2) TriAlpha, f_a, f_b)` is not word-automatic.

## Main definitions

- `WordDFA`, `convolveList`, `WordAutomatonRelFamily`, `WordAutomaticPresentation`,
  `IsWordAutomatic`.
- `BinTree`, `convolveTree`, `TreeBTA`, `TreeAutomatonRelFamily`.

## Main results

- `delhomme_wordAutomatic_growthRate`: Proposition (`main.tex:598-601`, Delhommé 2004).
- `delhomme_treeAutomatic_growthRate`: Proposition (`main.tex:603-606`, Delhommé 2004).
-/

namespace Papers.arxiv_1410_5197

open Set

universe u v w m

public section

/-! ### Word-Automatic Relations and Presentations -/

/-- A deterministic finite automaton on finite words `List A`. -/
structure WordDFA (Q : Type w) (A : Type v) where
  /-- Initial state. -/
  init : Q
  /-- Deterministic transition function. -/
  step : Q → A → Q
  /-- Set of accepting states. -/
  accept : Set Q

/-- State reached by `A` from `q` after reading `u`. -/
def WordDFA.eval {Q : Type w} {A : Type v} (M : WordDFA Q A) (q : Q) (u : List A) : Q :=
  u.foldl M.step q

theorem WordDFA.eval_nil {Q : Type w} {A : Type v} (M : WordDFA Q A) (q : Q) :
    M.eval q [] = q := by rfl

theorem WordDFA.eval_cons {Q : Type w} {A : Type v} (M : WordDFA Q A) (q : Q)
    (a : A) (u : List A) :
    M.eval q (a :: u) = M.eval (M.step q a) u := by rfl

theorem WordDFA.eval_append {Q : Type w} {A : Type v} (M : WordDFA Q A) (q : Q)
    (u v : List A) :
    M.eval q (u ++ v) = M.eval (M.eval q u) v :=
  List.foldl_append

/-- Word acceptance `M.eval M.init u ∈ M.accept`. -/
def WordDFA.accepts {Q : Type w} {A : Type v} (M : WordDFA Q A) (u : List A) : Prop :=
  M.eval M.init u ∈ M.accept

theorem WordDFA.accepts_iff {Q : Type w} {A : Type v} (M : WordDFA Q A) (u : List A) :
    M.accepts u ↔ M.eval M.init u ∈ M.accept := by rfl

/-- Synchronous padded convolution of an `r`-tuple of finite words `ws : Fin r → List Γ`. -/
def convolveList {Γ : Type v} {r : ℕ} (ws : Fin r → List Γ) : List (Fin r → Option Γ) :=
  (List.range (Finset.univ.sup fun i => (ws i).length)).map (fun k i => (ws i)[k]?)

theorem convolveList_singleton {Γ : Type v} (w : List Γ) :
    convolveList (Fin.cons w Fin.elim0) = w.map (fun c _ => some c) := by
  have hsup : (Finset.univ.sup fun i : Fin 1 =>
      (Fin.cons (α := fun _ => List Γ) w Fin.elim0 i).length) = w.length := by
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_; fin_cases i; exact le_rfl
    · exact Finset.le_sup (f := fun i : Fin 1 =>
        (Fin.cons (α := fun _ => List Γ) w Fin.elim0 i).length) (Finset.mem_univ 0)
  rw [convolveList, hsup]
  refine List.ext_getElem (by simp) fun k h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range]
  funext i; fin_cases i
  have hk : k < w.length := by simpa only [List.length_map, List.length_range] using h1
  simp [List.getElem?_eq_getElem hk]

/-- A family of word-automatic `(1 + p_i)`-ary relations sharing a common state space `Q`. -/
structure WordAutomatonRelFamily (Q : Type w) (Γ : Type v) (ι : Type*) where
  /-- Number of parameter arguments `p_i`. -/
  paramArity : ι → ℕ
  /-- DFA recognizing the `(p_i + 1)`-ary relation via padded convolution. -/
  aut : ∀ i : ι, WordDFA Q (Fin (paramArity i + 1) → Option Γ)

/-- Convert a `WordAutomatonRelFamily` into a `RelSpec` family on `List Γ`. -/
@[expose] def WordAutomatonRelFamily.toRelSpecs {Q : Type w} {Γ : Type v} {ι : Type*}
    (Φ : WordAutomatonRelFamily Q Γ ι) : ι → RelSpec (List Γ) :=
  fun i =>
    { paramArity := Φ.paramArity i
      rel := fun a e => (Φ.aut i).accepts (convolveList (Fin.cons a e)) }

theorem WordAutomatonRelFamily.toRelSpecs_rel {Q : Type w} {Γ : Type v} {ι : Type*}
    (Φ : WordAutomatonRelFamily Q Γ ι) (i : ι) (a : List Γ) (e : Fin (Φ.paramArity i) → List Γ) :
    (Φ.toRelSpecs i).rel a e ↔ (Φ.aut i).accepts (convolveList (Fin.cons a e)) := by rfl

theorem Indistinguishable_wordToRelSpecs_iff {Q : Type w} {Γ : Type v} {ι : Type*}
    (Φ : WordAutomatonRelFamily Q Γ ι) (E : Set (List Γ)) (a b : List Γ) :
    Indistinguishable Φ.toRelSpecs E a b ↔
      ∀ (i : ι) (e : Fin (Φ.paramArity i) → List Γ), (∀ j, e j ∈ E) →
        ((Φ.aut i).accepts (convolveList (Fin.cons a e)) ↔
         (Φ.aut i).accepts (convolveList (Fin.cons b e))) := by
  rw [Indistinguishable_iff]; rfl

/-- A word-automatic presentation of a relational first-order structure `M`. -/
structure WordAutomaticPresentation (L : FirstOrder.Language.{0, 0}) [L.IsRelational]
    (M : Type m) [L.Structure M] where
  /-- Finite alphabet `Γ`. -/
  Alpha : Type
  /-- Finiteness of the alphabet `Γ`. -/
  [instFintypeAlpha : Fintype Alpha]
  /-- Domain automaton state space. -/
  QDom : Type
  /-- Finiteness of `QDom`. -/
  [instFintypeQDom : Fintype QDom]
  /-- Domain DFA recognizing `L(A_D) ⊆ Γ*`. -/
  domAut : WordDFA QDom Alpha
  /-- Congruence automaton state space. -/
  QEq : Type
  /-- Finiteness of `QEq`. -/
  [instFintypeQEq : Fintype QEq]
  /-- 2-tape congruence DFA recognizing `≈`. -/
  eqAut : WordDFA QEq (Fin 2 → Option Alpha)
  /-- Relation automaton state spaces. -/
  QRel : ∀ {n : ℕ}, L.Relations n → Type
  /-- Finiteness of each `QRel R`. -/
  [instFintypeQRel : ∀ {n} (R : L.Relations n), Fintype (QRel R)]
  /-- `n`-tape relation DFA recognizing `R`. -/
  relAut : ∀ {n : ℕ} (R : L.Relations n), WordDFA (QRel R) (Fin n → Option Alpha)
  /-- Surjective homomorphism `π : L(A_D) → M` with kernel `≈`. -/
  toFun : {w : List Alpha // domAut.accepts w} → M
  surjective : Function.Surjective toFun
  ker_iff : ∀ u v : {w : List Alpha // domAut.accepts w},
    toFun u = toFun v ↔ eqAut.accepts (convolveList ![u.1, v.1])
  rel_iff : ∀ {n : ℕ} (R : L.Relations n) (u : Fin n → {w : List Alpha // domAut.accepts w}),
    FirstOrder.Language.Structure.RelMap R (fun i => toFun (u i)) ↔
      (relAut R).accepts (convolveList (fun i => (u i).1))

instance {L : FirstOrder.Language.{0, 0}} [L.IsRelational] {M : Type m} [L.Structure M]
    (P : WordAutomaticPresentation L M) : Fintype P.Alpha := P.instFintypeAlpha

instance {L : FirstOrder.Language.{0, 0}} [L.IsRelational] {M : Type m} [L.Structure M]
    (P : WordAutomaticPresentation L M) : Fintype P.QDom := P.instFintypeQDom

instance {L : FirstOrder.Language.{0, 0}} [L.IsRelational] {M : Type m} [L.Structure M]
    (P : WordAutomaticPresentation L M) : Fintype P.QEq := P.instFintypeQEq

instance {L : FirstOrder.Language.{0, 0}} [L.IsRelational] {M : Type m} [L.Structure M]
    (P : WordAutomaticPresentation L M) {n : ℕ} (R : L.Relations n) :
    Fintype (P.QRel R) := P.instFintypeQRel R

/-- Predicate stating that a relational first-order structure `M` is word-automatic. -/
def IsWordAutomatic (L : FirstOrder.Language.{0, 0}) [L.IsRelational]
    (M : Type m) [L.Structure M] : Prop :=
  Nonempty (WordAutomaticPresentation L M)

theorem isWordAutomatic_iff {L : FirstOrder.Language.{0, 0}} [L.IsRelational]
    {M : Type m} [L.Structure M] :
    IsWordAutomatic L M ↔ Nonempty (WordAutomaticPresentation L M) := by rfl

/-! ### Finite Enumeration of Words of Bounded Length -/

private def listsOfLengthLe (Γ : Type v) [Fintype Γ] [DecidableEq Γ] : ℕ → Finset (List Γ)
  | 0 => {[]}
  | H + 1 =>
    insert [] ((Finset.univ ×ˢ listsOfLengthLe Γ H).image fun p => p.1 :: p.2)

private theorem mem_listsOfLengthLe {Γ : Type v} [Fintype Γ] [DecidableEq Γ]
    {H : ℕ} {w : List Γ} :
    w ∈ listsOfLengthLe Γ H ↔ w.length ≤ H := by
  induction H generalizing w with
  | zero =>
    simp [listsOfLengthLe]
  | succ H ih =>
    cases w with
    | nil => simp [listsOfLengthLe]
    | cons a t =>
      simp only [listsOfLengthLe, Finset.mem_insert, List.cons_ne_nil, false_or, Finset.mem_image,
        Finset.mem_product, Finset.mem_univ, true_and, List.length_cons, Nat.succ_le_succ_iff]
      constructor
      · rintro ⟨⟨a', t'⟩, ht', hEq⟩
        cases hEq
        exact ih.mp ht'
      · intro hlen
        exact ⟨⟨a, t⟩, ih.mpr hlen, rfl⟩

private theorem card_listsOfLengthLe_le (Γ : Type v) [Fintype Γ] [DecidableEq Γ] (H : ℕ) :
    (listsOfLengthLe Γ H).card ≤ (Fintype.card Γ + 1) ^ (H + 1) := by
  induction H with
  | zero =>
    simp only [listsOfLengthLe, Finset.card_singleton, zero_add, pow_one]
    omega
  | succ H ih =>
    have hcard : (listsOfLengthLe Γ (H + 1)).card ≤
        1 + Fintype.card Γ * (listsOfLengthLe Γ H).card := by
      conv_lhs => unfold listsOfLengthLe
      calc (insert [] ((Finset.univ ×ˢ listsOfLengthLe Γ H).image fun p => p.1 :: p.2)).card
          ≤ ((Finset.univ ×ˢ listsOfLengthLe Γ H).image fun p => p.1 :: p.2).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ (Finset.univ ×ˢ listsOfLengthLe Γ H).card + 1 :=
            Nat.add_le_add_right Finset.card_image_le 1
        _ = 1 + Fintype.card Γ * (listsOfLengthLe Γ H).card := by
            rw [Finset.card_product, Finset.card_univ, Nat.add_comm]
    have hpos : 1 ≤ (Fintype.card Γ + 1) ^ (H + 1) := Nat.one_le_pow _ _ (by omega)
    calc (listsOfLengthLe Γ (H + 1)).card
        ≤ 1 + Fintype.card Γ * (listsOfLengthLe Γ H).card := hcard
      _ ≤ (Fintype.card Γ + 1) ^ (H + 1) +
            Fintype.card Γ * (Fintype.card Γ + 1) ^ (H + 1) :=
          Nat.add_le_add hpos (Nat.mul_le_mul_left _ ih)
      _ = (Fintype.card Γ + 1) ^ (H + 2) := by rw [pow_succ']; ring

/-! ### Word Pumping and Delhommé's Linear Growth-Rate Bound (`main.tex:598-601`) -/

private theorem convolveList_split_tail {Γ : Type v} {p : ℕ}
    (v : List Γ) (e : Fin p → List Γ) {L : ℕ}
    (hL_v : L ≤ v.length) (hL_e : ∀ j : Fin p, (e j).length ≤ L) :
    convolveList (Fin.cons v e) =
      (List.range L).map (fun k => Fin.cons v[k]? (fun j => (e j)[k]?)) ++
      (v.drop L).map (fun a => Fin.cons (some a) (fun _ : Fin p => none)) := by
  have hsup :
      (Finset.univ.sup fun i : Fin (p + 1) =>
        (Fin.cons (α := fun _ => List Γ) v e i).length) = v.length := by
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      refine Fin.cases (by simp) (fun j => ?_) i
      simpa using (hL_e j).trans hL_v
    · exact Finset.le_sup
        (f := fun i : Fin (p + 1) => (Fin.cons (α := fun _ => List Γ) v e i).length)
        (Finset.mem_univ (0 : Fin (p + 1)))
  rw [convolveList, hsup]
  have hrange : List.range v.length = List.range L ++ (List.range (v.length - L)).map (L + ·) := by
    rw [← List.range_add, Nat.add_sub_of_le hL_v]
  rw [hrange, List.map_append]
  congr 1
  · refine List.map_congr_left fun k _ => ?_
    funext i; refine Fin.cases rfl (fun j => rfl) i
  · rw [List.map_map]
    refine List.ext_getElem (by simp) fun t h1 h2 => ?_
    simp only [List.getElem_map, List.getElem_range, Function.comp_apply, List.getElem_drop]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]
      have hlt : L + t < v.length := by simp at h1; omega
      simp [List.getElem?_eq_getElem hlt]
    · simp only [Fin.cons_succ]
      have hge : (e j).length ≤ L + t := (hL_e j).trans (Nat.le_add_right L t)
      exact List.getElem?_eq_none hge

private theorem wordAutomatic_exists_short_indistinguishable {Q : Type w} {Γ : Type v} {ι : Type*}
    [Fintype Q] [Fintype ι]
    (Φ : WordAutomatonRelFamily Q Γ ι) (E : Finset (List Γ)) (v : List Γ) :
    ∃ w : List Γ,
      w.length ≤ E.sup List.length + (Fintype.card Q ^ Fintype.card Q) ^ Fintype.card ι ∧
      Indistinguishable Φ.toRelSpecs (E : Set (List Γ)) v w := by
  classical
  set L := E.sup List.length
  set K := (Fintype.card Q ^ Fintype.card Q) ^ Fintype.card ι
  induction hlen : v.length using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    by_cases hle : v.length ≤ L + K
    · exact ⟨v, hle, indistinguishable_refl _ _ v⟩
    · have hgt : L + K < v.length := not_le.mp hle
      let tail : List Γ := v.drop L
      let pad (idx : ι) (a : Γ) : Fin (Φ.paramArity idx + 1) → Option Γ :=
        Fin.cons (some a) (fun _ => none)
      let sig : Fin (K + 1) → (ι → Q → Q) := fun t idx q =>
        (Φ.aut idx).eval q ((tail.take t.1).map (pad idx))
      have hcard_lt : Fintype.card (ι → Q → Q) < Fintype.card (Fin (K + 1)) := by
        simp only [Fintype.card_fun, Fintype.card_fin, K]
        exact Nat.lt_succ_self _
      obtain ⟨t₁, t₂, hne, hsig⟩ := Fintype.exists_ne_map_eq_of_card_lt sig hcard_lt
      have hex : ∃ a b : ℕ, a < b ∧ b ≤ K ∧
          ∀ (idx : ι) (q : Q),
            (Φ.aut idx).eval q ((tail.take a).map (pad idx)) =
              (Φ.aut idx).eval q ((tail.take b).map (pad idx)) := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt'
        · exact ⟨t₁.1, t₂.1, hlt, Nat.le_of_lt_succ t₂.2,
            fun idx q => congrFun (congrFun hsig idx) q⟩
        · exact ⟨t₂.1, t₁.1, hgt', Nat.le_of_lt_succ t₁.2,
            fun idx q => (congrFun (congrFun hsig idx) q).symm⟩
      obtain ⟨a, b, hab, hbK, heval⟩ := hex
      let v' : List Γ := v.take (L + a) ++ v.drop (L + b)
      have hv'_len : v'.length < v.length := by
        simp only [v', List.length_append, List.length_take, List.length_drop]
        omega
      have hv'_ge_L : L ≤ v'.length := by
        simp only [v', List.length_append, List.length_take, List.length_drop]
        omega
      have hsim : Indistinguishable Φ.toRelSpecs (E : Set (List Γ)) v v' := by
        rw [Indistinguishable_iff]
        intro idx e he
        dsimp only [WordAutomatonRelFamily.toRelSpecs] at e he ⊢
        have hLe : ∀ j, (e j).length ≤ L := fun j => Finset.le_sup (f := List.length) (he j)
        rw [convolveList_split_tail v e (by omega) hLe,
          convolveList_split_tail v' e hv'_ge_L hLe]
        have hpref :
            (List.range L).map
              (fun k => Fin.cons (α := fun _ => Option Γ) v[k]? (fun j => (e j)[k]?)) =
            (List.range L).map
              (fun k => Fin.cons (α := fun _ => Option Γ) v'[k]? (fun j => (e j)[k]?)) := by
          refine List.map_congr_left fun k hk => ?_
          have hkL : k < L := List.mem_range.mp hk
          have hkv : k < L + a := by omega
          have hkv' : k < (v.take (L + a)).length := by simp; omega
          have hget : v'[k]? = v[k]? := by
            simp only [v', List.getElem?_append_left hkv', List.getElem?_take_of_lt hkv]
          rw [hget]
        have htail_v : v.drop L = tail.take b ++ tail.drop b := (List.take_append_drop b tail).symm
        have htail_v' : v'.drop L = tail.take a ++ tail.drop b := by
          simp only [v', tail, List.drop_append, List.length_take,
            Nat.min_eq_left (by omega : L + a ≤ v.length)]
          have h1 : (v.take (L + a)).drop L = (v.drop L).take a := by
            rw [List.drop_take, Nat.add_sub_cancel_left]
          have h2 : L - (L + a) = 0 := by omega
          rw [h1, h2, List.drop_zero, List.drop_drop]
        rw [hpref, htail_v, htail_v', List.map_append, List.map_append]
        rw [WordDFA.accepts_iff, WordDFA.accepts_iff,
          WordDFA.eval_append, WordDFA.eval_append,
          WordDFA.eval_append, WordDFA.eval_append]
        have heq := heval idx ((Φ.aut idx).eval (Φ.aut idx).init
          ((List.range L).map fun k => Fin.cons v'[k]? fun j => (e j)[k]?))
        rw [heq]
      obtain ⟨w, hwlen, hwsim⟩ := ih v'.length (hlen ▸ hv'_len) v' rfl
      exact ⟨w, hwlen, indistinguishable_trans hsim hwsim⟩

/-- **Delhommé's Word-Automatic Growth Rate Bound (`main.tex:598-601`, Delhommé 2004)**:
for every finite family `Φ` of word-automatic relations over a finite alphabet `Γ`, there exists a
constant `k : ℕ` such that for every family `Fam ⊆ P(Γ*)` containing arbitrarily large finite sets,
there are infinitely many `n ∈ ℕ` with `ν_Fam^Φ(n) ≤ k · n`. -/
theorem delhomme_wordAutomatic_growthRate {Q : Type w} {Γ : Type v} {ι : Type*}
    [Finite Q] [Finite Γ] [Finite ι]
    (Φ : WordAutomatonRelFamily Q Γ ι) :
    ∃ k : ℕ, ∀ (Fam : Set (Set (List Γ))),
      (∀ N : ℕ, ∃ E ∈ Fam, E.Finite ∧ N < E.ncard) →
      ∀ N : ℕ, ∃ n ≥ N, ∃ r : ℕ,
        growthRate Φ.toRelSpecs Fam n = (r : ℕ∞) ∧ r ≤ k * n := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Fintype Γ := Fintype.ofFinite Γ
  let _ : Fintype ι := Fintype.ofFinite ι
  set K := (Fintype.card Q ^ Fintype.card Q) ^ Fintype.card ι
  set b := (Fintype.card Γ + 1) ^ K
  refine ⟨b + 1, fun Fam hFam_large N => ?_⟩
  by_contra hcontra
  push Not at hcontra
  obtain ⟨F₀, hF₀mem, hF₀fin, hF₀card⟩ := hFam_large (max N 1)
  have hF₀N : N ≤ F₀.ncard := (le_max_left N 1).trans hF₀card.le
  have hF₀1 : 1 ≤ F₀.ncard := (le_max_right N 1).trans hF₀card.le
  set L₀ := hF₀fin.toFinset.sup List.length
  have hstep : ∀ (i : ℕ) (F : Set (List Γ)),
      F ∈ Fam → F.Finite → N ≤ F.ncard → 1 ≤ F.ncard →
      (∀ w ∈ F, w.length ≤ L₀ + i * K) →
      ∃ F' : Set (List Γ),
        F' ∈ Fam ∧ F'.Finite ∧ N ≤ F'.ncard ∧ 1 ≤ F'.ncard ∧
        (b + 1) * F.ncard < F'.ncard ∧
        ∀ w ∈ F', w.length ≤ L₀ + (i + 1) * K := by
    intro i F hFmem hFfin hFN hF1 hFlen
    let s : Setoid (List Γ) :=
      ⟨Indistinguishable Φ.toRelSpecs F,
        ⟨indistinguishable_refl _ _, indistinguishable_symm, indistinguishable_trans⟩⟩
    have hrep_ex : ∀ q : Quotient s, ∃ w : List Γ,
        w.length ≤ hFfin.toFinset.sup List.length + K ∧
        Indistinguishable Φ.toRelSpecs F (Quotient.out q) w := fun q => by
      have h := wordAutomatic_exists_short_indistinguishable Φ hFfin.toFinset (Quotient.out q)
      rwa [hFfin.coe_toFinset] at h
    let rep : Quotient s → List Γ := fun q => Classical.choose (hrep_ex q)
    let G : Set (List Γ) := Set.range rep
    have hGmax : IsMaximalFree Φ.toRelSpecs F G := by
      rw [isMaximalFree_iff]
      refine ⟨?_, ?_⟩
      · rw [isFree_iff]
        rintro _ ⟨q₁, rfl⟩ _ ⟨q₂, rfl⟩ hne hsim
        apply hne; congr 1
        have h1 := indistinguishable_trans (Classical.choose_spec (hrep_ex q₁)).2
          (indistinguishable_trans hsim
            (indistinguishable_symm (Classical.choose_spec (hrep_ex q₂)).2))
        have hq : Quotient.mk s (Quotient.out q₁) = Quotient.mk s (Quotient.out q₂) :=
          Quotient.sound h1
        rwa [Quotient.out_eq, Quotient.out_eq] at hq
      · intro a
        refine ⟨rep (Quotient.mk s a), ⟨Quotient.mk s a, rfl⟩, ?_⟩
        exact indistinguishable_trans
          (Quotient.exact (Quotient.out_eq (Quotient.mk s a)).symm)
          (Classical.choose_spec (hrep_ex (Quotient.mk s a))).2
    have hsup_le : hFfin.toFinset.sup List.length ≤ L₀ + i * K :=
      Finset.sup_le fun w hw => hFlen w (hFfin.mem_toFinset.mp hw)
    have hGlen : ∀ w ∈ G, w.length ≤ L₀ + (i + 1) * K := by
      rintro _ ⟨q, rfl⟩
      have h1 := (Classical.choose_spec (hrep_ex q)).1
      calc (rep q).length ≤ hFfin.toFinset.sup List.length + K := h1
        _ ≤ L₀ + i * K + K := Nat.add_le_add_right hsup_le K
        _ = L₀ + (i + 1) * K := by rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    have hGsub : G ⊆ (listsOfLengthLe Γ (L₀ + (i + 1) * K) : Set (List Γ)) :=
      fun w hw => Finset.mem_coe.mpr (mem_listsOfLengthLe.mpr (hGlen w hw))
    have hGfin : G.Finite := (listsOfLengthLe Γ (L₀ + (i + 1) * K)).finite_toSet.subset hGsub
    have hgr_le : growthRate Φ.toRelSpecs Fam F.ncard ≤ restrictCard Fam G := by
      rw [growthRate_eq]
      calc (⨅ (E : Set _) (_ : E ∈ Fam) (_ : E.encard = (F.ncard : ℕ∞)),
              growthRateOn Φ.toRelSpecs Fam E)
          ≤ growthRateOn Φ.toRelSpecs Fam F :=
            iInf_le_of_le F (iInf_le_of_le hFmem (iInf_le_of_le hFfin.cast_ncard_eq.symm le_rfl))
        _ ≤ restrictCard Fam G := by
            rw [growthRateOn_eq]; exact iInf_le_of_le G (iInf_le_of_le hGmax le_rfl)
    have hrc_lt_top : restrictCard Fam G < ⊤ := by
      rw [restrictCard_eq]
      have hle : (⨆ (S : Set _) (_ : S ∈ Fam) (_ : S ⊆ G), S.encard) ≤ G.encard := by
        simp only [iSup_le_iff]; intro S _ hSG; exact Set.encard_le_encard hSG
      exact hle.trans_lt (Set.encard_lt_top_iff.mpr hGfin)
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (hgr_le.trans_lt hrc_lt_top).ne
    have hr_gt : (b + 1) * F.ncard < r := hcontra F.ncard hFN r hr.symm
    have hr_le_rc : (r : ℕ∞) ≤ restrictCard Fam G := by rwa [← hr] at hgr_le
    have hexF' : ∃ F' ∈ Fam, F' ⊆ G ∧ (r : ℕ∞) ≤ F'.encard := by
      by_contra hnone
      push Not at hnone
      have hr0 : 0 < r := lt_of_le_of_lt (Nat.zero_le _) hr_gt
      have hle_pred : restrictCard Fam G ≤ ((r - 1 : ℕ) : ℕ∞) := by
        rw [restrictCard_eq]; simp only [iSup_le_iff]
        intro S hSm hSG
        have hSlt : S.encard < (r : ℕ∞) := hnone S hSm hSG
        obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp
          (Set.encard_lt_top_iff.mpr (hGfin.subset hSG)).ne
        rw [← hm] at hSlt ⊢
        exact Nat.cast_le.mpr (Nat.le_sub_one_of_lt (Nat.cast_lt.mp hSlt))
      have : r ≤ r - 1 := Nat.cast_le.mp (hr_le_rc.trans hle_pred)
      omega
    obtain ⟨F', hF'mem, hF'G, hF'r⟩ := hexF'
    have hF'fin : F'.Finite := hGfin.subset hF'G
    rw [hF'fin.cast_ncard_eq.symm] at hF'r
    have hr_le_F' : r ≤ F'.ncard := Nat.cast_le.mp hF'r
    have hlt_F' : (b + 1) * F.ncard < F'.ncard := hr_gt.trans_le hr_le_F'
    have hF_le_F' : F.ncard ≤ F'.ncard := by
      have : F.ncard ≤ (b + 1) * F.ncard := Nat.le_mul_of_pos_left _ (Nat.succ_pos b)
      omega
    exact ⟨F', hF'mem, hF'fin, hFN.trans hF_le_F', hF1.trans hF_le_F', hlt_F',
      fun w hw => hGlen w (hF'G hw)⟩
  have hseq : ∀ i : ℕ, ∃ F : Set (List Γ),
      F ∈ Fam ∧ F.Finite ∧ N ≤ F.ncard ∧ 1 ≤ F.ncard ∧
      (b + 1) ^ i ≤ F.ncard ∧ ∀ w ∈ F, w.length ≤ L₀ + i * K := by
    intro i
    induction i with
    | zero =>
      exact ⟨F₀, hF₀mem, hF₀fin, hF₀N, hF₀1, by simpa using hF₀1, fun w hw => by
        simpa [L₀] using Finset.le_sup (f := List.length) (hF₀fin.mem_toFinset.mpr hw)⟩
    | succ i ih =>
      obtain ⟨F, hFmem, hFfin, hFN, hF1, hFpow, hFlen⟩ := ih
      obtain ⟨F', hF'mem, hF'fin, hF'N, hF'1, hlt, hF'len⟩ :=
        hstep i F hFmem hFfin hFN hF1 hFlen
      refine ⟨F', hF'mem, hF'fin, hF'N, hF'1, ?_, hF'len⟩
      calc (b + 1) ^ (i + 1) = (b + 1) * (b + 1) ^ i := pow_succ' _ _
        _ ≤ (b + 1) * F.ncard := Nat.mul_le_mul_left _ hFpow
        _ ≤ F'.ncard := hlt.le
  have hb_pos : 0 < b := Nat.one_le_pow _ _ (by omega)
  have hc_gt : (1 : ℝ) < ((b + 1 : ℕ) : ℝ) / (b : ℝ) := by
    rw [one_lt_div (by exact_mod_cast hb_pos)]
    exact_mod_cast Nat.lt_succ_self b
  set A : ℝ := ((Fintype.card Γ + 1 : ℕ) : ℝ) ^ (L₀ + 1)
  obtain ⟨i, hi_dom⟩ := exists_poly_lt_pow hc_gt A 0
  obtain ⟨F, _, _, _, _, hFlb, hFlen⟩ := hseq i
  have hFsub : F ⊆ (listsOfLengthLe Γ (L₀ + i * K) : Set (List Γ)) :=
    fun w hw => Finset.mem_coe.mpr (mem_listsOfLengthLe.mpr (hFlen w hw))
  have hFub : F.ncard ≤ (Fintype.card Γ + 1) ^ (L₀ + 1) * b ^ i := by
    calc F.ncard ≤ (listsOfLengthLe Γ (L₀ + i * K) : Set (List Γ)).ncard :=
          Set.ncard_le_ncard hFsub (listsOfLengthLe Γ (L₀ + i * K)).finite_toSet
      _ = (listsOfLengthLe Γ (L₀ + i * K)).card := Set.ncard_coe_finset _
      _ ≤ (Fintype.card Γ + 1) ^ (L₀ + i * K + 1) := card_listsOfLengthLe_le Γ _
      _ = (Fintype.card Γ + 1) ^ (L₀ + 1) * ((Fintype.card Γ + 1) ^ K) ^ i := by
          rw [← pow_mul, ← pow_add]; congr 1; ring
  have hreal_lt : A * (b : ℝ) ^ i < ((b + 1 : ℕ) : ℝ) ^ i := by
    simp only [pow_zero, mul_one] at hi_dom
    rw [div_pow, lt_div_iff₀ (pow_pos (by exact_mod_cast hb_pos) i)] at hi_dom
    exact hi_dom
  have hreal_le : ((b + 1 : ℕ) : ℝ) ^ i ≤ A * (b : ℝ) ^ i := by
    have hnat : (b + 1) ^ i ≤ (Fintype.card Γ + 1) ^ (L₀ + 1) * b ^ i := hFlb.trans hFub
    have hcast : (((b + 1) ^ i : ℕ) : ℝ) ≤ (((Fintype.card Γ + 1) ^ (L₀ + 1) * b ^ i : ℕ) : ℝ) :=
      by exact_mod_cast hnat
    simpa [A] using hcast
  exact not_lt_of_ge hreal_le hreal_lt

/-! ### Tree-Automatic Relations and Delhommé's Polynomial Growth-Rate Bound (`main.tex:603-606`) -/

/-- Finite labeled binary trees over an alphabet `Γ`. -/
inductive BinTree (Γ : Type v) where
  | leaf : BinTree Γ
  | node : Γ → BinTree Γ → BinTree Γ → BinTree Γ
  deriving DecidableEq

/-- Height of a finite binary tree (`leaf` has height `0`). -/
def BinTree.height {Γ : Type v} : BinTree Γ → ℕ
  | .leaf => 0
  | .node _ l r => max l.height r.height + 1

/-- Number of internal nodes in a finite binary tree. -/
def BinTree.size {Γ : Type v} : BinTree Γ → ℕ
  | .leaf => 0
  | .node _ l r => l.size + r.size + 1

/-- Root label option (`none` at `.leaf`, `some a` at `.node a _ _`). -/
def BinTree.rootOpt {Γ : Type v} : BinTree Γ → Option Γ
  | .leaf => none
  | .node a _ _ => some a

/-- Left child (or `.leaf` at `.leaf`). -/
def BinTree.leftOrLeaf {Γ : Type v} : BinTree Γ → BinTree Γ
  | .leaf => .leaf
  | .node _ l _ => l

/-- Right child (or `.leaf` at `.leaf`). -/
def BinTree.rightOrLeaf {Γ : Type v} : BinTree Γ → BinTree Γ
  | .leaf => .leaf
  | .node _ _ r => r

private theorem BinTree.leftOrLeaf_size_le {Γ : Type v} (t : BinTree Γ) :
    t.leftOrLeaf.size ≤ t.size := by
  cases t <;> simp [BinTree.leftOrLeaf, BinTree.size]
  omega

private theorem BinTree.rightOrLeaf_size_le {Γ : Type v} (t : BinTree Γ) :
    t.rightOrLeaf.size ≤ t.size := by
  cases t <;> simp [BinTree.rightOrLeaf, BinTree.size]
  omega

private theorem BinTree.leftOrLeaf_size_lt {Γ : Type v} {t : BinTree Γ} (ht : t ≠ .leaf) :
    t.leftOrLeaf.size < t.size := by
  cases t with
  | leaf => exact absurd rfl ht
  | node _ l r => simp [BinTree.leftOrLeaf, BinTree.size]

private theorem BinTree.rightOrLeaf_size_lt {Γ : Type v} {t : BinTree Γ} (ht : t ≠ .leaf) :
    t.rightOrLeaf.size < t.size := by
  cases t with
  | leaf => exact absurd rfl ht
  | node _ l r => simp [BinTree.rightOrLeaf, BinTree.size]

/-- Synchronous padded convolution of an `r`-tuple of finite binary trees
`ts : Fin r → BinTree Γ`. -/
noncomputable def convolveTree {Γ : Type v} {r : ℕ} (ts : Fin r → BinTree Γ) :
    BinTree (Fin r → Option Γ) := by
  classical
  exact if h : ∀ i, ts i = .leaf then .leaf
  else
    .node (fun i => (ts i).rootOpt)
      (convolveTree (fun i => (ts i).leftOrLeaf))
      (convolveTree (fun i => (ts i).rightOrLeaf))
termination_by ∑ i : Fin r, (ts i).size
decreasing_by
  · push Not at h
    obtain ⟨j, hj⟩ := h
    exact Finset.sum_lt_sum (fun i _ => (ts i).leftOrLeaf_size_le)
      ⟨j, Finset.mem_univ j, BinTree.leftOrLeaf_size_lt hj⟩
  · push Not at h
    obtain ⟨j, hj⟩ := h
    exact Finset.sum_lt_sum (fun i _ => (ts i).rightOrLeaf_size_le)
      ⟨j, Finset.mem_univ j, BinTree.rightOrLeaf_size_lt hj⟩

/-- A deterministic bottom-up finite tree automaton on binary trees `BinTree A`. -/
structure TreeBTA (Q : Type w) (A : Type v) where
  /-- State assigned to every leaf. -/
  leafState : Q
  /-- Bottom-up transition combining a node label and the states of its two children. -/
  step : A → Q → Q → Q
  /-- Set of accepting root states. -/
  accept : Set Q

/-- Bottom-up evaluation of `M` on a binary tree `t`. -/
def TreeBTA.eval {Q : Type w} {A : Type v} (M : TreeBTA Q A) : BinTree A → Q
  | .leaf => M.leafState
  | .node a l r => M.step a (M.eval l) (M.eval r)

/-- Tree acceptance `M.eval t ∈ M.accept`. -/
def TreeBTA.accepts {Q : Type w} {A : Type v} (M : TreeBTA Q A) (t : BinTree A) : Prop :=
  M.eval t ∈ M.accept

theorem TreeBTA.accepts_iff {Q : Type w} {A : Type v} (M : TreeBTA Q A) (t : BinTree A) :
    M.accepts t ↔ M.eval t ∈ M.accept := by rfl

/-- A family of tree-automatic `(1 + p_i)`-ary relations sharing a common state space `Q`. -/
structure TreeAutomatonRelFamily (Q : Type w) (Γ : Type v) (ι : Type*) where
  /-- Number of parameter arguments `p_i`. -/
  paramArity : ι → ℕ
  /-- Bottom-up tree automaton recognizing the `(p_i + 1)`-ary relation via padded convolution. -/
  aut : ∀ i : ι, TreeBTA Q (Fin (paramArity i + 1) → Option Γ)

/-- Convert a `TreeAutomatonRelFamily` into a `RelSpec` family on `BinTree Γ`. -/
@[expose] def TreeAutomatonRelFamily.toRelSpecs {Q : Type w} {Γ : Type v} {ι : Type*}
    (Φ : TreeAutomatonRelFamily Q Γ ι) : ι → RelSpec (BinTree Γ) :=
  fun i =>
    { paramArity := Φ.paramArity i
      rel := fun a e => (Φ.aut i).accepts (convolveTree (Fin.cons a e)) }

/-! ### Finite Enumeration of Binary Trees of Bounded Height -/

private def treesOfHeightLe (Γ : Type v) [Fintype Γ] [DecidableEq Γ] : ℕ → Finset (BinTree Γ)
  | 0 => {BinTree.leaf}
  | H + 1 =>
    insert BinTree.leaf (((Finset.univ ×ˢ treesOfHeightLe Γ H) ×ˢ
      treesOfHeightLe Γ H).image fun p => BinTree.node p.1.1 p.1.2 p.2)

private theorem mem_treesOfHeightLe {Γ : Type v} [Fintype Γ] [DecidableEq Γ]
    {H : ℕ} {t : BinTree Γ} :
    t ∈ treesOfHeightLe Γ H ↔ t.height ≤ H := by
  induction H generalizing t with
  | zero =>
    cases t <;> simp [treesOfHeightLe, BinTree.height]
  | succ H ih =>
    cases t with
    | leaf => simp [treesOfHeightLe, BinTree.height]
    | node a l r =>
      simp only [treesOfHeightLe, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_image,
        Finset.mem_product, Finset.mem_univ, true_and, BinTree.height, Nat.succ_le_succ_iff,
        max_le_iff]
      constructor
      · rintro ⟨⟨⟨a', l'⟩, r'⟩, ⟨hl', hr'⟩, hEq⟩
        cases hEq
        exact ⟨ih.mp hl', ih.mp hr'⟩
      · rintro ⟨hl, hr⟩
        exact ⟨⟨⟨a, l⟩, r⟩, ⟨ih.mpr hl, ih.mpr hr⟩, rfl⟩

private theorem card_treesOfHeightLe_le (Γ : Type v) [Fintype Γ] [DecidableEq Γ] (H : ℕ) :
    (treesOfHeightLe Γ H).card ≤ (Fintype.card Γ + 1) ^ (2 ^ (H + 1) - 1) := by
  induction H with
  | zero =>
    simp only [treesOfHeightLe, Finset.card_singleton, zero_add, pow_one]
    have : 2 - 1 = 1 := rfl
    rw [this, pow_one]; omega
  | succ H ih =>
    set T := treesOfHeightLe Γ H
    have hcard : (treesOfHeightLe Γ (H + 1)).card ≤ 1 + Fintype.card Γ * (T.card * T.card) := by
      conv_lhs => unfold treesOfHeightLe
      calc (insert BinTree.leaf (((Finset.univ ×ˢ T) ×ˢ T).image
              fun p => BinTree.node p.1.1 p.1.2 p.2)).card
          ≤ (((Finset.univ ×ˢ T) ×ˢ T).image fun p => BinTree.node p.1.1 p.1.2 p.2).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ ((Finset.univ ×ˢ T) ×ˢ T).card + 1 :=
            Nat.add_le_add_right Finset.card_image_le 1
        _ = 1 + Fintype.card Γ * (T.card * T.card) := by
            rw [Finset.card_product, Finset.card_product, Finset.card_univ, Nat.mul_assoc,
              Nat.add_comm]
    set g := Fintype.card Γ + 1
    have hpow_ge1 : 1 ≤ g ^ (2 ^ (H + 1) - 1) := Nat.one_le_pow _ _ (by omega)
    have hsq_ge1 : 1 ≤ g ^ (2 ^ (H + 1) - 1) * g ^ (2 ^ (H + 1) - 1) :=
      Nat.mul_pos hpow_ge1 hpow_ge1
    have hexp : 2 ^ (H + 1) - 1 + (2 ^ (H + 1) - 1) + 1 = 2 ^ (H + 2) - 1 := by
      have h2 : 1 ≤ 2 ^ (H + 1) := Nat.one_le_pow _ _ (by omega)
      have hpow : 2 ^ (H + 2) = 2 ^ (H + 1) + 2 ^ (H + 1) := by rw [pow_succ']; omega
      omega
    calc (treesOfHeightLe Γ (H + 1)).card
        ≤ 1 + Fintype.card Γ * (T.card * T.card) := hcard
      _ ≤ g ^ (2 ^ (H + 1) - 1) * g ^ (2 ^ (H + 1) - 1) +
            Fintype.card Γ * (g ^ (2 ^ (H + 1) - 1) * g ^ (2 ^ (H + 1) - 1)) :=
          Nat.add_le_add hsq_ge1 (Nat.mul_le_mul_left _ (Nat.mul_le_mul ih ih))
      _ = g * (g ^ (2 ^ (H + 1) - 1) * g ^ (2 ^ (H + 1) - 1)) := by dsimp only [g]; ring
      _ = g ^ (2 ^ (H + 1) - 1 + (2 ^ (H + 1) - 1) + 1) := by
          rw [← pow_add, ← pow_succ']
      _ = g ^ (2 ^ (H + 2) - 1) := by rw [hexp]

/-! ### Tree Pruning and Delhommé's Polynomial Growth-Rate Bound (`main.tex:603-606`) -/

private def soloTree {Γ : Type v} (p : ℕ) : BinTree Γ → BinTree (Fin (p + 1) → Option Γ)
  | .leaf => .leaf
  | .node a l r => .node (Fin.cons (some a) (fun _ => none)) (soloTree p l) (soloTree p r)

private theorem convolveTree_cons_leaf {Γ : Type v} {p : ℕ} (t : BinTree Γ)
    (e : Fin p → BinTree Γ) (he : ∀ j, e j = BinTree.leaf) :
    convolveTree (Fin.cons (α := fun _ => BinTree Γ) t e) = soloTree p t := by
  induction t with
  | leaf =>
    rw [convolveTree]
    have hall : ∀ i : Fin (p + 1),
        Fin.cons (α := fun _ => BinTree Γ) BinTree.leaf e i = BinTree.leaf := fun i =>
      Fin.cases rfl (fun j => he j) i
    simp [hall, soloTree]
  | node a l r ihl ihr =>
    rw [convolveTree]
    have hnot : ¬ ∀ i : Fin (p + 1),
        Fin.cons (α := fun _ => BinTree Γ) (BinTree.node a l r) e i = BinTree.leaf := fun h => by
      have h0 := h 0; simp at h0
    simp only [hnot, ↓reduceDIte, soloTree]
    have hroot : (fun i => (Fin.cons (α := fun _ => BinTree Γ) (BinTree.node a l r) e i).rootOpt) =
        Fin.cons (some a) (fun _ => none) := by
      funext i; refine Fin.cases rfl (fun j => by simp [he j, BinTree.rootOpt]) i
    have hleft :
        (fun i => (Fin.cons (α := fun _ => BinTree Γ) (BinTree.node a l r) e i).leftOrLeaf) =
          Fin.cons (α := fun _ => BinTree Γ) l e := by
      funext i; refine Fin.cases rfl (fun j => by simp [he j, BinTree.leftOrLeaf]) i
    have hright :
        (fun i => (Fin.cons (α := fun _ => BinTree Γ) (BinTree.node a l r) e i).rightOrLeaf) =
          Fin.cons (α := fun _ => BinTree Γ) r e := by
      funext i; refine Fin.cases rfl (fun j => by simp [he j, BinTree.rightOrLeaf]) i
    rw [hroot, hleft, hright, ihl, ihr]

private theorem treeAutomatic_exists_low_indistinguishable {Q : Type w} {Γ : Type v} {ι : Type*}
    [Fintype Q] [Finite Γ] [Fintype ι]
    (Φ : TreeAutomatonRelFamily Q Γ ι) (E : Finset (BinTree Γ)) (t : BinTree Γ) :
    ∃ t' : BinTree Γ,
      t'.height ≤ E.sup BinTree.height + Fintype.card Q ^ Fintype.card ι ∧
      Indistinguishable Φ.toRelSpecs (E : Set (BinTree Γ)) t t' := by
  classical
  let _ : Fintype Γ := Fintype.ofFinite Γ
  set H := E.sup BinTree.height
  set Kt := Fintype.card Q ^ Fintype.card ι
  let sig : BinTree Γ → (ι → Q) := fun u idx =>
    (Φ.aut idx).eval (soloTree (Φ.paramArity idx) u)
  let Reach : ℕ → Finset (ι → Q) := fun h => (treesOfHeightLe Γ h).image sig
  have hReach_mono : ∀ h, Reach h ⊆ Reach (h + 1) := fun h σ hσ => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hσ
    exact Finset.mem_image.mpr ⟨u, mem_treesOfHeightLe.mpr
      ((mem_treesOfHeightLe.mp hu).trans (Nat.le_succ h)), rfl⟩
  have hReach_stab : ∃ h ≤ Kt, Reach h = Reach (h + 1) := by
    by_contra hnone
    push Not at hnone
    have hcard_ge : ∀ h ≤ Kt + 1, h + 1 ≤ (Reach h).card := by
      intro h hh
      induction h with
      | zero =>
        have hmem : sig BinTree.leaf ∈ Reach 0 :=
          Finset.mem_image.mpr ⟨BinTree.leaf, mem_treesOfHeightLe.mpr (le_refl 0), rfl⟩
        exact Finset.card_pos.mpr ⟨_, hmem⟩
      | succ h ih =>
        have hlt : Reach h ⊂ Reach (h + 1) :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hReach_mono h, hnone h (Nat.le_of_succ_le_succ hh)⟩
        have h1 := Finset.card_lt_card hlt
        have h2 := ih (Nat.le_of_succ_le hh)
        omega
    have hle_univ : (Reach Kt).card ≤ Kt := by
      calc (Reach Kt).card ≤ (Finset.univ : Finset (ι → Q)).card := Finset.card_le_univ _
        _ = Kt := by simp [Kt]
    have hge := hcard_ge Kt (Nat.le_succ Kt)
    omega
  obtain ⟨h0, hh0_le, hstab⟩ := hReach_stab
  have hall_reach : ∀ u : BinTree Γ, sig u ∈ Reach h0 := by
    intro u
    induction u with
    | leaf =>
      have hleaf0 : sig BinTree.leaf ∈ Reach 0 :=
        Finset.mem_image.mpr ⟨BinTree.leaf, mem_treesOfHeightLe.mpr (le_refl 0), rfl⟩
      have hmono : ∀ h, Reach 0 ⊆ Reach h := fun h => by
        induction h with
        | zero => exact Subset.rfl
        | succ h ih => exact ih.trans (hReach_mono h)
      exact hmono h0 hleaf0
    | node a l r ihl ihr =>
      obtain ⟨l', hl'mem, hl'sig⟩ := Finset.mem_image.mp ihl
      obtain ⟨r', hr'mem, hr'sig⟩ := Finset.mem_image.mp ihr
      have hmem : BinTree.node a l' r' ∈ treesOfHeightLe Γ (h0 + 1) := by
        rw [mem_treesOfHeightLe, BinTree.height]
        exact Nat.succ_le_succ (max_le (mem_treesOfHeightLe.mp hl'mem)
          (mem_treesOfHeightLe.mp hr'mem))
      have hsig_eq : sig (.node a l' r') = sig (.node a l r) := by
        funext idx
        change (Φ.aut idx).step _ (sig l' idx) (sig r' idx) =
          (Φ.aut idx).step _ (sig l idx) (sig r idx)
        rw [hl'sig, hr'sig]
      rw [hstab]
      exact Finset.mem_image.mpr ⟨.node a l' r', hmem, hsig_eq⟩
  have hex_low : ∀ u : BinTree Γ, ∃ u' : BinTree Γ, u'.height ≤ Kt ∧ sig u' = sig u := fun u => by
    obtain ⟨u', hu'mem, hu'sig⟩ := Finset.mem_image.mp (hall_reach u)
    exact ⟨u', (mem_treesOfHeightLe.mp hu'mem).trans hh0_le, hu'sig⟩
  let chooseLow : BinTree Γ → BinTree Γ := fun u => Classical.choose (hex_low u)
  let prune : ℕ → BinTree Γ → BinTree Γ := fun d =>
    Nat.rec chooseLow
      (fun _ rec t => match t with | .leaf => .leaf | .node a l r => .node a (rec l) (rec r)) d
  have hprune_ht : ∀ d u, (prune d u).height ≤ d + Kt := by
    intro d
    induction d with
    | zero =>
      intro u; simpa [prune] using (Classical.choose_spec (hex_low u)).1
    | succ d ih =>
      intro u
      cases u with
      | leaf => simp [prune, BinTree.height]
      | node a l r =>
        change max (prune d l).height (prune d r).height + 1 ≤ d + 1 + Kt
        have h1 := ih l; have h2 := ih r; omega
  have hprune_eval : ∀ (d : ℕ) (u : BinTree Γ) (idx : ι) (e : Fin (Φ.paramArity idx) → BinTree Γ),
      (∀ j, (e j).height ≤ d) →
      (Φ.aut idx).eval (convolveTree (Fin.cons (prune d u) e)) =
        (Φ.aut idx).eval (convolveTree (Fin.cons u e)) := by
    intro d
    induction d with
    | zero =>
      intro u idx e he
      have hleaf : ∀ j, e j = .leaf := fun j => by
        cases h : e j with
        | leaf => rfl
        | node a l r =>
          have := he j; rw [h, BinTree.height] at this; omega
      rw [convolveTree_cons_leaf _ e hleaf, convolveTree_cons_leaf _ e hleaf]
      exact congrFun (Classical.choose_spec (hex_low u)).2 idx
    | succ d ih =>
      intro u idx e he
      have hleft_ht : ∀ j, (e j).leftOrLeaf.height ≤ d := fun j => by
        cases h : e j with
        | leaf => simp [BinTree.leftOrLeaf, BinTree.height]
        | node a l r =>
          have := he j; rw [h, BinTree.height] at this
          simp only [BinTree.leftOrLeaf]; omega
      have hright_ht : ∀ j, (e j).rightOrLeaf.height ≤ d := fun j => by
        cases h : e j with
        | leaf => simp [BinTree.rightOrLeaf, BinTree.height]
        | node a l r =>
          have := he j; rw [h, BinTree.height] at this
          simp only [BinTree.rightOrLeaf]; omega
      cases u with
      | leaf => rfl
      | node a l r =>
        have hnot1 : ¬ ∀ i : Fin (Φ.paramArity idx + 1),
            Fin.cons (α := fun _ => BinTree Γ)
              (prune (d + 1) (BinTree.node a l r)) e i = BinTree.leaf :=
          fun h => by
            have h0 : BinTree.node a (prune d l) (prune d r) = BinTree.leaf := h 0
            cases h0
        have hnot2 : ¬ ∀ i : Fin (Φ.paramArity idx + 1),
            Fin.cons (α := fun _ => BinTree Γ) (BinTree.node a l r) e i = BinTree.leaf :=
          fun h => by
            have h0 : BinTree.node a l r = BinTree.leaf := h 0
            cases h0
        conv_lhs => rw [convolveTree]; simp only [hnot1, ↓reduceDIte]
        conv_rhs => rw [convolveTree]; simp only [hnot2, ↓reduceDIte]
        change (Φ.aut idx).step _ _ _ = (Φ.aut idx).step _ _ _
        have hroot :
            (fun i => (Fin.cons (α := fun _ => BinTree Γ)
              (prune (d + 1) (.node a l r)) e i).rootOpt) =
            (fun i => (Fin.cons (α := fun _ => BinTree Γ)
              (BinTree.node a l r) e i).rootOpt) := by
          funext i; refine Fin.cases rfl (fun j => rfl) i
        have hL1 :
            (fun i => (Fin.cons (α := fun _ => BinTree Γ)
              (prune (d + 1) (.node a l r)) e i).leftOrLeaf) =
            Fin.cons (α := fun _ => BinTree Γ) (prune d l) (fun j => (e j).leftOrLeaf) := by
          funext i; refine Fin.cases rfl (fun j => rfl) i
        have hL2 :
            (fun i => (Fin.cons (α := fun _ => BinTree Γ)
              (BinTree.node a l r) e i).leftOrLeaf) =
            Fin.cons (α := fun _ => BinTree Γ) l (fun j => (e j).leftOrLeaf) := by
          funext i; refine Fin.cases rfl (fun j => rfl) i
        have hR1 :
            (fun i => (Fin.cons (α := fun _ => BinTree Γ)
              (prune (d + 1) (.node a l r)) e i).rightOrLeaf) =
            Fin.cons (α := fun _ => BinTree Γ) (prune d r) (fun j => (e j).rightOrLeaf) := by
          funext i; refine Fin.cases rfl (fun j => rfl) i
        have hR2 :
            (fun i => (Fin.cons (α := fun _ => BinTree Γ)
              (BinTree.node a l r) e i).rightOrLeaf) =
            Fin.cons (α := fun _ => BinTree Γ) r (fun j => (e j).rightOrLeaf) := by
          funext i; refine Fin.cases rfl (fun j => rfl) i
        rw [hroot, hL1, hL2, hR1, hR2, ih l idx _ hleft_ht, ih r idx _ hright_ht]
  refine ⟨prune H t, hprune_ht H t, ?_⟩
  rw [Indistinguishable_iff]
  intro idx e he
  dsimp only [TreeAutomatonRelFamily.toRelSpecs] at e he ⊢
  rw [TreeBTA.accepts_iff, TreeBTA.accepts_iff,
    hprune_eval H t idx e (fun j => Finset.le_sup (f := BinTree.height) (he j))]

/-- **Delhommé's Tree-Automatic Growth Rate Bound (`main.tex:603-606`, Delhommé 2004)**:
for every finite family `Φ` of tree-automatic relations over a finite alphabet `Γ`, there exists a
constant `k : ℕ` such that for every family `Fam ⊆ P(BinTree Γ)` containing arbitrarily large
finite sets, there are infinitely many `n ∈ ℕ` with `ν_Fam^Φ(n) ≤ n ^ k`. -/
theorem delhomme_treeAutomatic_growthRate {Q : Type w} {Γ : Type v} {ι : Type*}
    [Finite Q] [Finite Γ] [Finite ι]
    (Φ : TreeAutomatonRelFamily Q Γ ι) :
    ∃ k : ℕ, ∀ (Fam : Set (Set (BinTree Γ))),
      (∀ N : ℕ, ∃ E ∈ Fam, E.Finite ∧ N < E.ncard) →
      ∀ N : ℕ, ∃ n ≥ N, ∃ r : ℕ,
        growthRate Φ.toRelSpecs Fam n = (r : ℕ∞) ∧ r ≤ n ^ k := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Fintype Γ := Fintype.ofFinite Γ
  let _ : Fintype ι := Fintype.ofFinite ι
  set Kt := Fintype.card Q ^ Fintype.card ι
  set b := 2 ^ Kt
  refine ⟨b + 1, fun Fam hFam_large N => ?_⟩
  by_contra hcontra
  push Not at hcontra
  obtain ⟨F₀, hF₀mem, hF₀fin, hF₀card⟩ := hFam_large (max N 2)
  have hF₀N : N ≤ F₀.ncard := (le_max_left N 2).trans hF₀card.le
  have hF₀2 : 2 ≤ F₀.ncard := (le_max_right N 2).trans hF₀card.le
  set H₀ := hF₀fin.toFinset.sup BinTree.height
  have hstep : ∀ (i : ℕ) (F : Set (BinTree Γ)),
      F ∈ Fam → F.Finite → N ≤ F.ncard → 2 ≤ F.ncard →
      (∀ t ∈ F, t.height ≤ H₀ + i * Kt) →
      ∃ F' : Set (BinTree Γ),
        F' ∈ Fam ∧ F'.Finite ∧ N ≤ F'.ncard ∧ 2 ≤ F'.ncard ∧
        F.ncard ^ (b + 1) < F'.ncard ∧
        ∀ t ∈ F', t.height ≤ H₀ + (i + 1) * Kt := by
    intro i F hFmem hFfin hFN hF2 hFht
    let s : Setoid (BinTree Γ) :=
      ⟨Indistinguishable Φ.toRelSpecs F,
        ⟨indistinguishable_refl _ _, indistinguishable_symm, indistinguishable_trans⟩⟩
    have hrep_ex : ∀ q : Quotient s, ∃ t' : BinTree Γ,
        t'.height ≤ hFfin.toFinset.sup BinTree.height + Kt ∧
        Indistinguishable Φ.toRelSpecs F (Quotient.out q) t' := fun q => by
      have h := treeAutomatic_exists_low_indistinguishable Φ hFfin.toFinset (Quotient.out q)
      rwa [hFfin.coe_toFinset] at h
    let rep : Quotient s → BinTree Γ := fun q => Classical.choose (hrep_ex q)
    let G : Set (BinTree Γ) := Set.range rep
    have hGmax : IsMaximalFree Φ.toRelSpecs F G := by
      rw [isMaximalFree_iff]
      refine ⟨?_, ?_⟩
      · rw [isFree_iff]
        rintro _ ⟨q₁, rfl⟩ _ ⟨q₂, rfl⟩ hne hsim
        apply hne; congr 1
        have h1 := indistinguishable_trans (Classical.choose_spec (hrep_ex q₁)).2
          (indistinguishable_trans hsim
            (indistinguishable_symm (Classical.choose_spec (hrep_ex q₂)).2))
        have hq : Quotient.mk s (Quotient.out q₁) = Quotient.mk s (Quotient.out q₂) :=
          Quotient.sound h1
        rwa [Quotient.out_eq, Quotient.out_eq] at hq
      · intro a
        refine ⟨rep (Quotient.mk s a), ⟨Quotient.mk s a, rfl⟩, ?_⟩
        exact indistinguishable_trans
          (Quotient.exact (Quotient.out_eq (Quotient.mk s a)).symm)
          (Classical.choose_spec (hrep_ex (Quotient.mk s a))).2
    have hsup_le : hFfin.toFinset.sup BinTree.height ≤ H₀ + i * Kt :=
      Finset.sup_le fun t ht => hFht t (hFfin.mem_toFinset.mp ht)
    have hGht : ∀ t ∈ G, t.height ≤ H₀ + (i + 1) * Kt := by
      rintro _ ⟨q, rfl⟩
      calc (rep q).height ≤ hFfin.toFinset.sup BinTree.height + Kt :=
            (Classical.choose_spec (hrep_ex q)).1
        _ ≤ H₀ + i * Kt + Kt := Nat.add_le_add_right hsup_le Kt
        _ = H₀ + (i + 1) * Kt := by rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    have hGsub : G ⊆ (treesOfHeightLe Γ (H₀ + (i + 1) * Kt) : Set (BinTree Γ)) :=
      fun t ht => Finset.mem_coe.mpr (mem_treesOfHeightLe.mpr (hGht t ht))
    have hGfin : G.Finite := (treesOfHeightLe Γ (H₀ + (i + 1) * Kt)).finite_toSet.subset hGsub
    have hgr_le : growthRate Φ.toRelSpecs Fam F.ncard ≤ restrictCard Fam G := by
      rw [growthRate_eq]
      calc (⨅ (E : Set _) (_ : E ∈ Fam) (_ : E.encard = (F.ncard : ℕ∞)),
              growthRateOn Φ.toRelSpecs Fam E)
          ≤ growthRateOn Φ.toRelSpecs Fam F :=
            iInf_le_of_le F (iInf_le_of_le hFmem (iInf_le_of_le hFfin.cast_ncard_eq.symm le_rfl))
        _ ≤ restrictCard Fam G := by
            rw [growthRateOn_eq]; exact iInf_le_of_le G (iInf_le_of_le hGmax le_rfl)
    have hrc_lt_top : restrictCard Fam G < ⊤ := by
      rw [restrictCard_eq]
      have hle : (⨆ (S : Set _) (_ : S ∈ Fam) (_ : S ⊆ G), S.encard) ≤ G.encard := by
        simp only [iSup_le_iff]; intro S _ hSG; exact Set.encard_le_encard hSG
      exact hle.trans_lt (Set.encard_lt_top_iff.mpr hGfin)
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (hgr_le.trans_lt hrc_lt_top).ne
    have hr_gt : F.ncard ^ (b + 1) < r := hcontra F.ncard hFN r hr.symm
    have hr_le_rc : (r : ℕ∞) ≤ restrictCard Fam G := by rwa [← hr] at hgr_le
    have hexF' : ∃ F' ∈ Fam, F' ⊆ G ∧ (r : ℕ∞) ≤ F'.encard := by
      by_contra hnone
      push Not at hnone
      have hr0 : 0 < r := lt_of_le_of_lt (Nat.zero_le _) hr_gt
      have hle_pred : restrictCard Fam G ≤ ((r - 1 : ℕ) : ℕ∞) := by
        rw [restrictCard_eq]; simp only [iSup_le_iff]
        intro S hSm hSG
        have hSlt : S.encard < (r : ℕ∞) := hnone S hSm hSG
        obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp
          (Set.encard_lt_top_iff.mpr (hGfin.subset hSG)).ne
        rw [← hm] at hSlt ⊢
        exact Nat.cast_le.mpr (Nat.le_sub_one_of_lt (Nat.cast_lt.mp hSlt))
      have : r ≤ r - 1 := Nat.cast_le.mp (hr_le_rc.trans hle_pred)
      omega
    obtain ⟨F', hF'mem, hF'G, hF'r⟩ := hexF'
    have hF'fin : F'.Finite := hGfin.subset hF'G
    rw [hF'fin.cast_ncard_eq.symm] at hF'r
    have hr_le_F' : r ≤ F'.ncard := Nat.cast_le.mp hF'r
    have hlt_F' : F.ncard ^ (b + 1) < F'.ncard := hr_gt.trans_le hr_le_F'
    have hF_le_F' : F.ncard ≤ F'.ncard := by
      have : F.ncard ≤ F.ncard ^ (b + 1) := Nat.le_self_pow (Nat.succ_ne_zero b) _
      omega
    exact ⟨F', hF'mem, hF'fin, hFN.trans hF_le_F', hF2.trans hF_le_F', hlt_F',
      fun t ht => hGht t (hF'G ht)⟩
  have hseq : ∀ i : ℕ, ∃ F : Set (BinTree Γ),
      F ∈ Fam ∧ F.Finite ∧ N ≤ F.ncard ∧ 2 ≤ F.ncard ∧
      2 ^ ((b + 1) ^ i) ≤ F.ncard ∧ ∀ t ∈ F, t.height ≤ H₀ + i * Kt := by
    intro i
    induction i with
    | zero =>
      exact ⟨F₀, hF₀mem, hF₀fin, hF₀N, hF₀2, by simpa using hF₀2, fun t ht => by
        simpa [H₀] using Finset.le_sup (f := BinTree.height) (hF₀fin.mem_toFinset.mpr ht)⟩
    | succ i ih =>
      obtain ⟨F, hFmem, hFfin, hFN, hF2, hFpow, hFht⟩ := ih
      obtain ⟨F', hF'mem, hF'fin, hF'N, hF'2, hlt, hF'ht⟩ :=
        hstep i F hFmem hFfin hFN hF2 hFht
      refine ⟨F', hF'mem, hF'fin, hF'N, hF'2, ?_, hF'ht⟩
      calc 2 ^ ((b + 1) ^ (i + 1)) = (2 ^ ((b + 1) ^ i)) ^ (b + 1) := by rw [pow_succ, pow_mul]
        _ ≤ F.ncard ^ (b + 1) := Nat.pow_le_pow_left hFpow _
        _ ≤ F'.ncard := hlt.le
  have hb_pos : 0 < b := Nat.one_le_pow _ _ (by omega)
  have hc_gt : (1 : ℝ) < ((b + 1 : ℕ) : ℝ) / (b : ℝ) := by
    rw [one_lt_div (by exact_mod_cast hb_pos)]
    exact_mod_cast Nat.lt_succ_self b
  set a : ℕ := Fintype.card Γ + 1
  have ha_le : Fintype.card Γ + 1 ≤ 2 ^ a := Nat.lt_two_pow_self.le
  set A : ℝ := (a : ℝ) * (2 : ℝ) ^ (H₀ + 1)
  obtain ⟨i, hi_dom⟩ := exists_poly_lt_pow hc_gt A 0
  obtain ⟨F, _, _, _, _, hFlb, hFht⟩ := hseq i
  have hFsub : F ⊆ (treesOfHeightLe Γ (H₀ + i * Kt) : Set (BinTree Γ)) :=
    fun t ht => Finset.mem_coe.mpr (mem_treesOfHeightLe.mpr (hFht t ht))
  have hFub : F.ncard ≤ 2 ^ (a * 2 ^ (H₀ + 1) * b ^ i) := by
    calc F.ncard ≤ (treesOfHeightLe Γ (H₀ + i * Kt) : Set (BinTree Γ)).ncard :=
          Set.ncard_le_ncard hFsub (treesOfHeightLe Γ (H₀ + i * Kt)).finite_toSet
      _ = (treesOfHeightLe Γ (H₀ + i * Kt)).card := Set.ncard_coe_finset _
      _ ≤ (Fintype.card Γ + 1) ^ (2 ^ (H₀ + i * Kt + 1) - 1) := card_treesOfHeightLe_le Γ _
      _ ≤ (Fintype.card Γ + 1) ^ (2 ^ (H₀ + i * Kt + 1)) :=
          Nat.pow_le_pow_right (by omega) (Nat.sub_le _ 1)
      _ ≤ (2 ^ a) ^ (2 ^ (H₀ + i * Kt + 1)) := Nat.pow_le_pow_left ha_le _
      _ = 2 ^ (a * 2 ^ (H₀ + i * Kt + 1)) := (pow_mul 2 a _).symm
      _ = 2 ^ (a * 2 ^ (H₀ + 1) * b ^ i) := by
          congr 1
          have heq : 2 ^ (H₀ + i * Kt + 1) = 2 ^ (H₀ + 1) * (2 ^ Kt) ^ i := by
            rw [← pow_mul, ← pow_add]; congr 1; ring
          rw [heq, Nat.mul_assoc]
  have hexp_le : (b + 1) ^ i ≤ a * 2 ^ (H₀ + 1) * b ^ i :=
    (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp (hFlb.trans hFub)
  have hreal_lt : A * (b : ℝ) ^ i < ((b + 1 : ℕ) : ℝ) ^ i := by
    simp only [pow_zero, mul_one] at hi_dom
    rw [div_pow, lt_div_iff₀ (pow_pos (by exact_mod_cast hb_pos) i)] at hi_dom
    exact hi_dom
  have hreal_le : ((b + 1 : ℕ) : ℝ) ^ i ≤ A * (b : ℝ) ^ i := by
    have hcast : (((b + 1) ^ i : ℕ) : ℝ) ≤ ((a * 2 ^ (H₀ + 1) * b ^ i : ℕ) : ℝ) :=
      by exact_mod_cast hexp_le
    simpa [A] using hcast
  exact not_lt_of_ge hreal_le hreal_lt

/-- Non-degenerate infinite witness of `IsWordAutomatic`: the graph on `List Bool` joining
distinct words of equal length is word-automatic. -/
theorem exists_wordAutomatic_nondegenerate_graph :
    ∃ G : SimpleGraph (List Bool),
      (∃ u v, G.Adj u v) ∧ (∃ u v, u ≠ v ∧ ¬ G.Adj u v) ∧
      let _ := G.structure
      IsWordAutomatic FirstOrder.Language.graph (List Bool) := by
  let G : SimpleGraph (List Bool) :=
    { Adj := fun u v => u ≠ v ∧ u.length = v.length
      symm := ⟨fun _ _ ⟨hne, hlen⟩ => ⟨hne.symm, hlen.symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  refine ⟨G, ⟨[true], [false], by decide, rfl⟩,
    ⟨[], [true], by decide, fun h => by simp [G] at h⟩, ?_⟩
  let _ := G.structure
  rw [isWordAutomatic_iff]
  let eqDFA : WordDFA Bool (Fin 2 → Option Bool) :=
    { init := true
      step := fun q a => q && decide (a 0 = a 1)
      accept := {true} }
  have heq_fold : ∀ (l : List (Fin 2 → Option Bool)) (q : Bool),
      eqDFA.eval q l = true ↔ q = true ∧ ∀ a ∈ l, a 0 = a 1 := by
    intro l
    induction l with
    | nil => intro q; rw [WordDFA.eval_nil]; simp
    | cons x t ih =>
      intro q
      rw [WordDFA.eval_cons, ih]
      simp only [eqDFA, Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, forall_eq_or_imp,
        and_assoc]
  have heq_acc : ∀ u v : List Bool, eqDFA.accepts (convolveList ![u, v]) ↔ u = v := by
    intro u v
    rw [WordDFA.accepts_iff, Set.mem_singleton_iff, heq_fold]
    simp only [eqDFA, true_and, convolveList, List.mem_map, List.mem_range, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have hsup : (Finset.univ.sup fun i : Fin 2 => (![u, v] i).length) = max u.length v.length := by
      apply le_antisymm
      · refine Finset.sup_le fun i _ => ?_
        fin_cases i
        · exact le_max_left _ _
        · exact le_max_right _ _
      · exact max_le
          (Finset.le_sup (f := fun i : Fin 2 => (![u, v] i).length) (Finset.mem_univ 0))
          (Finset.le_sup (f := fun i : Fin 2 => (![u, v] i).length) (Finset.mem_univ 1))
    rw [hsup]
    constructor
    · intro h
      refine List.ext_getElem? fun k => ?_
      by_cases hk : k < max u.length v.length
      · exact h k hk
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    · rintro rfl k _; rfl
  let adjDFA : WordDFA (Fin 3) (Fin 2 → Option Bool) :=
    { init := 0
      step := fun q a =>
        match a 0, a 1 with
        | some b₀, some b₁ =>
          if q = 2 then 2 else if b₀ = b₁ then q else 1
        | _, _ => 2
      accept := {1} }
  have hadj_fold : ∀ (l : List (Fin 2 → Option Bool)) (q : Fin 3),
      (adjDFA.eval q l = 1 ↔
        (q = 0 ∧ (∀ a ∈ l, (a 0).isSome ∧ (a 1).isSome) ∧ ∃ a ∈ l, a 0 ≠ a 1) ∨
        (q = 1 ∧ ∀ a ∈ l, (a 0).isSome ∧ (a 1).isSome)) := by
    intro l
    induction l with
    | nil =>
      intro q; rw [WordDFA.eval_nil]
      fin_cases q <;> simp
    | cons x t ih =>
      intro q
      rw [WordDFA.eval_cons, ih]
      cases h0 : x 0 <;> cases h1 : x 1
      · fin_cases q <;> simp [adjDFA, h0, h1]
      · fin_cases q <;> simp [adjDFA, h0, h1]
      · fin_cases q <;> simp [adjDFA, h0, h1]
      · rename_i b₀ b₁
        by_cases hb : b₀ = b₁
        · subst hb
          fin_cases q <;> simp [adjDFA, h0, h1]
        · fin_cases q <;> simp [adjDFA, h0, h1, hb]
  have hadj_acc : ∀ u v : List Bool,
      adjDFA.accepts (convolveList ![u, v]) ↔ u ≠ v ∧ u.length = v.length := by
    intro u v
    rw [WordDFA.accepts_iff, Set.mem_singleton_iff, hadj_fold]
    simp only [adjDFA, true_and, zero_ne_one, false_and, or_false, convolveList, List.mem_map,
      List.mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      exists_exists_and_eq_and, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hsup : (Finset.univ.sup fun i : Fin 2 => (![u, v] i).length) = max u.length v.length := by
      apply le_antisymm
      · refine Finset.sup_le fun i _ => ?_
        fin_cases i
        · exact le_max_left _ _
        · exact le_max_right _ _
      · exact max_le
          (Finset.le_sup (f := fun i : Fin 2 => (![u, v] i).length) (Finset.mem_univ 0))
          (Finset.le_sup (f := fun i : Fin 2 => (![u, v] i).length) (Finset.mem_univ 1))
    rw [hsup]
    constructor
    · rintro ⟨hsome, k, hk, hne⟩
      refine ⟨fun heq => hne (by rw [heq]), ?_⟩
      by_contra hlen
      rcases lt_or_gt_of_ne hlen with hlt | hgt
      · have h1 := (hsome u.length (lt_max_of_lt_right hlt)).1
        rw [List.getElem?_eq_none le_rfl] at h1; simp at h1
      · have h2 := (hsome v.length (lt_max_of_lt_left hgt)).2
        rw [List.getElem?_eq_none le_rfl] at h2; simp at h2
    · rintro ⟨hne, hlen⟩
      refine ⟨fun k hk => ?_, ?_⟩
      · have hku : k < u.length := by omega
        have hkv : k < v.length := by omega
        simp [List.getElem?_eq_getElem hku, List.getElem?_eq_getElem hkv]
      · by_contra hall
        push Not at hall
        apply hne
        refine List.ext_getElem? fun k => ?_
        by_cases hk : k < max u.length v.length
        · exact hall k hk
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  exact ⟨{
    Alpha := Bool
    QDom := Unit
    domAut := { init := (), step := fun _ _ => (), accept := Set.univ }
    QEq := Bool
    eqAut := eqDFA
    QRel := fun _ => Fin 3
    relAut := fun R => by cases R; exact adjDFA
    toFun := fun w => w.1
    surjective := fun w => ⟨⟨w, trivial⟩, rfl⟩
    ker_iff := fun u v => (heq_acc u.1 v.1).symm
    rel_iff := fun R u => by
      cases R
      have hvec : (fun i : Fin 2 => (u i).1) = ![(u 0).1, (u 1).1] := by
        funext i; fin_cases i <;> rfl
      rw [hvec, hadj_acc]
      rfl }⟩

end

end Papers.arxiv_1410_5197
