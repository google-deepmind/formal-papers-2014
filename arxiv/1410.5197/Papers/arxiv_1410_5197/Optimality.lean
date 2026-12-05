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

public import Papers.arxiv_1410_5197.Delhomme
public import Papers.arxiv_1410_5197.OptimalityAut

import Papers.arxiv_1410_5197.ClosureBasic
import Mathlib.Data.Finset.Card

/-!
# Section 6 (Part II): Optimality of the Ordinal-Automatic Growth-Rate Bound

Completes Section 6 (`main.tex:1298-1328`) using the triangular `(ω^2)`-words and 14-state
automata from `OptimalityAut`:
- characterizes maximal `T_n`-`Φ`-free sets (`isMaximalFree_triWords_iff`);
- computes the exact growth rate `ν_F^Φ(m) = m · 2^{n+2}` for `m = 2^{(n+1)(n+2)/2}` and `∞`
  otherwise (`growthRate_triWords`);
- proves this violates every linear bound `m · k` (`triWords_growthRate_not_linear`);
- exhibits the relational structure `(FinOrdinalWord (ω^2) TriAlpha, graph(f_a), graph(f_b))`
  as an unconditional `(ω^2)`-automatic witness (`triStructure_is_omegaSqAutomatic`) that admits no
  word-automatic presentation (`triStructure_not_wordAutomatic`).

## Main definitions

- `TriRel`, `triRelLanguage`, `triRelStructure`.

## Main results

- `isMaximalFree_triWords_iff`: maximal `T_n`-`Φ`-free sets are `T_{n+1} ∪ {u}` with `u ∉ T_{n+1}`.
- `growthRate_triWords`: Section 6 Corollary (`main.tex:1306-1315`).
- `triWords_growthRate_not_linear`: violation of every linear bound `m · k`.
- `triStructure_is_omegaSqAutomatic`: unconditional non-degenerate `(ω^2)`-automatic witness.
- `triStructure_not_wordAutomatic`: non-word-automaticity (`main.tex:1324-1328`).
-/

namespace Papers.arxiv_1410_5197

open Ordinal Set

universe u

public section

/-! ### Growth Rate of `(FinOrdinalWord (ω^2) TriAlpha, f_a, f_b)` (`main.tex:1298-1324`) -/

/-- Every maximal `T_n`-`Φ`-free set has the form `T_{n + 1} ∪ {u}` for some `u ∉ T_{n + 1}`
(`main.tex:1298-1301`). -/
theorem isMaximalFree_triWords_iff (n : ℕ)
    (G : Set (FinOrdinalWord (Ordinal.omega0.{u} ^ (2 : Ordinal.{u})) TriAlpha)) :
    IsMaximalFree (triPhi.toRelSpecs (Ordinal.omega0.{u} ^ (2 : Ordinal.{u}))) (triWords.{u} n) G ↔
      ∃ u ∉ triWords.{u} (n + 1), G = insert u (triWords.{u} (n + 1)) := by
  let α : Ordinal.{u} := Ordinal.omega0.{u} ^ (2 : Ordinal.{u})
  have hsim_iff : ∀ z₁ z₂ : FinOrdinalWord α TriAlpha,
      Indistinguishable (triPhi.toRelSpecs α) (triWords.{u} n) z₁ z₂ ↔
        z₁ = z₂ ∨ (z₁ ∉ triWords.{u} (n + 1) ∧ z₂ ∉ triWords.{u} (n + 1)) := by
    intro z₁ z₂
    constructor
    · intro hsim
      by_cases h1 : z₁ ∈ triWords.{u} (n + 1)
      · left
        rw [triWords_succ] at h1
        rcases h1 with ⟨⟨w, v⟩, ⟨hw, hv⟩, rfl⟩ | ⟨⟨w, v⟩, ⟨hw, hv⟩, rfl⟩
        · have h := (indistinguishable_triPhi_iff (triWords.{u} n) _ _).mp hsim true ![w, v]
            (fun j => Fin.cases hw (Fin.cases hv fun k => k.elim0) j)
          exact (h.mp rfl).symm
        · have h := (indistinguishable_triPhi_iff (triWords.{u} n) _ _).mp hsim false ![w, v]
            (fun j => Fin.cases hw (Fin.cases hv fun k => k.elim0) j)
          exact (h.mp rfl).symm
      · by_cases h2 : z₂ ∈ triWords.{u} (n + 1)
        · left
          rw [triWords_succ] at h2
          rcases h2 with ⟨⟨w, v⟩, ⟨hw, hv⟩, rfl⟩ | ⟨⟨w, v⟩, ⟨hw, hv⟩, rfl⟩
          · have h := (indistinguishable_triPhi_iff (triWords.{u} n) _ _).mp hsim true ![w, v]
              (fun j => Fin.cases hw (Fin.cases hv fun k => k.elim0) j)
            exact h.mpr rfl
          · have h := (indistinguishable_triPhi_iff (triWords.{u} n) _ _).mp hsim false ![w, v]
              (fun j => Fin.cases hw (Fin.cases hv fun k => k.elim0) j)
            exact h.mpr rfl
        · exact Or.inr ⟨h1, h2⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · exact indistinguishable_refl _ _ _
      · rw [indistinguishable_triPhi_iff]
        intro tag e he
        have hne1 : z₁ ≠ triFn tag (e 0) (e 1) := by
          rintro rfl; apply h1; rw [triWords_succ]
          cases tag
          · right; exact ⟨(e 0, e 1), ⟨he 0, he 1⟩, rfl⟩
          · left; exact ⟨(e 0, e 1), ⟨he 0, he 1⟩, rfl⟩
        have hne2 : z₂ ≠ triFn tag (e 0) (e 1) := by
          rintro rfl; apply h2; rw [triWords_succ]
          cases tag
          · right; exact ⟨(e 0, e 1), ⟨he 0, he 1⟩, rfl⟩
          · left; exact ⟨(e 0, e 1), ⟨he 0, he 1⟩, rfl⟩
        exact iff_of_false hne1 hne2
  have hblank_not : FinOrdinalWord.blank α TriAlpha ∉ triWords.{u} (n + 1) := by
    intro h
    rw [mem_triWords_iff, FinOrdinalWord.supp_blank] at h
    have h0 : (0 : Ordinal.{u}) ∈ triDom.{u} (n + 1) :=
      mem_triDom_iff.mpr ⟨0, 0, Nat.zero_le _, by simp⟩
    rw [← h] at h0; exact Finset.notMem_empty _ h0
  rw [isMaximalFree_iff, isFree_iff]
  constructor
  · rintro ⟨hfree, hcov⟩
    obtain ⟨u, huG, husim⟩ := hcov (FinOrdinalWord.blank α TriAlpha)
    have hu_not : u ∉ triWords.{u} (n + 1) := by
      rcases (hsim_iff _ _).mp husim with rfl | ⟨_, h2⟩
      · exact hblank_not
      · exact h2
    refine ⟨u, hu_not, Set.ext fun z => ?_⟩
    rw [Set.mem_insert_iff]
    constructor
    · intro hzG
      by_cases hzT : z ∈ triWords.{u} (n + 1)
      · exact Or.inr hzT
      · left
        by_contra hne
        exact hfree z hzG u huG hne ((hsim_iff z u).mpr (Or.inr ⟨hzT, hu_not⟩))
    · rintro (rfl | hzT)
      · exact huG
      · obtain ⟨g, hgG, hsim⟩ := hcov z
        rcases (hsim_iff z g).mp hsim with rfl | ⟨hnot, _⟩
        · exact hgG
        · exact absurd hzT hnot
  · rintro ⟨u, hu_not, rfl⟩
    refine ⟨fun x hx y hy hne hsim => ?_, fun a => ?_⟩
    · rcases (hsim_iff x y).mp hsim with rfl | ⟨hxnot, hynot⟩
      · exact hne rfl
      · rcases Set.mem_insert_iff.mp hx with rfl | hxT
        · rcases Set.mem_insert_iff.mp hy with rfl | hyT
          · exact hne rfl
          · exact hynot hyT
        · exact hxnot hxT
    · by_cases haT : a ∈ triWords.{u} (n + 1)
      · exact ⟨a, Set.mem_insert_of_mem u haT, indistinguishable_refl _ _ a⟩
      · exact ⟨u, Set.mem_insert u _, (hsim_iff a u).mpr (Or.inr ⟨haT, hu_not⟩)⟩

private theorem triDom_injective : Function.Injective (triDom.{u}) := by
  intro m n h
  have h1 := congrArg Finset.card h
  rw [card_triDom, card_triDom] at h1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstrict : (m + 1) * (m + 2) / 2 < (n + 1) * (n + 2) / 2 := by
      have hle : m + 1 ≤ n := hlt
      have h2 : (m + 1) * (m + 2) + 2 ≤ (n + 1) * (n + 2) := by nlinarith
      omega
    omega
  · have hstrict : (n + 1) * (n + 2) / 2 < (m + 1) * (m + 2) / 2 := by
      have hle : n + 1 ≤ m := hgt
      have h2 : (n + 1) * (n + 2) + 2 ≤ (m + 1) * (m + 2) := by nlinarith
      omega
    omega

private theorem triWords_disjoint {m n : ℕ} (hmn : m ≠ n) :
    Disjoint (triWords.{u} m) (triWords.{u} n) := by
  rw [Set.disjoint_left]
  intro w hm hn
  exact hmn (triDom_injective ((mem_triWords_iff.mp hm).symm.trans (mem_triWords_iff.mp hn)))

/-- **Section 6 Corollary (`main.tex:1306-1315`)**: for `Fam = {T_n | n ∈ ℕ}`,
`ν_Fam^Φ(m) = m · 2^{n + 2}` when `m = 2^{(n + 1)(n + 2) / 2}`, and `∞` otherwise. -/
theorem growthRate_triWords (m : ℕ) :
    (∀ n : ℕ, m = 2 ^ ((n + 1) * (n + 2) / 2) →
      growthRate (triPhi.toRelSpecs (Ordinal.omega0.{u} ^ (2 : Ordinal.{u})))
        (Set.range triWords.{u}) m = ((m * 2 ^ (n + 2) : ℕ) : ℕ∞)) ∧
    ((∀ n : ℕ, m ≠ 2 ^ ((n + 1) * (n + 2) / 2)) →
      growthRate (triPhi.toRelSpecs (Ordinal.omega0.{u} ^ (2 : Ordinal.{u})))
        (Set.range triWords.{u}) m = ⊤) := by
  let α : Ordinal.{u} := Ordinal.omega0.{u} ^ (2 : Ordinal.{u})
  have htri_enc : ∀ n : ℕ, (triWords.{u} n).encard = (2 ^ ((n + 1) * (n + 2) / 2) : ℕ∞) := by
    intro n
    rw [(triWords_finite.{u} n).cast_ncard_eq.symm, card_triWords]
    norm_cast
  have hrc : ∀ (n : ℕ) (u : FinOrdinalWord α TriAlpha), u ∉ triWords.{u} (n + 1) →
      restrictCard (Set.range triWords.{u}) (insert u (triWords.{u} (n + 1))) =
        (2 ^ ((n + 2) * (n + 3) / 2) : ℕ∞) := by
    intro n u hu
    rw [restrictCard_eq]
    refine le_antisymm ?_
      (le_iSup_of_le (triWords.{u} (n + 1)) (le_iSup_of_le ⟨n + 1, rfl⟩
        (le_iSup_of_le (Set.subset_insert u _) (htri_enc (n + 1)).ge)))
    simp only [iSup_le_iff]
    rintro _ ⟨k, rfl⟩ hsub
    by_cases hk : k = n + 1
    · subst hk; exact (htri_enc (n + 1)).le
    · exfalso
      -- `|triWords k| ≥ 2`, so it cannot fit in `insert u (triWords (n + 1))` by disjointness.
      have hcard_ge2 : 2 ≤ (triWords.{u} k).ncard := by
        rw [card_triWords]
        have hexp : 1 ≤ (k + 1) * (k + 2) / 2 := by
          have : 2 ≤ (k + 1) * (k + 2) := by nlinarith
          omega
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ ((k + 1) * (k + 2) / 2) := Nat.pow_le_pow_right (by omega) hexp
      have hsub_u : triWords.{u} k ⊆ {u} := fun w hw => by
        rcases Set.mem_insert_iff.mp (hsub hw) with rfl | hmem
        · rfl
        · exact absurd hmem (Set.disjoint_left.mp (triWords_disjoint hk) hw)
      have hle1 : (triWords.{u} k).ncard ≤ 1 := by
        calc (triWords.{u} k).ncard ≤ ({u} : Set _).ncard :=
              Set.ncard_le_ncard hsub_u (Set.finite_singleton u)
          _ = 1 := Set.ncard_singleton u
      omega
  have hgr_on : ∀ n : ℕ,
      growthRateOn (triPhi.toRelSpecs α) (Set.range triWords.{u}) (triWords.{u} n) =
        ((2 ^ ((n + 1) * (n + 2) / 2) * 2 ^ (n + 2) : ℕ) : ℕ∞) := by
    intro n
    have hpow_eq : 2 ^ ((n + 1) * (n + 2) / 2) * 2 ^ (n + 2) = 2 ^ ((n + 2) * (n + 3) / 2) := by
      rw [← pow_add]
      congr 1
      have h2 : (n + 2) * (n + 3) = (n + 1) * (n + 2) + 2 * (n + 2) := by ring
      rw [h2, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
    rw [hpow_eq, growthRateOn_eq]
    have hblank_not : FinOrdinalWord.blank α TriAlpha ∉ triWords.{u} (n + 1) := by
      intro h; rw [mem_triWords_iff, FinOrdinalWord.supp_blank] at h
      have h0 : (0 : Ordinal.{u}) ∈ triDom.{u} (n + 1) :=
        mem_triDom_iff.mpr ⟨0, 0, Nat.zero_le _, by simp⟩
      rw [← h] at h0; exact Finset.notMem_empty _ h0
    refine le_antisymm ?_ ?_
    · have hmax : IsMaximalFree (triPhi.toRelSpecs α) (triWords.{u} n)
          (insert (FinOrdinalWord.blank α TriAlpha) (triWords.{u} (n + 1))) :=
        (isMaximalFree_triWords_iff n _).mpr ⟨_, hblank_not, rfl⟩
      exact iInf_le_of_le _ (iInf_le_of_le hmax (by
        rw [hrc n _ hblank_not]; norm_cast))
    · simp only [le_iInf_iff]
      intro G hGmax
      obtain ⟨u, hu, rfl⟩ := (isMaximalFree_triWords_iff n G).mp hGmax
      rw [hrc n u hu]; norm_cast
  constructor
  · intro n hm
    rw [growthRate_eq]
    refine le_antisymm ?_ ?_
    · exact iInf_le_of_le (triWords.{u} n) (iInf_le_of_le ⟨n, rfl⟩
        (iInf_le_of_le (by rw [htri_enc, hm]; norm_cast) (by rw [hgr_on n, hm])))
    · simp only [le_iInf_iff]
      rintro _ ⟨k, rfl⟩ hcard
      have hk_eq : 2 ^ ((k + 1) * (k + 2) / 2) = 2 ^ ((n + 1) * (n + 2) / 2) := by
        rw [htri_enc, hm] at hcard
        exact_mod_cast hcard
      have hdiv_eq : (k + 1) * (k + 2) / 2 = (n + 1) * (n + 2) / 2 :=
        Nat.pow_right_injective (by omega : 2 ≤ 2) hk_eq
      have hkn : k = n := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (k + 1) * (k + 2) + 2 ≤ (n + 1) * (n + 2) := by nlinarith
          omega
        · have : (n + 1) * (n + 2) + 2 ≤ (k + 1) * (k + 2) := by nlinarith
          omega
      subst hkn
      rw [hgr_on k, hm]
  · intro hnone
    rw [growthRate_eq]
    refine le_antisymm le_top ?_
    simp only [le_iInf_iff]
    rintro _ ⟨k, rfl⟩ hcard
    exfalso
    rw [htri_enc] at hcard
    exact hnone k (by exact_mod_cast hcard.symm)

/-- Violation of every linear bound `m · k` (`main.tex:1321-1324`). -/
theorem triWords_growthRate_not_linear (k : ℕ) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ r : ℕ,
      growthRate (triPhi.toRelSpecs (Ordinal.omega0.{u} ^ (2 : Ordinal.{u})))
        (Set.range triWords.{u}) m = (r : ℕ∞) → m * k < r := by
  refine ⟨2 ^ ((k + 1) * (k + 2) / 2), fun m hm r hr => ?_⟩
  by_cases hex : ∃ n : ℕ, m = 2 ^ ((n + 1) * (n + 2) / 2)
  · obtain ⟨n, hmn⟩ := hex
    have hval := (growthRate_triWords.{u} m).1 n hmn
    rw [hr] at hval
    have hreq : r = m * 2 ^ (n + 2) := Nat.cast_injective hval
    have hkn : k ≤ n := by
      by_contra hlt
      have h1 : (n + 1) * (n + 2) + 2 ≤ (k + 1) * (k + 2) := by nlinarith
      have h2 : (n + 1) * (n + 2) / 2 < (k + 1) * (k + 2) / 2 := by omega
      have h3 : 2 ^ ((n + 1) * (n + 2) / 2) < 2 ^ ((k + 1) * (k + 2) / 2) :=
        Nat.pow_lt_pow_right (by omega) h2
      omega
    have hk_lt : k < 2 ^ (n + 2) := (Nat.lt_two_pow_self (n := n + 2)).trans_le' (by omega)
    have hm_pos : 0 < m := hmn ▸ Nat.one_le_pow _ _ (by omega)
    rw [hreq]
    exact Nat.mul_lt_mul_of_pos_left hk_lt hm_pos
  · push Not at hex
    have htop := (growthRate_triWords.{u} m).2 hex
    rw [hr] at htop
    exact absurd htop (WithTop.coe_ne_top)

/-! ### `(ω^2)`-Automaticity and Non-Word-Automaticity (`main.tex:1324-1328`) -/

/-- Two ternary relation symbols representing the graphs of `f_a` and `f_b`. -/
inductive TriRel : ℕ → Type
  | fa : TriRel 3
  | fb : TriRel 3

/-- The finite relational language `{graph(f_a), graph(f_b)}`. -/
@[expose] def triRelLanguage : FirstOrder.Language.{0, 0} :=
  ⟨fun _ => Empty, TriRel⟩

instance : triRelLanguage.IsRelational :=
  fun _ => inferInstanceAs (IsEmpty Empty)

/-- The canonical `triRelLanguage`-structure on `FinOrdinalWord (ω^2) TriAlpha`. -/
instance triRelStructure :
    triRelLanguage.Structure
      (FinOrdinalWord (Ordinal.omega0.{u} ^ (2 : Ordinal.{u})) TriAlpha) where
  funMap f := Empty.elim f
  RelMap
    | .fa, v => v 0 = triFn true (v 1) (v 2)
    | .fb, v => v 0 = triFn false (v 1) (v 2)

theorem triRelStructure_relMap_fa
    (v : Fin 3 → FinOrdinalWord (Ordinal.omega0.{u} ^ (2 : Ordinal.{u})) TriAlpha) :
    (triRelStructure.{u}).RelMap TriRel.fa v ↔ v 0 = triFn true (v 1) (v 2) := by rfl

theorem triRelStructure_relMap_fb
    (v : Fin 3 → FinOrdinalWord (Ordinal.omega0.{u} ^ (2 : Ordinal.{u})) TriAlpha) :
    (triRelStructure.{u}).RelMap TriRel.fb v ↔ v 0 = triFn false (v 1) (v 2) := by rfl

/-- The structure `(FinOrdinalWord (ω^2) TriAlpha, f_a, f_b)` is `(ω^2)`-automatic (also an
unconditional non-degenerate witness of `AlphaAutomaticPresentation` on an infinite structure). -/
theorem triStructure_is_omegaSqAutomatic :
    IsAlphaAutomatic (Ordinal.omega0.{u} ^ (2 : Ordinal.{u})) triRelLanguage
      (FinOrdinalWord (Ordinal.omega0.{u} ^ (2 : Ordinal.{u})) TriAlpha) := by
  let α : Ordinal.{u} := Ordinal.omega0.{u} ^ (2 : Ordinal.{u})
  rw [isAlphaAutomatic_iff]
  exact ⟨{
    Alpha := TriAlpha
    QDom := Unit
    domAut := univAutomaton TriAlpha
    QEq := Unit
    eqAut := eqAutomaton TriAlpha
    QRel := fun _ => TriAutState
    relAut := fun R => match R with
      | .fa => triFnAut true
      | .fb => triFnAut false
    eq_equiv := by
      rw [eqAutomaton_rel]; exact ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
    rel_congr := fun R u v huv => by
      rw [eqAutomaton_rel] at huv
      have heq : (fun i => (u i).1) = (fun i => (v i).1) := funext fun i => huv i
      rw [heq]
    toFun := fun w => w.1
    surjective := fun w => ⟨⟨w, by rw [univAutomaton_language]; trivial⟩, rfl⟩
    ker_iff := fun u v => by
      rw [eqAutomaton_rel]
      simp only [mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rel_iff := fun R u => by
      cases R
      · have hvec : (fun i : Fin 3 => (u i).1) = ![(u 0).1, (u 1).1, (u 2).1] := by
          funext i; fin_cases i <;> rfl
        rw [triRelStructure_relMap_fa]
        change (u 0).1 = triFn true (u 1).1 (u 2).1 ↔ (fun i => (u i).1) ∈ (triFnAut true).rel α
        rw [hvec]; exact (triFnAut_rel true (u 0).1 (u 1).1 (u 2).1).symm
      · have hvec : (fun i : Fin 3 => (u i).1) = ![(u 0).1, (u 1).1, (u 2).1] := by
          funext i; fin_cases i <;> rfl
        rw [triRelStructure_relMap_fb]
        change (u 0).1 = triFn false (u 1).1 (u 2).1 ↔ (fun i => (u i).1) ∈ (triFnAut false).rel α
        rw [hvec]; exact (triFnAut_rel false (u 0).1 (u 1).1 (u 2).1).symm }⟩

/-- **Section 6 Conclusion (`main.tex:1324-1328`)**: the `(ω^2)`-automatic structure
`(FinOrdinalWord (ω^2) TriAlpha, f_a, f_b)` admits **no** word-automatic presentation. -/
theorem triStructure_not_wordAutomatic :
    ¬ IsWordAutomatic triRelLanguage
      (FinOrdinalWord (Ordinal.omega0.{u} ^ (2 : Ordinal.{u})) TriAlpha) := by
  classical
  rw [isWordAutomatic_iff]
  rintro ⟨P⟩
  let α : Ordinal.{u} := Ordinal.omega0.{u} ^ (2 : Ordinal.{u})
  let _ : Fintype P.Alpha := P.instFintypeAlpha
  let _ : Fintype P.QDom := P.instFintypeQDom
  let _ : Fintype (P.QRel TriRel.fa) := P.instFintypeQRel TriRel.fa
  let _ : Fintype (P.QRel TriRel.fb) := P.instFintypeQRel TriRel.fb
  let Q := Option P.QDom × P.QRel TriRel.fa × P.QRel TriRel.fb
  have _ : Finite Q :=
    inferInstanceAs (Finite (Option P.QDom × P.QRel TriRel.fa × P.QRel TriRel.fb))
  have _ : Finite P.Alpha := @Finite.of_fintype _ P.instFintypeAlpha
  let domDFA : WordDFA Q (Fin 1 → Option P.Alpha) :=
    { init := (some P.domAut.init, (P.relAut TriRel.fa).init, (P.relAut TriRel.fb).init)
      step := fun s a =>
        (match s.1, a 0 with
          | some q, some c => some (P.domAut.step q c)
          | _, _ => none, s.2.1, s.2.2)
      accept := {s | ∃ q ∈ P.domAut.accept, s.1 = some q} }
  have hdomDFA : ∀ w : List P.Alpha,
      domDFA.accepts (convolveList (Fin.cons w Fin.elim0)) ↔ P.domAut.accepts w := by
    intro w
    rw [convolveList_singleton, WordDFA.accepts_iff, WordDFA.accepts_iff]
    have hfold : ∀ (u : List P.Alpha) (q : P.QDom) (r1 : P.QRel TriRel.fa) (r2 : P.QRel TriRel.fb),
        domDFA.eval (some q, r1, r2) (u.map fun c _ => some c) =
          (some (P.domAut.eval q u), r1, r2) := by
      intro u
      induction u with
      | nil =>
        intro q r1 r2
        rw [List.map_nil, WordDFA.eval_nil, WordDFA.eval_nil]
      | cons c t ih =>
        intro q r1 r2
        rw [List.map_cons, WordDFA.eval_cons, WordDFA.eval_cons]
        exact ih (P.domAut.step q c) r1 r2
    rw [hfold w P.domAut.init _ _]
    simp [domDFA]
  let faDFA : WordDFA Q (Fin 3 → Option P.Alpha) :=
    { init := (some P.domAut.init, (P.relAut TriRel.fa).init, (P.relAut TriRel.fb).init)
      step := fun s a => (s.1, (P.relAut TriRel.fa).step s.2.1 a, s.2.2)
      accept := {s | s.2.1 ∈ (P.relAut TriRel.fa).accept} }
  have hfaDFA : ∀ u : List (Fin 3 → Option P.Alpha),
      faDFA.accepts u ↔ (P.relAut TriRel.fa).accepts u := by
    intro u
    have hfold : ∀ (u : List (Fin 3 → Option P.Alpha)) (s : Q),
        (faDFA.eval s u).2.1 = (P.relAut TriRel.fa).eval s.2.1 u := by
      intro u; induction u with
      | nil => intro s; rw [WordDFA.eval_nil, WordDFA.eval_nil]
      | cons a t ih =>
        intro s
        rw [WordDFA.eval_cons, WordDFA.eval_cons]
        exact ih (faDFA.step s a)
    rw [WordDFA.accepts_iff, WordDFA.accepts_iff]
    change (faDFA.eval faDFA.init u).2.1 ∈ (P.relAut TriRel.fa).accept ↔ _
    rw [hfold u faDFA.init]
  let fbDFA : WordDFA Q (Fin 3 → Option P.Alpha) :=
    { init := (some P.domAut.init, (P.relAut TriRel.fa).init, (P.relAut TriRel.fb).init)
      step := fun s a => (s.1, s.2.1, (P.relAut TriRel.fb).step s.2.2 a)
      accept := {s | s.2.2 ∈ (P.relAut TriRel.fb).accept} }
  have hfbDFA : ∀ u : List (Fin 3 → Option P.Alpha),
      fbDFA.accepts u ↔ (P.relAut TriRel.fb).accepts u := by
    intro u
    have hfold : ∀ (u : List (Fin 3 → Option P.Alpha)) (s : Q),
        (fbDFA.eval s u).2.2 = (P.relAut TriRel.fb).eval s.2.2 u := by
      intro u; induction u with
      | nil => intro s; rw [WordDFA.eval_nil, WordDFA.eval_nil]
      | cons a t ih =>
        intro s
        rw [WordDFA.eval_cons, WordDFA.eval_cons]
        exact ih (fbDFA.step s a)
    rw [WordDFA.accepts_iff, WordDFA.accepts_iff]
    change (fbDFA.eval fbDFA.init u).2.2 ∈ (P.relAut TriRel.fb).accept ↔ _
    rw [hfold u fbDFA.init]
  let Φw : WordAutomatonRelFamily Q P.Alpha (Fin 3) :=
    { paramArity := fun i => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 2
      aut := fun i => match i with | ⟨0, _⟩ => domDFA | ⟨1, _⟩ => faDFA | ⟨2, _⟩ => fbDFA }
  let Famw : Set (Set (List P.Alpha)) :=
    {E | ∃ (hE : E ⊆ {w | P.domAut.accepts w}) (n : ℕ),
      (∀ u₁ (h₁ : u₁ ∈ E) u₂ (h₂ : u₂ ∈ E),
        P.toFun ⟨u₁, hE h₁⟩ = P.toFun ⟨u₂, hE h₂⟩ → u₁ = u₂) ∧
      ∀ z : FinOrdinalWord α TriAlpha,
        z ∈ triWords.{u} n ↔ ∃ (u : List P.Alpha) (hu : u ∈ E), P.toFun ⟨u, hE hu⟩ = z}
  have hFamw_large : ∀ N : ℕ, ∃ E ∈ Famw, E.Finite ∧ N < E.ncard := by
    intro N
    let lift : FinOrdinalWord α TriAlpha → List P.Alpha := fun z =>
      (Classical.choose (P.surjective z)).1
    have hlift_dom : ∀ z, P.domAut.accepts (lift z) := fun z =>
      (Classical.choose (P.surjective z)).2
    have hlift_fun : ∀ z, P.toFun ⟨lift z, hlift_dom z⟩ = z := fun z =>
      Classical.choose_spec (P.surjective z)
    have hlift_inj : Function.Injective lift := fun z₁ z₂ h => by
      have h' : (⟨lift z₁, hlift_dom z₁⟩ : {w // P.domAut.accepts w}) =
          ⟨lift z₂, hlift_dom z₂⟩ := Subtype.ext h
      rw [← hlift_fun z₁, ← hlift_fun z₂, h']
    refine ⟨lift '' triWords.{u} N, ?_, (triWords_finite.{u} N).image lift, ?_⟩
    · refine ⟨by rintro _ ⟨z, _, rfl⟩; exact hlift_dom z, N, ?_, ?_⟩
      · rintro _ ⟨z₁, _, rfl⟩ _ ⟨z₂, _, rfl⟩ hEq
        rw [hlift_fun z₁, hlift_fun z₂] at hEq; rw [hEq]
      · intro z
        constructor
        · intro hz; exact ⟨lift z, ⟨z, hz, rfl⟩, hlift_fun z⟩
        · rintro ⟨_, ⟨z', hz', rfl⟩, hEq⟩; rw [hlift_fun z'] at hEq; exact hEq ▸ hz'
    · rw [Set.ncard_image_of_injective _ hlift_inj, card_triWords]
      have hexp : N < (N + 1) * (N + 2) / 2 := by
        have : 2 * N + 2 ≤ (N + 1) * (N + 2) := by nlinarith
        omega
      exact hexp.trans Nat.lt_two_pow_self
  obtain ⟨k, hdel⟩ := delhomme_wordAutomatic_growthRate Φw
  obtain ⟨m, hm_ge, r, hgr_eq, hr_le⟩ :=
    hdel Famw hFamw_large (2 ^ ((k + 1) * (k + 2) / 2))
  have hlt_top : growthRate Φw.toRelSpecs Famw m < ⊤ := hgr_eq ▸ WithTop.coe_lt_top r
  have hexE : ∃ E ∈ Famw, E.encard = (m : ℕ∞) := by
    by_contra hnone
    push Not at hnone
    have htop : growthRate Φw.toRelSpecs Famw m = ⊤ := by
      rw [growthRate_eq]; refine le_antisymm le_top ?_
      simp only [le_iInf_iff]; intro E hE hcard; exact absurd hcard (hnone E hE)
    exact hlt_top.ne htop
  obtain ⟨E₀, hE₀mem, hE₀card⟩ := hexE
  obtain ⟨hE₀dom, n, hE₀inj, hE₀bij⟩ := hE₀mem
  have hm_eq : m = 2 ^ ((n + 1) * (n + 2) / 2) := by
    let φ : E₀ → triWords.{u} n := fun u =>
      ⟨P.toFun ⟨u.1, hE₀dom u.2⟩, (hE₀bij _).mpr ⟨u.1, u.2, rfl⟩⟩
    have hφ_bij : Function.Bijective φ := by
      refine ⟨fun u₁ u₂ h => Subtype.ext (hE₀inj u₁.1 u₁.2 u₂.1 u₂.2 (congrArg Subtype.val h)),
        fun z => ?_⟩
      obtain ⟨u, hu, hfun⟩ := (hE₀bij z.1).mp z.2
      exact ⟨⟨u, hu⟩, Subtype.ext hfun⟩
    have hE₀fin : E₀.Finite := Set.encard_lt_top_iff.mp (hE₀card ▸ WithTop.coe_lt_top m)
    have hTnfin := triWords_finite.{u} n
    let _ : Fintype E₀ := Fintype.ofFinset hE₀fin.toFinset fun _ => hE₀fin.mem_toFinset
    let _ : Fintype (triWords.{u} n) :=
      Fintype.ofFinset hTnfin.toFinset fun _ => hTnfin.mem_toFinset
    have hcardE : E₀.ncard = Fintype.card E₀ := by
      rw [Set.ncard_eq_toFinset_card _ hE₀fin]
      exact (Fintype.card_ofFinset hE₀fin.toFinset fun _ => hE₀fin.mem_toFinset).symm
    have hcardT : (triWords.{u} n).ncard = Fintype.card (triWords.{u} n) := by
      rw [Set.ncard_eq_toFinset_card _ hTnfin]
      exact (Fintype.card_ofFinset hTnfin.toFinset fun _ => hTnfin.mem_toFinset).symm
    have hm_ncard : m = E₀.ncard :=
      Nat.cast_injective (hE₀card.symm.trans hE₀fin.cast_ncard_eq.symm)
    rw [hm_ncard, hcardE, Fintype.card_of_bijective hφ_bij, ← hcardT, card_triWords]
  have hlb : ((m * 2 ^ (n + 2) : ℕ) : ℕ∞) ≤ growthRate Φw.toRelSpecs Famw m := by
    rw [growthRate_eq]; simp only [le_iInf_iff]
    intro E hEFam hEcard
    obtain ⟨hEdom, n', hEinj, hEbij⟩ := hEFam
    have hn'_eq : n' = n := by
      let φ : E → triWords.{u} n' := fun u =>
        ⟨P.toFun ⟨u.1, hEdom u.2⟩, (hEbij _).mpr ⟨u.1, u.2, rfl⟩⟩
      have hφ_bij : Function.Bijective φ :=
        ⟨fun u₁ u₂ h => Subtype.ext (hEinj u₁.1 u₁.2 u₂.1 u₂.2 (congrArg Subtype.val h)),
          fun z => by
            obtain ⟨u, hu, hfun⟩ := (hEbij z.1).mp z.2
            exact ⟨⟨u, hu⟩, Subtype.ext hfun⟩⟩
      have hEfin : E.Finite := Set.encard_lt_top_iff.mp (hEcard ▸ WithTop.coe_lt_top m)
      have hTn'fin := triWords_finite.{u} n'
      let _ : Fintype E := Fintype.ofFinset hEfin.toFinset fun _ => hEfin.mem_toFinset
      let _ : Fintype (triWords.{u} n') :=
        Fintype.ofFinset hTn'fin.toFinset fun _ => hTn'fin.mem_toFinset
      have hcardE : E.ncard = Fintype.card E := by
        rw [Set.ncard_eq_toFinset_card _ hEfin]
        exact (Fintype.card_ofFinset hEfin.toFinset fun _ => hEfin.mem_toFinset).symm
      have hcardT : (triWords.{u} n').ncard = Fintype.card (triWords.{u} n') := by
        rw [Set.ncard_eq_toFinset_card _ hTn'fin]
        exact (Fintype.card_ofFinset hTn'fin.toFinset fun _ => hTn'fin.mem_toFinset).symm
      have hm_ncard : m = E.ncard :=
        Nat.cast_injective (hEcard.symm.trans hEfin.cast_ncard_eq.symm)
      have hpow : 2 ^ ((n' + 1) * (n' + 2) / 2) = 2 ^ ((n + 1) * (n + 2) / 2) := by
        rw [← hm_eq, hm_ncard, hcardE, Fintype.card_of_bijective hφ_bij, ← hcardT, card_triWords]
      have hdiv := Nat.pow_right_injective (by omega : 2 ≤ 2) hpow
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (n' + 1) * (n' + 2) + 2 ≤ (n + 1) * (n + 2) := by nlinarith
        omega
      · have : (n + 1) * (n + 2) + 2 ≤ (n' + 1) * (n' + 2) := by nlinarith
        omega
    subst n'
    rw [growthRateOn_eq]; simp only [le_iInf_iff]
    intro M hMmax
    obtain ⟨_, hMcov⟩ := isMaximalFree_iff.mp hMmax
    have hex_g : ∀ z : triWords.{u} (n + 1),
        ∃ g ∈ M, ∃ hg : P.domAut.accepts g, P.toFun ⟨g, hg⟩ = z.1 := by
      rintro ⟨z, hz⟩
      obtain ⟨⟨uz, huzdom⟩, huzfun⟩ := P.surjective z
      obtain ⟨g, hgM, hsim⟩ := hMcov uz
      have hgdom : P.domAut.accepts g := by
        have h := (Indistinguishable_wordToRelSpecs_iff Φw _ _ _).mp hsim 0 Fin.elim0
          (fun j => Fin.elim0 j)
        dsimp only [Φw] at h
        rw [hdomDFA, hdomDFA] at h
        exact h.mp huzdom
      refine ⟨g, hgM, hgdom, ?_⟩
      rw [triWords_succ] at hz
      rcases hz with ⟨⟨w, v⟩, ⟨hw, hv⟩, rfl⟩ | ⟨⟨w, v⟩, ⟨hw, hv⟩, rfl⟩
      · obtain ⟨uw, huwE, huwfun⟩ := (hEbij w).mp hw
        obtain ⟨uv, huvE, huvfun⟩ := (hEbij v).mp hv
        have h := (Indistinguishable_wordToRelSpecs_iff Φw _ _ _).mp hsim 1 ![uw, uv]
          (fun j => Fin.cases huwE (Fin.cases huvE fun k => k.elim0) j)
        dsimp only [Φw] at h
        rw [hfaDFA, hfaDFA] at h
        let vecU : Fin 3 → {x : List P.Alpha // P.domAut.accepts x} :=
          ![⟨uz, huzdom⟩, ⟨uw, hEdom huwE⟩, ⟨uv, hEdom huvE⟩]
        let vecG : Fin 3 → {x : List P.Alpha // P.domAut.accepts x} :=
          ![⟨g, hgdom⟩, ⟨uw, hEdom huwE⟩, ⟨uv, hEdom huvE⟩]
        have hv1 : Fin.cons uz ![uw, uv] = fun i => (vecU i).1 := by funext i; fin_cases i <;> rfl
        have hv2 : Fin.cons g ![uw, uv] = fun i => (vecG i).1 := by funext i; fin_cases i <;> rfl
        rw [hv1, hv2] at h
        have hrelU : (P.relAut TriRel.fa).accepts (convolveList fun i => (vecU i).1) :=
          (P.rel_iff TriRel.fa vecU).mp ((triRelStructure_relMap_fa _).mpr (by
            change P.toFun ⟨uz, huzdom⟩ = triFn true (P.toFun ⟨uw, hEdom huwE⟩)
              (P.toFun ⟨uv, hEdom huvE⟩)
            rw [huzfun, huwfun, huvfun]))
        have hrelG :=
          (triRelStructure_relMap_fa _).mp ((P.rel_iff TriRel.fa vecG).mpr (h.mp hrelU))
        change P.toFun ⟨g, hgdom⟩ =
            triFn true (P.toFun ⟨uw, hEdom huwE⟩) (P.toFun ⟨uv, hEdom huvE⟩) at hrelG
        rwa [huwfun, huvfun] at hrelG
      · obtain ⟨uw, huwE, huwfun⟩ := (hEbij w).mp hw
        obtain ⟨uv, huvE, huvfun⟩ := (hEbij v).mp hv
        have h := (Indistinguishable_wordToRelSpecs_iff Φw _ _ _).mp hsim 2 ![uw, uv]
          (fun j => Fin.cases huwE (Fin.cases huvE fun k => k.elim0) j)
        dsimp only [Φw] at h
        rw [hfbDFA, hfbDFA] at h
        let vecU : Fin 3 → {x : List P.Alpha // P.domAut.accepts x} :=
          ![⟨uz, huzdom⟩, ⟨uw, hEdom huwE⟩, ⟨uv, hEdom huvE⟩]
        let vecG : Fin 3 → {x : List P.Alpha // P.domAut.accepts x} :=
          ![⟨g, hgdom⟩, ⟨uw, hEdom huwE⟩, ⟨uv, hEdom huvE⟩]
        have hv1 : Fin.cons uz ![uw, uv] = fun i => (vecU i).1 := by funext i; fin_cases i <;> rfl
        have hv2 : Fin.cons g ![uw, uv] = fun i => (vecG i).1 := by funext i; fin_cases i <;> rfl
        rw [hv1, hv2] at h
        have hrelU : (P.relAut TriRel.fb).accepts (convolveList fun i => (vecU i).1) :=
          (P.rel_iff TriRel.fb vecU).mp ((triRelStructure_relMap_fb _).mpr (by
            change P.toFun ⟨uz, huzdom⟩ = triFn false (P.toFun ⟨uw, hEdom huwE⟩)
              (P.toFun ⟨uv, hEdom huvE⟩)
            rw [huzfun, huwfun, huvfun]))
        have hrelG :=
          (triRelStructure_relMap_fb _).mp ((P.rel_iff TriRel.fb vecG).mpr (h.mp hrelU))
        change P.toFun ⟨g, hgdom⟩ =
            triFn false (P.toFun ⟨uw, hEdom huwE⟩) (P.toFun ⟨uv, hEdom huvE⟩) at hrelG
        rwa [huwfun, huvfun] at hrelG
    let gFun : triWords.{u} (n + 1) → List P.Alpha := fun z => Classical.choose (hex_g z)
    have hg_spec : ∀ z, gFun z ∈ M ∧ ∃ hg : P.domAut.accepts (gFun z),
        P.toFun ⟨gFun z, hg⟩ = z.1 :=
      fun z => Classical.choose_spec (hex_g z)
    have hg_dom : ∀ z, P.domAut.accepts (gFun z) := fun z => (hg_spec z).2.1
    have hg_fun : ∀ z, P.toFun ⟨gFun z, hg_dom z⟩ = z.1 := fun z => (hg_spec z).2.2
    have hg_inj : Function.Injective gFun := fun z₁ z₂ h => by
      have h' : (⟨gFun z₁, hg_dom z₁⟩ : {w // P.domAut.accepts w}) = ⟨gFun z₂, hg_dom z₂⟩ :=
        Subtype.ext h
      exact Subtype.ext (by rw [← hg_fun z₁, ← hg_fun z₂, h'])
    let F : Set (List P.Alpha) := Set.range gFun
    have hF_mem : F ∈ Famw := by
      refine ⟨by rintro _ ⟨z, rfl⟩; exact hg_dom z, n + 1, ?_, ?_⟩
      · rintro _ ⟨z₁, rfl⟩ _ ⟨z₂, rfl⟩ hEq
        rw [hg_fun z₁, hg_fun z₂] at hEq; rw [Subtype.ext hEq]
      · intro z
        constructor
        · intro hz; exact ⟨gFun ⟨z, hz⟩, ⟨⟨z, hz⟩, rfl⟩, hg_fun ⟨z, hz⟩⟩
        · rintro ⟨_, ⟨z', rfl⟩, hEq⟩; rw [hg_fun z'] at hEq; exact hEq ▸ z'.2
    have hF_sub : F ⊆ M := by rintro _ ⟨z, rfl⟩; exact (hg_spec z).1
    have hTn1fin := triWords_finite.{u} (n + 1)
    let _ : Fintype (triWords.{u} (n + 1)) :=
      Fintype.ofFinset hTn1fin.toFinset fun _ => hTn1fin.mem_toFinset
    have hcardT1 : (triWords.{u} (n + 1)).ncard = Fintype.card (triWords.{u} (n + 1)) := by
      rw [Set.ncard_eq_toFinset_card _ hTn1fin]
      exact (Fintype.card_ofFinset hTn1fin.toFinset fun _ => hTn1fin.mem_toFinset).symm
    have hF_enc : F.encard = ((m * 2 ^ (n + 2) : ℕ) : ℕ∞) := by
      rw [show F = gFun '' Set.univ from (Set.image_univ).symm,
        hg_inj.injOn.encard_image, Set.encard_univ, ENat.card_eq_coe_fintype_card, ← hcardT1,
        card_triWords, hm_eq]
      congr 1
      rw [← pow_add]; congr 1
      have h2 : (n + 1 + 1) * (n + 1 + 2) = (n + 1) * (n + 2) + 2 * (n + 2) := by ring
      rw [h2, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
    rw [restrictCard_eq]
    exact hF_enc.symm.trans_le
      (le_iSup_of_le F (le_iSup_of_le hF_mem (le_iSup_of_le hF_sub le_rfl)))
  have hlb_nat : m * 2 ^ (n + 2) ≤ r := Nat.cast_le.mp (by rw [← hgr_eq]; exact hlb)
  have hkn : k ≤ n := by
    by_contra hlt
    have h1 : (n + 1) * (n + 2) + 2 ≤ (k + 1) * (k + 2) := by nlinarith
    have h2 : (n + 1) * (n + 2) / 2 < (k + 1) * (k + 2) / 2 := by omega
    have h3 : 2 ^ ((n + 1) * (n + 2) / 2) < 2 ^ ((k + 1) * (k + 2) / 2) :=
      Nat.pow_lt_pow_right (by omega) h2
    omega
  have hk_lt : k < 2 ^ (n + 2) := (Nat.lt_two_pow_self (n := n + 2)).trans_le' (by omega)
  have hm_pos : 0 < m := hm_eq ▸ Nat.one_le_pow _ _ (by omega)
  have hstrict : k * m < m * 2 ^ (n + 2) := by
    rw [Nat.mul_comm k m]; exact Nat.mul_lt_mul_of_pos_left hk_lt hm_pos
  omega

end

end Papers.arxiv_1410_5197
