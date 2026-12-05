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

import Papers.arxiv_1410_5197.RunConcat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 6 (Part I): Triangular `(ω^2)`-Words and Explicit 14-State Automata

Formalizes the definitions and automaton correctness for Section 6 (`main.tex:1256-1297`):
- the 3-letter alphabet `TriAlpha = {a, b, ◇}`;
- triangular ordinal domains `D_n = {ω·n₁ + n₂ | n₁ + n₂ ≤ n}` (`triDom`) and word sets
  `T_n = {w | supp(w) = D_n}` (`triWords`);
- the binary operations `f_a, f_b` (`triFn`) and the recurrence `T_{n+1} = f_a(T_n²) ∪ f_b(T_n²)`;
- explicit 14-state `(ω^2)`-automata `triFnAut` recognizing the ternary graphs of `f_a` and `f_b`.

## Main definitions

- `TriAlpha`, `triDom`, `triWords`, `triFn`, `TriAutState`, `triFnAut`, `triPhi`.

## Main results

- `card_triDom`, `triWords_finite`, `card_triWords`: exact cardinalities of `D_n` and `T_n`.
- `triWords_succ`: `T_{n+1} = f_a(T_n × T_n) ∪ f_b(T_n × T_n)`.
- `triFnAut_rel`: exact recognition `![z, w, v] ∈ (triFnAut tag).rel (ω^2) ↔ z = triFn tag w v`.
-/

namespace Papers.arxiv_1410_5197

open Ordinal Set

universe u

public section

/-! ### Alphabet, Coordinates Below `ω^2`, Domains `D_n`, and Word Sets `T_n` -/

/-- The 3-letter alphabet `Σ = {a, b, ◇}` of Section 6 (`main.tex:1276`). -/
inductive TriAlpha where
  | a : TriAlpha
  | b : TriAlpha
  | blank : TriAlpha
  deriving DecidableEq

instance : Inhabited TriAlpha := ⟨.blank⟩

instance : Fintype TriAlpha where
  elems := {.a, .b, .blank}
  complete := fun x => by cases x <;> simp

private theorem omegaSq_eq_mul :
    Ordinal.omega0.{u} ^ (2 : Ordinal.{u}) = Ordinal.omega0.{u} * Ordinal.omega0.{u} := by
  rw [show (2 : Ordinal.{u}) = 1 + 1 from by norm_num, Ordinal.opow_add, Ordinal.opow_one]

/-- Every ordinal `ω · n₁ + n₂` with `n₁, n₂ : ℕ` lies strictly below `ω ^ 2`. -/
theorem omega_mul_add_lt_omegaSq (n₁ n₂ : ℕ) :
    Ordinal.omega0.{u} * (n₁ : Ordinal.{u}) + (n₂ : Ordinal.{u}) <
      Ordinal.omega0.{u} ^ (2 : Ordinal.{u}) := by
  rw [omegaSq_eq_mul]
  calc Ordinal.omega0.{u} * (n₁ : Ordinal.{u}) + (n₂ : Ordinal.{u})
      < Ordinal.omega0.{u} * (n₁ : Ordinal.{u}) + Ordinal.omega0.{u} :=
        add_lt_add_right (Ordinal.natCast_lt_omega0 n₂) _
    _ = Ordinal.omega0.{u} * ((n₁ + 1 : ℕ) : Ordinal.{u}) := by
        rw [Nat.cast_add, Nat.cast_one, mul_add_one]
    _ < Ordinal.omega0.{u} * Ordinal.omega0.{u} :=
        mul_lt_mul_of_pos_left (Ordinal.natCast_lt_omega0 (n₁ + 1)) Ordinal.omega0_pos

private theorem omega_mul_add_inj {a₁ b₁ a₂ b₂ : ℕ}
    (h : Ordinal.omega0.{u} * (a₁ : Ordinal.{u}) + (b₁ : Ordinal.{u}) =
      Ordinal.omega0.{u} * (a₂ : Ordinal.{u}) + (b₂ : Ordinal.{u})) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have ha : a₁ = a₂ := by
    rcases lt_trichotomy a₁ a₂ with hlt | heq | hgt
    · exfalso
      have h1 : Ordinal.omega0.{u} * (a₁ : Ordinal.{u}) + (b₁ : Ordinal.{u}) <
          Ordinal.omega0.{u} * (a₂ : Ordinal.{u}) + (b₂ : Ordinal.{u}) :=
        calc Ordinal.omega0.{u} * (a₁ : Ordinal.{u}) + (b₁ : Ordinal.{u})
            < Ordinal.omega0.{u} * (a₁ : Ordinal.{u}) + Ordinal.omega0.{u} :=
              add_lt_add_right (Ordinal.natCast_lt_omega0 b₁) _
          _ = Ordinal.omega0.{u} * ((a₁ + 1 : ℕ) : Ordinal.{u}) := by
              rw [Nat.cast_add, Nat.cast_one, mul_add_one]
          _ ≤ Ordinal.omega0.{u} * (a₂ : Ordinal.{u}) :=
              mul_le_mul_right (by exact_mod_cast Nat.succ_le_of_lt hlt) _
          _ ≤ Ordinal.omega0.{u} * (a₂ : Ordinal.{u}) + (b₂ : Ordinal.{u}) := ord_le_add_right _ _
      exact h1.ne h
    · exact heq
    · exfalso
      have h1 : Ordinal.omega0.{u} * (a₂ : Ordinal.{u}) + (b₂ : Ordinal.{u}) <
          Ordinal.omega0.{u} * (a₁ : Ordinal.{u}) + (b₁ : Ordinal.{u}) :=
        calc Ordinal.omega0.{u} * (a₂ : Ordinal.{u}) + (b₂ : Ordinal.{u})
            < Ordinal.omega0.{u} * (a₂ : Ordinal.{u}) + Ordinal.omega0.{u} :=
              add_lt_add_right (Ordinal.natCast_lt_omega0 b₂) _
          _ = Ordinal.omega0.{u} * ((a₂ + 1 : ℕ) : Ordinal.{u}) := by
              rw [Nat.cast_add, Nat.cast_one, mul_add_one]
          _ ≤ Ordinal.omega0.{u} * (a₁ : Ordinal.{u}) :=
              mul_le_mul_right (by exact_mod_cast Nat.succ_le_of_lt hgt) _
          _ ≤ Ordinal.omega0.{u} * (a₁ : Ordinal.{u}) + (b₁ : Ordinal.{u}) := ord_le_add_right _ _
      exact h1.ne h.symm
  subst ha
  exact ⟨rfl, Nat.cast_injective (add_left_cancel h)⟩

private theorem exists_omegaSq_decomp {ξ : Ordinal.{u}}
    (hξ : ξ < Ordinal.omega0.{u} ^ (2 : Ordinal.{u})) :
    ∃ p : ℕ × ℕ, ξ = Ordinal.omega0.{u} * (p.1 : Ordinal.{u}) + (p.2 : Ordinal.{u}) := by
  have hdiv : ξ / Ordinal.omega0.{u} < Ordinal.omega0.{u} := by
    by_contra hge
    have hle : Ordinal.omega0.{u} ≤ ξ / Ordinal.omega0.{u} := not_lt.mp hge
    have hmul : Ordinal.omega0.{u} * Ordinal.omega0.{u} ≤ ξ :=
      (mul_le_mul_right hle _).trans (Ordinal.mul_div_le ξ _)
    exact not_lt_of_ge hmul (omegaSq_eq_mul ▸ hξ)
  have hmod : ξ % Ordinal.omega0.{u} < Ordinal.omega0.{u} :=
    Ordinal.mod_lt ξ Ordinal.omega0_ne_zero
  obtain ⟨n₁, hn₁⟩ := Ordinal.lt_omega0.mp hdiv
  obtain ⟨n₂, hn₂⟩ := Ordinal.lt_omega0.mp hmod
  exact ⟨(n₁, n₂), by rw [← Ordinal.div_add_mod ξ Ordinal.omega0.{u}, hn₁, hn₂]⟩

/-- The triangular ordinal domain `D_n = {ω · n₁ + n₂ | n₁ + n₂ ≤ n}` (`main.tex:1273`). -/
noncomputable def triDom (n : ℕ) : Finset Ordinal.{u} := by
  classical
  exact ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p => p.1 + p.2 ≤ n)).image
    (fun p => Ordinal.omega0.{u} * (p.1 : Ordinal.{u}) + (p.2 : Ordinal.{u}))

theorem mem_triDom_iff {n : ℕ} {ξ : Ordinal.{u}} :
    ξ ∈ triDom.{u} n ↔
      ∃ n₁ n₂ : ℕ, n₁ + n₂ ≤ n ∧
        ξ = Ordinal.omega0.{u} * (n₁ : Ordinal.{u}) + (n₂ : Ordinal.{u}) := by
  classical
  simp only [triDom, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨n₁, n₂⟩, ⟨_, hle⟩, rfl⟩
    exact ⟨n₁, n₂, hle, rfl⟩
  · rintro ⟨n₁, n₂, hle, rfl⟩
    exact ⟨⟨n₁, n₂⟩, ⟨⟨by omega, by omega⟩, hle⟩, rfl⟩

theorem triDom_lt_omegaSq {n : ℕ} {ξ : Ordinal.{u}} (hξ : ξ ∈ triDom.{u} n) :
    ξ < Ordinal.omega0.{u} ^ (2 : Ordinal.{u}) := by
  obtain ⟨n₁, n₂, _, rfl⟩ := mem_triDom_iff.mp hξ
  exact omega_mul_add_lt_omegaSq n₁ n₂

/-- `|D_n| = (n + 1)(n + 2) / 2` (`main.tex:1302-1303`). -/
theorem card_triDom (n : ℕ) : (triDom.{u} n).card = (n + 1) * (n + 2) / 2 := by
  classical
  let f : ℕ × ℕ → Ordinal.{u} := fun p =>
    Ordinal.omega0.{u} * (p.1 : Ordinal.{u}) + (p.2 : Ordinal.{u})
  have hf_inj : Function.Injective f := fun p₁ p₂ h => by
    have ⟨h1, h2⟩ := omega_mul_add_inj h
    exact Prod.ext h1 h2
  induction n with
  | zero =>
    have h0 : triDom.{u} 0 = {0} := by
      ext ξ; rw [mem_triDom_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨n₁, n₂, hle, rfl⟩
        have hn1 : n₁ = 0 := by omega
        have hn2 : n₂ = 0 := by omega
        simp [hn1, hn2]
      · rintro rfl; exact ⟨0, 0, le_rfl, by simp⟩
    rw [h0]; rfl
  | succ n ih =>
    let diag : Finset Ordinal.{u} :=
      (Finset.range (n + 2)).image (fun k => f (k, n + 1 - k))
    have hdiag_card : diag.card = n + 2 := by
      rw [Finset.card_image_of_injective _ (fun k₁ k₂ h => by
        have h1 := hf_inj h; exact congrArg Prod.fst h1), Finset.card_range]
    have hdisj : Disjoint (triDom.{u} n) diag := by
      rw [Finset.disjoint_left]
      intro ξ h1 h2
      obtain ⟨a₁, b₁, hab, rfl⟩ := mem_triDom_iff.mp h1
      obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp h2
      have hk_le : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have ⟨h1', h2'⟩ := omega_mul_add_inj heq
      omega
    have hunion : triDom.{u} (n + 1) = triDom.{u} n ∪ diag := by
      ext ξ
      rw [mem_triDom_iff, Finset.mem_union, mem_triDom_iff]
      simp only [diag, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨n₁, n₂, hle, rfl⟩
        by_cases hlt : n₁ + n₂ ≤ n
        · exact Or.inl ⟨n₁, n₂, hlt, rfl⟩
        · right
          refine ⟨n₁, by omega, ?_⟩
          have : n + 1 - n₁ = n₂ := by omega
          rw [this]
      · rintro (⟨n₁, n₂, hle, rfl⟩ | ⟨k, hk, rfl⟩)
        · exact ⟨n₁, n₂, by omega, rfl⟩
        · have hk_le : k ≤ n + 1 := Nat.lt_succ_iff.mp hk
          exact ⟨k, n + 1 - k, by omega, rfl⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj, ih, hdiag_card]
    have h2 : (n + 1 + 1) * (n + 1 + 2) = (n + 1) * (n + 2) + 2 * (n + 2) := by ring
    rw [h2, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]

/-- `T_n`: `(ω^2)`-words over `TriAlpha` with support `D_n` (`main.tex:1275`). -/
def triWords (n : ℕ) : Set (FinOrdinalWord (Ordinal.omega0.{u} ^ (2 : Ordinal.{u})) TriAlpha) :=
  {w | w.supp = triDom.{u} n}

theorem mem_triWords_iff {n : ℕ}
    {w : FinOrdinalWord (Ordinal.omega0.{u} ^ (2 : Ordinal.{u})) TriAlpha} :
    w ∈ triWords.{u} n ↔ w.supp = triDom.{u} n := by rfl

/-- `T_n` is finite and has cardinality `2^{(n + 1)(n + 2) / 2}` (`main.tex:1304`). -/
theorem triWords_finite (n : ℕ) : (triWords.{u} n).Finite := by
  classical
  let toBool : triWords.{u} n → (triDom.{u} n → Bool) := fun w ξ =>
    decide (w.1.toFun ⟨ξ.1, mem_Iio.mpr (triDom_lt_omegaSq ξ.2)⟩ = .a)
  have hinj : Function.Injective toBool := fun w₁ w₂ h => by
    apply Subtype.ext; ext ⟨ξ, hξ⟩
    by_cases hmem : ξ ∈ triDom.{u} n
    · have hne1 : w₁.1.toFun ⟨ξ, hξ⟩ ≠ .blank :=
        (w₁.1.mem_supp_iff.mp (w₁.2.symm ▸ hmem)).2
      have hne2 : w₂.1.toFun ⟨ξ, hξ⟩ ≠ .blank :=
        (w₂.1.mem_supp_iff.mp (w₂.2.symm ▸ hmem)).2
      have hdec := congrFun h ⟨ξ, hmem⟩
      dsimp only [toBool] at hdec
      cases h1 : w₁.1.toFun ⟨ξ, hξ⟩ <;> cases h2 : w₂.1.toFun ⟨ξ, hξ⟩ <;>
        simp [h1, h2] at hne1 hne2 hdec ⊢
    · have hb1 : w₁.1.toFun ⟨ξ, hξ⟩ = .blank := by
        by_contra hne
        exact hmem (w₁.2 ▸ w₁.1.mem_supp_iff.mpr ⟨hξ, hne⟩)
      have hb2 : w₂.1.toFun ⟨ξ, hξ⟩ = .blank := by
        by_contra hne
        exact hmem (w₂.2 ▸ w₂.1.mem_supp_iff.mpr ⟨hξ, hne⟩)
      rw [hb1, hb2]
  exact Set.finite_coe_iff.mp (Finite.of_injective toBool hinj)

theorem card_triWords (n : ℕ) :
    (triWords.{u} n).ncard = 2 ^ ((n + 1) * (n + 2) / 2) := by
  classical
  let toBool : triWords.{u} n → (triDom.{u} n → Bool) := fun w ξ =>
    decide (w.1.toFun ⟨ξ.1, mem_Iio.mpr (triDom_lt_omegaSq ξ.2)⟩ = .a)
  let ofBool : (triDom.{u} n → Bool) → triWords.{u} n := fun f =>
    let w : FinOrdinalWord (Ordinal.omega0.{u} ^ (2 : Ordinal.{u})) TriAlpha :=
      { toFun := fun ξ =>
          if h : ξ.1 ∈ triDom.{u} n then if f ⟨ξ.1, h⟩ then .a else .b else .blank
        finite_support := by
          refine ((triDom.{u} n).preimage Subtype.val
            Subtype.val_injective.injOn).finite_toSet.subset ?_
          intro ξ hξ
          simp only [mem_ofPred_eq, Finset.mem_coe, Finset.mem_preimage] at hξ ⊢
          by_contra hnot; exact hξ (by simp [hnot]; rfl) }
    ⟨w, by
      ext ξ; rw [FinOrdinalWord.mem_supp_iff]
      constructor
      · rintro ⟨_, hne⟩
        by_contra hnot; exact hne (by simp [w, hnot]; rfl)
      · intro hξ
        refine ⟨triDom_lt_omegaSq hξ, ?_⟩
        simp only [w, hξ, ↓reduceDIte]
        cases f ⟨ξ, hξ⟩ <;> decide⟩
  have hbij : Function.Bijective toBool := by
    refine ⟨fun w₁ w₂ h => ?_, fun f => ⟨ofBool f, ?_⟩⟩
    · apply Subtype.ext; ext ⟨ξ, hξ⟩
      by_cases hmem : ξ ∈ triDom.{u} n
      · have hne1 : w₁.1.toFun ⟨ξ, hξ⟩ ≠ .blank :=
          (w₁.1.mem_supp_iff.mp (w₁.2.symm ▸ hmem)).2
        have hne2 : w₂.1.toFun ⟨ξ, hξ⟩ ≠ .blank :=
          (w₂.1.mem_supp_iff.mp (w₂.2.symm ▸ hmem)).2
        have hdec := congrFun h ⟨ξ, hmem⟩
        dsimp only [toBool] at hdec
        cases h1 : w₁.1.toFun ⟨ξ, hξ⟩ <;> cases h2 : w₂.1.toFun ⟨ξ, hξ⟩ <;>
          simp [h1, h2] at hne1 hne2 hdec ⊢
      · have hb1 : w₁.1.toFun ⟨ξ, hξ⟩ = .blank := by
          by_contra hne
          exact hmem (w₁.2 ▸ w₁.1.mem_supp_iff.mpr ⟨hξ, hne⟩)
        have hb2 : w₂.1.toFun ⟨ξ, hξ⟩ = .blank := by
          by_contra hne
          exact hmem (w₂.2 ▸ w₂.1.mem_supp_iff.mpr ⟨hξ, hne⟩)
        rw [hb1, hb2]
    · funext ⟨ξ, hξ⟩
      dsimp only [toBool, ofBool]
      simp only [hξ, ↓reduceDIte]
      cases f ⟨ξ, hξ⟩ <;> rfl
  have hfin := triWords_finite.{u} n
  let _ : Fintype (triWords.{u} n) := Fintype.ofFinset hfin.toFinset fun _ => hfin.mem_toFinset
  have hncard : (triWords.{u} n).ncard = Fintype.card (triWords.{u} n) := by
    rw [Set.ncard_eq_toFinset_card _ hfin]
    exact (Fintype.card_ofFinset hfin.toFinset fun _ => hfin.mem_toFinset).symm
  rw [hncard, Fintype.card_of_bijective hbij, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe, card_triDom]

/-! ### Operations `f_a`, `f_b` and Explicit 14-State `(ω^2)`-Automata (`main.tex:1279-1297`) -/

/-- The binary operations `f_a` (`tag = true`) and `f_b` (`tag = false`) on `(ω^2)`-words
(`main.tex:1280-1289`). -/
noncomputable def triFn (tag : Bool)
    (w v : FinOrdinalWord (Ordinal.omega0.{u} ^ (2 : Ordinal.{u})) TriAlpha) :
    FinOrdinalWord (Ordinal.omega0.{u} ^ (2 : Ordinal.{u})) TriAlpha where
  toFun := fun ξ =>
    let p := Classical.choose (exists_omegaSq_decomp ξ.2)
    if p.1 = 0 ∧ p.2 = 0 then if tag then .a else .b
    else if p.2 = 0 then
      v.toFun ⟨Ordinal.omega0.{u} * ((p.1 - 1 : ℕ) : Ordinal.{u}),
        by simpa using omega_mul_add_lt_omegaSq (p.1 - 1) 0⟩
    else
      w.toFun ⟨Ordinal.omega0.{u} * (p.1 : Ordinal.{u}) + ((p.2 - 1 : ℕ) : Ordinal.{u}),
        omega_mul_add_lt_omegaSq p.1 (p.2 - 1)⟩
  finite_support := by
    classical
    let fW : Ordinal.{u} → Iio (Ordinal.omega0.{u} ^ (2 : Ordinal.{u})) := fun ξ =>
      if h : ξ + 1 < Ordinal.omega0.{u} ^ (2 : Ordinal.{u}) then ⟨ξ + 1, h⟩
      else ⟨0, Ordinal.opow_pos _ Ordinal.omega0_pos⟩
    let fV : Ordinal.{u} → Iio (Ordinal.omega0.{u} ^ (2 : Ordinal.{u})) := fun ξ =>
      if h : ξ + Ordinal.omega0.{u} < Ordinal.omega0.{u} ^ (2 : Ordinal.{u}) then
        ⟨ξ + Ordinal.omega0.{u}, h⟩
      else ⟨0, Ordinal.opow_pos _ Ordinal.omega0_pos⟩
    let zeroPt : Iio (Ordinal.omega0.{u} ^ (2 : Ordinal.{u})) :=
      ⟨0, Ordinal.opow_pos _ Ordinal.omega0_pos⟩
    have hfinW : (fW '' (w.supp : Set Ordinal.{u})).Finite := w.supp.finite_toSet.image fW
    have hfinV : (fV '' (v.supp : Set Ordinal.{u})).Finite := v.supp.finite_toSet.image fV
    refine ((Set.finite_singleton zeroPt).union (hfinW.union hfinV)).subset ?_
    intro ξ hξ
    simp only [mem_ofPred_eq] at hξ
    set p := Classical.choose (exists_omegaSq_decomp ξ.2)
    have hp : ξ.1 = Ordinal.omega0.{u} * (p.1 : Ordinal.{u}) + (p.2 : Ordinal.{u}) :=
      Classical.choose_spec (exists_omegaSq_decomp ξ.2)
    by_cases h00 : p.1 = 0 ∧ p.2 = 0
    · left; rw [Set.mem_singleton_iff]; ext
      simp [zeroPt, hp, h00.1, h00.2]
    · right
      by_cases hp2 : p.2 = 0
      · right
        have hp1 : 1 ≤ p.1 := by omega
        have hne : v.toFun ⟨Ordinal.omega0.{u} * ((p.1 - 1 : ℕ) : Ordinal.{u}),
            by simpa using omega_mul_add_lt_omegaSq (p.1 - 1) 0⟩ ≠ default := by
          rwa [ite_eq_right h00, ite_eq_left hp2] at hξ
        refine ⟨Ordinal.omega0.{u} * ((p.1 - 1 : ℕ) : Ordinal.{u}),
          v.mem_supp_iff.mpr ⟨by simpa using omega_mul_add_lt_omegaSq (p.1 - 1) 0, hne⟩, ?_⟩
        have heq : Ordinal.omega0.{u} * ((p.1 - 1 : ℕ) : Ordinal.{u}) + Ordinal.omega0.{u} =
            ξ.1 := by
          have h1 : ((p.1 - 1 : ℕ) : Ordinal.{u}) + 1 = (p.1 : Ordinal.{u}) := by
            exact_mod_cast Nat.sub_add_cancel hp1
          rw [hp, hp2, Nat.cast_zero, add_zero, ← mul_add_one, h1]
        have hlt : Ordinal.omega0.{u} * ((p.1 - 1 : ℕ) : Ordinal.{u}) + Ordinal.omega0.{u} <
            Ordinal.omega0.{u} ^ (2 : Ordinal.{u}) := heq ▸ ξ.2
        dsimp only [fV]; simp only [hlt, ↓reduceDIte]
        exact Subtype.ext heq
      · left
        have hp2_ge : 1 ≤ p.2 := by omega
        have hne : w.toFun ⟨Ordinal.omega0.{u} * (p.1 : Ordinal.{u}) +
            ((p.2 - 1 : ℕ) : Ordinal.{u}), omega_mul_add_lt_omegaSq p.1 (p.2 - 1)⟩ ≠ default := by
          rwa [ite_eq_right h00, ite_eq_right hp2] at hξ
        refine ⟨Ordinal.omega0.{u} * (p.1 : Ordinal.{u}) + ((p.2 - 1 : ℕ) : Ordinal.{u}),
          w.mem_supp_iff.mpr ⟨omega_mul_add_lt_omegaSq p.1 (p.2 - 1), hne⟩, ?_⟩
        have heq : Ordinal.omega0.{u} * (p.1 : Ordinal.{u}) + ((p.2 - 1 : ℕ) : Ordinal.{u}) + 1 =
            ξ.1 := by
          have h1 : ((p.2 - 1 : ℕ) : Ordinal.{u}) + 1 = (p.2 : Ordinal.{u}) := by
            exact_mod_cast Nat.sub_add_cancel hp2_ge
          rw [hp, add_assoc, h1]
        have hlt : Ordinal.omega0.{u} * (p.1 : Ordinal.{u}) + ((p.2 - 1 : ℕ) : Ordinal.{u}) + 1 <
            Ordinal.omega0.{u} ^ (2 : Ordinal.{u}) := heq ▸ ξ.2
        dsimp only [fW]; simp only [hlt, ↓reduceDIte]
        exact Subtype.ext heq

theorem triFn_apply_zero (tag : Bool)
    (w v : FinOrdinalWord (Ordinal.omega0.{u} ^ (2 : Ordinal.{u})) TriAlpha) :
    (triFn tag w v).toFun ⟨0, mem_Iio.mpr (Ordinal.opow_pos _ Ordinal.omega0_pos)⟩ =
      if tag then .a else .b := by
  dsimp only [triFn]
  have hlt : (0 : Ordinal.{u}) < Ordinal.omega0.{u} ^ (2 : Ordinal.{u}) :=
    Ordinal.opow_pos (2 : Ordinal.{u}) Ordinal.omega0_pos
  have hp := Classical.choose_spec (exists_omegaSq_decomp hlt)
  have h0 : (0 : Ordinal.{u}) = Ordinal.omega0.{u} * (0 : ℕ) + (0 : ℕ) := by simp
  have ⟨h1, h2⟩ := omega_mul_add_inj (h0.symm.trans hp)
  simp [← h1, ← h2]

theorem triFn_apply_succ (tag : Bool)
    (w v : FinOrdinalWord (Ordinal.omega0.{u} ^ (2 : Ordinal.{u})) TriAlpha) (n₁ n₂ : ℕ) :
    (triFn tag w v).toFun ⟨Ordinal.omega0.{u} * (n₁ : Ordinal.{u}) + ((n₂ + 1 : ℕ) : Ordinal.{u}),
      mem_Iio.mpr (omega_mul_add_lt_omegaSq n₁ (n₂ + 1))⟩ =
      w.toFun ⟨Ordinal.omega0.{u} * (n₁ : Ordinal.{u}) + (n₂ : Ordinal.{u}),
        mem_Iio.mpr (omega_mul_add_lt_omegaSq n₁ n₂)⟩ := by
  dsimp only [triFn]
  set p := Classical.choose (exists_omegaSq_decomp (omega_mul_add_lt_omegaSq n₁ (n₂ + 1)))
  have hp : Ordinal.omega0.{u} * (n₁ : Ordinal.{u}) + ((n₂ + 1 : ℕ) : Ordinal.{u}) =
      Ordinal.omega0.{u} * (p.1 : Ordinal.{u}) + (p.2 : Ordinal.{u}) :=
    Classical.choose_spec (exists_omegaSq_decomp (omega_mul_add_lt_omegaSq n₁ (n₂ + 1)))
  have ⟨h1, h2⟩ := omega_mul_add_inj hp
  have hp2 : p.2 ≠ 0 := by omega
  have hnot00 : ¬ (p.1 = 0 ∧ p.2 = 0) := fun h => hp2 h.2
  rw [ite_eq_right hnot00, ite_eq_right hp2]
  congr 1; ext; dsimp only; rw [← h1, ← h2, Nat.add_sub_cancel]

theorem triFn_apply_omega_succ (tag : Bool)
    (w v : FinOrdinalWord (Ordinal.omega0.{u} ^ (2 : Ordinal.{u})) TriAlpha) (n₁ : ℕ) :
    (triFn tag w v).toFun ⟨Ordinal.omega0.{u} * ((n₁ + 1 : ℕ) : Ordinal.{u}),
      by simpa using omega_mul_add_lt_omegaSq (n₁ + 1) 0⟩ =
      v.toFun ⟨Ordinal.omega0.{u} * (n₁ : Ordinal.{u}),
        by simpa using omega_mul_add_lt_omegaSq n₁ 0⟩ := by
  dsimp only [triFn]
  have hlt : Ordinal.omega0.{u} * ((n₁ + 1 : ℕ) : Ordinal.{u}) <
      Ordinal.omega0.{u} ^ (2 : Ordinal.{u}) := by
    simpa using omega_mul_add_lt_omegaSq (n₁ + 1) 0
  set p := Classical.choose (exists_omegaSq_decomp hlt)
  have hp : Ordinal.omega0.{u} * ((n₁ + 1 : ℕ) : Ordinal.{u}) =
      Ordinal.omega0.{u} * (p.1 : Ordinal.{u}) + (p.2 : Ordinal.{u}) :=
    Classical.choose_spec (exists_omegaSq_decomp hlt)
  have hp' : Ordinal.omega0.{u} * ((n₁ + 1 : ℕ) : Ordinal.{u}) + ((0 : ℕ) : Ordinal.{u}) =
      Ordinal.omega0.{u} * (p.1 : Ordinal.{u}) + (p.2 : Ordinal.{u}) := by simpa using hp
  have ⟨h1, h2⟩ := omega_mul_add_inj hp'
  have hp1 : p.1 ≠ 0 := by omega
  have hp2 : p.2 = 0 := h2.symm
  have hnot00 : ¬ (p.1 = 0 ∧ p.2 = 0) := fun h => hp1 h.1
  rw [ite_eq_right hnot00, ite_eq_left hp2]
  congr 1; ext; dsimp only; rw [← h1, Nat.add_sub_cancel]

/-- `T_{n + 1} = f_a(T_n × T_n) ∪ f_b(T_n × T_n)` (`main.tex:1297`). -/
theorem triWords_succ (n : ℕ) :
    triWords.{u} (n + 1) =
      (fun p : FinOrdinalWord _ TriAlpha × FinOrdinalWord _ TriAlpha => triFn true p.1 p.2) ''
        (triWords.{u} n ×ˢ triWords.{u} n) ∪
      (fun p : FinOrdinalWord _ TriAlpha × FinOrdinalWord _ TriAlpha => triFn false p.1 p.2) ''
        (triWords.{u} n ×ˢ triWords.{u} n) := by
  ext z
  rw [Set.mem_union, mem_triWords_iff]
  constructor
  · intro hz
    have h0_mem : (0 : Ordinal.{u}) ∈ z.supp := by
      rw [hz, mem_triDom_iff]; exact ⟨0, 0, Nat.zero_le _, by simp⟩
    have h0_ne : z.toFun ⟨0, mem_Iio.mpr (Ordinal.opow_pos _ Ordinal.omega0_pos)⟩ ≠ .blank :=
      (z.mem_supp_iff.mp h0_mem).2
    let tag : Bool := decide (z.toFun ⟨0, mem_Iio.mpr (Ordinal.opow_pos _ Ordinal.omega0_pos)⟩ = .a)
    have htag_eq : z.toFun ⟨0, mem_Iio.mpr (Ordinal.opow_pos _ Ordinal.omega0_pos)⟩ =
        if tag then .a else .b := by
      have h : ∀ x : TriAlpha, x ≠ .blank → x = if decide (x = .a) then .a else .b := by
        rintro (_ | _ | _) hx <;> simp at hx ⊢
      exact h _ h0_ne
    -- Build `w ∈ triWords n` with `w(ω·n₁ + n₂) = z(ω·n₁ + n₂ + 1)`.
    let w : FinOrdinalWord (Ordinal.omega0.{u} ^ (2 : Ordinal.{u})) TriAlpha :=
      { toFun := fun ξ =>
          let p := Classical.choose (exists_omegaSq_decomp ξ.2)
          z.toFun ⟨Ordinal.omega0.{u} * (p.1 : Ordinal.{u}) + ((p.2 + 1 : ℕ) : Ordinal.{u}),
            mem_Iio.mpr (omega_mul_add_lt_omegaSq p.1 (p.2 + 1))⟩
        finite_support := by
          refine ((triDom.{u} n).preimage Subtype.val
            Subtype.val_injective.injOn).finite_toSet.subset ?_
          intro ξ hξ
          simp only [mem_ofPred_eq, Finset.mem_coe, Finset.mem_preimage] at hξ ⊢
          set p := Classical.choose (exists_omegaSq_decomp ξ.2)
          have hp : ξ.1 = Ordinal.omega0.{u} * (p.1 : Ordinal.{u}) + (p.2 : Ordinal.{u}) :=
            Classical.choose_spec (exists_omegaSq_decomp ξ.2)
          have hmem : Ordinal.omega0.{u} * (p.1 : Ordinal.{u}) + ((p.2 + 1 : ℕ) : Ordinal.{u}) ∈
              z.supp := z.mem_supp_iff.mpr ⟨omega_mul_add_lt_omegaSq p.1 (p.2 + 1), hξ⟩
          rw [hz, mem_triDom_iff] at hmem
          obtain ⟨m₁, m₂, hmle, hmeq⟩ := hmem
          have ⟨e1, e2⟩ := omega_mul_add_inj hmeq
          rw [mem_triDom_iff]; exact ⟨p.1, p.2, by omega, hp⟩ }
    have hw_mem : w ∈ triWords.{u} n := by
      rw [mem_triWords_iff]; ext ξ; rw [FinOrdinalWord.mem_supp_iff, mem_triDom_iff]
      constructor
      · rintro ⟨hξ, hne⟩
        set p := Classical.choose (exists_omegaSq_decomp hξ)
        have hp : ξ = Ordinal.omega0.{u} * (p.1 : Ordinal.{u}) + (p.2 : Ordinal.{u}) :=
          Classical.choose_spec (exists_omegaSq_decomp hξ)
        have hmem : Ordinal.omega0.{u} * (p.1 : Ordinal.{u}) + ((p.2 + 1 : ℕ) : Ordinal.{u}) ∈
            z.supp := z.mem_supp_iff.mpr ⟨omega_mul_add_lt_omegaSq p.1 (p.2 + 1), hne⟩
        rw [hz, mem_triDom_iff] at hmem
        obtain ⟨m₁, m₂, hmle, hmeq⟩ := hmem
        have ⟨e1, e2⟩ := omega_mul_add_inj hmeq
        exact ⟨p.1, p.2, by omega, hp⟩
      · rintro ⟨n₁, n₂, hle, rfl⟩
        refine ⟨omega_mul_add_lt_omegaSq n₁ n₂, ?_⟩
        dsimp only [w]
        set p := Classical.choose (exists_omegaSq_decomp (omega_mul_add_lt_omegaSq n₁ n₂))
        have hp : Ordinal.omega0.{u} * (n₁ : Ordinal.{u}) + (n₂ : Ordinal.{u}) =
            Ordinal.omega0.{u} * (p.1 : Ordinal.{u}) + (p.2 : Ordinal.{u}) :=
          Classical.choose_spec (exists_omegaSq_decomp (omega_mul_add_lt_omegaSq n₁ n₂))
        have ⟨e1, e2⟩ := omega_mul_add_inj hp
        have hmem : Ordinal.omega0.{u} * (p.1 : Ordinal.{u}) + ((p.2 + 1 : ℕ) : Ordinal.{u}) ∈
            z.supp := by
          rw [hz, mem_triDom_iff]; exact ⟨p.1, p.2 + 1, by omega, rfl⟩
        exact (z.mem_supp_iff.mp hmem).2
    -- Build `v ∈ triWords n` with `v(ω·n₁) = z(ω·(n₁ + 1))` and `v(ω·n₁ + n₂ + 1) = a` on `D_n`.
    let v : FinOrdinalWord (Ordinal.omega0.{u} ^ (2 : Ordinal.{u})) TriAlpha :=
      { toFun := fun ξ =>
          let p := Classical.choose (exists_omegaSq_decomp ξ.2)
          if p.2 = 0 then
            z.toFun ⟨Ordinal.omega0.{u} * ((p.1 + 1 : ℕ) : Ordinal.{u}),
              by simpa using omega_mul_add_lt_omegaSq (p.1 + 1) 0⟩
          else if p.1 + p.2 ≤ n then .a else .blank
        finite_support := by
          refine ((triDom.{u} n).preimage Subtype.val
            Subtype.val_injective.injOn).finite_toSet.subset ?_
          intro ξ hξ
          simp only [mem_ofPred_eq, Finset.mem_coe, Finset.mem_preimage] at hξ ⊢
          set p := Classical.choose (exists_omegaSq_decomp ξ.2)
          have hp : ξ.1 = Ordinal.omega0.{u} * (p.1 : Ordinal.{u}) + (p.2 : Ordinal.{u}) :=
            Classical.choose_spec (exists_omegaSq_decomp ξ.2)
          by_cases hp2 : p.2 = 0
          · have hne : z.toFun ⟨Ordinal.omega0.{u} * ((p.1 + 1 : ℕ) : Ordinal.{u}),
                by simpa using omega_mul_add_lt_omegaSq (p.1 + 1) 0⟩ ≠ default := by
              simpa only [p, hp2, ↓reduceIte] using hξ
            have hmem : Ordinal.omega0.{u} * ((p.1 + 1 : ℕ) : Ordinal.{u}) ∈ z.supp :=
              z.mem_supp_iff.mpr ⟨by simpa using omega_mul_add_lt_omegaSq (p.1 + 1) 0, hne⟩
            rw [hz, mem_triDom_iff] at hmem
            obtain ⟨m₁, m₂, hmle, hmeq⟩ := hmem
            have hmeq' :
                Ordinal.omega0.{u} * ((p.1 + 1 : ℕ) : Ordinal.{u}) + ((0 : ℕ) : Ordinal.{u}) =
                Ordinal.omega0.{u} * (m₁ : Ordinal.{u}) + (m₂ : Ordinal.{u}) := by
              simpa using hmeq
            have ⟨e1, e2⟩ := omega_mul_add_inj hmeq'
            rw [mem_triDom_iff]; exact ⟨p.1, p.2, by omega, hp⟩
          · have hle : p.1 + p.2 ≤ n := by
              by_contra hnot; exact hξ (by simp [p, hp2, hnot]; rfl)
            rw [mem_triDom_iff]; exact ⟨p.1, p.2, hle, hp⟩ }
    have hv_mem : v ∈ triWords.{u} n := by
      rw [mem_triWords_iff]; ext ξ; rw [FinOrdinalWord.mem_supp_iff, mem_triDom_iff]
      constructor
      · rintro ⟨hξ, hne⟩
        set p := Classical.choose (exists_omegaSq_decomp hξ)
        have hp : ξ = Ordinal.omega0.{u} * (p.1 : Ordinal.{u}) + (p.2 : Ordinal.{u}) :=
          Classical.choose_spec (exists_omegaSq_decomp hξ)
        by_cases hp2 : p.2 = 0
        · have hne' : z.toFun ⟨Ordinal.omega0.{u} * ((p.1 + 1 : ℕ) : Ordinal.{u}),
              by simpa using omega_mul_add_lt_omegaSq (p.1 + 1) 0⟩ ≠ default := by
            simpa only [v, p, hp2, ↓reduceIte] using hne
          have hmem : Ordinal.omega0.{u} * ((p.1 + 1 : ℕ) : Ordinal.{u}) ∈ z.supp :=
            z.mem_supp_iff.mpr ⟨by simpa using omega_mul_add_lt_omegaSq (p.1 + 1) 0, hne'⟩
          rw [hz, mem_triDom_iff] at hmem
          obtain ⟨m₁, m₂, hmle, hmeq⟩ := hmem
          have hmeq' :
              Ordinal.omega0.{u} * ((p.1 + 1 : ℕ) : Ordinal.{u}) + ((0 : ℕ) : Ordinal.{u}) =
              Ordinal.omega0.{u} * (m₁ : Ordinal.{u}) + (m₂ : Ordinal.{u}) := by
            simpa using hmeq
          have ⟨e1, e2⟩ := omega_mul_add_inj hmeq'
          exact ⟨p.1, p.2, by omega, hp⟩
        · have hle : p.1 + p.2 ≤ n := by
            by_contra hnot; exact hne (by simp [v, p, hp2, hnot]; rfl)
          exact ⟨p.1, p.2, hle, hp⟩
      · rintro ⟨n₁, n₂, hle, rfl⟩
        refine ⟨omega_mul_add_lt_omegaSq n₁ n₂, ?_⟩
        dsimp only [v]
        set p := Classical.choose (exists_omegaSq_decomp (omega_mul_add_lt_omegaSq n₁ n₂))
        have hp : Ordinal.omega0.{u} * (n₁ : Ordinal.{u}) + (n₂ : Ordinal.{u}) =
            Ordinal.omega0.{u} * (p.1 : Ordinal.{u}) + (p.2 : Ordinal.{u}) :=
          Classical.choose_spec (exists_omegaSq_decomp (omega_mul_add_lt_omegaSq n₁ n₂))
        have ⟨e1, e2⟩ := omega_mul_add_inj hp
        by_cases hp2 : p.2 = 0
        · simp only [hp2, ↓reduceIte]
          have hmem : Ordinal.omega0.{u} * ((p.1 + 1 : ℕ) : Ordinal.{u}) ∈ z.supp := by
            rw [hz, mem_triDom_iff]; exact ⟨p.1 + 1, 0, by omega, by simp⟩
          exact (z.mem_supp_iff.mp hmem).2
        · have hle' : p.1 + p.2 ≤ n := by omega
          simp only [hp2, hle', ↓reduceIte]; decide
    have hzeq : triFn tag w v = z := by
      ext ⟨ξ, hξ⟩
      obtain ⟨⟨n₁, n₂⟩, hξeq⟩ := exists_omegaSq_decomp hξ
      dsimp only at hξeq
      cases n₂ with
      | zero =>
        cases n₁ with
        | zero =>
          have h0 : ξ = 0 := by simpa using hξeq
          have hsub : (⟨ξ, hξ⟩ : Iio _) =
              ⟨0, mem_Iio.mpr (Ordinal.opow_pos _ Ordinal.omega0_pos)⟩ := Subtype.ext h0
          rw [hsub, triFn_apply_zero, htag_eq]
        | succ m₁ =>
          have hsub : (⟨ξ, hξ⟩ : Iio _) =
              ⟨Ordinal.omega0.{u} * ((m₁ + 1 : ℕ) : Ordinal.{u}),
                by simpa using omega_mul_add_lt_omegaSq (m₁ + 1) 0⟩ :=
            Subtype.ext (by simpa using hξeq)
          rw [hsub, triFn_apply_omega_succ]
          dsimp only [v]
          have hltm : Ordinal.omega0.{u} * (m₁ : Ordinal.{u}) <
              Ordinal.omega0.{u} ^ (2 : Ordinal.{u}) := by
            simpa using omega_mul_add_lt_omegaSq m₁ 0
          set p := Classical.choose (exists_omegaSq_decomp hltm)
          have hp : Ordinal.omega0.{u} * (m₁ : Ordinal.{u}) =
              Ordinal.omega0.{u} * (p.1 : Ordinal.{u}) + (p.2 : Ordinal.{u}) :=
            Classical.choose_spec (exists_omegaSq_decomp hltm)
          have hp' : Ordinal.omega0.{u} * (m₁ : Ordinal.{u}) + ((0 : ℕ) : Ordinal.{u}) =
              Ordinal.omega0.{u} * (p.1 : Ordinal.{u}) + (p.2 : Ordinal.{u}) := by simpa using hp
          have ⟨e1, e2⟩ := omega_mul_add_inj hp'
          have hp2 : p.2 = 0 := e2.symm
          simp only [hp2, ↓reduceIte]
          congr 1; ext; dsimp only; rw [← e1]
      | succ m₂ =>
        have hsub : (⟨ξ, hξ⟩ : Iio _) =
            ⟨Ordinal.omega0.{u} * (n₁ : Ordinal.{u}) + ((m₂ + 1 : ℕ) : Ordinal.{u}),
              mem_Iio.mpr (omega_mul_add_lt_omegaSq n₁ (m₂ + 1))⟩ := Subtype.ext hξeq
        rw [hsub, triFn_apply_succ]
        dsimp only [w]
        set p := Classical.choose (exists_omegaSq_decomp (omega_mul_add_lt_omegaSq n₁ m₂))
        have hp : Ordinal.omega0.{u} * (n₁ : Ordinal.{u}) + (m₂ : Ordinal.{u}) =
            Ordinal.omega0.{u} * (p.1 : Ordinal.{u}) + (p.2 : Ordinal.{u}) :=
          Classical.choose_spec (exists_omegaSq_decomp (omega_mul_add_lt_omegaSq n₁ m₂))
        have ⟨e1, e2⟩ := omega_mul_add_inj hp
        congr 1; ext; dsimp only; rw [← e1, ← e2]
    cases htag : tag
    · right; exact ⟨(w, v), ⟨hw_mem, hv_mem⟩, htag ▸ hzeq⟩
    · left; exact ⟨(w, v), ⟨hw_mem, hv_mem⟩, htag ▸ hzeq⟩
  · -- Backward direction: `triFn tag w v ∈ triWords (n + 1)` for `w, v ∈ triWords n`.
    have hmem_fn : ∀ (tag : Bool) (w v : FinOrdinalWord _ TriAlpha),
        w ∈ triWords.{u} n → v ∈ triWords.{u} n → (triFn tag w v).supp = triDom.{u} (n + 1) := by
      intro tag w v hw hv
      ext ξ
      rw [FinOrdinalWord.mem_supp_iff, mem_triDom_iff]
      constructor
      · rintro ⟨hξ, hne⟩
        obtain ⟨⟨n₁, n₂⟩, rfl⟩ := exists_omegaSq_decomp hξ
        dsimp only at hne ⊢
        cases n₂ with
        | zero =>
          cases n₁ with
          | zero => exact ⟨0, 0, Nat.zero_le _, rfl⟩
          | succ m₁ =>
            have h1 : (triFn tag w v).toFun ⟨Ordinal.omega0.{u} * ((m₁ + 1 : ℕ) : Ordinal.{u}) +
                ((0 : ℕ) : Ordinal.{u}), omega_mul_add_lt_omegaSq (m₁ + 1) 0⟩ =
                v.toFun ⟨Ordinal.omega0.{u} * (m₁ : Ordinal.{u}),
                  by simpa using omega_mul_add_lt_omegaSq m₁ 0⟩ := by
              have hsub : (⟨Ordinal.omega0.{u} * ((m₁ + 1 : ℕ) : Ordinal.{u}) +
                  ((0 : ℕ) : Ordinal.{u}), omega_mul_add_lt_omegaSq (m₁ + 1) 0⟩ : Iio _) =
                  ⟨Ordinal.omega0.{u} * ((m₁ + 1 : ℕ) : Ordinal.{u}),
                    by simpa using omega_mul_add_lt_omegaSq (m₁ + 1) 0⟩ := by ext; simp
              rw [hsub, triFn_apply_omega_succ]
            rw [h1] at hne
            have hm : Ordinal.omega0.{u} * (m₁ : Ordinal.{u}) ∈ v.supp :=
              v.mem_supp_iff.mpr ⟨by simpa using omega_mul_add_lt_omegaSq m₁ 0, hne⟩
            rw [mem_triWords_iff.mp hv, mem_triDom_iff] at hm
            obtain ⟨k₁, k₂, hkle, hkeq⟩ := hm
            have hkeq' : Ordinal.omega0.{u} * (m₁ : Ordinal.{u}) + ((0 : ℕ) : Ordinal.{u}) =
                Ordinal.omega0.{u} * (k₁ : Ordinal.{u}) + (k₂ : Ordinal.{u}) := by
              simpa using hkeq
            have ⟨e1, e2⟩ := omega_mul_add_inj hkeq'
            exact ⟨m₁ + 1, 0, by omega, rfl⟩
        | succ m₂ =>
          rw [triFn_apply_succ] at hne
          have hm : Ordinal.omega0.{u} * (n₁ : Ordinal.{u}) + (m₂ : Ordinal.{u}) ∈ w.supp :=
            w.mem_supp_iff.mpr ⟨omega_mul_add_lt_omegaSq n₁ m₂, hne⟩
          rw [mem_triWords_iff.mp hw, mem_triDom_iff] at hm
          obtain ⟨k₁, k₂, hkle, hkeq⟩ := hm
          have ⟨e1, e2⟩ := omega_mul_add_inj hkeq
          exact ⟨n₁, m₂ + 1, by omega, rfl⟩
      · rintro ⟨n₁, n₂, hle, rfl⟩
        refine ⟨omega_mul_add_lt_omegaSq n₁ n₂, ?_⟩
        cases n₂ with
        | zero =>
          cases n₁ with
          | zero =>
            have hsub : (⟨Ordinal.omega0.{u} * ((0 : ℕ) : Ordinal.{u}) + ((0 : ℕ) : Ordinal.{u}),
                omega_mul_add_lt_omegaSq 0 0⟩ : Iio _) =
                ⟨0, mem_Iio.mpr (Ordinal.opow_pos _ Ordinal.omega0_pos)⟩ := by ext; simp
            rw [hsub, triFn_apply_zero]
            cases tag <;> decide
          | succ m₁ =>
            have hsub : (⟨Ordinal.omega0.{u} * ((m₁ + 1 : ℕ) : Ordinal.{u}) +
                ((0 : ℕ) : Ordinal.{u}), omega_mul_add_lt_omegaSq (m₁ + 1) 0⟩ : Iio _) =
                ⟨Ordinal.omega0.{u} * ((m₁ + 1 : ℕ) : Ordinal.{u}),
                  by simpa using omega_mul_add_lt_omegaSq (m₁ + 1) 0⟩ := by ext; simp
            rw [hsub, triFn_apply_omega_succ]
            have hm : Ordinal.omega0.{u} * (m₁ : Ordinal.{u}) ∈ v.supp := by
              rw [mem_triWords_iff.mp hv, mem_triDom_iff]; exact ⟨m₁, 0, by omega, by simp⟩
            exact (v.mem_supp_iff.mp hm).2
        | succ m₂ =>
          rw [triFn_apply_succ]
          have hm : Ordinal.omega0.{u} * (n₁ : Ordinal.{u}) + (m₂ : Ordinal.{u}) ∈ w.supp := by
            rw [mem_triWords_iff.mp hw, mem_triDom_iff]; exact ⟨n₁, m₂, by omega, rfl⟩
          exact (w.mem_supp_iff.mp hm).2
    rintro (⟨⟨w, v⟩, ⟨hw, hv⟩, rfl⟩ | ⟨⟨w, v⟩, ⟨hw, hv⟩, rfl⟩)
    · exact hmem_fn true w v hw hv
    · exact hmem_fn false w v hw hv

/-! ### 14-State `(ω^2)`-Automaton Recognizing the Graph of `f_a` / `f_b` -/

/-- Finite state space (14 states) for the `(ω^2)`-automaton recognizing `z = triFn tag w v`. -/
inductive TriAutState where
  | init : TriAutState
  | step : TriAlpha → TriAlpha → TriAutState
  | atLim : TriAlpha → TriAutState
  | acc : TriAutState
  deriving DecidableEq

instance : Fintype TriAutState where
  elems :=
    let allA : Finset TriAlpha := Finset.univ
    insert .init (insert .acc
      (((allA ×ˢ allA).image fun p => TriAutState.step p.1 p.2) ∪
        (allA.image TriAutState.atLim)))
  complete := fun s => by
    cases s with
    | init => simp
    | acc => simp
    | step pw pv =>
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_product,
        Finset.mem_univ, and_self, true_and]
      right; right; left; exact ⟨(pw, pv), rfl⟩
    | atLim pv =>
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      right; right; right; exact ⟨pv, rfl⟩

/-- Explicit 14-state `(ω^2)`-automaton recognizing `{(z, w, v) | z = triFn tag w v}`. -/
def triFnAut (tag : Bool) : OrdinalAutomaton TriAutState (Fin 3 → TriAlpha) where
  init := {.init}
  accept := {.acc}
  step := fun q a q' =>
    match q with
    | .init => a 0 = (if tag then .a else .b) ∧ q' = .step (a 1) (a 2)
    | .step pw pv => a 0 = pw ∧ q' = .step (a 1) pv
    | .atLim pv => a 0 = pv ∧ q' = .step (a 1) (a 2)
    | .acc => False
  limStep := fun P q' =>
    (P.Nonempty ∧ ∃ pv : TriAlpha, (∀ s ∈ P, ∃ pw, s = .step pw pv) ∧ q' = .atLim pv) ∨
    ((∃ pv : TriAlpha, .atLim pv ∈ P) ∧ q' = .acc)

/-- The canonical deterministic run of `triFnAut` on `(w, v)` across `β ≤ ω^2`. -/
private noncomputable def triTargetRun
    (w v : FinOrdinalWord (Ordinal.omega0.{u} ^ (2 : Ordinal.{u})) TriAlpha)
    (β : Ordinal.{u}) : TriAutState :=
  if h : β < Ordinal.omega0.{u} ^ (2 : Ordinal.{u}) then
    let p := Classical.choose (exists_omegaSq_decomp h)
    if p.1 = 0 ∧ p.2 = 0 then .init
    else if p.2 = 0 then
      .atLim (v.toFun ⟨Ordinal.omega0.{u} * ((p.1 - 1 : ℕ) : Ordinal.{u}),
        by simpa using omega_mul_add_lt_omegaSq (p.1 - 1) 0⟩)
    else
      .step
        (w.toFun ⟨Ordinal.omega0.{u} * (p.1 : Ordinal.{u}) + ((p.2 - 1 : ℕ) : Ordinal.{u}),
          omega_mul_add_lt_omegaSq p.1 (p.2 - 1)⟩)
        (v.toFun ⟨Ordinal.omega0.{u} * (p.1 : Ordinal.{u}),
          by simpa using omega_mul_add_lt_omegaSq p.1 0⟩)
  else .acc

private theorem triTargetRun_zero
    (w v : FinOrdinalWord (Ordinal.omega0.{u} ^ (2 : Ordinal.{u})) TriAlpha) :
    triTargetRun w v 0 = .init := by
  dsimp only [triTargetRun]
  have hlt : (0 : Ordinal.{u}) < Ordinal.omega0.{u} ^ (2 : Ordinal.{u}) :=
    Ordinal.opow_pos _ Ordinal.omega0_pos
  simp only [hlt, ↓reduceDIte]
  have hp := Classical.choose_spec (exists_omegaSq_decomp hlt)
  have h0 : (0 : Ordinal.{u}) = Ordinal.omega0.{u} * (0 : ℕ) + (0 : ℕ) := by simp
  have ⟨e1, e2⟩ := omega_mul_add_inj (h0.symm.trans hp)
  simp [← e1, ← e2]

private theorem triTargetRun_succ
    (w v : FinOrdinalWord (Ordinal.omega0.{u} ^ (2 : Ordinal.{u})) TriAlpha) (n₁ n₂ : ℕ) :
    triTargetRun w v (Ordinal.omega0.{u} * (n₁ : Ordinal.{u}) + ((n₂ + 1 : ℕ) : Ordinal.{u})) =
      .step
        (w.toFun ⟨Ordinal.omega0.{u} * (n₁ : Ordinal.{u}) + (n₂ : Ordinal.{u}),
          mem_Iio.mpr (omega_mul_add_lt_omegaSq n₁ n₂)⟩)
        (v.toFun ⟨Ordinal.omega0.{u} * (n₁ : Ordinal.{u}),
          by simpa using omega_mul_add_lt_omegaSq n₁ 0⟩) := by
  dsimp only [triTargetRun]
  have hlt := omega_mul_add_lt_omegaSq.{u} n₁ (n₂ + 1)
  simp only [hlt, ↓reduceDIte]
  set p := Classical.choose (exists_omegaSq_decomp hlt)
  have hp : Ordinal.omega0.{u} * (n₁ : Ordinal.{u}) + ((n₂ + 1 : ℕ) : Ordinal.{u}) =
      Ordinal.omega0.{u} * (p.1 : Ordinal.{u}) + (p.2 : Ordinal.{u}) :=
    Classical.choose_spec (exists_omegaSq_decomp hlt)
  have ⟨e1, e2⟩ := omega_mul_add_inj hp
  have hp2 : p.2 ≠ 0 := by omega
  have hnot00 : ¬ (p.1 = 0 ∧ p.2 = 0) := fun h => hp2 h.2
  rw [ite_eq_right hnot00, ite_eq_right hp2]
  congr 1
  · congr 1; ext; dsimp only; rw [← e1, ← e2, Nat.add_sub_cancel]
  · congr 1; ext; dsimp only; rw [← e1]

private theorem triTargetRun_omega_succ
    (w v : FinOrdinalWord (Ordinal.omega0.{u} ^ (2 : Ordinal.{u})) TriAlpha) (n₁ : ℕ) :
    triTargetRun w v (Ordinal.omega0.{u} * ((n₁ + 1 : ℕ) : Ordinal.{u})) =
      .atLim (v.toFun ⟨Ordinal.omega0.{u} * (n₁ : Ordinal.{u}),
        by simpa using omega_mul_add_lt_omegaSq n₁ 0⟩) := by
  dsimp only [triTargetRun]
  have hlt : Ordinal.omega0.{u} * ((n₁ + 1 : ℕ) : Ordinal.{u}) <
      Ordinal.omega0.{u} ^ (2 : Ordinal.{u}) := by
    simpa using omega_mul_add_lt_omegaSq (n₁ + 1) 0
  simp only [hlt, ↓reduceDIte]
  set p := Classical.choose (exists_omegaSq_decomp hlt)
  have hp : Ordinal.omega0.{u} * ((n₁ + 1 : ℕ) : Ordinal.{u}) =
      Ordinal.omega0.{u} * (p.1 : Ordinal.{u}) + (p.2 : Ordinal.{u}) :=
    Classical.choose_spec (exists_omegaSq_decomp hlt)
  have hp' : Ordinal.omega0.{u} * ((n₁ + 1 : ℕ) : Ordinal.{u}) + ((0 : ℕ) : Ordinal.{u}) =
      Ordinal.omega0.{u} * (p.1 : Ordinal.{u}) + (p.2 : Ordinal.{u}) := by simpa using hp
  have ⟨e1, e2⟩ := omega_mul_add_inj hp'
  have hp1 : p.1 ≠ 0 := by omega
  have hp2 : p.2 = 0 := e2.symm
  have hnot00 : ¬ (p.1 = 0 ∧ p.2 = 0) := fun h => hp1 h.1
  rw [ite_eq_right hnot00, ite_eq_left hp2]
  congr 2; ext; dsimp only; rw [← e1, Nat.add_sub_cancel]

private theorem triTargetRun_omegaSq
    (w v : FinOrdinalWord (Ordinal.omega0.{u} ^ (2 : Ordinal.{u})) TriAlpha) :
    triTargetRun w v (Ordinal.omega0.{u} ^ (2 : Ordinal.{u})) = .acc := by
  simp [triTargetRun]

private theorem triTargetRun_limSet_omega_succ
    (w v : FinOrdinalWord (Ordinal.omega0.{u} ^ (2 : Ordinal.{u})) TriAlpha) (n₁ : ℕ) :
    let β := Ordinal.omega0.{u} * ((n₁ + 1 : ℕ) : Ordinal.{u})
    let P := limSet (fun t : Iic (Ordinal.omega0.{u} ^ (2 : Ordinal.{u})) => triTargetRun w v t.1) β
    P.Nonempty ∧
    ∀ s ∈ P, ∃ pw, s = .step pw (v.toFun ⟨Ordinal.omega0.{u} * (n₁ : Ordinal.{u}),
      by simpa using omega_mul_add_lt_omegaSq n₁ 0⟩) := by
  set β := Ordinal.omega0.{u} * ((n₁ + 1 : ℕ) : Ordinal.{u})
  set r : Iic (Ordinal.omega0.{u} ^ (2 : Ordinal.{u})) → TriAutState :=
    fun t => triTargetRun w v t.1
  have hβ_lt : β < Ordinal.omega0.{u} ^ (2 : Ordinal.{u}) := by
    simpa [β] using omega_mul_add_lt_omegaSq (n₁ + 1) 0
  have hβ_lim : Order.IsSuccLimit β :=
    Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0 (by exact_mod_cast Nat.succ_pos n₁)
  have hPne : (limSet r β).Nonempty := by
    obtain ⟨β₀, hβ₀_lt, htail⟩ := exists_tail_mem_limSet r hβ_lim
    exact ⟨r ⟨β₀, mem_Iic.mpr (hβ₀_lt.le.trans hβ_lt.le)⟩,
      htail β₀ (hβ₀_lt.le.trans hβ_lt.le) le_rfl hβ₀_lt⟩
  refine ⟨hPne, fun s hs => ?_⟩
  have hlow : Ordinal.omega0.{u} * (n₁ : Ordinal.{u}) < β :=
    mul_lt_mul_of_pos_left (by exact_mod_cast Nat.lt_succ_self n₁) Ordinal.omega0_pos
  obtain ⟨ξ, h1, h2, _, rfl⟩ := mem_limSet_iff.mp hs _ hlow
  obtain ⟨⟨m₁, m₂⟩, hξeq⟩ := exists_omegaSq_decomp (h2.trans hβ_lt)
  dsimp only at hξeq
  have hm1 : m₁ = n₁ := by
    have hlt1 : m₁ < n₁ + 1 := by
      by_contra hge
      have : β ≤ ξ := by
        rw [hξeq]
        exact (mul_le_mul_right (by exact_mod_cast (not_lt.mp hge)) _).trans (ord_le_add_right _ _)
      exact not_lt_of_ge this h2
    have hge1 : n₁ ≤ m₁ := by
      by_contra hlt
      have : ξ < Ordinal.omega0.{u} * (n₁ : Ordinal.{u}) := by
        rw [hξeq]
        calc Ordinal.omega0.{u} * (m₁ : Ordinal.{u}) + (m₂ : Ordinal.{u})
            < Ordinal.omega0.{u} * (m₁ : Ordinal.{u}) + Ordinal.omega0.{u} :=
              add_lt_add_right (Ordinal.natCast_lt_omega0 m₂) _
          _ = Ordinal.omega0.{u} * ((m₁ + 1 : ℕ) : Ordinal.{u}) := by
              rw [Nat.cast_add, Nat.cast_one, mul_add_one]
          _ ≤ Ordinal.omega0.{u} * (n₁ : Ordinal.{u}) :=
              mul_le_mul_right (by exact_mod_cast Nat.succ_le_of_lt (not_le.mp hlt)) _
      exact not_lt_of_ge this.le h1
    omega
  subst hm1
  have hm2 : 1 ≤ m₂ := by
    by_contra h0
    have hm2_0 : m₂ = 0 := by omega
    rw [hm2_0, Nat.cast_zero, add_zero] at hξeq
    exact h1.ne hξeq.symm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m₂ ≠ 0)
  have hval : r ⟨ξ, mem_Iic.mpr (h2.trans hβ_lt).le⟩ =
      triTargetRun w v (Ordinal.omega0.{u} * (m₁ : Ordinal.{u}) + ((k + 1 : ℕ) : Ordinal.{u})) := by
    dsimp only [r]; rw [hξeq]
  rw [hval, triTargetRun_succ]
  exact ⟨_, rfl⟩

private theorem triTargetRun_limSet_omegaSq
    (w v : FinOrdinalWord (Ordinal.omega0.{u} ^ (2 : Ordinal.{u})) TriAlpha) :
    TriAutState.atLim .blank ∈
      limSet (fun t : Iic (Ordinal.omega0.{u} ^ (2 : Ordinal.{u})) => triTargetRun w v t.1)
        (Ordinal.omega0.{u} ^ (2 : Ordinal.{u})) := by
  classical
  rw [mem_limSet_iff]
  intro β' hβ'
  obtain ⟨⟨m₁, _⟩, hβ'eq⟩ := exists_omegaSq_decomp hβ'
  dsimp only at hβ'eq
  let S : Finset ℕ := v.supp.image (fun ξ =>
    if h : ξ < Ordinal.omega0.{u} ^ (2 : Ordinal.{u}) then
      (Classical.choose (exists_omegaSq_decomp h)).1
    else 0)
  let N := max m₁ (S.sup id) + 1
  have hξ_lt : Ordinal.omega0.{u} * ((N + 1 : ℕ) : Ordinal.{u}) <
      Ordinal.omega0.{u} ^ (2 : Ordinal.{u}) := by
    simpa using omega_mul_add_lt_omegaSq (N + 1) 0
  have hβ'_lt : β' < Ordinal.omega0.{u} * ((N + 1 : ℕ) : Ordinal.{u}) := by
    rw [hβ'eq]
    calc Ordinal.omega0.{u} * (m₁ : Ordinal.{u}) + (_ : Ordinal.{u})
        < Ordinal.omega0.{u} * (m₁ : Ordinal.{u}) + Ordinal.omega0.{u} :=
          add_lt_add_right (Ordinal.natCast_lt_omega0 _) _
      _ = Ordinal.omega0.{u} * ((m₁ + 1 : ℕ) : Ordinal.{u}) := by
          rw [Nat.cast_add, Nat.cast_one, mul_add_one]
      _ ≤ Ordinal.omega0.{u} * ((N + 1 : ℕ) : Ordinal.{u}) :=
          mul_le_mul_right (by exact_mod_cast (by omega : m₁ + 1 ≤ N + 1)) _
  refine ⟨Ordinal.omega0.{u} * ((N + 1 : ℕ) : Ordinal.{u}), hβ'_lt, hξ_lt, hξ_lt.le, ?_⟩
  dsimp only
  rw [triTargetRun_omega_succ]
  congr 1
  by_contra hne
  have hmem : Ordinal.omega0.{u} * (N : Ordinal.{u}) ∈ v.supp :=
    v.mem_supp_iff.mpr ⟨by simpa using omega_mul_add_lt_omegaSq N 0, hne⟩
  have hN_in_S : N ∈ S := by
    refine Finset.mem_image.mpr ⟨Ordinal.omega0.{u} * (N : Ordinal.{u}), hmem, ?_⟩
    have hlt : Ordinal.omega0.{u} * (N : Ordinal.{u}) < Ordinal.omega0.{u} ^ (2 : Ordinal.{u}) := by
      simpa using omega_mul_add_lt_omegaSq N 0
    simp only [hlt, ↓reduceDIte]
    have hp := Classical.choose_spec (exists_omegaSq_decomp hlt)
    have hp' : Ordinal.omega0.{u} * (N : Ordinal.{u}) + ((0 : ℕ) : Ordinal.{u}) =
        Ordinal.omega0.{u} * ((Classical.choose (exists_omegaSq_decomp hlt)).1 : Ordinal.{u}) +
          ((Classical.choose (exists_omegaSq_decomp hlt)).2 : Ordinal.{u}) := by simpa using hp
    exact (omega_mul_add_inj hp').1.symm
  have hle : N ≤ S.sup id := Finset.le_sup (f := id) hN_in_S
  omega

/-- Exact recognition: `![z, w, v] ∈ (triFnAut tag).rel (ω^2) ↔ z = triFn tag w v`. -/
theorem triFnAut_rel (tag : Bool)
    (z w v : FinOrdinalWord (Ordinal.omega0.{u} ^ (2 : Ordinal.{u})) TriAlpha) :
    ![z, w, v] ∈ (triFnAut tag).rel (Ordinal.omega0.{u} ^ (2 : Ordinal.{u})) ↔
      z = triFn tag w v := by
  have hα_lim : Order.IsSuccLimit (Ordinal.omega0.{u} ^ (2 : Ordinal.{u})) := by
    rw [omegaSq_eq_mul]
    exact Ordinal.isSuccLimit_mul_right Ordinal.omega0_pos Ordinal.isSuccLimit_omega0
  rw [(triFnAut tag).mem_rel_iff, (triFnAut tag).mem_language_iff]
  constructor
  · rintro ⟨q₀, hq₀, qf, hqf, hrun⟩
    obtain ⟨r, hr, h0, hend⟩ := (triFnAut tag).hasRun_iff.mp hrun
    obtain ⟨hs, hl⟩ := (triFnAut tag).isRun_iff.mp hr
    have hq₀' : q₀ = .init := hq₀
    -- By transfinite induction, `r ⟨β, hβ⟩ = triTargetRun w v β` for all `β ≤ ω^2`.
    have hr_eq : ∀ β (hβ : β ≤ Ordinal.omega0.{u} ^ (2 : Ordinal.{u})),
        r ⟨β, mem_Iic.mpr hβ⟩ = triTargetRun w v β := by
      intro β
      induction β using WellFoundedLT.induction with
      | ind β ih =>
        intro hβ
        by_cases hβ0 : β = 0
        · subst hβ0; rw [h0, hq₀', triTargetRun_zero]
        · by_cases hlim : Order.IsSuccLimit β
          · have hls : limSet r β =
                limSet (fun t : Iic (Ordinal.omega0.{u} ^ (2 : Ordinal.{u})) =>
                  triTargetRun w v t.1) β := by
              ext s; rw [mem_limSet_iff, mem_limSet_iff]
              constructor <;> intro h β' hβ' <;> obtain ⟨ξ, h1, h2, hle, hval⟩ := h β' hβ'
              · exact ⟨ξ, h1, h2, hle, (ih ξ h2 hle).symm.trans hval⟩
              · exact ⟨ξ, h1, h2, hle, (ih ξ h2 hle).trans hval⟩
            have hlt_step := hl β hβ hlim
            dsimp only [triFnAut] at hlt_step
            rw [hls] at hlt_step
            rcases eq_or_lt_of_le hβ with rfl | hβ_lt
            · rw [triTargetRun_omegaSq]
              rcases hlt_step with ⟨_, pv, hall, _⟩ | ⟨_, hacc⟩
              · exfalso
                obtain ⟨pw, hcontra⟩ := hall _ (triTargetRun_limSet_omegaSq w v)
                exact TriAutState.noConfusion hcontra
              · exact hacc
            · obtain ⟨⟨n₁, n₂⟩, hβeq⟩ := exists_omegaSq_decomp hβ_lt
              dsimp only at hβeq
              have hn2 : n₂ = 0 := by
                by_contra hne
                obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
                have hsucc : β = Order.succ (Ordinal.omega0.{u} * (n₁ : Ordinal.{u}) +
                    (k : Ordinal.{u})) := by
                  rw [hβeq, Order.succ_eq_add_one, add_assoc, Nat.succ_eq_add_one,
                    Nat.cast_add, Nat.cast_one]
                rw [hsucc] at hlim
                exact Order.not_isSuccLimit_succ _ hlim
              have hn1 : 1 ≤ n₁ := by
                by_contra h0'; have : n₁ = 0 := by omega
                exact hβ0 (by simp [hβeq, this, hn2])
              obtain ⟨m₁, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n₁ ≠ 0)
              have hβeq' : β = Ordinal.omega0.{u} * ((m₁ + 1 : ℕ) : Ordinal.{u}) := by
                simpa [hn2] using hβeq
              subst hβeq'
              obtain ⟨hneP, hallP⟩ := triTargetRun_limSet_omega_succ w v m₁
              rw [triTargetRun_omega_succ]
              rcases hlt_step with ⟨_, pv, hall, heq⟩ | ⟨⟨pv, hmem⟩, _⟩
              · obtain ⟨s, hs⟩ := hneP
                obtain ⟨pw₁, h1⟩ := hallP s hs
                obtain ⟨pw₂, h2⟩ := hall s hs
                have hpv : pv = v.toFun ⟨Ordinal.omega0.{u} * (m₁ : Ordinal.{u}),
                    by simpa using omega_mul_add_lt_omegaSq m₁ 0⟩ := by
                  have := h2.symm.trans h1
                  injection this
                rw [heq, hpv]
              · exfalso
                obtain ⟨pw, hcontra⟩ := hallP _ hmem
                exact TriAutState.noConfusion hcontra
          · have hnot_pre : ¬ Order.IsSuccPrelimit β := fun hpre =>
              hlim ⟨fun hmin => hβ0 (le_antisymm (hmin zero_le) zero_le), hpre⟩
            rw [Order.not_isSuccPrelimit_iff] at hnot_pre
            rcases hnot_pre with ⟨γ, hγ⟩
            have hβeq : β = γ + 1 := by rw [← Order.succ_eq_add_one, hγ.succ_eq]
            have hγ_lt_β : γ < β := by rw [hβeq]; exact Order.lt_succ γ
            have hγ_lt_α : γ < Ordinal.omega0.{u} ^ (2 : Ordinal.{u}) := hγ_lt_β.trans_le hβ
            have hst := hs γ hγ_lt_α
            rw [ih γ hγ_lt_β hγ_lt_α.le] at hst
            have hrβ : r ⟨β, mem_Iic.mpr hβ⟩ =
                r ⟨γ + 1, mem_Iic.mpr (Order.succ_le_of_lt hγ_lt_α)⟩ := by
              congr 1; ext; exact hβeq
            rw [hrβ, hβeq]
            obtain ⟨⟨n₁, n₂⟩, hγeq⟩ := exists_omegaSq_decomp hγ_lt_α
            dsimp only at hγeq
            have hconv : ∀ j : Fin 3, (FinOrdinalWord.convolve ![z, w, v]).toFun
                ⟨γ, mem_Iio.mpr hγ_lt_α⟩ j = (![z, w, v] j).toFun ⟨γ, mem_Iio.mpr hγ_lt_α⟩ :=
              fun j => FinOrdinalWord.convolve_apply ![z, w, v] _ j
            cases n₂ with
            | zero =>
              cases n₁ with
              | zero =>
                have hγ0 : γ = 0 := by simpa using hγeq
                have htr : triTargetRun w v γ = .init := by rw [hγ0, triTargetRun_zero]
                rw [htr] at hst
                dsimp only [triFnAut] at hst
                rw [hst.2, hconv 1, hconv 2]
                have h1eq : γ + 1 =
                    Ordinal.omega0.{u} * ((0 : ℕ) : Ordinal.{u}) +
                      ((0 + 1 : ℕ) : Ordinal.{u}) := by
                  rw [hγ0]; simp
                rw [h1eq, triTargetRun_succ]
                congr 1 <;> (congr 1; ext; dsimp only; rw [hγ0]; simp)
              | succ m₁ =>
                have hγeq' : γ = Ordinal.omega0.{u} * ((m₁ + 1 : ℕ) : Ordinal.{u}) := by
                  simpa using hγeq
                have htr : triTargetRun w v γ =
                    .atLim (v.toFun ⟨Ordinal.omega0.{u} * (m₁ : Ordinal.{u}),
                      by simpa using omega_mul_add_lt_omegaSq m₁ 0⟩) := by
                  rw [hγeq', triTargetRun_omega_succ]
                rw [htr] at hst
                dsimp only [triFnAut] at hst
                rw [hst.2, hconv 1, hconv 2]
                have h1eq : γ + 1 = Ordinal.omega0.{u} * ((m₁ + 1 : ℕ) : Ordinal.{u}) +
                    ((0 + 1 : ℕ) : Ordinal.{u}) := by rw [hγeq']; simp
                rw [h1eq, triTargetRun_succ]
                congr 1
                · congr 1; ext; dsimp only; rw [hγeq']; simp
                · congr 1; ext; dsimp only; exact hγeq'
            | succ m₂ =>
              have htr : triTargetRun w v γ =
                  .step
                    (w.toFun ⟨Ordinal.omega0.{u} * (n₁ : Ordinal.{u}) + (m₂ : Ordinal.{u}),
                      mem_Iio.mpr (omega_mul_add_lt_omegaSq n₁ m₂)⟩)
                    (v.toFun ⟨Ordinal.omega0.{u} * (n₁ : Ordinal.{u}),
                      by simpa using omega_mul_add_lt_omegaSq n₁ 0⟩) := by
                rw [hγeq, triTargetRun_succ]
              rw [htr] at hst
              dsimp only [triFnAut] at hst
              rw [hst.2, hconv 1]
              have h1eq : γ + 1 = Ordinal.omega0.{u} * (n₁ : Ordinal.{u}) +
                  ((m₂ + 1 + 1 : ℕ) : Ordinal.{u}) := by
                have hc : ((m₂ + 1 : ℕ) : Ordinal.{u}) + 1 =
                    ((m₂ + 1 + 1 : ℕ) : Ordinal.{u}) := by push_cast; rfl
                rw [hγeq, add_assoc, hc]
              rw [h1eq, triTargetRun_succ]
              congr 1; congr 1; ext; dsimp only; exact hγeq
    -- Extract `z = triFn tag w v` from `hs` at every `β < ω^2`.
    ext ⟨β, hβ⟩
    obtain ⟨⟨n₁, n₂⟩, hβeq⟩ := exists_omegaSq_decomp hβ
    dsimp only at hβeq
    have hst := hs β hβ
    rw [hr_eq β hβ.le] at hst
    have hconv0 : (FinOrdinalWord.convolve ![z, w, v]).toFun ⟨β, hβ⟩ 0 = z.toFun ⟨β, hβ⟩ :=
      FinOrdinalWord.convolve_apply ![z, w, v] _ 0
    cases n₂ with
    | zero =>
      cases n₁ with
      | zero =>
        have hβ0 : β = 0 := by simpa using hβeq
        have hsub : (⟨β, hβ⟩ : Iio (Ordinal.omega0.{u} ^ (2 : Ordinal.{u}))) =
            ⟨0, mem_Iio.mpr (Ordinal.opow_pos _ Ordinal.omega0_pos)⟩ := Subtype.ext hβ0
        have htr : triTargetRun w v β = .init := by rw [hβ0, triTargetRun_zero]
        rw [htr] at hst
        dsimp only [triFnAut] at hst
        have h0eq : z.toFun ⟨β, hβ⟩ = if tag then .a else .b := by rw [← hconv0]; exact hst.1
        rw [h0eq, hsub, triFn_apply_zero]
      | succ m₁ =>
        have hβeq' : β = Ordinal.omega0.{u} * ((m₁ + 1 : ℕ) : Ordinal.{u}) := by
          simpa using hβeq
        have hsub : (⟨β, hβ⟩ : Iio (Ordinal.omega0.{u} ^ (2 : Ordinal.{u}))) =
            ⟨Ordinal.omega0.{u} * ((m₁ + 1 : ℕ) : Ordinal.{u}),
              by simpa using omega_mul_add_lt_omegaSq (m₁ + 1) 0⟩ := Subtype.ext hβeq'
        have htr : triTargetRun w v β =
            .atLim (v.toFun ⟨Ordinal.omega0.{u} * (m₁ : Ordinal.{u}),
              by simpa using omega_mul_add_lt_omegaSq m₁ 0⟩) := by
          rw [hβeq', triTargetRun_omega_succ]
        rw [htr] at hst
        dsimp only [triFnAut] at hst
        have hval : z.toFun ⟨β, hβ⟩ = v.toFun ⟨Ordinal.omega0.{u} * (m₁ : Ordinal.{u}),
            by simpa using omega_mul_add_lt_omegaSq m₁ 0⟩ := by rw [← hconv0]; exact hst.1
        rw [hval, hsub, triFn_apply_omega_succ]
    | succ m₂ =>
      have hsub : (⟨β, hβ⟩ : Iio (Ordinal.omega0.{u} ^ (2 : Ordinal.{u}))) =
          ⟨Ordinal.omega0.{u} * (n₁ : Ordinal.{u}) + ((m₂ + 1 : ℕ) : Ordinal.{u}),
            mem_Iio.mpr (omega_mul_add_lt_omegaSq n₁ (m₂ + 1))⟩ := Subtype.ext hβeq
      have htr : triTargetRun w v β =
          .step
            (w.toFun ⟨Ordinal.omega0.{u} * (n₁ : Ordinal.{u}) + (m₂ : Ordinal.{u}),
              mem_Iio.mpr (omega_mul_add_lt_omegaSq n₁ m₂)⟩)
            (v.toFun ⟨Ordinal.omega0.{u} * (n₁ : Ordinal.{u}),
              by simpa using omega_mul_add_lt_omegaSq n₁ 0⟩) := by
        rw [hβeq, triTargetRun_succ]
      rw [htr] at hst
      dsimp only [triFnAut] at hst
      have hval : z.toFun ⟨β, hβ⟩ = w.toFun ⟨Ordinal.omega0.{u} * (n₁ : Ordinal.{u}) +
          (m₂ : Ordinal.{u}), mem_Iio.mpr (omega_mul_add_lt_omegaSq n₁ m₂)⟩ := by
        rw [← hconv0]; exact hst.1
      rw [hval, hsub, triFn_apply_succ]
  · -- Backward direction: `z = triFn tag w v` admits `triTargetRun w v` as an accepting run.
    rintro rfl
    refine ⟨.init, rfl, .acc, rfl, (triFnAut tag).hasRun_iff.mpr
      ⟨fun t => triTargetRun w v t.1, (triFnAut tag).isRun_iff.mpr ⟨?_, ?_⟩,
        triTargetRun_zero w v, triTargetRun_omegaSq w v⟩⟩
    · intro β hβ
      obtain ⟨⟨n₁, n₂⟩, hβeq⟩ := exists_omegaSq_decomp hβ
      dsimp only at hβeq
      have hconv : ∀ j : Fin 3, (FinOrdinalWord.convolve ![triFn tag w v, w, v]).toFun
          ⟨β, mem_Iio.mpr hβ⟩ j =
          (![triFn tag w v, w, v] j).toFun ⟨β, mem_Iio.mpr hβ⟩ :=
        fun j => FinOrdinalWord.convolve_apply ![triFn tag w v, w, v] _ j
      cases n₂ with
      | zero =>
        cases n₁ with
        | zero =>
          have hβ0 : β = 0 := by simpa using hβeq
          have htr : triTargetRun w v β = .init := by rw [hβ0, triTargetRun_zero]
          dsimp only [triFnAut]
          rw [htr]
          change (FinOrdinalWord.convolve ![triFn tag w v, w, v]).toFun ⟨β, mem_Iio.mpr hβ⟩ 0 =
              (if tag then .a else .b) ∧
            triTargetRun w v (β + 1) =
              .step ((FinOrdinalWord.convolve ![triFn tag w v, w, v]).toFun ⟨β, mem_Iio.mpr hβ⟩ 1)
                ((FinOrdinalWord.convolve ![triFn tag w v, w, v]).toFun ⟨β, mem_Iio.mpr hβ⟩ 2)
          rw [hconv 0, hconv 1, hconv 2]
          refine ⟨?_, ?_⟩
          · have hsub : (⟨β, mem_Iio.mpr hβ⟩ : Iio (Ordinal.omega0.{u} ^ (2 : Ordinal.{u}))) =
                ⟨0, mem_Iio.mpr (Ordinal.opow_pos _ Ordinal.omega0_pos)⟩ := Subtype.ext hβ0
            change (triFn tag w v).toFun ⟨β, mem_Iio.mpr hβ⟩ = _
            rw [hsub]; exact triFn_apply_zero tag w v
          · have h1eq : β + 1 =
                Ordinal.omega0.{u} * ((0 : ℕ) : Ordinal.{u}) + ((0 + 1 : ℕ) : Ordinal.{u}) := by
              rw [hβ0]; simp
            rw [h1eq, triTargetRun_succ]
            congr 1 <;> (congr 1; ext; dsimp only; rw [hβ0]; simp)
        | succ m₁ =>
          have hβeq' : β = Ordinal.omega0.{u} * ((m₁ + 1 : ℕ) : Ordinal.{u}) := by
            simpa using hβeq
          have htr : triTargetRun w v β =
              .atLim (v.toFun ⟨Ordinal.omega0.{u} * (m₁ : Ordinal.{u}),
                by simpa using omega_mul_add_lt_omegaSq m₁ 0⟩) := by
            rw [hβeq', triTargetRun_omega_succ]
          dsimp only [triFnAut]
          rw [htr]
          change (FinOrdinalWord.convolve ![triFn tag w v, w, v]).toFun ⟨β, mem_Iio.mpr hβ⟩ 0 =
              v.toFun ⟨Ordinal.omega0.{u} * (m₁ : Ordinal.{u}),
                by simpa using omega_mul_add_lt_omegaSq m₁ 0⟩ ∧
            triTargetRun w v (β + 1) =
              .step ((FinOrdinalWord.convolve ![triFn tag w v, w, v]).toFun ⟨β, mem_Iio.mpr hβ⟩ 1)
                ((FinOrdinalWord.convolve ![triFn tag w v, w, v]).toFun ⟨β, mem_Iio.mpr hβ⟩ 2)
          rw [hconv 0, hconv 1, hconv 2]
          refine ⟨?_, ?_⟩
          · have hsub : (⟨β, mem_Iio.mpr hβ⟩ : Iio (Ordinal.omega0.{u} ^ (2 : Ordinal.{u}))) =
                ⟨Ordinal.omega0.{u} * ((m₁ + 1 : ℕ) : Ordinal.{u}),
                  by simpa using omega_mul_add_lt_omegaSq (m₁ + 1) 0⟩ := Subtype.ext hβeq'
            change (triFn tag w v).toFun ⟨β, mem_Iio.mpr hβ⟩ = _
            rw [hsub]; exact triFn_apply_omega_succ tag w v m₁
          · have h1eq : β + 1 =
                Ordinal.omega0.{u} * ((m₁ + 1 : ℕ) : Ordinal.{u}) +
                  ((0 + 1 : ℕ) : Ordinal.{u}) := by
              rw [hβeq']; simp
            rw [h1eq, triTargetRun_succ]
            congr 1
            · congr 1; ext; dsimp only; rw [hβeq']; simp
            · congr 1; ext; dsimp only; exact hβeq'.symm
      | succ m₂ =>
        have htr : triTargetRun w v β =
            .step
              (w.toFun ⟨Ordinal.omega0.{u} * (n₁ : Ordinal.{u}) + (m₂ : Ordinal.{u}),
                mem_Iio.mpr (omega_mul_add_lt_omegaSq n₁ m₂)⟩)
              (v.toFun ⟨Ordinal.omega0.{u} * (n₁ : Ordinal.{u}),
                by simpa using omega_mul_add_lt_omegaSq n₁ 0⟩) := by
          rw [hβeq, triTargetRun_succ]
        dsimp only [triFnAut]
        rw [htr]
        change (FinOrdinalWord.convolve ![triFn tag w v, w, v]).toFun ⟨β, mem_Iio.mpr hβ⟩ 0 =
            w.toFun ⟨Ordinal.omega0.{u} * (n₁ : Ordinal.{u}) + (m₂ : Ordinal.{u}),
              mem_Iio.mpr (omega_mul_add_lt_omegaSq n₁ m₂)⟩ ∧
          triTargetRun w v (β + 1) =
            .step ((FinOrdinalWord.convolve ![triFn tag w v, w, v]).toFun ⟨β, mem_Iio.mpr hβ⟩ 1)
              (v.toFun ⟨Ordinal.omega0.{u} * (n₁ : Ordinal.{u}),
                by simpa using omega_mul_add_lt_omegaSq n₁ 0⟩)
        rw [hconv 0, hconv 1]
        refine ⟨?_, ?_⟩
        · have hsub : (⟨β, mem_Iio.mpr hβ⟩ : Iio (Ordinal.omega0.{u} ^ (2 : Ordinal.{u}))) =
              ⟨Ordinal.omega0.{u} * (n₁ : Ordinal.{u}) + ((m₂ + 1 : ℕ) : Ordinal.{u}),
                mem_Iio.mpr (omega_mul_add_lt_omegaSq n₁ (m₂ + 1))⟩ := Subtype.ext hβeq
          change (triFn tag w v).toFun ⟨β, mem_Iio.mpr hβ⟩ = _
          rw [hsub]; exact triFn_apply_succ tag w v n₁ m₂
        · have h1eq : β + 1 =
              Ordinal.omega0.{u} * (n₁ : Ordinal.{u}) + ((m₂ + 1 + 1 : ℕ) : Ordinal.{u}) := by
            have hc : ((m₂ + 1 : ℕ) : Ordinal.{u}) + 1 =
                ((m₂ + 1 + 1 : ℕ) : Ordinal.{u}) := by push_cast; rfl
            rw [hβeq, add_assoc, hc]
          rw [h1eq, triTargetRun_succ]
          congr 1; congr 1; ext; dsimp only; exact hβeq.symm
    · intro β hβ hlim
      dsimp only [triFnAut]
      rcases eq_or_lt_of_le hβ with rfl | hβ_lt
      · right
        exact ⟨⟨.blank, triTargetRun_limSet_omegaSq w v⟩, triTargetRun_omegaSq w v⟩
      · obtain ⟨⟨n₁, n₂⟩, hβeq⟩ := exists_omegaSq_decomp hβ_lt
        dsimp only at hβeq
        have hn2 : n₂ = 0 := by
          by_contra hne
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
          have hsucc : β = Order.succ (Ordinal.omega0.{u} * (n₁ : Ordinal.{u}) +
              (k : Ordinal.{u})) := by
            rw [hβeq, Order.succ_eq_add_one, add_assoc, Nat.succ_eq_add_one,
              Nat.cast_add, Nat.cast_one]
          rw [hsucc] at hlim
          exact Order.not_isSuccLimit_succ _ hlim
        have hn1 : 1 ≤ n₁ := by
          by_contra h0'; have : n₁ = 0 := by omega
          have hβ0 : β = 0 := by simp [hβeq, this, hn2]
          exact Order.not_isSuccLimit_bot (hβ0 ▸ hlim)
        obtain ⟨m₁, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n₁ ≠ 0)
        have hβeq' : β = Ordinal.omega0.{u} * ((m₁ + 1 : ℕ) : Ordinal.{u}) := by
          simpa [hn2] using hβeq
        subst hβeq'
        rw [triTargetRun_omega_succ]
        obtain ⟨hneP, hallP⟩ := triTargetRun_limSet_omega_succ w v m₁
        exact Or.inl ⟨hneP, _, hallP, rfl⟩

/-- The 2-automaton family `Φ = {graph(f_a), graph(f_b)}` on `(ω^2)`-words over `TriAlpha`. -/
@[expose] def triPhi : AutomatonRelFamily TriAutState TriAlpha Bool where
  paramArity := fun _ => 2
  aut := triFnAut

theorem triPhi_toRelSpecs_rel (tag : Bool)
    (z : FinOrdinalWord (Ordinal.omega0.{u} ^ (2 : Ordinal.{u})) TriAlpha)
    (e : Fin 2 → FinOrdinalWord (Ordinal.omega0.{u} ^ (2 : Ordinal.{u})) TriAlpha) :
    (triPhi.toRelSpecs (Ordinal.omega0.{u} ^ (2 : Ordinal.{u})) tag).rel z e ↔
      z = triFn tag (e 0) (e 1) := by
  change Fin.cons z e ∈ (triFnAut tag).rel (Ordinal.omega0.{u} ^ (2 : Ordinal.{u})) ↔ _
  have hvec : Fin.cons z e = ![z, e 0, e 1] := by
    funext i; exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun k => k.elim0)) i
  rw [hvec]; exact triFnAut_rel tag z (e 0) (e 1)

theorem indistinguishable_triPhi_iff
    (E : Set (FinOrdinalWord (Ordinal.omega0.{u} ^ (2 : Ordinal.{u})) TriAlpha))
    (z₁ z₂ : FinOrdinalWord (Ordinal.omega0.{u} ^ (2 : Ordinal.{u})) TriAlpha) :
    Indistinguishable (triPhi.toRelSpecs (Ordinal.omega0.{u} ^ (2 : Ordinal.{u}))) E z₁ z₂ ↔
      ∀ (tag : Bool)
        (e : Fin 2 → FinOrdinalWord (Ordinal.omega0.{u} ^ (2 : Ordinal.{u})) TriAlpha),
        (∀ j, e j ∈ E) →
        (z₁ = triFn tag (e 0) (e 1) ↔ z₂ = triFn tag (e 0) (e 1)) := by
  rw [Indistinguishable_toRelSpecs_iff]
  dsimp only [triPhi]
  refine forall_congr' fun tag => forall_congr' fun e => forall_congr' fun _ => ?_
  have h1 : Fin.cons z₁ e = ![z₁, e 0, e 1] := by
    funext i; exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun k => k.elim0)) i
  have h2 : Fin.cons z₂ e = ![z₂, e 0, e 1] := by
    funext i; exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun k => k.elim0)) i
  rw [h1, h2]
  exact iff_congr (triFnAut_rel tag z₁ (e 0) (e 1)) (triFnAut_rel tag z₂ (e 0) (e 1))

end

end Papers.arxiv_1410_5197
